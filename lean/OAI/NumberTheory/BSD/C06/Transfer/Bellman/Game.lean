module

public import OAI.NumberTheory.BSD.C06.Transfer.State.Compact
public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Bind

/-!
# Abstract game of filtering spectators

At a state choose a spectator (positive dimension, diagonal). Filter
it from bottom to top, with one move per step. Moves have nonnegative
costs; we want to minimize total cost divided by total mass. Our main
use of this value is that at a maximizer, **even the single moves
on individual cells** have normalized cost at least the value, and
conditioning on those cells also achieves the maximum.

A move can be pulled back through conditioning, preserving cost, and
transported along a spectator isomorphism. Costs scale with ranks and
have semantic-length continuity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer

open ShaFiniteness ShaFiniteness.AddSeed Filter
open scoped Topology

variable {N : Stage} [N.Tensor] {P : Shape N}

universe u

structure Game (D : Calibration P) where
  Move (d : P.S.Obj) : Type u
  can (d) : Nonempty (Move d)
  pay {C : Stage} (M : P.S.Model C) {d} (A : Cell d) (m : Move d) : ℝ
  pull {d e} (A : Cell d) : Move e → Move (d ⊗ₚ e)
  shift {d e} (f : d ≅ₚ e) : Move d → Move e

  pay_pull {C : Stage} {M L : P.S.Model C} {d e} {A : Cell d}
      (w : A.Window M L) (B : Cell e) (m : Move e) :
    pay M (A.thenCell B) (pull A m) = pay L B m
  pay_shift {C : Stage} (M : P.S.Model C) {d e}
      (A : Cell d) (f : d ≅ₚ e) (m : Move d) :
    pay M (A.move f) (shift f m) = pay M A m
  pay_nonneg {C : Stage} (M : P.S.Model C) {d} (A : Cell d) (m : Move d) :
    0 ≤ pay M A m
  scale {C : Stage} {M L : P.S.Model C} {c : ℝ} (h : M.ScaleTo L c)
      {d} (A : Cell d) (m : Move d) :
    pay L A m = pay M A m * c
  free (x : State D) {d} (A : Cell d) (h : A.mass x.M = 0) (m : Move d) :
    pay x.M A m = 0
  continuous {ι : Type 1} {u : Ultrafilter ι} {x : ι → State D} {y : State D}
      (h : State.LengthLimit u x y.M) {d} (A : Cell d) (m : Move d) :
    Tendsto (fun i => pay (x i).M A m / (x i).M.mass) u (𝓝 (pay y.M A m))

variable {D : Calibration P} {d e z : P.S.Obj}

namespace Game

structure Path (G : Game D) (A : Cell d) where
  n : ℕ
  vert : Fin (n+1) → Syn d
  mono (i : Fin n) : vert i.castSucc ≤ vert i.succ
  start : vert 0 = A.lo
  stop : vert (Fin.last n) = A.hi
  move : Fin n → G.Move d


namespace Path

variable {G : Game D} {A : Cell d} (p : G.Path A) {C : Stage} (M : P.S.Model C)

def cell (i : Fin p.n) : Cell d :=
  ⟨_,_,p.mono i⟩

def cost : ℝ :=
  ∑ i, G.pay M (p.cell i) (p.move i)

theorem cost_nonneg : 0 ≤ p.cost M :=
  Finset.sum_nonneg (fun _ _ => G.pay_nonneg M _ _)

theorem scale {M L : P.S.Model C} {c : ℝ} (h : M.ScaleTo L c) :
    p.cost L = p.cost M * c := by
  simp only [cost, G.scale h, Finset.sum_mul]

theorem continuous {ι : Type 1} {u : Ultrafilter ι} {x : ι → State D} {y : State D}
    (h : State.LengthLimit u x y.M) :
    Tendsto (fun i => p.cost (x i).M / (x i).M.mass) u (𝓝 (p.cost y.M)) := by
  simpa only [cost, div_eq_mul_inv, Finset.sum_mul] using
    tendsto_finsetSum Finset.univ (fun i _ => G.continuous h (p.cell i) (p.move i))


def shift (f : d ≅ₚ e) : G.Path (A.move f) where
  n := p.n
  vert i := Syn.move f (p.vert i)
  mono i := (Syn.move f).monotone (p.mono i)
  start := congrArg _ p.start
  stop := congrArg _ p.stop
  move i := G.shift f (p.move i)

theorem cost_shift (f : d ≅ₚ e) : (p.shift f).cost M = p.cost M :=
  Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin p.n))) rfl
    (fun i _ => G.pay_shift M (p.cell i) f (p.move i))


def pull (B : Cell e) : G.Path (B.thenCell A) where
  n := p.n
  vert i := B.bind (p.vert i)
  mono i := B.bind_mono (p.mono i)
  start := congrArg _ p.start
  stop := congrArg _ p.stop
  move i := G.pull B (p.move i)

theorem cost_pull {M L : P.S.Model C} {B : Cell e} (w : B.Window M L) :
    (p.pull B).cost M = p.cost L :=
  Finset.sum_congr rfl (fun i _ => G.pay_pull w (p.cell i) (p.move i))

def single (A : Cell d) (m : G.Move d) : G.Path A where
  n := 1
  vert i := if i.val = 0 then A.lo else A.hi
  mono i := by obtain rfl : i = 0 := Subsingleton.elim ..; exact A.le
  start := rfl
  stop := rfl
  move _ := m

theorem cost_single (A : Cell d) (m : G.Move d) :
    (single A m).cost M = G.pay M A m :=
  Fin.sum_univ_one _



theorem exists_trans {B : Cell d} (q : G.Path B) (h : A.hi = B.lo) :
    ∃ r : G.Path (A.trans B h), r.cost M = p.cost M + q.cost M := by
  let v (i : Fin (p.n + q.n + 1)) :=
    if a : i.val < p.n then p.vert ⟨i.val,Nat.lt_succ_of_lt a⟩
    else q.vert ⟨i.val - p.n, by omega⟩
  have R (i) (j : Fin (q.n+1)) (hij : i.val = p.n + j.val) :
      v i = q.vert j := by
    rw [show v i = _ from dite_eq_right (by omega)]
    exact congrArg _ (Fin.ext (by dsimp; omega))
  have L (i) (j : Fin (p.n+1)) (hij : i.val = j.val) :
      v i = p.vert j := by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with lt|eq
    · exact (dite_eq_left (hij.trans_lt lt)).trans (congrArg _ (Fin.ext hij))
    rw [R i 0 (hij.trans eq), q.start, show j = .last _ from Fin.ext eq, p.stop, h]
  have ml (i : Fin p.n) :
      v (i.castAdd q.n).castSucc = p.vert i.castSucc ∧
      v (i.castAdd q.n).succ = p.vert i.succ :=
    ⟨L _ _ rfl, L _ _ rfl⟩
  have mr (i : Fin q.n) :
      v (i.natAdd p.n).castSucc = q.vert i.castSucc ∧
      v (i.natAdd p.n).succ = q.vert i.succ :=
    ⟨R _ _ rfl, R _ _ rfl⟩

  let r : G.Path (A.trans B h) := {
    n := p.n + q.n
    vert := v
    mono := Fin.addCases
      (fun i => by rw [(ml i).1, (ml i).2]; exact p.mono i)
      (fun i => by rw [(mr i).1, (mr i).2]; exact q.mono i)
    start := (L _ 0 rfl).trans p.start
    stop := (R _ (.last _) rfl).trans q.stop
    move := Fin.append p.move q.move }
  refine ⟨r, (Fin.sum_univ_add (a := p.n) (b := q.n)
    (fun i => G.pay M (r.cell i) (Fin.append p.move q.move i))).trans ?_⟩
  unfold cost
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro i _
    exact congrArg₂ (G.pay M) (Cell.ext (ml i).1 (ml i).2) (by simp)
  · intro i _
    exact congrArg₂ (G.pay M) (Cell.ext (mr i).1 (mr i).2) (by simp)

theorem sum_mass :
    ∑ i, (p.cell i).mass M = A.mass M := by
  let f i := HeckeWeil.AR.len ((p.vert i).eval M)
  have h : ∑ i : Fin p.n, f i.castSucc + f (.last _) = f 0 + ∑ i : Fin p.n, f i.succ :=
    (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  unfold Cell.mass
  rw [Finset.sum_sub_distrib, ← p.start, ← p.stop]
  exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm ..).trans (h.symm.trans (add_comm ..)))

end Path


end Game

namespace Cell

variable (A : Cell d)

def cyl (e) : Cell (d ⊗ₚ e) :=
  ⟨A.lo.cyl e, A.hi.cyl e, Syn.cyl_mono A.le _⟩

@[simp] theorem lo_cyl : (A.cyl e).lo = A.lo.cyl e := rfl
@[simp] theorem hi_cyl : (A.cyl e).hi = A.hi.cyl e := rfl

theorem cyl_assoc (e z) :
    ((A.cyl e).cyl z).move (P.S.associator d e z) = A.cyl (e ⊗ₚ z) :=
  Cell.ext (A.lo.cyl_assoc e z) (A.hi.cyl_assoc e z)

theorem cyl_iso (i : e ≅ₚ z) :
    (A.cyl e).move ((Iso.refl d).tens i) = A.cyl z :=
  Cell.ext (A.lo.cyl_iso i) (A.hi.cyl_iso i)

theorem then_whole : A.thenCell (whole e) = A.cyl e :=
  Cell.ext A.bind_bot A.bind_top

end Cell

namespace Game

variable (G : Game D) (x : State D)
open Cell

/-- Cost c is achievable on the cell, allowing extra spectators. -/
def Attains (A : Cell d) (c : ℝ) : Prop :=
  ∃ (e : P.S.Obj) (_ : D.Spectator e) (p : G.Path (A.cyl e)), p.cost x.M = c * D.dim e

variable {G} {A : Cell d}

namespace Path


private theorem exists_shift (p : G.Path A) (i : d ≅ₚ e)
    {B : Cell e} (h : A.move i = B) :
    ∃ q : G.Path B, q.cost x.M = p.cost x.M := by
  subst B
  exact ⟨_, p.cost_shift x.M i⟩

/-- Adjoin an idle spectator. -/
theorem exists_cyl (p : G.Path A) (e) :
    ∃ q : G.Path (A.cyl e), q.cost x.M = p.cost x.M * D.dim e := by
  have hm :
      ((whole e).thenCell A).move (P.S.braid d e).symm = A.cyl e := by
    apply Cell.ext <;> simp [whole_bind]
  obtain ⟨q,hq⟩ := (p.pull (whole e)).exists_shift x _ hm
  exact ⟨q, hq.trans ((p.cost_pull (wholeWindow x.M e)).trans (p.scale (x.reg.left e)))⟩

theorem attains (p : G.Path A) : G.Attains x A (p.cost x.M) :=
  ⟨_, .unit, p.exists_cyl x _⟩

private theorem align (p : G.Path (A.cyl e)) (z) :
    ∃ q : G.Path (A.cyl (e ⊗ₚ z)), q.cost x.M = p.cost x.M * D.dim z := by
  obtain ⟨q,hq⟩ := p.exists_cyl x z
  obtain ⟨r,hr⟩ := q.exists_shift x _ (A.cyl_assoc e z)
  exact ⟨r,hr.trans hq⟩

end Path


theorem attains_pay (m : G.Move d) : G.Attains x A (G.pay x.M A m) := by
  rw [← Path.cost_single]
  exact Path.attains ..

variable {x}

theorem Attains.nonneg {c : ℝ} (h : G.Attains x A c) : 0 ≤ c := by
  obtain ⟨e,he,p,hp⟩ := h
  exact nonneg_of_mul_nonneg_left ((p.cost_nonneg x.M).trans_eq hp) he.pos

theorem Attains.trans {B : Cell d} {a b : ℝ}
    (h : G.Attains x A a) (k : G.Attains x B b) (w : A.hi = B.lo) :
    G.Attains x (A.trans B w) (a+b) := by
  obtain ⟨e,he,p,hp⟩ := h
  obtain ⟨z,hz,q,hq⟩ := k
  obtain ⟨p',hp'⟩ := p.align x z
  obtain ⟨q',hq'⟩ := q.align x e
  obtain ⟨q'',hq''⟩ := q'.exists_shift x _ (B.cyl_iso (P.S.braid z e))
  obtain ⟨r,hr⟩ := p'.exists_trans x.M q'' (by simp [w])
  refine ⟨_, he.tens hz, r, hr.trans ?_⟩
  rw [hp', hq'', hq', hp, hq, mul_right_comm b, D.tens, add_mul, mul_assoc, mul_assoc]


/-! ## Value and cell value -/

variable (G x)

/-- Strategies: play on an entire spectator. -/
structure Strategy where
  d : P.S.Obj
  good : D.Spectator d
  path : G.Path (whole d)

instance : Nonempty G.Strategy := by
  obtain ⟨m⟩ := G.can P.S.unit
  exact ⟨⟨_, .unit, .single _ m⟩⟩

def Strategy.rate {G : Game D} (s : G.Strategy) : ℝ :=
  s.path.cost x.M / (x.M.mass * D.dim s.d)

def value : ℝ := ⨅ s : G.Strategy, s.rate x

theorem value_le (s : G.Strategy) : G.value x ≤ s.rate x := by
  refine ciInf_le ?_ s
  refine ⟨0, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact div_nonneg (t.path.cost_nonneg _) (mul_pos x.pos t.good.pos).le

theorem le_value {r : ℝ} (h : ∀ s : G.Strategy, r ≤ s.rate x) :
    r ≤ G.value x :=
  le_ciInf h

theorem value_lt {r : ℝ} (h : G.value x < r) :
    ∃ s : G.Strategy, s.rate x < r := by
  by_contra! k
  exact h.not_ge (G.le_value x k)


theorem closed_value (r : ℝ) : State.Closed {x | r ≤ G.value x} := by
  intro ι u z y l hz
  refine G.le_value y (fun s => ge_of_tendsto ?_ (hz.mono fun i hi => le_trans hi (G.value_le (z i) s)))
  simp only [Strategy.rate, l.one, one_mul, ← div_div]
  exact (s.path.continuous l).div_const _

def localValue (A : Cell d) : ℝ := sInf {c | G.Attains x A c}

variable {G x}

theorem Attains.bound {c} (h : G.Attains x A c) :
    G.localValue x A ≤ c :=
  csInf_le ⟨0,fun _ hc => Attains.nonneg hc⟩ h

theorem localValue_pay (m : G.Move d) :
    G.localValue x A ≤ G.pay x.M A m :=
  (attains_pay x m).bound

theorem le_localValue {r : ℝ} (h : ∀ c, G.Attains x A c → r ≤ c) :
    r ≤ G.localValue x A := by
  obtain ⟨m⟩ := G.can d
  exact le_csInf ⟨_,attains_pay x m⟩ h

variable (G x)

theorem localValue_trans (A B : Cell d) (w : A.hi = B.lo) :
    G.localValue x (A.trans B w) ≤ G.localValue x A + G.localValue x B := by
  rw [← sub_le_iff_le_add]
  apply le_localValue
  intro a ha
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_localValue
  intro b hb
  exact sub_le_iff_le_add'.mpr (ha.trans hb w).bound


theorem localValue_whole (hd : D.Spectator d) :
    G.value x * (whole d).mass x.M ≤ G.localValue x (whole d) := by
  apply le_localValue
  rintro c ⟨e,he,p,hp⟩
  have h : G.value x ≤ p.cost x.M / (x.M.mass * D.dim (d ⊗ₚ e)) :=
    G.value_le x ⟨_,hd.tens he,p⟩
  rw [hp, le_div_iff₀ (mul_pos x.pos (hd.tens he).pos), D.tens,
    ← mul_assoc x.M.mass, ← mul_assoc] at h
  rw [mass_whole, x.reg.vol]
  exact le_of_mul_le_mul_right h he.pos

variable [WallMeetGap]

theorem localValue_condition (ha : 0 < A.mass x.M) :
    G.localValue x A ≤ G.value (x.condition A ha) * A.mass x.M := by
  rw [← div_le_iff₀ ha]
  apply le_value
  intro s
  rw [Strategy.rate, show (x.condition A ha).M.mass = _ from Model.mass_grade A x.M,
    mul_comm _ (D.dim _), ← div_div]
  apply div_le_div_of_nonneg_right _ ha.le
  apply Attains.bound
  refine ⟨_, s.good, ?_⟩
  rw [← then_whole, div_mul_cancel₀ _ s.good.pos.ne']
  exact ⟨_, s.path.cost_pull (A.window x.M)⟩


variable {x}

/-- At a maximizer, all cells have local value equal to the
maximal rate times their mass. -/
theorem localValue_eq (hx : ∀ y, G.value y ≤ G.value x)
    (hd : D.Spectator d) (A : Cell d) :
    G.localValue x A = G.value x * A.mass x.M := by
  refine sandwich (G.localValue x) (fun A => G.value x * A.mass x.M)
    (G.localValue_trans x) (fun A B h => by rw [mass_trans,mul_add])
    ?_ (G.localValue_whole x hd) A
  intro B
  rcases (B.mass_nonneg x.M).eq_or_lt with h|h
  · obtain ⟨m⟩ := G.can d
    refine le_trans (localValue_pay m) ?_
    rw [G.free x B h.symm, ← h, mul_zero]
  · exact le_trans (G.localValue_condition x h) (mul_le_mul_of_nonneg_right (hx _) h.le)

theorem pay_ge (hx : ∀ y, G.value y ≤ G.value x)
    (hd : D.Spectator d) (A : Cell d) (m : G.Move d) :
    G.value x * A.mass x.M ≤ G.pay x.M A m := by
  rw [← G.localValue_eq hx hd]
  exact localValue_pay m


/-- The Bellman principle we need. If rich balanced states
always have arbitrarily cheap single moves on some cells,
every state has arbitrarily cheap full strategies. -/
theorem cheap (hp : P.Free)
    (h : ∀ x : State D, x.Rich → x.Balanced → ∀ ε : ℝ, 0 < ε →
      ∃ d, D.Spectator d ∧ ∃ (A : Cell d) (m : G.Move d), G.pay x.M A m < ε * A.mass x.M)
    (y : State D) (ε : ℝ) (he : 0 < ε) :
    ∃ s : G.Strategy, s.rate y < ε := by
  obtain ⟨z, _, hz⟩ := State.maximum hp State.closed_univ ⟨y, trivial⟩ G.value G.closed_value
  have hm (x : State D) (hx : G.value z ≤ G.value x) (w) := (hz w trivial).trans hx
  have hs : State.Stable {x | G.value z ≤ G.value x} := by
    intro x hx d hd A ha
    have k := G.localValue_condition x ha
    rw [G.localValue_eq (hm x hx) hd] at k
    exact le_trans hx (le_of_mul_le_mul_right k ha)
  obtain ⟨x,hx,hr,hb⟩ := State.exists_balanced hp (G.closed_value _) ⟨z,hz z trivial⟩ hs
  obtain ⟨d,hd,A,m,hmov⟩ := h x hr hb ε he
  apply value_lt
  refine lt_of_le_of_lt (hm x hx y) (lt_of_not_ge fun hε =>
    hmov.not_ge (le_trans (mul_le_mul_of_nonneg_right hε (A.mass_nonneg x.M))
      (G.pay_ge (hm x hx) hd A m)))

end Game
end OAI.NumberTheory.BSD.Transfer
