module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Line
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# A ticket to run a response experiment

One G hue, all-positive part of one marker, at one pool. See ADS D,
F.C12 (transaction response). The two experiments here are a
two-leg action and a transaction (also split into physical/optical).
Both fit the `Solo` line template on their finite set of legs. Here we
build their scores and give the reference `Solo.Band`; the momentum
test and the exceptional-half gauge are reused unchanged in the packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

section

variable [Request] [Design] [Forecast] {m : Menu}

open Head

/-- Layout. The marker's polarization is fixed; we have distinct
pools even for different choices of the other polarizations. -/
inductive Ticket (m : Menu) : ℕ → Type
  | pair (i : Fin 6) : Ticket m 2
  | turn (d : Fin 4) (word : Fin 24 → Fin 2) : Ticket m 24
  | pole (L : Stripe m) (r : Node m) (word : Fin 24 → Fin 2) : Ticket m 24

namespace Ticket
open scoped ZoomCalc.KGrow

variable {n : ℕ}

def pool : {n : ℕ} → Ticket m n → Pool m
  | _, .pair i => .solo i
  | _, .turn d w => .stress d (fun i => w i == 1)
  | _, .pole L r w => .pole L r (fun i => w i == 1)

def word : {n : ℕ} → Ticket m n → Fin n → Fin 2
  | _, .pair _ => 0
  | _, .turn _ w | _, .pole _ _ w => w

def mark : {n : ℕ} → Ticket m n → Fin n
  | _, .pair _ => 0
  | _, .turn .. | _, .pole .. => 23

def vert : {n : ℕ} → Ticket m n → Fin n → Fin 24
  | _, .pair _ => 0
  | _, .turn .. | _, .pole .. => id

variable (p : Ticket m n)

include p in
theorem size : Fintype.card (Fin n) = 24 ∨ Fintype.card (Fin n) = 2 := by
  cases p <;> simp

theorem vert_mem (i) : p.vert i ∈ vertexSet p.pool := by
  cases p <;> simp [vertexSet, pool, vert, solo]

variable [Zoom]

/-- Orientation. A negative leg means complex conjugate. -/
def sign : {n : ℕ} → Ticket m n → Fin n → K
  | _, .pair _ => ![1,-1]
  | _, .turn .. | _, .pole .. => 1

theorem sign_mark : p.sign p.mark = 1 := by cases p <;> rfl

theorem sign_cases (i) : p.sign i = 1 ∨ p.sign i = -1 := by
  cases p with
  | pair => fin_cases i; exact .inl rfl; exact .inr rfl
  | turn | pole => exact .inl rfl

/-- Leg knot. -/
def key (i : Fin n) : Label K :=
  Label.single (p.vert i) (p.sign i)

def knot (I : Finset (Fin n)) : Label K :=
  ∑ i ∈ I, p.key i

def hard (I : Finset (Fin n)) (d : K) : Hard m K :=
  Hard.strike p.pool (p.knot I) d

variable (b : Roll m K)

/-- Velocities and signed frequencies for reference momenta. -/
def v (i : Fin n) : Fin 2 → KC := fun j => b.vel p.pool (p.vert i) j

def refHz (i : Fin n) : KC := ((p.sign i * b.ref p.pool (p.vert i) : K) : KC)

/-- Total reference momentum. -/
def total (c : Solo.Scene) (I : Finset (Fin n)) (z : K4) : SW.Vec KC :=
  Tree.mom (fun i => c.mom (p.v b i) (p.refHz b i) z) I

/-- Legacy gauge. -/
def band (c : Solo.Scene) : Solo.Band (Fin n) where
  v := p.v b
  refHz := p.refHz b
  gauge I z :=
    let P := p.total b c I z
    if (p.hard I 0).exc then (SW.sq (c.u z) P)⁻¹ • (c.u z *ᵥ P)
    else SW.Rosen.gauge (P 0)⁻¹

variable {I : Finset (Fin n)}

theorem sign_ne (i) : p.sign i ≠ 0 := by
  rcases p.sign_cases i with h | h <;> simp [h]

theorem knot_single (i) : p.knot {i} = p.key i := Finset.sum_singleton _ _

theorem knot_pair_univ (v : Fin 6) : (pair (m := m) v).knot Finset.univ = 0 := by
  rw [knot, Fin.sum_univ_two]
  change Label.single 0 1 + Label.single 0 (-1) = _
  rw [Label.single_neg, add_neg_cancel]

section

variable (t : Ticket m 24)

omit [Zoom] in
theorem full : solo t.pool = false := by cases t <;> rfl
omit [Zoom] in
theorem vert_full (i) : t.vert i = i := by cases t <;> rfl
theorem sign_full (i) : t.sign i = 1 := by cases t <;> rfl

/-- Indicator of a leg set. -/
def bit (I : Finset (Fin 24)) (i : Fin 24) : K := if i ∈ I then 1 else 0

theorem knot_full (I) : t.knot I = Label.ofCounts (bit I) := by
  ext j
  simp only [knot, key, vert_full, sign_full, Label.single, Label.ofCounts,
    Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', bit]

theorem knot_full_univ : t.knot Finset.univ = 0 := by
  rw [knot_full]
  ext j
  simp [Label.ofCounts, bit]

theorem knot_full_ne {I : Finset (Fin 24)} (h : Solo.Proper I) :
    t.knot I ≠ 0 := by
  rw [knot_full]
  intro hz
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h.1
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra! ha
    exact h.ne_univ (Finset.eq_univ_of_forall ha)
  have h0 : Label.ofCounts (0 : Fin 24 → K) = 0 := by ext a; simp [Label.ofCounts]
  simpa [bit, hi, hj] using Label.ofCounts_eq (hz.trans h0.symm) i j

theorem knot_not_sings {I : Finset (Fin 24)} (h : Solo.Virtual I) (i) :
    ¬ (t.knot I).sings i := by
  intro hs
  have hex : ∀ (J : Finset (Fin 24)), 2 ≤ J.card → ∃ k ∈ J, i ≠ k := by
    intro J hj
    by_contra! ha
    have hs : J ⊆ {i} := fun k hk => Finset.mem_singleton.mpr (ha k hk).symm
    have := Finset.card_le_card hs
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨j, hj, hj'⟩ := hex I h.1
  obtain ⟨k, hk, hk'⟩ := hex Iᶜ (by rw [Finset.card_compl]; exact Nat.le_sub_of_add_le' h.2)
  have hs' := (t.knot_full I).symm.trans hs.2
  simpa [bit, hj, Finset.mem_compl.mp hk, hj', hk'] using Label.ofCounts_eq hs' j k

end

theorem knot_univ : p.knot Finset.univ = 0 := by
  cases p with
  | pair => exact knot_pair_univ _
  | turn | pole => exact knot_full_univ _

theorem knot_rest (i) : p.knot (Solo.rest i) = -p.key i := by
  rw [← knot_single, eq_neg_iff_add_eq_zero, Solo.rest_eq, knot, knot,
    Finset.sum_compl_add_sum]
  exact p.knot_univ

theorem knot_ne (h : Solo.Proper I) : p.knot I ≠ 0 := by
  cases p with
  | pair =>
    have hs : I.card = 1 := by
      obtain ⟨h1, h2⟩ := h; rw [Fintype.card_fin] at h2; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    rw [knot_single]
    exact Label.single_ne _ (sign_ne _ _)
  | turn | pole => exact knot_full_ne _ h

theorem knot_full_cases (t : Ticket m 24) (J j) :
    t.knot J j = 0 ∨ t.knot J j = 1 ∨ t.knot J j = -1 := by
  rw [knot_full, Label.ofCounts, bit, bit]
  split <;> split <;> simp

theorem knot_cases (h : Solo.Proper I) (j) :
    p.knot I j = 0 ∨ p.knot I j = 1 ∨ p.knot I j = -1 := by
  cases p with
  | pair v =>
    have hs : I.card = 1 := by
      obtain ⟨h1, h2⟩ := h; rw [Fintype.card_fin] at h2; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    rw [knot_single, key]
    change Label.single (Fin.castSucc 0) _ j = _ ∨ _
    simp only [show (pair (m := m) v).vert i = Fin.castSucc 0 from rfl, Label.single_castSucc]
    split
    · exact .inr (sign_cases _ _)
    · exact .inl rfl
  | turn | pole => exact knot_full_cases ..

theorem knot_int (h : Solo.Proper I) (j) : IntK (p.knot I j) := by
  rcases p.knot_cases h j with e | e | e <;> rw [e]
  · exact .zero
  · exact .one
  · exact IntK.one.neg

theorem knot_fits (I) : Hard.Fits p.pool (p.knot I) := by
  intro hs j hj
  rw [knot, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Hard.single_fits (p.vert_mem i) (p.sign i) hs j hj

theorem hard_single (i d) : p.hard {i} d = Hard.strum p.pool (p.vert i) (p.sign i) d := by
  rw [hard, knot_single]
  rfl

theorem hard_rest (i d) : p.hard (Solo.rest i) d = -p.hard {i} d := by
  rw [hard, hard, knot_rest, knot_single, Hard.strike_neg]

theorem hard_single_sec (i d) :
    (p.hard {i} d).sec ∧ (p.hard {i} d).vertex = p.vert i ∧
      (p.hard {i} d).count = p.sign i := by
  rw [hard_single]
  exact (Hard.strum_spec _ _ (p.sign_ne i) d).2.2

theorem hard_rest_sec (i d) :
    (p.hard (Solo.rest i) d).sec ∧ (p.hard (Solo.rest i) d).vertex = p.vert i ∧
      (p.hard (Solo.rest i) d).count = -p.sign i := by
  rw [hard_rest, Hard.sec_neg, Hard.vertex_neg, Hard.count_neg, neg_inj]
  exact hard_single_sec ..

theorem hard_play (h : Solo.Proper I) (d) : (p.hard I d).play :=
  Hard.play_strike _ _ (p.knot_ne h)

theorem hard_pool (h : Solo.Proper I) (d) : (p.hard I d).pool = p.pool :=
  Hard.pool_strike _ _ (p.knot_ne h)

theorem hard_label (h : Solo.Proper I) (d) : (p.hard I d).label = p.knot I :=
  Hard.label_strike _ _ (p.knot_ne h)

theorem hard_slot (h : Solo.Proper I) (d) : (p.hard I d).slot = d :=
  Hard.slot_strike _ _ (p.knot_ne h)

theorem hard_virtual (h : Solo.Virtual I) (d) : (p.hard I d).sec = false := by
  rw [← Bool.not_eq_true, Hard.sec_iff, hard_label p h.proper]
  cases p with
  | pair => obtain ⟨g,f⟩ := h; rw [Fintype.card_fin] at f; omega
  | turn | pole => exact knot_not_sings _ h _

/-- The hard label encoded as a score on the hue, with a mask harmonic. -/
def score (c : Hue m) (I : Finset (Fin n)) (d a : K) : Score m K :=
  Pi.single c (p.hard I d, a)

variable {d a : K} {c : Hue m}

/-- Rendering facts for a score of a proper subset. -/
structure Plays (c : Hue m) (s : Score m K) (I : Finset (Fin n)) (d : K) : Prop where
  play : s.play
  pattern : s.pattern = .single
  anchor : s.anchor = c
  sec : s.sec = (p.hard I d).sec
  exc : s.exc = (p.hard I 0).exc
  hard : s.hard c = p.hard I d
  driver : s.driver = none

theorem plays (h : Solo.Proper I) : p.Plays c (p.score c I d a) I d := by
  let s := p.score c I d a
  have hd : s.hard c = p.hard I d := by simp [s, score, Score.hard]
  have z (j) (ne : j ≠ c) : s j = 0 := Pi.single_eq_of_ne ne _
  have pegs : s.pegs = {c} := by
    ext j
    rw [Score.mem_pegs, Finset.mem_singleton]
    constructor
    · contrapose
      intro ne
      have : s.hard j = 0 := congrArg Prod.fst (z j ne)
      simp [this, Hard.play_zero]
    · rintro rfl; rw [hd]; exact p.hard_play h d
  have an := Score.anchor_of_singleton pegs
  have pt : s.pattern = .single := by rw [Score.single_iff, an, pegs]
  change p.Plays c s _ _
  refine ⟨?_, pt, an, ?_, ?_, hd, ?_⟩
  · exact Score.play_iff.mpr (.inl (by rw [pegs]; simp))
  · simp [Score.sec,pt,an,hd]
  · have hh : (p.hard I d).exc = (p.hard I 0).exc := Hard.exc_congr rfl
    simp [Score.exc,pt,an,hd,hh]
  · rw [Score.driver_none_iff, an]
    exact fun j hj => by_contra fun ne =>
      Score.mem_masks.mp hj (congrArg Prod.snd (z j ne))

theorem range {f} (r : b.Register f) (h : Solo.Proper I)
    (e : IntK d) (g : b.plot c d ≲ₖ 1) (ha : Roll.Harmonic f c a) :
    b.Range f (p.score c I d a) := by
  have tiny (j) : p.knot I j ≺ₖ b.limit := by
    rcases p.knot_cases h j with w | w | w <;> rw [w] <;>
      kgrow [r.growing, r.limit_pos]
  constructor
  · intro j
    rw [Score.hard, score]
    by_cases hj : j = c
    · rw [hj, Pi.single_eq_same]
      exact .strike r (p.knot_fits I) (p.knot_int h) tiny e g
    · rw [Pi.single_eq_of_ne hj]; exact .zero r
  · intro j
    rw [Score.mask, score]
    by_cases hj : j = c
    · rw [hj, Pi.single_eq_same]; exact ha
    · rw [Pi.single_eq_of_ne hj]; exact .zero

/-! ## Reference momenta -/

def pv (g : Sym K) (i : Fin n) : K4 :=
  (p.sign i * b.ref p.pool (p.vert i)) • Roll.ray g (b.vel p.pool (p.vert i))

def totalK (g : Sym K) (I : Finset (Fin n)) : K4 :=
  ∑ i ∈ I, p.pv b g i

omit [Request] [Design] [Forecast] in
theorem momCast (g : Sym K) (v : Two K) (l : K) :
    SW.Rosen.mom (g.map (algebraMap K KC)) (fun j => v j) (l : KC) =
      fun i => ((l • Roll.ray g v) i : KC) := by
  have he :
      SW.Rosen.omega (g.map (algebraMap K KC)) (fun j => v j) =
        ((v ⬝ᵥ (g *ᵥ v) / 2 : K) : KC) := by
    rw [SW.Rosen.omega, EE.half, map_inv₀, map_ofNat,
      div_eq_inv_mul]
    simp [Matrix.mulVec, dotProduct]
  rw [SW.Rosen.mom, he]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, KC.ofK_mul]
  congr 1
  fin_cases i <;> first | rfl | exact KC.ofK_one.symm

theorem total_cast (s : Solo.Scene) (g : Sym K) (z : K4)
    (hg : s.G z = g.map (algebraMap K KC)) (I : Finset (Fin n)) :
    p.total b s I z = fun i => (p.totalK b g I i : KC) := by
  funext i
  simp only [total, Tree.mom, Solo.Scene.mom, refHz, hg, totalK,
    pv, Finset.sum_apply, KC.ofK_sum]
  exact Finset.sum_congr rfl fun j _ => congrFun (momCast g _ _) i

omit [Request] [Design] [Forecast] in
private theorem balance_ray {t : Fin 24 → Two K} {w : Fin 24 → K} (h : Pen.Balance t w 0)
    (g : Sym K) :
    ∑ i, w i • Roll.ray g (t i) = 0 := by
  suffices hquad : ∑ i, w i * (t i ⬝ᵥ (g *ᵥ t i)) = 0 by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · change ∑ i, w i * 1 = 0
      simp only [mul_one]
      exact h.scalar
    · exact congrFun h.vector 0
    · exact congrFun h.vector 1
    · change ∑ i, w i * ((t i ⬝ᵥ (g *ᵥ t i)) / 2) = 0
      simp only [← mul_div_assoc, ← Finset.sum_div, hquad, zero_div]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hm : ∑ i, w i * (t i a * t i b) = 0 := congrFun (congrFun h.matrix a) b
  rw [← mul_zero (g a b), ← hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (t : Ticket m 24) (g : Sym K)

/-- The two momenta in a pair cancel. -/
theorem total_pair (v : Fin 6) :
    (pair v).totalK b g Finset.univ = 0 := by
  rw [totalK, Fin.sum_univ_two, pv, pv]
  simp [vert, sign]

theorem pv_full (i) : t.pv b g i =
    b.ref t.pool i • Roll.ray g (b.vel t.pool i) := by
  rw [pv, vert_full, sign_full, one_mul]

variable [Pen.Press] {b} {f : ℝ}

theorem total_full (e : b.Ink f) :
    t.totalK b g Finset.univ = 0 := by
  simp only [totalK, pv_full]
  exact balance_ray (e.balance _ t.full) _

theorem conserve (e : b.Ink f) :
    p.totalK b g Finset.univ = 0 := by
  cases p with
  | pair => exact total_pair ..
  | turn | pole => exact total_full _ _ e

theorem plane_full (e : b.Ink f) {I : Finset (Fin 24)} (h : Solo.Proper I) :
    b.plane (t.hard I d) g = t.totalK b g I := by
  rw [Roll.plane]
  simp only [Roll.vote, hard_pool _ h, vertexSet, full, Bool.false_eq_true, ↓reduceIte,
    hard_label _ h, knot_full, Label.full_ofCounts, mul_smul, ← pv_full,
    sub_smul, Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, show ∑ i, t.pv b g i = 0 from total_full t g e, smul_zero, sub_zero]
  simp only [bit, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem_eq, totalK]

omit [Pen.Press] in
theorem plane_pair {I : Finset (Fin 2)} (v : Fin 6) (h : Solo.Proper I) :
    b.plane ((pair v).hard I d) g = (pair v).totalK b g I := by
  rw [Roll.plane]
  simp only [Roll.vote, hard_pool _ h, hard_label _ h,
    show vertexSet (pair (m := m) v).pool = {0} from rfl, Finset.sum_singleton]
  have hs : I.card = 1 := by obtain ⟨h1,h2⟩ := h; rw [Fintype.card_fin] at h2; omega
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
  rw [knot_single, totalK, Finset.sum_singleton, pv]
  rw [show ((pair (m := m) v).key i).full 0 = _ from ?_]
  · rfl
  · rw [key, show (0 : Fin 24) = Fin.castSucc 0 from rfl, Label.full_castSucc,
      show (pair (m := m) v).vert i = Fin.castSucc 0 from rfl, Label.single_castSucc, ite_eq_left rfl]

theorem model (e : b.Ink f) (h : Solo.Proper I) :
    b.model (p.score c I d a) g = p.totalK b g I := by
  have r : p.Plays c (p.score c I d a) I d := p.plays h
  rw [Roll.model,r.pattern,r.anchor,r.hard]
  cases p with
  | pair => exact plane_pair _ _ h
  | turn | pole => exact plane_full _ _ e h

/-- A consequence of pitch calibration for virtual momenta.
Use slot zero to obtain the estimate for the whole reference model. -/
theorem virtual (c : Hue m) (e : b.Ink f) (r : b.Register f)
    (v : b.Bite f) (hg : Price (Roll.tol m f) (g - 1)) (h : Solo.Virtual I) :
    Price 0 (p.totalK b g I) ∧
    ((p.hard I 0).exc = false → Low 0 (p.totalK b g I 0)) ∧
    Low 0 (Roll.square g (p.totalK b g I)) := by
  let s := p.score c I 0 0
  have a : p.Plays c s I 0 := p.plays h.proper
  have rg : b.Range f s :=
    p.range b r h.proper .zero (by simp [Roll.plot]; kgrow []) .zero
  have z := (v.freq s rg a.play).model g hg
  rw [p.model g e h.proper] at z
  exact ⟨z.price, fun ne => z.longitude (a.exc.trans ne),
    z.virtual (a.sec.trans (p.hard_virtual h 0))⟩

end Ticket

end

/-!
## Envelope regularity tests

Closure rules used for sleeve envelopes. A `Bench` specifies
a domain, required probe arcs, a deck (pairs where values agree),
and whether we require values to have price zero (or better).
-/

section

variable [Zoom]

structure Bench (X : Type) where
  domain : Set X
  probe : Set (K → X)
  deck : X → X → Prop := fun _ _ => False
  gold : Prop := False

namespace Bench

variable {X X' : Type} [Reps X X']

structure Keeps (q : Bench X) {A A' : Type} [Prices A] [Arcs A] [Reps A A']
    (f : X → A) : Prop where
  lifts : LiftsOn f q.domain
  wave : ∀ ⦃x⦄, x ∈ q.probe → Set.MapsTo x delta q.domain →
    Arc (fun t => f (x t))
  tie : ∀ ⦃x y⦄, x ∈ q.domain → y ∈ q.domain → q.deck x y → f x = f y
  price : q.gold → ∀ ⦃x⦄, x ∈ q.domain → Price 0 (f x)

namespace Keeps

variable {q : Bench X}
variable {A A' : Type} [Prices A] [Arcs A] [Reps A A']
  {B B' : Type} [Prices B] [Arcs B] [Reps B B']
  {f g : X → A}

theorem const (a : A) (p : q.gold → Price 0 a) : q.Keeps (fun _ => a) :=
  ⟨.const _, fun _ _ _ => .const _, fun _ _ _ _ _ => rfl, fun h _ _ => p h⟩

theorem congr (h : q.Keeps f) (e : Set.EqOn f g q.domain) : q.Keeps g where
  lifts := h.lifts.congr e
  wave _ hx m := (h.wave hx m).congr (fun _ ht => e (m ht))
  tie _ _ hx hy d := (e hx).symm.trans ((h.tie hx hy d).trans (e hy))
  price j _ hx := e hx ▸ h.price j hx

theorem pair {g : X → B} (h : q.Keeps f) (k : q.Keeps g) : q.Keeps (fun x => (f x, g x)) where
  lifts := h.lifts.pair k.lifts
  wave _ hx m := (h.wave hx m).pair (k.wave hx m)
  tie _ _ hx hy d := Prod.ext (h.tie hx hy d) (k.tie hx hy d)
  price j _ hx := (h.price j hx).pair (k.price j hx)

variable {ι κ : Type}

theorem pi {f : X → ι → A} (h : ∀ i, q.Keeps (fun x => f x i)) : q.Keeps f where
  lifts := .pi (fun i => (h i).lifts)
  wave _ hx m i := (h i).wave hx m
  tie _ _ hx hy d := funext fun i => (h i).tie hx hy d
  price j _ hx i := (h i).price j hx

theorem apply {f : X → ι → A} (h : q.Keeps f) (i) : q.Keeps (fun x => f x i) where
  lifts := h.lifts.apply i
  wave _ hx m := (h.wave hx m).apply i
  tie _ _ hx hy d := congrFun (h.tie hx hy d) i
  price j _ hx := (h.price j hx).apply i

theorem matrix {f : X → Matrix ι κ A} (h : ∀ i j, q.Keeps (fun x => f x i j)) : q.Keeps f :=
  pi (fun i => pi (h i))

theorem entry {f : X → Matrix ι κ A} (h : q.Keeps f) (i j) : q.Keeps (fun x => f x i j) :=
  (apply h i).apply j

section
variable [AddCommGroup A] [Module K A] [Cart A]

theorem zero : q.Keeps (fun _ => (0 : A)) := const 0 (fun _ => .zero)

variable [AddCommGroup A'] [RepsGroup A A']

theorem add (h : q.Keeps f) (k : q.Keeps g) : q.Keeps (fun x => f x + g x) where
  lifts := h.lifts.add k.lifts
  wave _ hx m := (h.wave hx m).add (k.wave hx m)
  tie _ _ hx hy d := congrArg₂ _ (h.tie hx hy d) (k.tie hx hy d)
  price j _ hx := (h.price j hx).add (k.price j hx)

theorem neg (h : q.Keeps f) : q.Keeps (fun x => -f x) where
  lifts := h.lifts.neg
  wave _ hx m := (h.wave hx m).neg
  tie _ _ hx hy d := congrArg _ (h.tie hx hy d)
  price j _ hx := (h.price j hx).neg

theorem sum {f : ι → X → A} {s : Finset ι} (h : ∀ i ∈ s, q.Keeps (f i)) :
    q.Keeps (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)))
end

variable [Field A] [Module K A] [Cart A] [PriceMul A]
  [IsScalarTower K A A] [SMulCommClass K A A]
  [Field A']

omit [Module K A] [Cart A] [PriceMul A] [IsScalarTower K A A] [SMulCommClass K A A]
  [Field A'] in
theorem one [PriceOne A] : q.Keeps (fun _ => (1 : A)) := const 1 (fun _ => .one)

theorem inv [ArcTheory] [PriceInv A] [PriceOne A] [RepsInv A A']
    (h : q.Keeps f) {p : ℝ} (e : ∀ x ∈ q.domain, ExactPrice p (f x)) (low : q.gold → p ≤ 0) :
    q.Keeps (fun x => (f x)⁻¹) where
  lifts := h.lifts.inv (fun x hx => (e x hx).ne_zero)
  wave _ hx m := (h.wave hx m).inv (fun _ ht => (e _ (m ht)).price)
    (e _ (m zero_mem_delta)).low
  tie _ _ hx hy d := congrArg _ (h.tie hx hy d)
  price j _ hx := (e _ hx).low.inv.mono (neg_nonneg.mpr (low j))

variable [RepsMul A A']

theorem mul (h : q.Keeps f) (k : q.Keeps g) : q.Keeps (fun x => f x * g x) where
  lifts := h.lifts.mul k.lifts
  wave _ hx m := (h.wave hx m).mul (k.wave hx m)
  tie _ _ hx hy d := congrArg₂ _ (h.tie hx hy d) (k.tie hx hy d)
  price j _ hx := by simpa only [add_zero] using (h.price j hx).mul (k.price j hx)

theorem scale {g : X → ι → A} (h : q.Keeps f) (k : q.Keeps g) :
    q.Keeps (fun x => f x • g x) :=
  pi (fun i => h.mul (k.apply i))

variable [RepsGroup A A']

theorem dot [Fintype ι] {f g : X → ι → A} (h : q.Keeps f) (k : q.Keeps g) :
    q.Keeps (fun x => f x ⬝ᵥ g x) :=
  sum (fun i _ => (h.apply i).mul (k.apply i))

theorem mv [Fintype ι] {f : X → Matrix κ ι A} {g : X → ι → A}
    (h : q.Keeps f) (k : q.Keeps g) :
    q.Keeps (fun x => f x *ᵥ g x) :=
  pi (fun i => (apply h i).dot k)

theorem matMul [Fintype ι] {ς : Type} {f : X → Matrix κ ι A} {g : X → Matrix ι ς A}
    (h : q.Keeps f) (k : q.Keeps g) :
    q.Keeps (fun x => f x * g x) :=
  matrix (fun i j => sum (fun _ _ => (h.entry i _).mul (k.entry _ j)))

end Keeps

end Bench

end

/-!
## The ticket band

Calibrating the model band in a sleeve with good screen geometry.
-/

section

open Solo SW.Rosen Head

variable [Zoom]

namespace Bench.Keeps

variable {X X' : Type} [Reps X X'] {q : Bench X}

theorem vec4 {a b : X → KC} {v : X → Fin 2 → KC}
    (h : q.Keeps a) (k : q.Keeps v) (l : q.Keeps b) :
    q.Keeps (fun x => vec (a x) (v x) (b x)) := by
  apply pi
  intro i
  fin_cases i
  · exact h
  · exact k.apply 0
  · exact k.apply 1
  · exact l

theorem metric4 {g : X → Sym KC} (h : q.Keeps g) :
    q.Keeps (fun x => metric (g x)) := by
  refine pi (fun i => ?_)
  fin_cases i
  · exact vec4 zero zero one.neg
  · exact vec4 zero (apply h 0) zero
  · exact vec4 zero (apply h 1) zero
  · exact vec4 one.neg zero zero

theorem mom4 {g : X → Sym KC} {v : X → Fin 2 → KC} {l : X → KC}
    (h : q.Keeps g) (k : q.Keeps v) (e : q.Keeps l) :
    q.Keeps (fun x => mom (g x) (v x) (l x)) := by
  refine e.scale (vec4 one k ((const _ (fun _ => ?_)).mul (k.dot (h.mv k))))
  rw [EE.half, map_inv₀, map_ofNat]
  zprice []

end Bench.Keeps

/-- Exercise the bands on arc probes staying in one width patch. -/
def stand (s : Solo.Scene) : Bench K4 where
  domain := s.D
  probe := {x | Arc x ∧ ∃ z ∈ s.D, Set.MapsTo x delta (patch s.R s.g z)}
  gold := True

section

variable {A A' : Type} [Prices A] [Arcs A] [Reps A A']
  {s : Solo.Scene} {f : K4 → A}

theorem keeps_stand (h : s.Gold f) (p : ∀ z ∈ s.D, Price 0 (f z)) :
    (stand s).Keeps f where
  lifts := h.lifts
  wave _ w _ := by
    obtain ⟨a,z,hz,hx⟩ := w
    exact h.width hz a hx
  tie _ _ _ _ e := e.elim
  price _ z hz := p z hz

theorem Bench.Keeps.gold (h : (stand s).Keeps f) (g : s.Good) : s.Gold f where
  width z hz _ hx m :=
    h.wave ⟨hx,z,hz,m⟩ (fun _ ht => g.slab.stable hz (m ht))
  lifts := h.lifts
  price _ hz := (h.price trivial hz).mono (neg_nonpos.mpr g.tariff.g_pos.le)

end

theorem dotGauge (v : SW.Vec KC) (x : KC) :
    v ⬝ᵥ gauge x = v 0 * x := by
  rw [dotProduct, Fin.sum_univ_four]
  simp [gauge, vec]

theorem sqSquare (g : Sym K) (v : K4) :
    SW.sq (metric (g.map (algebraMap K KC))) (fun i => (v i : KC)) =
      Roll.square g v := by
  simp [Roll.square, SW.sq, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
    metric, vec]
  ring

namespace Ticket

variable [Request] [Design] [Forecast] {m : Menu} [Pen.Press]
  {n : ℕ} (p : Ticket m n) {s : Solo.Scene} {b : Roll m K} {f : ℝ}

/-- Scene and geometry used to qualify a band. -/
structure Ready (b : Roll m K) (f : ℝ) (s : Solo.Scene) : Prop where
  reg : b.Register f
  bite : b.Bite f
  ink : b.Ink f
  scene : s.Good
  basis : (stand s).Keeps s.G
  screen {z} : z ∈ s.D →
    ∃ g, s.G z = Matrix.map g (algebraMap K KC) ∧ Price (Roll.tol m f) (g - 1)

theorem v_price (e : b.Ink f) (i) : Price 0 (p.v b i) :=
  fun j => ((e.vel _ _).apply j).ofK

theorem ref_price (e : b.Ink f) (i) : ExactPrice 0 (p.refHz b i) := by
  have k : ExactPrice 0 (p.sign i) := by
    rcases p.sign_cases i with v | v <;> rw [v] <;> zprice []
  unfold refHz
  zprice [k, e.ref p.pool (p.vert i)]

variable (u : Ready b f s)
include u

theorem keeps (I) : (stand s).Keeps (p.total b s I) :=
  Bench.Keeps.sum (fun i _ =>
    u.basis.mom4
      (.const _ fun _ => p.v_price u.ink i)
      (.const _ fun _ => (p.ref_price u.ink i).price))

theorem keeps_sq (I) : (stand s).Keeps ((p.band b s).sq s I) :=
  (p.keeps u I).dot (u.basis.metric4.mv (p.keeps u I))

variable (c : Hue m) {I : Finset (Fin n)}

include c in
theorem divisor (h : Solo.Virtual I) {z} (hz : z ∈ s.D) :
    ExactPrice 0 ((p.band b s).sq s I z) ∧
    ((p.hard I 0).exc = false → ExactPrice 0 (p.total b s I z 0)) := by
  refine ⟨⟨(p.keeps_sq u I).price trivial hz, ?_⟩, fun he =>
    ⟨((p.keeps u I).price trivial hz).apply 0, ?_⟩⟩
  · obtain ⟨g,hg,hg'⟩ := u.screen hz
    change Low 0 (SW.sq (metric (s.G z)) (p.total b s I z))
    rw [p.total_cast b _ _ _ hg, hg, sqSquare]
    exact (p.virtual g c u.ink u.reg u.bite hg' h).2.2.ofK
  · obtain ⟨g,hg,hg'⟩ := u.screen hz
    rw [p.total_cast b _ _ _ hg]
    exact ((p.virtual g c u.ink u.reg u.bite hg' h).2.1 he).ofK

include c in
theorem gauge_pair (h : Solo.Virtual I) {z} (hz : z ∈ s.D) :
    p.total b s I z ⬝ᵥ (p.band b s).gauge I z = 1 := by
  dsimp only [band]
  split
  · rw [dotProduct_smul]
    exact inv_mul_cancel₀ (p.divisor u c h hz).1.ne_zero
  · rename_i e
    rw [dotGauge]
    exact mul_inv_cancel₀ ((p.divisor u c h hz).2 (Bool.eq_false_iff.mpr e)).ne_zero

variable [ArcTheory]
include c

theorem keeps_iq (h : Solo.Virtual I) : (stand s).Keeps ((p.band b s).iq s I) :=
  (p.keeps_sq u I).inv (fun _ hz => (p.divisor u c h hz).1) (fun _ => le_rfl)

theorem keeps_gauge (h : Solo.Virtual I) : (stand s).Keeps ((p.band b s).gauge I) := by
  change (stand s).Keeps (fun z => if (p.hard I 0).exc then _ else _)
  cases e : (p.hard I 0).exc
  · exact .vec4 (((p.keeps u I).apply 0).inv
      (fun _ hz => (p.divisor u c h hz).2 e) (fun _ => le_rfl)) .zero .zero
  · exact (p.keeps_iq u c h).scale (u.basis.metric4.mv (p.keeps u I))

theorem bandGood : (p.band b s).Good s where
  scene := u.scene
  size := p.size
  v i := (p.v_price u.ink i).mono (neg_nonpos.mpr u.scene.tariff.g_pos.le)
  refHz i := (p.ref_price u.ink i).price.mono (neg_nonpos.mpr u.scene.tariff.g_pos.le)
  refHz_low i := (p.ref_price u.ink i).low.mono u.scene.tariff.g_pos.le
  conserve _ hz := by
    obtain ⟨g,hg,_⟩ := u.screen hz
    change p.total b s _ _ = 0
    rw [p.total_cast b _ _ _ hg, p.conserve g u.ink]
    exact funext fun _ => KC.ofK_zero
  gauge _ h := (p.keeps_gauge u c h).gold u.scene
  gauge_pair _ _ h hz := p.gauge_pair u c h hz
  iq _ h := (p.keeps_iq u c h).gold u.scene
  sq_ne _ _ h hz := (p.divisor u c h hz).1.ne_zero

end Ticket

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
