module

public import OAI.NumberTheory.BSD.C02.Mark.Spread

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Saturation

variable {I : Type*} {U : Ultrafilter I} {M : Type*} [AddCommMonoid M]

local notation "W" => WithBot (Cost U)

abbrev Book (U : Ultrafilter I) (M : Type*) [AddCommMonoid M] :=
  AddSubmonoid (M × WithBot (Cost U))

/-- Every offer in the book dominates the constraint `d`. -/
def Legal (d : M → W) (P : Book U M) : Prop :=
  ∀ ⦃x c⦄, (x,c) ∈ P → d x ≤ c

def Within (S : AddSubmonoid M) (P : Book U M) : Prop :=
  ∀ ⦃x c⦄, (x,c) ∈ P → x ∈ S

structure Saturated (d : M → W) (S : AddSubmonoid M) (P : Book U M) : Prop where
  legal : Legal d P
  reject {x c} (hx : x ∈ S) (h : (x,c) ∉ P) :
    ∃ k : ℕ, 0 < k ∧ ∃ y ∈ S, ∃ b, (y,b) ∈ P ∧ k • c + b < d (k • x + y)

variable {d : M → WithBot (Cost U)} {S : AddSubmonoid M} {P Q : Book U M}

private theorem saturated_of_max
    (h : Maximal (fun P : Book U M => Legal d P ∧ Within S P) P) :
    Saturated d S P := by
  refine ⟨h.1.1, ?_⟩
  intro x c hx hn
  let A := AddSubmonoid.closure ({(x,c)} : Set (M × W))
  have big : ¬ (Legal d (A ⊔ P) ∧ Within S (A ⊔ P)) := fun k =>
    hn ((le_sup_left.trans (h.2 k le_sup_right) : A ≤ P)
      (AddSubmonoid.subset_closure (Set.mem_singleton _)))
  have within : Within S (A ⊔ P) := by
    intro z a hza
    obtain ⟨u,hu,⟨y,b⟩,hy,e⟩ := AddSubmonoid.mem_sup.mp hza
    obtain ⟨k,rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hu
    cases e
    exact S.add_mem (S.nsmul_mem hx k) (h.1.2 hy)
  have il : ¬ Legal d (A ⊔ P) := fun l => big ⟨l,within⟩
  unfold Legal at il
  push Not at il
  obtain ⟨z,a,hza,lt⟩ := il
  obtain ⟨u,hu,⟨y,b⟩,hy,e⟩ := AddSubmonoid.mem_sup.mp hza
  obtain ⟨k,rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hu
  cases e
  refine ⟨k, ?_, y, h.1.2 hy,b,hy,lt⟩
  refine Nat.pos_of_ne_zero fun hk => lt.not_ge ?_
  simpa [hk] using h.1.1 hy

private theorem extend (leg : Legal d P) (h : Within S P) :
    ∃ Q, P ≤ Q ∧ Saturated d S Q := by
  have bound (c : Set (Book U M)) (h : c ⊆ {P | Legal d P ∧ Within S P})
      (hc : IsChain (· ≤ ·) c) (y) (hy : y ∈ c) :
      ∃ z ∈ {P | Legal d P ∧ Within S P}, ∀ v ∈ c, v ≤ z := by
    refine ⟨sSup c, ⟨?_, ?_⟩, fun _ hv => le_sSup hv⟩
    all_goals
      intro x a hx
      obtain ⟨_,hz,hx⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨y,hy⟩ hc.directedOn).mp hx
    · exact (h hz).1 hx
    · exact (h hz).2 hx
  obtain ⟨Q,le,max⟩ := zorn_le_nonempty₀ _ bound P ⟨leg,h⟩
  exact ⟨Q,le,saturated_of_max max⟩

theorem saturate (leg : Legal d P) (h : Within S P) :
    ∃ Q, P ≤ Q ∧ Saturated d S Q ∧ Saturated d ⊤ Q := by
  obtain ⟨Q,le,hq⟩ := extend leg h
  obtain ⟨R,le',hr⟩ := extend hq.legal (S := ⊤) (fun _ _ _ => AddSubmonoid.mem_top _)
  refine ⟨R,le.trans le',⟨hr.legal, ?_⟩,hr⟩
  intro x c hx hn
  obtain ⟨k,hk,y,hy,b,hb,lt⟩ := hq.reject hx (fun h => hn (le' h))
  exact ⟨k,hk,y,hy,b,le' hb,lt⟩

theorem Legal.bound (leg : Legal d P) {x y : M} {a b : W}
    (hx : (x,a) ∈ P) (hy : (y,b) ∈ P) (k : ℕ) :
    d (k • x + y) ≤ k • a + b :=
  leg (P.add_mem (P.nsmul_mem hx k) hy)

namespace Saturated

section Global

variable (h : Saturated d ⊤ P)
include h

theorem enter {x : M} {a : W}
    (hbe : ∀ k : ℕ, 0 < k → ∀ y b, (y,b) ∈ P → d (k • x + y) ≤ k • a + b) :
    (x,a) ∈ P := by
  by_contra hn
  obtain ⟨k,hk,y,-,b,hb,lt⟩ := h.reject (AddSubmonoid.mem_top _) hn
  exact lt.not_ge (hbe k hk y b hb)

theorem raise {x : M} {a b : W} (hx : (x,a) ∈ P) (hab : a ≤ b) :
    (x,b) ∈ P :=
  h.enter fun k _ _ _ hy =>
    (h.legal.bound hx hy k).trans (add_le_add (nsmul_le_nsmul_right hab k) le_rfl)

/-- Propagate through any comparison with a convex average plus a constant. -/
theorem mix {x y z : M} {a b : ℝ} {u v : W}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hy : (y,u) ∈ P) (hz : (z,v) ∈ P) (c : W)
    (hc : ∀ t, d (x + t) ≤ Cost.mixB a b (d (y + t)) (d (z + t)) + c) :
    (x,Cost.mixB a b u v + c) ∈ P := by
  apply h.enter
  intro k hk
  clear hk
  induction k with
  | zero =>
    intro t w ht
    simpa using h.legal ht
  | succ k ih =>
    intro t w ht
    rw [succ_nsmul', add_assoc]
    refine (hc _).trans ?_
    have hk {r e} (hr : (r,e) ∈ P) :
        d (r + (k • x + t)) ≤ e + (k • (Cost.mixB a b u v + c) + w) := by
      rw [add_left_comm r, add_left_comm e]
      exact ih (r+t) (e+w) (P.add_mem hr ht)
    refine (add_le_add (Cost.mixB_monotone ha hb (hk hy) (hk hz)) le_rfl).trans_eq ?_
    rw [Cost.mixB_translate hab, add_right_comm, succ_nsmul', ← add_assoc]

theorem propagate {x y : M} {u : W}
    (hy : (y,u) ∈ P) (c : W) (hc : ∀ t, d (x + t) ≤ d (y + t) + c) :
    (x,u + c) ∈ P := by
  have h := h.mix (x := x) zero_le_one le_rfl (add_zero _) hy hy c
  simpa only [Cost.mixB_self (add_zero _)] using h (by simpa only [Cost.mixB_self (add_zero _)])

/-- Topological closure in the real direction. -/
theorem of_eps {x : M} {a : W}
    (hε : ∀ ε : ℝ, 0 < ε → (x,a + ↑(Cost.real U ε)) ∈ P) :
    (x,a) ∈ P := by
  refine h.enter fun k hk y b hy => Cost.le_of_eps_wb fun ε he => ?_
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine (h.legal.bound (hε _ (div_pos he hk')) hy k).trans_eq ?_
  rw [smul_add, add_right_comm, ← WithBot.coe_nsmul, ← map_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ hk'.ne']

/-- A finite-excess offer ensures the lowest accepted cap exists. -/
theorem minimum (x : M) (finite : ∃ r : ℝ, (x,d x + ↑(Cost.real U r)) ∈ P) :
    ∃ a : W, (x,a) ∈ P ∧ ∀ b, (x,b) ∈ P → a ≤ b := by
  cases hx : d x with
  | bot =>
    obtain ⟨_,hr⟩ := finite
    rw [hx, WithBot.bot_add] at hr
    exact ⟨_,hr,fun _ _ => bot_le⟩
  | coe v =>
    let S := {r : ℝ | (x,↑(v + Cost.real U r)) ∈ P}
    have hn : S.Nonempty := by simpa [hx, Set.Nonempty, S] using finite
    have hb : BddBelow S := by
      refine ⟨0, fun r hr => ?_⟩
      have le : d x ≤ ↑(v + Cost.real U r) := h.legal hr
      rwa [hx, WithBot.coe_le_coe, le_add_iff_nonneg_right, Cost.real_nonneg] at le
    refine ⟨↑(v + Cost.real U (sInf S)), h.of_eps ?_, ?_⟩
    · intro ε he
      obtain ⟨r,hr,lt⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) he)
      refine h.raise hr ?_
      rw [← WithBot.coe_add, WithBot.coe_le_coe, add_assoc, ← map_add,
        add_le_add_iff_left, Cost.real_le_real]
      exact lt.le
    · intro b hub
      cases b with
      | bot =>
        have le := h.legal hub
        rw [hx] at le
        exact (WithBot.coe_ne_bot (le_bot_iff.mp le)).elim
      | coe c =>
        rw [WithBot.coe_le_coe]
        by_contra! lt
        obtain ⟨ε,he,lt⟩ := Cost.exists_pos_real_lt (sub_pos.mpr lt)
        apply (sub_lt_self (sInf S) he).not_ge
        refine csInf_le hb (h.raise hub ?_)
        rw [WithBot.coe_le_coe, map_sub, ← add_sub_assoc]
        exact (lt_sub_comm.mp lt).le

end Global
end Saturated

/-- Constraint laws, including multiplication by a zero array. -/
structure Raw (d : M → W) : Prop where
  unit : d 0 = 0
  super (x y : M) : d x + d y ≤ d (x + y)
  dead {x} (hx : d x = ⊥) (y : M) : d (x + y) = ⊥

theorem Raw.repeat_le (h : Raw d) (x : M) (n : ℕ) :
    n • d x ≤ d (n • x) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, h.unit]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (add_le_add ih le_rfl).trans (h.super ..)

private theorem strict_add {a b c e : W} (h : a < b) (k : c < e) :
    a + c < b + e :=
  lt_of_le_of_lt (add_le_add h.le le_rfl)
    ((WithBot.add_lt_add_iff_left (bot_le.trans_lt h).ne').mpr k)

private theorem strict_repeat {a b : W} (h : a < b) {n : ℕ} (hn : 0 < n) :
    n • a < n • b := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n _ ih =>
    rw [succ_nsmul, succ_nsmul]
    exact strict_add ih h

private theorem cross {A : Type*} [AddCommMonoid A] (a b c e : A) (k l : ℕ) :
    l • (k • a + c) + k • (l • b + e) =
      (k*l) • (a+b) + (l • c + k • e) := by
  simp only [smul_add, ← mul_smul, Nat.mul_comm l k]
  exact add_add_add_comm ..

/-- The complement of a globally saturated book is closed under addition. -/
theorem Saturated.reject_add (s : Saturated d ⊤ P) (h : Raw d)
    {x y : M} {a b : W} (hx : (x,a) ∉ P) (hy : (y,b) ∉ P) :
    (x+y,a+b) ∉ P := by
  intro hxy
  obtain ⟨k,hk,u,-,c,hc,hx⟩ := s.reject (AddSubmonoid.mem_top _) hx
  obtain ⟨l,hl,v,-,e,he,hy⟩ := s.reject (AddSubmonoid.mem_top _) hy
  have bad := (strict_add ((strict_repeat hx hl).trans_le (h.repeat_le ..))
    ((strict_repeat hy hk).trans_le (h.repeat_le ..))).trans_le (h.super ..)
  rw [cross, cross] at bad
  exact bad.not_ge (s.legal.bound hxy (P.add_mem (P.nsmul_mem hc _) (P.nsmul_mem he _)) _)

def Affordable (d : M → W) (P : Book U M) : Prop :=
  ∀ x, ∃ r : ℝ, (x,d x + ↑(Cost.real U r)) ∈ P

/-- A function of minima for the saturated book. -/
structure Cleared (d : M → W) (P : Book U M) (q : M → W) : Prop where
  raw : Raw d
  sat : Saturated d ⊤ P
  mem (x : M) : (x,q x) ∈ P
  min {x a} : (x,a) ∈ P → q x ≤ a

theorem Saturated.clear (s : Saturated d ⊤ P) (h : Raw d) (a : Affordable d P) :
    ∃ q, Cleared d P q := by
  choose q hm hlo using fun x => s.minimum x (a x)
  exact ⟨q,h,s,hm,hlo _ _⟩

namespace Cleared

variable {q : M → WithBot (Cost U)} (h : Cleared d P q)
include h

theorem cover (x : M) : d x ≤ q x :=
  h.sat.legal (h.mem x)

theorem unit : q 0 = 0 :=
  le_antisymm (h.min P.zero_mem) (h.raw.unit.symm.trans_le (h.cover 0))

theorem no {x : M} {c : W} (hc : c < q x) : (x,c) ∉ P :=
  fun hxc => hc.not_ge (h.min hxc)

theorem add (x y : M) : q (x+y) = q x + q y := by
  refine le_antisymm (h.min (P.add_mem (h.mem x) (h.mem y))) ?_
  cases hx : q x
  · simp
  cases hy : q y
  · simp
  refine Cost.le_of_eps_wb fun ε he => ?_
  let c : W := ↑(Cost.real U (-(ε/2)))
  have cn : Cost.real U (-(ε/2)) < 0 := by
    rw [map_neg, neg_lt_zero, Cost.real_pos]
    exact half_pos he
  have cx : q x + c < q x := by rw [hx]; exact WithBot.coe_lt_coe.mpr (add_lt_of_neg_right _ cn)
  have cy : q y + c < q y := by rw [hy]; exact WithBot.coe_lt_coe.mpr (add_lt_of_neg_right _ cn)
  have lt : q x + c + (q y + c) < q (x+y) :=
    lt_of_not_ge fun le => h.sat.reject_add h.raw (h.no cx) (h.no cy)
      (h.sat.raise (h.mem _) le)
  refine le_trans ?_ (add_le_add lt.le le_rfl)
  rw [← hx, ← hy, add_add_add_comm (q x) c, add_assoc]
  simp only [c, ← WithBot.coe_add, ← map_add, ← neg_add, add_halves, neg_add_cancel,
    map_zero, WithBot.coe_zero, add_zero, le_refl]

theorem mix {x y z : M} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (c : W) (hc : ∀ t, d (x + t) ≤ Cost.mixB a b (d (y + t)) (d (z + t)) + c) :
    q x ≤ Cost.mixB a b (q y) (q z) + c :=
  h.min (h.sat.mix ha hb hab (h.mem y) (h.mem z) c hc)

theorem congr {x y : M} (he : ∀ t, d (x + t) = d (y + t)) :
    q x = q y := by
  have le {x y : M} (hle : ∀ t, d (x + t) ≤ d (y + t)) : q x ≤ q y :=
    (h.min (h.sat.propagate (h.mem y) 0 (fun t => by simpa using hle t))).trans_eq (add_zero _)
  exact le_antisymm (le fun t => (he t).le) (le fun t => (he t).ge)

theorem factor (x : M) (he : ∀ t, d (x + t) = d x + d t) :
    q x = d x :=
  le_antisymm ((h.min (h.sat.propagate (show (0,0) ∈ P from P.zero_mem) (d x)
    (fun t => by rw [he, zero_add, add_comm]))).trans_eq (zero_add _)) (h.cover _)

theorem bot_iff (x : M) : q x = ⊥ ↔ d x = ⊥ :=
  ⟨fun hx => le_bot_iff.mp ((h.cover x).trans_eq hx),
    fun hx => (h.factor x (fun t => by rw [h.raw.dead hx, hx, WithBot.bot_add])).trans hx⟩

theorem witness (localSat : Saturated d S P)
    {x : M} (hx : x ∈ S) {c : W} (hc : c < q x) :
    ∃ k : ℕ, 0 < k ∧ ∃ y ∈ S, q y ≠ ⊥ ∧
      ∀ m : ℕ, (k*m) • c + m • q y ≤ d ((k*m) • x + m • y) := by
  obtain ⟨k,hk,y,hy,_,hb,lt⟩ := localSat.reject hx (h.no hc)
  refine ⟨k,hk,y,hy, ?_, fun m => ?_⟩
  · intro hz
    rw [add_comm (k • x), h.raw.dead ((h.bot_iff y).mp hz)] at lt
    exact lt.not_ge bot_le
  · rw [Nat.mul_comm, mul_smul, mul_smul, ← smul_add, ← smul_add]
    refine le_trans ?_ (h.raw.repeat_le ..)
    exact nsmul_le_nsmul_right ((add_le_add le_rfl (h.min hb)).trans lt.le) m

end Cleared

/-! ## Generating a book by a family of offers -/

variable {X Y : Type*}

/-- Closing under finite lists (multisets) of offers, represented by finite families. -/
def spanBook (m : X → M) (v : X → W) : Book U M where
  carrier := {z | ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (f : J → X),
    z = (∑ j, m (f j), ∑ j, v (f j))}
  zero_mem' := ⟨Empty, inferInstance, inferInstance, Empty.elim, by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨J,_,_,f,rfl⟩ ⟨L,_,_,g,rfl⟩
    exact ⟨J ⊕ L, inferInstance, inferInstance, Sum.elim f g, by simp⟩

theorem span_mem (m : X → M) (v : X → W) (x : X) :
    (m x, v x) ∈ spanBook m v :=
  ⟨Unit, inferInstance, inferInstance, fun _ => x, by simp⟩

theorem within_span {m : X → M} {v : X → W} (h : ∀ x, m x ∈ S) :
    Within S (spanBook m v) := by
  rintro _ _ ⟨J,_,_,f,e⟩
  cases e
  exact S.sum_mem (fun _ _ => h _)

theorem Within.sup (h : Within S P) (k : Within S Q) :
    Within S (P ⊔ Q) := by
  intro x c hxc
  obtain ⟨⟨_,_⟩,hx,⟨_,_⟩,hy,e⟩ := AddSubmonoid.mem_sup.mp hxc
  cases e
  exact S.add_mem (h hx) (k hy)

theorem legal_span {m : X → M} {v : X → W}
    (h : ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → X),
      d (∑ j, m (f j)) ≤ ∑ j, v (f j)) :
    Legal d (spanBook m v) := by
  rintro _ _ ⟨J,_,_,f,e⟩
  cases e
  exact h J f

theorem legal_span_sup {m : X → M} {v : X → W} {n : Y → M} {w : Y → W}
    (h : ∀ (J L : Type) [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
      (f : J → X) (g : L → Y),
      d ((∑ j, m (f j)) + ∑ l, n (g l)) ≤ (∑ j, v (f j)) + ∑ l, w (g l)) :
    Legal d (spanBook m v ⊔ spanBook n w) := by
  intro x c hxc
  obtain ⟨_,⟨J,_,_,f,rfl⟩,_,⟨L,_,_,g,rfl⟩,e⟩ := AddSubmonoid.mem_sup.mp hxc
  cases e
  exact h J L f g

end OAI.NumberTheory.BSD.C02.Saturation
