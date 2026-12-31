module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAInstruments

/-!
# Primitive action coefficients

ADS jfabric, jbelt, janchor; F E. Single stations; Penrose coordinates;
the actual density and Lagrangian in `K`.

A **combat** is the calculation behind a primitive coefficient with one
variable per leaf. Each leaf is in slope normalization; some of the
intermediate profiles can be skipped (`live` mask) as needed to isolate
a pole term in quartic interactions. `signal` and `test` are two readouts;
under the combat hypotheses these are action coefficients (`test` includes
a marked variation).

A **minority** is half the subsets of leaves. Cut the calculation to the
minority to get fields which are local in wave front space at ordinary
events. In the presence of poles, it matters which minority we take! For
example, we can keep the expensive pole profile of a pair on the minority
side and drop its complement: there's no term with two large factors.

This file has vocabulary, elementary lemmas, and the API for passing
to action readouts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

/-! ## Euler density and Lagrangian -/

namespace Rest

variable [Zoom] {σ : Type} [Finite σ] (G : Rest)

/-- Station bookkeeping data for a metric `g` with degree-zero term `G.gc`,
cosmological constant series `lam`. -/
def post (lam : Series σ KC) (g : Series σ MF) (X : K4) : Invoice.File σ KC
  | .metric a => ⟨fun I => jet4 (g I) X a⟩
  | .aux _ => 0
  | .lam => lam
  | .vol => Series.C (G.mu X)
  | .di => Series.C (G.gc X).det⁻¹

/-- Euler density. -/
def scrap (lam : Series σ KC) (g : Series σ MF) : Series σ MF :=
  ⟨fun I X => Matrix.of fun i j => (G.post lam g X).density i j I⟩

/-- Lagrangian. -/
def paper (lam : Series σ KC) (g : Series σ MF) : Series σ (K4 → KC) :=
  ⟨fun I X => (G.post lam g X).lagr I⟩

def rate : Series σ KC := Series.C (G.lam : KC)

/-- Euler density at fixed cosmological constant. -/
abbrev hit := G.scrap (σ := σ) G.rate

/-- Lagrangian at fixed cosmological constant. -/
abbrev bill := G.paper (σ := σ) G.rate

theorem post_head {g : Series σ MF} (h : g 0 = G.gc) (X : K4) (a : Invoice.Port) :
    G.post G.rate g X a 0 = G.base X a := by
  cases a <;> simp [post, rate, h, base, Invoice.base]

theorem post_pos (g : Series σ MF) (X : K4) {I : MI σ} (h : I ≠ 0) (a : Invoice.Port) :
    G.post G.rate g X a I = Invoice.base 0 0 0 (jet4 (g I) X) a := by
  classical
  cases a <;> simp [post, rate, Series.C_apply, h, Invoice.base]

theorem post_congr {p q : Series σ KC} {u v : Series σ MF} {I : MI σ}
    (h : p I = q I) (hu : u I = v I) (X : K4) (a : Invoice.Port) :
    G.post p u X a I = G.post q v X a I := by
  cases a <;> simp [post, hu, h]

theorem scrap_congr {p q : Series σ KC} {u v : Series σ MF} {I : MI σ}
    (h : ∀ J, J ≤ I → p J = q J) (hu : ∀ J, J ≤ I → u J = v J) :
    G.scrap p u I = G.scrap q v I := by
  ext X i j : 2
  exact (Invoice.density I i j).congr (fun J l a _ => G.post_congr (h J l) (hu J l) X a)

theorem paper_congr {p q : Series σ KC} {u v : Series σ MF} {I : MI σ}
    (h : ∀ J, J ≤ I → p J = q J) (hu : ∀ J, J ≤ I → u J = v J) :
    G.paper p u I = G.paper q v I := by
  funext X
  exact (Invoice.lagr I).congr (fun J l a _ => G.post_congr (h J l) (hu J l) X a)

theorem hit_congr {u v : Series σ MF} {I : MI σ} (hu : ∀ J, J ≤ I → u J = v J) :
    G.hit u I = G.hit v I := G.scrap_congr (fun _ _ => rfl) hu

theorem bill_congr {u v : Series σ MF} {I : MI σ} (hu : ∀ J, J ≤ I → u J = v J) :
    G.bill u I = G.bill v I := G.paper_congr (fun _ _ => rfl) hu

variable {G}

theorem Valid.hit_basis (hG : G.Valid) {u : Series σ MF} (h : u 0 = G.gc) (a : σ) :
    G.hit u (MI.basis a) = G.L (u (MI.basis a)) := by
  ext X i j : 2
  refine Invoice.density_basis (G.post_head h X) (G.post_pos u X (MI.basis_ne_zero a))
    (inv_mul_cancel₀ ?_) ((hG.sym X).map _) i j
  change (G.gc X).det ≠ 0
  unfold gc
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).mpr (hG.neg X).ne

end Rest

namespace Det

/-! ## Square-free indices -/

/-- Variables: a mark (`none`) and one per leg (`some i`). -/
abbrev Code (ι : Type) := MI (Option ι)

variable {ι : Type}

/-- One leaf. -/
abbrev leg (i : ι) : Code ι := MI.basis (some i)

/-- The mark. -/
abbrev mark : Code ι := MI.basis none

/-- All leaves. -/
def war : Code ι
  | none => 0
  | some _ => 1

/-- All leaves with the mark. -/
def bout : Code ι := war + mark

/-- A nonempty, proper subset. -/
def Active (I : Code ι) : Prop := I ≠ 0 ∧ I < war

/-- Subset as a monomial degree. -/
def code (s : Finset ι) : Code ι := ∑ i ∈ s, leg i

namespace Code

variable {I : Code ι}

theorem none_eq_zero (h : I ≤ war) : I none = 0 := Nat.eq_zero_of_le_zero (h none)

theorem leg_le_war (i : ι) : leg i ≤ war :=
  MI.basis_le_iff.mpr (by simp [war])

theorem exists_leg_le (h : I ≤ war) (h₀ : I ≠ 0) : ∃ i, leg i ≤ I := by
  obtain ⟨_ | i, hi⟩ := MI.exists_basis_le h₀
  · have := MI.basis_le_iff.mp (hi.trans h)
    exact (lt_irrefl (0 : ℕ) this).elim
  · exact ⟨i, hi⟩

theorem war_le_bout : war ≤ (bout : Code ι) := le_self_add

theorem mark_le_bout : mark ≤ (bout : Code ι) := le_add_self

theorem bout_apply (a : Option ι) : bout a = 1 := by
  classical
  cases a <;> simp [bout, war, mark, MI.basis_apply]

theorem cases_bout (h : I ≤ bout) : I ≤ war ∨ ∃ J ≤ war, I = J + mark := by
  by_cases e : 0 < I none
  · have ge : mark ≤ I := MI.basis_le_iff.mpr e
    have he := tsub_add_cancel_of_le ge
    rw [← he] at h
    exact .inr ⟨_, le_of_add_le_add_right h, he.symm⟩
  · refine .inl ?_
    rintro (_ | i)
    · exact le_of_not_gt e
    · simpa [bout_apply, war] using h (some i)

@[simp] theorem code_empty : code (∅ : Finset ι) = 0 := Finset.sum_empty

@[simp] theorem code_singleton (i : ι) : code {i} = leg i := Finset.sum_singleton ..

theorem code_union [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t) :
    code (s ∪ t) = code s + code t := Finset.sum_union h

theorem code_insert [DecidableEq ι] {s : Finset ι} {i : ι} (h : i ∉ s) :
    code (insert i s) = leg i + code s := Finset.sum_insert h

theorem code_none (s : Finset ι) : code s none = 0 := by
  classical
  simp [code, leg, MI.basis_apply]

theorem code_some [DecidableEq ι] (s : Finset ι) (i : ι) :
    code s (some i) = if i ∈ s then 1 else 0 := by
  simp [code, leg, MI.basis_apply]

theorem leg_le_code (i : ι) (s : Finset ι) : leg i ≤ code s ↔ i ∈ s := by
  classical
  by_cases h : i ∈ s <;> simp [leg, code_some, h]

theorem code_le_war (s : Finset ι) : code s ≤ war := by
  classical
  rintro (_|i)
  · rw [code_none]
    exact Nat.zero_le _
  · rw [code_some, war]
    split <;> simp

theorem code_le_code {s t : Finset ι} : code s ≤ code t ↔ s ⊆ t := by
  refine ⟨fun h i hi => (leg_le_code ..).mp (((leg_le_code ..).mpr hi).trans h), ?_⟩
  exact fun h => Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => zero_le

@[simp] theorem code_univ [Fintype ι] : code (Finset.univ : Finset ι) = war := by
  classical
  apply funext; rintro (_ | i)
  · exact code_none _
  · simp [code_some, war]

variable [Finite ι]

theorem code_letters : code (MI.letters ι) = war :=
  @code_univ _ (Fintype.ofFinite _)

/-- Leaf set of a degree. -/
def leaves (I : Code ι) : Finset ι :=
  (MI.letters ι).filter fun i => 0 < I (some i)

theorem mem_leaves {i : ι} : i ∈ I.leaves ↔ leg i ≤ I := by simp [leaves, leg]

theorem leaves_mono {J : Code ι} (h : I ≤ J) : I.leaves ⊆ J.leaves :=
  fun _ hi => mem_leaves.mpr ((mem_leaves.mp hi).trans h)

@[simp] theorem leaves_code (s : Finset ι) : (code s).leaves = s :=
  Finset.ext fun i => mem_leaves.trans (leg_le_code i s)

@[simp] theorem leaves_leg (i : ι) : (leg i).leaves = {i} :=
  code_singleton i ▸ leaves_code _

theorem code_leaves (h : I ≤ war) : code I.leaves = I := by
  classical
  apply funext
  rintro (_ | i)
  · rw [code_none, none_eq_zero h]
  · have : I (some i) ≤ 1 := h (some i)
    rw [code_some]
    simp only [mem_leaves, leg, MI.basis_le_iff]
    split <;> omega

theorem leaves_complement [DecidableEq ι] (h : I ≤ war) :
    (war - I).leaves = MI.letters ι \ I.leaves := by
  ext i
  have : I (some i) ≤ 1 := h (some i)
  rw [Finset.mem_sdiff, and_iff_right (MI.mem_letters i)]
  simp only [mem_leaves, leg, MI.basis_le_iff]
  change 0 < 1 - I (some i) ↔ _
  omega

@[simp] theorem size_code (s : Finset ι) : (code s).size = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih => rw [code_insert h, MI.size_add, ih, Finset.card_insert_of_notMem h,
      leg, MI.size_basis, add_comm]

theorem size_war : (war : Code ι).size = Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [← code_univ, size_code, Finset.card_univ, Nat.card_eq_fintype_card]

theorem eq_leg (h : I ≤ war) (hsize : I.size = 1) : ∃ i, I = leg i := by
  obtain ⟨i, hi⟩ := exists_leg_le h (MI.size_pos.mp (hsize.symm ▸ Nat.zero_lt_one))
  exact ⟨i, (MI.eq_of_le_size hi (by simp [hsize, leg])).symm⟩

end Code

open Code

namespace Active

variable {I : Code ι}

theorem le (h : Active I) : I ≤ war := h.2.le

theorem co (h : Active I) : Active (war - I) :=
  ⟨fun hn => h.2.not_ge (tsub_eq_zero_iff_le.mp hn), MI.sub_lt h.le h.1⟩

end Active

/-! ## Minority subsets -/

/-- Takes one side for each complementary pair; downward closed. It is
the *minority* that we **keep**, so all singleton leaves are required
to be on this side. -/
structure Minority (lo : Code ι → Prop) : Prop where
  leaf (i : ι) : lo (leg i)
  down {I J} : I ≤ J → lo J → lo I
  split {I : Code ι} : Active I → (lo I ↔ ¬lo (war - I))

/-- Minority by principal count. -/
def small {N : ℕ} (I : Code (Quire N)) : Prop := Quire.count I.leaves ≤ 2

@[simp] theorem small_code {N : ℕ} (s : Finset (Quire N)) :
    small (code s) ↔ Quire.count s ≤ 2 := by simp [small]

theorem minority_small {N : ℕ} : Minority (small (N := N)) where
  leaf i := by
    simp only [small, leaves_leg, Quire.count, Finset.mem_singleton]
    cases i <;> simp [Finset.filter_eq']
  down h h' := by
    refine le_trans (Finset.card_le_card ?_) h'
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, leaves_mono h hi.2⟩
  split {I} h := by
    rw [small, small, leaves_complement h.le]
    simp only [Quire.count, Finset.mem_sdiff, MI.mem_letters, true_and]
    have he := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => Sum.inl i ∈ I.leaves)
    rw [Finset.card_univ, Fintype.card_fin] at he
    omega

/-! ## Combat -/

variable [Zoom]

/-- A metric series in leaves and mark. -/
abbrev Duel (ι : Type) := Series (Option ι) MF

def Neutral (l : Label) : Prop := l.1 = 0 ∧ IntK l.2

/-- Specification of one interaction. -/
structure Battle (ι : Type) where
  t : Keyboard
  n : ι → Note
  live : Code ι → Prop

namespace Battle

/-- Interaction with all intermediates on. -/
def full (t : Keyboard) (n : ι → Note) : Battle ι := ⟨t, n, fun _ => True⟩

variable (B : Battle ι)

abbrev X (i : ι) := B.t.X (B.n i)
abbrev pin (i : ι) := B.t.pin (B.n i)
abbrev d (i : ι) := B.t.d (B.n i)
abbrev a (H : MF) (i : ι) := B.t.a H (B.t.reed (B.n i))

structure Duty : Prop where
  size : 3 ≤ Nat.card ι
  lives (i : ι) : B.live (leg i)
  co {I} : Active I → (B.live I ↔ B.live (war - I))

theorem duty_full (t : Keyboard) (n : ι → Note) (h : 3 ≤ Nat.card ι) :
    (full t n).Duty := ⟨h, fun _ => trivial, fun _ => Iff.rfl⟩

/-- Basic requirements on a battle. No hard band requirements. -/
structure Legal : Prop extends B.Duty where
  valid : B.t.G.Valid
  profile (i : ι) : Profile (B.n i).lab (B.pin i)
  solves (i : ι) : B.t.G.Solution (B.n i).lab (B.pin i) 0 1 (B.X i) (B.d i)

variable [Finite ι]

/-- Total leaf label. -/
def topLabel : Label :=
  ∑ i ∈ MI.letters ι, (B.n i).lab

/-- Stationary total label, i.e., we are not probing a fast frequency. -/
def Still : Prop := Neutral B.topLabel

def freq : Option ι → Label
  | some i => (B.n i).lab
  | none => -B.topLabel

def label (I : Code ι) := MI.weight B.freq I

/-- Indices (among active, live ones) where we need the unpinned inversion. -/
def free (I : Code ι) : Prop :=
  2 ≤ I.size ∧ (B.Still → 2 ≤ (war - I).size)

open Classical in
/-- Action coefficient; zeroed out at nonstationary frequency. -/
def signal (g : Duel ι) : KC :=
  if B.Still then pave (B.t.G.bill g war) else 0

/-- Readout on test H. Includes normalization counterterms. -/
def test (g : Duel ι) (H : MF) : KC :=
  couple H (B.t.G.hit g war) + (∑ i ∈ MI.letters ι, B.a H i) * B.signal g

open Classical in
/-- The marked leaf. -/
def response (H : MF) (i : ι) : MF :=
  if B.Still then B.t.XVar H (B.n i) else B.t.XBeat H (B.n i)

@[simp] theorem label_zero : B.label 0 = 0 := MI.weight_zero _
@[simp] theorem label_add (I J) : B.label (I + J) = B.label I + B.label J :=
  MI.weight_add ..
@[simp] theorem label_leg (i : ι) : B.label (leg i) = (B.n i).lab :=
  MI.weight_basis B.freq _
@[simp] theorem label_mark : B.label mark = -B.topLabel := MI.weight_basis B.freq _

theorem label_code (s : Finset ι) : B.label (code s) = ∑ i ∈ s, (B.n i).lab := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => rw [code_insert h, label_add, label_leg, ih, Finset.sum_insert h]

@[simp] theorem label_war : B.label war = B.topLabel := by
  rw [← code_letters, label_code]; rfl

@[simp] theorem label_bout : B.label bout = 0 := by simp [bout]

theorem label_compl {I : Code ι} (h : I ≤ war) :
    B.label (war - I) = B.topLabel - B.label I := by
  rw [eq_sub_iff_add_eq, ← label_add, tsub_add_cancel_of_le h, label_war]

theorem label_mark_eq {I : Code ι} (h : I ≤ war) :
    B.label (I + mark) = -B.label (war - I) := by
  rw [label_add, label_mark, label_compl _ h, neg_sub, sub_eq_add_neg]

variable {B}

/-- Trichotomy on active indices. -/
theorem cases_active (B : Battle ι) {I : Code ι} (h : Active I) :
    (∃ i, I = leg i) ∨ (B.Still ∧ ∃ i, I = war - leg i) ∨ B.free I := by
  by_cases h₁ : I.size = 1
  · exact .inl (eq_leg h.le h₁)
  right
  have := MI.size_pos.mpr h.1
  by_cases hs : B.Still
  · by_cases h₂ : (war - I).size = 1
    · obtain ⟨i, hi⟩ := eq_leg h.co.le h₂
      exact .inl ⟨hs, i, by rw [← hi, tsub_tsub_cancel_of_le h.le]⟩
    · have := MI.size_pos.mpr h.co.1
      right
      constructor <;> omega
  · exact .inr ⟨by omega, fun e => (hs e).elim⟩

theorem Duty.leaf (h : B.Duty) (i : ι) : Active (leg i) := by
  refine ⟨MI.basis_ne_zero _, lt_of_le_of_ne (leg_le_war i) ?_⟩
  intro e
  have := congrArg MI.size e
  rw [leg, MI.size_basis, size_war] at this
  have := h.size
  omega

end Battle

omit [Zoom] in
theorem Minority.compl_size [Finite ι] {lo : Code ι → Prop} (h : Minority lo)
    {I : Code ι} (hi : Active I) (hlo : lo I) : 2 ≤ (war - I).size := by
  have hp := MI.size_pos.mpr hi.co.1
  by_contra! hs
  obtain ⟨i, he⟩ := eq_leg hi.co.le (by omega)
  exact (h.split hi).mp hlo (he.symm ▸ h.leaf i)

variable [Finite ι]

/-- Baseline combat. At stationary total frequency we impose a
complementary pin: the solution has observation zero, but is allowed
an equation residual in the slot. -/
structure Combat (B : Battle ι) (g : Duel ι) : Prop where
  head : g 0 = B.t.G.gc
  profile (I) : Active I → Profile (B.label I) (g I)
  light (I) : Active I → Light (g I)
  forget (I) : I ≠ 0 → ¬(Active I ∧ B.live I) → g I = 0
  leaf (i) : g (leg i) = B.X i
  quiet (i) : B.Still → couple (B.pin i) (g (war - leg i)) = 0
  flag (i) : B.Still →
    ∃ z : KC, keepOff 1 (B.t.G.hit g (war - leg i)) = z • bar (B.pin i)
  solves (I) : Active I → B.live I → B.free I → keepOff 1 (B.t.G.hit g I) = 0

/-! ## Integrated action variation -/

/-- Regular, symmetric and correctly labelled perturbation field.
Unlike `Profile`, this need not have bounded support. -/
structure Wear (l : Label) (u : MF) : Prop where
  reg : Reg u
  flo : Flo l u
  sym : SymF u

/-- Integrated Euler identity. All assumptions on positive
coefficients need only be checked for nonzero coefficients. Shortness
in the total degree comes from following the variable `b`.

To get the identity, vary by multiplying each coefficient by its
`i`-degree. This acts as a derivation, preserving degree. Hence one
can integrate at the balanced degree `m`, dropping the divergence
there (boundary vector invariant and with bounded support in x).
-/
structure ActionRule (G : Rest) : Prop where
  euler {σ : Type} [Finite σ] (l : σ → Label) (g : Series σ MF)
      (m : MI σ) (b i : σ) :
    g 0 = G.gc →
    (∀ I, I ≠ 0 → g I ≠ 0 → Wear (MI.weight l I) (g I)) →
    (∀ I, 0 < I b → g I ≠ 0 → Short (g I)) →
    Neutral (MI.weight l m) →
    0 < m b →
    m i • pave (G.bill g m) = ∑ I ∈ m.box, I i • couple (g I) (G.hit g (m - I))

/-- Pairing conveniences. -/
structure PairRules : Prop where
  off {u : MF} : Light u → ∀ v, couple u v = couple u (keepOff 1 v)
  zero (u : MF) : couple u 0 = 0
  symm (u v : MF) : couple u v = couple v u

  smul {l m} {u v : MF} : Profile l u → Profile m v →
    ∀ z : KC, couple u (z • v) = z * couple u v
  bar_profile {l} {v : MF} : Profile l v → Profile (-l) (bar v)

/-- Formal action variation. -/
class CombatTheory : Prop where
  action [Zoom] {G : Rest} : G.Valid → ActionRule G
  pair [Zoom] : PairRules
  trio [Zoom] {G : Rest} : G.Valid → ∀ {l m n u v w},
    Wear l u → Wear m v → Wear n w → Neutral (l+m+n) →
    (Short u ∨ Short v ∨ Short w) →
      G.trio u v w = G.trio v w u

namespace Combat

variable {B : Battle ι} {g : Duel ι}

theorem active (C : Combat B g) {I} (h : I ≠ 0) (hne : g I ≠ 0) :
    Active I ∧ B.live I := by
  by_contra h'
  exact hne (C.forget I h h')

theorem wear (C : Combat B g) (I) (h : I ≠ 0) (hne : g I ≠ 0) :
    Wear (B.label I) (g I) :=
  let hi := (C.active h hne).1
  let hp := C.profile I hi
  ⟨hp.reg, hp.flo, (C.light I hi).sym⟩

theorem hit_leaf (C : Combat B g) (h : B.Legal) (j : ι) :
    keepOff 1 (B.t.G.hit g (leg j)) = (B.d j : KC) • B.pin j := by
  rw [h.valid.hit_basis C.head, C.leaf]
  simpa only [add_zero] using (h.solves j).eqn

variable [CombatTheory]

open CombatTheory

/-- Non-leaf pairs in the Euler sum vanish. -/
theorem null_pair (C : Combat B g) (h : B.Legal) (hs : B.Still)
    {I} (hI : I ≤ war) (hz : I ≠ 0) (hleaf : ∀ j, I ≠ leg j) :
    couple (g I) (B.t.G.hit g (war - I)) = 0 := by

  by_cases hne : g I = 0
  · rw [pair.symm, hne, pair.zero]
  obtain ⟨ha, hl⟩ := C.active hz hne
  rw [pair.off (C.light I ha)]
  rcases B.cases_active ha.co with ⟨j, e⟩ | ⟨_, j, e⟩ | hf
  · rw [e, C.hit_leaf h, pair.smul (C.profile I ha) (h.profile j),
        pair.symm]
    have eq : I = war - leg j := by rw [← e, tsub_tsub_cancel_of_le hI]
    rw [eq, C.quiet j hs, mul_zero]
  · apply (hleaf j ?_).elim
    rw [← tsub_tsub_cancel_of_le hI, e, tsub_tsub_cancel_of_le (leg_le_war j)]
  · rw [C.solves _ ha.co ((h.co ha).mp hl) hf, pair.zero]

/-- Secular coefficient equals action. -/
theorem sec (C : Combat B g) (h : B.Legal) (hs : B.Still) (i : ι) :
    couple (B.X i) (B.t.G.hit g (war - leg i)) = B.signal g := by
  symm
  rw [Battle.signal, ite_eq_left hs]
  have hs' : Neutral (B.label war) := by rwa [Battle.label_war]
  have short I (hp : 0 < I (some i)) (hne : g I ≠ 0) : Short (g I) := by
    have hI : I ≠ 0 := by rintro rfl; exact lt_irrefl 0 hp
    exact (C.profile I (C.active hI hne).1).short
  have he := (action h.valid).euler B.freq g war (some i) (some i) C.head C.wear short hs'
    Nat.one_pos
  rw [show war (some i) = 1 from rfl, one_smul] at he
  rw [he, Finset.sum_eq_single_of_mem (leg i) (MI.mem_box.mpr (leg_le_war i))]
  · rw [C.leaf, leg, MI.basis_self, one_smul]
  · intro I hI hne
    by_cases hz : I (some i) = 0
    · rw [hz, zero_smul]
    rw [C.null_pair h hs (MI.mem_box.mp hI) ?_ ?_, smul_zero]
    · rintro rfl; exact hz rfl
    rintro j rfl
    by_cases hij : i = j
    · subst i; exact hne rfl
    · exact hz (MI.basis_ne (by simpa using hij))

/-- Residual on the complementary leaf. For a fast total
frequency, both sides must be zero. -/
theorem identifies (C : Combat B g) (h : B.Legal) (i : ι) :
    keepOff 1 (B.t.G.hit g (war - leg i)) = B.signal g • bar (B.pin i) := by
  by_cases hs : B.Still
  · obtain ⟨z, he⟩ := C.flag i hs
    have ho : couple (bar (B.pin i)) (B.X i) = 1 := (h.solves i).obs
    rw [← C.sec h hs i, pair.off (h.solves i).light, he,
      pair.smul (h.solves i).profile (pair.bar_profile (h.profile i)), pair.symm, ho, mul_one]
  · rw [Battle.signal, ite_eq_right hs, zero_smul]
    have ha := h.toDuty.leaf i
    refine C.solves _ ha.co ((h.co ha).mp (h.lives i)) ⟨?_, fun h' => (hs h').elim⟩
    have he := congrArg MI.size (tsub_add_cancel_of_le ha.le)
    rw [MI.size_add, leg, MI.size_basis, size_war] at he
    have := h.size
    rw [leg]
    omega

/-- Read off the scalar version. -/
theorem identifies_scalar (C : Combat B g) (h : B.Legal) (i : ι) (z : KC)
    (he : keepOff 1 (B.t.G.hit g (war - leg i)) = z • bar (B.pin i)) :
    z = B.signal g := by
  have hpair (a : KC) : couple (B.X i) (a • bar (B.pin i)) = a := by
    have ho : couple (bar (B.pin i)) (B.X i) = 1 := (h.solves i).obs
    rw [pair.smul (h.solves i).profile (pair.bar_profile (h.profile i)), pair.symm, ho, mul_one]
  rw [← hpair z, ← he, C.identifies h i, hpair]

end Combat

/-! ## Hard combats -/

variable [Request] [Design] [Forecast]

namespace Battle

/-- Setup for solving a combat in hard bands. -/
structure Ready (B : Battle ι) (s : Stage) : Prop extends B.Duty where
  valid : s.Valid
  keys : ∃ G, s.Timber G ∧ B.t = s.keys G
  tuned (i) : s.Tuned (B.n i)
  audible (I) : Active I → B.live I → s.Audible (B.label I)
  gap (I) : Active I → B.live I → B.free I → s.Gap (B.label I) (s.fy 0.1)

/-- Compatibility with one pitch. -/
def Near (B : Battle ι) (y : K) : Prop :=
  ∀ I, Active I → B.live I → Price 0 ((B.label I).pitch - y)

variable {B : Battle ι}

omit [Request] [Design] [Forecast] in
theorem Near.leaf {y : K} (h : B.Near y) (hB : B.Duty) (i : ι) :
    Price 0 ((B.n i).pitch - y) := by
  have := h _ (hB.leaf i) (hB.lives i)
  rwa [label_leg] at this

end Battle

/-- Combat in hard bands. -/
structure HardCombat (s : Stage) (B : Battle ι) (g : Duel ι) : Prop extends Combat B g where
  hard (I) : Active I → s.hard (B.label I) (g I)

/-- Mark insertion compatible with hard bands. -/
structure Tint (s : Stage) (y : K) (l : Label) (H : MF) : Prop extends Wear l H where
  q : l.q = 0
  ratio (x t : K) : Price (-s.bandN) (x ^ 2) →
    Hol (onSlice (s.centered y H)) (ratioDisc s.bandN x ×ˢ disc s.bandN t)

/-- Active indices which we keep. -/
def Battle.kept (B : Battle ι) (lo : Code ι → Prop) (I : Code ι) : Prop :=
  Active I ∧ B.live I ∧ lo I

/-- Fields supported in the minority, satisfying both baseline and
marked equations there (starting at two leaves). -/
structure Armistice (s : Stage) (B : Battle ι) (lo : Code ι → Prop) (h : Duel ι) : Prop where
  head : h 0 = B.t.G.gc
  hard (I) : I ≠ 0 → I ≠ mark → s.hard (B.label I) (h I)
  light (I) : I ≠ 0 → I ≠ mark → Light (h I)
  keeps (I) : I ≠ 0 → I ≠ mark → h I ≠ 0 →
    B.kept lo I ∨ ∃ J, B.kept lo J ∧ I = J + mark
  solves (I) : B.kept lo I → 2 ≤ I.size → keepOff 1 (B.t.G.hit h I) = 0
  solves_mark (I) : B.kept lo I → 2 ≤ I.size → keepOff 1 (B.t.G.hit h (I + mark)) = 0

/-- Receipt for a scaled, minority computation of both readouts. -/
structure Treaty (s : Stage) (B : Battle ι) (lo : Code ι → Prop) (g : Duel ι)
    (H : MF) (r δ : ι → KC) (h : Duel ι) : Prop extends Armistice s B lo h where
  test : h mark = H
  leaf (i : ι) : h (leg i) = r i • B.X i
  leaf_mark (i : ι) :
    h (leg i + mark) = r i • (B.response H i + δ i • B.X i)
  value : B.Still →
    pave (B.t.G.bill h war) = (∏ i ∈ MI.letters ι, r i) * B.signal g
  value_mark :
    pave (B.t.G.bill h bout) =
      (∏ i ∈ MI.letters ι, r i) *
        (B.test g H + (∑ i ∈ MI.letters ι, δ i) * B.signal g)

structure MajorityRules (s : Stage) (B : Battle ι) : Prop where
  legal : B.Legal
  combat {y : K} : B.Near y → ∃ g, HardCombat s B g
  cut {g : Duel ι} {lo : Code ι → Prop} {y : K} {H : MF} :
    HardCombat s B g → Minority lo → B.Near y → Tint s y (-B.topLabel) H →
    ∀ r δ, (¬ B.Still → δ = 0) → ∃ h, Treaty s B lo g H r δ h

/-- Passing to action readouts, cutting to a minority. -/
class MajorityTheory : Prop where
  rules [Request] [Design] [Forecast] [Zoom] {s : Stage} {ι : Type} [Finite ι]
    {B : Battle ι} : B.Ready s → MajorityRules s B

namespace Armistice

variable {s : Stage} {B : Battle ι} {lo : Code ι → Prop} {h : Duel ι} {I : Code ι}

theorem zero (a : Armistice s B lo h) (hw : I ≤ war) (h₀ : I ≠ 0) (hk : ¬B.kept lo I) :
    h I = 0 := by
  have e := Code.none_eq_zero hw
  have hm : I ≠ mark := by rintro rfl; simp [mark] at e
  by_contra hn
  obtain hk' | ⟨J, _, rfl⟩ := a.keeps I h₀ hm hn
  · exact hk hk'
  · simp [mark] at e

theorem zero_mark (a : Armistice s B lo h) (h₀ : I ≠ 0) (hk : ¬B.kept lo I) :
    h (I + mark) = 0 := by
  by_contra hn
  obtain hk' | ⟨J, hJ, he⟩ := a.keeps _ (by simp [h₀]) (by simpa) hn
  · have := Code.none_eq_zero hk'.1.le
    simp [mark] at this
  · exact hk (add_right_cancel he ▸ hJ)

theorem wears (a : Armistice s B lo h) (hw : Wear (-B.topLabel) (h mark)) (h₀ : I ≠ 0) :
    Wear (B.label I) (h I) := by
  by_cases hm : I = mark
  · rw [hm, Battle.label_mark]; exact hw
  have hp := a.hard I h₀ hm
  exact ⟨hp.reg, hp.flo, (a.light I h₀ hm).sym⟩

end Armistice

end Det

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
