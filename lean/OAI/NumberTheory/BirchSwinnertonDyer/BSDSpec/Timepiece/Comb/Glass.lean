module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bounds

/-!
A single cell's Boolean cuts and the closed contact test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {A B : Type*} [Ring A] [Ring B]

/-- Boolean zone projections. -/
@[ext]
structure Glass (I : Type) (A : Type*) [Ring A] where
  cut : Zone I → A
  top : cut ⊤ = 1
  compl (s) : cut sᶜ = 1 - cut s
  inf (s t) : cut (s ⊓ t) = cut s * cut t

namespace Glass

instance : CoeFun (Glass I A) (fun _ => Zone I → A) := ⟨cut⟩

attribute [simp] top

variable (P Q : Glass I A) {s t : Zone I}

@[simp] lemma bot : P ⊥ = 0 := by rw [← compl_top, P.compl, P.top, sub_self]

lemma commute (s t) : Commute (P s) (P t) := by
  unfold Commute SemiconjBy
  rw [← P.inf, ← P.inf, inf_comm]

@[simp] lemma idem (s) : P s * P s = P s := by rw [← P.inf, inf_idem]

lemma mul_of_le (h : s ≤ t) : P s * P t = P s := by rw [← P.inf, inf_eq_left.mpr h]

lemma mul_of_ge (h : t ≤ s) : P s * P t = P t := by rw [← P.inf, inf_eq_right.mpr h]

lemma mul_of_disjoint (h : Disjoint s t) : P s * P t = 0 := by rw [← P.inf, h.eq_bot, P.bot]

lemma sup (s t) : P (s ⊔ t) = P s + P t - P s * P t := by
  rw [← compl_compl (s ⊔ t), P.compl, compl_sup, P.inf, P.compl, P.compl]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  abel

lemma slab_eq (f : Form I) (a b) :
    P (slab f a b) = P (high f a) * (1 - P (high f b)) := by
  rw [slab, sdiff_eq, P.inf, P.compl]

/-- Confined to a bounded zone. -/
def Clipped : Prop := ∃ s : Zone I, s.Bdd ∧ P s = 1

open scoped Topology

/-- Contact test for an arrow: every pair of zone neighborhoods of the two
points sees a nonzero block. -/
def Contact (m : A) (x y : I → ℝ) : Prop :=
  ∀ s t : Zone I, s.carrier ∈ 𝓝 x → t.carrier ∈ 𝓝 y → Q t * m * P s ≠ 0

lemma compact (hs : s.Bdd) : IsCompact (closure s.carrier) := by
  choose a b h using hs
  exact (isCompact_Icc (a := a) (b := b)).closure_of_subset
    (fun _ hx => ⟨fun i => (h i _ hx).1, fun i => (h i _ hx).2.le⟩)

private lemma point (hs : s.Bdd) (p : Zone I → Prop)
    (bot : p ⊥) (sup : ∀ a b, p a → p b → p (a ⊔ b))
    (bad : ∀ a, s ≤ a → ¬ p a) :
    ∃ x ∈ closure s.carrier, ∀ a : Zone I, a.carrier ∈ 𝓝 x → ¬ p a := by
  by_contra! h
  obtain ⟨a, ha, k⟩ : ∃ a : Zone I, p a ∧ closure s.carrier ⊆ a.carrier := by
    apply (compact hs).induction_on (p := fun u => ∃ a : Zone I, p a ∧ u ⊆ a.carrier)
    · exact ⟨_, bot, Set.empty_subset _⟩
    · rintro _ _ e ⟨a, ha, k⟩
      exact ⟨a, ha, e.trans k⟩
    · rintro _ _ ⟨a, ha, k⟩ ⟨b, hb, l⟩
      exact ⟨_, sup a b ha hb, Set.union_subset_union k l⟩
    · intro x hx
      obtain ⟨a, k, ha⟩ := h x hx
      exact ⟨_, mem_nhdsWithin_of_mem_nhds k, a, ha, subset_rfl⟩
  exact bad a (show s.carrier ⊆ a.carrier from subset_closure.trans k) ha

private lemma right_zero {m : A} (h : m * P s = 0) (e : t ≤ s) : m * P t = 0 := by
  rw [← P.mul_of_ge e, ← mul_assoc, h, zero_mul]

private lemma left_zero {m : A} (h : P s * m = 0) (e : t ≤ s) : P t * m = 0 := by
  rw [← P.mul_of_le e, mul_assoc, h, mul_zero]

private lemma find {m : A} (hs : s.Bdd) (ht : t.Bdd) (h : Q t * m * P s ≠ 0) :
    ∃ x ∈ closure s.carrier, ∃ y ∈ closure t.carrier, P.Contact Q m x y := by
  obtain ⟨x, hx, hx'⟩ := point hs (fun a => Q t * m * P a = 0) (by simp)
    (by
      intro a b ha hb
      rw [P.sup, mul_sub, mul_add, ← mul_assoc (Q t * m) (P a), ha, hb]
      simp) (fun _ e z => h (P.right_zero z e))
  obtain ⟨y, hy, hy'⟩ := point ht
      (fun b => ∃ a : Zone I, a.carrier ∈ 𝓝 x ∧ Q b * m * P a = 0)
      ⟨⊤, univ_mem, by simp⟩
      (by
        rintro c d ⟨a, ha, z⟩ ⟨b, hb, z'⟩
        refine ⟨a ⊓ b, inter_mem ha hb, ?_⟩
        rw [Q.sup, sub_mul, add_mul, sub_mul, add_mul,
          P.right_zero z inf_le_left, P.right_zero z' inf_le_right,
          mul_assoc (Q c), mul_assoc (Q c), P.right_zero z' inf_le_right]
        simp) (by
          rintro b e ⟨a, ha, z⟩
          apply hx' a ha
          rw [mul_assoc] at *
          exact Q.left_zero z e)
  exact ⟨x, hx, y, hy, fun a b ha hb z => hy' b hb ⟨a, ha, z⟩⟩

variable {P Q}

lemma find_contact (hp : P.Clipped) (hq : Q.Clipped) {m : A} (h : Q t * m * P s ≠ 0) :
    ∃ x ∈ closure s.carrier, ∃ y ∈ closure t.carrier, P.Contact Q m x y := by
  obtain ⟨a, ha, ha'⟩ := hp
  obtain ⟨b, hb, hb'⟩ := hq
  obtain ⟨x, hx, y, hy, k⟩ := find P Q (s := s ⊓ a) (t := t ⊓ b)
    (ha.mono inf_le_right) (hb.mono inf_le_right) (m := m)
    (by rwa [P.inf, Q.inf, ha', hb', mul_one, mul_one])
  exact ⟨_, closure_mono (show s ⊓ a ≤ s from inf_le_left) hx,
    _, closure_mono (show t ⊓ b ≤ t from inf_le_left) hy, k⟩

variable {m : A}

lemma exists_contact (hp : P.Clipped) (hq : Q.Clipped) (h : m ≠ 0) :
    ∃ x y, P.Contact Q m x y :=
  let ⟨x, _, y, _, hc⟩ := find_contact hp hq (s := ⊤) (t := ⊤) (m := m) (by simpa using h)
  ⟨x, y, hc⟩

variable (P Q)

/-- Intertwinement on all zones follows from that on all highs. -/
lemma intertwine (h : ∀ f a, m * P (high f a) = Q (high f a) * m) (s : Zone I) :
    m * P s = Q s * m := by
  rcases s with ⟨s, hs⟩
  induction hs with
  | empty =>
    change m * P ⊥ = Q ⊥ * m
    simp
  | high => apply h
  | @compl s hs ih =>
    let a : Zone I := ⟨s, hs⟩
    change m * P aᶜ = Q aᶜ * m
    change m * P a = Q a * m at ih
    rw [P.compl, Q.compl, mul_sub, sub_mul, ih, mul_one, one_mul]
  | @union s t hs ht ih jh =>
    let a : Zone I := ⟨s, hs⟩
    let b : Zone I := ⟨t, ht⟩
    change m * P (a ⊔ b) = Q (a ⊔ b) * m
    change m * P a = Q a * m at ih
    change m * P b = Q b * m at jh
    rw [P.sup, Q.sup, mul_sub, sub_mul, mul_add, add_mul,
      ← mul_assoc m, ih, mul_assoc, jh, mul_assoc]

lemma rect_one [Fintype I] {a b : I → ℝ}
    (ha : ∀ i, P (high (ax i) (a i)) = 1)
    (hb : ∀ i, P (high (ax i) (b i)) = 0) :
    P (rect a b) = 1 := by
  unfold rect
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.inf_insert, P.inf, ih, mul_one, P.slab_eq, ha, hb, sub_zero, one_mul]

lemma clipped_of [Fintype I] (hq : Q.Clipped)
    (h : ∀ i a, P (high (ax i) a) = Q (high (ax i) a)) : P.Clipped := by
  obtain ⟨s, hs, hs'⟩ := hq
  choose a b hh using hs
  refine ⟨_, bdd_rect a b, P.rect_one (fun i => ?_) (fun i => ?_)⟩
  · have e : s ≤ high (ax i) (a i) := fun _ hx => (hh i _ hx).1
    simpa [h, hs'] using Q.mul_of_le e
  · have e : Disjoint s (high (ax i) (b i)) :=
      fun _ f g _ hx => (hh i _ (f hx)).2.not_ge (g hx)
    simpa [h, hs'] using Q.mul_of_disjoint e

/-- Pullback under a linear map. -/
def pull (f : (I → ℝ) →ₗ[ℝ] (J → ℝ)) : Glass J A where
  cut s := P (s.pull f)
  top := P.top
  compl s := P.compl (s.pull f)
  inf s t := P.inf (s.pull f) (t.pull f)

lemma pull_apply (f : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (s) :
    P.pull f s = P (s.pull f) := rfl

end Glass

namespace Geometry

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I] (D : Geometry I X)

/-- Boolean projections in a cell. -/
def glass (m : Cell I) : Glass I (End X) where
  cut := D.proj m
  top := D.proj_top m
  compl := D.proj_compl m
  inf := D.proj_inf m

lemma glass_apply (m s) : D.glass m s = D.proj m s := rfl

lemma clipped (m) : (D.glass m).Clipped :=
  ⟨_, bdd_cell D.c m, by simp [glass_apply]⟩

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
