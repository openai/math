module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Point
import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open _root_.CategoryTheory CategoryTheory Limits
open SharedCat FM
open Filter
open scoped Topology ENNReal

variable {C : Type*} [Category C] [Abelian C]

section

variable {S X Y Z : C} {L : Len C ℝ≥0∞} {f : S ⟶ X}

lemma rk_bound (g : S ⟶ Y) (h : ∀ x, ap g x = 0 → ap f x = 0) :
    L.rk f ≤ L Y := by
  rw [L.rk_eq_len_image]
  have eq : kernel.ι (factorThruImage g) ≫ factorThruImage f = 0 := ap_ext fun x ↦ by
    rw [ap_comp, ap_zero]
    apply injective_ap (image.ι f)
    rw [ap_image_ι, map_zero]
    apply h
    rw [← ap_image_ι, ap_kernel_ι, map_zero]
  have := epi_of_epi_fac (Abelian.comp_epiDesc _ _ eq)
  exact (L.len_le_of_epi (Abelian.epiDesc _ _ eq)).trans
    (L.len_le_of_mono (image.ι g))

lemma rk_bound_ap {g : Y ⟶ Z} (p : S ⟶ Y)
    (h : ∀ x, ap g (ap p x) = 0 → ap f x = 0) :
    L.rk f ≤ L.rk g := by
  rw [L.rk_eq_len_image g]
  apply rk_bound (p ≫ factorThruImage g)
  intro x hx
  apply h
  rw [← ap_image_ι, ← ap_comp p, hx, map_zero]

lemma rk_zero_iff (hL : L.Faithful) : L.rk f = 0 ↔ ∀ x, ap f x = 0 := by
  rw [L.rk_eq_zero hL, ap_ext_iff]
  simp only [ap_zero]

lemma rk_bound_coker (A : Y ⟶ Z) (g : S ⟶ Z)
    (h : ∀ x y, ap A y = ap g x → ap f x = 0) :
    L.rk f ≤ L (cokernel A) := by
  apply rk_bound (g ≫ cokernel.π A)
  intro x hx
  rw [ap_comp, FM.cokernel_iff] at hx
  exact hx.elim (h x)

/-- Arrow version: enough that we can continue the proof after
pulling back to solve a linear constraint. -/
lemma rk_bound_coker' (A : Y ⟶ Z) (g : S ⟶ Z)
    (h : ∀ {W : C} (i : W ⟶ S) (y : W ⟶ Y),
      (∀ t, ap A (ap y t) = ap g (ap i t)) → ∀ t, ap f (ap i t) = 0) :
    L.rk f ≤ L (cokernel A) := by
  apply rk_bound_coker A g
  intro x y hxy
  obtain ⟨t, rfl, -⟩ := pullback_ex g A x y hxy.symm
  exact h _ (pullback.snd g A) (fun u ↦ (ap_pullback_condition u).symm) t

lemma vanish_of_tail (hL : L.Faithful) {b : ℕ → ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ l, L.rk f ≤ b l) :
    ∀ x, ap f x = 0 :=
  (rk_zero_iff hL).mp
    (nonpos_iff_eq_zero.mp (ge_of_tendsto' hb h))

end

namespace Setup

variable {X Y : Test C} {s : Scanner X} {L : Len C ℝ≥0∞} {q : X.Hom Y}
    (a : Setup L s q)

include a

/-- After trimming. Here we use the paired tail budget. -/
lemma vanish_ready (hL : L.Faithful) {Z : C}
    (x : Z ⟶ X.X₂) (b : Z ⟶ X.X₁) (b' : Z ⟶ s.S.X₁)
    (hx : ∀ t, Ready s q (ap x t) (ap b t) (ap b' t)) :
    ∀ t, ap (x ≫ cokernel.π X.d) t = 0 := by
  apply vanish_of_tail hL a.tail_S
  intro l
  obtain ⟨y, hy⟩ := a.predicts l x fun t ↦ (hx t).ker
  apply rk_bound_coker _ ((x ≫ s.h.f₂) +
    (((b' ≫ s.S.d) + (y ≫ s.S.P₂)) ≫ s.T.f₂))
  intro t z hz
  simp only [ap_add, ap_comp] at hz ⊢
  exact a.solved_tail (hx t) (hy t) hz

/-- Trimming. Here we use the tail budget for position 1. -/
lemma vanish_ker_aux (hL : L.Faithful) {Z : C} (x : Z ⟶ X.X₂)
    (hx : ∀ t, ap X.e (ap x t) = 0) (hker : ∀ t, ap q.f₂ (ap x t) = 0) :
    ∀ t, ap (x ≫ X.P₂ ≫ cokernel.π X.d) t = 0 := by
  apply vanish_of_tail hL a.tail_X
  intro l
  apply rk_bound_coker' _ (-(x ≫ X.H))
  intro W i c hc
  simp only [ap_neg, ap_comp] at hc
  have hkc : ∀ t, ap q.f₁ (ap c t) = 0 :=
    fun t ↦ a.ker_tail (hker _) (hc t)
  obtain ⟨b', hb'⟩ := a.responds l c hkc
  let x' := (i ≫ x ≫ X.P₂) - (c ≫ miss (a.m l) ≫ X.d)
  have hr : ∀ t, Ready s q (ap x' t) (ap (c ≫ a.m l) t) (ap b' t) := by
    intro t
    simp only [x', ap_sub, ap_comp]
    exact {
      cycle := by rw [map_sub, X.ap_e_P₂ (hx _), X.ap_e_d, sub_zero]
      ker := a.ker_trim (hker _) l (hkc t)
      fix := X.ap_trim (hx _) (hc t)
      allowed := (hb' t).1
      solution := (hb' t).2.1
      delta := (hb' t).2.2
    }
  intro t
  simpa [x'] using a.vanish_ready hL x' _ b' hr t

/-- If a cycle is lost even before cohomology, its projection is a boundary. -/
lemma vanish_ker (hL : L.Faithful) (x : El X.X₂)
    (hx : ap X.e x = 0) (hker : ap q.f₂ x = 0) :
    ap (cokernel.π X.d) (ap X.P₂ x) = 0 := by
  obtain ⟨x, rfl⟩ := (FM.kernel_iff _ _).mp hx
  rw [← ap_comp] at hker
  obtain ⟨x, rfl⟩ := (FM.kernel_iff _ _).mp hker
  let i := kernel.ι (kernel.ι X.e ≫ q.f₂) ≫ kernel.ι X.e
  have hi : ∀ t, ap X.e (ap i t) = 0 := by simp [i]
  have hk : ∀ t, ap q.f₂ (ap i t) = 0 := by
    intro t
    rw [← ap_comp, show i ≫ q.f₂ = 0 by simp [i], ap_zero]
  simpa only [ap_comp, i] using a.vanish_ker_aux hL i hi hk x

/-- Injection on the image, formulated as reflection of triviality
of a projected class. Learn this from the above special case by
lifting one witness and subtracting a boundary as usual. -/
public theorem inject (hL : L.Faithful) (x : El X.X₂)
    (hx : ap X.e x = 0)
    (hy : ap (cokernel.π Y.d) (ap Y.P₂ (ap q.f₂ x)) = 0) :
    ap (cokernel.π X.d) (ap X.P₂ x) = 0 := by
  rw [FM.cokernel_iff, ← square q.naturality_P₂] at hy
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, rfl⟩ := (FM.epi_iff_surjective _).mp a.epi_f₁ b
  have h := a.vanish_ker hL (ap X.P₂ x - ap X.d c)
    (by rw [map_sub, X.ap_e_P₂ hx, X.ap_e_d, sub_zero])
    (by rw [map_sub, square q.naturality_d, hb, sub_self])
  rwa [map_sub, map_sub, X.ap_proj (X.ap_idem hx),
    square X.comm_d, ap_cokernel_π, sub_zero] at h

end Setup

public section
variable {X Y : Test C} {L : Len C ℝ≥0∞}

lemma Test.Hom.mass_le_of_inj (q : X.Hom Y)
    (h : ∀ x : El X.X₂, ap X.e x = 0 →
        ap (cokernel.π Y.d) (ap Y.P₂ (ap q.f₂ x)) = 0 →
        ap (cokernel.π X.d) (ap X.P₂ x) = 0) :
    X.mass L ≤ Y.mass L := by
  have hq : (kernel.ι X.e ≫ q.f₂) ≫ Y.e = 0 := by
    rw [Category.assoc, ← q.naturality_e, ← Category.assoc,
      kernel.condition, zero_comp]
  apply rk_bound_ap (kernel.lift _ _ hq)
  intro x hx
  simp only [Test.charge, ap_comp, ap_kernel_ι_lift] at hx ⊢
  exact h _ (ap_kernel_ι _ _) hx

/-- Detection implies the mass can only increase under quotient. -/
theorem Setup.detection {s : Scanner X} {q : X.Hom Y}
    (a : Setup L s q) (hL : L.Faithful) : X.mass L ≤ Y.mass L :=
  q.mass_le_of_inj (a.inject hL)

/-- Budget via the cokernel a position earlier. This part has
nothing to do with the auxiliary probe. -/
theorem Test.mass_le (X : Test C) (mono : Mono (miss X.P₂)) :
    X.mass L ≤ L (cokernel (miss X.P₁)) := by
  apply rk_bound_coker (miss X.P₁) (-(kernel.ι X.e ≫ X.H))
  intro x y hy
  rw [ap_neg, ap_comp] at hy
  rw [Test.charge, ap_comp, ap_comp, FM.cokernel_iff]
  refine ⟨y, injective_ap (miss X.P₂) ?_⟩
  rw [X.ap_idem (ap_kernel_ι _ _), ← square (miss_square X.comm_d.symm), hy]

theorem Test.mass_eq_zero_iff (X : Test C) (hL : L.Faithful) :
    X.mass L = 0 ↔ ∀ x, ap X.e x = 0 → ∃ b, ap X.d b = ap X.P₂ x := by
  rw [Test.mass, rk_zero_iff hL, Test.charge]
  simp only [ap_comp, FM.cokernel_iff, FM.kernel_iff X.e]
  constructor
  · rintro h x ⟨y, rfl⟩
    exact h y
  · exact fun h y ↦ h _ ⟨y, rfl⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
