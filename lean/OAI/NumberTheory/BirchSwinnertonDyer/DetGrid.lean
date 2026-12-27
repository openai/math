module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DetBasic
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import Mathlib.Tactic.LinearCombination


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C}

namespace CategoryTheory.ObjectProperty.SES
open _root_.CategoryTheory.ObjectProperty

open BSD.SharedCat.FM

private lemma ex {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (s : P.SES f g)
    (y : El Y) (hy : ap g y = 0) : ∃ x, ap f x = y :=
  (exact_mk_iff ..).mp s.exact y hy

variable {X Y Z A V B : C}
  {i : X ⟶ Y} {j : Y ⟶ Z} {k : X ⟶ Z}
  {q : Y ⟶ A} {p : Z ⟶ V} {a : A ⟶ V}
  {b : V ⟶ B} {r : Z ⟶ B}

/-- Composition of the first arrows in a flag. -/
lemma flag₃ (s : P.SES i q) (t : P.SES j r) (v : P.SES a b)
    (h : i ≫ j = k) (g : q ≫ a = j ≫ p) (f : p ≫ b = r) :
    P.SES k p := by
  subst k r
  have := s.mono
  have := s.epi
  have := t.mono
  have := t.epi
  have := v.mono
  refine ⟨s.left, t.mid, v.mid, by rw [Category.assoc, ← g, s.zero_assoc, zero_comp], ?_⟩
  rw [shortExact_mk_iff]
  refine ⟨injective_ap _, fun z hz ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := t.ex z (by rw [ap_comp, hz, map_zero])
    obtain ⟨x, rfl⟩ := s.ex y (injective_ap a (by rwa [map_zero, ← ap_comp, g, ap_comp]))
    exact ⟨x, ap_comp ..⟩
  · obtain ⟨z, hz⟩ := surjective_ap (p ≫ b) (ap b w)
    obtain ⟨x, hx⟩ := v.ex (w - ap p z) (by rw [map_sub, ← ap_comp, hz, sub_self])
    obtain ⟨y, rfl⟩ := surjective_ap q x
    exact ⟨ap j y + z, by rw [map_add, ← ap_comp, ← g, ap_comp, hx, sub_add_cancel]⟩

lemma flag₁ (t : P.SES j r) (u : P.SES k p) (v : P.SES a b)
    (h : i ≫ j = k) (g : q ≫ a = j ≫ p) (f : p ≫ b = r) :
    P.SES i q := by
  subst k r
  have := t.mono
  have := u.mono
  have := u.epi
  have := v.mono
  have := mono_of_mono i j
  refine ⟨u.left, t.left, v.left, ?_, ?_⟩
  · rw [← cancel_mono a, Category.assoc, g, ← Category.assoc i, u.zero, zero_comp]
  rw [shortExact_mk_iff]
  refine ⟨injective_ap _, fun y hy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := u.ex (ap j y) (by rw [← ap_comp, ← g, ap_comp, hy, map_zero])
    exact ⟨x, injective_ap j (by rwa [← ap_comp])⟩
  · obtain ⟨z, hz⟩ := surjective_ap p (ap a x)
    obtain ⟨y, rfl⟩ := t.ex z (by rw [ap_comp, hz, ← ap_comp, v.zero, ap_zero])
    exact ⟨y, injective_ap a (by rwa [← ap_comp, g, ap_comp])⟩

lemma exists_lift (s : P.SES i q) (w : Z ⟶ Y) (g : w ≫ q = 0) :
    ∃ x, x ≫ i = w := by
  exact ⟨s.shortExact.fIsKernel.lift (KernelFork.ofι w g),
    s.shortExact.fIsKernel.fac (KernelFork.ofι w g) .zero⟩

lemma exists_flag₁ (t : P.SES j r) (u : P.SES k p) (v : P.SES a b)
    (f : p ≫ b = r) :
    ∃ i q, P.SES i q ∧ i ≫ j = k ∧ q ≫ a = j ≫ p := by
  obtain ⟨i, hi⟩ := t.exists_lift k (by rw [← f, u.zero_assoc, zero_comp])
  obtain ⟨q, hq⟩ := v.exists_lift (j ≫ p) (by rw [Category.assoc, f, t.zero])
  exact ⟨i,q,t.flag₁ u v hi hq f,hi,hq⟩

end CategoryTheory.ObjectProperty.SES

namespace BSD.SharedCat.PreDet

variable (D : PreDet P)

/-- Symmetry axiom for direct sums. -/
def Symmetric : Prop :=
  ∀ {X Y : C}, P X → P Y →
  D.ses (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst = D.ses (biprod.inl : X ⟶ X ⊞ Y) biprod.snd

variable [P.IsClosedUnderBinaryProducts]

/-- Two flags on `M` above `A`, differing by exchanging `B`, `G`. -/
lemma interchange (hs : D.Symmetric)
    {A B G M X Y : C} {x : A ⟶ X} {y : A ⟶ Y} {i : X ⟶ M} {j : Y ⟶ M}
    {p : X ⟶ B} {q : Y ⟶ G} {r : M ⟶ B} {s : M ⟶ G}
    (sx : P.SES x p) (si : P.SES i s) (sy : P.SES y q) (sj : P.SES j r)
    (comm : x ≫ i = y ≫ j) (hp : i ≫ r = p) (hq : j ≫ s = q) :
    D.ses x p + D.ses i s = D.ses y q + D.ses j r := by
  have sx' := P.ses_inl sx.right sy.right
  have sy' := P.ses_inr sx.right sy.right
  have hx : p ≫ biprod.inl = i ≫ biprod.lift r s := by ext <;> simp [hp,si.zero]
  have hy : q ≫ biprod.inr = j ≫ biprod.lift r s := by ext <;> simp [hq,sj.zero]
  have sa := sx.flag₃ si sx' rfl hx (by simp)
  rw [D.assoc sx si sa sx' rfl hx (by simp),
    D.assoc sy sj sa sy' comm.symm hy (by simp), hs sx.right sy.right]

lemma grid_of_kernel (hs : D.Symmetric)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ M : C}
    {x : X₁ ⟶ X₂} {x' : X₂ ⟶ X₃}
    {y : Y₁ ⟶ Y₂} {y' : Y₂ ⟶ Y₃}
    {z : Z₁ ⟶ Z₂} {z' : Z₂ ⟶ Z₃}
    {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {c : X₃ ⟶ Y₃}
    {a' : Y₁ ⟶ Z₁} {b' : Y₂ ⟶ Z₂} {c' : Y₃ ⟶ Z₃}
    (sx : P.SES x x') (sy : P.SES y y') (sz : P.SES z z')
    (sa : P.SES a a') (sb : P.SES b b') (sc : P.SES c c')
    (w : a ≫ y = x ≫ b) (u : b ≫ y' = x' ≫ c)
    (v : a' ≫ z = y ≫ b') (l : b' ≫ z' = y' ≫ c')
    {m : M ⟶ Y₂} (t : P.SES m (y' ≫ c')) :
    D.ses y y' - D.ses x x' - D.ses z z' = D.ses b b' - D.ses a a' - D.ses c c' := by
  -- M is kernel to the lower-right corner. Introduce two flags.
  obtain ⟨i, s, si, hi, hx⟩ := t.exists_flag₁ sb sz l
  obtain ⟨j, r, sj, hj, hy⟩ := t.exists_flag₁ sy sc rfl
  have ei := D.assoc si t sb sz hi hx l
  have ej := D.assoc sj t sy sc hj hy rfl
  have := t.mono
  have := sc.mono
  have := sz.mono
  have e := D.interchange hs sx si sa sj
    (by rw [← cancel_mono m, Category.assoc, Category.assoc, hi, hj, w])
    (by rw [← cancel_mono c, Category.assoc, hy, ← Category.assoc, hi, u])
    (by rw [← cancel_mono z, Category.assoc, hx, ← Category.assoc, hj, v])
  linear_combination ei - ej - e

omit [P.IsClosedUnderBinaryProducts] in
lemma ses_composite [P.IsClosedUnderKernels]
    {A X Y B Z : C} {a : A ⟶ X} {b : B ⟶ Y}
    {f : X ⟶ Y} {g : Y ⟶ Z} (s : P.SES a f) (t : P.SES b g) :
    P.SES (kernel.ι (f ≫ g)) (f ≫ g) := by
  have := s.epi
  have := t.epi
  exact ⟨P.prop_kernel _ s.mid t.right, s.mid, t.right, kernel.condition _,
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _)
      (inferInstanceAs (Mono (kernel.ι (f ≫ g)))) (inferInstanceAs (Epi (f ≫ g)))⟩

/-- A symmetric pre-determinant on a property closed under binary products
and kernels gives a determinant theory. -/
def toDet [P.IsClosedUnderKernels] (hs : D.Symmetric) : Det P where
  toPreDet := D
  grid sx sy sz sa sb sc w u v l :=
    D.grid_of_kernel hs sx sy sz sa sb sc w u v l (ses_composite sy sc)

end BSD.SharedCat.PreDet

end OAI.NumberTheory.BirchSwinnertonDyer
