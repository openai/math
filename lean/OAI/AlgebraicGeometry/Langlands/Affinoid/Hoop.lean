module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Swim
public import OAI.AlgebraicGeometry.Langlands.Polybox.LaurentApprox
public import OAI.ArithmeticGeometry.Langlands.NA.Ultra

/-!
# Unit torus and residue comparison
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {ι : Type} [Finite ι]

variable (K ι)

def hoop : Polybox K ι := ⟨fun _ => 1, fun _ => 1, fun _ => one_ne_zero, fun _ => le_rfl⟩
abbrev Hoop := (hoop K ι).A
abbrev HoopPt := Hoop K ι →ₐ[K] K

-- short alias
def rim {ι : Type} [Finite ι] (i : ι) : Hoop K ι := (hoop K ι).X i

lemma hoop_par : Parameters (Hoop K ι) (Nat.card ι) :=
  Parameters.box _

lemma hoop_dom : IsDomain (Hoop K ι) := Polybox.isDomain _

variable {K ι}

/-- Unit coordinates -/
def Spin (x : ι → K) : Prop := ∀ i, ‖x i‖ = 1

lemma Spin.ne {x : ι → K} (hx : Spin x) (i) : x i ≠ 0 :=
  norm_pos_iff.mp (by rw [hx]; exact one_pos)

lemma Spin.mul {x y : ι → K} (hx : Spin x) (hy : Spin y) : Spin (x * y) := by
  intro i
  rw [Pi.mul_apply,norm_mul,hx,hy,one_mul]

lemma memo_hoop {x : ι → K} : (hoop K ι).Mem x ↔ Spin x := by
  simp only [Polybox.Mem, Polybox.Allows, hoop, Spin, norm_one, ← le_antisymm_iff]
  exact forall_congr' fun _ => eq_comm

lemma hoop_pt_spin (z : HoopPt K ι) : Spin (z ∘ rim K) :=
  memo_hoop.mp ((hoop K ι).mem z)

lemma hoop_norm (z : HoopPt K ι) (i) : ‖z (rim K i)‖ = 1 := hoop_pt_spin z i

lemma hoop_pt {x : ι → K} (hx : Spin x) :
    ∃ z : HoopPt K ι, ∀ i, z (rim K i) = x i :=
  ⟨_, (hoop K ι).eval_X x (memo_hoop.mpr hx)⟩

lemma hoop_ext {f g : Hoop K ι →ₐ[K] A}
    (e : ∀ i, f (rim K i) = g (rim K i)) : f = g :=
  Polybox.hom_ext _ e

lemma hoop_hom (x : ι → A) (h : ∀ (z : A →ₐ[K] K) i, ‖z (x i)‖ = 1) :
    ∃ f : Hoop K ι →ₐ[K] A, ∀ i, f (rim K i) = x i :=
  Polybox.exists_hom _ (Polybox.fits_pt (fun z => memo_hoop.mpr (h z)))

lemma rim_unit (i : ι) : IsUnit (rim K i) := (hoop K ι).isUnit i one_ne_zero

def Blur (x y : ι → K) : Prop := ∀ i, ‖x i - y i‖ < 1
lemma blur_refl (x : ι → K) : Blur x x := by simp [Blur]
lemma Blur.symm {x y : ι → K} (h : Blur x y) : Blur y x :=
  fun i => (norm_sub_rev _ _).trans_lt (h i)
lemma Blur.trans {x y z : ι → K} (h : Blur x y) (g : Blur y z) : Blur x z := by
  intro i
  exact NA.sub_trans_lt (h i) (g i)

lemma Blur.spin {x y : ι → K} (h : Blur x y) (hx : Spin x) : Spin y := by
  intro i
  rw [← hx i]
  exact NA.norm_eq (by simpa only [hx i] using h.symm i)

lemma Blur.scale {x y a : ι → K} (h : Blur x y) (ha : Spin a) :
    Blur (a * x) (a * y) := by
  intro i
  rw [Pi.mul_apply,Pi.mul_apply,← mul_sub,norm_mul,ha,one_mul]
  exact h i

variable (K ι)

abbrev hoopJ := ι ⊕ (hoop K ι).Ann

def hoopGen : hoopJ K ι → Hoop K ι :=
  Sum.elim (hoop K ι).outer (hoop K ι).inner

lemma hoop_generates : Generates (Algebra.ofId K (Hoop K ι)) (hoopGen K ι) :=
  (hoop K ι).generates

variable {K ι}

lemma hoop_inner (x : HoopPt K ι) (i) :
    x ((hoop K ι).inner i) = (x (rim K i))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul]
  rw [rim, Polybox.inner_mul_X]
  rw [show (hoop K ι).lower i = 1 by rfl,map_one,map_one]

set_option backward.isDefEq.respectTransparency.types false in
lemma hoop_blur {x y : HoopPt K ι} (h : ∀ i, ‖x (rim K i) - y (rim K i)‖ < 1)
    (j : hoopJ K ι) : ‖x (hoopGen K ι j) - y (hoopGen K ι j)‖ < 1 := by
  cases j with
  | inl i => simpa [hoopGen, Polybox.outer, hoop, rim] using h i
  | inr i =>
    simp only [hoopGen, Sum.elim_inr, hoop_inner]
    rw [inv_sub_inv' (a := x (rim K i)) (b := y (rim K i)) ((hoop_pt_spin x).ne _) ((hoop_pt_spin y).ne _)]
    simpa [norm_mul,hoop_norm] using (norm_sub_rev _ _).trans_lt (h i)

variable (K ι) in
lemma hoop_pair : ∃ a b : Hoop K ι →ₐ[K] Hoop K (ι ⊕ ι), IsPair a b := by
  obtain ⟨a,ha⟩ := hoop_hom (fun i : ι => rim K (Sum.inl i) : ι → Hoop K (ι ⊕ ι))
    (fun z i => hoop_norm z _)
  obtain ⟨b,hb⟩ := hoop_hom (fun i : ι => rim K (Sum.inr i) : ι → Hoop K (ι ⊕ ι))
    (fun z i => hoop_norm z _)
  refine ⟨a, b, pushout_of_lifts (Subsingleton.elim ..) ?_⟩
  intro T _ _ _ _ _ u v _
  obtain ⟨w,e⟩ := hoop_hom (K := K) (Sum.elim (u ∘ rim K) (v ∘ rim K)) (fun z i => by
    cases i
    · exact hoop_norm (z.comp u) _
    · exact hoop_norm (z.comp v) _)
  have e₁ : w.comp a = u := hoop_ext (by simp [ha,e])
  have e₂ : w.comp b = v := hoop_ext (by simp [hb,e])
  refine ⟨w,⟨e₁,e₂⟩,?_⟩
  rintro w' ⟨h₁,h₂⟩
  apply hoop_ext
  rintro (i | i)
  · rw [← ha]
    exact DFunLike.congr_fun (h₁.trans e₁.symm) _
  · rw [← hb]
    exact DFunLike.congr_fun (h₂.trans e₂.symm) _

end OAI.AlgebraicGeometry.Langlands.Affinoid
