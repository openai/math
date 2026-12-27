module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.GraphTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.Panel.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs

/-!
# Graph trace calculation

Synthesize the trace identity. On the one hand, the scalar hypothesis
and diagonal calculation for E imply a weighted trace formula by
assembly. On the other hand, we identify diagonals of the Y action
with a sum over twists, using finite coefficients so as to have
surjectivity of restriction. Thus we can read the trace of Y itself
as the weight sum appearing in that formula.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
open Plate Common CategoryTheory Function
open scoped Analytic

noncomputable section

namespace Panel

open Classical Sing

variable {C : Camp} {S : Station C} (p : Panel S)


private lemma step_piece {A : Type} [CommRing A] [GalTag A]
    (t : Twist C) (x w) :
    p.stepX A t (p.piece A x w) =
      p.piece A (p.stepE A t x) (act A C.X t.above w) := by
  rw [stepX,piece,relAct_bRelCup,piece,← p.stepX_pullE]


/-- Sum formula, assuming we have lifts of v at every sheet. -/
private lemma diag_lifts {A : Type} [CommRing A] [GalTag A]
    (v : S.F.B cx A) (w : S.sh → C.X.B cx A)
    (hw : ∀ z, (S.res z).B cx A (w z) = v)
    (t : Twist C) (j : p.Edge) (e : S.sh) :
    p.diagY j A v = ∑ z, p.arrE A j e (p.stepE A t (p.spot A j z)) •
      (S.res e).B cx A (act A C.X t.above (w z)) := by
  have aux : p.pullY A (p.insertY A j v) = ∑ z, p.piece A (p.spot A j z) (w z) := by
    apply p.arrX_ext A
    intro k z
    rw [arrX_pullY,arrY_insert,map_sum,Finset.sum_eq_single z]
    · rw [arrX_piece,arrE_spot,hw]
      by_cases h : k = j
      · rw [_root_.ite_eq_left h,_root_.ite_eq_left ⟨h,rfl⟩,one_smul]
      · rw [_root_.ite_eq_right h, _root_.ite_eq_right (mt And.left h),zero_smul]
    · intro z' _ ne
      rw [arrX_piece,arrE_spot,_root_.ite_eq_right (mt And.right ne.symm),zero_smul]
    · simp

  rw [diagY_apply,← p.arrX_pullY A j e,← p.stepX_pullY A t,aux,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [step_piece,arrX_piece]


variable {ℓ n : ℕ} [Fact ℓ.Prime]

/-- Express the finite coefficient Y diagonal as a sum of twist
operators. Uses joint kernel for lifts and deck reindexing. -/
private lemma diag_sum [Fintype (Twist C)] (h : S.Kernel ℓ n)
    (j : p.Edge) (e : S.sh) (v : S.F.B cx (ZMod (ℓ^n))) :
    p.diagY j _ v = ∑ t, p.coeffE (ZMod (ℓ^n)) t j e • t.operator e _ v := by
  choose w hw using fun z : S.sh ↦ h.res_surjective z v
  let f := Equiv.ofBijective _ (h.twist_bijective e)
  let t := f.symm e
  rw [p.diag_lifts v w hw t j e]
  apply Fintype.sum_equiv ((t.atSh S).trans f.symm)
  intro z
  let t' := f.symm (t.atSh S z)
  have eq : t.atSh S z = t'.atSh S e := (f.apply_symm_apply _).symm
  obtain ⟨d,hd⟩ := h.deck z e
  have hd' : (Deck.refl C).atSh S (t.atSh S z) = t'.atSh S (d.atSh S z) := by
    rw [hd]; exact eq
  rw [p.entry_deck _ hd',hd,
    ← t'.operator_res_other e _ eq,hw]
  rfl


private lemma triangle {X Y : QP K} {σ : K →+* K} {s : Step X.space σ}
    {t : Step Y.space σ} {u : X ⟶ Y} (w : s.Over t u.hom) :
    χ ℓ Y t = χ ℓ X s + str ℚ_[ℓ] (relAct ℚ_[ℓ] u w) := by
  rw [χ_triangle]; abel

/-- Integral E diagonal sum at a sheet. -/
private def bill (ℓ : ℕ) [Fact ℓ.Prime] (t : Twist C) (e : S.sh) :=
  ∑ j, p.coeffE ℤ_[ℓ] t j e

private lemma bill_deck (d : Deck C) (t t' : Twist C) (e : S.sh)
    (h : t'.atSh S (d.atSh S e) = d.atSh S (t.atSh S e)) :
    p.bill ℓ t' (d.atSh S e) = p.bill ℓ t e :=
  Finset.sum_congr rfl fun j _ ↦ (p.entry_deck _ h.symm j e).symm


private lemma traceE (t : Twist C) :
    χ ℓ C.E t.t = (fixedCount S t : ℚ_[ℓ]) -
      ∑ e, algebraMap _ _ (p.bill ℓ t e) := by
  rw [triangle (p.k_w t),p.countL,p.str_stepE,Finset.sum_comm]
  simp only [bill,map_sum,map_coeffE]
  rw [sub_eq_add_neg]


private lemma traceY [Fintype (Twist C)] (h : S.Kernel ℓ n)
    {W : Type} [AddCommGroup W] [Module ℤ_[ℓ] W]
    (r : ℚ_[ℓ] →ₗ[ℤ_[ℓ]] W) (hr : r ↑(ℓ^n) = 0) (e : S.sh) :
    r (χ ℓ C.Y C.sY) = r (S.count ℓ) - ∑ t, p.bill ℓ t e • value r t e := by
  have : Module.Finite ℚ_[ℓ] (S.F.B cx ℚ_[ℓ]) :=
    (S.F.finiteType_pt cx).finite_self ℚ_[ℓ]
  have : Module.Finite ℚ_[ℓ] (S.j.relB cx ℚ_[ℓ]) := by
    let f : S.j.relB cx ℚ_[ℓ] →ₗ[ℚ_[ℓ]] (p.Edge → S.F.B cx ℚ_[ℓ]) :=
      (p.blocks_linear ℚ_[ℓ]).map
    exact Module.Finite.of_injective f (p.blocks_bijective ℚ_[ℓ]).injective
  rw [triangle S.w,p.str_relY,map_add,map_neg,map_sum,sub_eq_add_neg]
  congr 2
  simp_rw [bill,Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ value_sum r hr e (p.diagY j)
    (p.diagY_linear _ _) (p.diagY_natural _) (fun A _ _ t ↦ p.coeffE A t j e)
    (fun _ _ _ _ _ _ v t ↦ p.map_coeffE v t j e)
    (p.diag_sum h j e)

end Panel


variable {ℓ n : ℕ} [Fact ℓ.Prime]

private lemma camp_trace (C : Camp)
    (q : ℕ) {I : Type} [Fintype I] (i₀ : I) (M : I → Station C)
    (hk : (M i₀).Kernel ℓ n)
    (scalar : ∀ t : Twist C, q * χ ℓ C.E t.t = ∑ i, (fixedCount (M i) t : ℚ_[ℓ]))
    {W : Type} [AddCommGroup W] [Module ℤ_[ℓ] W]
    (r : ℚ_[ℓ] →ₗ[ℤ_[ℓ]] W) (surj : Surjective r) (hr : r ↑(ℓ^n) = 0) :
    r (q * χ ℓ C.Y C.sY) = r (∑ i, (M i).count ℓ) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (Panel (M i₀)))
  have := (M i₀).twist_finite
  let := Fintype.ofFinite (Twist C)
  exact assembly r hr surj q i₀ M hk scalar (p.bill ℓ) p.traceE p.bill_deck (p.traceY hk r hr)

private lemma fixedCount_def {C : Camp} (S : Station C) (t : Twist C) :
    fixedCount S t = Nat.card {e : P C.E // kmap C.p e = S.b ∧ t.t.run e = e} :=
  Nat.card_congr
    { toFun z := ⟨z.val.val,z.val.property,congrArg Subtype.val z.property⟩
      invFun z := ⟨⟨z.val,z.property.1⟩,Subtype.ext z.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }


variable {Y B D : QP K}

private lemma fiber_finite {u : Y ⟶ B} {b : P B} {j : D ⟶ Y}
    (hj : Fib u b j) (A : Type) [CommRing A] [Finite A] :
    Finite (Sing.Betti (cmap u ⁻¹' {ofK b}) A) := by
  have : Finite (D.B cx A) := (D.finiteType_pt cx).finite_type A
  exact Finite.of_injective _ (Sing.bPull_homeo hj.topFiber.homeo A).injective

public theorem graph_calculation (ℓ q : ℕ) [Fact ℓ.Prime]
    {u : Y ⟶ B} (hB : PlaneLike (B.space.pt cx))
    (hu : IsBundle (u.hom.app cx))
    {σ : K →+* K} {sB : Step B.space σ} {sY : Step Y.space σ}
    (uw : sY.Over sB u.hom)
    {I : Type} [Fintype I] (i₀ : I)
    (b : I → B.space.pt (.id K)) (hb : ∀ i, sB.run (b i) = b i)
    {F : I → QP K} (j : ∀ i, F i ⟶ Y)
    (hj : ∀ i, QP.PB (j i) ((F i).toTrivial) u
      ((QP.trivial K).const (Y := B) (b i)))
    (sF : ∀ i, Step (F i).space σ) (jw : ∀ i, (sF i).Over sY (j i).hom)
    {d : D ⟶ B} (hd : d.hom.IsEtCover)
    (det : Detects ℓ hu hd (B.space.map cx rfl (b i₀)))
    (test : ScalarTest ℓ q sB b d) :
    q * χ ℓ Y sY = ∑ i, χ ℓ (F i) (sF i) := by
  apply eq_of_mod
  intro n _ W _ _ r surj hr
  have := hB.pathConnectedSpace
  obtain ⟨E,v,coat,kernel⟩ := exists_kernel_cover hu n (fun _ ↦ fiber_finite (hj i₀) _) hd det
  obtain ⟨X,a,g,sq⟩ := exists_pb u kernel.cover
  let C : Camp := ⟨B,Y,E,X,u,v ≫ d,a,g,sq,hB,hu,kernel.cover,kernel.connected,σ,sB,sY,uw⟩
  let M : I → Station C := fun i ↦ ⟨b i,hb i,F i,j i,hj i,sF i,jw i⟩
  refine camp_trace C q i₀ M kernel ?_ r surj hr
  intro t
  simp_rw [fixedCount_def]
  exact test v coat t.t t.w

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
