module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Pairing
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Descent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Variants
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.BoundedMaps

/-! Northcott for the quadratic form attached to a suitable polarization. -/

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable [AGp.DualTheory]
  {B : Base} {A D : AGp (Sp B.K)} {P : A.Bi D}
  {N : NeronModel B.η.hom A} {M : NeronModel B.η.hom D}
  {h : A.ratPt →+ D.ratPt →+ ℚ}
  (G : IdentityModel B N) (J : IdentityModel B M)

omit [AGp.DualTheory] in
private lemma model_height :
    ∃ L : G.G.alg.X.Pic,
      (∀ s : Sec G.G (𝟙 _), 0 ≤ B.degQ (s.hom.picMap L)) ∧
      Northcott (fun s : Sec G.G (𝟙 _) => B.degQ (s.hom.picMap L)) := by
  have := G.qp
  obtain ⟨ι,_,i,_⟩ := IsQuasiProjective.embedding (f := G.G.alg.π)
  let x (s : Sec G.G (𝟙 _)) := s.hom ≫ i
  have inj : Function.Injective x := by
    intro s t e
    apply Sec.ext
    apply (cancel_mono (prod.lift G.G.alg.π i)).mp
    apply prod.hom_ext
    · simp only [Category.assoc,prod.lift_fst,Sec.over]
    · simpa only [Category.assoc,prod.lift_snd]
  let L := i.picMap ((PSpace ι).pic (PSpace.O1 ι))
  have eq (s : Sec G.G (𝟙 _)) : B.degQ (s.hom.picMap L) =
      (B.deg : ℚ) * ((x s).lineMap (PSpace.O1 ι)).degree B.π := by
    rw [show L = i.picMap _ from rfl, Scheme.Hom.picMap_picMap,
      Scheme.Hom.picMap_pic, Base.degQ_pic]
  have pos : (0 : ℚ) < B.deg := by exact_mod_cast B.deg_pos
  refine ⟨L, ?_, ⟨fun b => ?_⟩⟩
  · intro s
    rw [eq]
    exact mul_nonneg pos.le (by
      exact_mod_cast PSpace.degree_nonneg B.π B.krullDim_eq_one.le (x s))
  obtain ⟨d,hd⟩ := exists_int_gt (b / (B.deg : ℚ))
  apply ((PSpace.finite_boundedMaps B.π B.krullDim_eq_one d).preimage inj.injOn).subset
  intro s e
  change B.degQ _ ≤ b at e
  rw [eq,mul_comm, ← le_div_iff₀ pos] at e
  change _ ≤ d
  exact_mod_cast e.trans hd.le

include G J

public lemma IsHeight.northcott (H : IsHeight B A D P h) (dual : A.IsDual D P) :
    ∃ f : A ⟶ D, Northcott (qHt h (f.pt _)) := by
  obtain ⟨L,pos,nc⟩ := model_height G
  obtain ⟨f,hf⟩ := dual.polar (G.cart.alg.hom.picMap L)
  let m := -𝟙 G.G
  let L' := L + m.alg.hom.picMap L
  have b : G.cart.alg.hom.picMap L' = (AGp.pair (𝟙 _) f).alg.hom.picMap P := by
    unfold L' m
    rw [dual.diagonal _ hf, map_add, Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap,
      G.cart.comm_id.neg]
  refine ⟨f,qHt.of_cofinite _ _ (secEval G.cart) G.cokFinite ⟨fun r => ?_⟩⟩
  apply (nc.finite_le (r + B.degQ (G.G.origin L'))).subset
  intro s hs
  change qHt h (f.pt _) (secEval G.cart s) ≤ r at hs
  rw [qHt, H.graph G J dual.bi f L' b, sub_le_iff_le_add] at hs
  refine le_trans ?_ hs
  unfold L'
  rw [map_add,map_add, Scheme.Hom.picMap_picMap, ← Sec.map_hom]
  exact le_add_of_nonneg_right (pos _)

end OAI.AlgebraicGeometry.FunctionFieldBSD
