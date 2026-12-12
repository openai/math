import OAI.CategoryTheory.DG.DerivedBimodule.Restriction
import OAI.Geometry.ExoticSphere.JetCharts.CoefficientLayers

/-!
Relative degree bounds are tested after change of scalars and combined under tensor products.
-/

open scoped OAI.CategoryTheory

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule Function

variable {A B : Morita.DGAlgebra} {f : Morita.AlgebraMorphism A B}

lemma bearer_lower (r : Morita.RightAdjoint f) {R : Morita.RightModule B} {b}
    (h : R.VanishesBelow b) : (R ⊚ r.bimodule).VanishesBelow b := by
  rintro ⟨⟩ ⟨⟩
  have e : Bijective (r.pointedBimodule.pairRight R) := r.enter_bij ..
  exact (Morita.ConeBound.of_bij e).vanishesBelow (h ..)

lemma pre_lower (g : Morita.AlgebraMorphism A B) {M : Morita.LeftModule B} {d} :
    (g.bimodule ⊚ M).VanishesBelow d ↔ M.VanishesBelow d :=
  ⟨fun h _ _ => (h () ()).of_inj (g.pull_bij M () ()).1,
   fun h _ _ => (Morita.ConeBound.of_bij (g.pull_bij M () ())).vanishesBelow (h () ())⟩

lemma localModule_unit (R : Morita.RightModule B) (s : Morita.AlgebraCohomology B) (u : IsUnit s) :
    Bijective (fun x : R.cohomology () () => x ◁ s.val) := by
  have aux (a b : Morita.AlgebraCohomology B) (h : a*b = 1) :
      LeftInverse (fun x => x ◁ b.val) (fun x : R.cohomology () () => x ◁ a.val) := by
    intro x
    change (x ◁ a.val) ◁ b.val = x
    rw [Morita.rightAction_assoc]
    change x ◁ (a*b).val = x
    rw [h]
    exact Morita.rightAction_one _
  obtain ⟨s, rfl⟩ := u
  exact ⟨(aux _ _ s.val_inv).injective, RightInverse.surjective (aux _ _ s.inv_val)⟩

lemma localModule_bearer {D} (r : Morita.RightAdjoint f) (R : Morita.RightModule B) :
    LocalModule D (R ⊚ r.bimodule) ↔ LocalModule (f.ring '' D) R := by
  have e (s : Morita.AlgebraCohomology A) :
      (fun x => x ◁ s.val) ∘ (fun x : R.cohomology () () => x ⋈ r.generator ()) =
      (fun x => x ⋈ r.generator ()) ∘ (fun x : R.cohomology () () => x ◁ (f.ring s).val) := by
    funext x
    simp only [Function.comp_apply, Morita.barPairing_rightAction, Morita.barPairing_balance]
    rw [←r.generator_turn]
    rfl
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    rw [←Bijective.of_comp_iff' (r.enter_bij R () ()), ←e]
    exact (h s hs).comp (r.enter_bij ..)
  · intro h s hs
    rw [←Bijective.of_comp_iff _ (r.enter_bij R () ()), e]
    exact (r.enter_bij R () ()).comp (h _ ⟨s, hs, rfl⟩)

variable {D : Set (Morita.AlgebraCohomology A)} {M : Morita.LeftModule A} {d : ℤ}

lemma TensorBound.equiv {N : Morita.LeftModule A} (h : TensorBound D M d)
    (e : Morita.DerivedEquivalence M N) :
    TensorBound D N d :=
  fun R r b l => (h R r b l).equiv (e.prepend R)

lemma TensorBound.carry (h : TensorBound D M d) (r : Morita.RightAdjoint f) :
    TensorBound (f.ring '' D) (r.bimodule ⊚ M) d :=
  fun R t b l => (h _ ((localModule_bearer r R).mpr t) b
    (bearer_lower r l)).equiv (Morita.barAssociator ..).symm

lemma TensorBound.rel (h : TensorBound D M d) (u : ∀ s ∈ D, IsUnit s) : M.ShiftsBound d :=
  fun R b => h R (fun s hs => localModule_unit R s (u s hs)) b

lemma TensorBound.returns {w : DerivedHom A B} {N : Morita.LeftModule B}
    (h : TensorBound D M d) (hf : Represents w f)
    (e : DerivedBimodule.adjointClass w ⋈ₘ M.zeroMark = N.zeroMark) :
    TensorBound (f.ring '' D) N d := by
  rw [hf.adjointClass f.rightAdjointData, Morita.Bimodule.zeroMark, ←MarkedClass.comp_eq] at e
  exact (h.carry f.rightAdjointData).equiv (MarkedClass.eq_iff.mp e).some.map

lemma lower_iso {w : DerivedHom A B} [CategoryTheory.IsIso w] {N : Morita.LeftModule B}
    (h : M.VanishesBelow d) (e : DerivedBimodule.adjointClass w ⋈ₘ M.zeroMark = N.zeroMark) :
    N.VanishesBelow d := by
  rw [iso_adjointClass, graphClass, Morita.Bimodule.zeroMark, ←MarkedClass.comp_eq] at e
  exact ((pre_lower _).mpr h).equiv (MarkedClass.eq_iff.mp e).some.map

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! `TensorBound` is exactly relative bound after enhanced localization. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule Function

variable {A B : Morita.DGAlgebra} {D : Set (Morita.AlgebraCohomology A)} {R : Morita.RightModule A}

lemma LocalModule.closure (h : LocalModule D R) :
    LocalModule ↑(Submonoid.closure D) R := by
  intro s hs
  change s ∈ Submonoid.closure D at hs
  induction hs using Submonoid.closure_induction with
  | mem x hx => exact h x hx
  | one =>
    convert bijective_id (α := R.cohomology () ()) using 1
    funext x
    exact Morita.rightAction_one _
  | mul x y _ _ hx hy =>
    convert hy.comp hx using 1
    funext z
    exact (Morita.rightAction_assoc z x.val y.val).symm

variable {F : Morita.AlgebraMorphism A B}

lemma LocalModule.test (b : Morita.FractionCalculus) (h : LocalModule D R)
    (l : Morita.IsLocalization (Morita.generatedFamilies D) F) : Bijective
      (F.pointedBimodule.pairRight R) := by
  have c := (b.bimoduleFractions l).right R () ()
  constructor
  · intro x y e
    obtain ⟨s, hs, w⟩ := c.kernel_torsion (x-y) (show F.pointedBimodule.pairRight R (x-y) = 0 by
      rw [map_sub, e, sub_self])
    rw [← sub_eq_zero]
    exact (h.closure (s ()) hs).1 (w.trans (by simp only [map_zero, LinearMap.zero_apply]))
  · intro y
    obtain ⟨s, hs, x, e⟩ := c.clearsDenominators y
    obtain ⟨x, rfl⟩ := (h.closure (s ()) hs).2 x
    refine ⟨x, (c.action_bijective s hs).1 ?_⟩
    dsimp only at e ⊢
    rw [e, Morita.barPairing_balance, ←F.lift_mark, ←Morita.barPairing_rightAction]
    rfl

def LocalModule.descent (b : Morita.FractionCalculus) (h : LocalModule D R)
    (l : Morita.IsLocalization (Morita.generatedFamilies D) F) (r : Morita.RightAdjoint F) :
      Morita.DerivedEquivalence R ((R ⊚ F.bimodule) ⊚ r.bimodule) :=
  (r.insertUnitRight R).upgrade <| by
    rintro ⟨⟩ ⟨⟩
    rw [funext (r.insertUnitRight_h (P := R) (k := ()) (i := ()))]
    exact (r.enter_bij _ () ()).comp (h.test b l)

variable {M : Morita.LeftModule A} {d : ℤ}

lemma tensorBound_loc (b : Morita.FractionCalculus) (l : Morita.IsLocalization
      (Morita.generatedFamilies D) F) (r : Morita.RightAdjoint F) :
    TensorBound D M d ↔ (r.bimodule ⊚ M).ShiftsBound d := by
  constructor
  · intro h
    apply (h.carry r).rel
    rintro _ ⟨s, hs, rfl⟩
    exact l.inverts (fun _ => s) (Submonoid.subset_closure hs) ()
  · intro h R t k low
    have low' : (R ⊚ F.bimodule).VanishesBelow k :=
      fun _ _ => (Morita.ConeBound.of_bij (t.test b l)).vanishesBelow (low ..)
    exact ((h low').equiv (Morita.barAssociator ..)).equiv ((t.descent b l r).symm.append M)

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
open scoped TensorProduct

variable {X Y Z U V W : Cochain}

lemma pair_bij (p : Pairing X Y Z) (q : Pairing U V W)
    {y : Morita.Cohomology Y} (g : Morita.Homogeneous 0 y) {v : Morita.Cohomology V}
    (a : Bijective (fun x => p.H.e x y)) (b : Bijective (fun x => q.H.e x v)) :
    Bijective (fun x => (Tensor.pair p q).H.e x (Morita.crossProduct y v)) := by
  change Bijective ((Tensor.pair p q).H.e.flip (Morita.crossProduct y v))
  change Bijective (p.H.e.flip y) at a
  change Bijective (q.H.e.flip v) at b
  let f := TensorProduct.congr
    (LinearEquiv.ofBijective _ a) (LinearEquiv.ofBijective _ b)
  let l : Morita.Cohomology X ⊗[ℂ] Morita.Cohomology U →ₗ[ℂ] Morita.Cohomology (tensor X U) :=
    (Morita.Kunneth.tensorComparison ..).map
  let k : Morita.Cohomology Z ⊗[ℂ] Morita.Cohomology W →ₗ[ℂ] Morita.Cohomology (tensor Z W) :=
    (Morita.Kunneth.tensorComparison ..).map
  have hl : Bijective l := Morita.Kunneth.tensorComparison_bijective
  have hk : Bijective k := Morita.Kunneth.tensorComparison_bijective
  rw [← Bijective.of_comp_iff _ hl]
  convert hk.comp f.bijective using 1
  ext t
  simp only [Function.comp_apply]
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul x u =>
    simp only [f, TensorProduct.congr_tmul]
    exact Morita.Kunneth.shuffle_zero _ _ x u y v (.inr g)

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}

lemma corep_box {i j k l} {P : Morita.PointedBimodule A B i j} {Q : Morita.PointedBimodule C D k l}
    (h : Morita.Bimodule.RepresentsColumn P.point) (v : Morita.Bimodule.RepresentsColumn Q.point) :
    Morita.Bimodule.RepresentsColumn (P.externalTensor Q).point :=
  ⟨(P.externalTensor Q).point_degree, fun t =>
    pair_bij (P.bimodule.pairLeft i t.1 j) (Q.bimodule.pairLeft k t.2 l) P.point_degree (v := Q.point) (h.bij t.1) (v.bij t.2)⟩

lemma corep_prod {R S T M : Morita.DGAlgebra} {P : Morita.PointedBimodule R S () ()}
    {Q : Morita.PointedBimodule T M () ()}
    (h : Morita.Bimodule.RepresentsColumn P.point) (v : Morita.Bimodule.RepresentsColumn Q.point) :
    Morita.Bimodule.RepresentsColumn (P.tensor Q).point :=
  ⟨(P.tensor Q).point_degree, fun _ => (corep_box h v).bij ((), ())⟩

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Products preserve relative bounds. Transfer along right restriction (no change in defining
tensors) frequently. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
variable {P : Morita.Bimodule A B} {n m : ℤ}

lemma rel_resR (G : Morita.DGFunctor C B) (p : P.ShiftsBound n) :
    (P.res (.id _) G).ShiftsBound n :=
  fun _ _ hm i k => p hm i (G.obj k)

lemma rel_res (F : Morita.DGFunctor C A) (G : Morita.DGFunctor D B)
    (ff : (Morita.toQuasiFunctor F).FullyFaithful) (surj : Function.Surjective F.obj)
    (p : P.ShiftsBound n) : (P.res F G).ShiftsBound n := by
  have h : (Morita.toQuasiFunctor F).bimodule.ShiftsBound 0 := by
    apply Morita.Bimodule.shiftsBound_representsColumn
    intro j
    obtain ⟨i, rfl⟩ := surj j
    exact ⟨i, _, ff.corep _⟩
  have h' := h.comp p
  rw [zero_add] at h'
  exact fun _ _ low i k => (h'.equiv (P.asRestriction F).symm) low i (G.obj k)

open OAI.CategoryTheory.DGCat.TensorUnit

lemma rel_groundR (p : P.ShiftsBound n) : (P.tensor Morita.scalarAlgebra.diagonal).ShiftsBound n :=
  (rel_res A.rightUnitor B.rightUnitor
    (Morita.toQuasiFunctor_fullyFaithful _ fun _ _ => (rightUnitorIso _).quasiIso)
    (fun i => ⟨(i, ()), rfl⟩) p).equiv
      (P.removeUnitRight.toDerivedIso fun _ _ => (rightUnitorIso _).quasiIso).symm

lemma rel_groundL (p : P.ShiftsBound n) : (Morita.scalarAlgebra.diagonal.tensor P).ShiftsBound n :=
  (rel_res A.leftUnitor B.leftUnitor
    (Morita.toQuasiFunctor_fullyFaithful _ fun _ _ => (leftUnitorIso _).quasiIso)
    (fun i => ⟨((), i), rfl⟩) p).equiv
      (P.removeUnitLeft.toDerivedIso fun _ _ => (leftUnitorIso _).quasiIso).symm

lemma rel_boxR (p : P.ShiftsBound n) (C : Morita.IndexedCategory K) :
    (P.tensor C.diagonal).ShiftsBound n := by
  rintro M s low ⟨⟩ ⟨j, k⟩
  let W := C.diagonal.res (.id _) (C.scalar k)
  have r : (A.diagonal.tensor W).ShiftsBound 0 := by
    apply Morita.Bimodule.shiftsBound_representsColumn
    rintro ⟨i, _⟩
    let pk := (C.identity.pointedAt k).restrict (.id _) (C.scalar k) k ()
    let t := (A.identity.pointedAt i).externalTensor pk
    refine ⟨_, t.point, t.point_degree, fun a => ?_⟩
    change Function.Bijective (fun x : (A ⊠ C).cohomHom (i, k) a =>
      x ⋄ (A ⊠ C).one _)
    simp only [Morita.cohomComp_id]
    exact Function.bijective_id
  have v := r.comp (rel_groundR p)
  rw [zero_add] at v
  let e := P.leftBalancedPairing.tensor W.rightBalancedPairing
  let d :=
    e.barMap.toDerivedIso (Morita.BalancedPairing.tensor_quasi _ _ P.leftAug_quasi W.rightAug_quasi)
  exact (v.equiv d) low () (j, ())

lemma rel_box {Q : Morita.Bimodule C D} (p : P.ShiftsBound n) (q : Q.ShiftsBound m) :
    (P.tensor Q).ShiftsBound (n+m) := by
  rintro M s low ⟨⟩ ⟨j, k⟩
  let W := P.res (.id _) (B.scalar j)
  have r : (W.tensor C.diagonal).ShiftsBound n := rel_boxR (rel_resR (B.scalar j) p) C
  have v := r.comp (rel_groundL q)
  let e := W.rightBalancedPairing.tensor Q.leftBalancedPairing
  let d :=
    e.barMap.toDerivedIso (Morita.BalancedPairing.tensor_quasi _ _ W.rightAug_quasi Q.leftAug_quasi)
  exact (v.equiv d) low () ((), k)

variable {S T : Morita.DGAlgebra}

/-- External product of left modules. -/
def tensorModule (X : Morita.LeftModule S) (Y : Morita.LeftModule T) : Morita.LeftModule (S ▪ T) :=
  (Morita.tensorLeftModules ⟨X, 0, Morita.Homogeneous.zero⟩ ⟨Y, 0,
        Morita.Homogeneous.zero⟩).bimodule

lemma rel_tensorModule {X : Morita.LeftModule S} {Y : Morita.LeftModule T} (x : X.ShiftsBound n)
    (y : Y.ShiftsBound m) :
    (tensorModule X Y).ShiftsBound (n+m) := by
  let f : Unit → Unit × Unit := fun _ => ((), ())
  exact rel_resR ((Morita.scalarAlgebra ▪ Morita.scalarAlgebra).scalar ())
    (rel_res ((S ⊠ T).inclusionFunctor f)
    ((Morita.scalarAlgebra ⊠ Morita.scalarAlgebra).inclusionFunctor f)
    (Morita.toQuasiFunctor_fullyFaithful _ fun _ _ => CochainMap.quasiIso_id _) (fun _ => ⟨(), rfl⟩) (rel_box x y))

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule

variable {A B C D : Morita.DGAlgebra}

lemma corepresentable_tensor {x : MarkedClass A B} {y : MarkedClass C D} (h : x.Corepresentable)
    (k : y.Corepresentable) :
    (x.tensor y).Corepresentable := by
  obtain ⟨P, rfl, h⟩ := h
  obtain ⟨Q, rfl, k⟩ := k
  exact ⟨P.tensor Q, (MarkedClass.tensor_eq ..).symm, corep_prod h k⟩

lemma rightAdjoint_corepresentable {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F) :
    r.pointedBimodule.toPointedAlgebraHom.Corepresentable :=
      ⟨_, rfl, r.generator_corepresentable ()⟩

lemma eq_rightAdjoint_of_counit {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F)
    {x : MarkedClass B A} (t : x.Corepresentable) (h : x ⋈ₘ F.pointedBimodule.toPointedAlgebraHom ≤
        MarkedClass.unit B) :
    x = r.pointedBimodule.toPointedAlgebraHom := by
  apply t.eq_of_le (rightAdjoint_corepresentable r)
  calc
    x = x ⋈ₘ MarkedClass.unit A := (MarkedClass.compose_unit ..).symm
    _ ≤ x ⋈ₘ F.pointedBimodule.toPointedAlgebraHom ⋈ₘ r.pointedBimodule.toPointedAlgebraHom := MarkedClass.mono le_rfl (adjunction_inequalities r).1
    _ ≤ MarkedClass.unit B ⋈ₘ r.pointedBimodule.toPointedAlgebraHom := by rw [←MarkedClass.assoc]; exact MarkedClass.mono h le_rfl
    _ = r.pointedBimodule.toPointedAlgebraHom := MarkedClass.unit_compose _

lemma adj_box {F : Morita.AlgebraMorphism A B} {G : Morita.AlgebraMorphism C D}
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) (t : Morita.RightAdjoint
        (Morita.AlgebraMorphism.prod F G)) :
    r.pointedBimodule.toPointedAlgebraHom.tensor s.pointedBimodule.toPointedAlgebraHom =
      t.pointedBimodule.toPointedAlgebraHom := by
  apply eq_rightAdjoint_of_counit t (corepresentable_tensor (rightAdjoint_corepresentable r) (rightAdjoint_corepresentable s))
  have h :
      F.pointedBimodule.toPointedAlgebraHom.tensor G.pointedBimodule.toPointedAlgebraHom =
        (Morita.AlgebraMorphism.prod F G).pointedBimodule.toPointedAlgebraHom :=
    MarkedClass.tensor_eq F.pointedBimodule G.pointedBimodule
  rw [←h, MarkedClass.tensor_compose, ←MarkedClass.tensor_unit]
  exact MarkedClass.tensor_mono (adjunction_inequalities r).2 (adjunction_inequalities s).2

attribute [local irreducible] Morita.AlgebraMorphism.prod

lemma tensorLeftModules_toPointedAlgebraHom (x : Morita.PointedLeftModule A ()) (y : Morita.PointedLeftModule C ()) :
    (Morita.tensorLeftModules x y).toPointedAlgebraHom = x.toPointedAlgebraHom.tensor
      y.toPointedAlgebraHom ⋈ₘ
      adjointClass (ho ((Morita.scalarAlgebra ▪ Morita.scalarAlgebra).scalar ())) := by
  rw [MarkedClass.tensor_eq]
  exact markedClass_resR (x.tensor y) ((Morita.scalarAlgebra ▪ Morita.scalarAlgebra).scalar ())

lemma adj_leftPair {F : Morita.AlgebraMorphism A B} {G : Morita.AlgebraMorphism C D}
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) (t : Morita.RightAdjoint
        (Morita.AlgebraMorphism.prod F G))
    (x : Morita.PointedLeftModule A ()) (y : Morita.PointedLeftModule C ()) :
    (Morita.tensorLeftModules (r.pointedBimodule.comp x)
        (s.pointedBimodule.comp y)).toPointedAlgebraHom =
      (t.pointedBimodule.comp (Morita.tensorLeftModules x y)).toPointedAlgebraHom := by
  rw [tensorLeftModules_toPointedAlgebraHom, MarkedClass.comp_eq, MarkedClass.comp_eq, MarkedClass.comp_eq,
    tensorLeftModules_toPointedAlgebraHom, ←MarkedClass.tensor_compose, MarkedClass.assoc, adj_box r s t]

def adj_tensorModule {F : Morita.AlgebraMorphism A B} {G : Morita.AlgebraMorphism C D}
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) (t : Morita.RightAdjoint
        (Morita.AlgebraMorphism.prod F G))
    (X : Morita.LeftModule A) (Y : Morita.LeftModule C) :
    Morita.DerivedEquivalence (tensorModule (r.bimodule ⊚ X) (s.bimodule ⊚ Y))
      (t.bimodule ⊚ tensorModule X Y) :=
  (MarkedClass.eq_iff.mp (adj_leftPair r s t ⟨X, 0, Morita.Homogeneous.zero⟩ ⟨Y, 0,
          Morita.Homogeneous.zero⟩)).some.map

theorem TensorBound.tensor (b : Morita.FractionCalculus)
    {S : Set (Morita.AlgebraCohomology A)} {T : Set (Morita.AlgebraCohomology B)}
    (s : Morita.OreSystem (Morita.generatedFamilies S)) (t : Morita.OreSystem
        (Morita.generatedFamilies T))
    {X : Morita.LeftModule A} {Y : Morita.LeftModule B} {n m : ℤ}
    (h : TensorBound S X n) (k : TensorBound T Y m) :
    TensorBound (Morita.TensorFractions.factors S T) (tensorModule X Y) (n+m) := by
  obtain ⟨_, F, l⟩ := b.localize _ s
  obtain ⟨_, G, p⟩ := b.localize _ t
  rw [tensorBound_loc b l F.rightAdjointData] at h
  rw [tensorBound_loc b p G.rightAdjointData] at k
  rw [tensorBound_loc b (l.tensor p) (Morita.AlgebraMorphism.prod F G).rightAdjointData]
  exact (rel_tensorModule h k).equiv (adj_tensorModule ..)

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds Skein.EnhancedSewing
  AnnularWords OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory

local instance pureDegreeLeg : Subsingleton (Legs .annulus) := inferInstanceAs (Subsingleton (Fin 1))

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {L : CurrentCharacterization} {T : JetRealization L D} {Z : AnnulusInTorus D.models}
  {c : SurfaceAlgebras}

structure AnnularComparison (a : c.Layers) (j : IntegrationFiltration T Z)
    (pin : Morita.DegreeZeroClass (vacuumEnd D.models R) ()) where
  comparison : DerivedHom (c.algebra .annulus) j.classicalVacuum
  iso : IsIso comparison
  edge_eq (p n) : adjointClass comparison ⋈ₘ (a.edge .annulus p n).zeroMark = (j.filtration.layer p n).zeroMark
  mark_eq : (j.compareVacuum.ring ((quasiFunctorClass comparison).algebraMap (c.legSeries .annulus 0).constantTerm)).val = pin.val
  compatible : c.Compatible
  lowerBound (p n m) : layerBound p n m → (a.edge .annulus p n).VanishesBelow m

namespace AnnularComparison

variable {a : c.Layers} {j : IntegrationFiltration T Z} {pin : Morita.DegreeZeroClass
    (vacuumEnd D.models R) ()}
    (r : AnnularComparison a j pin)

attribute [local instance] iso

abbrev annularMap := ho (c.parameterHom .annulus) ≫ r.comparison

lemma depict_seq {A B C : Morita.DGAlgebra} (f : DerivedHom A B) (g : DerivedHom B C) (x) :
    (representative (f ≫ g)).ring x = (representative g).ring ((representative f).ring x) := by
  rw [(Represents.representative _).ring, (Represents.representative f).ring,
      (Represents.representative g).ring, quasiFunctorClass_comp,
      Morita.AlgebraMorphismClass.comp_algebraMap]

lemma annularMap_seq (x) :
    (representative r.annularMap).ring x = (representative r.comparison).ring
      ((c.parameterArrow .annulus).ring x) := by
  rw [annularMap, depict_seq, (Represents.representative (ho _)).ring, ←(Represents.ho _).ring]

def signal : HolonomyFormula j pin where
  parameters := jets .annulus
  mild := parameterAlgebra.evenDiagonal _
  generators := annularParameter
  polynomial := parameterAlgebra.jetCoordinate_free _
  holonomy := representative r.annularMap
  maps_mark := by rw [r.annularMap_seq,(Represents.representative r.comparison).ring]; exact r.mark_eq
  depth := (Morita.ConeBound.of_bij ((Represents.representative r.comparison).qff () ())).vanishesBelow (r.compatible.depth _)
  layer_bounds p n m h := lower_iso (r.lowerBound p n m h) (r.edge_eq p n)

abbrev imageDenominators :=
  (representative r.annularMap).ring '' annularParameter.constantDenominators

lemma imageDenominators_eq :
    (representative r.comparison).ring '' (c.algebraDenominators .annulus false) =
      r.imageDenominators := by
  rw [SurfaceAlgebras.algebraDenominators, allowedDenominators_generic (0 : Legs .annulus),
      Set.image_image]
  congr 1; funext x; exact (r.annularMap_seq x).symm

lemma allowedDenominators_dew {c : SurfaceAlgebras} (h : c.Compatible) (s dia) :
    ∀ x ∈ c.algebraDenominators s dia, Morita.CentralFractions.CentralAntidiagonal x := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, g⟩ := (degreeZeroDenominators_dew _ hx).degree
  exact ⟨⟨n, Morita.JetEvaluation.map_degree _ _ g⟩, h.central s x⟩

lemma imageDenominators_ore : Morita.OreSystem (Morita.generatedFamilies r.imageDenominators) := by
  apply Morita.CentralFractions.centralAntidiagonal_ore
  rw [← r.imageDenominators_eq]
  rintro _ ⟨x, hx, rfl⟩
  have t := allowedDenominators_dew r.compatible _ _ x hx
  obtain ⟨n, g⟩ := t.degree
  refine ⟨⟨n, Morita.JetEvaluation.map_degree _ _ g⟩, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := (show Function.Surjective (representative r.comparison).ring from
    ((Represents.representative r.comparison).qff () ()).2) y
  exact (t.comm y).map _

structure LocalizedComparison where
  J : Morita.DGAlgebra
  S : Morita.DGAlgebra
  parametersMap : DerivedHom (jets .annulus) J
  algebraMap : DerivedHom j.classicalVacuum S
  localizedMap : DerivedHom J S
  «over» : parametersMap ≫ localizedMap = r.annularMap ≫ algebraMap
  localizes_parameters : Morita.IsLocalization (Morita.generatedFamilies annularParameter.constantDenominators) (representative parametersMap)
  localizes_algebra : Morita.IsLocalization (Morita.generatedFamilies r.imageDenominators) (representative algebraMap)
  calculations : c.LocalizedCalculations
  weightBounds : a.WeightBounds

namespace LocalizedComparison

variable {r} (k : r.LocalizedComparison)

abbrev compatibleC := r.comparison ≫ k.algebraMap

def square : c.LocalizationSquare .annulus where
  denominators := annularParameter.constantDenominators
  contains := (allowedDenominators_generic _).subset
  parameters := k.J
  algebra := k.S
  parametersMap := representative k.parametersMap
  algebraMap := representative k.compatibleC
  localizedMap := representative k.localizedMap
  localizes_parameters := k.localizes_parameters
  localizes_algebra := by
    rw [← allowedDenominators_generic]
    apply Localizes.loc _ (Morita.CentralFractions.centralAntidiagonal_ore
        (allowedDenominators_dew r.compatible _ _))
    rw [show _ = (representative k.algebraMap).ring.comp (representative r.comparison).ring from
      DFunLike.ext _ _ (depict_seq r.comparison k.algebraMap)]
    refine (Localizes.of_bijective (f := (representative r.comparison).ring)
        ((Represents.representative _).qff () ())).comp
      (Set.empty_subset _) ?_
    rw [r.imageDenominators_eq]
    exact localizes k.localizes_algebra
  commutes x := by
    rw [← depict_seq, k.over, depict_seq, r.annularMap_seq, compatibleC, depict_seq]

lemma generic_map {A B : Morita.DGAlgebra} (x : Morita.JetEvaluation A)
    (f : Morita.AlgebraMorphism A B) :
    (x.map f).constantDenominators = f.ring '' x.constantDenominators := by
  unfold Morita.JetEvaluation.constantDenominators
  rw [Set.image_image]
  rfl

def record : AnnulusChart r.signal where
  parameterLocalization := ⟨_, representative k.parametersMap, k.localizes_parameters⟩
  mild := k.square.evenDiagonal
  annulusLocalization := ⟨_, representative k.algebraMap, by rw [generic_map]; exact k.localizes_algebra⟩
  localizedHolonomy := representative k.localizedMap
  chart :=
    Represents.path ((Represents.representative k.parametersMap).comp (Represents.representative k.localizedMap))
      (by rw [k.over]; exact (Represents.representative r.annularMap).comp (Represents.representative k.algebraMap))
  exteriorBasis := k.calculations.exteriorBasis k.square
  rightAdjoint := (representative k.algebraMap).rightAdjointData
  layer_bounds p n m h := by
    have t :=
      (k.weightBounds.tensor_bounds .annulus p n m h).returns
        (Represents.representative r.comparison) (r.edge_eq p n)
    rw [r.imageDenominators_eq] at t
    exact (t.carry (representative k.algebraMap).rightAdjointData).rel (by
      rintro _ ⟨x, hx, rfl⟩
      exact (localizes k.localizes_algebra).inv x hx)

end LocalizedComparison
end AnnularComparison
end JetCharts

end

end OAI.Geometry.ExoticSphere
