module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
# Functions on affine schemes: geometric operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Sch
variable {X Y Z : Sch R}


section
set_option backward.isDefEq.respectTransparency false

lemma scheme_funcProbe (u : X ⟶ Y) :
    u.scheme.left ≫ Y.funcProbe =
      X.funcProbe ≫ spMap u.pullFun.toRingHom := by
  apply test_ext_left
  intro S _ f x
  rw [← Category.assoc, ← Over.comp_left, scheme_app, ← Category.assoc,
    ← spMap_eval, ← spMap_eval, ← spMap_comp]
  exact congrArg spMap (RingHom.ext fun w => (eval_pullFun u x w).symm)

lemma bcProj_funcProbe (X : Sch R) (a : R →+* S) :
    X.bcProj a ≫ X.funcProbe =
      (X.bc a).funcProbe ≫ spMap (X.funcBc a) := by
  apply test_ext_left
  intro T _ b x
  rw [← Category.assoc, bcProj_app, ← Category.assoc,
    ← spMap_eval, ← spMap_eval, ← spMap_comp]
  exact congrArg spMap (RingHom.ext fun w => (eval_funcBc a x w).symm)

end

lemma prop_pullFun (u : X ⟶ Y) [X.Aff] [Y.Aff]
    (P : MorphismProperty Scheme.{0}) [P.RespectsIso] :
    P u.scheme.left ↔ P (spMap u.pullFun.toRingHom) := by
  rw [← P.cancel_right_of_respectsIso _ Y.funcProbe, scheme_funcProbe,
    P.cancel_left_of_respectsIso]

lemma prop_func (X : Sch R) [X.Aff] (P : MorphismProperty Scheme.{0}) [P.RespectsIso] :
    P X.scheme.hom ↔ P (spMap (algebraMap R X.Func)) := by
  rw [← X.funcProbe_over, P.cancel_left_of_respectsIso]

attribute [local instance] Aff.scheme

instance (X : Sch R) [X.Aff] (a : R →+* S) : (X.bc a).Aff :=
  ⟨.of_isPullback (X.isPullback_bc a)⟩

private lemma of_spec {R S T U : CommRingCat.{0}} {f : R ⟶ S} {g : R ⟶ T} {i : S ⟶ U} {j : T ⟶ U}
    (h : IsPullback (Spec.map i) (Spec.map j) (Spec.map f) (Spec.map g)) :
    IsPushout f g i j := by
  have : IsPullback i.op j.op f.op g.op :=
    IsPullback.of_map_of_faithful Scheme.Spec h
  exact this.unop.flip

lemma isPushout_funcBc (X : Sch R) [X.Aff] (a : R →+* S) :
    IsPushout (CommRingCat.ofHom (algebraMap R X.Func)) (CommRingCat.ofHom a)
      (CommRingCat.ofHom (X.funcBc a))
      (CommRingCat.ofHom (algebraMap S (X.bc a).Func)) := by
  apply of_spec
  refine (X.isPullback_bc a).of_iso
    (asIso (X.bc a).funcProbe) (asIso X.funcProbe) (.refl _) (.refl _)
    (bcProj_funcProbe _ _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (X.bc a).funcProbe_over.symm
  · exact (Category.comp_id _).trans X.funcProbe_over.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

section Pullback

variable {W : Sch R} {p : W ⟶ X} {q : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
variable [X.Aff] [Y.Aff] [Z.Aff]

lemma PtPullback.aff (h : PtPullback p q u v) : W.Aff :=
  ⟨.of_isPullback h.scheme⟩

lemma PtPullback.isPushout (h : PtPullback p q u v) :
    IsPushout (CommRingCat.ofHom u.pullFun.toRingHom)
      (CommRingCat.ofHom v.pullFun.toRingHom)
      (CommRingCat.ofHom p.pullFun.toRingHom)
      (CommRingCat.ofHom q.pullFun.toRingHom) := by
  have := h.aff
  exact of_spec (h.scheme.of_iso (asIso W.funcProbe) (asIso X.funcProbe)
    (asIso Y.funcProbe) (asIso Z.funcProbe)
    (scheme_funcProbe p) (scheme_funcProbe q) (scheme_funcProbe u) (scheme_funcProbe v))

instance (u : X ⟶ Z) (v : Y ⟶ Z) : (fiberProd u v).Aff :=
  (fiberSquare _ _).aff

end Pullback

instance : (trivial R).Aff :=
  (aff_iff_model (trivialModel R)).mpr (inferInstanceAs (IsAffine (Spec (.of R))))

instance [X.Aff] [Y.Aff] : (X.prod Y).Aff :=
  let u (X : Sch R) : X ⟶ trivial R := ⟨fun _ _ => ⟨⟩, fun _ _ _ => rfl⟩
  have h : PtPullback (prodFst X Y) (prodSnd X Y) (u X) (u Y) :=
    ⟨rfl, fun h k => Prod.ext h k, fun x y _ => ⟨(x,y), rfl, rfl⟩⟩
  h.aff

section Product

open scoped TensorProduct

variable (X Y) [X.Aff] [Y.Aff]

def prodGpt : (X.prod Y).pts (X.Func ⊗[R] Y.Func) :=
  (X.mapPts Algebra.TensorProduct.includeLeft X.gpt,
    Y.mapPts Algebra.TensorProduct.includeRight Y.gpt)

lemma eval_prodGpt_left (x : X.Func) :
    (X.prod Y).eval (prodGpt X Y) ((prodFst X Y).pullFun x) = x ⊗ₜ[R] 1 := by
  rw [eval_pullFun]
  exact (X.eval_map_apply ..).trans (by simp)

lemma eval_prodGpt_right (y : Y.Func) :
    (X.prod Y).eval (prodGpt X Y) ((prodSnd X Y).pullFun y) = 1 ⊗ₜ[R] y := by
  rw [eval_pullFun]
  exact (Y.eval_map_apply ..).trans (by simp)

/-- Extensionality for maps out of functions on a product. -/
lemma prod_func_ext {f g : (X.prod Y).Func →+* S}
    (h : ∀ x, f ((prodFst X Y).pullFun x) = g ((prodFst X Y).pullFun x))
    (k : ∀ y, f ((prodSnd X Y).pullFun y) = g ((prodSnd X Y).pullFun y)) :
    f = g := by
  have e : g.comp (algebraMap _ _) = f.comp (algebraMap R _) := by
    ext r
    simpa using (h (algebraMap _ _ r)).symm
  obtain ⟨p,hp⟩ := eval_surj (X := X.prod Y) (u := f) rfl
  obtain ⟨q,hq⟩ := eval_surj e
  rw [← hp, ← hq] at h k
  have h1 : p.1 = q.1 := X.eval_injective (RingHom.ext fun x =>
    (eval_pullFun (prodFst X Y) p x).symm.trans ((h x).trans (eval_pullFun _ _ _)))
  have h2 : p.2 = q.2 := Y.eval_injective (RingHom.ext fun y =>
    (eval_pullFun (prodSnd X Y) p y).symm.trans ((k y).trans (eval_pullFun _ _ _)))
  rw [← hq]
  exact hp.symm.trans (congrArg _ (Prod.ext h1 h2))

def prodFuncEquiv : (X.prod Y).Func ≃ₐ[R] (X.Func ⊗[R] Y.Func) :=
  .ofAlgHom ((X.prod Y).evalPts (prodGpt X Y))
    (Algebra.TensorProduct.productMap (prodFst X Y).pullFun (prodSnd X Y).pullFun)
    (by ext <;> simp [evalPts, -eval_pullFun, eval_prodGpt_left, eval_prodGpt_right]) (by
      apply AlgHom.coe_ringHom_injective
      apply prod_func_ext <;> simp [evalPts, -eval_pullFun, eval_prodGpt_left, eval_prodGpt_right])

@[simp] lemma prodFuncEquiv_apply (w : (X.prod Y).Func) :
    prodFuncEquiv X Y w = (X.prod Y).eval (prodGpt X Y) w := rfl

@[simp] lemma prodFuncEquiv_symm_tmul (x : X.Func) (y : Y.Func) :
    (prodFuncEquiv X Y).symm (x ⊗ₜ[R] y) =
      (prodFst X Y).pullFun x * (prodSnd X Y).pullFun y := rfl

end Product
end Sch

open scoped TensorProduct

/-- Tensor form of a ring-categorical pushout. -/
lemma equiv_of_isPushout (B C D : Type) [CommRing B] [CommRing C] [CommRing D]
    [Algebra R B] [Algebra R C] [Algebra B D] (g : C →+* D)
    (h : IsPushout (CommRingCat.ofHom (algebraMap R B)) (CommRingCat.ofHom (algebraMap R C))
      (CommRingCat.ofHom (algebraMap B D)) (CommRingCat.ofHom g)) :
    ∃ e : (B ⊗[R] C) ≃ₐ[B] D, ∀ (b : B) (c : C), e (b ⊗ₜ c) = b • g c := by
  let := g.toAlgebra
  let := ((algebraMap B D).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B D := .of_algebraMap_eq' rfl
  have : IsScalarTower R C D :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout R B C D :=
    CommRingCat.isPushout_iff_isPushout.mp h
  exact ⟨Algebra.IsPushout.equiv R B C D, fun b c => by
    rw [Algebra.IsPushout.equiv_tmul, Algebra.smul_def]
    rfl⟩

namespace Sch

section
variable (X : Sch R) [X.Aff] (S : Type) [CommRing S] [Algebra R S]

def tensorFuncBc :
    (S ⊗[R] X.Func) ≃ₐ[S] (X.bc (algebraMap R S)).Func :=
  (equiv_of_isPushout _ _ _ (X.funcBc (algebraMap R S))
    (isPushout_funcBc ..).flip).choose

@[simp] lemma tensorFuncBc_tmul (s : S) (x : X.Func) :
    X.tensorFuncBc S (s ⊗ₜ x) = s • X.funcBc (algebraMap R S) x :=
  (equiv_of_isPushout _ _ _ _ (isPushout_funcBc ..).flip).choose_spec ..
end

section Coord

variable {X : Sch R}

/-- The test point exhibits this scheme as affine with coordinate ring `S`. -/
def Univ {a : R →+* S} (x : X.pt a) : Prop := IsIso (X.ofPt x)

lemma univ_specId (a : R →+* S) : Univ (specId a) := by
  unfold Univ
  have : (spec a).ofPt (specId a) = 𝟙 _ := hom_ext fun _ _ => rfl
  rw [this]
  infer_instance

variable {a : R →+* S} {x : X.pt a}

lemma univ_iff : Univ x ↔
    ∀ {T} [CommRing T] (b : R →+* T), Function.Bijective
      (fun i : {i : S →+* T // i.comp a = b} => X.map i.val i.property x) :=
  isIso_iff_app (X.ofPt x)

lemma Univ.aff (h : Univ x) : X.Aff := by
  unfold Univ at h
  exact Aff.of_iso (asIso (X.ofPt x)).symm

lemma univ_gpt (X : Sch R) [X.Aff] : Univ X.gpt := by
  rw [univ_iff]
  intro T _ b
  refine ⟨?_, fun x => ⟨⟨X.eval x,eval_over x⟩,map_eval_gpt x⟩⟩
  intro i j hij
  have := congrArg X.eval hij
  rw [eval_map, eval_map, eval_gpt] at this
  exact Subtype.ext this

lemma Univ.bijective (h : Univ x) : Function.Bijective (X.eval x) := by
  have := h.aff
  rw [univ_iff] at h
  obtain ⟨⟨i,hi⟩, e⟩ := (h _).surjective X.gpt
  change X.map i hi x = X.gpt at e
  have hi₁ : i.comp (X.eval x) = RingHom.id _ := by
    rw [← eval_map i hi, e, eval_gpt]
  have hi₂ : (X.eval x).comp i = RingHom.id _ := by
    let w := ringHom_triangle hi (eval_over x)
    have : (⟨_,w⟩ : {j : S →+* S // j.comp a = a}) = ⟨.id _, rfl⟩ := (h a).injective (by
      change X.map _ w _ = X.map (.id S) _ x
      rw [← map_map _ _ hi _ (eval_over x), e, map_eval_gpt, map_id])
    exact congrArg Subtype.val this
  exact ⟨Function.LeftInverse.injective (g := i) (fun _ => DFunLike.congr_fun hi₁ _),
    fun s => ⟨i s, DFunLike.congr_fun hi₂ _⟩⟩

def Univ.algEquiv [Algebra R S] {x : X.pts S} (h : Univ x) : X.Func ≃ₐ[R] S :=
  AlgEquiv.ofBijective (X.evalPts x) h.bijective

@[simp] lemma Univ.algEquiv_apply [Algebra R S] {x : X.pts S} (h : Univ x) (f : X.Func) :
    h.algEquiv f = X.eval x f := rfl

lemma Univ.of_iso {Y : Sch R} (h : Univ x) (e : X ≅ Y) :
    Univ (e.hom.app a x) := by
  unfold Univ at *
  rw [← ofPt_comp]
  infer_instance

end Coord

end Sch

namespace GS
instance (G : GS R) [G.Aff] (a : R →+* S) : (G.bc a).Aff :=
  inferInstanceAs (G.space.bc a).Aff

instance : (trivial R).Aff := inferInstanceAs (Sch.trivial R).Aff

instance (G H : GS R) [G.Aff] [H.Aff] : (G.prod H).Aff :=
  inferInstanceAs (G.space.prod H.space).Aff

instance {G H J : GS R} [G.Aff] [H.Aff] [J.Aff] (i : G ⟶ J) (j : H ⟶ J) :
    (fiberProd i j).Aff :=
  Sch.PtPullback.aff (fiberSquare i j)

instance {G H : GS R} [G.Aff] [H.Aff] (f : G ⟶ H) : (ker f).Aff :=
  Sch.PtPullback.aff (kerSquare f)

abbrev Univ (G : GS R) {a : R →+* S} (x : G.pt a) := G.space.Univ x

instance : (Ga R).Aff := (Sch.aff_iff_model (Ga.model R)).mpr (inferInstanceAs
  (IsAffine (Spec (.of (Polynomial R)))))

instance : (Gm R).Aff := (Sch.aff_iff_model (Gm.model R)).mpr (inferInstanceAs
  (IsAffine (Spec (.of (LaurentPolynomial R)))))
end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
