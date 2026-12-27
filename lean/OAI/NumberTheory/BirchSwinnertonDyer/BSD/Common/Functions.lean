module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density

/-!
# Global functions in affine functor-of-points language
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Sch
variable {X Y Z : Sch R} {f : R →+* S} {g : R →+* T}

/-- Ring of global functions on `X`. -/
def Func (X : Sch R) : Type := Γ(X.scheme.left, ⊤)

instance : CommRing X.Func :=
  inferInstanceAs (CommRing Γ(X.scheme.left, ⊤))

def funcGamma (X : Sch R) : X.Func ≃+* Γ(X.scheme.left, ⊤) :=
  RingEquiv.refl _

def funcProbe (X : Sch R) : X.scheme.left ⟶ Spec (.of X.Func) :=
  X.scheme.left.toSpecΓ


lemma funcProbe_comp_bijective (X : Sch R) :
    Function.Bijective (fun a : S →+* X.Func => X.funcProbe ≫ spMap a) := by
  let E : (S →+* X.Func) ≃ (.of S ⟶ Γ(X.scheme.left, ⊤)) :=
    ⟨CommRingCat.ofHom, CommRingCat.Hom.hom, fun _ => rfl, fun _ => rfl⟩
  let e := (E.trans Quiver.Hom.opEquiv).trans
    (ΓSpec.adjunction.homEquiv X.scheme.left (.op (.of S)))
  have he : (fun a : S →+* X.Func => X.funcProbe ≫ spMap a) =
      (e : (S →+* X.Func) → (X.scheme.left ⟶ Spec (.of S))) := by
    funext a
    exact (ΓSpec.adjunction.homEquiv_apply X.scheme.left _
      ((E.trans Quiver.Hom.opEquiv) a)).symm
  exact he.symm ▸ e.bijective

instance : Algebra R X.Func :=
  ((X.funcProbe_comp_bijective.surjective X.scheme.hom).choose).toAlgebra

lemma funcProbe_over :
    X.funcProbe ≫ spMap (algebraMap R X.Func) = X.scheme.hom :=
  (X.funcProbe_comp_bijective.surjective X.scheme.hom).choose_spec

/-- Evaluation at a point. -/
def eval (X : Sch R) (x : X.pt f) : X.Func →+* S :=
  spPreimage ((X.model.equiv f x).left ≫ X.funcProbe)

lemma spMap_eval (x : X.pt f) :
    spMap (X.eval x) = (X.model.equiv f x).left ≫ X.funcProbe :=
  spMap_spPreimage _

set_option backward.isDefEq.respectTransparency false in
lemma eval_over (x : X.pt f) : (X.eval x).comp (algebraMap R X.Func) = f := by
  apply spMap_injective
  rw [spMap_comp, spMap_eval, Category.assoc, funcProbe_over]
  exact Over.w _

lemma eval_map (i : S →+* T) (w : i.comp f = g) (x : X.pt f) :
    X.eval (X.map i w x) = i.comp (X.eval x) := by
  apply spMap_injective
  rw [spMap_comp, spMap_eval, spMap_eval, X.model.naturality]
  exact Category.assoc _ _ _

@[simp] lemma eval_map_apply (i : S →+* T) (w : i.comp f = g) (x : X.pt f) (a : X.Func) :
    X.eval (X.map i w x) a = i (X.eval x a) :=
  DFunLike.congr_fun (eval_map i w x) _

@[simp] lemma eval_algebraMap (x : X.pt f) (r : R) :
    X.eval x (algebraMap R X.Func r) = f r :=
  DFunLike.congr_fun (eval_over x) _

section

set_option backward.isDefEq.respectTransparency false

lemma eval_hom_ext {u v : S →+* X.Func}
    (h : ∀ {T} [CommRing T] {a : R →+* T} (x : X.pt a),
      (X.eval x).comp u = (X.eval x).comp v) : u = v := by
  apply (funcProbe_comp_bijective _).injective
  apply AffineDensity.ext
  intro T t
  let a := spPreimage (t ≫ X.scheme.hom)
  obtain ⟨x, hx⟩ := (X.model.equiv a).surjective
    (Over.homMk t (spMap_spPreimage _).symm)
  have hx' : (X.model.equiv a x).left = t := congrArg (·.left) hx
  rw [← hx', ← Category.assoc, ← Category.assoc,
    ← spMap_eval, ← spMap_comp, ← spMap_comp, h]

lemma exists_hom_eval_spec (u : X ⟶ spec f) :
    ∃ r : S →+* X.Func, ∀ {T} [CommRing T] {a : R →+* T} (x : X.pt a),
      (X.eval x).comp r = (u.app a x).val := by
  obtain ⟨r,hr⟩ := (funcProbe_comp_bijective X).surjective
    (modelHom _ (specModel f) u).left
  refine ⟨r, fun {T} _ {a} x => ?_⟩
  apply spMap_injective
  dsimp only at hr
  rw [spMap_comp, spMap_eval, Category.assoc, hr]
  exact congrArg (·.left) (modelHom_app X.model (specModel f) u a x)

end

lemma func_ext {u v : X.Func}
    (h : ∀ {T} [CommRing T] {a : R →+* T} (x : X.pt a), X.eval x u = X.eval x v) :
    u = v := by
  have : Polynomial.eval₂RingHom (algebraMap R X.Func) u =
      Polynomial.eval₂RingHom (algebraMap R X.Func) v := by
    apply eval_hom_ext
    intro T _ a x
    exact Polynomial.ringHom_ext (fun r => by simp) (by simp [h])
  simpa using DFunLike.congr_fun this Polynomial.X

section
variable (X)
variable (rhs : ∀ {S} [CommRing S] {a : R →+* S}, X.pt a → S)
variable (h : ∀ {S T} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (w : i.comp f = g) (x : X.pt f), rhs (X.map i w x) = i (rhs x))
include h

theorem exists_func : ∃ u, ∀ {T} [CommRing T] {a : R →+* T} (x : X.pt a),
    X.eval x u = rhs x := by
  let r : X ⟶ spec (Polynomial.C (R := R)) :=
    { app := fun a x => ⟨Polynomial.eval₂RingHom a (rhs x), by ext; simp⟩
      naturality := by
        intro _ _ _ _ f g i w x
        subst g
        apply Subtype.ext
        change Polynomial.eval₂RingHom _ _ = i.comp (Polynomial.eval₂RingHom _ _)
        exact Polynomial.ringHom_ext (fun r => by simp) (by simp [h]) }
  obtain ⟨e, he⟩ := exists_hom_eval_spec r
  exact ⟨e Polynomial.X, fun x => (DFunLike.congr_fun (he x) Polynomial.X).trans
    (Polynomial.eval₂_X _ _)⟩

/-- Global function from a natural pointwise formula. -/
def mkFunc : X.Func := (X.exists_func rhs h).choose

@[simp] theorem eval_mkFunc (x : X.pt f) :
    X.eval x (X.mkFunc @rhs @h) = rhs x :=
  (X.exists_func rhs h).choose_spec x

end

section
variable (X)
variable (rhs : ∀ {S} [CommRing S] {a : R →+* S}, X.pt a → T →+* S)
variable (h : ∀ {S U} [CommRing S] [CommRing U] {f : R →+* S} {g : R →+* U}
      (i : S →+* U) (w : i.comp f = g) (x : X.pt f), rhs (X.map i w x) = i.comp (rhs x))
include h

def mkFuncHom : T →+* X.Func where
  toFun b := X.mkFunc (fun x => rhs x b) (fun i w x => DFunLike.congr_fun (h i w x) b)
  map_zero' := func_ext fun x => by simp
  map_one' := func_ext fun x => by simp
  map_add' _ _ := func_ext fun x => by simp only [eval_mkFunc]; simp
  map_mul' _ _ := func_ext fun x => by simp only [eval_mkFunc]; simp

@[simp] theorem eval_mkFuncHom (x : X.pt f) (t : T) :
    X.eval x (X.mkFuncHom @rhs @h t) = rhs x t :=
  X.eval_mkFunc (fun x => rhs x t) (fun i w x => DFunLike.congr_fun (h i w x) t) x
end

def NatHom.pullFun (u : X ⟶ Y) : Y.Func →ₐ[R] X.Func :=
  { X.mkFuncHom (fun x => Y.eval (u.app _ x))
      (fun i w x => by rw [u.naturality, eval_map]) with
    commutes' := by
      intro r
      apply func_ext
      intro _ _ _ x
      simp }

@[simp] lemma eval_pullFun (u : X ⟶ Y) (x : X.pt f) (v : Y.Func) :
    X.eval x (u.pullFun v) = Y.eval (u.app f x) v := by
  simp [NatHom.pullFun]

lemma pullFun_comp (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z.Func) :
    (u ≫ v).pullFun w = u.pullFun (v.pullFun w) :=
  func_ext fun _ => by simp

@[simp] lemma pullFun_id (X : Sch R) (v : X.Func) :
    (𝟙 X : X ⟶ X).pullFun v = v :=
  func_ext fun _ => by simp

def funcEquiv (e : X ≅ Y) : Y.Func ≃ₐ[R] X.Func :=
  .ofAlgHom e.hom.pullFun e.inv.pullFun
    (by ext; simp [← pullFun_comp]) (by ext; simp [← pullFun_comp])

@[simp] lemma funcEquiv_apply (e : X ≅ Y) (w : Y.Func) :
    funcEquiv e w = e.hom.pullFun w := by rfl

def funcBc (X : Sch R) (a : R →+* S) : X.Func →+* (X.bc a).Func :=
  (X.bc a).mkFuncHom (fun {_} _ {b} x => X.eval (f := b.comp a) x)
    (fun i w x => eval_map i (right_whisker a w) x)

@[simp] lemma eval_funcBc (a : R →+* S) {b : S →+* T} (x : (X.bc a).pt b) (v : X.Func) :
    (X.bc a).eval x (X.funcBc a v) = X.eval (f := b.comp a) x v := by
  unfold funcBc
  rw [eval_mkFuncHom]

@[simp] lemma funcBc_char (X : Sch R) (a : R →+* S) (r : R) :
    X.funcBc a (algebraMap _ _ r) = algebraMap _ _ (a r) :=
  func_ext fun _ => by simp

@[expose] def evalPts (X : Sch R) [Algebra R S] (x : X.pts S) : X.Func →ₐ[R] S :=
  { X.eval x with commutes' := X.eval_algebraMap x }

/-- An affine scheme over `R`. -/
class Aff (X : Sch R) : Prop where
  scheme (X) : IsAffine X.scheme.left

lemma aff_iff_model (m : X.Model) : X.Aff ↔ IsAffine m.obj.left := by
  constructor
  · intro h
    have := h.scheme
    exact .of_isIso (h := by exact ‹_›) ((Over.forget _).mapIso (compareModel m X.model)).hom
  · intro h
    exact ⟨.of_isIso (h := by exact ‹_›) ((Over.forget _).mapIso (compareModel X.model m)).hom⟩

lemma Aff.of_iso (e : X ≅ Y) [Y.Aff] : X.Aff :=
  have : IsAffine Y.scheme.left := Aff.scheme Y
  ⟨.of_isIso (h := by exact ‹_›) ((Over.forget _).mapIso ((toOver R).mapIso e)).hom⟩

instance (a : R →+* S) : (spec a).Aff :=
  (aff_iff_model (specModel a)).mpr (inferInstanceAs (IsAffine (Spec (.of S))))

instance [h : X.Aff] : IsIso X.funcProbe := by
  have := h.scheme
  exact inferInstanceAs (IsIso X.scheme.left.toSpecΓ)

section
set_option backward.isDefEq.respectTransparency false
variable [X.Aff]

lemma eval_injective : Function.Injective (X.eval (f := f)) := by
  intro x y h
  apply (X.model.equiv f).injective
  ext1
  rw [← cancel_mono X.funcProbe, ← spMap_eval, ← spMap_eval, h]

def gpt (X : Sch R) [X.Aff] : X.pts X.Func :=
  (X.model.equiv _).symm (Over.homMk (inv X.funcProbe) (by
    rw [← cancel_epi X.funcProbe, IsIso.hom_inv_id_assoc]
    exact funcProbe_over.symm))

@[simp] lemma eval_gpt (X : Sch R) [X.Aff] :
    X.eval X.gpt = RingHom.id X.Func := by
  apply spMap_injective
  rw [spMap_eval, spMap_id, gpt, Equiv.apply_symm_apply]
  exact IsIso.inv_hom_id _

@[simp] lemma map_eval_gpt (x : X.pt f) :
    X.map (X.eval x) (eval_over x) X.gpt = x := by
  apply eval_injective
  rw [eval_map, eval_gpt]
  rfl

def affIso (X : Sch R) [X.Aff] : X ≅ spec (algebraMap R X.Func) where
  hom :=
    { app := fun _ x => ⟨X.eval x, eval_over x⟩
      naturality := fun _ _ _ => Subtype.ext (eval_map ..) }
  inv := X.ofPt X.gpt
  hom_inv_id := hom_ext fun _ => map_eval_gpt
  inv_hom_id := hom_ext fun a x => Subtype.ext (by
    change X.eval (X.map _ _ _) = _
    rw [eval_map, eval_gpt]
    rfl)

lemma eval_surj {u : X.Func →+* S} (w : u.comp (algebraMap R X.Func) = f) :
    ∃ x : X.pt f, X.eval x = u :=
  ⟨X.map u w X.gpt, by rw [eval_map, eval_gpt]; rfl⟩

end

@[expose] def ptsEquiv (X : Sch R) [X.Aff] (S : Type) [CommRing S] [Algebra R S] :
    X.pts S ≃ (X.Func →ₐ[R] S) where
  toFun := X.evalPts
  invFun u := X.map u.toRingHom u.comp_algebraMap X.gpt
  left_inv := map_eval_gpt
  right_inv u := AlgHom.ext (fun t => by
    change X.eval (X.map _ _ _) _ = _
    rw [eval_map, eval_gpt]
    rfl)

lemma pullFun_injective [Y.Aff] {u v : X ⟶ Y} (h : u.pullFun = v.pullFun) :
    u = v := by
  apply hom_ext
  intro S _ a x
  apply eval_injective
  ext t
  rw [← eval_pullFun, ← eval_pullFun, h]

def ofPullFun [Y.Aff] (v : Y.Func →ₐ[R] X.Func) : X ⟶ Y where
  app _ x := Y.map ((X.eval x).comp v.toRingHom)
    (by ext; simp) Y.gpt
  naturality i h x := by
    apply eval_injective
    simp only [eval_map]
    rfl

@[simp] lemma pullFun_ofPullFun [Y.Aff] (v : Y.Func →ₐ[R] X.Func) :
    (ofPullFun v).pullFun = v := by
  ext
  apply func_ext
  intro S _ a x
  rw [eval_pullFun]
  simp [ofPullFun, eval_map]

lemma pullFun_surjective [Y.Aff] :
    Function.Surjective (fun u : X ⟶ Y => u.pullFun) :=
  fun v => ⟨_, pullFun_ofPullFun v⟩

end Sch

namespace GS

abbrev Func (G : GS R) := G.space.Func
abbrev Aff (G : GS R) := G.space.Aff

variable {G H : GS R} {f : R →+* S} {g : R →+* T}

abbrev eval (G : GS R) (x : G.pt f) := G.space.eval x
abbrev evalPts (G : GS R) [Algebra R S] (x : G.pts S) := G.space.evalPts x
abbrev NatHom.pullFun (u : G ⟶ H) : H.Func →ₐ[R] G.Func := u.space.pullFun
abbrev gpt (G : GS R) [G.Aff] : G.pts G.Func := G.space.gpt
abbrev funcBc (G : GS R) (a : R →+* S) : G.Func →+* (G.bc a).Func := G.space.funcBc a

lemma eval_over (x : G.pt f) : (G.eval x).comp (algebraMap R G.Func) = f :=
  G.space.eval_over x

lemma eval_map (i : S →+* T) (w : i.comp f = g) (x : G.pt f) :
    G.eval (G.map i w x) = i.comp (G.eval x) :=
  G.space.eval_map i w x

@[simp] lemma eval_map_apply (i : S →+* T) (w : i.comp f = g) (x : G.pt f) (a : G.Func) :
    G.eval (G.map i w x) a = i (G.eval x a) :=
  DFunLike.congr_fun (eval_map i w x) _

@[simp] lemma eval_algebraMap (x : G.pt f) (r : R) :
    G.eval x (algebraMap R G.Func r) = f r :=
  DFunLike.congr_fun (eval_over x) _

lemma func_ext {u v : G.Func}
    (h : ∀ {T} [CommRing T] {a : R →+* T} (x : G.pt a), G.eval x u = G.eval x v) :
    u = v := Sch.func_ext h

@[simp] lemma eval_pullFun (u : G ⟶ H) (x : G.pt f) (v : H.Func) :
    G.eval x (u.pullFun v) = H.eval (u.app f x) v :=
  Sch.eval_pullFun u.space x v

@[simp] lemma eval_funcBc (a : R →+* S) {b : S →+* T} (x : (G.bc a).pt b) (v : G.Func) :
    (G.bc a).eval x (G.funcBc a v) = G.eval (f := b.comp a) x v :=
  G.space.eval_funcBc a x v

variable [G.Aff]

lemma eval_injective : Function.Injective (G.eval (f := f)) := Sch.eval_injective (X := G.space)

lemma eval_surj {u : G.Func →+* S} (w : u.comp (algebraMap R G.Func) = f) :
    ∃ x : G.pt f, G.eval x = u :=
  Sch.eval_surj w

@[simp] lemma eval_gpt (G : GS R) [G.Aff] :
    G.eval G.gpt = RingHom.id G.Func := Sch.eval_gpt _

@[simp] lemma map_eval_gpt (x : G.pt f) :
    G.map (G.eval x) (eval_over x) G.gpt = x :=
  Sch.map_eval_gpt (X := G.space) x

abbrev ptsEquiv (G : GS R) [G.Aff] (S : Type) [CommRing S] [Algebra R S] :
    G.pts S ≃ (G.Func →ₐ[R] S) := G.space.ptsEquiv S

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
