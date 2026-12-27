module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Fiber products and kernels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

instance : HasFiniteLimits (Sch R) :=
  ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence (toOver R)⟩

variable {P X Y Z : Sch R}

structure PtPullback (p : P ⟶ X) (q : P ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z) : Prop where
  w : p ≫ u = q ≫ v
  ext {S : Type} [CommRing S] {f : R →+* S} {z z' : P.pt f}
    (h : p.app f z = p.app f z') (k : q.app f z = q.app f z') : z = z'
  lift {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) (y : Y.pt f)
    (e : u.app f x = v.app f y) : ∃ z, p.app f z = x ∧ q.app f z = y

variable {p : P ⟶ X} {q : P ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

lemma PtPullback.of (h : IsPullback p q u v) : PtPullback p q u v where
  w := h.w
  ext {S} _ {f z z'} a b :=
    (P.ofPtEquiv f).injective (by
      change P.ofPt z = _
      apply h.hom_ext <;> change _ = P.ofPt z' ≫ _ <;> rw [ofPt_comp, ofPt_comp]
      · rw [a]
      · rw [b])
  lift {S} _ {f} x y e := by
    obtain ⟨t,ht,kt⟩ := h.exists_lift (X.ofPt x) (Y.ofPt y)
      (by rw [ofPt_comp, ofPt_comp, e])
    exact ⟨_, by rw [← comp_app, ht, ofPt_app_id], by rw [← comp_app, kt, ofPt_app_id]⟩

lemma PtPullback.pb (h : PtPullback p q u v) : IsPullback p q u v := by
  apply IsPullback.mk' h.w
  · intro W a b ha hb
    exact hom_ext (fun f x => h.ext congr($(ha).app f x) congr($(hb).app f x))
  · intro W a b e
    have lift {S} [CommRing S] (f : R →+* S) (x : W.pt f) :
        ∃ z, p.app f z = a.app f x ∧ q.app f z = b.app f x :=
      h.lift _ _ congr($(e).app f x)
    choose t ht kt using @lift
    refine ⟨⟨t,?_⟩, hom_ext ht, hom_ext kt⟩
    intro S T _ _ f g i hi x
    apply h.ext
    · rw [ht, p.naturality, ht, a.naturality]
    · rw [kt, q.naturality, kt, b.naturality]

lemma PtPullback.bc (h : PtPullback p q u v) (a : R →+* S) :
    PtPullback (p.bc a) (q.bc a) (u.bc a) (v.bc a) where
  w := congrArg (baseChange a).map h.w
  ext hp hq := h.ext hp hq
  lift x y e := h.lift x y e

lemma pb_scheme (h : IsPullback p q u v) :
    IsPullback p.scheme.left q.scheme.left u.scheme.left v.scheme.left :=
  (h.map (toOver R)).map (Over.forget _)

lemma PtPullback.scheme (h : PtPullback p q u v) :
    IsPullback p.scheme.left q.scheme.left u.scheme.left v.scheme.left :=
  pb_scheme h.pb

variable (u v)

abbrev FiberPair (f : R →+* S) :=
  {z : X.pt f × Y.pt f // u.app f z.1 = v.app f z.2}

section

variable {pt : {S : Type} → [CommRing S] → (R →+* S) → Type}
  {map : {S T : Type} → [CommRing S] → [CommRing T] → {f : R →+* S} → {g : R →+* T} →
    (i : S →+* T) → i.comp f = g → pt f → pt g}

def modelVia (X : Sch R) (e : ∀ {S} [CommRing S] (f : R →+* S), pt f ≃ X.pt f)
    (h : ∀ {S T} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (w : i.comp f = g) x, e g (map i w x) = X.map i w (e f x)) :
    SchemeModel (@pt) (@map) where
  obj := X.scheme
  equiv f := (e f).trans (X.model.equiv f)
  naturality i w x := by simp only [Equiv.trans_apply, h, X.model.naturality]

end

@[instance_reducible]
def pairMap {f : R →+* S} {g : R →+* T} (i : S →+* T) (w : i.comp f = g)
    (x : FiberPair u v f) : FiberPair u v g :=
  ⟨(X.map i w x.val.1, Y.map i w x.val.2), by
    rw [u.naturality, v.naturality, x.property]⟩

variable {u v}

@[instance_reducible]
def PtPullback.equiv (h : PtPullback p q u v) (f : R →+* S) :
    P.pt f ≃ FiberPair u v f :=
  Equiv.ofBijective (fun z => ⟨(p.app f z, q.app f z), congr($(h.w).app f z)⟩) (by
    constructor
    · intro _ _ e
      exact h.ext congr($(e).val.1) congr($(e).val.2)
    · rintro ⟨⟨x,y⟩,e⟩
      obtain ⟨z,rfl,rfl⟩ := h.lift x y e
      exact ⟨_, rfl⟩)

lemma PtPullback.equiv_map (h : PtPullback p q u v) {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (w : i.comp f = g) (z : P.pt f) :
    h.equiv g (P.map i w z) = pairMap u v i w (h.equiv f z) :=
  Subtype.ext (Prod.ext (p.naturality i w z) (q.naturality i w z))

lemma PtPullback.pair_repr (h : PtPullback p q u v) :
    Nonempty (SchemeModel (fun f => FiberPair u v f) (fun i w => pairMap u v i w)) :=
  ⟨modelVia P (fun f => (h.equiv f).symm) (by
    intro S T _ _ f g i w x
    apply (h.equiv g).injective
    rw [Equiv.apply_symm_apply, h.equiv_map, Equiv.apply_symm_apply])⟩

variable (u v)

/-- Pointwise fiber product. -/
@[instance_reducible]
def fiberProd : Sch R where
  pt f := FiberPair u v f
  map := pairMap u v
  representable := (PtPullback.of (.of_hasPullback u v)).pair_repr

@[instance_reducible]
def fiberFst : fiberProd u v ⟶ X := ⟨fun _ x => x.val.1, fun _ _ _ => rfl⟩

@[instance_reducible]
def fiberSnd : fiberProd u v ⟶ Y := ⟨fun _ x => x.val.2, fun _ _ _ => rfl⟩

lemma fiberSquare : PtPullback (fiberFst u v) (fiberSnd u v) u v where
  w := hom_ext (fun _ x => x.property)
  ext h k := Subtype.ext (Prod.ext h k)
  lift x y e := ⟨⟨(x,y),e⟩, rfl, rfl⟩

variable {u v}

@[instance_reducible]
def fiberLift (p : P ⟶ X) (q : P ⟶ Y) (e : p ≫ u = q ≫ v) :
    P ⟶ fiberProd u v where
  app f z := ⟨(p.app f z, q.app f z), congr($(e).app f z)⟩
  naturality i w z := Subtype.ext (Prod.ext (p.naturality i w z) (q.naturality i w z))

end Sch

namespace GS

variable {P X Y Z : GS R}

abbrev PtPullback (p : P ⟶ X) (q : P ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z) :=
  Sch.PtPullback p.space q.space u.space v.space

variable {p : P ⟶ X} {q : P ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

variable (u v)

@[instance_reducible]
def fiberSubgroup (f : R →+* S) : AddSubgroup (X.pt f × Y.pt f) :=
  ((u.app f).comp (.fst _ _)).eqLocus ((v.app f).comp (.snd _ _))

@[instance_reducible]
def fiberProd : GS R where
  pt f := fiberSubgroup u v f
  group _ := inferInstance
  map {_ _} _ _ {f g} i w :=
    (((X.prod Y).map i w).domRestrict (fiberSubgroup u v f)).codRestrict (fiberSubgroup u v g)
      (fun x => (Sch.pairMap u.space v.space i w x).property)
  representable := (Sch.fiberProd u.space v.space).representable

@[instance_reducible]
def fiberFst : fiberProd u v ⟶ X where
  app f := (AddMonoidHom.fst _ _).domRestrict (fiberSubgroup u v f)
  naturality _ _ _ := rfl

@[instance_reducible]
def fiberSnd : fiberProd u v ⟶ Y where
  app f := (AddMonoidHom.snd _ _).domRestrict (fiberSubgroup u v f)
  naturality _ _ _ := rfl

lemma fiberSquare : PtPullback (fiberFst u v) (fiberSnd u v) u v :=
  Sch.fiberSquare u.space v.space

variable {u v}

@[instance_reducible]
def fiberLift (p : P ⟶ X) (q : P ⟶ Y) (e : p ≫ u = q ≫ v) :
    P ⟶ fiberProd u v where
  app f := ((p.app f).prod (q.app f)).codRestrict (fiberSubgroup u v f)
    (fun z => congr($(e).app f z))
  naturality i w z := Subtype.ext (Prod.ext (p.naturality i w z) (q.naturality i w z))

lemma PtPullback.comm (h : PtPullback p q u v) : p ≫ u = q ≫ v :=
  (forgetSpace R).map_injective h.w

lemma isPullback_fiber (u : X ⟶ Z) (v : Y ⟶ Z) :
    IsPullback (fiberFst u v) (fiberSnd u v) u v :=
  IsPullback.mk' (fiberSquare u v).comm
    (fun _ _ _ e f => hom_ext (fun a x => (fiberSquare u v).ext
      congr($(e).app a x) congr($(f).app a x)))
    (fun _ p q e => ⟨fiberLift p q e,rfl,rfl⟩)

lemma PtPullback.isPullback (h : PtPullback p q u v) : IsPullback p q u v := by
  let e := isoOfBijective (fiberLift p q h.comm)
    (fun f => (h.equiv f).bijective)
  apply (isPullback_fiber u v).of_iso e.symm (.refl _) (.refl _) (.refl _)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← cancel_epi e.hom,
      Iso.hom_inv_id_assoc]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← cancel_epi e.hom,
      Iso.hom_inv_id_assoc]
    rfl
  · simp
  · simp

lemma ptPullback_of (h : IsPullback p q u v) : PtPullback p q u v := by
  apply Sch.PtPullback.of
  apply (fiberSquare u v).pb.of_iso
    ((forgetSpace R).mapIso ((isPullback_fiber u v).isoIsPullback X Y h))
    (.refl _) (.refl _) (.refl _)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (forgetSpace R).map ((isPullback_fiber u v).isoIsPullback_hom_fst X Y h).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (forgetSpace R).map ((isPullback_fiber u v).isoIsPullback_hom_snd X Y h).symm
  · simp
  · simp

lemma isZero_trivial (R : Type) [CommRing R] : IsZero (trivial R) :=
  (IsZero.iff_id_eq_zero _).mpr (hom_ext (fun _ _ => rfl))

instance : HasZeroObject (GS R) := (isZero_trivial R).hasZeroObject

instance : HasFiniteLimits (GS R) := by
  have : HasPullbacks (GS R) :=
    @hasPullbacks_of_hasLimit_cospan _ _ (fun _ _ _ {u v} => (isPullback_fiber u v).hasPullback)
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

variable (u)

/-- Pointwise kernel. -/
@[instance_reducible]
def ker : GS R where
  pt f := (u.app f).ker
  group _ := inferInstance
  map {_ _} _ _ {f g} i w :=
    ((X.map i w).domRestrict (u.app f).ker).codRestrict (u.app g).ker (fun x => by
      have h : u.app f x.val = 0 := x.property
      change u.app g (X.map i w x.val) = 0
      rw [u.naturality, h, map_zero])
  representable :=
    ⟨Sch.modelVia (fiberProd u (0 : trivial R ⟶ Z)).space
      (fun _ => {
        toFun := fun x => ⟨(x.val,.unit), x.property⟩
        invFun := fun z => ⟨z.val.1, z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }) (fun _ _ _ => rfl)⟩

@[instance_reducible]
def kerι : ker u ⟶ X where
  app f := (u.app f).ker.subtype
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma kerι_comp : kerι u ≫ u = 0 :=
  hom_ext (fun _ x => x.property)

lemma kerSquare :
    PtPullback (kerι u) 0 u (0 : trivial R ⟶ Z) where
  w := Sch.hom_ext (fun _ x => x.property)
  ext h _ := Subtype.ext h
  lift x _ e := ⟨⟨x,e⟩,rfl,rfl⟩

@[simp] lemma kerι_app (f : R →+* S) (x : (ker u).pt f) :
    (kerι u).app f x = x.val := rfl

variable {u}

@[instance_reducible]
def kerLift (p : P ⟶ X) (e : p ≫ u = 0) : P ⟶ ker u where
  app f := (p.app f).codRestrict (u.app f).ker (fun x => congr($(e).app f x))
  naturality i w x := Subtype.ext (p.naturality i w x)

@[reassoc (attr := simp)] lemma kerLift_ι (p : P ⟶ X) (e : p ≫ u = 0) :
    kerLift p e ≫ kerι u = p := rfl

instance : Mono (kerι u) where
  right_cancellation _ _ h := hom_ext (fun f x => Subtype.ext congr($(h).app f x))

variable (u)

lemma bc_ker (a : R →+* S) : (ker u).bc a = ker (u.bc a) := rfl

def isLimitKer : IsLimit (KernelFork.ofι (kerι u) (kerι_comp u)) :=
  KernelFork.IsLimit.ofι _ _ kerLift kerLift_ι (fun _ _ _ h =>
    (cancel_mono (kerι u)).mp h)

lemma mono_iff_app : Mono u ↔ ∀ {S} [CommRing S] (f : R →+* S), Function.Injective (u.app f) := by
  constructor
  · intro hu S _ f
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : kerι u = 0 := (cancel_mono u).mp (by simp)
    exact congr($(h).app f ⟨x,hx⟩)
  · exact fun h => ⟨fun _ _ e => hom_ext (fun f x => h f congr($(e).app f x))⟩

lemma isIso_iff_app :
    IsIso u ↔ ∀ {S} [CommRing S] (f : R →+* S), Function.Bijective (u.app f) := by
  constructor
  · exact fun _ _ _ f => (isoPt (asIso u) f).bijective
  · exact fun h => inferInstanceAs (IsIso (isoOfBijective u h).hom)

end GS

namespace Sch

variable {X Y : Sch R} (u : X ⟶ Y)

lemma mono_iff_app : Mono u ↔ ∀ {S} [CommRing S] (f : R →+* S), Function.Injective (u.app f) := by
  constructor
  · intro hu S _ f x y h
    apply (X.ofPtEquiv f).injective
    change X.ofPt x = X.ofPt y
    rw [← cancel_mono u, ofPt_comp, ofPt_comp, h]
  · exact fun h => ⟨fun _ _ e => hom_ext (fun f x => h f congr($(e).app f x))⟩

lemma isIso_iff_app :
    IsIso u ↔ ∀ {S} [CommRing S] (f : R →+* S), Function.Bijective (u.app f) := by
  constructor
  · exact fun _ _ _ f => (isoPt (asIso u) f).bijective
  · exact fun h => inferInstanceAs (IsIso (isoOfBijective u h).hom)

lemma mono_scheme_iff : Mono u.scheme.left ↔ Mono u :=
  (toOver R ⋙ Over.forget _).mono_map_iff_mono u

lemma isIso_scheme_iff : IsIso u.scheme.left ↔ IsIso u := by
  change IsIso ((toOver R ⋙ Over.forget _).map u) ↔ _
  exact ⟨fun _ => isIso_of_reflects_iso u (toOver R ⋙ Over.forget _), fun _ => inferInstance⟩

end Sch

namespace GS

variable {X Y : GS R} (u : X ⟶ Y)

lemma mono_scheme_iff : Mono u.scheme.left ↔ Mono u :=
  (Sch.mono_scheme_iff u.space).trans ((Sch.mono_iff_app u.space).trans (mono_iff_app u).symm)

lemma isIso_scheme_iff : IsIso u.scheme.left ↔ IsIso u :=
  (Sch.isIso_scheme_iff u.space).trans ((Sch.isIso_iff_app u.space).trans (isIso_iff_app u).symm)

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
