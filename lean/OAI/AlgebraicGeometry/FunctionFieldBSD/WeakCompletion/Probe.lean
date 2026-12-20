module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Descend
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.Pair.AffineLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# The Jouanolou probe and its fibre products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open CategoryTheory Limits _root_.AlgebraicGeometry

variable {K T S : Type} [CommRing K] [CommRing T] [CommRing S]

structure Probe (A : AGp (Sp K)) where
  av : A.AbVar
  B : Type
  [ring : CommRing B]
  π : Sp B ⟶ A.alg.X
  affine : IsAffineHom π
  smooth : Smooth π
  geo : GeometricallyConnected π
  lifts {T : Type} [CommRing T] (f : Sp T ⟶ A.alg.X) : ∃ g, g ≫ π = f

attribute [instance] Probe.ring

namespace Probe

attribute [local instance] affine smooth geo

variable {A : AGp (Sp K)} (P : Probe A)

def base : K →+* P.B := Sp.pre (P.π ≫ A.alg.π)

def proj (x : P.B →+* T) := Sp.map x ≫ P.π

lemma proj_comp (φ : T →+* S) (x : P.B →+* T) :
    P.proj (φ.comp x) = Sp.map φ ≫ P.proj x := by
  rw [proj,Sp.map_comp,Category.assoc]; rfl

lemma proj_base (x : P.B →+* T) :
    P.proj x ≫ A.alg.π = Sp.map (x.comp P.base) := by
  rw [proj,Category.assoc,Sp.map_comp,base,Sp.map_pre]

lemma base_eq {x : P.B →+* T} {s : K →+* T} (h : P.proj x ≫ A.alg.π = Sp.map s) :
    x.comp P.base = s := by
  rw [proj_base] at h
  exact (Function.LeftInverse.injective Sp.pre_map) h

lemma proj_surjective (f : Sp T ⟶ A.alg.X) : ∃ x, P.proj x = f := by
  obtain ⟨g,h⟩ := P.lifts f
  exact ⟨Sp.pre g, by rw [proj,Sp.map_pre,h]⟩

def atPt (x : P.B →+* T) {s : K →+* T} (h : x.comp P.base = s) : A.atPt s :=
  ⟨⟨P.proj x⟩,Scheme.pt.ext ((P.proj_base x).trans (congrArg Sp.map h))⟩

lemma base_of_proj {x : P.B →+* T} {s : K →+* T} {z : A.atPt s}
    (h : P.proj x = z.val.hom) : x.comp P.base = s :=
  P.base_eq (by rw [h]; exact congrArg Scheme.pt.hom z.2)

lemma good : TaylorGood P.base := by
  have := P.av.smooth
  have := P.av.geo
  have : Smooth (Sp.map P.base) := by rw [base, Sp.map_pre]; infer_instance
  have : GeometricallyConnected (Sp.map P.base) := by
    rw [base, Sp.map_pre]; exact GeometricallyConnected.comp _ _
  refine ⟨(Sp.smooth_map_iff _).mp inferInstance,?_,?_⟩
  · obtain ⟨x,hx⟩ := P.proj_surjective (0 : A.atPt (.id K)).val.hom
    exact ⟨x,P.base_of_proj hx⟩
  · intro k B _ _ l r b h
    have sq : IsPullback (Sp.map r) (Sp.map b) (Sp.map P.base) (Sp.map l) :=
      h.op.flip.map Scheme.Spec
    have : ConnectedSpace (Sp B) :=
      GeometricallyConnected.geometrically_connectedSpace _ _ _ sq
    have : Smooth (Sp.map b) := MorphismProperty.of_isPullback sq inferInstance
    have := (Sp.map b).isIntegral_of_smooth
    let e := (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv
    exact e.injective.isDomain e

lemma flat : P.base.Flat := P.good.smooth.flat

private lemma geo_iso {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f]
    [GeometricallyConnected g] : GeometricallyConnected (f ≫ g) := by
  rw [geometricallyConnected_iff,
    (geometrically (ConnectedSpace ·)).cancel_left_of_respectsIso, ← geometricallyConnected_iff]
  infer_instance

lemma nonempty (av : A.AbVar) : Nonempty (Probe A) := by
  have := av.projective
  have := IsProjective.isQuasiProjective A.alg.π
  obtain ⟨L,amp⟩ := IsQuasiProjective.exists_isAmple A.alg.π
  obtain ⟨X,f,aff,sm,space,lift⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.exists_space amp
  have prop (M : MorphismProperty Scheme) [IsZariskiLocalAtTarget M]
      (all : ∀ (Y : Scheme) (n : ℕ), M (𝔸(Fin n; Y) ↘ Y)) : M f := by
    choose U mem n a h using space
    have cov : ⨆ x, U x = ⊤ := top_unique fun x _ => (le_iSup U x) (mem x)
    refine IsZariskiLocalAtTarget.of_iSup_eq_top U cov fun x => ?_
    rw [← h,M.cancel_left_of_respectsIso]; apply all
  let : IsZariskiLocalAtTarget (@IsAffineHom.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  have : IsAffineHom f := prop (@IsAffineHom.{0}) (fun _ _ => inferInstance)
  have : GeometricallyConnected f := by
    refine ⟨prop _ ?_⟩
    intro Y n k _ y Z a b sq
    obtain ⟨h⟩ : GeometricallyIrreducible (𝔸(Fin n; Y) ↘ Y) := inferInstance
    have : IrreducibleSpace Z := h y a b sq
    infer_instance
  refine ⟨⟨av,Γ(X, ⊤),X.isoSpec.inv ≫ f,inferInstance,inferInstance,geo_iso ..,?_⟩⟩
  intro T _ g
  obtain ⟨u,hu⟩ := lift _ g
  exact ⟨u ≫ X.isoSpec.hom,by rw [Category.assoc,Iso.hom_inv_id_assoc,hu]⟩

/-- Ring map over the abelian variety. -/
def Lies (Q : Probe A) (l : P.B →+* Q.B) : Prop :=
  Sp.map l ≫ P.π = Q.π

variable {P} {Q R : Probe A} {l : P.B →+* Q.B}

lemma Lies.base (h : Lies P Q l) : l.comp P.base = Q.base :=
  P.base_eq (by rw [proj,h,Probe.base,Sp.map_pre])

lemma Lies.proj (h : Lies P Q l) (x : Q.B →+* T) :
    P.proj (x.comp l) = Q.proj x := by
  rw [proj_comp,Probe.proj,h]; rfl

lemma Lies.trans {r : Q.B →+* R.B} (h : Lies P Q l) (k : Lies Q R r) :
    Lies P R (r.comp l) := by rw [Lies,Sp.map_comp,Category.assoc,h,k]

structure Product (P Q : Probe A) where
  obj : Probe A
  l : P.B →+* obj.B
  r : Q.B →+* obj.B
  left : Lies P obj l
  right : Lies Q obj r
  pb : IsPullback (Sp.map l) (Sp.map r) P.π Q.π

instance : Nonempty (Product P Q) := by
  let X := pullback P.π Q.π
  let p := pullback.fst P.π Q.π
  let q := pullback.snd P.π Q.π
  have : IsAffine X := isAffine_of_isAffineHom p
  have := GeometricallyConnected.comp p P.π
  let R : Probe A := ⟨P.av,Γ(X, ⊤),X.isoSpec.inv ≫ p ≫ P.π,
    inferInstance,inferInstance,geo_iso ..,by
      intro T _ f
      obtain ⟨a,ha⟩ := P.lifts f
      obtain ⟨b,hb⟩ := Q.lifts f
      exact ⟨pullback.lift a b (ha.trans hb.symm) ≫ X.isoSpec.hom,by
        rw [Category.assoc,Iso.hom_inv_id_assoc,pullback.lift_fst_assoc,ha]⟩⟩
  refine ⟨⟨R,Sp.pre (X.isoSpec.inv ≫ p),Sp.pre (X.isoSpec.inv ≫ q),?_,?_,?_⟩⟩
  · rw [Lies,Sp.map_pre,Category.assoc]
  · rw [Lies,Sp.map_pre,Category.assoc,← pullback.condition]
  · rw [Sp.map_pre,Sp.map_pre]
    exact (IsPullback.of_hasPullback P.π Q.π).of_iso X.isoSpec (.refl _) (.refl _) (.refl _)
      (by simp [p]) (by simp [q]) (by simp) (by simp)

namespace Product

variable (D : Product P Q)

lemma proj_eq (x : D.obj.B →+* T) :
    P.proj (x.comp D.l) = Q.proj (x.comp D.r) :=
  (D.left.proj x).trans (D.right.proj x).symm

lemma lift_exists (x : P.B →+* T) (y : Q.B →+* T) (h : P.proj x = Q.proj y) :
    ∃ z : D.obj.B →+* T, z.comp D.l = x ∧ z.comp D.r = y := by
  obtain ⟨g,ha,hb⟩ := D.pb.exists_lift (Sp.map x) (Sp.map y) h
  refine ⟨Sp.pre g, ?_, ?_⟩ <;>
    apply (Function.LeftInverse.injective Sp.pre_map) <;>
    rw [Sp.map_comp,Sp.map_pre] <;> assumption

lemma ext {z z' : D.obj.B →+* T}
    (l : z.comp D.l = z'.comp D.l) (r : z.comp D.r = z'.comp D.r) : z = z' := by
  apply (Function.LeftInverse.injective Sp.pre_map)
  exact D.pb.hom_ext (by rw [← Sp.map_comp, ← Sp.map_comp,l])
    (by rw [← Sp.map_comp, ← Sp.map_comp,r])

end Product
end Probe
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
