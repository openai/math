module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Vertical
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Normal
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono

/-! The function field and vertical points. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base}

def Fr (X : SFT B.X) [IsIntegral X.X] := (X.X.functionField : Type)

variable {X : SFT B.X} [IsIntegral X.X]

instance : Field (Fr X) := inferInstanceAs (Field X.X.functionField)
instance (z : X.X) : Algebra (X.X.Os z) (Fr X) := stalkFunctionFieldAlgebra _ _
instance (z : X.X) : IsFractionRing (X.X.Os z) (Fr X) :=
  inferInstanceAs (IsFractionRing (X.X.presheaf.stalk z) X.X.functionField)

def toFr (z : X.X) : X.X.Os z →+* Fr X := algebraMap _ _

lemma toFr_injective (z : X.X) : Function.Injective (toFr z) :=
  IsFractionRing.injective ..

def gBase (X : SFT B.X) [IsIntegral X.X] : B.X.pt (Fr X) :=
  osBase (genericPoint X.X)
def gPt (X : SFT B.X) [IsIntegral X.X] : X.pt (gBase X) :=
  osPt (genericPoint X.X)

lemma loc_gPt : loc (gPt X) = genericPoint X.X :=
  loc_osPt (genericPoint X.X)

lemma toFr_val (z : X.X) :
    (X.X.ptOs z).map (toFr z) = (gPt X).val :=
  Scheme.pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    (show _ ⤳ z from (genericPoint_spec X.X).specializes trivial))

lemma toFr_base (z : X.X) :
    (osBase z).map (toFr z) = gBase X := by
  rw [osBase, ← Scheme.pt.pt_map, toFr_val]
  exact (gPt X).property

lemma generic_flat {Y Z : Scheme.{0}} [IrreducibleSpace Y] [IrreducibleSpace Z]
    (p : Y ⟶ Z) [Flat p] :
    p (genericPoint Y) = genericPoint Z := by
  have := p.isDominant_of_flat
  exact p.apply_genericPoint

lemma gHoriz (X : SFT B.X) [IsIntegral X.X] [Smooth X.π] : Horiz (gBase X) :=
  horizOs (generic_flat _)

variable [Smooth X.π] {v : B.V}

instance : Algebra B.K (Fr X) :=
  (horiz_iff.mp (gHoriz X)).choose.toAlgebra

lemma eta_Fr (X : SFT B.X) [IsIntegral X.X] [Smooth X.π] :
    B.η.map (algebraMap B.K (Fr X)) = gBase X :=
  (horiz_iff.mp (gHoriz X)).choose_spec

lemma toFr_hom {z : X.X} (hz : X.π z = v.x) (a : v.O) :
    toFr z ((overOs hz).hom a) = algebraMap B.K (Fr X) (v.incl a) := by
  have :
      (toFr z).comp (overOs hz).hom = (algebraMap B.K (Fr X)).comp v.incl :=
    Over.localPt_inj v (by
      rw [← Scheme.pt.map_map, Over.map_hom, toFr_base, ← Scheme.pt.map_map,
        v.localPt_incl, eta_Fr])
  exact DFunLike.congr_fun this a

open Filter

private lemma eventually_frac {Y : Scheme.{0}} [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
    (f : Y → B.X) (a : Y.functionField) :
    ∀ᶠ v : B.V in cofinite, ∀ y : Y, f y = v.x → Order.coheight y = 1 →
      a ∈ Set.range (Scheme.toFrac y) := by
  obtain ⟨U,h,s,e⟩ := Y.presheaf.exists_germ_eq a
  have := Scheme.finite_primes U.isOpen.isClosed_compl (not_not.mpr h)
  have i : Function.Injective (Base.V.x (B := B)) := fun _ _ => Base.V.ext
  refine eventually_cofinite.mpr
    (((this.image (fun y => f y.val)).preimage i.injOn).subset ?_)
  intro v hv
  simp only [Set.mem_ofPred, not_forall] at hv
  obtain ⟨y,hy,p,n⟩ := hv
  refine ⟨⟨y,p⟩,fun k => n ?_,hy⟩
  have : Nonempty U := ⟨⟨y,k⟩⟩
  exact ⟨_,(Y.algebraMap_germ_eq_germToFunctionField k s).trans e⟩

lemma eventually_toFr (a : Fr X) :
    ∀ᶠ v : B.V in cofinite, ∀ z, X.π z = v.x → FibTop X.π z →
      a ∈ Set.range (toFr z) := by
  have : AlgebraicGeometry.IsNoetherian X.X := {}
  filter_upwards [eventually_frac X.π a] with v h z e t
  have := t.dvr e
  exact h z e (Scheme.coheight_of_dvr z)

lemma eventually_incl (a : B.K) :
    ∀ᶠ v : B.V in cofinite, a ∈ Set.range v.incl := by
  have : AlgebraicGeometry.IsNoetherian B.X := {}
  filter_upwards [eventually_frac (B := B) id a] with v h
  exact h _ rfl v.coheight

lemma factor_toFr {z : X.X} (tz : FibTop X.π z) (hz : X.π z = v.x)
    {R : Type} [CommRing R] (φ : X.X.Os z →+* R)
    (u : Horiz ((osBase z).map φ)) :
    ∃ ψ : Fr X →+* R, ψ.comp (toFr z) = φ := by
  have := tz.dvr hz
  have hp := ((overOs hz).horiz_map_iff φ).mp u
  have h (r : nonZeroDivisors (X.X.Os z)) : IsUnit (φ r) := by
    obtain ⟨n,y,e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero r.property) (os_prime hz).irreducible
    rw [e,map_mul,map_pow]
    exact (y.isUnit.map _).mul (hp.pow _)
  exact ⟨IsLocalization.lift h,IsLocalization.lift_comp h⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
