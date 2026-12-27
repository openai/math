module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Lake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PowerSum

/-!
# Generating all points by sums
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter



open AlgebraicGeometry CategoryTheory

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
namespace OnePole
open IsLocalRing

private lemma extend (w : Witness K) (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ i : L →+* w.V, i.comp (algebraMap K L) = w.v := by
  let := w.v.toAlgebra
  let := (w.V.subtype.comp w.v).toAlgebra
  let j := IsAlgClosed.lift (R := K) (S := L) (M := w.F)

  have : IsScalarTower K w.V w.F := .of_algebraMap_eq' rfl
  have hj (x) : j x ∈ w.V := by
    have h : _root_.IsIntegral w.V (j x) :=
      ((Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral.map j).tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← hy]; exact y.property
  exact ⟨j.toRingHom.codRestrict w.V hj, RingHom.ext fun x => Subtype.ext (j.commutes x)⟩

lemma infinite_of_motion [IsAlgClosed K]
    {Y : Sch K} {G : GS K} [IsSeparated G.space.scheme.hom]
    (u : Y ⟶ G.space) (hY : Y.FP) (hG : G.space.FP)
    {F : Type} [Field F] [IsAlgClosed F] (V : ValuationSubring F)
    {i : K →+* V} (z : Y.pt i) (h : ¬ Dead u z) (e : Dead u (Y.reduce z)) :
    (Set.range (u.app (.id K))).Infinite := by
  intro hn
  obtain ⟨y, hy⟩ := Sch.finite_constant u hY hG hn (Y.map V.subtype rfl z)
  rw [u.naturality] at hy
  have eq : G.space.map i rfl y = u.app _ z := by
    apply G.space.map_injective_sep (i := V.subtype) (b := V.subtype.comp i) Subtype.val_injective rfl
    rwa [G.space.map_map]

  rw [Dead, Sch.reduce, u.naturality, ← eq, G.space.map_map] at e
  have ey : y = (0 : G.pt _) := G.space.map_injective_sep
    ((residue V).comp i).injective rfl (e.trans (map_zero (G.map _ _)).symm)
  exact h (eq.symm.trans (ey.symm ▸ map_zero (G.map _ _)))

variable {L : Type} [Field L] [IsAlgClosed L]
variable {W : Water R} {G : GS R}

private lemma infinite_aux
    (x : W.E ⟶ G.space) (f : R →+* L)
    [IsSeparated (G.space.bc f).scheme.hom]
    (hY : (W.clear.bc f).FP) (hG : (G.space.bc f).FP)
    {F : Type} [Field F] [IsAlgClosed F] (V : ValuationSubring F)
    (i : L →+* V) {a : R →+* V} (c : i.comp f = a)
    (z : W.E.pt a) (hv : W.val z ∈ maximalIdeal V) (h : ¬ Dead x z)
    (e : Dead x (W.E.reduce z)) :
    (Set.range ((W.Arrival x).app f)).Infinite := by
  subst a
  have hs := W.safe_congr ((map_zero (residue V)).trans ((residue_eq_zero_iff _).mpr hv).symm)
    (W.start (i.comp f))
  exact infinite_of_motion (G := G.bc f) ((W.Arrival x).bc f) hY hG V (i := i) ⟨z, hs⟩ h e


lemma Water.Flow.infinite {x : W.E ⟶ G.space} {f : R →+* K} (h : W.Flow f x)
    [IsNoetherianRing R]
    (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (hG : G.space.FP) [IsSeparated (G.space.bc ((algebraMap K L).comp f)).scheme.hom] :
    (Set.range ((W.Arrival x).app ((algebraMap K L).comp f))).Infinite := by
  obtain ⟨w, z, hv, hm⟩ := h.moving
  obtain ⟨i, c⟩ := extend w L
  exact infinite_aux x _ (W.fp_clear.bc _) (hG.bc _) w.V i
    (by rw [← RingHom.comp_assoc, c]) z hv hm
    (h.zero ((residue _).comp w.v) _
      ((W.val_map _ _ rfl).trans ((residue_eq_zero_iff _).mpr hv)))

end OnePole

namespace Surface
open OnePole
namespace Lake
variable {X : Surface} {f : R →+* X.K} (L : X.Lake f)

abbrev add (n : ℕ) : L.W.clear.powTuple n ⟶ L.M.G.space :=
  Sch.powSum (L.W.Arrival L.x) n

private lemma generic [IsNoetherianRing R] :
    ∃ n, 0 < n ∧ Sch.HasEtaleCover ((L.add n).bc f) := by
  let a := (algebraMap X.K Qbar).comp f
  let G := L.M.G.bc a
  have hG : G.AbDim X.g := L.M.ab.bc _
  have e : G ≅ X.A.toGS.bc (algebraMap X.K Qbar) :=
    (GS.baseChange (algebraMap X.K Qbar)).mapIso L.M.e
  have thin : G.Thin := GS.Thin.of_iso X.simple e

  have : G.IsAV := .of_iso e
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.scheme.hom
  have : IsSeparated G.space.scheme.hom := inferInstanceAs (IsSeparated G.scheme.hom)
  have : IsSeparated (L.M.G.space.bc a).scheme.hom :=
    inferInstanceAs (IsSeparated G.space.scheme.hom)
  obtain ⟨n, hn, h⟩ := Sch.exists_powSum (G := G) (L.W.fp_clear.bc a) hG.fp
    ((L.W.Arrival L.x).bc a) thin (L.flow.infinite Qbar L.M.ab.fp)
  exact ⟨n, hn, Sch.HasEtaleCover.descend_field (L := Qbar)
    ((L.W.fp_clear.powTuple n).bc f) (L.M.ab.fp.bc f) h⟩


end Lake

structure Outflow (X : Surface) (f : R →+* X.K) extends X.Lake f where
  n : ℕ
  pos : 0 < n
  J : Sch R
  pack : J ⟶ W.clear.powTuple n
  fp : J.FP
  is_etale : Etale (pack ≫ toLake.add n).scheme.left
  is_surj : Surjective (pack ≫ toLake.add n).scheme.left

lemma exists_outflow (X : Surface) :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* X.K),
      Algebra.FiniteType ℤ R ∧ IsDomain R ∧ Nonempty (X.Outflow f) := by
  obtain ⟨R, _, f, _, ⟨L⟩⟩ := X.exists_lake
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨n, hn, h⟩ := L.generic
  let := f.toAlgebra
  obtain ⟨i, J, p, fp, e, s⟩ := (h.spread (RingNet.finStageBase R X.K)
    (L.W.fp_clear.powTuple n) L.M.ab.fp).exists
  exact ⟨i.subalg, _, algebraMap _ _, fg_stage i, inferInstance,
    ⟨⟨L.bc (algebraMap _ _) rfl, n, hn, J, p, fp, e, s⟩⟩⟩

namespace Outflow
variable {X : Surface} {f : R →+* X.K} (O : X.Outflow f)

abbrev deliver := O.pack ≫ O.toLake.add O.n

instance : Etale O.deliver.scheme.left := O.is_etale
instance : Surjective O.deliver.scheme.left := O.is_surj


abbrev out {a : R →+* S} (z : O.J.pt a) (i : Fin O.n) : O.W.E.pt a :=
  (O.pack.app _ z i).val

lemma out_safe {a : R →+* S} (z : O.J.pt a) (i : Fin O.n) :
    O.W.Safe a (O.W.val (O.out z i)) :=
  (O.pack.app _ z i).property

lemma out_map {T : Type} [CommRing T] {a : R →+* S} {b : R →+* T}
    (k : S →+* T) (e : k.comp a = b) (z : O.J.pt a) (i : Fin O.n) :
    O.out (O.J.map k e z) i = O.W.E.map k e (O.out z i) :=
  congr(($(O.pack.naturality k e z) i).val)

abbrev image {a : R →+* S} (p : O.W.E.pt a) : O.M.G.pt a :=
  O.x.app a p

lemma deliver_apply {a : R →+* S} (z : O.J.pt a) :
    O.deliver.app a z = ∑ i, O.image (O.out z i) := rfl

end Outflow
end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
