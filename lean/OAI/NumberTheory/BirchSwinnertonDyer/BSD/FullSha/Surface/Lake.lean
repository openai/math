module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Reroute.Pilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Ratios

/-!
# Constructing the algebraic stream
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter



open CategoryTheory AlgebraicGeometry OnePole
namespace Surface
open scoped NumberField

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

structure Lake (X : Surface) (f : R →+* X.K) where
  M : X.Model f
  W : Water R
  x : W.E ⟶ M.G.space
  flow : W.Flow f x
  coords : W.E ⟶ Sch.affineSpace R X.I
  valid {T : Type} [CommRing T] {a : R →+* T} (p : W.E.pt a) :
    M.Coords (x.app a p) (coords.app a p)

variable {X : Surface} {f : R →+* X.K}

@[instance_reducible]
def Lake.bc (L : X.Lake f) (a : R →+* S) {b : S →+* X.K} (e : b.comp a = f) :
    X.Lake b where
  M := L.M.bc a e
  W := L.W.bc a
  x := L.x.bc a
  flow := L.flow.bc a e
  coords := L.coords.bc a
  valid p := L.valid p


namespace Model

open PS

section
variable [Algebra R X.K] [IsFractionRing R X.K]
  (M : X.Model (algebraMap R X.K)) [IsNoetherianRing R]

private lemma returns :
    ∃ (b : X.I) (w : Witness X.K) (p : Polynomial R), p.eval 0 ≠ 0 ∧
      Returns (algebraMap R X.K) (slice M.emb b).ι w p := by
  let a := algebraMap R X.K
  obtain ⟨b, hb⟩ := PS.Point.exists_inChart (M.emb.app a (0 : M.G.pt a))
  let U := slice M.emb b
  have : IsProper M.G.space.scheme.hom := M.ab.proper
  have : SmoothOfRelativeDimension X.g M.G.space.scheme.hom := M.ab.smoothDim
  have := LocallyOfFiniteType.isLocallyNoetherian M.G.space.scheme.hom
  have : SmoothOfRelativeDimension X.g U.obj.scheme.hom := by
    rw [← Over.w U.ι.scheme, ← zero_add X.g]
    infer_instance
  have := SmoothOfRelativeDimension.smooth X.g U.obj.scheme.hom
  have : QuasiCompact U.obj.scheme.hom := by
    rw [← Over.w U.ι.scheme]
    infer_instance
  have := U.obj.bc_smoothDim X.g inferInstance a
  let q : U.obj.bc a ⟶ Sch.affineSpace X.K X.I := (ratios M.emb b).bc a
  let z : (U.obj.bc a).pt (.id _) := ⟨(0 : M.G.pt a), hb⟩
  obtain ⟨A⟩ := exists_arc q (fun _ => ratios_injective M.emb b _) z X.g X.pos
  exact ⟨b, exists_returns (x := z) (Sch.fp_of_ft U.obj) (fun _ _ _ => Subtype.ext) rfl A⟩


variable [IsDomain R] [CharZero R]

include M in
lemma exists_lake_after :
    ∃ m : R, m ≠ 0 ∧ ∀ {S : Type} [CommRing S] (a : R →+* S) (g : S →+* X.K),
      g.comp a = algebraMap R X.K → IsUnit (a m) → Nonempty (X.Lake g) := by
  obtain ⟨b, w, p, hp, hr⟩ := M.returns
  obtain ⟨d, n, m, hd, hm, t⟩ := Reroute.exists_tame hp
  refine ⟨m, hm, ?_⟩
  intro S _ a g e hu
  have := g.domain_nontrivial
  obtain ⟨W, y, h⟩ := Reroute.exists_water (Returns.bc (hr.dvd hd) a e) (t a hu)
  exact ⟨⟨M.bc a e, W, y ≫ (slice M.emb b).ι.bc a, h, y ≫ (ratios M.emb b).bc a,
    fun p => ratios_coords M.emb b (y.app _ p)⟩⟩

end
end Model

lemma fg_stage {K : Type} [Field K] [Algebra R K] [Algebra.FiniteType ℤ R]
    (i : RingNet.FinStage R K) :
    Algebra.FiniteType ℤ i.subalg := by
  have := i.subalg.fg_iff_finiteType.mp i.fg
  exact .trans (S := R) inferInstance inferInstance

private lemma frac {K : Type} [Field K] [NumberField K] (A : Subalgebra (𝓞 K) K) :
    IsFractionRing A K := by
  refine .of_field _ _ (fun z => ?_)
  obtain ⟨x, y, _, e⟩ := IsFractionRing.div_surjective (𝓞 K) z
  exact ⟨algebraMap _ A x, algebraMap _ A y, e.symm⟩

private lemma unit_stage {K : Type} [Field K] [Algebra R K]
    (m : R) (h : algebraMap R K m ≠ 0) :
    ∃ i : RingNet.FinStage R K, IsUnit (algebraMap R i.subalg m) := by
  obtain ⟨i, x, hx⟩ := (RingNet.finStageNet R K).surj (algebraMap R K m)⁻¹
  change i.subalg at x
  refine ⟨i, .of_mul_eq_one x (Subtype.ext ?_)⟩
  change algebraMap R K m * x.val = 1
  change x.val = _ at hx
  rw [hx, mul_inv_cancel₀ h]

private lemma lake_of [Algebra R X.K] [IsFractionRing R X.K] [IsDomain R] [CharZero R]
    (fg : Algebra.FiniteType ℤ R) (M : X.Model (algebraMap R X.K)) :
    ∃ (S : Type) (_ : CommRing S) (g : S →+* X.K),
      Algebra.FiniteType ℤ S ∧ Nonempty (X.Lake g) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨m, hm, h⟩ := M.exists_lake_after
  obtain ⟨j, hj⟩ := unit_stage m (K := X.K) (((IsFractionRing.injective R X.K).ne_iff' (map_zero _)).mpr hm)
  exact ⟨j.subalg, _, algebraMap _ _, fg_stage j, h _ _ rfl hj⟩

lemma exists_lake (X : Surface) :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* X.K),
      Algebra.FiniteType ℤ R ∧ Nonempty (X.Lake f) := by
  obtain ⟨i, ⟨M⟩⟩ := (X.eventually_model (RingNet.finStageNet (𝓞 X.K) X.K)).exists
  have := frac i.subalg
  exact lake_of (R := i.subalg) (fg_stage i) M

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
