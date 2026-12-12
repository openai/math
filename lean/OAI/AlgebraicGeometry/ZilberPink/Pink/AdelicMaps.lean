module

public import OAI.AlgebraicGeometry.ZilberPink.Pink
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AlgebraPoints

/-!
# Adelic homs.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Modularity Topology Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H J : QGrp}

/-- Regard rational points as model points. -/
def ratToPts (G : QGrp) : G.pts ℚ →* G.ptsOn ℚ :=
  (coordsLift G.sub ℚ).codRestrict _ (fun x => by
    change _ ∈ modelPoints ℚ _ ℚ
    apply (modelPoints.map_mem_iff (f := Algebra.ofId ℚ ℂ) (algebraMap ℚ ℂ).injective).mp
    rw [show (Algebra.ofId ℚ ℂ).toRingHom = algebraMap ℚ ℂ from rfl, map_coordsLift]
    exact subset_modelPoints _ x.val.property)

lemma post_rat (G : QGrp) (x) :
    G.post (Algebra.ofId ℚ ℂ) (G.ratToPts x) = G.rational.modelOf x.val :=
  Subtype.ext (map_coordsLift _)

lemma Hom.onPts_rat (f : G.Hom H) (x) :
    f.onPts ℚ (G.ratToPts x) = H.ratToPts (f.pts ℚ x) := by
  apply H.post_injective (Algebra.ofId ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [← f.onPts_post, post_rat, post_rat, f.onPts_complex, f.pts_val]

lemma diag_eq (G : QGrp) (x) :
    G.diag x = G.post (Algebra.ofId ℚ Af) (G.ratToPts x) := rfl

lemma id_af (G : QGrp) (x) : G.id.af x = x := onPts_id _

namespace Hom

variable (f : G.Hom H)

/-- Bundled version of `af`. -/
def afHom : G.af →* H.af := f.onPts Af

lemma afHom_apply (x) : f.afHom x = f.af x := rfl

lemma af_one : f.af 1 = 1 := map_one f.afHom

lemma af_mul (x y) : f.af (x * y) = f.af x * f.af y := map_mul f.afHom ..

lemma af_inv (x) : f.af x⁻¹ = (f.af x)⁻¹ := map_inv f.afHom ..

lemma comp_af (g : H.Hom J) (x) : (g.comp f).af x = g.af (f.af x) :=
  g.onPts_comp f x

lemma af_diag (x) : f.af (G.diag x) = H.diag (f.pts ℚ x) := by
  rw [diag_eq, diag_eq]
  exact (f.onPts_post _ _).trans (congrArg _ (f.onPts_rat x))

lemma continuous_af : Continuous f.af := f.continuous_onPts

lemma isEmbedding_af (hf : Function.Injective f) : IsEmbedding f.af :=
  f.isEmbedding_onPts hf
