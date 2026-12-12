module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointWeights
public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupQuotients
import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumCentral
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Rational Lie algebra wrappers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

theorem twist_cc_invol {X : Type} [HasSigma X] :
    Function.Involutive (twist cc : X → X) :=
  OAI.NumberTheory.Transcendence.MixedTate.Jets.cc_cc

namespace QGrp
variable (G : QGrp) {H J : QGrp}

attribute [local instance] TangentTheory.assemblyStep

lemma api : MatrixLieAPI G.sub := G.closed.lieAPI

lemma real_iff {g : G} : g ∈ G.pts ℝ ↔ G.gal cc g = g :=
  mem_subpoints.trans (OAI.NumberTheory.Transcendence.MixedTate.Jets.real_point.trans (Subtype.val_inj (a := G.gal cc g)))

lemma gal_one (σ) : G.gal σ 1 = 1 := Subtype.ext (twist_one _)
lemma gal_mul (σ) (a b : G) : G.gal σ (a*b) = G.gal σ a * G.gal σ b :=
  Subtype.ext (twist_mul σ a.val b.val)
lemma gal_inv (σ) (a : G) : G.gal σ a⁻¹ = (G.gal σ a)⁻¹ :=
  Subtype.ext (twist_inv σ a.val)
lemma gal_cc_invol : Function.Involutive (G.gal cc) :=
  fun _ => Subtype.ext (twist_cc_invol _)

/-- Semilinear action on Lie algebra. -/
def lieGal (σ : GalC) : G.lie →ₛₗ[(σ : ℂ →+* ℂ)] G.lie where
  toFun X := ⟨twist σ X.val, G.rational.lieOf σ (.rat _) X.property⟩
  map_add' _ _ := Subtype.ext (twist_add ..)
  map_smul' c X := Subtype.ext (twist_smul σ c X.val)

lemma lieGal_val (σ) (X : G.lie) : (G.lieGal σ X).val = twist σ X.val := rfl

lemma lieGal_ad (σ) (g) (X : G.lie) :
    G.lieGal σ (G.ad g X) = G.ad (G.gal σ g) (G.lieGal σ X) := by
  apply Subtype.ext
  rw [lieGal_val,G.ad_val,G.ad_val,twist_matrix_mul,twist_matrix_mul,← G.gal_inv]; rfl

abbrev lieCc : G.lie →ₗ⋆[ℂ] G.lie := G.lieGal cc

lemma lieCc_invol : Function.Involutive G.lieCc :=
  fun _ => Subtype.ext (twist_cc_invol _)

lemma d_id (X) : G.id.d X = X := lieMap_id X

variable {G}

lemma center_iff (hc : G.Conn) (g : G) :
    g ∈ Subgroup.center G ↔ ∀ X, G.ad g X = X := by
  let f := (MulAut.conj g).toMonoidHom
  have hf : Regular f := regular_mulAut_conj g
  have e (X) : G.ad g X = lieMap f hf X := adjointRep_apply _ _
  rw [Subgroup.mem_center_iff]
  have ker : (∀ x, x * g = g * x) ↔ f = .id _ := by
    rw [DFunLike.ext_iff]
    refine forall_congr' fun x => ?_
    change _ ↔ g * x * g⁻¹ = x
    rw [mul_inv_eq_iff_eq_mul,eq_comm]
  rw [ker]
  simp only [e]
  constructor
  · intro he X
    have aux (i : G →* G) (hi : Regular i) (he : i = .id _) : lieMap i hi X = X := by
      subst i; exact lieMap_id X
    exact aux f hf he
  · intro he
    exact G.api.eq_of_lieMap hc G.closed _ _ hf regular_id
      (DFunLike.ext _ _ fun X => (he X).trans (lieMap_id _).symm)

namespace Hom
variable (f : G.Hom H)

lemma d_comp (g : H.Hom J) (X) : (g.comp f).d X = g.d (f.d X) := lieMap_comp ..

lemma d_gal (σ) (X) : f.d (G.lieGal σ X) = H.lieGal σ (f.d X) :=
  Subtype.ext (RationalOn.lieMap f.rationalOn_rep G.rational f.regular σ (.rat _) _
    X.property _).symm

lemma d_ad (g : G) (X) : f.d (G.ad g X) = H.ad (f g) (f.d X) := by
  rw [ad,ad,adjointRep_apply,adjointRep_apply]; exact lieMap_conj ..

lemma surj_d (hf : Function.Surjective f) : Function.Surjective f.d :=
  G.api.lieMap_surjective H.closed f.hom f.regular hf

lemma inj_d_iff : Function.Injective f.d ↔ Finite f.hom.ker :=
  G.api.lieMap_injective_iff H.closed f.hom f.regular

lemma inj_d (hf : Function.Injective f) : Function.Injective f.d := by
  rw [f.inj_d_iff,(MonoidHom.ker_eq_bot_iff _).mpr hf]; infer_instance
