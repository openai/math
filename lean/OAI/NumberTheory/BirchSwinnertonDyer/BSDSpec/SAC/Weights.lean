module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Formula

/-! Seam dictionary; construction of Weights. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open MeasureTheory
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

lemma restrict_eq (j : K →ₐ[ℚ] Qbar) (g) : restrict j g = GalAbs.quotient j g :=
  rfl

lemma regular_iff {G : Type} (p : G → ℝ → ℝ) :
    Regular p ↔ ∃ a : ℝ, 1/2 < a ∧ P1.HasDecay a (fun g t => Real.exp (t/2)*p g t) := by
  constructor
  · rintro ⟨h,a,ha,hp⟩
    refine ⟨a,ha,h, fun n => ?_⟩
    obtain ⟨C,hC⟩ := hp n
    simp_rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)] at hC
    exact ⟨C,hC⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨h.smooth,a,ha, fun n => ⟨_,h.iteratedDeriv_le (le_refl n)⟩⟩


lemma Admissible.realized {p : Time → ℝ} (h : Admissible p) :
    ∃ s : P2.Seam, ∀ z, p (clock z) = s z := by
  obtain ⟨K,hf,hn,hg,j,q,hq,h⟩ := h
  let φ := GalAbs.quotient j
  obtain ⟨F,hF⟩ := P2.Level.exists_factors_quotient j
  refine ⟨P2.Seam.ofRaw (fun z => q (φ z.g) z.t) ⟨F,?_⟩ ?_, fun z => h z.t z.g⟩
  · intro x y e
    dsimp only
    rw [show φ x.g = φ y.g from hF (congrArg P2.TimeType.g e)]
    rw [show x.t = y.t from congrArg (fun z : F.Time => z.t) e]
  · obtain ⟨a,ha,hq⟩ := (regular_iff q).mp hq
    exact ⟨a,ha,hq.reindex φ⟩

lemma Seam.realized (p : Seam) :
    ∃ s : P2.Seam, ∀ z, p.val (clock z) = s z := by
  refine Submodule.span_induction (p := fun f _ => ∃ s : P2.Seam, ∀ z, f (clock z) = s z)
    (fun _ h => Admissible.realized h) ⟨0, fun _ => rfl⟩ ?_ ?_ p.prop
  · rintro _ _ _ _ ⟨s,h⟩ ⟨t,h'⟩
    exact ⟨s+t, fun z => congrArg₂ (·+·) (h z) (h' z)⟩
  · rintro a _ _ ⟨s,h⟩
    exact ⟨a • s, fun z => congrArg (a • ·) (h z)⟩

lemma Seam.level (p : Seam) :
    ∃ F : P2.Level, Function.FactorsThrough (p.val ∘ clock) F.resTime := by
  obtain ⟨s,h⟩ := p.realized
  rw [show p.val ∘ clock = s.toFun from funext h]
  exact s.level'

lemma Seam.decay (p : Seam) :
    ∃ a : ℝ, 1/2 < a ∧ P1.HasDecay a (fun g t => Real.exp (t/2)*p.val (clock ⟨t,g⟩)) := by
  obtain ⟨s,h⟩ := p.realized
  simp_rw [h]
  exact s.smooth

def seams : Seam →ₗ[ℝ] P2.Seam where
  toFun p := P2.Seam.ofRaw _ p.level p.decay
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma seams_apply (p : Seam) (z) : seams p z = p.val (clock z) := rfl

@[simp] lemma seams_le (p q : Seam) : seams p ≤ seams q ↔ p ≤ q :=
  (clock.surjective.forall (p := fun z => p.val z ≤ q.val z)).symm

@[simp] lemma seams_nonneg (p : Seam) : 0 ≤ seams p ↔ 0 ≤ p := seams_le 0 p

lemma seams_injective : Function.Injective seams :=
  fun _ _ e => le_antisymm ((seams_le ..).mp e.le) ((seams_le ..).mp e.ge)

@[simp] lemma seams_compact (p : Seam) : (seams p).Compact ↔ p.Compact := by
  constructor
  · exact fun ⟨b,h⟩ => ⟨b, fun t g => h ⟨t,g⟩⟩
  · exact fun ⟨b,h⟩ => ⟨b, fun z => h z.t z.g⟩

lemma level_rep (s : P2.Seam) :
    ∃ (F : Level) (p : Gal(F/ℚ) → ℝ → ℝ),
      Regular p ∧ ∀ z, s z = p (F.res z.g) z.t := by
  obtain ⟨F,hF⟩ := s.level'
  choose i hi using F.surjective_res
  refine ⟨level.symm F, fun g t => s ⟨t,i g⟩, ?_, ?_⟩
  · obtain ⟨a,ha,h⟩ := s.smooth
    exact (regular_iff _).mpr ⟨a,ha,h.decay.reindex i⟩
  · intro z
    exact hF (P2.TimeType.ext rfl (hi (F.res z.g)).symm)

lemma seams_surjective : Function.Surjective seams := by
  intro s
  obtain ⟨F,p,hp,h⟩ := level_rep s
  exact ⟨lift F.K.val p hp, (P2.Seam.ext (q := seams (lift F.K.val p hp)) h).symm⟩

lemma Presents.atLevel {F : Level} {p : Gal(F/ℚ) → ℝ → ℝ} {s : Seam}
    (h : Presents F.K.val p s) : (seams s).AtLevel (level F) := by
  intro z w he
  exact (h z.t z.g).trans ((congrArg (fun x : (level F).Time => p x.g x.t) he).trans
    (h w.t w.g).symm)

lemma integral_seam (j : K →ₐ[ℚ] Qbar) (f : P2.TimeAxis → ℝ)
    (hf : Integrable f) (p : Gal(K/ℚ) → ℝ → ℝ) (hp : ∀ z, f z = p (restrict j z.g) z.t) :
    (∫ z, f z) = (∑' g, ∫ t, p g t) / degree K := by
  let c g := ∫ t, p g t
  rw [P2.TimeType.integral_eq hf]
  simp_rw [hp]
  have hc : Integrable c (P2.TimeType.haarProb _) := Integrable.of_finite
  refine (P2.Profile.integral_comp_of_mp (P2.TimeType.measurePreserving_haarProb
    (GalAbs.quotient j).toMonoidHom (GalAbs.quotient j).continuous
    (GalAbs.quotient_surjective j)) hc.aestronglyMeasurable).trans ?_
  rw [integral_fintype hc, tsum_fintype, div_eq_inv_mul, Finset.mul_sum]
  simp [c,← IsGalois.card_aut_eq_finrank,degree]

def weights : Weights where
  width := P2.Pole.widthLinear.comp poles
  cell c := by
    change (poles c.pole).width = _
    rw [poles_cell,P2.Cell.width_pole,mass_cells]
  width_H := by
    change (poles H).width = _
    rw [poles_H,P2.Pole.width_H]
  μ := P2.Profile.muLinear.comp (P2.Seam.inclusion.comp seams)
  ν := P2.Profile.nuLinear.comp (P2.Seam.inclusion.comp seams)
  energy s := (seams s).energy
  nonneg s := by exact (seams s).energy_nonneg
  presents s := by
    obtain ⟨F,p,hp,h⟩ := level_rep (seams s)
    exact ⟨F,p,hp, fun t g => h ⟨t,g⟩⟩
  integrals j p s h := by
    refine ⟨integral_seam j _ (seams s).integrable p (fun z => h z.t z.g),
      integral_seam j _ (seams s).integrable_R (fun g t => Real.exp t * p g t)
        (fun z => congrArg (Real.exp z.t * ·) (h z.t z.g)), fun g => ?_⟩
    obtain ⟨σ,rfl⟩ := GalAbs.quotient_surjective j g
    rw [show p (GalAbs.quotient j σ) = fun t => seams s ⟨t,σ⟩ from
      funext fun t => (h t σ).symm]
    exact ⟨(seams s).integrable_slice σ, (seams s).integrable_R_slice σ⟩

lemma width_eq (p) : weights.width p = (poles p).width := rfl

lemma μ_eq (s) : weights.μ s = (seams s).mu := rfl
lemma ν_eq (s) : weights.ν s = (seams s).nu := rfl
lemma energy_eq (s) : weights.energy s = (seams s).energy := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
