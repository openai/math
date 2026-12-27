module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Trial.Passage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.D2

/-!
# Transport energy and the heat prox
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace World.Pad

namespace Trial
variable {S : World} {I : Span}
variable {α : Type} [Fintype α] [DecidableEq α]

open Modular
open scoped UpperHalfPlane
variable {ρ : Modular.group → Matrix α α ℝ} {f g : ℍ → S.Pad I α} {L M : ℝ≥0}

lemma mon_valid (hf : Mon ρ f) (hl : LipschitzWith L f) :
    Valid arena ρ f := by
  refine ⟨hf,fun z => hl.lipAt.niceAt,?_⟩
  rw [← mon_total_dir hf]
  exact (dir_total_le hl (dir_inv arena hf).finPeriod).trans_lt
    (ENNReal.mul_lt_top (by finiteness) area_lt_top)

section
variable (hf : Mon ρ f) (hl : LipschitzWith L f)

include hl in
omit [DecidableEq α] in
lemma frame_lip (n : ℕ) : LipschitzWith L (frame f n) := by
  simpa using (lipschitz_view _).comp hl

include hf hl

lemma frame_reg (n : ℕ) : arena.Reg (frame f n) :=
  reg_frame (mon_valid hf hl) _

lemma frame_cool (n : ℕ) : Modular.Cool (frame f n) :=
  cool_finite (frame_lip hl n) (frame_reg hf hl n)

lemma prox_lift :
    Modular.Cool (val ∘ f) ∧
      ∀ T z, Tendsto (fun n => prox T (Lift I n ∘ frame f n) z) atTop
        (𝓝 (prox T (val ∘ f) z)) :=
  cool_limit (.of_forall fun n =>
    ⟨(Ambient.isometry_insertBand I).lipschitzWith.comp (frame_lip hl n),
      (frame_reg hf hl n).post (Ambient.isometry_insertBand I).lipschitzWith⟩)
    (fun z => (f z).approx_window.tends)

end

lemma mon_cool (hf : Mon ρ f) (hl : LipschitzWith L f) :
    Modular.Cool f :=
  (Modular.Cool.comp_iff preserves_val isometry_val).mp (prox_lift hf hl).1

open scoped MatrixGroups

lemma mon_prox_mon (hf : Mon ρ f) (hl : LipschitzWith L f) (T : ℕ) :
    Mon ρ (prox T f) :=
  ⟨hf.integral,fun γ z => (mon_cool hf hl).prox_equivariant
    (γ.val : SL(2,ℝ)) (preserves_act _) (isometry_act _) (hf.equivariant γ) T z⟩

section
variable (hf : Mon ρ f) (hl : LipschitzWith L f)
include hf hl

lemma prox_conv (T : ℕ) (z : ℍ) :
    (prox T f z).val.Conv (fun n => prox T (frame f n) z) := by
  have h := (prox_lift hf hl).2 T z
  rw [(mon_cool hf hl).prox_comp preserves_val isometry_val] at h
  refine ⟨tendsto_window _, h.congr fun n => ?_⟩
  rw [(frame_cool hf hl n).prox_comp
    (Ambient.preserves_insertBand I) (Ambient.isometry_insertBand I)]
  rfl

lemma prox_stamp (T n : ℕ) : Stamp hf.integral _ (prox T (frame f n)) :=
  fun γ z => (frame_cool hf hl n).prox_equivariant (γ.val : SL(2,ℝ))
    (Sky.preserves_perm _) (Sky.isometry_perm _) (stamp_view hf _ γ) T z

lemma prox_lower (T : ℕ) :
    Reaches through (fun n => arena.J (prox T (frame f n))) (J arena (prox T f)) :=
  lower (k:=id) (fun _ => LipschitzWith.id.lipAt.niceAt) _ hf.integral
    (prox_stamp hf hl T)
    (fun n => prox_reg (frame_lip hl n) (frame_reg hf hl n) T)
    (fun n => ((frame_cool hf hl n).prox_lip (frame_lip hl n) T).dist_le_mul)
    (prox_conv hf hl T)

lemma prox_d2 (hg : Mon ρ g) (hl' : LipschitzWith M g)
    {D} (hD : ∀ z, dist (f z) (g z) ≤ D) (T : ℕ) :
    Tendsto (fun n => d2sq (prox T (frame f n)) (frame g n)) through
      (𝓝 (d2sq (prox T f) g)) := by
  have h n := (((frame_cool hf hl n).prox_lip (frame_lip hl n) T).continuous.dist
    (frame_lip hl' n).continuous)
  have hi n γ z : frame g n (γ • z) = Sky.perm _ (frame g n z) :=
    stamp_view hg _ γ z
  rw [d2sq_eq_fund (((mon_cool hf hl).prox_lip hl T).continuous.dist hl'.continuous)
    (fun γ _ z => by simp [(mon_prox_mon hf hl T).equivariant,hg.equivariant])]
  refine Tendsto.congr (fun n => (d2sq_eq_fund (h n)
    (fun γ _ _ => by dsimp only; rw [prox_stamp hf hl T n γ,hi,Sky.dist_perm])).symm) ?_
  refine (tendsto_integral_of_dominated_convergence (fun _ => (2 * 2^T * L + D)^2)
    (fun n => ((h n).pow _).aestronglyMeasurable)
    (integrableOn_const area_fund_lt_top.ne)
    (fun n => .of_forall fun z => ?_)
    (.of_forall fun z => ((prox_conv hf hl T z).dist_lim
      (g z).approx_window.toConv).pow _)).mono_left through_le
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ dist_nonneg ((dist_triangle ..).trans
    (add_le_add ((frame_cool hf hl n).prox_move (frame_lip hl n) T z)
      ((view_le ..).trans (hD z)))) _

end

lemma mon_evi (hf : Mon ρ f) (hl : LipschitzWith L f) (hg : Mon ρ g)
    (hl' : LipschitzWith M g) {D} (hD : ∀ z, dist (f z) (g z) ≤ D) (T : ℕ) :
    d2sq (prox T f) g + coeff * T * J arena (prox T f) ≤
      d2sq f g + coeff * T * J arena g :=
  ((Reaches.of_tendsto (prox_d2 hf hl hg hl' hD T)).add
    ((prox_lower hf hl T).mul (mul_nonneg coeff_pos.le (Nat.cast_nonneg T)))).le_tendsto
    ((prox_d2 hf hl hg hl' hD 0).add ((ul_frame (mon_valid hg hl')).const_mul _))
    (.of_forall fun n => prox_evi (frame_lip hl n) (frame_reg hf hl n) (frame_reg hg hl' n) T)

lemma mon_transfer (hf : Mon ρ f) (hl : LipschitzWith L f) {T : ℕ}
    {c d : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n in atTop,
      let F := view (window α n) ∘ f
      d2sq (prox T F) F + c * arena.J (prox T F) ≤ d) :
    d2sq (prox T f) f + c * J arena (prox T f) ≤ d :=
  ((Reaches.of_tendsto (prox_d2 hf hl hf hl (D:=0) (by simp) T)).add
    ((prox_lower hf hl T).mul hc)).le_tendsto tendsto_const_nhds (through_le h)

end Trial
end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
