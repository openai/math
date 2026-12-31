module

public import OAI.CategoryTheory.Langlands.Skew.Localize
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Completing the generic theorem

Rank completeness via window distances (as `OAI.NumberTheory.Langlands.GenericClosure`);
evaluated image formula; inversion of transitions.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

namespace Glance

open Filter Topology

variable {M : Model} (G : Glance M) {A B : Bundle M}

private theorem gap_iso {Y Z T : M.C} (f : Mor Y Z) (g : Mor Z T) :
    gap f.range g.ker = (len M.C).rk (f ≫ₐ g) := by
  rw [gap, Sb.rk_eq, Sb.rk_eq, ← Length.rk, ← (len M.C).rk_seq_add f g,
    add_sub_cancel_right]

section Completeness

variable [LengthComplete M.C]

theorem mono_gap (U V : Sb (G.F A)) :
    Monotone fun d => gap (G.red U d) (G.red V d) / d := by
  obtain ⟨_, i, hi, rfl⟩ := G.lift U
  obtain ⟨_, j, hj, rfl⟩ := G.lift V
  obtain ⟨_, q, e⟩ := hj.sequence
  have eqn d : gap (G.red (G.F.map i).range d) (G.red (G.F.map j).range d) =
      spanAt (len M.C) (i ≫ₐ q) d := by
    rw [G.red_range hi, G.red_range hj, (e d).exact.range, gap_iso, spanAt, AF.map_seq]
  simp_rw [eqn]
  exact slope_mono _ _

theorem mono_distance (U V : Sb (G.F A)) :
    Monotone fun d => dist (G.red U d) (G.red V d) / d := by
  change Monotone fun d => rdist .. / _
  simp_rw [rdist, add_div]
  exact (G.mono_gap U V).add (G.mono_gap V U)

theorem tends_distance (U V : Sb (G.F A)) :
    Tendsto (fun d => dist (G.red U d) (G.red V d) / d) atTop (𝓝 (dist U V)) :=
  (G.matches_red U).distance (G.matches_red V)

theorem bound_distance (U V : Sb (G.F A)) (d : ℝ≥0) :
    dist (G.red U d) (G.red V d) ≤ d * dist U V := by
  have h : Monotone (fun W : Sb (G.F A) => G.red W d) :=
    fun _ _ h => (G.le_iff ..).mp h d
  have r (W : Sb (G.F A)) : rk (G.red W d) = d * rk W := G.rank_red W d
  change rdist .. ≤ _ * rdist ..
  rw [rdist_eq, rdist_eq, mul_sub, ← r, ← r]
  exact sub_le_sub (rk_mono (sup_le (h le_sup_left) (h le_sup_right)))
    (rk_mono (le_inf (h inf_le_left) (h inf_le_right)))

private theorem sat_limit {s : ℕ → Sb (G.F A)} {x : ∀ d, Sb (win d A)}
    (t : ∀ d, Tendsto (fun n => G.red (s n) d) atTop (𝓝 (x d))) :
    Sat x where
  push h := tendsto_nhds_unique
    ((down A h).continuous_push.continuousAt.tendsto.comp (t _))
    ((t _).congr fun n => ((G.red_sat (s n)).push h).symm)
  linear := by
    have k d := continuous_rk.continuousAt.tendsto.comp (t d)
    refine ⟨rk (x 1), fun d => tendsto_nhds_unique (k d)
      (((k 1).const_mul _).congr fun n => ?_)⟩
    simp only [Function.comp_apply, Sb.rk_eq, G.rank_red, NNReal.coe_one, one_mul]

private theorem complete_cuts (A : Bundle M) : CompleteSpace (Sb (G.F A)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs => ?_
  have ex (d : ℝ≥0) : ∃ z, Tendsto (fun n => G.red (s n) d) atTop (𝓝 z) := by
    have k : LipschitzWith d (fun U : Sb (G.F A) => G.red U d) :=
      LipschitzWith.of_dist_le_mul fun U V => G.bound_distance U V d
    exact cauchySeq_tendsto_of_complete (k.uniformContinuous.comp_cauchySeq hs)
  choose x t using ex
  obtain ⟨U, rfl⟩ := (G.sat_iff x).mp (G.sat_limit t)
  refine ⟨U, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N, k⟩ := Metric.cauchySeq_iff.mp hs _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine le_of_tendsto (G.tends_distance ..) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [div_le_iff₀ (NNReal.coe_pos.mpr hd), mul_comm]
  refine le_of_tendsto (tendsto_const_nhds.dist (t d)) ?_
  exact (eventually_ge_atTop N).mono fun m hm => (G.bound_distance (s n) (s m) d).trans
    (mul_le_mul_of_nonneg_left (k n hn m hm).le d.coe_nonneg)

theorem complete : LengthComplete G.cat :=
  lengthComplete_iff.mpr fun X => G.complete_cuts (G.rep X)

end Completeness

theorem ae_rank [LengthComplete M.C] (f : Mor A B) :
    ∀ᵐ e ∂M.w.μ, Tendsto (slope (M.w.ev e) f) atTop (𝓝 ((G.ev e).rk (G.F.map f))) := by
  let L e := eventualRank (M.w.ev e) f
  let T e := (G.ev e).rk (G.F.map f)
  have le e : L e ≤ T e := by
    refine le_of_tendsto (slope_tends ..) ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [slope, div_le_iff₀ (NNReal.coe_pos.mpr hd), mul_comm]
    exact ((M.w.ev e).sb_mono ((G.sub_iff f _).mp le_rfl d)).trans_eq (G.eval_red ..)
  have lo d e : slope (M.w.ev e) f d ≤ L e :=
    ge_of_tendsto (slope_tends ..) ((eventually_ge_atTop d).mono fun _ k => slope_mono _ f k)
  have iT : Integrable T M.w.μ := M.integrable _
  have i d : Integrable (fun e => slope (M.w.ev e) f d) M.w.μ :=
    (M.integrable _).div_const _
  have iL : Integrable L M.w.μ := by
    refine iT.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun d => (i d).1)
      (.of_forall fun _ => slope_tends ..)) (.of_forall fun e => ?_)
    have z := lo 0 e
    rw [slope, NNReal.coe_zero, div_zero] at z
    exact (Real.norm_of_nonneg z).trans_le (le e)
  have ae : L =ᵐ[M.w.μ] T := by
    refine (integral_eq_iff_of_ae_le iL iT (.of_forall le)).mp
      ((integral_mono iL iT le).antisymm ?_)
    unfold T Length.rk Length.sb
    rw [G.mean]
    refine le_of_tendsto (G.behavior.tends f) (.of_forall fun d => ?_)
    apply le_of_eq_of_le _ (integral_mono (i d) iL (lo d))
    unfold slope spanAt Length.rk Length.sb
    rw [integral_div, M.w.mean]
  filter_upwards [ae] with e he
  unfold T at he; rw [← he]
  exact slope_tends ..

/-- Inversion of fixed transitions, stated more generally using the image. -/
theorem transition (f : Mor A B) (t : ℝ≥0)
    (same : bulk A = bulk B)
    (h : ∀ d : ℝ≥0, ((win d).map f).range = D t (win d B)) :
    (G.F.map f).IsIso := by
  have e (d : ℝ≥0) (hd : t ≤ d) :
      spanAt (len M.C) f d = d * bulk B - len M.C (win t B) := by
    rw [spanAt, Length.rk, h, ← down_ker B hd, bulk, ← length_win B d,
      ← (len M.C).ker_add_rk (down B hd), Length.rk_epic _ (down_epic B hd),
      add_sub_cancel_right]
  have k := diff_tends (len M.C) f 1
  rw [NNReal.coe_one, one_mul] at k
  have eq : eventualRank (len M.C) f = bulk B := by
    refine tendsto_nhds_unique k (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop t] with a ha
    rw [e _ (ha.trans le_self_add), e a ha, NNReal.coe_add, NNReal.coe_one]
    ring
  exact (G.behavior.iso f).mpr ⟨eq.trans same.symm, eq⟩

end Glance

namespace Shift
variable {M : Model} (s : Shift M) (A : Bundle M)

/-- The shifted bundle. -/
@[instance_reducible] def move : Bundle M :=
  bundle (levels (fun d => s.F (win d A)) (fun h => s.F.map (down A h))) (by
    apply Flows.form_profile _ (fun e => size e A)
    · exact fun d => (s.killed_iff ..).mpr (killed A d)
    · exact fun d e t ht hd => (s.profile e _ _).trans (inside A e ht hd)
    constructor
    · intro d b c h k
      exact (s.F.map_seq _ _).symm.trans (congrArg s.F.map (down_seq A h k))
    · exact fun h => s.eqv.exact.map_epic (down_epic A h))

theorem bulk_move : bulk (s.move A) = bulk A := s.len_eq (win 1 A)

theorem transition (G : Glance M) (t : ℝ≥0) (η : ∀ X, Mor (s.F X) X)
    (hη : ∀ {X Y} (f : Mor X Y), η X ≫ₐ f = s.F.map f ≫ₐ η Y)
    (h : ∀ X, (η X).range = D t X) :
    ∃ f : Mor (s.move A) A, (∀ d, (win d).map f = η (win d A)) ∧ (G.F.map f).IsIso :=
  ⟨assemble (fun d => η (win d A)) (fun k => hη (down A k)), fun _ => rfl,
    G.transition _ t (s.bulk_move A) (fun d => h (win d A))⟩

end Shift
end OAI.CategoryTheory.Langlands.Skew
