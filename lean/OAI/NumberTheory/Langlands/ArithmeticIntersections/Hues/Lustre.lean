module

public import OAI.NumberTheory.Langlands.Study.StudyLine
import OAI.NumberTheory.Langlands.BLine.LineBasic
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Uniform continuity of scalars on bounded affinoids and compact interiors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology


variable {K : Type*} [NontriviallyNormedField K]


/-- Bounded, uniformly continuous on the specified subset. -/
def lustre (s : Set K) : Subalgebra K (K → K) where
  carrier := {f | UniformContinuousOn f s ∧ ∃ c, ∀ x ∈ s, ‖f x‖ ≤ c}
  algebraMap_mem' c :=
    ⟨uniformContinuous_const.uniformContinuousOn, ‖c‖, fun _ _ => le_rfl⟩
  add_mem' := by
    rintro f g ⟨hf,b,hb⟩ ⟨hg,c,hc⟩
    refine ⟨uniformContinuousOn_iff_restrict.mpr (hf.restrict.add hg.restrict),
      b+c, fun x hx => ?_⟩
    exact (norm_add_le ..).trans (add_le_add (hb _ hx) (hc _ hx))
  mul_mem' := by
    rintro f g ⟨hf,b,hb⟩ ⟨hg,c,hc⟩
    have bf : Bornology.IsBounded (f '' s) :=
      isBounded_iff_forall_norm_le.mpr ⟨b, by rintro _ ⟨x,hx,rfl⟩; exact hb x hx⟩
    have bg : Bornology.IsBounded (g '' s) :=
      isBounded_iff_forall_norm_le.mpr ⟨c, by rintro _ ⟨x,hx,rfl⟩; exact hc x hx⟩
    have hp : UniformContinuousOn (fun x => (f x, g x)) s :=
      uniformContinuousOn_iff_restrict.mpr (hf.restrict.prodMk hg.restrict)
    refine ⟨(bf.prod bg).uniformContinuousOn_smul.comp hp
      (fun x hx => ⟨⟨x,hx,rfl⟩, x,hx,rfl⟩), b*c, fun x hx => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hb _ hx) (hc _ hx) (norm_nonneg _) ((norm_nonneg _).trans (hb _ hx))

variable {s : Set K} {f : K → K}

private lemma poly_le_lustre (hs : Bornology.IsBounded s) :
    poly K ≤ lustre s := by
  have hi : id ∈ lustre s :=
    ⟨uniformContinuous_id.uniformContinuousOn, isBounded_iff_forall_norm_le.mp hs⟩
  intro g hg
  obtain ⟨u,rfl⟩ := mem_poly.mp hg
  clear hg
  induction u using Polynomial.induction_on' with
  | add u w hu hw =>
    simp only [Polynomial.eval_add]
    exact add_mem hu hw
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact mul_mem ((lustre s).algebraMap_mem a) (pow_mem hi n)

private lemma uc_perf (hs : Bornology.IsBounded s)
    (hf : PerfOn (poly K) s f) : UniformContinuousOn f s := by
  obtain ⟨m,u,hu,w,hw,c,hc,h⟩ := hf
  have hw' := poly_le_lustre hs hw
  have hn : w⁻¹ ∈ lustre s := by
    refine ⟨hw'.1.inv₀ ?_, c⁻¹, fun x hx => ?_⟩
    · refine mem_of_superset (Metric.ball_mem_nhds _ hc) ?_
      rintro _ hz ⟨x,hx,rfl⟩
      exact not_lt_of_ge (h x hx).2 (by simpa [Metric.mem_ball] using hz)
    · rw [Pi.inv_apply, norm_inv]
      exact inv_anti₀ hc (h x hx).2
  let l := ringExpChar K ^ m
  have uc : UniformContinuousOn (fun x => f x ^ l) s := by
    refine (mul_mem (poly_le_lustre hs hu) hn).1.congr fun x hx => ?_
    rw [Pi.mul_apply, Pi.inv_apply, ← (h x hx).1, Pi.pow_apply, mul_inv_cancel_right₀]
    exact norm_pos_iff.mp (hc.trans_le (h x hx).2)
  rw [Metric.uniformContinuousOn_iff_le] at uc ⊢
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := uc _ (pow_pos hε l)
  refine ⟨δ,hδ,fun x hx y hy he => ?_⟩
  have hpos : 0 < l := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)) m
  refine le_of_pow_le_pow_left₀ hpos.ne' hε.le ?_
  rw [dist_eq_norm_sub, ← norm_pow, sub_pow_expChar_pow, ← dist_eq_norm_sub]
  exact hd x hx y hy he

variable [IsUltrametricDist K]

theorem uc_approx (hs : Bornology.IsBounded s)
    (hf : ApproxOn (poly K) s f) : UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff_le]
  intro ε hε
  obtain ⟨g,hg,h⟩ := hf ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp (uc_perf hs hg) ε hε
  refine ⟨δ,hδ,fun x hx y hy he =>
    (IsUltrametricDist.dist_triangle_max _ (g x) _).trans (max_le (h x hx)
      ((IsUltrametricDist.dist_triangle_max _ (g y) _).trans (max_le (hd x hx y hy he)
        ((dist_comm _ _).trans_le (h y hy)))))⟩

variable {V : Set (BLine K)}

theorem compact_pt_bound (hV : IsCompact V) :
    Bornology.IsBounded (pt ⁻¹' V) := by
  obtain ⟨C,hC⟩ := hV.bddAbove_image (BLine.continuous_eval 0).continuousOn
  exact isBounded_iff_forall_norm_le.mpr ⟨C,fun x hx => by
    simpa using hC (mem_image_of_mem (fun y : BLine K => y 0) (show pt x ∈ V from hx))⟩

theorem uc_line [IsAlgClosed K] (hV : IsCompact V)
    (h : (line K).RegOn V f) :
    UniformContinuousOn f (pt ⁻¹' V) := by
  rw [UniformContinuousOn, tendsto_iff_ultrafilter]
  intro F hF
  have hu := hF.trans inf_le_left
  have hv : ∀ᶠ z in (F : Filter (K × K)), pt z.1 ∈ V ∧ pt z.2 ∈ V :=
    le_principal_iff.mp (hF.trans inf_le_right)
  obtain ⟨x,hx,ht⟩ := hV.ultrafilter_le_nhds' (F.map (fun z : K × K => pt z.1))
    (show ∀ᶠ z in (F : Filter (K × K)), pt z.1 ∈ V from hv.mono fun z hz => hz.1)
  change Tendsto (fun z => pt z.1) (F : Filter (K × K)) (𝓝 x) at ht
  have hs : Tendsto (fun z => pt z.2) (F : Filter (K × K)) (𝓝 x) := by
    have hd : Tendsto id F (uniformity K) := tendsto_id.mono_left hu
    refine BLine.tendsto_iff.mpr fun a => (BLine.tendsto_iff.mp ht a).congr_dist ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun z => dist_dist_dist_le_left z.1 z.2 a)
      (tendsto_uniformity_iff_dist_tendsto_zero.mp hd)
  obtain ⟨D,m,H⟩ := mem_line_germ.mp (h x hx)
  have G := uc_approx ((compact_pt_bound hV).subset inter_subset_right)
    (H.mono inter_subset_left)
  have h₁ : Tendsto Prod.fst (F : Filter (K × K)) x.cn := tendsto_comap_iff.mpr ht
  have h₂ : Tendsto Prod.snd (F : Filter (K × K)) x.cn := tendsto_comap_iff.mpr hs
  unfold UniformContinuousOn at G
  refine G.mono_left (le_inf hu (le_principal_iff.mpr ?_))
  filter_upwards [hv, h₁ m, h₂ m] with z hz h1 h2 using ⟨⟨h1,hz.1⟩,h2,hz.2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
