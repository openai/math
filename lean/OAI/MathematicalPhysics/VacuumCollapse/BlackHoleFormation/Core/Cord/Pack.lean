module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord.Persistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Uniform packing for single-model persistence
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Graph SmoothBranching.Bichar SmoothBranching.World
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-!
Uniformity device: convergence to the model on moving windows
is controlled by countably many tests on balls. Work over the
resulting filter first.
-/

section

open Metric

/-- Restrict a product-filter event over nhds of a set to the set. -/
lemma restrict {ι X : Type} [TopologicalSpace X] {l : Filter ι} {K : Set X}
    {p : ι × X → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z) :
    ∀ᶠ i in l, ∀ x ∈ K, p (i,x) := by
  obtain ⟨_, ha, _, hb, hit⟩ := eventually_prod_iff.mp h
  exact ha.mono fun i hi x hx => hit hi (subset_of_mem_nhdsSet hb hx)

lemma eventually_plus {ι : Type} {l : Filter ι} {p : ι × ℤ → Prop} :
    (∀ᶠ i in plus l, p i) ↔ ∀ᶠ i in l, ∀ n : ℤ, p (i,n) := by
  rw [plus, eventually_comap]
  refine eventually_congr (.of_forall fun i => ⟨fun h n => h _ rfl, ?_⟩)
  rintro h ⟨_, n⟩ rfl
  exact h n

private def test (k : ℕ) (P : ℝ) (base : Met) (r n : ℕ) (g : Met) : Prop :=
  ∀ i : ℤ, ∀ y ∈ closedBall 0 (r:ℝ),
    dist (jnorm (k+3) (shift (i*P) g - base) y) 0 < 1 / (n + 1)

variable {k : ℕ} {P : ℝ} {base : Met}

private lemma tests {ι : Type} {l : Filter ι} {g : ι → Met}
    (c : Comes k P base l g) (r n : ℕ) :
    ∀ᶠ i in l, test k P base r n (g i) :=
  let h := (c.tends.mono (subset_univ (closedBall 0 (r:ℝ)))).tendsto_jnorm_sub
    (isCompact_closedBall ..) le_rfl
  eventually_plus.mp (restrict (Metric.tendsto_nhds.mp h (1 / (n+1)) (by positivity)))

private lemma of_tests (m : Model k P base) {l : Filter Met}
    (nice : ∀ᶠ g in l, Nice (k+3) g) (all : ∀ r n, ∀ᶠ g in l, test k P base r n g) :
    Comes k P base l id := by
  have fst : Tendsto (fun i : (Met × ℤ) × V 4 => i.1.1)
      (plus l ×ˢ (⊤ : Filter (V 4))) l := tendsto_comap.comp tendsto_fst
  refine ⟨nice, fun x _ => .of_tendsto_jnorm_sub m.station.nice.high.contDiffAt ?_ ?_⟩
  · exact ((fst.mono_left (prod_mono le_rfl le_top)).eventually nice).mono
      fun i h => (h.slide _).high.contDiffAt
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨r, hr⟩ := exists_nat_gt (dist x 0)
  filter_upwards [(fst.mono_left (prod_mono le_rfl le_top)).eventually (all r n),
    tendsto_snd.eventually (isOpen_ball.mem_nhds (mem_ball.mpr hr))] with i h b
  exact (h _ _ (ball_subset_closedBall b)).trans hn

private lemma cut_iff {α : Type} {a : α → Prop} {b : ℕ → ℕ → α → Prop}
    {l : Filter α} :
    l ≤ 𝓟 {x | a x} ⊓ ⨅ i, ⨅ j, 𝓟 {x | b i j x} ↔
      (∀ᶠ x in l, a x) ∧ ∀ i j, ∀ᶠ x in l, b i j x := by
  simp only [le_inf_iff, le_iInf_iff, le_principal_iff]
  rfl

lemma universal (m : Model k P base) :
    ∃ l : Filter Met, l.IsCountablyGenerated ∧ Comes k P base l id ∧
      ∀ {ι : Type} {L : Filter ι} {g : ι → Met}, Comes k P base L g → Tendsto g L l := by
  let l : Filter Met := 𝓟 {g | Nice (k+3) g} ⊓ ⨅ r, ⨅ n, 𝓟 {g | test k P base r n g}
  have info := cut_iff.mp (show l ≤ l from le_rfl)
  refine ⟨l, inferInstance, of_tests m info.1 info.2, ?_⟩
  intro ι L g c
  exact cut_iff.mpr ⟨c.nice, fun r n => eventually_map.mpr (tests c r n)⟩

end

/-!
Applying persistence with a constant periodic guide.
-/

section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

open SmoothBranching.Ultra

variable [Persistence] {k : ℕ} {P : ℝ} {base : Met} (m : Model k P base)
  {l : Filter Met} (c : Comes k P base l id)

include m
omit [Persistence] in
private lemma located (n : Hy ℤ) :
    Sheet.Locates (hull base) (n*P) (hull base) := by
  intro t s near x u
  have cd := (m.high t u).of_le (show (1 : ℕ∞ω) ≤ k by
    have := m.order; norm_cast; omega)
  refine (((tendsCAt_const near).prodMk contDiffAt_id.tendsCAt).andThen
    cd.tendsCAt).congr (.of_forall fun z => ?_) .rfl
  let : UIdx := z.1
  have per : (hull base).shift (n*P) = hull base := by
    simpa only [zsmul_eq_mul] using Sheet.shift_zsmul m.period.sheet n
  exact congrArg (fun h : Sheet => h.state (s,z.2)) per.symm

include c

private lemma persists {g : Hy Met} (near : Near l g) :
    Persists k g (hull base) := by
  refine Persistence.persists _ m.order (near.ev c.nice) m.period.pos fun n =>
    ⟨_, _, ⟨m.station, ?_⟩, located m n⟩
  have lim : Tendsto (fun (_ : UIdx) => (g,n)) uf (plus l) :=
    tendsto_comap_iff.mpr near
  exact fun p _ => (c.tends p trivial).reindex lim

private lemma epoch {g : Hy Met} (near : Near l g) (n : Hy ℤ) :
    TendsCOn k uf
      (fun _ q => (lip g).r (q.1 + n * P, q.2)) (lip base).r univ :=
  tracks_ext ((persists m c near).tracks m.station.edge.canonical (located m n))

variable [l.IsCountablyGenerated]

lemma tracks : Tracks k P base l id where
  tends q _ := by
    let : (plus l).IsCountablyGenerated := by unfold plus; infer_instance
    exact .of_near m.cd.contDiffAt fun pair near =>
      epoch m c (near.map tendsto_comap) pair.2 q trivial
  close {a} ha := by
    refine eventually_iff_near.mpr fun g near => ev_forall.mpr fun t =>
      ev_forall.mpr fun x => ev_imp.mpr fun u => ?_
    obtain ⟨n, s₀, s, ns, eqn⟩ := split_time m.period.pos t
    obtain ⟨x₀, -, nx⟩ := (isCompact_rad_eq 1).exists_near (x := x) u
    have lim := Near.tendsto ns |>.prodMk_nhds nx
    have seen := (epoch m c near n _ trivial).tendsto_apply lim
    have sep := seen.dist ((m.cd.continuous.tendsto _).comp lim)
    rw [dist_self] at sep
    filter_upwards [sep.eventually (ge_mem_nhds ha)] with i h
    have per : (lip base).r (s+n*P,x) = (lip base).r (s,x) := by
      simpa only [lip, Prod.smul_mk, smul_zero, zsmul_eq_mul, Prod.mk_add_mk, add_zero]
        using m.period.ext_period.zsmul n (s,x)
    rw [show t = s+n*P from congrFun eqn i, per]
    exact h

lemma filled_kick :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ g in l, Filled k g ∧ Kick g (hull g) d := by
  have h : ∀ᶠ p in (𝓝[>] 0) ×ˢ l, Filled k p.2 ∧ Kick p.2 (hull p.2) p.1 := by
    refine eventually_iff_near.mpr fun p near => ?_
    have seen := persists m c (near.map tendsto_snd)
    obtain ⟨d, pos, ok⟩ := seen.kick
    have small := (near.map tendsto_fst).ev (Ioc_mem_nhdsGT pos)
    exact seen.filled.and ((ok.and small).mono fun h => h.1.mono h.2.1 h.2.2)
  obtain ⟨a, ha, _, hb, hab⟩ := eventually_prod_iff.mp h
  obtain ⟨d, hit, pos⟩ := (ha.and self_mem_nhdsWithin).exists
  exact ⟨d, pos, hb.mono fun _ hg => hab hit hg⟩

end

/-!
Packing, including uniform jet bounds.
-/

section

open scoped NNReal
open Metric

variable {k : ℕ} {P : ℝ} {base : Met} {l : Filter Met}

open SmoothBranching.Graph.HJ.Ambient in
private lemma outer {q : ℝ × V 3} (far : 2 < ‖q.2‖) (g : Met) :
    jnorm k (lip g).r q = 0 := by
  have eq : (lip g).r =ᶠ[𝓝 q] 0 :=
    (continuousAt_snd.norm.eventually (eventually_gt_nhds far)).mono
      fun _ h => ext_zero (chi_far h.le)
  rw [jnorm_congr eq, jnorm_zero_fun]

private lemma ceiling (t : Tracks k P base l id) (hp : 0 < P) :
    ∃ C : ℝ≥0, ∀ᶠ g in l, ∀ y, jnorm k (lip g).r y ≤ C := by
  obtain ⟨b, hi⟩ := (t.tends.mono (subset_univ _)).jnorm_bounded
    ((isCompact_Icc (a := 0) (b := P)).prod (isCompact_closedBall 0 2)) le_rfl
  refine ⟨b.toNNReal, ?_⟩
  filter_upwards [eventually_plus.mp (restrict hi)] with g h
  rintro ⟨s,x⟩
  rcases lt_or_ge 2 ‖x‖ with far | small
  · rw [outer (q := (s,x)) far]
    exact NNReal.coe_nonneg _
  let n := tick P s
  have eq : (phase P s, x) + (n*P, 0) = (s,x) :=
    Prod.ext (sub_add_cancel ..) (add_zero _)
  rw [← eq, ← jnorm_comp_add_right]
  have fun_eq :
      (fun y => (lip g).r (y + (n*P,0))) =
      fun y => (lip g).r (y.1 + n*P, y.2) := by
    funext y
    exact congrArg _ (Prod.ext rfl (add_zero _))
  rw [fun_eq]
  exact (h n (phase P s, x) ⟨Ico_subset_Icc_self (phase_mem hp s),
    mem_closedBall_zero_iff.mpr small⟩).trans (Real.le_coe_toNNReal b)

public theorem packing [Persistence] : Packing where
  suitable {k P base} m := by
    obtain ⟨l, count, c, univ⟩ := universal m
    have t := tracks m c
    obtain ⟨d, pos, kick⟩ := filled_kick m c
    obtain ⟨C, bound⟩ := ceiling t m.period.pos
    refine ⟨⟨C, d, pos⟩, ?_⟩
    intro ι L g came
    have lim := univ came
    have lifted : Tendsto (fun i => (g i.1,i.2)) (plus L) (plus l) :=
      tendsto_comap_iff.mpr (lim.comp tendsto_comap)
    refine ⟨lim.eventually ?_, fun q h => (t.tends q h).reindex lifted,
      fun pos => lim.eventually (t.close pos)⟩
    filter_upwards [kick, bound, t.close (half_pos pos)] with g h b s
    exact ⟨h.1, h.2, s, b⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cord.packing

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord
