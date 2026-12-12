module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakSum
public import OAI.AlgebraicGeometry.ZilberPink.Pink.FlagLinePower
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineRepresentation
import OAI.NumberTheory.Transcendence.Exponential.Siegel.NormalSeries

/-!
# Poincaré sections

See also OAI.NumberTheory.Transcendence.PeriodRelations.Switch.Series for bounded domains; also use
NormalSeries from OAI.NumberTheory.Transcendence.Exponential.Siegel here for the analytic summation.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology Analytic

open scoped Matrix.Norms.Operator

variable {s : PureDomain}

open scoped AG

lemma spark_local (L : FlagLine s) {n} {a : Cn n → s.D} {z} (ha : HolAt a z) :
    ∃ v, HolAt v z ∧ ∀ᶠ y in 𝓝 z, v y ∈ L.line (a y) ∧ v y ≠ 0 := by
  obtain ⟨w,l,ne⟩ := L.line_nonzero (a z)
  obtain ⟨A,h,e,f⟩ := s.framedAt ha
  refine ⟨fun y => L.R (A y) *ᵥ w,((L.hol _).comp (holAt_of_analyticAt h)).lit_mulVec regAt_const,?_⟩
  have u : IsUnit (A z) := by rw [e]; exact isUnit_one
  filter_upwards [f,h.continuousAt.eventually (Units.isOpen.mem_nhds u)] with y eq i
  rw [FlagLine.line,eq]
  exact ⟨(L.mem_move_iff (s.color _) i).mpr l,fun hz =>
    ne (mulVec_injective_of_isUnit (L.unit i) (hz.trans (mulVec_zero _).symm))⟩

lemma spark_move (L : FlagLine s) (x) : spark L (s.move x) ∈ L.line x := by
  simpa only [s.move_o] using spark_mem L (s.move x)

namespace Peak
variable {L M : FlagLine s} (p : Peak L) {Γ : Subgroup s.G} {d : ℕ} (t : FlagLinePower L M d)
variable (h : s.G) (b : Γ → ℂ)

def shard (k : Γ) (x : s.D) :=
  p.term h d b (s.move x) k • t.f (spark L (s.move x))

def reach (x : s.D) := ∑' k, p.shard t h b k x

lemma by_light (k : Γ) {x v} (l : v ∈ L.line x) (ne : v ≠ 0) :
    p.c (travel L (h⁻¹ * k.val) v) ≠ 0 ∧
      p.shard t h b k x = (b k / p.c (travel L (h⁻¹ * k.val) v)^d) • t.f v := by
  obtain ⟨z,rfl⟩ := L.line_mul (spark_move ..) (spark_ne _ _) l
  rw [map_smul, map_smul, smul_eq_mul, ← spark_mul,t.scale]
  have nz := (smul_ne_zero_iff.mp ne).1
  refine ⟨mul_ne_zero nz (p.eta_ne _),?_⟩
  rw [mul_pow,mul_comm (z^d),← div_div,smul_smul,div_mul_cancel₀ _ (pow_ne_zero _ nz)]
  rfl

lemma hol_shard {n} {a : Cn n → s.D} {z} (ha : HolAt a z) (k : Γ) :
    HolAt (p.shard t h b k ∘ a) z := by
  obtain ⟨v,hv,l⟩ := spark_local L ha
  have eq := l.mono fun _ hy => p.by_light t h b k hy.1 hy.2
  let c := p.c.comp (travel L (h⁻¹ * k.val))
  have u := (hv.lit_clm c.toContinuousLinearMap).pow d
  exact (((regAt_const (c := b k)).div u (pow_ne_zero _ eq.self_of_nhds.1)).smul
    ((t.hol _).comp hv)).congr (eq.mono fun _ hy => hy.2.symm)

omit p in
lemma soft_lift :
    Soft ⊤ s.radius (fun x => t.f (spark L (s.move x))) := by
  have r : Soft ⊤ s.radius (fun x => s.size (s.move x)) := Soft.self
  exact s.mod_iff.mp (t.growth (s.mod_iff.mpr ((r.r.lamp L).mulVec (.const L.baseGenerator))))

namespace Major
variable {p h b}
-- reorder implicit params for dot
variable {t}

lemma reach_eq (q : p.Major Γ h) (t : FlagLinePower L M d) (hd : q.m ≤ d) (hb : Small b) (g) :
    p.reach t h b (g • s.o) = p.raw h d b g • t.f (spark L g) := by
  unfold reach
  refine Eq.trans ?_ ((q.hasSum hd hb g).smul_const _).tsum_eq
  refine tsum_congr fun k => ?_
  rw [(p.by_light t h b k (spark_mem L g) (spark_ne _ _)).2, ← spark_mul]
  rfl

lemma reach_mem (q : p.Major Γ h) (t : FlagLinePower L M d) (hd : q.m ≤ d) (hb : Small b) (x) :
    p.reach t h b x ∈ M.line x := by
  obtain ⟨g,-,rfl⟩ := s.trans s.o x
  rw [q.reach_eq t hd hb]
  exact Submodule.smul_mem _ _ (t.line _ (spark_mem L g))

lemma reach_mod (q : p.Major Γ h) (t : FlagLinePower L M d) (hd : q.m ≤ d) (hb : Small b) :
    s.Mod (p.reach t h b) := by
  have r : Soft ⊤ s.radius (fun x => p.raw h d b (s.move x)) :=
    ((Soft.const _).mul (Soft.self.pow q.r)).of_le (.of_forall fun x => q.raw_bd hd hb _)
  refine s.mod_iff.mpr ((r.smul (soft_lift t)).congr (.of_forall fun x => ?_))
  simpa only [s.move_o] using (q.reach_eq t hd hb (s.move x)).symm

lemma reach_plot (q : p.Major Γ h) (t : FlagLinePower L M d) (hd : q.m ≤ d) (hb : Small b)
    {n} {a : Cn n → s.D} {z} (ha : HolAt a z) :
    HolAt (p.reach t h b ∘ a) z := by
  obtain ⟨N,f⟩ := (Soft.top_iff s.two_le_radius).mp (soft_lift t)
  obtain ⟨R,r⟩ := s.radius_plot ha
  suffices H : NormalSeriesAt (fun k => p.shard t h b k ∘ a) z from holAt_of_analyticAt H.analyticAt
  refine ⟨_,(q.sum.mul_right (R^q.r)).mul_right (R^N),?_⟩
  filter_upwards [ha.eventually,r] with y hy ry k
  refine ⟨(p.hol_shard t h b hy k).analyticAt.differentiableAt,?_⟩
  rw [Function.comp_apply,shard,norm_smul]
  have nn : 0 ≤ s.radius (a y) := s.radius_nonneg _
  exact mul_le_mul ((q.bound hd hb _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ nn ry _) (q.un k)))
    ((f _).trans (pow_le_pow_left₀ nn ry _)) (norm_nonneg _)
    (mul_nonneg (q.un k) (pow_nonneg (nn.trans ry) _))

lemma reach_hol [CManifold s.D]
    (q : p.Major Γ h) (t : FlagLinePower L M d) (hd : q.m ≤ d) (hb : Small b) (x) :
    HolAt (p.reach t h b) x := by
  obtain ⟨e,c⟩ := hasDim_cdim x
  rw [← e.left_inv c]
  exact (e.symm.regAt_comp_iff le_rfl (e.map_source c)).mp
    (q.reach_plot t hd hb (e.symm_regAt (e.map_source c)))
