module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Covariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffChart.Cove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Flow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce.Overcast

/-!
# Covariance for the marked map

The exponential of the aligned spool meets the criterion for
algebraization on Y. In a rational chart around zero its expansions
at diagonal markings have rational coefficients. Promote to
covariance by Galois and slash theory.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular Modular.Auto Modular.GF
open Filter UpperHalfPlane
open scoped Topology LaurentSeries

variable {D : ℕ}

private theorem tagger_eq (γ : Mob) : tagger D γ = (GF.red D γ).gl := rfl

private theorem diag_dmat [NeZero D] (v) (σ) :
    diagonal 1 v * (dmat D σ).gl = diagonal 1 (v * GF.cyc D σ) := by
  simp [diagonal, dmat, ←map_mul, GL2.diag_mul]

private theorem weight_criterion [NeZero D] (f : Label D → Mer)
    (growth : ∀ M, (f M).Growth)
    (cov : ∀ M γ, Mer.slash (GQ.int γ) (f M) = f (M * tagger D γ))
    (R : ℕ) (s : ℂ⸨X⸩) (hq : ∀ v, (f (diagonal 1 v)).HasQ R s)
    (fixd : ∀ σ, coeffMap σ s = s) :
    Weight D 0 (fun A => f A.gl) := by
  have inv (M) : (f M).Invariance D := by
    intro γ h
    rw [cov, tagger_eq, (GF.mem_gamma γ).mp h, map_one, mul_one]
  have modf (M) : (f M).IsModular := ⟨⟨D, NeZero.pos _, inv M⟩, fun γ => by
    rw [cov]
    apply growth⟩
  let u (M) := F.mk (f M) (modf M)
  have level (M) : (u M).Level D := by
    rw [F.level_iff]
    simpa [u] using inv M
  have slash (M γ) : F.slash (GQ.int γ) (u M) = u (M * tagger D γ) :=
    F.ext (by simpa [u] using cov M γ)
  have diag (v) : (u (diagonal 1 v)).mer.HasQ R s := by simpa [u] using hq v
  have gd (v w σ) : F.gal σ (u (diagonal 1 v)) = u (diagonal 1 w) :=
    F.gal_eq σ (diag v) (by rw [fixd]; exact diag w)
  have gal (M σ) : F.gal σ (u M) = u (M * (dmat D σ).gl) := by
    obtain ⟨v, γ, rfl⟩ := split_label M
    obtain ⟨δ, e⟩ := exists_twist D σ γ
    rw [←slash, F.gal_slash σ (level _) e, mul_assoc, tagger_eq, ←map_mul, e, map_mul,
      ←mul_assoc, diag_dmat, ←tagger_eq, ←slash, gd _ (v * GF.cyc D σ)]
  simpa only [u, F.mer_mk] using Weight.of_covariant (u:=fun A : GL2 (ZMod D) => u A.gl)
    (fun _ _ => slash _ _) (fun _ _ => gal _ _)

open scoped Common.Analytic

private theorem mer_chart {X : Sch ℚ} {r : ℚ →+* ℂ} (x : ℂ → X.pt r)
    (h : ∀ z ∈ upperHalfPlaneSet, X.AnalyticPtAt x z)
    (c : X.AffChart) (hc : ∃ z : ℍ, c.contains (x z)) (b : c.S) :
    ∃ f : Mer, (∀ z : ℍ, c.contains (x z) → f z = c.coord b (x z)) ∧
      ∀ z : ℂ, 0 < z.im → ∀ᶠ w in 𝓝[≠] z, c.contains (x w) ∧
        c.coord b (x w) = f (ofComplex w) := by
  obtain ⟨a, ha⟩ := hc
  have op := isOpen_upperHalfPlaneSet
  obtain ⟨high, mer⟩ := c.meromorphicOn op
    (range_coe ▸ isPreconnected_range continuous_coe) h a.im_pos ha
  let k (z : ℍ) := c.coord b (x z)
  have e (z : ℍ) : (fun w => c.coord b (x w)) =ᶠ[𝓝[≠] (z : ℂ)] k ∘ ofComplex := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds z.im_pos)] with w hw
    dsimp only [k, Function.comp_apply]
    rw [ofComplex_apply_of_im_pos hw]
  let f := Mer.ofMeromorphic k (fun z => (mer b _ z.im_pos).congr (e z))
  have germ (z : ℍ) : f ∘ ofComplex =ᶠ[𝓝[≠] (z : ℂ)] fun w => c.coord b (x w) :=
    (Mer.germ_ofMeromorphic k _ z).trans (e z).symm
  refine ⟨f, fun z hz => (Mer.Reg.of_germ ((h _ z.im_pos).coord c hz b) (germ z)).2,
    fun z hz => ?_⟩
  have hm := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp high) z hz
  filter_upwards [hm, mem_nhdsWithin_of_mem_nhds (op.mem_nhds hz), germ ⟨z, hz⟩]
    with w hw hw' he
  exact ⟨hw.resolve_right (fun hn => hn hw'), he.symm⟩

private theorem covariance [NeZero D] {X : Sch ℚ} {r : ℚ →+* ℂ}
    (x : Label D → ℂ → X.pt r)
    (h : ∀ M, ∀ z ∈ upperHalfPlaneSet, X.AnalyticPtAt (x M) z)
    (cov : ∀ M γ (z : ℍ),
      x M ((γ • z : ℍ) : ℂ) = x (M * tagger D γ) z)
    (a : X.pt r) (lim : ∀ M, Tendsto (fun z : ℍ => x M z) atImInfty (𝓝 a))
    (c : X.AffChart) (hc : c.contains a)
    (R : ℕ) (hr : 0 < R)
    (q : ∀ b, ∃ s : ℂ⸨X⸩, (∀ σ, coeffMap σ s = s) ∧
      ∀ v, ∀ᶠ (z : ℍ) in atImInfty, Reads s (qp R z) (c.coord b (x (diagonal 1 v) z))) :
    Garden.Covariant X r x := by
  refine ⟨fun M _ hz => (h M _ hz).continuousAt, c, fun b => ?_⟩
  have high (M) : ∀ᶠ (z : ℍ) in atImInfty, c.contains (x M z) :=
    (lim M).eventually ((c.isOpen_contains _).mem_nhds hc)
  choose f hf hg using fun M => mer_chart (x M) (h M) c (high M).exists b
  obtain ⟨s, fixed, hq⟩ := q b
  refine ⟨f, weight_criterion f ?_ ?_ R s ?_ fixed, hg⟩
  · intro M
    refine Mer.growth_of_limit (c:=c.coord b a) (k:=0) hr ?_
    simp only [zpow_zero, div_one]
    exact ((c.continuousAt_coord hc b).tendsto.comp (lim M)).congr'
      ((high M).mono fun z hz => (hf M z hz).symm)
  · intro M γ
    refine Mer.eq_of_high ((high (M * tagger D γ)).mono fun z hz => ?_)
    rw [Mer.slash_int, hf _ _ hz, hf _ _ (by rwa [cov]), cov]
  · intro v
    refine ⟨hr, ?_⟩
    filter_upwards [high (diagonal 1 v), hq v] with z hz he
    rwa [hf _ _ hz]

open Honda

private theorem fixed_rats {s : PowerSeries ℂ} (h : s ∈ swarm rats) (σ) :
    coeffMap σ (s : ℂ⸨X⸩) = s := by
  ext i
  rw [coeffMap_coeff, PowerSeries.coeff_coe]
  split
  · rw [map_zero]
  · obtain ⟨q, hq⟩ := mem_rats.mp (mem_swarm.mp h i.natAbs)
    rw [←hq, map_ratCast]

namespace Pin

variable {E : EC ℚ} {R : ℕ} [NeZero R]
variable (c : Pin E) (b : Band E.conductor R D)

private def disk (E : EC ℚ) := cuspFunction 1 E.spool

private theorem disk_an (E : EC ℚ) : AnalyticAt ℂ (disk E) 0 :=
  Bounce.disk_analytic E.qSeries_spool one_pos _ (Metric.mem_ball_self one_pos)

private theorem disk_zero (E : EC ℚ) : disk E 0 = 0 := by
  simpa [disk] using Bounce.disk_coeff E.qSeries_spool one_pos 0

private theorem disk_rats (E : EC ℚ) : jet (disk E) ∈ swarm rats := by
  refine mem_swarm.mpr fun n => ?_
  rw [disk, Bounce.disk_coeff E.qSeries_spool one_pos]
  exact mem_rats.mpr ⟨E.an n / n, by simp⟩

private theorem map_sail (M : Label D) (z : ℂ) :
    c.map b (algebraMap ℚ ℂ) M z = sail c.v (spool b M z) := by
  rw [Pin.map, GS.expB_algebraMap, sail_apply]; rfl

private theorem diagonal_sail (u v) (z : ℍ) :
    c.map b (algebraMap ℚ ℂ) (diagonal u v) z = sail c.v (disk E (qp R z)) := by
  rw [c.map_align _ _ (b.diag u v), GS.expB_algebraMap, purl_apply, sail_apply]
  have h : qp R z = Bounce.q ((shaft R 1).real • z) := by
    rw [Bounce.q, shaft_real, Matrix.SpecialLinearGroup.coe_one, mz_one]
    simp [qp, Function.Periodic.qParam, mul_div_assoc]
  rw [h, disk, Bounce.disk_q E.qSeries_spool]

open scoped OnePoint

public theorem covariant [NeZero D] (r : ℚ →+* ℂ) :
    Garden.Covariant E.space r (c.map b r) := by
  obtain rfl := Subsingleton.elim r (algebraMap ℚ ℂ)
  obtain ⟨chart, hc⟩ := E.space.exists_affChart_contains (0 : E.pt (.id ℚ))
  have hc' : chart.contains (0 : E.pt (algebraMap ℚ ℂ)) := by
    rw [←map_zero (E.map (algebraMap ℚ ℂ) (RingHom.comp_id _))]
    exact chart.contains_map hc _ _
  refine covariance (c.map b _) ?_ (c.map_cov b _) (0 : E.pts ℂ)
    (fun M => cuspFilter_infty ▸ (c.map_cusp b _ M ∞)) chart hc' _ (NeZero.pos R) ?_
  · intro M z hz
    rw [show c.map b (algebraMap ℚ ℂ) M = sail c.v ∘ spool b M from
      funext (c.map_sail b M)]
    exact (analytic_sail _ _).comp (analytic_spool b M hz)
  · intro g
    let f := Honda.run chart c.v g
    have hf : AnalyticAt ℂ f 0 :=
      (analytic_sail c.v _).coord chart (by rwa [map_zero]) g
    have ha : AnalyticAt ℂ (f ∘ disk E) 0 :=
      (AnalyticAt.comp (by rwa [disk_zero]) (disk_an E))
    refine ⟨jet (f ∘ disk E), fixed_rats ?_, fun v => ?_⟩
    · rw [Function.comp_def, jet_comp hf (disk_an E) (disk_zero E)]
      exact chain_swarm (by rw [constant_jet, disk_zero])
        (sail_rational chart c.v hc g) (disk_rats E)
    · filter_upwards [((qp_lim (NeZero.pos R)).mono_right nhdsWithin_le_nhds).eventually
        (jet_reads ha)] with z hz
      rw [diagonal_sail]
      exact hz

end Pin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
