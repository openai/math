module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Loss
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Specialization

/-!
# Detection by tangent probes
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

variable [Tangent.Current]

lemma axis_direction : ∀ᵂ M, ∀ [AutWorld M] {S : Scale} {n : Ix} {X : InternalSystem}
    (Y : EstimateFamily n) (L : link X Y) (p : S.Pick),
    Y.direction S p (axis Y L) = axis Y L := by
  eventually M =>
  intro _ S n X Y L p
  transfer +merge
  let := L.dec
  unfold DetectorSystem.direction
  ext i
  simp [Pi.single_apply]

lemma detects : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E}
    [Finite X.rank.E] (_ : DiscChoices S) (p : S.Pick) {f : Matrix X.rank.E n.E S.K},
    Packet g.x g.j t d m Y L j e A C F G → Y.ArcCertified S j e →
    BettiComparison (S.twist p) (periodMatrices Y j p) (bettiResidue Y) (bettiProjection Y L) C f →
    Detects C f G m := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G _ c p f h perf detectorComparison
  let y := Y.landing (j p)
  obtain ⟨l⟩ := c.pool p
  have arcData (t) : l.d.DescendsToFractionField (G t) ∧ (G t).Good := by
    obtain ⟨_,_,cu,e⟩ := h.arcs.cue t
    rw [← e]
    exact ⟨(perf.reads cu p).reel l, cu.ready.good⟩

  rw [← l.sigma] at detectorComparison
  obtain ⟨Q,q⟩ := detectorComparison.sq
  refine detects_of_probes l.d _ Q _ _ (fun t => (arcData t).1) detectorComparison.is_residueOp q ?_
  intro H D z s loss
  obtain ⟨r,pos,wet⟩ := c.radius
  refine ‡scan Y L m y H D r h.scans ?_ pos z s ?_
  · have e := h.jumps p
    transfer +zeta +merge [e]
    rw [e]; exact ⟨_,rfl⟩

  obtain ⟨W,cu,one⟩ := h.arcs.one
  change Y.ArcInput S j (axis Y L) W at cu
  have rd := perf.reads cu p
  rw [‡axis_direction] at rd
  intro x small
  have w := wet x small
  refine ⟨rd.continuous w, rd.straight w, ?_⟩
  suffices ∃ (b : l.d.Probe) (t : S.K), ((b.view (G t)).map (periodMatrices Y j p).val) =
      Y.flag (Y.visit y (axis Y L) x) by
    obtain ⟨b,t,e⟩ := this
    rw [←e]
    exact ⟨(b.view_good (arcData t).1 (arcData t).2).map (msurj_gl _), loss b t⟩
  by_cases n : x ≠ 0
  · exact ⟨l.probe w n, 1, by rw [← one, ← l.view_ne _ w n]; exact rd.view l w⟩
  obtain rfl : x = 0 := not_ne_iff.mp n
  obtain ⟨u,su,nu⟩ : ∃ u, cnorm u < r ∧ u ≠ 0 := by
    transfer [pos]
    refine ⟨(↑(r/2) : ℂ), ?_, by exact_mod_cast (half_pos pos).ne'⟩
    rwa [Complex.norm_real,Real.norm_of_nonneg (half_pos pos).le,half_lt_self_iff]
  refine ⟨l.probe (wet u su) nu, 0, ?_⟩
  rw [h.arcs.zero, Loop.Probe.view_scale,l.sigma,‡visit_zero]
  exact (centered Y j (g:=g) h perf p).2

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
