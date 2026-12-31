module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeHarness
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Tail-read estimates and assembly

ESlow.4 (and towards EAux). Work as in `Harness` (80 ppm reserve).
Continue to deep-point tail estimates for:

* reduced residual `acc`. This is where we use both the two-scale
  mapping and the indicial cancellation (`acc_frost`);
* gauge and constraint wave on a test input (`con_frost`, `test_frost`).

By locality we have agreement with the regular witness under the
lower barrier. So with also the readable-point estimates of `Harness`,
`assemble` gives the splits we want.

With 100 ppm, sharpen the reduced residual and finish the mapping
theorem (`forward`). Exports
to `Direct`; the auxiliary estimates are used in `Tie`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

attribute [local instance] Setup.ready Setup.ladder Setup.stock

variable [Epoch]

namespace Swatch.Body
open scoped EvRW

/-! ## Tools for the deep estimates -/

variable {S : Spool} {P : Swatch S} {y : ℋ (X 4)}

theorem box_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℋ ℝ} {f g : ℋ (X P.n → X 4 → E)}
    (hf : P.Box f y s) (hg : P.Box g y s) :
    P.Box (f + g) y s := hf.add hg

theorem box_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X P.n → X 4 → E)} {s : ℋ ℝ}
    (hf : P.Box f y s) (he : Ev (uncurry g =ᶠ[𝓝 (P.p, y)] uncurry f)) :
    P.Box g y s := by
  apply hf.congr
  evt [he] with he
  rw [← S.slow.boxMap_boxPt y] at he
  have c : ContinuousAt (S.slow.boxMap y) (S.slow.boxPt y) := (com_reg _ _ _ _).continuousAt
  exact he.comp_tendsto (continuousAt_fst.prodMk (c.comp (x := (P.p, _)) continuousAt_snd))

variable [Setup]

private theorem big : (32 : ℝ) ≤ root := by room

private theorem aux_margin : nAux ≤ Source.m rates - 2 := by
  unfold nAux
  linarith only [m_window.1, big]

private theorem quad_margin : nTail - 1 ≤ 2 * (Source.m rates - 2) := by
  have hd : cfg.α * cfg.D ≤ root :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (Setup.good.α_small.trans (by norm_num))).trans
      (by room)
  change (root : ℝ) + cfg.α * cfg.D / 1000 - 1 ≤ _
  linarith only [m_window.1, big, hd]

private theorem quiet_margin : nTail - 1 ≤ Source.m rates + cfg.α * cfg.D / 20 := by
  change (root : ℝ) + cfg.α * cfg.D / 1000 - 1 ≤ _
  linarith only [m_window.1, Setup.good.deep_α]

theorem shift_budget (P : Swatch S) (hy : Spot y) :
    K.g.Dom (D.ρ y ^ (Source.m rates - 2)) ((P.shell y).d ^ 2) := by
  evrw [P.shell_d hy]
  simpa using hy.pow (show 2 ≤ Source.m rates - 2 by linarith only [m_window.1, big])

theorem wave_budget (P : Swatch S) (hy : Spot y) (a : ℋ ℝ) (m : ℝ) :
    K.g.Dom (a * D.ρ y ^ m * S.R^2 / (P.shell y).d)
      (a * S.R^2 * D.ρ y ^ (m-1)) := by
  evrw [P.shell_d hy]
  apply Dom.refl.congr
  evt [hy.unit] with hu
  rw [Real.rpow_sub_one hu.1.ne']
  ring

theorem low (hy : Ev (y ∈ D.wedge)) : Readable kAux (0+2) y :=
  ⟨hy, .inl (by room)⟩

/-! ## In the zone: no feedback terms -/

section
variable (h : P.Body 80)
include h

/-- Having the feedback-free ("muted") formulas at this point. -/
structure Muted (P : Swatch S) [Cur] (z : X P.n × X 4) : Prop where
  aligned : (P.desk z.1).Aligned z.2
  acc : P.acc z.1 z.2 = (P.desk z.1).F (P.host z.1) z.2
  con : P.con z.1 z.2 = gaugeField (P.desk z.1) (P.host z.1) z.2
  test (L : Lamp S) : P.test L z.1 z.2 = (P.desk z.1).cF (P.host z.1) L.f z.2

theorem muted (hy : Ev (y ∈ D.zone)) :
    Ev (∀ᶠ z in 𝓝 (P.p, y), Muted P z) := by
  have patch : Ev (deck.law.Patched readPatch Δ) := Setup.fir.patched
  evt [patch, h.quiet hy, (h.part_ready hy).aligned] with hp hq ha
  filter_upwards [hq, ha] with z hz ha
  exact ⟨ha, hp.F_off hz _, hp.C_off hz _, fun _ ↦ hp.cF_off hz _ _⟩

/-- Their Eulerian versions agree as germs. -/
private abbrev LabMatch (P : Swatch S) [Cur] (z : X P.n × X 4) {E : Type} (f g : X 4 → E) :=
  Match {(P.desk z.1).phi z.2} 0 (f ∘ (P.desk z.1).psi) (g ∘ (P.desk z.1).psi)

omit h [Setup] in
private theorem Muted.labMatch [Cur] {z : X P.n × X 4} (hz : Muted P z)
    (hy : z.2 ∈ interior D.under) {E : Type} {f g : X 4 → E} (he : EqOn f g D.under) :
    LabMatch P z f g := by
  apply Match.at0_iff.mpr
  rintro _ rfl
  rw [← hz.aligned.cancel] at hy
  exact (hz.aligned.psi.continuousAt.eventually
    (mem_interior_iff_mem_nhds.mp hy)).mono fun _ hx ↦ he hx

/-- Enough to have the three estimates (readable points, regular
witness in zone, deep tail) plus the local agreement test he. -/
private theorem assemble {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {l : ℕ} {n : ℝ} {w : ℋ (ℝ → ℝ)}
    {f g : ℋ (X P.n → X 4 → E)}
    (order : k + 2 ≤ l)
    (read : ∀ {y : ℋ (X 4)} {j : ℕ∞}, Readable l (j+2) y →
      (P.w4 j y).View (uncurry f) (w (y 0)))
    (piece : ∀ {y : ℋ (X 4)}, Ev (y ∈ D.zone) → P.At4 g y (w (y 0)))
    (frost : ∀ {y : ℋ (X 4)}, Frost y → P.Box (f - g) y (w (y 0) * D.ρ y ^ n))
    (he : Ev (∀ z, Muted P z → z.2 ∈ interior D.under →
      LabMatch P z (P.host z.1) (P.part z.1) → uncurry f z = uncurry g z)) :
    P.Spl k n w f g := by
  have uc {y : ℋ (X 4)} (hy : Ev (y ∈ D.wedge)) := (read ⟨hy, .inl order⟩).uc
  refine join h.ok (fun _ ↦ uc) (fun _ hy ↦ read ⟨hy.wedge, .inr hy⟩)
    (fun _ ↦ piece) (fun _ ↦ frost) ?_
  -- For agreement, enough to check in the interior, then use continuity.
  refine Ev.forall_iff.mpr fun y ↦ Ev.imp_iff.mpr fun hy ↦ ?_
  have zone := hy.mono fun x ↦ x.1
  have wedge : Ev (y ∈ D.wedge) := by
    evt [hy, plain_good.under_wedge] with hy hw; exact hw hy
  evt [uc wedge 0 (by simp), (piece zone).uc 0 le_top, he, h.muted zone, h.lo.agree_host,
    plain_good.under_dense] with cf cg he mu ha den
  filter_upwards [cf.ev_nat, cg.ev_nat, mu.eventually_nhds] with z f0 g0 mz hz
  -- Approach from interior (vary only second coordinate; stay muted).
  have t : Tendsto (fun x ↦ (z.1, x)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply tendsto_nhds_unique_of_frequently_eq (f0.continuousAt.tendsto.comp t)
    (g0.continuousAt.tendsto.comp t)
  apply ((mem_closure_iff_frequently.mp (den hz)).and_eventually (t.eventually mz)).mono
  rintro x ⟨hx, mu⟩
  exact he _ mu hx (mu.labMatch hx (ha _))

/-! ## Deep estimates: reduced residual

Off patch, use the local law. Expand around the regular part:
* quadratic error enjoys two factors of the tail (twice shifted);
* linear on the noncusp tail gains null depth vs raw differentiation;
* linear on cusp uses the high-order cancellation.
-/

/-- Middle term of the expansion. Estimate at all spots (not
just frost), for later use in its own right. Warm: readable bounds
suffice; deep: operator at part on rem minus part, costs just one
order of depth along with R². -/
theorem lin_coarse (hy : Spot y) :
    P.Box P.lin y (S.R^2 * D.ρ y ^ (nTail-1)) := by
  by_cases hd : K.g.Dom (1 : ℋ ℝ) (D.ρ y)
  · apply (pack h.ok hy (h.lin_read ⟨hy.wedge, .inr (.inr ⟨hy, hd⟩)⟩ hy.zone)).mono
    simpa using! (hy.awake hd (nTail-1)).mul_left (S.R^2)
  · have b := h.lo.boxed ⟨hy, hd⟩
    apply Sym.mono (b.cribs.linF b.cradle .refl
      (u := P.rem - P.part) ((h.lo.rem y).tail hy))
    simpa only [Pi.one_apply, one_mul] using! wave_budget P hy 1 nTail

/-- Three terms as above; pay fixed powers of R (the largest
budgeted for the indicial cancellation on the cusp). -/
theorem acc_frost (hy : Frost y) :
    P.Box (P.acc - P.accPart) y
      (S.R^(2 * cfg.W) * D.ρ y ^ (nTail - 1)) := by
  have b := h.lo.boxed hy
  refine box_congr (box_add
    (f := fun q ↦ (P.desk q).F (P.host q) - P.accPart q - P.lin q)
    (g := P.lin) ?_ ?_) ?_
  · refine b.cribs.residue b.cradle b.lit b.plays (h.host_shift hy)
      (shift_budget P hy.spot) (r := P.rem - P.part) ?_ ?_ ?_
    · evt [h.lo.cusp_id] with id
      intro q
      rw [id, Pi.add_apply, add_comm, add_sub_assoc]
      rfl
    · apply ((h.coverR_pow _).mul (hy.spot.pow quad_margin)).congr
      evt [hy.spot.unit] with hu
      rw [one_mul, two_mul, Real.rpow_add hu.1, sq]
    · evrw [P.shell_d hy.spot]
      exact hy.spot.lose quiet_margin _
  · apply (h.lin_coarse hy.spot).mono
    exact (Shell.dom_pow_mono h.coverR (by room)).mul_right _
  · evt [h.muted hy.spot.zone] with m
    filter_upwards [m] with z m
    simp only [uncurry, Pi.add_apply, Pi.sub_apply, m.acc, sub_add_cancel]

/-! ## Deep estimates: auxiliaries -/

/-- Gauge needs no special cancellation: tail cost as for the
host tail with shifts; this more than meets the auxiliary order. -/
theorem con_frost (hy : Frost y) :
    P.Box (P.con - P.conPart) y (1 * D.ρ y ^ nAux) := by
  have b := h.lo.boxed hy
  have shift := h.host_shift hy
  have part := b.cribs.ready b.cradle (b.cradle.probe (k := ⊤))
  have host := b.cribs.actual b.cradle (shift.monoSize (shift_budget P hy.spot))
  refine box_congr (f := fun q ↦ gaugeField (P.desk q) (P.host q) - P.conPart q) ?_ ?_
  · apply Sym.mono (part.diff_read host shift.jet gauge_smooth)
    simp only [one_mul]
    exact hy.spot.pow aux_margin
  · evt [h.muted hy.spot.zone] with m
    filter_upwards [m] with z m
    exact congrArg (· - _) m.con

/-- Operator at host on test tail: costs one order of depth
and R². For operator difference applied to regular part of test,
pack the latter into a box with its shifts (cost R²), then pay also
the host tail with shifts. Finally use locality and linearity to
see that, as germs, we estimated the right thing. -/
theorem test_frost (L : Lamp S) (hy : Frost y) :
    P.Box (P.test L - P.testPart L) y (L.w (y 0) * S.R^2 * D.ρ y ^ (nAux - 1)) := by
  have b := h.lo.boxed hy
  have shift := h.host_shift hy
  have small := shift_budget P hy.spot
  have jet := h.lamp_zone L hy.spot.zone
  refine box_congr
    (box_add (f := fun q ↦ (P.desk q).cF (P.host q) (L.f - L.a))
      (g := fun q ↦ (P.desk q).cF (P.host q) L.a - P.testPart L q) ?_ ?_) ?_
  · apply Sym.mono (b.cribs.cF b.cradle (shift.monoSize small)
      (u := fun _ ↦ L.f - L.a) ((lamp_split P L y).tail hy.spot))
    exact wave_budget P hy.spot _ _
  · have r := pack h.ok hy.spot (f := fun _ ↦ L.a) jet.val
    refine Sym.mono (b.cribs.diff_cF b.cradle shift small
      (u := fun _ ↦ L.a)
      ⟨Shell.At.aligned r, fun w hw ↦ pack h.ok hy.spot
        (f := fun _ ↦ pds w L.a) (jet.view_one w hw)⟩) ?_
    exact (hy.spot.lose ((sub_le_self _ zero_le_one).trans aux_margin) _).congr
      (.all (mul_comm ..))
  · have hw := low hy.spot.wedge
    evt [h.muted hy.spot.zone, (h.ready hw.rem).temporal_germ,
      (h.lamp_read L hw).reg, jet.reg] with m t f a
    filter_upwards [m, t, f, a] with z m t f a
    simp only [uncurry, Pi.add_apply, Pi.sub_apply, m.test L, m.aligned.cF_sub t f a]
    exact (sub_add_sub_cancel ..).symm

/-! ## Splits at 80 ppm -/

theorem acc_coarse :
    P.Spl (kAcc + 4) (nTail - 1) (fun _ ↦ S.R ^ (2 * cfg.W)) P.acc P.accPart :=
  h.assemble (by room)
    (fun hy ↦ (h.acc_read hy).mono (h.coverR_pow _))
    (fun hy ↦ (h.acc_zone hy).mono (h.coverR_pow _)) h.acc_frost
    (Ev.all fun _ mu _ m ↦ mu.acc.trans (((FrozenLink.refl _).F m).eqOn rfl))

theorem con : P.Spl kAux nAux 1 P.con P.conPart :=
  h.assemble (by room) h.con_read h.con_zone h.con_frost
    (Ev.all fun _ mu _ m ↦ mu.con.trans (((FrozenLink.refl _).C m).eqOn rfl))

theorem test (L : Lamp S) :
    P.Spl ↑(kAux - 2 : ℕ) (nAux - 1) (fun t ↦ L.w t * S.R^2)
      (P.test L) (P.testPart L) := by
  refine h.assemble (by room) (h.test_read L) (h.test_zone L) (h.test_frost L) ?_
  have e : Ev (EqOn L.f L.a D.under) :=
    Ev.forall_iff.mpr fun y ↦ (L.splits y).agrees
  evt [e] with e
  intro z mu hy m
  exact (mu.test L).trans (((FrozenLink.refl _).cF m (mu.labMatch hy e)).eqOn rfl)

end

/-! ## Sharp estimates and conclusion

Spend reserve as in `Shot`: estimates at 80 ppm with fixed loss,
upgrade by comparison to estimates at 100 ppm with no loss.
-/

variable (h : P.Body 100)
include h

theorem acc : P.Spl (kAcc + 4) (nTail - 1) 1 P.acc P.accPart :=
  h.upgrade_split (show (80 : ℝ) + 1 ≤ 100 by norm_num)
    (n := 2 * cfg.W) (by room)
    (fun x _ ↦ x.trim.acc) (fun x B ↦ x.trim.accPart (x.trimPart B))
    (fun h ↦ h.acc_coarse)

theorem lin (hy : Spot y) :
    P.Box P.lin y (D.ρ y ^ (nTail-1)) :=
  h.upgrade_box (show (80 : ℝ) + 1 ≤ 100 by norm_num)
    (n := 2) (by room) hy
    (fun x B ↦ Desk.linF ⟨deck.law.base, x.trim.slots⟩
      (x.trimPart B) (x.trim.rem - x.trimPart B))
    (fun h ↦ h.lin_coarse hy)

theorem direct : S.Direct P.pc P.p P.x P.B := by
  have h₁ := h.lower (show (80 : ℝ) ≤ 100 by norm_num)
  have h₀ := h₁.lo
  refine {
    correction := h₀.correction
    frame := fun t ↦ (h₀.slots t).fst
    rem := h₀.rem
    slots := h₀.slots
    host := h₁.host
    acc := h.acc
    regular := ?_
    temporalSize := ?_
    germ := ?_
    frame_close := fun t ↦ (h₁.slots_sharp t).fst
    slots_close := h₁.slots_sharp
    host_close := h₁.host_close }
  · exact Ev.forall_iff.mpr fun _ ↦ Ev.imp_iff.mpr fun he ↦ (h₀.part_temp he).mem
  · intro y hy
    apply (h₀.part_temp hy).dom_of_continuousOn (f := temporalSize ∘ unpack)
    intro g hg
    exact ((Temporal.temporalSize_cont hg).comp continuous_unpack.continuousAt).continuousWithinAt
  · evt [h₀.seat] with hg
    intro t
    exact (hg t).mono fun _ hh r hr ↦
      let s := (hh r hr).2
      ⟨s.usable.valid, s.exact.slots, s.skew⟩

end Swatch.Body

theorem forward [Setup] : Forward :=
  ⟨still_facts, proper, fun {_ n pc p x B} hs h ↦
    Swatch.Body.direct (P := ⟨n, pc, p, x, B⟩) (.of_plot hs h)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
