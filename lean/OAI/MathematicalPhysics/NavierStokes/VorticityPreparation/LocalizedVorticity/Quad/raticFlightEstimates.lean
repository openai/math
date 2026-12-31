module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.raticPressureCalculation
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Exposure
public import OAI.Analysis.VectorCalculus.Pullback
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PassiveMotionAndEstimates

/-! # Quadratic flight estimates for actual passengers

Close the drift/passenger estimates with one bootstrap:
coarse drift suffices for coarse passenger accuracy, which
suffices to refine the drift at receptors. And run as
an actual cable, meeting `Quad.spec` (see `Desk.prints`).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter Metric
open scoped ContDiff Topology Classical

namespace VorticityPreparation.LocalizedVorticity.Quad
open Lens LocalizedVorticity.Passive Quadratic
open scoped FastVector StrokePay PocketPay

variable {p : Cell} {r : Rig} {S : Stroke} {P : ℝ} {W : R3 → R3} {reg : Register}

abbrev theory (p : Cell) : Prop := Law (Stroke.q0 p) (p.V ^ 20)

lemma Flight.instant (g : Flight p r S) (t : ℝ) :
    ∃ q, Instant p r.aperture q S.F t := by
  obtain ⟨q, photo, view⟩ := g.picture t
  refine ⟨q, photo, by pay [g.room], ?_, g.flight.per, _, g.price, view⟩
  intro x hx
  exact (g.guard t hx).trans (by pay [g.room])

/-! ## First pass: coarse accuracy -/

namespace Passenger

variable {c : R3} {v : ℝ → VF} {κ : ℝ → ℂ} {z : ℂ} {u : ℝ → VF}
variable (h : Passenger p r S W c v κ z u)
include h

lemma smooth {t} (ht : t ∈ Ioo S.a S.b) : ContDiff ℝ ∞ (drift S.F v t) :=
  S.F.contDiff_pullVec t ((h.sharp.setup.reg.slice t (Ioo_subset_Icc_self ht)).smooth.sub
    ((ofRealVec ℂ).contDiff.comp (S.F.smooth_velocity_at t)))

variable [Cash p] (g : Flight p r S) (hw : Chart p.N P W reg)
include g hw

lemma first : Peek p S P W c v 0 (p.E ^ (-2.49 : ℝ)) where
  size := by pay
  slack := by pay
  guess t ht x hx := by
    have hw' := mem_closedBall_zero_iff.mp (hw.support hx)
    have hd := h.sharp.quad rfl t ht (cell p c x) (h.site.central g.room.1 (by pay [hw']))
    rw [zero_smul, sub_zero]
    exact ((here_jet ⟨(h.smooth ht).contDiffAt.of_le (by simp), hd⟩).shrink
      (by pay)).weaken (by pay [g.one_transient ht])

/-- Coarse accuracy on every packet, using only activation bounds. -/
lemma coarse (passive : theory p) {t} (ht : t ∈ Icc S.a S.b) :
    SupLe (u t - p.pack c (z • asC W)) (p.E ^ (-2.15 : ℝ)) := by
  have hp := h.first g hw
  have h₂ := g.change_jet hw h.site ht h.bounded hp.size
  exact ((h.compare g hw hp passive ht).trans
    ((g.seatFits h.site).sup_pack_sub (confined_out hw.toShape S P c z 0 t)
      (hw.toShape.confined _) (fun x => (h₂ x).norm_le))).mono (by pay)

end Passenger

variable {ι : Type} [Fintype ι]

/-! ## Second pass: predictive drift at receptors -/

def rush (p : Cell) (S : Stroke) (c : ι → R3) (e : Env) (w : Wire ι) :=
  wind p.toRoom S.score e (p.packWire c w).total

def ride (p : Cell) (S : Stroke) (c : ι → R3) (e : Env) (w : Wire ι) (i : ι) (t : ℝ) :=
  pullVec (S.F t) (tested p.toRoom S.score e (p.packWire c w) i t)

/-- The scenario for the drift bootstrap, including the trajectories. -/
structure Film (p : Cell) (r : Rig) (S : Stroke) (P : ℝ) (W : R3 → R3) (reg : Register)
    (c : ι → R3) (H : Set ι) (src : ι → Option ι)
    (e : Env) (z : ι → ℂ) (w : Wire ι) : Prop where
  flight : Flight p r S
  chart : Chart p.N P W reg
  drum : ∃ I, Drum p I ∧ curl I = W
  passive : theory p
  leray : Stroke.LerayEstimate p
  plan : Plan p P c H src
  input : Input p reg H z w
  actual : S.Actual p (fieldZone r) e c (p.packWire c w)
  passenger (i) : Passenger p r S W (c i) (rush p S c e w)
    (viscosityRatio p.V e.ν) (z i) (ride p S c e w i)

abbrev courier (p : Cell) (S : Stroke) (c : ι → R3) :=
  p.cut S.score c c id (p.N ^ (0.5 : ℝ))

namespace Film

variable {c : ι → R3} {H : Set ι} {src : ι → Option ι} {e : Env} {z : ι → ℂ} {w : Wire ι}
variable [Cash p] (h : Film p r S P W reg c H src e z w)
include h

/-- Nominal with the light sites suppressed. -/
private def shadow (p : Cell) (W : R3 → R3) (c : ι → R3) (H : Set ι) (z : ι → ℂ) (i : ι) :=
  p.pack (c i) (H.indicator z i • asC W)

private lemma fits (i) : p.Fits (c i) p.regRad := h.flight.seatFits (h.passenger i).site

private lemma well (i) : WellField p.L (shadow p W c H z i) := by
  have hs : Sol (asC W) := by
    rw [h.chart.profile]
    exact h.chart.good.toIsPacket.toSol
  exact (h.fits i).pack_field ⟨hs.smul _, h.chart.toShape.confined _⟩

private lemma pinned (i) : p.Supported (c i) (shadow p W c H z i) := by
  intro x hx
  refine (h.fits i).pack_eq_zero (h.chart.toShape.confined _) (lt_of_le_of_lt ?_ hx)
  unfold Cell.regRad Cell.startRad
  pay

private lemma deriv (i x) :
    ‖fderiv ℝ (shadow p W c H z i) x‖ ≤ p.V ^ (1000 : ℝ) := by
  have j := (h.fits i).pack_jet (h.chart.toShape.confined (H.indicator z i))
    (fun y hy => (asC_jet (h.chart.jet y hy)).const_smul (H.indicator z i)) x trivial
  exact (j.fderiv_le (by pay) (by decide)).trans
    (by pay [h.input.bounded i, norm_indicator_le_norm_self (s := H) z i])

omit [Cash p] in
private lemma coeff (i) : ‖w.c i‖ ≤ p.E ^ (1e-9 : ℝ) * p.unit :=
  h.input.valid.coeff false i

lemma coarse {t} (ht : t ∈ Icc S.a S.b) (i) :
    SupLe (ride p S c e w i t - p.pack (c i) (z i • asC W)) (p.E ^ (-2.15 : ℝ)) :=
  (h.passenger i).coarse h.flight h.chart h.passive ht

private lemma close {t} (ht : t ∈ Icc S.a S.b) (i x) :
    (‖w.c i‖ / p.unit) *
      ‖ride p S c e w i t x - shadow p W c H z i x‖ ≤ p.E ^ (-1.8 : ℝ) := by
  have hh := h.coarse ht i x
  rw [Pi.sub_apply] at hh
  unfold shadow
  by_cases hi : i ∈ H
  · rw [indicator_of_mem hi]
    pay [hh, h.coeff i]
  rw [indicator_of_notMem hi, p.pack_smul, zero_smul, Pi.zero_apply, sub_zero]
  have hb := (h.fits i).sup_pack (h.chart.toShape.confined (z i))
    ((show SupLe (asC W) 10 by rw [h.chart.profile]; exact h.chart.good.bd).smul _) x
  have hc := (norm_le_norm_sub_add _ _).trans (add_le_add hh hb)
  pay [hc, h.input.low i hi, h.input.bounded i]

def sig (p : Cell) (z : ι → ℂ) (w : Wire ι) (i : ι) : ℂ :=
  (w.c i / p.unit) * z i

lemma sig_bd (i) : ‖sig p z w i‖ ≤ p.E ^ (0.001 : ℝ) := by
  rw [sig, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by pay)]
  pay [h.coeff i, h.input.bounded i]

lemma size (i : Option ι) : ‖signal p z w i‖ ≤ p.E ^ (0.001 : ℝ) := by
  cases i with
  | none => rw [signal, norm_zero]; pay
  | some i => exact h.sig_bd i

omit h in
private lemma predicted (t) :
    S.prediction p (p.packWire c w) t (shadow p W c H z) =
    induced p.L S.F t (∑ j ∈ H.toFinset, sig p z w j • source p W (c j)) := by
  unfold Stroke.prediction induced
  rw [Cell.packWire_c]
  congr 3
  refine Eq.trans (Finset.sum_subset H.toFinset.subset_univ ?_).symm ?_
  · intro j _ hj
    rw [mem_toFinset] at hj
    rw [shadow, indicator_of_notMem hj, p.pack_smul, zero_smul, smul_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hu : (p.unit : ℂ) ≠ 0 := by exact_mod_cast (by pay : p.unit ≠ 0)
  rw [shadow, indicator_of_mem (mem_toFinset.mp hj), p.pack_smul, sig, source,
    ← Complex.coe_smul, smul_smul, smul_smul, mul_right_comm _ _ (p.unit : ℂ),
    div_mul_cancel₀ _ hu]

section
variable [KernelTheory]

private lemma residual {i t x} (ht : t ∈ Ioo S.a S.b) (hx : cell p (c i) x ∈ fieldZone r) :
    JetBoundAt 1 1 1 (here p (c i) (drift S.F (rush p S c e w) t) -
      here p (c i) (S.prediction p (p.packWire c w) t (shadow p W c H z)))
      x (p.E ^ (-4.01 : ℝ) * transient (t - S.a)) := by
  have he (f g) : here p (c i) f - here p (c i) g = here p (c i) (f - g) := by
    ext; rw [Pi.sub_apply, here, here, here, Pi.sub_apply, smul_sub]
  have dp : ContDiff ℝ ∞ (S.prediction p (p.packWire c w) t (shadow p W c H z)) :=
    S.F.contDiff_pullVec t (contDiff_biotSavart (S.F.symm.contDiff_pullVec t
      (Sol.sum (fun i _ => (h.well i).toSol.smul _)).smooth) (.inl (by pay)))
  rw [he]
  refine (here_jet ⟨(((h.passenger i).smooth ht).sub dp).contDiffAt.of_le (by simp),
    h.actual.residual t ht _ h.well h.pinned h.deriv
      (fun j y => h.close (Ioo_subset_Icc_self ht) j y) _ hx⟩).weaken ?_
  rw [mul_assoc, Real.norm_of_nonneg (by pay), inv_mul_cancel_left₀ (by pay)]

lemma second {i} (hi : i ∉ H) :
    Peek p S P W (c i) (rush p S c e w) (signal p z w (src i)) (p.E ^ (-4 : ℝ)) where
  size := h.size _
  slack := le_rfl
  guess t ht x hx := by
    obtain ⟨q, instant⟩ := h.flight.instant t
    obtain ⟨I, d, hd⟩ := h.drum
    have hc j := (h.passenger j).site
    have hp : Plan p P c (↑H.toFinset) src := by rw [coe_toFinset]; exact h.plan
    have hx₀ := mem_closedBall_zero_iff.mp (h.chart.support hx)
    have ja := instant.predict (z := sig p z w) h.chart.pitch hc (fun j => by pay [h.sig_bd j])
      hp d h.chart.toShape hd h.leray (mt mem_toFinset.mp hi) hx₀
    have jb := h.residual (x := x) ht ((hc i).central h.flight.room.1 (by pay))
    rw [predicted] at jb
    have je := jb.add ja
    simp only [Pi.sub_apply, sub_add_sub_cancel] at je
    have e : signal p z w (src i) = (src i).elim 0 (sig p z w) := by cases src i <;> rfl
    rw [e]
    exact (je.shrink (by pay)).weaken (by pay [h.flight.one_transient ht])

lemma fine {t} (ht : t ∈ Icc S.a S.b) {i} (hi : i ∉ H) :
    SupLe (ride p S c e w i t -
      p.pack (c i) (printout p S P W (c i) (z i) (signal p z w (src i)) t)) (p.E ^ (-2.908 : ℝ)) :=
  ((h.passenger i).compare h.flight h.chart (h.second hi) h.passive ht).mono (by pay)

end

/-! ### Readout after trim -/

variable (recv : ∀ i, Sol (p.received S.score e c w i)) (cost : extractCost ≤ p.N)
include recv cost

private lemma crop {i f A} (hf : Confined p.regRad f)
    (ha : SupLe (ride p S c e w i S.b - p.pack (c i) f) A) :
    SupLe (((courier p S c).out e w).f i - f) (p.N * A) := by
  rw [ride, h.flight.arrive, pullVec_id] at ha
  change SupLe (p.received S.score e c w i - _) A at ha
  have fit : p.Fits (c i) (p.N ^ (0.5 : ℝ)) := by
    have hs := (h.passenger i).site
    unfold Site at hs
    exact ⟨by pay, by pay, by pay [hs, h.flight.room]⟩
  rw [courier, Cell.cut_f, id_eq]
  refine (Port.sup_extract_sub (A := A) _ (by pay) (recv i).cont ?_ ?_).mono
    (mul_le_mul_of_nonneg_right cost ha.nonneg)
  · intro x hx
    have hh := ha (c i + p.h • x)
    rw [Pi.sub_apply, fit.pack_point (hf.mono (by unfold Cell.regRad; pay)) hx] at hh
    exact hh
  · intro x hx
    rw [hf (by unfold Cell.regRad; pay [hx]), norm_zero]
    exact ha.nonneg

lemma result [KernelTheory] :
    Output p reg (calibration p S P W reg) H src z w ((courier p S c).out e w) := by
  have ht : S.b ∈ Icc S.a S.b := right_mem_Icc.mpr h.flight.lt.le
  have hb i := h.crop recv cost (h.chart.toShape.confined _) (h.coarse ht i)
  have he : ((courier p S c).out e w).ink = w.ink := by
    funext b i
    rw [courier, Cell.cut_ink, id_eq]
  refine ⟨⟨?_, ?_, ?_⟩, he, ?_, ?_⟩
  · intro i
    rw [courier, Cell.cut_f, id_eq]
    exact Port.extract_isPacket _ (by pay) (recv i)
  · intro i
    have q := (hb i).add ((show SupLe (asC W) 10 by
      rw [h.chart.profile]; exact h.chart.good.bd).smul (z i))
    rw [sub_add_cancel] at q
    exact q.mono (by pay [h.input.bounded i])
  · intro b i
    rw [he]
    exact (h.input.valid.coeff b i).trans (by pay)
  · intro i
    have q := h.chart.good.read_bd (hb i)
    rw [map_sub, map_smul, h.chart.profile, h.chart.good.read_profile, smul_eq_mul, mul_one] at q
    exact q.trans (by pay [h.chart.cost])
  · intro i hi
    have q := h.chart.good.read_bd
      (h.crop recv cost (confined_out h.chart.toShape ..) (h.fine ht hi))
    rw [map_sub] at q
    have q' := h.flight.printout_read h.chart (h.passenger i).site
      (h.passenger i).bounded (h.size (src i))
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add q q')).trans
      (by pay [h.chart.cost])

end Film

/-! ## Running the flight as a cable -/

namespace Flight

private abbrev guardRadius (p : Cell) := p.h * p.N ^ (0.2 : ℝ)

variable [Cash p] (g : Flight p r S)
include g

private lemma hush {c} (hc : Site r.aperture c) :
    Quiet p.V S.F S.a S.b c (2 * guardRadius p)
      (Stroke.q0 p ^ 6 * guardRadius p / p.E) := by
  left
  intro t _ y hy
  obtain ⟨q, f, _⟩ := g.picture t
  have hj := (f.exact_jet (x := uncell p c y) hc (by
    rw [mem_closedBall, dist_eq_norm] at hy
    unfold guardRadius at hy
    unfold uncell
    pay [hy])).norm_le
  have hd := f.diffusion
  rw [exactFrame, cell_uncell, norm_smul] at hj
  rw [noise_eq, norm_smul]
  unfold θ at hd
  unfold Stroke.q0 guardRadius
  pay [hd, hj, f.pos]

def reel (p : Cell) (r : Rig) (S : Stroke) := S.block p .quad (fieldZone r)

private lemma tail (passive : theory p) {c x} (hc : Site r.aperture c)
    (hx : x ∈ perBox p.L) (hd : p.h * (p.N ^ (0.5 : ℝ) / 2) ≤ dist x c)
    {f w : VF} (hf : Confined p.regRad f) (ha : SupLe f (p.E ^ (1e-9 : ℝ)))
    (hr : (reel p r S).Reach (p.pack c f) w) :
    ‖w x‖ ≤ p.expTail 0.0091 := by
  obtain ⟨-, v, κ, u, sharp, ev, hs, he⟩ := hr
  have hh := passive sharp.setup ev
  rw [g.arrive, pullVec_id] at he
  rw [← he]
  have hh' : SupLe (u S.a) (p.E ^ (1e-9 : ℝ)) := hs.symm ▸ (g.seatFits hc).sup_pack hf ha
  have sub : 2 * guardRadius p - guardRadius p = guardRadius p := by ring
  have far : 2 * guardRadius p ≤ perDist p.L c x :=
    le_perDist_of_box hx
      (by unfold Site at hc; pay [g.room, hc]) (by pay [hd])
  refine (hh.outside (s := guardRadius p) (m := p.E)
    (by pay) ?_ ?_ ⟨by pay, by pay⟩ ?_ (le_refl 0) ?_ hh' x far).trans ?_
  · rw [sub]; exact ⟨by pay, by pay⟩
  · pay
  · rw [sub]; exact g.hush hc
  · intro y hy
    rw [hs, (g.seatFits hc).pack_eq_zero hf (by unfold Cell.regRad; pay [hy]), norm_zero]
  · have e : Real.log p.V + p.N ^ (0.0091 : ℝ) ≤ p.E := by pay
    unfold Cell.expTail; pay [lin% e, Real.exp_log (by pay : 0 < p.V)]

end Flight

/-- Activation and lift resources. -/
structure Desk (p : Cell) (r : Rig) (R : ℝ) : Prop where
  block : Block.Law p
  stroke : Stroke.Law p
  passive : theory p
  cut : PocketCut p R
  cost : extractCost ≤ p.N
  limit : 1 ≤ R ∧ 8 * R ≤ r.aperture

namespace Desk

variable {R : ℝ} {c : ι → R3} {w : Wire ι} {e : Env}
variable (d : Desk p r R) (seat : Seated p R c)
include d seat

lemma site (i) : Site r.aperture (c i) := by
  unfold Site
  pay [seat.inside i, d.limit]

variable [Cash p]

lemma ready (hw : Valid p w) : p.Ready (fieldZone r) c (p.packWire c w) :=
  d.cut.ready seat hw (by unfold Cell.regRad; pay) (by unfold Cell.allowance; pay)
    (closedBall_subset_closedBall (by pay [d.limit]))

variable (g : Flight p r S)
include g

lemma activate (hw : Valid p w) (he : Env.Allowed p S.score.I e) :
    Block.Success p r.work (Flight.reel p r S) e (p.packWire c w) :=
  d.block.activate (d.stroke.reliable g.ok (le_refl 1) (fun x => by simp [g.arrive]))
    (by unfold Cell.allowance; pay) g.dur he (d.ready seat hw)

lemma works : (courier p S c).Works p r.pay r.work p.groupBudget
    (p.port ∘ c) (p.port ∘ c) (Valid p) := by
  refine d.cut.works (Flight.reel p r S) seat
    (d.cut.destination seat ⟨by pay, by pay⟩) g.flight.performs
    ?_ ?_ (fun _ h => h) ?_
  · unfold Cell.regRad; pay
  · unfold Cell.allowance; pay
  intro e w he hw
  have success := d.activate seat g hw he
  refine ⟨success, fun i x hx hd => g.tail d.passive (d.site seat i) hx (hd i rfl)
    (hw.packet i).supp (hw.sup i) ?_⟩
  rw [← Cell.packWire_f]
  exact success.reach ((d.ready seat hw).well i)

lemma evolves [KernelTheory] [Chamber.ViscousTheory] (hw : Valid p w)
    (he : Env.Allowed p S.score.I e) (i) :
    Evolves p.L p.V S.F (rush p S c e w)
      (viscosityRatio p.V e.ν) S.a S.b (ride p S c e w i) := by
  have hh := (d.activate seat g hw he).session.test ((d.ready seat hw).well i)
  exact Evolves.pull (by pay) hh.reg hh.pde

lemma prints [KernelTheory] [Chamber.ViscousTheory]
    (chart : Chart p.N P W reg) (drum : ∃ I, Drum p I ∧ curl I = W) :
    ∀ {H src}, Plan p P c H src →
      Prints p r S.a S.b c c (spec p reg (calibration p S P W reg) H src) := by
  intro H src plan
  refine ⟨courier p S c, rfl, rfl, d.works seat g, ?_⟩
  intro e w he _ z hw
  have success := d.activate seat g hw.valid he
  have ready := d.ready seat hw.valid
  have actual := d.stroke.actual g.ok he ready success
  suffices h : Film p r S P W reg c H src e z w from
    h.result (fun i => ((success.reach (ready.well i)).1).toSol) d.cost
  refine ⟨g, chart, drum, d.passive, d.stroke.leray, plan, hw, actual, fun i => ?_⟩
  refine ⟨d.site seat i, actual.sharp, d.evolves seat g hw.valid he i,
    by pay [hw.bounded i], ?_⟩
  rw [ride, g.ok.start _ le_rfl, pullVec_id, show S.a = S.score.a from rfl,
    tested_start, Cell.packWire_f]
  refine (g.seatFits (d.site seat i)).sup_pack_sub (hw.valid.packet i).supp
    (chart.toShape.confined _) ?_
  rw [chart.profile]; exact hw.close i

end Desk
end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
