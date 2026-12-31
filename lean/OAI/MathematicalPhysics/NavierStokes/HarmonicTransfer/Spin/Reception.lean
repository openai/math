module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.SpinTransit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.SectionDataInPhaseGauge
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.NormEstimates.Absorption

/-!
# Transfer of the spin signal
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField
open scoped FastPack FastCol

variable [Scale]

/-!
## Spin before axisymmetry

Here we no longer have the full accuracy of the frozen equations,
but still need to account for possible forcing from the evolving
lower-frequency (non-K) fields.

We use canonical momenta. The macro forcing has no K now, and any K
activity in their flux is perturbative (relative to the amount of
K activity). Thus their K labels are transported well. For a
resonant spinning label, the angular momentum thus transports the
earlier signal, and closedness controls the axial component too.
We make this into a bootstrap on the amount of K activity.
-/

section

open Label Packet Compact Set

open HarmonicTransfer.Frame

/-- Input for propagation in a box: near this speed, among the resonant labels,
the high-frequency (K) and spinning labels coincide; they are fed spin
of at most size `M` at the earlier cut. -/
structure Fed (s : Qpkt) (τ q : 𝓡) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  spin {l} : Near q l → (isK l ↔ m l ≠ 0)
  root {x l} : Box first τ q x → z x = edge → isK l → Near q l → ‖s l x‖ ≤ M

namespace Boat
namespace Route

variable {w : Boat} {x : Coord} {τ q : 𝓡} {l : Label}

private lemma close' (hw : w.Route) : ‖2 * w.Y - 1‖ < 1 :=
  hw.close.trans_lt (by trop)

private lemma comp_R (hw : w.Route) :
    CompactSym .narrow w.R := by
  have h : CompactSym .narrow (2 * w.Y) := by
    rw [two_mul]
    exact hw.comp_Y.add hw.comp_Y
  exact (h.inverse hw.close').mul
    ((hw.comp_Y.travel.add (hw.comp_b.mul hw.comp_Y.dz)).add (hw.comp_v.mul hw.comp_Y.da))

private lemma split_at {f : Qpkt} {M N : ℝ} (hf : ‖f‖ ≤ M)
    (h : ∀ l, isK l → ‖f l x‖ ≤ N) : At f x (.kr N M) := by
  intro l
  unfold Cost.eval
  split
  · split <;> exact (norm_at_le ..).trans hf
  · exact h l ‹_›

private lemma add_same {f g : Qpkt} {c} (hf : At f x c) (hg : At g x c) : At (f + g) x c :=
  (hf.add hg).mono (sup_le le_rfl le_rfl)

private lemma half {f : Qpkt} {c} (hf : At f x c) : At ((2 : 𝓒)⁻¹ • f) x c :=
  (hf.smul_bound (show ‖(2 : 𝓒)⁻¹‖ ≤ 1 by trop)).mono
    ⟨(one_mul _).le, (one_mul _).le, (one_mul _).le⟩

/-- Velocity cost on a K label. Allow an extra factor K for axial velocity. -/
private def bill (w : Boat) (x : Coord) (l : Label) :=
  max (‖w.b l x‖ / ‖K‖) ‖w.v l x‖

private structure Corrections (w : Boat) (x : Coord) (l : Label) (M : ℝ) : Prop where
  z : ‖w.kz l x - w.b l x‖ ≤ M
  a : ‖w.ka l x - w.s l x‖ ≤ M
  v : ‖w.s l x - w.v l x‖ ≤ M
  flux : ‖w.flux l x‖ ≤ M

variable {N : ℝ}

/-- On K labels, all the corrections and even the flux are small
on the velocity scale (quadratic, need at least one factor in K). -/
private lemma corrections (hw : w.Route) (hx : Box first τ q x)
    (h : ∀ l, isK l → bill w x l ≤ N) (hl : isK l) :
    Corrections w x l (driveCost * N) := by
  unfold bill at h
  -- Two tiers in `Cost`: K vs lower. Work at unit and velocity scales.
  let unit := Cost.kr 0 1
  let vel := Cost.kr (min coarse (‖K‖ * N)) coarse
  have nonneg : 0 ≤ N := by trop [h l hl]
  have hb : At w.b x vel := split_at hw.small_b fun i hi =>
    le_min ((norm_at_le ..).trans hw.small_b) (by trop [h i hi])
  have hv : At w.v x vel := split_at hw.small_v fun i hi =>
    le_min ((norm_at_le ..).trans hw.small_v) (by trop [h i hi])

  -- Fixed small inputs.
  have one {f} (hm : Macro .narrow f) (hf : ‖f‖ ≤ 1) : At f x unit :=
    split_at hf (fun i hi => by rw [hx.short hm hi, norm_zero])
  have small {f} (hm : Macro .narrow f) (hf : ‖f‖ ≤ coarse) : At f x vel :=
    split_at hf (fun i hi => by rw [hx.short hm hi]; trop [nonneg])
  have doubleY : Macro .narrow (2 * w.Y) := by
    rw [two_mul]; exact hw.macro_Y.add hw.macro_Y
  have hd := small (doubleY.sub .one) hw.close
  have hy2 := one doubleY (by trop [hw.close])
  have hy : At w.Y x unit := by
    have g := half hy2
    rwa [two_mul, ← two_smul 𝓒 w.Y, inv_smul_smul₀ (by norm_num : (2 : 𝓒) ≠ 0)] at g
  have hi := one (doubleY.inverse hw.close') (norm_inverse_le hw.close')
  have ht := small hw.macro_Y.dt hw.small_t
  have hz := small hw.macro_Y.dz hw.small_z
  have ha := small hw.macro_Y.da hw.small_a
  have hs := one macro_speed norm_speed.le

  -- Quadratic error terms.
  have u : unit * vel ≤ vel := by cost_le [nonneg]
  have v : vel * vel ≤ vel := by cost_le [nonneg]
  have H := add_same (add_same ht ((hs.mul hz).mono u)) ((hb.mul hz).mono v)
  have hR : At w.R x vel :=
    (hi.mul (add_same H ((hv.mul ha).mono v))).mono u
  have z := hR.mul hz
  have a := hR.mul ha
  have kz : At w.kz x vel := add_same hb (z.mono v)
  have ka : At w.ka x vel := add_same ((hy2.mul hv).mono u) (a.mono v)
  have k : At w.kinetic x (vel * vel) := by
    simp only [kinetic, sq, mul_add, ← mul_assoc]
    exact add_same (half (hb.mul hb)) (add_same
      (((hy.mul hR).mono u).mul hR)
      (((hy.mul hv).mono u).mul hv))
  have F : At w.flux x (vel * vel) :=
    ((k.sub (kz.mul hb)).sub (ka.mul hv)).mono (by simp)
  have close {f : Qpkt} (hf : At f x (vel * vel)) : ‖f l x‖ ≤ driveCost * N :=
    (hf.k hl).trans (by cost_le [nonneg])
  refine ⟨?_, ?_, ?_, close F⟩
  · change ‖(w.kz - w.b) l x‖ ≤ _
    rw [Boat.kz, add_sub_cancel_left]
    exact close z
  · change ‖(w.ka - w.s) l x‖ ≤ _
    rw [Boat.ka, add_sub_cancel_left]
    exact close a
  · change ‖(w.s - w.v) l x‖ ≤ _
    rw [s, ← sub_one_mul]
    exact close (hd.mul hv)

/-- K velocity budget over the first leg. -/
private def Pre (w : Boat) (τ q : 𝓡) (N : ℝ) :=
  ∀ x, Box first τ q x → ∀ l, isK l → bill w x l ≤ N

/-- This budget implies efficient transport on K: in the momentum
equation the macro forcing is gone on K, and flux differentiated
loses K (axial) or nothing (angular). -/
private lemma transit_z (hw : w.Route) (h : Pre w τ q N) (hl : isK l) :
    Transit first τ q w.kz l (‖K‖ * N) := by
  refine ⟨hw.comp_b.add (hw.comp_R.mul hw.comp_Y.dz), ?_, ?_⟩
  · intro x hx
    have g := h x hx l hl
    unfold bill at g
    trop [g, (hw.corrections hx (h _ hx) hl).z]
  · intro x hx
    rw [hw.equation_z l x hx.dom hx.undamped, Pack.add_apply, Pack.neg_apply,
      TrigonometricField.add_apply, TrigonometricField.neg_apply,
        hx.short hw.macro_P.gz hl, neg_zero, zero_add,
      mul_left_comm driveCost]
    exact hx.dz_bound (fun _ hy => (hw.corrections hy (h _ hy) hl).flux)

private lemma transit_a (hw : w.Route) (h : Pre w τ q N) (hl : isK l) :
    Transit first τ q w.ka l N := by
  refine ⟨hw.comp_s.add (hw.comp_R.mul hw.comp_Y.da), ?_, ?_⟩
  · intro x hx
    have g := h x hx l hl
    have c := hw.corrections hx (h _ hx) hl
    unfold bill at g
    trop [g, c.a, c.v]
  · intro x hx
    rw [hw.equation_a l x hx.dom hx.undamped, Pack.add_apply, Pack.neg_apply,
      TrigonometricField.add_apply, TrigonometricField.neg_apply,
        hx.short hw.macro_P.da hl, neg_zero, zero_add]
    exact (da_price ..).trans (hw.corrections hx (h _ hx) hl).flux

/-- To high accuracy the spin comes through unchanged
(measured after dechirping). -/
private lemma carried (hw : w.Route) (h : Pre w τ q N) (hl : isK l)
    (hx : Box first τ q x) :
    ‖ping w.s l x - ping w.s l (setZ x edge)‖ ≤ loss * N := by
  let a := setZ x first.lo
  have ha : Box first τ q a := hx.setZ first.lo_mem
  have e : driveCost * N ≤ loss * N := by trop [(hw.transit_a h hl).bound hx]
  have c {y} (hy : Box first τ q y) : ‖ping w.ka l y - ping w.s l y‖ ≤ loss * N := by
    rw [norm_ping_sub]
    exact (hw.corrections hy (h _ hy) hl).a.trans e
  exact um_trans (um_symm (c hx)) (um_trans ((hw.transit_a h hl).cross hx) (c ha))

variable {M : ℝ}

/-- The velocity budget improves (bootstrap step). -/
private theorem step (hw : w.Route) (hf : Fed w.s τ q M) (h : Pre w τ q N) :
    Pre w τ q (max M (loss * N)) := by
  intro x hx l hl
  let N' := max M (loss * N)
  have nb : 0 ≤ N := (le_max_of_le_right (norm_nonneg _)).trans (h x hx l hl)
  have small : driveCost * N ≤ N' := by unfold N'; trop [hf.nonneg, nb]
  -- On K,
  -- * resonance: angular momentum essentially known from input;
  -- * otherwise: canonical momenta small by nonresonance.
  have ha {y} (hy : Box first τ q y) : ‖w.ka l y‖ ≤ N' := by
    by_cases hn : Near q l
    · have s0 : ‖ping w.s l (setZ y edge)‖ ≤ M := by
        rw [norm_ping]
        exact hf.root (hy.setZ first.lo_mem) (z_setZ ..) hl hn
      have s : ‖w.s l y‖ ≤ N' := by
        rw [← norm_ping]
        unfold N'
        trop [s0, hw.carried h hl hy, nb]
      trop [s, (hw.corrections hy (h _ hy) hl).a.trans small]
    exact le_max_of_le_right ((hw.transit_a h hl).off hn hy)
  -- Closedness! Indeed, on resonance we may recover axial from angular,
  -- because angle derivative there is invertible.
  have hz : ‖w.kz l x‖ ≤ ‖K‖ * N' := by
    by_cases hn : Near q l
    · have g := hx.dz_bound (fun _ hy => ha hy)
      rw [hw.closed l x hx.dom hx.undamped, da_apply, TrigonometricField.smul_apply,
        smul_eq_mul, norm_mul, norm_im_eq ((hf.spin hn).mp hl), one_mul] at g
      exact g
    unfold N'
    trop [(hw.transit_z h hl).off hn hx, hf.nonneg, nb]
  have c := hw.corrections hx (h _ hx) hl
  change max _ _ ≤ N'
  trop [ha hx, hz, c.z.trans small, c.a.trans small, c.v.trans small]

private theorem bootstrap (hw : w.Route) (hf : Fed w.s τ q M) :
    Pre w τ q M := by
  have test : AbsorptionTest (Pre w τ q) :=
    .all fun _ => .all fun _ => .all fun _ => .all fun _ => .bound _
  refine test.absorb_max hf.nonneg (show loss < 1 by trop) ⟨coarse, ?_⟩ (fun _ _ => hw.step hf)
  intro y _ i _
  have b : ‖w.b i y‖ ≤ coarse :=
    (norm_at_le ..).trans hw.small_b
  have v : ‖w.v i y‖ ≤ coarse :=
    (norm_at_le ..).trans hw.small_v
  unfold bill
  trop [b, v, hf.nonneg]

private theorem mid_box (hx : Box last τ q x) (hz : z x = mid) :
    Box first τ q x :=
  ⟨hx.dom, hz.symm ▸ first.hi_mem, hx.time, hx.band⟩

/-- At mid we have the K budget, and the other spin coefficients vanish
(closedness gave zero angular mean, and only resonant labels are supported).
This starts the second leg. -/
theorem post_transit (hw : w.Route) (hf : Fed w.s τ q M) :
    Transit last τ q w.s l M := by
  refine hw.post_cross hf.nonneg ?_
  intro x hx hz i
  by_cases hz' : w.s i x = 0
  · rw [hz', norm_zero]; exact hf.nonneg
  have hm : m i ≠ 0 := fun g => hz' (hw.mean_mid hx hz g)
  have hi := (hf.spin (hx.resonant hw.comp_s hz')).mpr hm
  have hx' := mid_box hx hz
  have p := hw.bootstrap hf _ hx'
  have g := p _ hi
  unfold bill at g
  trop [g, (hw.corrections hx' p hi).v]

/-- Persistence of K-label spin through the two legs. -/
theorem persists (hw : w.Route) (hf : Fed w.s τ q M)
    (hx : Box last τ q x) (hl : isK l) :
    ‖ping w.s l x - ping w.s l (setZ x edge)‖ ≤ loss * M := by
  have h1 := (hw.post_transit (l := l) hf).cross hx
  have h2 := hw.carried (hw.bootstrap hf) hl
    (mid_box (hx.setZ last.lo_mem) (z_setZ ..))
  rw [setZ_setZ] at h2
  exact um_trans h1 h2

/-- The angular mean may reappear along the second leg
(because of drift), but it stays small. -/
theorem small_mean (hw : w.Route) (hf : Fed w.s τ q M)
    (hx : Box last τ q x) (hl : m l = 0) :
    ‖ping w.s l x‖ ≤ loss * M := by
  have h := (hw.post_transit (l := l) hf).cross hx
  have e : ping w.s l (setZ x last.lo) = 0 := by
    rw [ping_eq, hw.mean_mid (hx.setZ last.lo_mem) (z_setZ ..) hl, mul_zero]
  rwa [e, sub_zero] at h

/-- Non-spinning band. Only the post leg is needed here. -/
theorem no_spin (hw : w.Route) (h : ∀ l, Near q l → m l = 0)
    (hx : Box last τ q x) (l : Label) :
    w.s l x = 0 := by
  refine norm_le_zero_iff.mp ((hw.post_cross le_rfl ?_).bound hx)
  intro y hy hz i
  rw [norm_le_zero_iff]
  by_contra ne
  exact ne (hw.mean_mid hy hz (h i (hy.resonant hw.comp_s ne)))

end Route
end Boat
end

/-!
## Reception of the spin signal

Combine the two-leg transport with the signal at the earlier
section. The required resonance separation follows from speed
band selection; in the spinning case the resonant labels are
harmonics of a primitive label.
-/

section

open Label Packet Compact Set

variable {q : 𝓡} {l : Label}

variable [Capacity]

/-- On the core bank's occupied speeds all resonant labels are axisymmetric. -/
lemma no_core [KPop] [KBands] [DPop] [DPopBounds]
    (hq : ‖q‖ = 1) (ha : n0 .core q ≠ 0) (l) (hn : Near q l) : m l = 0 := by
  have : ∃ i, ¬low i ∧ Near q i ∧ m i = 0 := by
    by_cases h : popK .core q = 0
    · rw [n0, h, zero_add] at ha
      refine ⟨plate, isD_plate.not_low, ?_, m_plate⟩
      rw [Near, ω_plate, k_plate, mul_comm 2, ← mul_sub]
      trop [DPopBounds.short q ha]
    · obtain ⟨j, hj⟩ := KBands.core h
      exact ⟨_, (trios.active_aux j).isK.not_low,
        near_of hq (hj.trans_lt (by trop)), trios.m_aux j⟩
  obtain ⟨i, hi, hni, hmi⟩ := this
  have ok : (Label.pitch i).Valid q := .inl ⟨i, hi, hni, rfl⟩
  simpa [Label.pitch, hmi] using (ok.fits hq hn).angle.symm

/-- For a speed occupied by the spin bank's background population
we can set up a station: we're in one of the designed resonances. -/
lemma station [KPop] [KBands] [DPop] {t} (ht : t ∈ timeTile.dom) (hq : q ∈ qBand.dom)
    (ha : n0 .spin q ≠ 0) : ∃ p : Station, p.t = t ∧ p.q = q := by
  obtain ⟨i, hi, h⟩ := KBands.spin ha
  exact ⟨⟨i, t, q, hi, ht, hq, _, h.trans (by norm_num), by simp [detune]⟩, rfl, rfl⟩

namespace Station

variable (p : Station)

/-- Only integer multiples of our primary label can also resonate. -/
lemma multiple (hl : l ≠ 0) (hn : Near p.q l) : ∃ a : ℤ, a ≠ 0 ∧ l = a • p.L := by
  have ok : (Label.pitch p.L).Valid p.q := .inl ⟨_, p.label.not_low, p.near, rfl⟩
  have hi := ((ok.fit_or_zero p.qnorm hn).resolve_left hl).2.1
  obtain ⟨a, b, ha, _, eq⟩ := proportional hi p.label.not_low hn p.near
  have e := congrArg Label.charge eq
  rw [map_zsmul, map_zsmul, p.charge, smul_eq_mul, smul_eq_mul, mul_one] at e
  have r : l = Label.charge l • p.L :=
    zsmul_right_injective ha (by dsimp only; rw [smul_smul, e]; exact eq)
  exact ⟨_, fun h => hl (r.trans (by rw [h, zero_smul])), r⟩

lemma spins (hn : Near p.q l) : isK l ↔ m l ≠ 0 := by
  obtain rfl | hl := eq_or_ne l 0
  · simp
  obtain ⟨a, ha, rfl⟩ := p.multiple hl hn
  rw [map_zsmul, smul_eq_mul]
  exact iff_of_true (p.high_k ha) (mul_ne_zero ha p.mode)

lemma close {v} (hv : v ∈ qBand.dom) (h : ‖v - p.q‖ ≤ ‖B‖⁻¹) :
    ‖detune p.i v - p.u‖ ≤ ‖K‖ / ‖B‖ := by
  have hn := norm_of_mem_qBand hv
  have vn : v ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero)
  rw [show detune p.i v - p.u = -(v - p.q) * ω p.L / (v * p.q) by
    unfold Station.u detune Station.L
    field_simp [p.qne]
    ring]
  trop [h, norm_ω_le p.L, hn, p.qnorm]

/-- A station can shift to nearby speed (stays in wing), and change time freely. -/
def shift {t' v} (ht : t' ∈ timeTile.dom) (hv : v ∈ qBand.dom) (h : ‖v - p.q‖ ≤ ‖B‖⁻¹) :
    Station :=
  ⟨p.i, t', v, p.spin, ht, hv, p.wing.of_small ((p.close hv h).trans_lt (by trop))⟩

variable [Dispersion.Data]

/-- Signal scale survives those shifts if staying on the same slow-time step. -/
lemma same {t' v} (ht : t' ∈ timeTile.dom) (hv : v ∈ qBand.dom) (h : ‖v - p.q‖ ≤ ‖B‖⁻¹)
    (ht' : ‖t' - p.t‖ < ‖sig‖⁻¹) :
    (p.shift ht hv h).level = p.level := by
  have e : max 1 ‖X * detune p.i v‖ = max 1 ‖X * p.u‖ := by trop [p.close hv h]
  change size t' (detune p.i v) = size p.t p.u
  unfold size ResonanceTuning.amp Dispersion.decay
  rw [e, norm_mul, norm_mul ResonanceTuning.As, Time.alphaStep_norm_eq (ht'.trans (by trop))]

end Station

variable {w : Boat}

omit [Capacity] in
lemma Boat.Route.dechirp_star (hw : w.Route) (l t z y q) :
    dechirp w.s (-l) t z y q = star (dechirp w.s l t z y q) := by
  have h := Pack.star_apply w.s (-l)
  rw [hw.real, neg_neg] at h
  unfold dechirp Frozen.dechirp
  rw [h, TrigonometricField.star_apply, star_mul', star_wave, map_neg]
  ring_nf

variable [Dispersion.Data] {g : Signal}

namespace Boat.Route

variable (p : Station)

/-- The cut signal is tiny on higher harmonics of that label.
Follows by reality and the core theorem. -/
private lemma high_root (hw : w.Route) (hg : Sound g w.s)
    (hl : l ≠ 0) (hn : Near p.q l) (h : l ≠ p.L) (h' : l ≠ -p.L)
    {y} (hy : y ∈ yBand.dom) :
    ‖dechirp w.s l p.t edge y p.q‖ ≤ dechirpError * p.level := by
  have signal := hg p
  obtain ⟨a, ha, rfl⟩ := p.multiple hl hn
  have h1 : a ≠ 1 := by rintro rfl; exact h (by simp)
  have h2 : a ≠ -1 := by rintro rfl; exact h' (by simp)
  rcases le_total 0 a with h | h
  · exact signal.high a (by omega) y hy
  · rw [show a • p.L = -(-a • p.L) by rw [neg_smul, neg_neg],
      hw.dechirp_star, norm_star]
    exact signal.high (-a) (by omega) y hy

variable [Dispersion.Law]

/-- The level thus controls all nonzero resonant labels at the cut. -/
private lemma root_bound (hw : w.Route) (hg : Sound g w.s)
    (hl : l ≠ 0) (hn : Near p.q l) {y} (hy : y ∈ yBand.dom) :
    ‖dechirp w.s l p.t edge y p.q‖ ≤ p.level := by
  have hL : ‖dechirp w.s p.L p.t edge y p.q‖ ≤ p.level := by
    trop [(hg p).base y hy,
      (((hg p).clear).top_jet (Dispersion.Law.shape p.spin)).norm,
      norm_im_le p.L, p.qnorm]
  obtain rfl | h := eq_or_ne l p.L
  · exact hL
  obtain rfl | h' := eq_or_ne l (-p.L)
  · rwa [hw.dechirp_star, norm_star]
  trop [hw.high_root p hg hl hn h h' hy, p.floor]

open HarmonicTransfer.Frame

/-- So we have just the right input for propagation through the two legs.
In particular signal *scale* is constant throughout the box. -/
lemma fed (hw : w.Route) (hg : Sound g w.s) :
    Fed w.s p.t p.q p.level := by
  refine ⟨p.floor, p.spins, ?_⟩
  intro x l hx hz hl hn
  rw [← norm_ping, ping, hz]
  have ht : t x ∈ timeTile.dom := hx.dom.1.1.1
  have h := hx.band.le.trans (show speedRadius ≤ ‖B‖⁻¹ by trop)
  exact (hw.root_bound (p.shift ht hx.dom.2 h) hg hl.ne_zero (hn.change hx.band)
    hx.dom.1.2).trans_eq (p.same ht hx.dom.2 h hx.time)

/-- The unchirped exit coefficients give the earlier-cut fundamental (and its
conjugate), up to error smaller than even the depth effect we want to see. -/
theorem heard (hw : w.Route) (hg : Sound g w.s)
    {y} (hy : y ∈ yBand.dom) :
    ‖dechirp w.s p.L p.t endZ y p.q - dechirp w.s p.L p.t edge y p.q‖ ≤ dechirpError * p.level ∧
    ∀ l, l ≠ p.L → l ≠ -p.L → ‖dechirp w.s l p.t endZ y p.q‖ ≤ dechirpError * p.level := by
  have hx : Box last p.t p.q (((p.t, endZ), y), p.q) :=
    ⟨⟨⟨⟨p.ht, trivial⟩, hy⟩, p.hq⟩, last.hi_mem,
      show ‖p.t - p.t‖ < _ from by rw [sub_self]; trop,
      show ‖p.q - p.q‖ < _ from by rw [sub_self]; trop⟩
  have hf := hw.fed p hg
  have cross {l} (hl : isK l) :
      ‖dechirp w.s l p.t endZ y p.q - dechirp w.s l p.t edge y p.q‖ ≤ loss * p.level := by
    have h := hw.persists hf hx hl
    rw [setZ_prod, setZ_prod, setZ_base] at h
    exact h
  have cheap : loss * p.level ≤ dechirpError * p.level := by trop [p.floor]
  refine ⟨(cross p.label).trans cheap, fun l h h' => ?_⟩
  by_cases hm : m l = 0
  · exact (hw.small_mean hf hx hm).trans cheap
  by_cases hz : w.s l (((p.t, endZ), y), p.q) = 0
  · rw [dechirp, Frozen.dechirp, hz, mul_zero]
    trop [p.floor]
  have hn := hx.resonant hw.comp_s hz
  have hl := (p.spins hn).mpr hm
  trop [cross hl, cheap, p.floor, hw.high_root p hg hl.ne_zero hn h h' hy]

end Boat.Route

open BroadInversion.Ray

namespace Station

variable (p : Station)

/-- Function on the phase exit, after fixing speed and time. -/
abbrev face (s : Qpkt) (φ y : 𝓡) := exit s (((p.t, y), p.q), φ)

def readout (φ : 𝓡) (a : 𝓒) := 2 * cre (wave φ * (p.gain * a))

omit [Scale] [Capacity] [Dispersion.Data] in
private lemma n_single {i : Label} {a b} (hi : idx i = Finsupp.single a b)
    (hb : b ≠ 0) : n i = b := by
  classical
  have h : ∃ k, idx i k ≠ 0 := ⟨a, by simpa [hi]⟩
  rw [Label.n, dite_eq_left h]
  have g := Nat.find_spec h
  generalize Nat.find h = k at g ⊢
  rw [hi, Finsupp.single_apply] at g ⊢
  split <;> simp_all

end Station

omit [Capacity] [Dispersion.Data] in
/-- Reconstructing a real signal from a conjugate pair plus small terms. -/
private lemma pair_sum {f : Label → 𝓒} {z l j A}
    (hs : HasSum f z) (hd : l ≠ j) (h : f j = star (f l))
    (hA : 0 ≤ A) (ht : ∀ i, i ≠ l → i ≠ j → ‖f i‖ ≤ A) :
    ‖cre z - 2 * cre (f l)‖ ≤ A := by
  classical
  have g : ‖z - (f l + f j)‖ ≤ A := by
    rw [← (hs.sub ((hasSum_ite_eq l (f l)).add (hasSum_ite_eq j (f j)))).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun i => ?_)
    obtain rfl | hne := eq_or_ne i l
    · simpa [hd]
    obtain rfl | hne' := eq_or_ne i j
    · simpa [hne]
    simpa [hne, hne'] using ht i hne hne'
  simpa [h, two_mul] using (norm_cre_le _).trans g

omit [Capacity] [Dispersion.Data] in
private lemma cre_err (φ) {a b : 𝓒} {M} (h : ‖a - b‖ ≤ M) :
    ‖2 * cre (wave φ * a) - 2 * cre (wave φ * b)‖ ≤ M := by
  rw [← mul_sub, ← map_sub, ← mul_sub]
  trop [h, norm_cre_le (wave φ * (a - b)), norm_wave φ]

namespace Boat.Route

variable [Dispersion.Law] (p : Station)

/-- On freeing the exit phase: just the sinusoid of the cut's
fundamental, up to error below the depth effect. -/
private lemma fundamental (hw : w.Route) (hg : Sound g w.s)
    {y} (hy : y ∈ yBand.dom) (φ) :
    ‖p.face w.s φ y - 2 * cre (wave φ * dechirp w.s p.L p.t edge y p.q)‖ ≤
      dechirpError * p.level := by
  let x := (((p.t, endZ), y), p.q)
  have hx : x ∈ qSlab.dom := ⟨⟨⟨p.ht, trivial⟩, hy⟩, p.hq⟩
  let f := fun l => wave (n l * φ) * dechirp w.s l p.t endZ y p.q
  have hs : HasSum f (lift w.s (x, φ)) := by
    refine (hasSum_lift_apply w.s (x := (x, φ)) ⟨hx, trivial⟩).congr_fun (fun l => ?_)
    change _ = wave (n l * φ) * (chirp l x * w.s l x)
    rw [chirp_apply l hx (show ‖endZ‖ ≤ ‖emissionTimescale‖ by trop)]
    rw [show -phase l (Frame.t x) (Frame.z x) x.2 = ω l * p.t + -(ω l / p.q) * endZ by
      change -(ω l * (endZ / p.q - p.t)) = _
      ring]
    rfl
  have ix : idx p.L = Finsupp.single (trios.index p.i) 1 := rfl
  have n1 := Station.n_single ix one_ne_zero
  have n2 : n (-p.L) = -1 := by simp [n1]
  have e : f p.L = wave φ * dechirp w.s p.L p.t endZ y p.q := by simp [f, n1]
  obtain ⟨base, high⟩ := hw.heard p hg hy
  refine um_via (2 * cre (f p.L)) ?_ (by rw [e]; exact cre_err φ base)
  refine pair_sum (j := -p.L) hs ?_ ?_ (by trop [p.floor]) ?_
  · intro h; rw [← h, n1] at n2; absurd n2; decide
  · simp [f, n1, n2, hw.dechirp_star, star_mul', star_wave]
  · intro i hi hj
    simpa [f] using high i hi hj

end Boat.Route

/-- At exit, on freeing the phase, the signal estimates (for leading profile
and change with depth) still hold, now modulated and on the full field. -/
structure Radio (s : Qpkt) (g : Signal) : Prop where
  clear (p : Station) : g.Clear p.i p.t p.u
  base (p : Station) (φ) {y} (hy : y ∈ yBand.dom) :
    ‖p.face s φ y - p.readout φ (g.top p.i p.t p.u)‖ ≤ tolerance * p.level
  depth (p : Station) (φ) {y} (hy : y ∈ yBand.dom) :
    ‖p.face s φ y - p.face s φ 0 -
      p.readout φ (bend * y * g.kick p.i p.t p.u)‖ ≤ dechirpError * p.level

variable [Dispersion.Law]

theorem Boat.Route.radio (hw : w.Route)
    (hg : Sound g w.s) : Radio w.s g := by
  refine ⟨fun p => (hg p).clear, ?_, ?_⟩
  · intro p φ y hy
    have ha := hg p
    have low : dechirpError * p.level ≤ tolerance * p.level := by trop [p.floor]
    exact um_trans ((hw.fundamental p hg hy φ).trans low) (cre_err φ (ha.base y hy))
  · intro p φ y hy
    have ha := hg p
    have d := cre_err φ (ha.depth y hy)
    rw [mul_sub, map_sub, mul_sub] at d
    refine um_trans ?_ d
    rw [sub_sub_sub_comm]
    exact um_sub (hw.fundamental p hg hy φ) (hw.fundamental p hg zero_mem_yBand φ)

end

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes
