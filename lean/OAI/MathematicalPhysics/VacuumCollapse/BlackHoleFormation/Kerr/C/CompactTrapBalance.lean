module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactCurrent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactTrapMixed
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlowProbe
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDivOps

/-!
# Closing the exterior balances by uncertainty

Taper the mixed balance near trapping; this gives non-concentration at trapping.
Use the bracket identity there in the divergence of the time current: after
integration by parts, the error only requires the mixed budgets, not full top
bulk. The time error thus cannot contribute at trapping, and away from trapping
it can be handled directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter
open Jet

open SmoothBranching
namespace Scene

/-!
## Integration and passage to a slow taper

First we compute with a fixed taper width (or no taper), using the previous
deformation argument. This gives an approximate identity about the
untapered current and production: the taper now appears simply as
scalar multipliers of those fields.

The internal residual is infinitesimal for fixed width. Hence it
remains infinitesimal for an infinitesimal sufficiently slowly
shrinking width, by spill. Only at this stage would growing derivatives
of the taper become problematic, but they are no longer used.
-/

section

/-! ### Tapered quantities -/

/-- After dropping lower order corrections from the taper. -/
def taperedRaw (s : Scene) (δ : Hy ℝ) : Jet s.d.zone (V 4) :=
  s.chi δ • s.Jxy

variable {s : Scene} {t : s.d.Time} {w : Jet s.d.zone ℝ}

lemma Ready.taper (r : s.Ready t) (d : ℝ) :
    s.Law t (s.taperedRaw d) (s.taperedGain d) := by
  refine r.law (s.tapered d) ?_ (r.bulk.mono ?_)
  · intro p h he
    obtain ⟨_,_,hp⟩ := h.pair he
    exact hp.tapered_gap d
  · intro p h he
    obtain ⟨_,_,hp⟩ := h.pair he
    exact hp.tapered_div h d

public theorem Ready.mixedLaw (r : s.Ready t) :
    s.Law t s.Jxy s.gain := by
  have c : s.chi 0 = 1 := Jet.ext fun x => by
    change soft (_ / (0 : ℝ)) = 1
    simp [soft]
  have e : s.eta 0 = 1 := Jet.ext fun x => by
    change s.chi 0 x ^ 3 = (1 : ℝ)
    rw [c]
    exact one_pow _
  simpa only [gain, taperedRaw, taperedGain, c, e, one_mul, one_smul] using r.taper 0

private lemma spill_one (f : Hy ℝ → Hy ℝ)
    (internal : ∀ [UIdx] (δ : Hy ℝ) (d : ℝ), δ = d → f δ = f d)
    (h : ∀ d : ℝ, f d ≺₀ 1) :
    ∀ᶠ (δ : Hy ℝ) in Slow, f δ ≺₀ 1 := by
  have hf := Slow.spill (p := fun d => |f d| ≤ d * |(1 : ℝ)|)
    (eventually_mem_nhdsWithin.mono fun d hd => h d hd)
  filter_upwards [hf, Slow.tiny] with δ hδ ht
  intro e he
  filter_upwards [hδ, ht.little he] with i hδ he
  rw [internal δ δ rfl]
  rw [abs_one, mul_one] at hδ he ⊢
  exact hδ.trans ((le_abs_self _).trans he)

lemma Ready.spill_residual (r : s.Ready t) (hw : s.Cut w) :
    ∀ᶠ (δ : Hy ℝ) in Slow,
      residual t w (s.taperedRaw δ) (s.taperedGain δ) ≺₀ 1 := by
  refine spill_one (fun δ => residual t w (s.taperedRaw δ) (s.taperedGain δ)) ?_
    (fun d => r.taper d w hw)
  rintro i δ _ rfl
  rfl

end

/-!
## Nonconcentration at trapping and local balance

In the integral identity with slow taper, all boundary terms vanish
as the tapered Y vanishes uniformly in the limit (and slices have
nondegenerate bounds). The localization error vanishes since away
from the trapping radius even the taper goes to zero. This makes
the asymptotically nonnegative localized production negligible.
Where the taper is appreciable, both mixed slots vanish at leading
order.

This yields `Ready.noAtom`, used to initiate the
uncertainty argument for the time current.
-/

/-! ### A fixed localization -/

structure Band (s : Scene) (w : Jet s.d.zone ℝ) : Prop extends s.Cut w where
  one (p : Probe s.d.zone) :
    p.rad = 1/3 → Ev (w p.x = 1 ∧ w.jac p.x = 0)

lemma radial_const {d : Drum} (p : Probe d.zone) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) {c : ℝ} (h : f =ᶠ[𝓝 p.rad] fun _ => c) :
    Ev (d.radial f hf p.x = c ∧ (d.radial f hf).jac p.x = 0) := by
  filter_upwards [p.near_rad.ev h, p.near_rad.ev h.deriv] with i hi hd
  rw [deriv_const'] at hd
  refine ⟨hi, ContinuousLinearMap.ext fun v => ?_⟩
  change D (Jet.const _ v) (d.radial f hf) p.x = 0
  rw [Drum.D_radial, hd, zero_mul]

lemma exists_band (s : Scene) : ∃ w, s.Band w := by
  have hx : Set.Ioo (0:ℝ) (1/2) ∈ 𝓝 (1/3) := Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨f,hf,hs,h⟩ := exists_radial_cutoff hx
  refine ⟨s.d.radial f hf, ⟨?_, ?_⟩, ?_⟩
  · intro p
    refine Cap.step (lead_one.mpr (p.near_radial f hf)).bound fun i => cap_zero_iff.mpr ?_
    exact (lead_one.mpr (p.near_P_radial f hf i)).bound
  · intro p hp
    exact radial_const p f hf (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs p.rad) hp))
  · intro p hp
    exact radial_const p f hf (hp.symm ▸ h)

/-! ### Where the taper survives -/

variable {s : Scene} {t : s.d.Time} {p : Probe s.d.zone}
  {δ : Hy ℝ} {c : ℝ} {x y : Tensor s.m} {w : Jet s.d.zone ℝ}

lemma exists_chi (s : Scene) (p : Probe s.d.zone) (δ : Hy ℝ) :
    ∃ c, Lead (s.chi δ p.x) 1 c ∧ 0 ≤ c := by
  have hn : Ev (0 ≤ s.chi δ p.x) := .of_forall (soft_pos _).le
  obtain ⟨c,hc⟩ := Lead.exists_real (.of_forall one_pos)
    (Bound.of_le hn (.of_forall (soft_le_one _)))
  exact ⟨c,hc,hc.nonneg hn⟩

lemma chi_pos (hp : Ev (0 < δ)) (hf : s.f p.x ≲ δ)
    (hc : Lead (s.chi δ p.x) 1 c) : 0 < c := by
  obtain ⟨u,hu⟩ := Lead.exists_real hp hf
  have hd : Lead (s.f p.x / δ) 1 u := by
    simp only [div_eq_inv_mul]
    exact lead_one.mpr hu.near
  rw [hc.unique (hd.map soft_smooth.continuous.continuousAt)]
  exact soft_pos u

lemma chi_decay (s : Scene) (p : Probe s.d.zone) (hp : Ev (0 < δ)) :
    s.chi δ p.x * s.f p.x ≲ δ := by
  apply Bound.of_abs_le
  filter_upwards [hp] with i hi
  rw [← div_le_one (abs_pos.mpr hi.ne'), ← abs_div, mul_div_assoc]
  exact soft_decay _

lemma PairLead.taper_root (h : s.PairLead p x y)
    (hp : Ev (0 < δ)) (ht : δ ≺₀ 1) (hc : Lead (s.chi δ p.x) 1 c) (ha : c ≠ 0) :
    p.rad = 1/3 ∧ Geo.Yi 0 p.pole = 0 := by
  have h0 := (hc.mul1 h.f_lead).eq_zero_real ((s.chi_decay p hp).trans_little ht)
  have hf := (mul_eq_zero.mp h0).resolve_left ha
  exact ⟨p.x_pole ▸ (h.outside h.ext).f_trap.mp hf,
    by rw [Geo.Yi_zero, hf, zero_smul]⟩

lemma Slice.raw_tiny (hs : s.Slice p) (he : p.rad < 1/2)
    (hp : Ev (0 < δ)) (ht : δ ≺₀ 1) :
    ‖s.taperedRaw δ p.x‖ ≺₀ p.A ^ 2 := by
  obtain ⟨x,y,h⟩ := hs.pair he
  obtain ⟨c,hc,-⟩ := s.exists_chi p δ
  have hl := h.chi_J hc
  by_cases ha : c = 0
  · rw [ha, zero_smul] at hl
    exact hl.little
  obtain ⟨u,hu⟩ := Lead.exists p.pos hs.full
  have e := h.slotY.unique ((h.y_lead.clm evalSlot).ap1 hu)
  rw [(h.taper_root hp ht hc ha).2, map_zero, zero_apply] at e
  rw [e, fluxCoeff_zero, smul_zero] at hl
  exact hl.little

/-! ### Coercivity -/

lemma Start.body_coercive (hi : s.Start p) (he : p.rad < 1/2)
    (hw : s.Band w) (hp : Ev (0 < δ)) (ht : δ ≺₀ 1) :
    let B := body w (s.taperedRaw δ) (s.taperedGain δ)
    Lower (B p.x) (p.A ^ 2) ∧
    (B p.x ≺₀ p.A ^ 2 → s.f p.x ≲ δ → s.Mixed p true) := by
  intro B
  obtain ⟨_,_,h⟩ := hi.pair he
  obtain ⟨c,hc,hn⟩ := s.exists_chi p δ
  have hg : Lead (s.taperedGain δ p.x) (p.A ^ 2) _ :=
    (hc.mul1 h.heat_y).add ((eta_lead hc).mul1 h.heat_x)
  rcases hn.eq_or_lt with rfl|hpos
  · rw [zero_pow (by decide), zero_mul, zero_mul, add_zero] at hg
    have hr := h.chi_J hc
    rw [zero_smul] at hr
    exact ⟨Lower.of_little (hw.body_tiny hr.little hg.little_real),
      fun _ hf => False.elim (lt_irrefl _ (chi_pos hp hf hc))⟩

  have heq : Ev (s.taperedGain δ p.x = B p.x) := by
    have he := (h.taper_root hp ht hc hpos.ne').1
    filter_upwards [hw.one p he] with i hi
    unfold B
    rw [run_body, hi.1, hi.2, zero_apply, one_mul, zero_add]
  have coe := h.coercive hc (eta_lead hc) hpos (pow_pos hpos _)
  exact ⟨coe.1.congr heq, fun hz _ => coe.2 ((Bound.of_ev_eq heq).trans_little hz)⟩

public theorem Ready.noAtom (r : s.Ready t) : s.NoAtom t := by
  unfold NoAtom
  obtain ⟨w,hw⟩ := s.exists_band
  filter_upwards [Slow.pos, Slow.tiny, r.spill_residual hw.toCut] with δ hp hδ hr
  have ht := hδ.little
  let J := s.taperedRaw δ
  let B := body w J (s.taperedGain δ)
  have hb : t.bulk.total B ≺₀ 1 := by
    have h0 := hw.total_face (0 : s.d.Time).slice (J := J)
      (r.init.mono fun _ h he => h.1.raw_tiny he hp ht)
    have h1 := hw.total_face t.slice (J := J)
      (r.last.mono fun _ h he => h.raw_tiny he hp ht)
    change t.bulk.total B - t.slice.total (face w J) +
      (0 : s.d.Time).slice.total (face w J) ≺₀ 1 at hr
    simpa only [add_sub_cancel_right, sub_add_cancel] using (hr.sub h0).add h1

  have hl : ∀ᶠ p in t.bulk.probes, Lower (B p.x) (p.A ^ 2) := by
    filter_upwards [Test.compact_iff.mp r.bulk] with p hi
    by_cases he : p.rad ∈ Set.Ioo 0 (1/2)
    · exact ((hi he.1).body_coercive he.2 hw hp ht).1
    · exact Lower.of_little (hw.body_zero _ _ he)
  have hz := t.bulk.vanish_one B hl (Lower.of_little ((neg_same _).1.trans_little hb))
  filter_upwards [r.bulk, hz.filter_mono t.bulk.compact_le] with p hi hz he
  exact (hi.body_coercive he hw hp ht).2 hz

end Scene

/-!
## Estimates for cutting off to a slowly shrinking neighborhood
-/

section Cut

variable {d : Drum}
variable {f : Jet d.zone ℝ} {p : Probe d.zone} {δ : Hy ℝ}

private lemma hood_mul {a b q : Hy ℝ} (hδ : Ev (0 < δ))
    (ha : δ ≲ f p.x → a ≺₀ q) (hb : f p.x ≲ δ → b ≺₀ q) :
    (1 - f.hood δ p.x) * a + f.hood δ p.x * b ≺₀ q := by
  apply Little.add
  · by_cases h : δ ≲ f p.x
    · have hc : 1 - f.hood δ p.x ≲ 1 := .sub .rfl (f.hood_bound ..)
      simpa only [one_mul] using hc.mul_little (ha h)
    refine (Bound.of_ev_eq ?_).trans_little Little.zero
    exact (f.hood_one h).1.mono fun he => by rw [he, sub_self, zero_mul]
  · by_cases h : f p.x ≲ δ
    · simpa only [one_mul] using (f.hood_bound δ p.x).mul_little (hb h)
    refine (Bound.of_ev_eq ?_).trans_little Little.zero
    exact (f.hood_zero hδ h).1.mono fun he => by rw [he, zero_mul]

private lemma hood_deriv {P : Jet d.zone (V 4)} {q : Hy ℝ} (hδ : Ev (0 < δ))
    (h : Jet.D P f p.x ≺₀ δ * q) :
    Jet.D P (f.hood δ) p.x ≺₀ q := by
  have h' : δ⁻¹ * Jet.D P f p.x ≺₀ q := by
    refine (Bound.mul_little .rfl h).trans_bound (.of_ev_eq ?_)
    exact hδ.mono fun hp => inv_mul_cancel_left₀ hp.ne' _
  exact (f.D_hood_bound ..).trans_little h'

private lemma spill {μ : Test d.zone} (f g : ∀ [UIdx], d.zone.Loc → ℝ)
    (h : ∀ᶠ p in μ.compact, p.rad < 1/2 → 1 ≲ f p.x → g p.x ≺₀ p.A ^ 2) :
    ∀ᶠ (δ : Hy ℝ) in Slow, ∀ᶠ p in μ.compact, p.rad < 1/2 →
      δ ≲ f p.x → g p.x ≺₀ δ * p.A ^ 2 := by
  have H := Slow.spill_probe (μ := μ) (fun δ y A => δ ≤ x y.val → δ ≤ 1/2 - x y.val →
    Slow.test 1 δ (f y) (g y) (A^2)) (by
      refine eventually_mem_nhdsWithin.mono fun r hr =>
        (Test.compact_iff.mp h).mono fun p hp =>
          ev_imp.mpr fun hlo => ev_imp.mpr fun hhi => Slow.test_std 1 hr (hp ?_ ?_)
      · exact hr.trans_le ((Near.const r).le p.near_rad hlo)
      · exact sub_pos.mp (hr.trans_le ((Near.const r).le ((Near.const _).sub p.near_rad) hhi)))
  filter_upwards [H, Slow.pos, Slow.tiny] with δ spill hs ht
  rw [Test.compact_iff]
  filter_upwards [spill] with p shp hr he hf
  have hδ : Near (𝓝 0) δ := lead_one.mp (Lead.of_little_real (.of_forall one_pos) ht.little)
  have l := (hδ.ev_lt p.near_rad hr).mono fun h => h.le
  have u := (hδ.ev_lt ((Near.const _).sub p.near_rad) (sub_pos.mpr he)).mono fun h => h.le
  simpa only [pow_one] using Slow.test_soft hs ht (ev_imp.mp (ev_imp.mp shp l) u)
    (by simpa only [pow_one])

end Cut

/-!
## An error current for a bracket pairing

The pairing of a regular error with the [X,Y] derivative would be expensive
in the absence of direct control of that derivative. Replace it by a
divergence plus terms involving only the X and Y derivatives.
-/

namespace Uncertainty

variable {z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def primitive (R : Jet z (E →L[ℝ] ℝ)) (X Y : Jet z (V 4)) (u : Jet z E) :
    Jet z (V 4) :=
  R.ap (D Y u) • X - R.ap (D X u) • Y

variable {R : Jet z (E →L[ℝ] ℝ)} {X Y : Jet z (V 4)} {u : Jet z E}
variable {q : ∀ [UIdx], z.Loc} {a : Hy ℝ}

lemma tiny (hx : ‖X q‖ ≲ 1) (hy : ‖Y q‖ ≲ 1) (hr : ‖R q‖ ≺₀ a)
    (hu : ‖D X u q‖ ≲ a) (hv : ‖D Y u q‖ ≲ a) :
    ‖primitive R X Y u q‖ ≺₀ a^2 := by
  have aux {x : Hy (V 4)} {e : Hy E} (h : ‖x‖ ≲ 1) (he : ‖e‖ ≲ a) :
      ‖R q e • x‖ ≲{true} a^2 := by
    apply Rel.norm_smul
    simpa only [mul_one, pow_two] using Rel.mul_left
      (Rel.norm_eval (b := true) (hr.mul_bound he)) h
  exact Rel.norm_sub (aux hx hv) (aux hy hu)

private lemma part {V : Jet z E}
    (hd : X.div q ≲ 1) (hr : ‖R q‖ ≲ a)
    (hx : ‖D X R q‖ ≲ a) (hv : ‖V q‖ ≺₀ a) :
    R q (D X V q) - (R.ap V • X).div q ≺₀ a^2 := by
  have pair {S : Jet z (E →L[ℝ] ℝ)} (hs : ‖S q‖ ≲ a) :
      S q (V q) ≺₀ a*a :=
    (abs_same _).2.trans_little (Rel.norm_eval (b := true) (hs.mul_little hv))
  have err : 0 - (D X R q (V q) + R q (V q) * X.div q) ≺₀ a^2 := by
    refine Little.zero.sub ?_
    simp only [pow_two]
    exact (pair hx).add (by simpa only [mul_one] using (pair hr).mul_bound hd)
  refine (Bound.of_ev_eq (.of_forall ?_)).trans_little err
  intro
  simp only [div_smul, D_ap, run_add, run_mul, run_ap]
  ring

lemma replace (hx : X.div q ≲ 1) (hy : Y.div q ≲ 1)
    (hr : ‖R q‖ ≲ a) (hx' : ‖D X R q‖ ≲ a) (hy' : ‖D Y R q‖ ≲ a)
    (hu : ‖D X u q‖ ≺₀ a) (hv : ‖D Y u q‖ ≺₀ a) :
    R q (D (D X Y - D Y X) u q) - (primitive R X Y u).div q ≺₀ a^2 := by
  refine (Bound.of_ev_eq (.of_forall ?_)).trans_little
    ((part hx hr hx' hv).sub (part hy hr hy' hu))
  intro
  rw [← D_comm, run_sub, map_sub, primitive, div_sub, run_sub]
  ring

end Uncertainty

/-! ## Application to the time current imbalance -/

namespace Scene
open scoped SmoothBranching.Ultra.Grow

variable {s : Scene} {p : Probe s.d.zone} {t : s.d.Time}

local notation "x₀" => s.fr.lower s.X
local notation "y₀" => s.fr.lower s.Y
local notation "u" => s.F s.m
local notation "k" => s.κinv

private lemma xcap (h : s.Start p) (he : p.rad < 1/2) :
    PCap p.x 1 false x₀ 1 :=
  (h.e_cap.bilin_unit mvL (h.X_cap he)).mono (by decide)

private lemma ycap (h : s.Start p) (he : p.rad < 1/2) :
    PCap p.x 1 false y₀ 1 :=
  (h.e_cap.bilin_unit mvL (h.Y_cap he)).mono (by decide)

private lemma direction (h : s.Start p) {Z : Jet s.d.zone (V 4)}
    (hz : ‖Z p.x‖ ≲ 1) :
    ‖D (s.fr.lower Z) u p.x - evalSlot (Z p.x) (s.F s.n p.x)‖ ≲{true} p.A :=
  h.direction hz (Nat.le_succ _) (h.tiny _ le_rfl)

private lemma dir_mixed (h : s.Start p) (he : p.rad < 1/2)
    {b : Bool} (hm : s.Mixed p b) :
    ‖D x₀ u p.x‖ ≲{b} p.A ∧ ‖D y₀ u p.x‖ ≲{b} p.A :=
  ⟨Rel.of_gap (Rel.of_little (direction h (h.X_cap he).val)) (hm.x he),
   Rel.of_gap (Rel.of_little (direction h (h.Y_cap he).val)) (hm.y he)⟩

-- Bulk: dynamic errors multiplying the top derivatives are paid by Loss.

private lemma dir_loss (h : s.Start p) {Z : Jet s.d.zone (V 4)}
    (hz : ‖Z p.x‖ ≲ 1) (hl : s.Loss p ‖Z p.x‖) :
    ‖D Z u p.x‖ ≲{true} p.A := by
  have he : ‖s.fr.lift Z p.x‖ ≲ ‖Z p.x‖ :=
    Rel.norm_bilin (b := false) mvL (Rel.mul_unit h.θ_cap.val Bound.rfl)
  have gap := direction h (he.trans hz)
  rw [h.valid.lower_lift] at gap
  refine Rel.of_gap gap (Rel.norm_bilin _ ?_)
  refine Rel.pre (he.mul .rfl) ?_
  unfold Loss at hl
  change _ ≺₀ _
  ugrow [hz, hl]

/-- Replace the time potential by a differentiated bracket. -/
private lemma bracket_approx (h : s.Bulk p) (he : p.rad < 1/2) :
    ‖s.VL p.x - k p.x • D s.bracket u p.x‖ ≲{true} p.A := by
  have hx := xcap h.toStart he
  have hy := ycap h.toStart he
  have hb : ‖s.bracket p.x‖ ≲{false} 1 := Rel.norm_sub
    (PCap.vec hy (hx.mono (by decide))).val
    (PCap.vec hx (hy.mono (by decide))).val
  have hz : ‖(k • s.bracket - s.fr.lower s.L) p.x‖ ≲{false} 1 :=
    Rel.norm_sub (Rel.norm_smul (Rel.mul_unit (h.κinv_cap he).val hb))
      (h.lower_bd (h.L_cap he).val)
  have approx := dir_loss h.toStart hz (h.bracket_loss he)
  simp only [D_sub_left, D_smul_left, run_sub, run_smul] at approx
  exact Rel.gap_trans ((h.boundedL he).approx h.toStart)
    ((approx.gap_trans (direction h.toStart (h.L_cap he).val)).gap_symm)

private lemma cap_div {J : Jet s.d.zone (V 4)}
    (h : PCap p.x 1 false J 1) :
    J.div p.x ≲ 1 := by
  have hv : PCap p.x 0 false J.div 1 := Cap.sum fun i _ => (h.P i).get i
  exact (abs_same _).2.trans hv.val

private lemma offrad (h : s.Start p)
    (he : p.rad < 1/2) (hf : 1 ≲ s.f p.x) :
    p.rad ≠ 1/3 := by
  intro hr
  have ne := h.f_lim he
  rw [((h.outside he).f_trap).mpr (p.x_pole.trans hr)] at ne
  exact (little_one_iff.mp (lead_one.mpr ne).little_real) hf

private lemma pair_cost {R : Hy (Tensor s.m →L[ℝ] ℝ)} {v : Hy (Tensor s.m)}
    (hr : ‖R‖ ≺₀ p.A) (hv : ‖v‖ ≲ p.A) :
    R v ≺₀ p.A^2 := by
  simp only [pow_two]
  exact (abs_same _).2.trans_little (Rel.norm_eval (b := true) (hr.mul_bound hv))

/- Natural primitive for the error at trapping: put the inverse bracket
coefficient into the regular factor. -/

local notation "R" => k • s.timeError

variable (s) in
private def corr : Jet s.d.zone (V 4) :=
  Uncertainty.primitive R x₀ y₀ u

private lemma corr_tiny (h : s.Start p) (he : p.rad < 1/2) :
    ‖corr s p.x‖ ≺₀ p.A^2 :=
  have d := dir_mixed h he h.mixed
  Uncertainty.tiny (xcap h he).val (ycap h he).val (h.timeError_est he).2.1 d.1 d.2

/-- Divergence tiny off the trap. -/
private lemma off (h : s.Bulk p) (he : p.rad < 1/2) (hf : 1 ≲ s.f p.x) :
    s.Jtime.div p.x ≺₀ p.A^2 := by
  have full := h.off (offrad h.toStart he hf)
  have hv : ‖s.VL p.x‖ ≲{false} p.A :=
    Rel.of_gap (((h.boundedL he).approx h.toStart).bound)
      (Rel.norm_bilin _ (Rel.mul_unit (h.L_cap he).val full))
  have rv := pair_cost (h.timeError_est he).1 hv
  simpa only [sub_add_cancel] using (h.timeError_div he).add rv

/-- Can replace divergence by divergence of primitive where mixed slots vanish. -/
private lemma replace (h : s.Bulk p) (he : p.rad < 1/2) (hm : s.Mixed p true) :
    s.Jtime.div p.x - (corr s).div p.x ≺₀ p.A^2 := by
  have d := dir_mixed h.toStart he hm
  obtain ⟨hr, hr', hx, hy⟩ := h.timeError_est he
  have app := pair_cost hr ((bracket_approx h he).bound)

  have rep : (R) p.x (D s.bracket u p.x) - (corr s).div p.x ≺₀ p.A^2 :=
    Uncertainty.replace (cap_div (xcap h.toStart he))
      (cap_div (ycap h.toStart he)) hr'.bound hx hy d.1 d.2
  refine (Bound.of_ev_eq (.of_forall ?_)).trans_little
    (((h.timeError_div he).add app).add rep)
  intro
  rw [map_sub, map_smul, run_smul, smul_apply]
  ring

public theorem Ready.timeLaw (r : s.Ready t) (atom : s.NoAtom t) :
    s.Law t s.Jtime 0 := by
  let P := corr s
  have hoff := spill (μ := t.bulk) s.f.run s.Jtime.div.run
    (r.bulk.mono fun _ h => off h)
  have hhit := spill (μ := t.bulk) (fun _ => 1) (D P s.f).run
    (r.bulk.mono fun p h he _ => by
      have h₁ := (h.f_cap he).jac
      exact (abs_same _).2.trans_little (Rel.norm_eval (b := true)
        (Rel.mul_unit h₁.val (corr_tiny h.toStart he))))
  obtain ⟨δ, hδ, ht, hoff, hhit, hnear⟩ := (Slow.pos.and
    (Slow.tiny.and (hoff.and (hhit.and atom)))).exists
  -- Cut the primitive off to the shrinking δ-neighborhood.
  refine r.law (s.Jtime - s.f.hood δ • P) ?_ ?_
  · intro p h he
    simp only [sub_right_comm _ (_ • P), sub_self, zero_sub, run_neg, norm_neg, run_smul]
    have bd : ‖s.f.hood δ p.x‖ ≲ 1 := (abs_same _).1.trans (s.f.hood_bound ..)
    exact Rel.norm_smul (b := true) (Rel.mul_unit bd (corr_tiny h he))

  · filter_upwards [r.bulk, hoff, hhit, hnear] with p h away hit near he
    have ha (hf : δ ≲ s.f p.x) : s.Jtime.div p.x ≺₀ p.A^2 := by
      apply (away he hf).trans_bound
      simpa only [one_mul] using ht.bound.mul (Bound.refl (p.A ^ 2))
    have main := hood_mul hδ ha (fun hf => replace h he (near he hf))
    refine (Bound.of_ev_eq (.of_forall ?_)).trans_little
      (main.sub (hood_deriv hδ (hit he ht.bound)))
    intro
    rw [sub_zero, div_sub, div_smul, run_sub, run_add, run_mul]
    dsimp only [P]
    ring

end Scene

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C
