module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Centers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Zoom

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallStretch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Quiet caps for an actual AF sample

For the AF calibration of the singular experiment (ADk3).
This file proves `Issue`.

Given a wrapped cap on the reference fold, we obtain a wrapped
cap at late launches, still aligned at the static edge. This uses:

* Stability and recoloring, applied with aperture of zero width;
* an exact aperture perturbation: we radially transport the marker
  to fit the new horizon section;
* high convergence through a margin on the fold. We do not need
  convergence of development metrics past the horizon.

We then allow a final choice and widening of the folded cap in these coordinates
(station units, quiet marking). We get a seed of unit mass and both of its
boxes by:

* normalizing lengths, with a marking agreeing with the station in a core
  and stretched to the isotropic marking of the AF end (cf. ADk);
* transporting the quiet conditions of the past and the widened folded cap;
* clipping: through the horizon and a little beyond, to stay within the
  margin available in the core.

The correspondence `Print` includes the shelf on the static wedge, and the
sets through the horizon. This is to use the *same* cap and cut both in the
AF witness and in the core sample for the reflecting application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter Attach Attach.Host World
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Transport the horizon marker -/

abbrev RadiusOk (f : V 3 → ℝ) :=
  ∀ θ, rad θ = 1 → f θ ∈ Icc rim stop

def level (f : V 3 → ℝ) (z : V 3) : ℝ :=
  1 / (64 * f (angle z))

lemma level_pos {f} (hf : RadiusOk f) (z : V 3) : 0 < level f z :=
  one_div_pos.mpr (mul_pos (by rarith) (rim_pos.trans_le (hf _ (rad_angle z)).1))

lemma level_bounds {f} (hf : RadiusOk f) (z : V 3) :
    level f z ∈ Icc (1/16) (1/8) := by
  have hl : 1/8 ≤ f (angle z) := (hf _ (rad_angle z)).1
  have hu : f (angle z) ≤ 3/16 := (hf _ (rad_angle z)).2
  have hp : 0 < 64 * f (angle z) := by rarith [hl]
  exact ⟨(le_div_iff₀ hp).mpr (by rarith [hu]), (div_le_iff₀ hp).mpr (by rarith [hl])⟩

lemma scalar_sign {a b r t : ℝ} (ha : a ∈ Icc (1/16) (1/8)) (hb : b ∈ Icc (1/16) (1/8))
    (ht : t ∈ Icc 0 1) (he : r ∈ Icc (1/16) (1/8) → t = 1) :
    let u := 1 - t + t * (a / b)
    0 < u ∧ Sign (u * r - a) (r - b) := by
  dsimp only
  have hb' : 0 < b := by rarith [hb.1]
  have hpos := div_pos (by rarith [ha.1] : 0 < a) hb'
  have hid := div_mul_cancel₀ a hb'.ne'
  rcases ht.2.eq_or_lt with rfl|ht'
  · rw [sub_self, one_mul, zero_add, show a / b * r - a = a / b * (r - b) by rarith [hid]]
    refine ⟨hpos, mul_pos_iff_of_pos_left hpos, ?_⟩
    rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hpos]
  have hp : 0 ≤ t * (a / b) := mul_nonneg ht.1 hpos.le
  refine ⟨by rarith [hp, ht'], ?_⟩
  rcases lt_or_ge r (1/16) with h|h
  · have h₁ := h.trans_le ha.1
    have h₂ := h.trans_le hb.1
    exact .of_neg (by rarith [ht' * h₁, hp * h₂, hid * t]) (sub_neg.mpr h₂)
  · have h' : 1/8 < r := lt_of_not_ge fun h' => ht'.ne (he ⟨h, h'⟩)
    have h₁ := ha.2.trans_lt h'
    have h₂ := hb.2.trans_lt h'
    exact .of_pos (by rarith [ht' * h₁, hp * h₂, hid * t]) (sub_pos.mpr h₂)

/-- Move the new section exactly to the old one; taper the motion to
zero near zero and outside radius one. -/
lemma transport {k : ℕ} {f : V 3 → ℝ} {g : ℕ → V 3 → ℝ}
    (hf : RadiusOk f)
    (ht : ∀ z : V 3, z ≠ 0 → TendsCAt k atTop (fun i => level (g i)) (level f) z) :
    ∃ F : ℕ → V 3 → V 3,
      (∀ z, TendsCAt k atTop F id z) ∧
      (∀ i z, 1 ≤ rad z → F i z = z) ∧
      (∀ i, RadiusOk (g i) → ∀ z, Sign (lip f (F i z)) (lip (g i) z)) := by
  let S := {z : V 3 | rad z ∈ Icc (1/16) (1/8)}
  have cs : IsCompact S :=
    (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)
  obtain ⟨χ, hχ, bχ, h₁, h₀⟩ := Quiet.cutoff (P := fun z => rad z ∈ Ioo 0 1) cs
    (fun z hz => (continuous_rad.tendsto z)
      (Ioo_mem_nhds (by rarith [hz.1]) (by rarith [hz.2])))
  let u i z := 1 - χ z + χ z * (level f z / level (g i) z)
  refine ⟨fun i z => u i z • z, ?_, ?_, ?_⟩
  · intro z
    rcases h₀ z with hz|hz
    · have hg := ht z (fun e => hz.1.ne' (by rw [e, rad_zero]))
      have ht' : TendsCAt k atTop (fun i z => level f z / level (g i) z)
          (fun _ => 1) z := by
        have he : (fun z => level f z / level f z) = fun _ => 1 :=
          funext fun z => div_self (level_pos hf z).ne'
        rw [← he]
        exact hg.contDiffAt.tendsCAt.div hg (level_pos hf z).ne'
      have tc : TendsCAt k atTop (fun _ : ℕ => χ) χ z :=
        (hχ.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt
      have he : (fun z => (1 - χ z + χ z * 1) • z) = id := by funext z; simp
      rw [← he]
      exact ((tendsCAt_fixed.sub tc).add (tc.mul ht')).smul tendsCAt_id
    · refine tendsCAt_id.congr ?_ .rfl
      filter_upwards [tendsto_snd.eventually hz] with z h using by simp [u, h]
  · intro i z hz
    have hz' := ((h₀ z).resolve_left fun h => h.2.not_ge hz).self_of_nhds
    simp [u, hz']
  · intro i hg z
    obtain ⟨hp, hs⟩ := scalar_sign (r := rad z) (level_bounds hf z)
      (level_bounds hg z) (bχ z) (fun h => (h₁ z h).self_of_nhds)
    have hp' : 0 < u i z := hp
    rw [lip, rad_smul, angle_smul hp', abs_of_pos hp']
    exact hs

lemma nat_finite (k : ℕ) : (k : ℕ∞ω) < ∞ :=
  WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)

section
variable {k : ℕ} {R : ℝ} {a : V 3 → ℝ} {b : ℕ → V 3 → ℝ}

lemma smooth_perturb (ht : ∀ z, TendsCAt k atTop b a z)
    (he : ∀ i z, R ≤ rad z → b i z = a z) :
    ∀ᶠ i in atTop, ContDiff ℝ k (b i) := by
  have hc : ∀ᶠ i in atTop, ∀ z, rad z ≤ R → ContDiffAt ℝ k (b i) z :=
    Quiet.tube (isCompact_rad_le R) fun z _ =>
      (ht z).eventually_contDiffAt le_rfl (nat_finite k).ne
  filter_upwards [hc] with i hi
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  rcases le_or_gt (rad z) R with hz|hz
  · exact hi z hz
  · exact (ht z).contDiffAt.congr_of_eventuallyEq <|
      ((continuous_rad.tendsto z).eventually (le_mem_nhds hz)).mono (he i)

lemma trans_perturb (hk : 1 ≤ k)
    (ht : ∀ z, TendsCAt k atTop b a z)
    (h : ∀ z, a z = 0 → 0 < fderiv ℝ a z z) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ z, rad z ≤ R → b i z = 0 → 0 < fderiv ℝ (b i) z z := by
  apply Quiet.tube (isCompact_rad_le R)
  intro z _
  by_cases hz : a z = 0
  · have hc : Continuous (fun p : (V 3 →L[ℝ] ℝ) × V 3 => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hd := (hc.tendsto _).comp <|
      ((ht z).tendsto_fderiv (by exact_mod_cast hk)).prodMk_nhds tendsto_snd
    exact (hd.eventually (lt_mem_nhds (h z hz))).mono fun _ hp _ => hp
  · exact ((ht z).tendsto.eventually (isOpen_ne.mem_nhds hz)).mono fun _ hne he => (hne he).elim

end

structure Marker (k : ℕ) (R : ℝ) (f : V 3 → ℝ)
    (x : V 3 ≃ₜ V 3) (α : V 3 → ℝ) : Prop where
  radius : RadiusOk f
  sign : ∀ z, Sign (α (x z)) (lip f z)
  trans : ∀ z, α (x z) = 0 → 0 < fderiv ℝ (α ∘ x) z z
  smooth : ContDiff ℝ k α
  sep : ∃ δ > 0, ∀ y, R ≤ rad y → δ ≤ α y

lemma new_marker {k : ℕ} (hk : 1 ≤ k) {m R f d x α}
    (w : Wrapped k m R f d x α) {g : ℕ → V 3 → ℝ}
    (hg : ∀ᶠ i in atTop, RadiusOk (g i))
    (ht : ∀ z : V 3, z ≠ 0 → TendsCAt k atTop (fun i => level (g i)) (level f) z) :
    ∃ β, Quiet.BandPerturbation k R α 0 β ∧ ∀ᶠ i in atTop, Marker k R (g i) x (β i) := by
  obtain ⟨F, hF, hE, hS⟩ := transport w.radius ht
  let β i := α ∘ x ∘ F i ∘ x.symm
  have cx := w.mark.cd.of_le (nat_finite k).le
  have hx := w.mark.cd_inv.of_le (nat_finite k).le
  have tb (y) : TendsCAt k atTop β α y := by
    have eq : (fun y => α (x (x.symm y))) = α := by simp
    rw [← eq]
    exact (hx.contDiffAt.tendsCAt.andThen (hF _)).post (w.smooth.comp cx).contDiffAt
  have e i y (hy : R ≤ rad y) : β i y = α y := by
    have hxy := (w.identity y hy).self_of_nhds
    simp only [β, Function.comp_apply, x.symm_apply_eq.mpr hxy.symm, hE i y (w.large.le.trans hy), hxy]
  obtain ⟨δ, hδ, hsep⟩ := w.sep
  have sep i y (hy : R ≤ rad y) := (hsep y hy).trans_eq (e i y hy).symm
  refine ⟨β, ⟨fun _ _ => .of_forall tb, ?_, ?_, ?_⟩, ?_⟩
  · exact fun h => (tb _).tendsto.eventually (gt_mem_nhds h)
  · exact fun h => (tb _).tendsto.eventually (lt_mem_nhds h)
  · exact .of_forall fun i y hy => hδ.trans_le (sep i y hy)
  have tc (z) : TendsCAt k atTop (fun i => β i ∘ x) (α ∘ x) z :=
    cx.contDiffAt.tendsCAt.andThen (tb _)
  filter_upwards [hg, trans_perturb hk tc w.trans R, smooth_perturb tb e] with i hi tr sm
  refine ⟨hi, ?_, ?_, sm, δ, hδ, sep i⟩
  · intro z
    simp only [β, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (w.sign _).trans (hS i hi z)
  · intro z hz
    rcases le_total (rad z) R with hr|hr
    · exact tr z hr hz
    · rw [(w.identity z hr).self_of_nhds] at hz
      exact (hδ.not_ge ((sep i z hr).trans_eq hz)).elim

/-! ## Spatial relabeling of the data -/

lemma relabel_cancel {x : V 3 ≃ₜ V 3} (d : Data)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ x.symm) :
    (d.pullback x.symm).pullback x = d :=
  cancel_back d hy hx

lemma det_ne {n : ℕ} {x : V n ≃ₜ V n} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ x.symm) (z : V n) : (jacmat x z).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := jacmat x.symm (x z))
  rw [← jacmat_comp (hy.differentiable (by decide) _) (hx.differentiable (by decide) _),
    show x.symm ∘ x = id by exact funext x.symm_apply_apply, jacmat_id]

lemma vac_pull [CurvatureAPI] {x : V 3 ≃ₜ V 3} {z : V 3} {d : Data}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ x.symm)
    (hd : ∀ᶠ y in 𝓝 (x z), ContDiffAt ℝ 2 d y ∧ d.VacAt y) :
    ∀ᶠ y in 𝓝 z, (d.pullback x).VacAt y := by
  filter_upwards [x.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr hd)] with y h
  obtain ⟨c, v⟩ := h.self_of_nhds
  exact v.pullback c (h.mono fun _ hp => hp.2.toValidAt)
    (hx.contDiffAt.of_le (by decide)) (det_ne hx hy y)

/-! ## Perturbing data through a margin -/

/-- The reference-fold data through the region of convergence.
Exactness off a smaller disk will give the shelf hypothesis,
as well as static data on the very end. -/
structure Margin (k : ℕ) (f : V 3 → ℝ) (d : Data) (D : ℕ → Data)
    (S : Set (V 3)) : Prop where
  covers {z} : 0 ≤ lip f z → S ∈ 𝓝 z
  tends : ∀ z ∈ S, TendsCAt k atTop D d z
  vac : ∀ᶠ i in atTop, ∀ z ∈ S, ContDiffAt ℝ 2 (D i) z ∧ (D i).VacAt z
  exterior : ∀ᶠ i in atTop, ∀ z, 1 ≤ rad z → D i z = d z

namespace Margin
variable {k : ℕ} {m R f d x α} (w : Wrapped k m R f d x α)
  {D S} (h : Margin k f (d.pullback x) D S)

include h w

lemma same_end :
    ∀ᶠ i in atTop, ∀ y, 1 ≤ rad (x.symm y) → (D i).pullback x.symm y = d y := by
  filter_upwards [h.exterior] with i hi y hy
  calc
    _ = (d.pullback x).pullback x.symm y := by
      exact Data.pullback_congr (hi _ hy)
    _ = d y := congrFun (relabel_cancel d w.mark.cd_inv w.mark.cd) y

lemma static : ∀ᶠ i in atTop, ((D i).pullback x.symm).StaticEnd m R := by
  filter_upwards [h.same_end w] with i hi y hy
  have e := x.symm_apply_eq.mpr (w.identity y hy).self_of_nhds.symm
  exact (hi y (e.symm ▸ w.large.le.trans hy)).trans (w.tail y hy)

lemma hood {y : V 3} (hp : 0 ≤ α y) : S ∈ 𝓝 (x.symm y) :=
  h.covers ((w.sign _).nonneg.mp (by rwa [x.apply_symm_apply]))

lemma reaches {β} (hb : Quiet.BandPerturbation k R α 0 β) :
    ∀ᶠ i in atTop, ∀ y, rad y ≤ R → 0 ≤ β i y → S ∈ 𝓝 (x.symm y) := by
  apply Quiet.tube (isCompact_rad_le _)
  intro y _
  rcases lt_or_ge (α y) 0 with hy|hy
  · exact (hb.below hy).mono fun _ hb' hp => (hb'.not_ge hp).elim
  · have he : ∀ᶠ z in 𝓝 (x.symm y), S ∈ 𝓝 z := eventually_mem_nhds_iff.mpr (h.hood w hy)
    exact (tendsto_snd.eventually ((x.symm.continuous.tendsto y).eventually he)).mono
      fun _ h' _ => h'

lemma perturbs [CurvatureAPI] {β} (hb : Quiet.BandPerturbation k R α 0 β) {c K H}
    (l : Quiet.Future k m R d α 0 c K H) :
    Quiet.Perturbs k R d K (fun i => (D i).pullback x.symm) (fun i y => 0 ≤ β i y) where
  converges hy _ := by
    filter_upwards [x.symm.continuous.continuousAt (h.hood w (l.bottom.mp hy).2)] with y hy
    rw [← relabel_cancel d w.mark.cd_inv w.mark.cd]
    exact (h.tends _ hy).data_pullback ((w.mark.cd_inv.contDiffAt.of_le
      (by exact_mod_cast (nat_finite (k+1)).le)).tendsCAt)
  shelf {y} hy := by
    have e := x.symm_apply_eq.mpr (w.identity y hy.ge).self_of_nhds.symm
    have hp : 1 < rad (x.symm y) := by rw [e, hy]; exact w.large
    filter_upwards [tendsto_fst.eventually (h.same_end w), tendsto_snd.eventually
      (((continuous_rad.comp x.symm.continuous).tendsto y).eventually (le_mem_nhds hp))]
      with z h₁ h₂ using h₁ _ h₂
  constraints := by
    filter_upwards [h.vac, h.reaches w hb] with i hv hs y hy hp
    exact vac_pull w.mark.cd_inv w.mark.cd (mem_of_superset (hs y hy hp) fun z => hv z)

end Margin

/-! ## Perturb the wrapped fold -/

lemma aligned [Quiet.Recolor] {k : ℕ} (hk : 2 ≤ k) {m R d α c K h}
    (l : Quiet.Future (k + 10 : ℕ) m R d α 0 c K h) :
    ∃ c' K' h', Quiet.Future k m R d α 0 c' K' h' ∧ Quiet.Aligned m R c' := by
  have t : Quiet.Chamber ((k : ℕ∞ω) + 10) R d K ∅ 0 :=
    ⟨isCompact_empty, fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
  obtain ⟨_, _, _, q, a, _⟩ := Quiet.Recolor.future (k := k) (by exact_mod_cast hk)
    (nat_finite k).le (by exact_mod_cast l) t
  exact ⟨_, _, _, q, a⟩

theorem perturb [CurvatureAPI] [Quiet.Stability] [Quiet.Recolor]
    {k : ℕ} (hk : 20 ≤ k)
    {m R f d x α} (w : Wrapped (k + 70) m R f d x α)
    {g : ℕ → V 3 → ℝ} (hg : ∀ᶠ i in atTop, RadiusOk (g i))
    (ht : ∀ z : V 3, z ≠ 0 →
      TendsCAt (k + 70 : ℕ) atTop (fun i => level (g i)) (level f) z)
    {D S} (h : Margin (k + 70) f (d.pullback x) D S) :
    ∀ᶠ i in atTop, ∃ d' α', Wrapped k m R (g i) d' x α' ∧ d'.pullback x = D i := by
  obtain ⟨β, hb, hm⟩ := new_marker (by omega) w hg ht
  obtain ⟨c, K, H, l, _⟩ := w.cap
  have caps := Quiet.Stability.future (k := k + 10) (by omega) l (h.perturbs w hb l) hb
  filter_upwards [caps, hm, h.static w] with i cap a st
  obtain ⟨_, _, _, q⟩ := cap
  exact ⟨_, β i, {
    mark := w.mark
    identity := w.identity
    large := w.large
    pos := w.pos
    radius := a.radius
    sign := a.sign
    trans := a.trans
    smooth := a.smooth.of_le (Nat.cast_le.mpr (by omega))
    sep := a.sep
    cap := aligned (by omega) q
    tail := st
  }, relabel_cancel _ w.mark.cd w.mark.cd_inv⟩

/-! ## Apply to the centered launches -/

section

abbrev old [ECore] (z : V 3) : ℝ := ECore.Γ.r (0, z)
abbrev new [Closed.Passage] (i : ℕ) (z : V 3) : ℝ := (Closed.Passage.h i).r (0, z)

variable [Run] [ECore] [Closed.Passage]

lemma radius_new [Closed.FoldOpt] :
    ∀ᶠ i in atTop, RadiusOk (new i) := by
  have hk : IsCompact {z : V 3 | rad z = 1} :=
    (isCompact_rad_le _).of_isClosed_subset (isClosed_eq continuous_rad continuous_const)
      (fun _ hz => hz.le)
  have ev : ∀ᶠ i in atTop, ∀ z, rad z = 1 → new i (angle z) ∈ Icc rim stop := by
    apply Quiet.tube hk
    intro z hz
    have b := Closed.FoldOpt.bound (angle z) (rad_angle z)
    exact (Closed.FoldOpt.tends z hz).tendsto (Icc_mem_nhds b.1 b.2)
  exact ev.mono fun _ hi z hz => by simpa only [angle_eq hz] using hi z hz

lemma level_tends [Closed.FoldOpt] (k : ℕ) (hk : k ≤ Run.r)
    (z : V 3) (hz : z ≠ 0) :
    TendsCAt k atTop (fun i => level (new i)) (level old) z := by
  have t := (contDiffAt_angle hz).tendsCAt.andThen (Closed.FoldOpt.tends _ (rad_angle z))
  simp only [angle_angle] at t
  refine tendsCAt_fixed.div (tendsCAt_fixed.mul (t.of_le (Nat.cast_le.mpr (by omega)))) ?_
  exact (mul_pos (by rarith) (rim_pos.trans (Closed.FoldOpt.bound _ (rad_angle z)).1)).ne'

end

lemma covers [ECore] (ce : 0 < ECore.clearance)
    {k m R d x α} (w : Wrapped k m R old d x α)
    {z} (hz : 0 ≤ lip old z) : foldDomain ∈ 𝓝 z := by
  have hc := w.smooth.continuous.comp x.continuous
  have hf θ (hθ : rad θ = 1) : old θ ∈ Icc rim 0.19 :=
    ⟨(w.radius _ hθ).1, (w.radius _ hθ).2.trans (by norm_num [stop])⟩
  obtain ⟨δ, hδ, h⟩ := lip_margin hf hc
    (fun z => (w.sign z).nonneg) (fun z => (w.sign z).1) (half_pos ce)
  have hp : -δ < (α ∘ x) z := (neg_lt_zero.mpr hδ).trans_le ((w.sign z).nonneg.mpr hz)
  filter_upwards [(hc.tendsto z).eventually (lt_mem_nhds hp)] with y hy
  refine Panel.exterior_mono ?_ (h y hy)
  rintro t ⟨ht, ht'⟩
  exact ⟨ht, by rw [min_eq_right (w.radius _ (rad_angle t)).2]; exact ht'⟩

lemma clock_outer {z : V 3} (hz : 0.126 ≤ rad z) : 1 / 4 < radClock z := by
  suffices (1:ℝ)/2 ≤ radClock z from (show (1:ℝ)/4 < 1/2 by rarith).trans_le this
  rw [le_radClock_iff (by rarith), radiusAt, rim]
  refine le_trans ?_ hz
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_bound_div_one_sub_of_interval (by rarith) (by rarith)) (by rarith)).trans
    (by norm_num)

section
variable [BaseStation] [LaunchBase] [ECore] [Run] [Folds] [FoldsOK]

lemma launch_margin {k : ℕ} (hk : k ≤ Run.r) (ce : 0 < ECore.clearance)
    (tail : ∀ᶠ i in atTop, ∀ z, 1 ≤ rad z → Run.d i z = LaunchBase.ref z)
    {m R d x α} (w : Wrapped k m R old d x α) :
    Margin k old foldRef Folds.data foldDomain where
  covers := covers ce w
  tends z hz := (FoldsOK.tends z hz).of_le (Nat.cast_le.mpr (by unfold Run.foldOrder; omega))
  vac := by
    have hk : 2 ≤ Run.foldOrder := by unfold Run.foldOrder; omega
    filter_upwards [FoldsOK.vac] with i hi z hz
    exact ⟨(hi z hz).1.of_le (by exact_mod_cast hk), (hi z hz).2⟩
  exterior := by
    filter_upwards [FoldsOK.leg, tail] with i hl ht z hz
    have hc := clock_outer (le_trans (by norm_num) hz)
    rw [foldRef, Panel.foldData_leg hc, hl z hc, ht z hz]

/-- Wrapped quiet caps past the horizon section on the actual folds. -/
theorem actual_wrapped [Closed.Passage] [Closed.FoldOpt]
    [CurvatureAPI] [Quiet.Stability] [Quiet.Recolor]
    {k : ℕ} (hk : 20 ≤ k) (hle : k + 70 ≤ Run.r) (ce : 0 < ECore.clearance)
    (tail : ∀ᶠ i in atTop, ∀ z, 1 ≤ rad z → Run.d i z = LaunchBase.ref z)
    {m R d x α}
    (w : Wrapped (k + 70) m R (fun θ => ECore.Γ.r (0, θ)) d x α)
    (eq : d.pullback x = foldRef) :
    ∀ᶠ i in atTop, ∃ d' α',
      Wrapped k m R (fun θ => (Closed.Passage.h i).r (0, θ)) d' x α' ∧
      d'.pullback x = Folds.data i := by
  have h := launch_margin hle ce tail w
  rw [← eq] at h
  exact perturb hk w radius_new (level_tends _ hle) h

end

/-! ## Unit mass and remarking -/

open Quiet (Refit)

variable {k : ℕ} {c : Core} {m R : ℝ}

/-- Profile for normalizing lengths while leaving the core labels
alone. The street goes from AF seed labels to station labels. -/
structure Rule (m R : ℝ) extends Refit m⁻¹ R where
  fixed {x} : rad x ≤ (1/4) → street x = x

lemma size (hm : 0 < m) (h : 20000 * m < R) : 20000 < m⁻¹ * R := by
  rw [← div_eq_inv_mul]
  exact (lt_div_iff₀ hm).mpr h

lemma can_rule (hm : 0 < m) (hr : 1 < R) (h : 20000 * m < R) :
    Nonempty (Rule m R) := by
  have hl := size hm h
  have s : CanStretch (1/4) ((m⁻¹ * R) / 2) (R / 2) :=
    ⟨by rarith, by rarith [hl], by rarith [hr]⟩
  exact ⟨{
    pos := inv_pos.mpr hm
    street := {
      toFun := stretch (1/4) _ _
      invFun := stretch (1/4) _ _
      left_inv := s.left_inv
      right_inv := s.right_inv
      continuous_toFun := s.smooth.continuous
      continuous_invFun := s.symm.smooth.continuous }
    cd := s.smooth
    cd_symm := s.symm.smooth
    fixed := s.small
    shelf {x} hx := by
      have hlt : m⁻¹ * R / 2 < rad x := by rarith [hl, hx]
      filter_upwards [(continuous_rad.tendsto x).eventually (le_mem_nhds hlt)] with y hy
      have e : R / 2 / (m⁻¹ * R / 2) = (m⁻¹)⁻¹ := by
        apply (div_eq_iff s.src_pos.ne').mpr
        rw [inv_inv, ← mul_div_assoc, mul_inv_cancel_left₀ hm.ne']
      rw [← e]; exact s.large hy }⟩

namespace Rule

variable (f : Rule m R)

include f in
lemma mass : 0 < m := inv_pos.mp f.pos

lemma fixed_data (d : Data) {x} (hx : rad x ≤ 0.2) :
    f.data d x = d.scale m⁻¹ x := by
  have h : rad x < (1/4) := hx.trans_lt (by norm_num)
  have he : f.street =ᶠ[𝓝 x] id :=
    ((continuous_rad.tendsto x).eventually (ge_mem_nhds h)).mono fun _ => f.fixed
  apply Data.scale_congr
  rw [d.pullback_congr_right he, d.pullback_id]

section Mark

variable {X : V 3 ≃ₜ V 3} (mark : Marking X)
  (tail : ∀ z, R ≤ rad z → ∀ᶠ y in 𝓝 z, X y = y)

/-- Include the change from station labels to quiet coordinates. -/
def via : Refit m⁻¹ R where
  pos := f.pos
  street := f.street.trans X
  cd := mark.cd.comp f.cd
  cd_symm := f.cd_symm.comp mark.cd_inv
  shelf hx := by
    filter_upwards [f.street.continuous.continuousAt.eventually (tail _ (f.outer_iff.mpr hx)),
      f.shelf hx] with _ e h using e.trans h

lemma via_data (d : Data) :
    (f.via mark tail).data d = f.data (d.pullback X) :=
  funext fun _ => Data.scale_congr (d.pullback_comp
    (mark.cd.differentiable (by decide) _) (f.cd.differentiable (by decide) _)) _

end Mark

lemma fixed_or_outer (x : V 3) :
    f.street x = x ∨ (1/4 < rad (f.street x) ∧ 1/4 < rad x) := by
  by_cases hx : rad x ≤ 1/4
  · exact .inl (f.fixed hx)
  by_cases hy : rad (f.street x) ≤ 1/4
  · exact .inl (f.street.injective (f.fixed hy))
  exact .inr ⟨lt_of_not_ge hy, lt_of_not_ge hx⟩

lemma outer (h : Clean k c) {x} (hx : 0.126 ≤ rad x) :
    f.data c.fold x = f.data c.d x := by
  have e : 0.126 ≤ rad (f.street x) := by
    rcases f.fixed_or_outer x with he|ho
    · rwa [he]
    · exact le_trans (by norm_num) ho.1.le
  exact Data.scale_congr (Data.pullback_congr (h.leg (clock_outer e))) _

lemma sign (h : Clean k c) (x : V 3) :
    Sign (rad (f.street x) - c.sec (f.street x)) (rad x - c.sec x) := by
  rcases f.fixed_or_outer x with he|ho
  · rw [he]; exact .refl _
  · have h' : rim ≤ 1/4 := by unfold rim; rarith
    exact .of_pos (sub_pos.mpr ((h.sec_lt_rim _).trans (h'.trans_lt ho.1)))
      (sub_pos.mpr ((h.sec_lt_rim _).trans (h'.trans_lt ho.2)))

lemma back (d : Data) : ((f.data d).scale m).pullback f.street.symm = d := by
  change (((d.pullback f.street).scale m⁻¹).scale m).pullback _ = d
  rw [Data.scale_inv_scale _ f.mass.ne']
  exact cancel_back d f.cd f.cd_symm

/-! ### Seed -/

def seed (d : Data) : AFSeed := ⟨f.data d, m⁻¹ * R⟩

lemma static [CurvatureAPI] (hr : 20000 * m < R)
    {d : Data} (v : d.SmoothVac) (t : d.StaticEnd m R) :
    (f.seed d).Static where
  toSmoothVac := (vac_pullback f.cd_symm f.cd v).scale f.pos.ne'
  radius := size f.mass hr
  tail x hx := by
    have h : R ≤ rad (m • x) := by
      rw [rad_smul, abs_of_pos f.mass, ← inv_mul_le_iff₀ f.mass]
      exact hx
    change f.data d x = _
    rw [f.data_tail _ hx, inv_inv, Data.h, Data.k, t _ h, Data.schwarzschild,
      Data.schwarzschild, rad_smul, abs_of_pos f.mass]
    have e : m / (2 * (m * rad x)) = 1 / (2 * rad x) := by
      rw [mul_left_comm, ← mul_div_mul_left 1 (2 * rad x) f.mass.ne', mul_one]
    simp only [e, smul_zero]

lemma flip (d : Data) : f.data d.flipK = (f.data d).flipK := by
  funext x
  simp [Quiet.Refit.data, ← Data.flipK_pullback, Data.flipK, Data.h, Data.k]

lemma seed_good [CurvatureAPI] [SecondAPI] [Static.API] [Quiet.EdgeAPI]
    {d : Data} (v : d.SmoothVac) (t : d.StaticEnd m R)
    {X} (mark : Marking X) (tail : ∀ z, R ≤ rad z → ∀ᶠ y in 𝓝 z, X y = y)
    {b K x} (p : Quiet.Past ∞ m R (d.flipK.pullback X.symm) b K x) (a : Quiet.Aligned m R b) :
    (f.seed d).Admissible := by
  let g := f.via mark tail
  refine ⟨f.static p.radius v t,
    ⟨g.chart ⁻¹' K, m⁻¹ * R, g.cap b, g.chart.symm x, 0, 0⟩, ⟨?_, ?_⟩, le_rfl⟩
  · have h := (f.via mark tail).past (by decide) le_rfl p
    rw [inv_mul_cancel₀ f.mass.ne', via_data, relabel_cancel _ mark.cd mark.cd_inv, flip] at h
    exact h
  · exact inv_mul_cancel₀ f.mass.ne' ▸ g.aligned p.toLeg a

end Rule

/-! ### Shelf on the static wedge -/

section
open Static

lemma zone [Static.API] (hm : 0 ≤ m) (hr : 20000 * m < R) {p} (hp : p ∈ wedge m R) :
    Zone m (bend m R p) := by
  obtain ⟨hp, _, hlo, hhi⟩ := hp
  have hout : Outer m (sp p) := ⟨hm, hr.trans_le hp⟩
  have hF : F m (sp p) < 9/4 := (API.outerFacts hout).bottom_zone.2.2
  rw [Zone, sp_bend, bend_zero]
  exact ⟨hout, by rarith [hhi], by rarith [hlo, hF]⟩

lemma wedge_iff {r : ℝ} (f : Refit r R) (p : V 4) :
    f.chart p ∈ wedge m R ↔ p ∈ wedge (r*m) (r*R) := by
  simp only [wedge, mem_ofPred, f.chart_sp, f.outer_iff, f.time]
  refine and_congr_right fun hp => ?_
  have e : r • f.street (sp p) = sp p := by
    rw [(f.shelf hp).self_of_nhds, smul_inv_smul₀ f.pos.ne']
  rw [← B_smul f.pos, ← F_smul f.pos, e]

lemma shelf [Static.API] [CurvatureAPI] {r : ℝ} (f : Refit r R)
    (hm : 0 ≤ m) (hr : 20000 * m < R)
    {j b} (s : Shelf j m R b) (hk : (2 : ℕ∞ω) ≤ k) (hj : k ≤ j) :
    Shelf k (r*m) (r*R) (f.cap b) where
  vacuum hp :=
    (f.chart.continuous.continuousAt.eventually (s.vacuum ((wedge_iff f _).mpr hp))).mono
    fun _ h => f.vacuum hk (nat_finite k).le (h.of_le (Nat.cast_le.mpr hj))
  edge hp := by
    have h : 20000 * (r*m) < r*R := by rw [mul_left_comm, mul_lt_mul_iff_right₀ f.pos]; exact hr
    exact f.edge_match hp.1 (zone (mul_nonneg f.pos.le hm) h hp)
      (s.edge ((wedge_iff f _).mpr hp))

end

/-! ## The folded box

Suppose we have a future cap (in AF scale and labels), with width
`a` and horizon at `a/2` marked by the desired section on the
bottom. Clip it on the low side, keeping width `δ` there, so the
bottom stays within the readout margin. -/

def sectionRadius (c : Core) (θ : sph 2) : ℝ := c.sec θ.1

lemma bounds (h : Clean k c) (θ : sph 2) :
    sectionRadius c θ ∈ Ioo 0.08 0.125 :=
  ⟨(h.section_lb _).trans (sub_lt_self _ h.b_pos),
    (h.sec_lt_rim _).trans_eq (by norm_num [rim])⟩

lemma sec_cd (h : Clean k c) : Cd (sph 2) line k (sectionRadius c) := by
  intro θ
  have hr : rad (sph.incl θ) = 1 := rad_eq_one.mpr θ.2
  have hn : sph.incl θ ≠ 0 := by intro e; rw [e, rad_zero] at hr; exact zero_ne_one hr
  refine CdAt.comp (P := line) (g := c.sec) _ ?_ ((sph.cd_incl _) θ)
  rw [cdAt_iff_contDiffAt]
  exact (h.sec_cd hn).of_le (Nat.cast_le.mpr (by omega))

lemma ray_sign (h : Clean k c) (θ : sph 2) {r : ℝ} (hr : 0 ≤ r) :
    Sign (r - c.sec (r • θ.1)) (r - sectionRadius c θ) := by
  rcases hr.eq_or_lt with rfl|hr
  · exact .of_neg (sub_neg.mpr (h.sec_pos _)) (sub_neg.mpr (h.sec_pos _))
  · rw [c.sec_smul hr]
    exact .refl _

lemma folded {n : ℕ} (h : Clean n c) (hle : k ≤ n)
    {b : Box} {d α} (l : Quiet.Future k 1 b.R d α b.a b.c b.K b.w)
    (al : Quiet.Aligned 1 b.R b.c) (ha : 0 < b.a)
    (hs : ∀ x, Sign (α x - b.a) (rad x - c.sec x)) :
    b.Fold k d (sectionRadius c) := by
  have rad_ray (θ : sph 2) {r : ℝ} (hr : 0 ≤ r) : rad (r • θ.1) = r := by
    rw [rad_smul, abs_of_nonneg hr, rad_eq_one.mpr θ.2, mul_one]
  have ray (θ : sph 2) {r : ℝ} (hr : 0 ≤ r) :
      Sign (α (r • θ.1) - b.a) (r - sectionRadius c θ) := by
    apply (hs _).trans
    rw [rad_ray θ hr]
    exact ray_sign h θ hr
  have top {x} (hx : tx 0 x ∈ b.K) :
      Sign (b.w (tx 0 x) - b.a) (α x - b.a) := by
    rcases l.on_bottom hx with e|⟨hl, hr⟩
    · rw [e]; exact .refl _
    · exact .of_pos (sub_pos.mpr hl) (sub_pos.mpr hr)
  refine ⟨l.toLeg, al, l.toFutureShape, ha, ?_, (sec_cd h).of_le (Nat.cast_le.mpr hle), ?_, ?_⟩
  · exact fun _ => ⟨h.sec_pos _, (h.sec_lt_rim _).trans
      (lt_trans (by unfold rim; rarith) l.radius)⟩
  · intro θ r hr
    rw [mem_Icc, ← sub_nonneg, ← sub_nonneg (a := r), ← (ray _ hr).nonneg]
    constructor
    · rintro ⟨hx, hg⟩
      exact ⟨(top hx).nonneg.mp hg, (rad_ray θ hr).symm.trans_le (l.bottom.mp hx).1⟩
    · rintro ⟨hg, hl⟩
      have hx := l.bottom.mpr ⟨(rad_ray θ hr).trans_le hl, ha.le.trans (sub_nonneg.mp hg)⟩
      exact ⟨hx, (top hx).nonneg.mpr hg⟩
  · intro θ r hr
    rw [← sub_eq_zero, ← sub_eq_zero (a := r), ← (ray _ hr).zero]
    refine ⟨fun ⟨hx, hg⟩ => (top hx).zero.mp hg, fun hg => ?_⟩
    have e := sub_eq_zero.mp hg
    have hx := (l.mem_of_band (ha.le.trans_eq e.symm) e.le).1
    exact ⟨hx, (top hx).zero.mpr hg⟩

def trim (R : ℝ) (b : Cartan.Cap) (K : Set (V 4)) (g : V 4 → ℝ) (t δ : ℝ) : Box where
  K := K ∩ {p | t - δ ≤ g p}
  R := R
  c := b
  v := 0
  w p := g p - (t - δ)
  a := δ

lemma narrow (h : Clean k c) {β : V 3 → ℝ} (hc : Continuous β)
    (hs : ∀ x, Sign (β x) (rad x - c.sec x)) (R : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x, rad x ≤ R → -δ ≤ β x → c.sec x - c.b < rad x := by
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  apply Quiet.tube (isCompact_rad_le _)
  intro x _
  rcases lt_or_ge (β x) 0 with hx|hx
  · have ht : β x < -0 := by rwa [neg_zero]
    exact (Filter.Tendsto.eventually_lt ((hc.tendsto x).comp tendsto_snd)
      tendsto_fst.neg ht).mono fun _ hlt hge => (hlt.not_ge hge).elim
  · have hg := sub_nonneg.mp ((hs x).nonneg.mp hx)
    have hn : x ≠ 0 := by
      intro e; rw [e, rad_zero] at hg; exact (h.sec_pos 0).not_ge hg
    have ht := (sub_lt_self _ h.b_pos).trans_le hg
    have he := ((h.sec_cd hn).continuousAt.sub continuousAt_const).eventually_lt
      continuous_rad.continuousAt ht
    exact (tendsto_snd.eventually he).mono fun _ hlt _ => hlt

section Trim

variable {n : ℕ} {b : Cartan.Cap} {K : Set (V 4)} {g : V 4 → ℝ} {a t δ : ℝ}

lemma make_box (h : Clean n c) (hle : k ≤ n)
    {β d} (l : Quiet.Future k 1 R d (fun x => β x + a/2) a b K g)
    (al : Quiet.Aligned 1 R b) (ha : 0 < a)
    (hc : Continuous β) (hs : ∀ x, Sign (β x) (rad x - c.sec x)) :
    ∃ δ > 0, (trim R b K g (a/2) δ).Fold k d (sectionRadius c) ∧
      ∀ x, tx 0 x ∈ (trim R b K g (a/2) δ).K → c.sec x - c.b < rad x := by
  obtain ⟨δ, hm, hδ, hlt⟩ := ((narrow h hc hs (10 * R)).and
    (Ioo_mem_nhdsGT (half_pos ha))).exists
  have lc := l.clip (sub_nonneg.mpr hlt.le) hδ.le (by rarith [ha])
  refine ⟨δ, hδ, folded h hle lc al hδ ?_, ?_⟩
  · intro x
    change Sign (β x + a/2 - _ - δ) _
    rw [show β x + a/2 - (a/2 - δ) - δ = β x by rarith]
    exact hs x
  · intro x hx
    obtain ⟨hr, hb⟩ := lc.bottom.mp hx
    exact hm x hr (by rarith [hb])

lemma through (hδ : 0 < δ) (p : V 4) :
    p ∈ K ∧ t ≤ g p ↔
      p ∈ (trim R b K g t δ).K ∧ δ ≤ (trim R b K g t δ).w p := by
  simp only [trim, mem_inter_iff, mem_ofPred, and_assoc]
  exact and_congr_right fun _ => ⟨fun h => ⟨by rarith [h, hδ], by rarith [h]⟩,
    fun h => by rarith [h.2]⟩

lemma sheet (hδ : 0 < δ) (p : V 4) :
    p ∈ K ∧ g p = t ↔
      p ∈ (trim R b K g t δ).K ∧ (trim R b K g t δ).w p = δ := by
  simp only [trim, mem_inter_iff, mem_ofPred, and_assoc]
  exact and_congr_right fun _ => ⟨fun h => ⟨by rarith [h, hδ], by rarith [h]⟩,
    fun h => by rarith [h.2]⟩

end Trim

/-! ## Readout and assembly -/

variable [CurvatureAPI] [SecondAPI] [Static.API] [Quiet.EdgeAPI]

lemma readout {n : ℕ} (h : Clean n c) (hle : k ≤ n) (hk : (2 : ℕ∞ω) ≤ k)
    {d x α} (w : Wrapped (k + 25000) m R (fun θ => c.h.r (0, θ)) d x α)
    (eq : d.pullback x = c.fold) (f : Rule m R)
    (seed : (f.seed c.d).Admissible) :
    Ready k c ⟨m, R, d, x, α⟩ := by
  refine ⟨fun hr => w.of_le hr, eq, ?_⟩
  intro j hj a b K g ok
  have hj' : k ≤ j := by omega
  let u := f.via w.mark w.identity
  let β := α ∘ u.street
  have one := inv_mul_cancel₀ f.mass.ne'
  have l : Quiet.Future k m R d (fun y => α y + a/2) a b K g :=
    ok.future.of_le (Nat.cast_le.mpr hj')
  have af : Quiet.Future k 1 (m⁻¹*R) (f.data c.fold) (fun y => β y + a/2) a
      (u.cap b) (u.chart ⁻¹' K) (g ∘ u.chart) := by
    rw [← one, ← eq, ← f.via_data w.mark w.identity]
    exact u.future hk (nat_finite k).le l
  obtain ⟨δ, hp, fold, hm⟩ := make_box h hle af
    (one ▸ u.aligned l.toLeg ok.aligned) ok.width.1
    (w.smooth.continuous.comp u.street.continuous) (fun y => (w.sign _).trans (f.sign h y))
  let box := trim (m⁻¹*R) (u.cap b) (u.chart ⁻¹' K) (g ∘ u.chart) (a/2) δ
  exact ⟨⟨f.seed c.d, box, f.data c.fold, sectionRadius c⟩, f.street.symm, u.chart, {
    valid := {
      seed := seed
      box := fold
      radius := le_rfl
      sec := bounds h
      inner hy := (h.section_lb _).trans (hm _ hy)
      outer := f.outer h }
    matched := {
      pos := f.mass
      sec _ := rfl
      launch := f.fixed_data _
      fold := f.fixed_data _
      margin := hm _ }
    gamma := f.cd_symm
    gamma_symm := f.cd
    gamma_tail y hy := by simpa only [inv_inv] using! (f.shelf hy).self_of_nhds
    launch := f.back _
    radius := (div_eq_inv_mul R m).symm
    seed_radius := rfl
    shelf := one ▸ shelf u f.mass.le l.radius ok.shelf hk hj'
    psi := u.cd_chart
    psi_symm := u.cd_chart_symm
    psi_tail _ hy := by simpa only [inv_inv] using! (u.chart_tail hy).eq_of_nhds
    time := u.time
    omega _ := rfl
    cone p := by simpa only [inv_inv] using! (u.cone b p).symm
    wedge_iff p := one ▸ wedge_iff u p
    through := through hp
    sheet := sheet hp }⟩

open Attach.Cuts
open scoped Assembly.Target

variable [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage] [Folds]
variable [CoreKit] [CoreClean] [ActualGood] [BaseStation] [LaunchBase]
variable [FoldsOK] [Closed.FoldOpt] [Quiet.Stability] [Quiet.Recolor]
variable [Setup] [Ship] [Portal] [Form] [FormOK] [CenterStation] [WrappedStation] [Star.Centered]

/-- With the station and actual positive-width core, assemble the late-sample
quiet-cap option for ADk3. -/
public theorem issue : Issue where
  ev := by
    have clean : ∀ᶠ i in atTop, Clean Run.r (actual i) :=
      ActualGood.ev.mono fun _ => CoreClean.clean
    have clearance : 0 < ECore.clearance := by
      obtain ⟨_, h⟩ := clean.exists
      have hp : 0 < margin := h.b_pos
      have hd := (lt_min_iff.mp hp).1
      rarith [hd]
    have high := Star.Centered.high
    have hk : afOrder + 25000 + 70 ≤ Run.r := by unfold afOrder; omega
    have ht : afOrder + 25000 + 70 ≤ Target.r + 20000 := hk.trans (Nat.le_add_right _ _)
    have hk' : (2 : ℕ∞ω) ≤ afOrder := by
      exact_mod_cast (show 2 ≤ afOrder by unfold afOrder; omega)
    obtain ⟨_, w₀⟩ := WrappedStation.ready
    have centers := Star.Centered.centers
    have past := CenterStation.centered _ centers
    have wraps := actual_wrapped (by omega) hk clearance (centers.tail.mono fun _ h => h.2)
      (w₀.of_le ht) FormOK.fold
    filter_upwards [clean, centers.tail, past, wraps] with i h launch p hw
    obtain ⟨⟨_, _, _, l, al⟩, _⟩ := p
    obtain ⟨_, _, w, eq⟩ := hw
    obtain ⟨f⟩ := can_rule w.pos w.large l.radius
    have tail : (Run.d i).StaticEnd Portal.d.m Portal.d.R :=
      fun x hx => (launch.2 x (w.large.le.trans hx)).trans (FormOK.launch_end x hx)
    exact ⟨_, readout h (by omega) hk' w eq f
      (f.seed_good launch.1 tail FormOK.pastX FormOK.past_id l al)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.ADS.Star.Cap.issue

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap
