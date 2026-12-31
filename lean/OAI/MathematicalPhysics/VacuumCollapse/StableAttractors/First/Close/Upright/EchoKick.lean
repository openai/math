module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright.Board
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Entry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymCompare

/-!
# Thin-symbol approximation of the kick

The x-derivative component is essentially common to all samples
(up to the dyadic weights). Normalizing the frequency lets us use
ordinary smoothness on compact sets, and use the matching jets
to replace sampled gradients by those of the shadow. The Weyl part
then follows from a formal symmetry up to the explicitly recorded
vertical derivatives of the cutoff.

Main results: `struck` (for high frequencies), `K_off` (otherwise).
Sheet targets in `Board`; used in `Ledger` for energy positivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

attribute [local instance] Run.curr

open scoped Dominance Est StableAttractors.Price

open Set Filter Solve
open Torus (br)
open scoped Matrix.Norms.Elementwise Topology

open DSS (rpd dySym)
open Para (blend)
open Complex (I)

variable [Run]

/-! ## A smoothness bound -/

section
variable {z z' : ℋ Plane} {r : ℋ ℝ}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem derivative_gap (h : Safe z) (h' : Safe z')
    {f : Plane → Y} (hf : COn ⊤ f zone)
    (dz : N.g.Dom (z-z') r) {v : ℋ Plane} (hv : N.g.Dom v 1) :
    N.g.Dom (fderiv ℝ f z v - fderiv ℝ f z' v) r := by
  let F := fderiv ℝ f
  let S := {x | CAt 1 F x}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hx => CAt.ev_nat hx
  have hs : zone ⊆ S :=
    fun _ hx => show CAt 1 F _ from (hf _ hx).fderiv_right
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞)+1 ≤ ⊤ from le_top))
  -- Preserve the comparison (only need constant symbols).
  have g : N.g.Sym 0 (fun _ : ℝ => F z - F z') 0 1 r :=
    Gauge.Sym.compare_smooth (k := 0) (φ := F) (f := fun _ => z) (g := fun _ => z')
      (.const dz) (.const h.dom) (.const h'.dom)
      ho (fun _ h => h) (h.mono hs) (h'.mono hs)
  exact (g.val.eval hv).trans (by dominance only)

end

/-! ## Match the samples -/

@[price_unfold] abbrev error [Trial] (η : ℝ) := powN (-10*η)

variable [Cut] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {w : ℋ Loc} {n : ℋ ℕ}

theorem tiny_gain (hp : Tiny η) : N.g.Dom (powN (-1)) (error η) := by
  unfold error
  dominance only [hp, beta_info, N_facts]

section
variable (h : Tune η s u j x)
include h

/-- Wavelength-scaled metric sample close to shadow. -/
theorem image_match (hn : Above n) :
    Jet 1 freq (freq • imageAt s u x n - (s u).shadow) (error η) := by
  have hx : Jet 1 freq (DSS.low (DSS.level (Para.rear n)) x.2) R := by
    simpa using! (h.duet.low_jet hn.high .atLeft 0).lower (k := 1) (by norm_num)
  have hi : 1 ≤ baseReg := by price only [m_big]
  exact (h.match_wave (by exact_mod_cast hi) hx).mono (by dominance only [h.tiny, N_facts])

/-- Thus metric derivative close to hits. -/
theorem slope_match (hn : Above n) (hw : Hot w) (i : Fin 4) :
    N.g.Dom (rpd i (imageAt s u x n) w.1 - hits s u w.1 i) (error η) := by
  have hr := ((image_match h hn).rpd ge_freq i (k := 0) (by simp)).sup _ hw.x
  refine (((Gauge.Dom.refl (a := freq⁻¹)).smul hr).trans (by dominance only [N_facts])).congr ?_
  evt [(h.data.shadow.jet _ hw.x).uc 1 le_top,
    ((h.hear_full hn.high).jet _ hw.x).uc 1 le_top, ge_freq]
    with vs vi fq
  have hd : DifferentiableAt ℝ (imageAt s u x n) w.1 := vi.diff1
  have hp : 0 < freq := zero_lt_one.trans_le fq
  have hds : DifferentiableAt ℝ (fun y => freq • imageAt s u x n y) w.1 := hd.const_smul freq
  unfold rpd
  rw [show freq • imageAt s u x n - (s u).shadow =
        (fun y => freq • imageAt s u x n y - (s u).shadow y) from rfl,
    pd_sub i hds vs.diff1,
    pd_smul _ (differentiableAt_const _) hd, pd_const, zero_smul, zero_add, smul_sub, smul_sub,
    smul_comm _ freq, inv_smul_smul₀ hp.ne', smul_smul, hits, inv_mul_eq_div]

theorem hits_size (hw : Hot w) (i : Fin 4) : N.g.Dom (hits s u w.1 i) 1 := by
  have hr := (h.data.shadow.rpd ge_freq i).sup _ hw.x
  have hf := (Gauge.Dom.refl (a := freq⁻¹)).smul hr
  simp only [rpd, smul_smul, inv_mul_eq_div] at hf
  exact hf.trans (by dominance only [N_facts])

end

variable {t : ℝ}

abbrev RHit [Trial] (t : ℝ) (s : Book) (u : X 4) (w : Loc) :=
  riseHit (pad t u w) (hits s u w.1)

/-- The normalized spatial derivative of a sample of the principal-symbol
perturbation is close to the response to hits. -/
theorem sampled (h : Tune η s u j x) (spot : Spot t u w) (hn : Above n) (i : Fin 4) :
    N.g.Dom (N0 2 (px i (topAt s u x n)) w - RHit t s u w i) (error η) := by
  let z : ℋ Plane := (pad t u w).z
  let a : ℋ Met := imageAt s u x n
  let z' : ℋ Plane := ((bg u + a) w.1, unitK w)
  have hz' : Safe z' :=
    (h.plus_sound hn.high spot.x).safe.prod (unitK_safe spot.toHot)
  have dz : N.g.Dom (z' - z) (error η) := by
    simp only [z', z, pad, Pi.add_apply, Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
    exact .prodMk (((h.hear_full hn.high).sup _ spot.x).trans (tiny_gain h.tiny)) .zero
  let v : ℋ Plane := (rpd i (bg u) w.1, 0)
  let b : ℋ Plane := (rpd i a w.1, 0)
  let c : ℋ Plane := (hits s u w.1 i, 0)
  have hv : N.g.Dom v 1 :=
    .prodMk (((h.here.background.rpd (.all le_rfl) i).sup _ spot.x).trans (by dominance only))
      .zero
  have hb : N.g.Dom b 1 := .prodMk ((h.hear_grad hn.high i).sup _ spot.x) .zero
  have bc : N.g.Dom (b-c) (error η) := by
    simp only [b, c, Prod.mk_sub_mk, sub_self]
    exact .prodMk (slope_match h hn spot.toHot i) .zero
  have e : N.g.Dom (rise z' (v+b) - rise z (v+b)) (error η) :=
    derivative_gap hz' spot.safe (f := lamp) (fun _ hz => principal_smooth _ hz.1) dz (hv.add hb)
  refine (e.add (spot.safe.lamp_der bc)).congr ?_
  evt [spot.x, spot.safe.mem, hz'.mem, h.px_top_eq hn i, h.image_grad hn i] with hx hz hz' eq grad
  rw [N0, eq w hx, smul_sub, dxPi_scale (g := bg u + a) (w := w) hz'.1,
    dxPi_scale (g := bg u) (w := w) hz.1, grad,
    show ((rpd i (bg u) + rpd i a) w.1, 0) = v+b by simp [v, b]]
  rw [map_add (rise z), map_sub]
  change rise z' (v+b) - (rise z v + rise z b) + (rise z b - rise z c) =
    rise z' (v+b) - rise z v - rise z c
  abel

/-! ## Blend and vertical cutoff -/

section
variable [Trial]

abbrev slot (w : Loc) := pick w.2

abbrev wt (w : Loc) (j : Fin 3) := dySym (slot w j) w

abbrev wtk (w : Loc) (i : Fin 4) (j : Fin 3) :=
  mass w • nk i (dySym (slot w j)) w

abbrev sample (s : Book) (u : X 4) (x : State) (w : Loc) (i : Fin 4) (j : Fin 3) :=
  N0 2 (px i (topAt s u x (slot w j))) w

end

structure Weights (a : ℋ (Fin 3 → ℂ)) (b : ℋ ℝ) : Prop where
  sum : Ev (∑ j, a j = (b : ℂ))
  size (j : Fin 3) : N.g.Dom (a j) 1

theorem wt_ok (hw : Hot w) : Weights (wt w) (chi w) :=
  ⟨.all pick_ultra.self_of_nhds, fun j => (dy_sym hw.x (slot w j)).val⟩

open DSS.Regime (br_facts)

theorem wtk_ok (spot : Spot t u w) (i) : Weights (wtk w i) ((pad t u w).χK i) where
  size j := by
    refine ((Gauge.Dom.refl (a := mass w)).smul
      ((dy_sym spot.x (slot w j)).pd (.inr i) (l := ⊤) le_top).val).trans ?_
    dsimp [mass, DSS.Regime.cap, crisp]
    dominance only [br_facts w]
  sum := by
    have hd : Ev (∀ j, DifferentiableAt ℝ (dySym (slot w j)) w) :=
      Ev.forall_finite.mpr fun j => ((dy_sym spot.x (slot w j)).uc 1 le_top).mono CAt.diff1
    evt [hd, (slow_chi w spot.x).uc 1 le_top] with hd hc
    have e : (fun y => ∑ j, dySym (slot w j) y) =ᶠ[𝓝 w] fun y => Complex.ofRealCLM (chi y) :=
      pick_ultra
    unfold wtk nk
    rw [← Finset.smul_sum, ← pd_sum _ (fun j _ => hd j), pd_congr _ e,
      pd_clm _ _ hc.diff1, ← map_smul, chiK]
    rfl

theorem Weights.replace {a : ℋ (Fin 3 → ℂ)} {b : ℋ ℝ} (wt : Weights a b)
    (h : Tune η s u j x) (spot : Spot t u w) (i) :
    N.g.Dom ((∑ j, a j • sample s u x w i j) - b • RHit t s u w i) (error η) := by
  have d : N.g.Dom (∑ j, a j • (sample s u x w i j - RHit t s u w i)) (error η) := by
    refine Gauge.Dom.sum _ fun j _ => ?_
    exact ((wt.size j).smul (sampled h spot (spot.toHot.chosen j).above i)).trans
      (by dominance only)
  apply d.congr
  evt [wt.sum] with e
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, e]
  simp

theorem px_stiff (h : Tune η s u j x) (spot : Spot t u w) (i) :
    N.g.Dom (N0 2 (px i (stiff s u x)) w - chi w • RHit t s u w i) (error η) := by
  refine ((wt_ok spot.toHot).replace h spot i).congr ?_
  evt [h.spray_top.px_eq i, spot.x] with px hx
  rw [N0, show stiff s u x = blend (topAt s u x) from rfl, px w hx, blend_eq]
  simp only [Finset.smul_sum, smul_comm (_:ℝ) (_:ℂ)]
  rfl

/-! ## The Weyl part -/

abbrev rho (w : Loc) := mass w * mass w ^ (-2:ℝ)

section
variable [Trial]

abbrev stiff_px (s : Book) (u : X 4) (x : State) (w : Loc) :=
  ∑ i, NK 2 (px i (stiff s u x)) i w

abbrev stiff_rx (s : Book) (u : X 4) (x : State) (w : Loc) :=
  ∑ i, NK 2 (rx i (stiff s u x)) i w

abbrev remnant (s : Book) (u : X 4) (x : State) (w : Loc) :=
  rho w • ∑ j, wt w j • skewPart (tailAt s u x (slot w j) (w.1, 0))

abbrev trail (s : Book) (u : X 4) (x : State) (w : Loc) :=
  ∑ i, ∑ j, wtk w i j • sample s u x w i j

end

theorem tail_bound (h : Tune η s u j x) (hw : Hot w) (hn : Above n) :
    N.g.Dom (skewPart (tailAt s u x n (w.1, 0))) freq := by
  have hr := (h.rows_full hn.high).jet _ hw.x
  have ht : N.g.Dom (tailAt s u x n (w.1, 0)) freq := by
    refine (Pulse.sym_tail hr (k := fun _ => 0) (.const .zero) .refl).val.congr ?_
    evt [h.top_tail hn, hw.x] with eq hx
    exact (eq (w.1, 0) hx).2.symm
  exact ht.sub (ht.mono_left (.all (by simp)))

theorem remnant_small (h : Tune η s u j x) (hw : Hot w) :
    N.g.Dom (remnant s u x w) (error η) := by
  unfold remnant rho mass
  est [(wt_ok hw).size, fun j => tail_bound h hw (hw.chosen j).above]
  dominance only [hw.price, U_facts, beta_info, N_facts, h.tiny]

omit [Cut] [Run] in
theorem shuffle (r p : ℝ) (b : ℂ) (A : Staff) :
    (r • b) • (p • A) = (r*p) • b • A := by
  rw [smul_assoc, smul_comm b p, smul_smul]

/-- Normalized form of the skew cancellation in `Kick`. Note `skewPart`
does not include a factor 1/2. The `trail` comes from derivatives of dyadic weights. -/
theorem weyl (h : Tune η s u j x) (hw : Hot w) :
    Ev (rho w • skewPart (soft s u x w) + I • stiff_px s u x w =
      remnant s u x w + I • trail s u x w) := by
  evt [h.Weyl hw] with e
  simp only [stiff_px, NK, ← Finset.smul_sum, smul_comm I (_:ℝ), ← smul_add]
  rw [e, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_comm _ I,
    trail, Finset.sum_comm]
  simp only [wtk, sample, N0, shuffle, ← Finset.smul_sum]

abbrev planeTerm [Trial] (t : ℝ) (s : Book) (u : X 4) (w : Loc) :=
  ∑ i, (pad t u w).χK i • RHit t s u w i

theorem trail_small (h : Tune η s u j x) (spot : Spot t u w) :
    N.g.Dom (trail s u x w - planeTerm t s u w) (error η) := by
  simp only [trail, planeTerm, ← Finset.sum_sub_distrib]
  exact Gauge.Dom.sum _ (fun i _ => (wtk_ok spot i).replace h spot i)

/-! ## Sheet costs -/

section
variable (h : Tune η s u j x) (hw : Hot w)
include hw

theorem crisp_val {a : ℋ (Loc → Staff)} {r : ℋ ℝ} (ha : crisp.S 2 r a) :
    N.g.Dom (N0 2 a w) r :=
  ((Gauge.Dom.refl (a := br w.2 ^ (-2:ℝ))).smul (ha w hw.x).val).trans
    (by dominance only [br_facts w])

theorem crisp_vert {a : ℋ (Loc → Staff)} {r : ℋ ℝ} (ha : crisp.S 2 r a) (i) :
    N.g.Dom (NK 2 a i w) r := by
  refine ((Gauge.Dom.refl (a := rho w)).smul (ha.nk i w hw.x).val).trans ?_
  dsimp only [rho, mass, crisp]
  dominance only [br_facts w]

include h

theorem rx_small : N.g.Dom (stiff_rx s u x w) (error η) :=
  Gauge.Dom.sum _ fun i _ =>
    (crisp_vert hw (crisp_rx h.stiff_full i) i).trans (tiny_gain h.tiny)

theorem sum_split :
    Ev ((∑ i, NK 2 (nx i (stiff s u x)) i w) = stiff_px s u x w + stiff_rx s u x w) := by
  have e : Ev (∀ i, NK 2 (nx i (stiff s u x)) i w =
        NK 2 (px i (stiff s u x)) i w + NK 2 (rx i (stiff s u x)) i w) := by
    refine Ev.forall_finite.mpr fun i => ?_
    evt [(h.stiff_px i w hw.x).uc 1 le_top, (crisp_rx h.stiff_full i w hw.x).uc 1 le_top]
      with hp hr
    rw [show nx i (stiff s u x) = (fun z => px i (stiff s u x) z + rx i (stiff s u x) z)
        from rfl, NK, nk, pd_add _ hp.diff1 hr.diff1, smul_add]
    rfl
  evt [e] with e
  simp only [e, stiff_px, stiff_rx, Finset.sum_add_distrib]

end

omit [Run] in
theorem ksheet [Trial] (s u x w) :
    KSheet s u x w =
      (N0 2 (stiff s u x) w,
       fun i => N0 2 (nx i (stiff s u x)) w,
       fun i => NK 2 (stiff s u x) i w,
       (I/2) • (∑ i, NK 2 (nx i (stiff s u x)) i w) + rho w • soft s u x w) := by
  rw [KSheet, kickSheet, balance, Sheet.weight_add, Sheet.weight_subSheet]
  change balance w 2 _ + _ = _
  rw [left_balance]
  simp [Sheet.sub, rho]

theorem k_cost (h : Tune η s u j x) (hw : Hot w) : N.g.Dom (KSheet s u x w) 1 := by
  have c : crisp.S 2 1 (stiff s u x) :=
    h.stiff_full.mono le_rfl (by dominance only [N_facts])
  have d (i) : crisp.S 2 1 (nx i (stiff s u x)) :=
    (h.stiff_px i).add (crisp_rx c i)
  simp only [ksheet]
  refine sheet_cost (crisp_val hw c) (fun i => crisp_val hw (d i)) (crisp_vert hw c)
    (.add ?_ ?_)
  · est [fun i => crisp_vert hw (d i) i]
    dominance only
  · unfold rho mass
    est [(h.soft_full w hw.x).val]
    dominance only [br_facts w]

/-- Normalized Hermitian part of soft. -/
def noise (r : ℝ) (S : Staff) : Staff :=
  r • S - (1/2 : ℂ) • r • skewPart S

omit [Cut] [Run] in
theorem noise_herm (r S) : star (noise r S) = noise r S := by
  simp only [noise, skewPart, star_smul, star_sub, star_trivial r, star_star,
    smul_sub, Complex.star_def, map_div₀, map_one, map_ofNat]
  module

omit [Cut] [Run] in
theorem noise_eq (r : ℝ) (S P R A T Y : Staff)
    (h : r • skewPart S + I • P = A + I • T) :
    (I/2) • (P+R) + r • S - (noise r S + (I/2) • Y) =
      (I/2) • R + (1/2:ℂ) • A + (I/2) • (T-Y) := by
  rw [noise, show A = _ from (eq_sub_of_add_eq h.symm)]
  module

theorem nx_stiff (h : Tune η s u j x) (spot : Spot t u w) (i) :
    N.g.Dom (N0 2 (nx i (stiff s u x)) w - chi w • RHit t s u w i) (error η) := by
  refine ((px_stiff h spot i).add
    ((crisp_val spot.toHot (crisp_rx h.stiff_full i)).trans (tiny_gain h.tiny))).congr ?_
  evt []
  rw [sub_add_eq_add_sub, N0, N0, ← smul_add]
  rfl

/-- High-frequency kick sheet hits its target. In particular, the
Weyl term from soft and mixed derivatives combines into Hermitian noise +
a term from differentiating the highpass. -/
public theorem struck (h : Tune η s u j x) (spot : Spot t u w) :
    Struck η (pad t u w) (hits s u w.1) (KSheet s u x w) where
  herm := by
    evt [spot.x, h.stiff_star] with hw e
    simp only [ksheet, Sheet.a, N0, star_smul, e w hw]
    rfl
  size := k_cost h spot.toHot
  sym i := h.data.sym.mono fun h j k =>
    congrArg ((len w.1 / freq) • ·) (pd_symm (x := w.1) (.of_forall h.1) i j k)
  bounded := hits_size h spot.toHot
  approx := by
    have hw := spot.toHot
    refine ⟨noise (rho w) (soft s u x w), .all (noise_herm ..), ?_⟩
    simp only [ksheet, thinK, thin, Prod.mk_sub_mk, sub_zero]
    refine sheet_cost ((crisp_val hw h.stiff_full).trans (tiny_gain h.tiny)) (nx_stiff h spot)
      (fun i => (crisp_vert hw h.stiff_full i).trans (tiny_gain h.tiny)) ?_
    have nc : N.g.Dom
        ((I/2) • stiff_rx s u x w + (1/2:ℂ) • remnant s u x w +
         (I/2) • (trail s u x w - planeTerm t s u w)) (error η) := by
      est [rx_small h hw, remnant_small h hw, trail_small h spot]
      dominance only
    refine nc.congr ?_
    evt [weyl h hw, sum_split h hw] with eq es
    rw [es]
    exact (noise_eq _ _ _ _ _ _ _ eq).symm

omit [Run] in
public theorem K_off [Trial] (s u x) {w : Loc} (hw : len w.2 < U) :
    KSheet s u x w = 0 := by
  have hs : stiff s u x =ᶠ[𝓝 w] 0 := blend_off (topAt s u x) hw
  have ht : soft s u x =ᶠ[𝓝 w] 0 := blend_off (tailAt s u x) hw
  have dn (i) : nx i (stiff s u x) w = 0 := (nx_vanish hs i).self_of_nhds
  simp only [ksheet, Pi.zero_apply, smul_zero, add_zero, Finset.sum_const_zero,
    NK, N0, hs.self_of_nhds, ht.self_of_nhds, dn,
    nk_vanish hs, fun i => nk_vanish (nx_vanish hs i) i]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright
