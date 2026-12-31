module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Blends
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Dyad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Track
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# Symbol bounds on the upper-frequency operator

We blend local coefficient corrections over `n > Ktop`. At points on
the upper-frequency set the sum locally reduces to a three-point stencil.
Work in an auxiliary symbol class retaining even the full ξ gain per
frequency derivative. There are two order counts:

* Cost `N⁻¹` at order 2 (also on secants), for operator estimates.
* Principal part with one improved physical derivative and subprincipal
  part of order 1; both giving smallness after sacrificing a little order,
  for the energy comparison.

Also here:

* Normalized frequency (`unitK`), here used to estimate the spatial
  derivative of the principal part.
* `Tune.Weyl`: exact subprincipal cancellation from the Einstein identity.
* Operator estimates in ordinary and hybrid Sobolev norms.

For definitions see `Session`, `Ultra`. Stencil calculus in `Blends`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

section

open Solve Filter Topology
open Para (rear blend principalGap lowerGap)
open Torus (br)
open DSS (low dySym)
open DSS.Regime (br_facts)
open scoped Matrix.Norms.Elementwise

/-! ## Normalizing vertical frequency

Data used here and for the energy comparison in `Profile`.
Homogeneity identities for principal and its differential.
`unitK` lies safely away from zero at high frequency.
-/

namespace Upright

abbrev Plane := Mat 4 × X 4
abbrev lamp := Function.uncurry Solve.principal

/-- Derivative of `lamp`. -/
abbrev rise (z : Plane) := dpiField z.1 z.2

@[expose] def zone : Set Plane := {g | Temporal g} ×ˢ {k | k ≠ 0}

section
variable {z : Plane}

theorem lamp_smul (z : Plane) (r : ℝ) : lamp (z.1, r • z.2) = r^2 • lamp z :=
  principal_homo ..

theorem rise_smul (hz : Temporal z.1) (r : ℝ) (v : Mat 4) (e : X 4) :
    rise (z.1, r • z.2) (v, r • e) = r^2 • rise z (v, e) := by
  apply (Tay.der_line ((principal_smooth _ hz).diff le_top) _).unique
  change HasDerivAt (fun s : ℝ => lamp ((z.1, r • z.2) + s • (v, r • e))) _ _
  have h (s : ℝ) : lamp ((z.1, r • z.2) + s • (v, r • e)) =
      r^2 • lamp (z+s • (v, e)) := by
    rw [← lamp_smul]
    congr 1
    exact Prod.ext rfl (by simp [smul_add, smul_comm s r])
  simp_rw [h]
  exact (Tay.der_line ((principal_smooth _ hz).diff le_top) _).const_smul (r^2)

end

abbrev mass (w : Loc) := br w.2

@[expose] def unitK (w : Loc) := (mass w)⁻¹ • w.2

theorem mass_pos (w : Loc) : 0 < mass w := Torus.br_pos _
theorem restore_k (w : Loc) : mass w • unitK w = w.2 :=
  smul_inv_smul₀ (mass_pos w).ne' _

theorem unitK_safe [Cut] [Run] {w : ℋ Loc} (h : Hot w) :
    N.g.Safe {k | k ≠ 0} (unitK w) := by
  obtain ⟨_, hc, hn, hk⟩ := Solve.exists_compact_br 4
  exact (Gauge.Safe.of_compact hc (h.k.mono
    fun l => hk _ ((show 1 ≤ U from DSS.level_one _).trans l))).mono hn

theorem unitK_sym (r : DSS.Regime) {w : ℋ Loc} :
    r.g.Sym ⊤ unitK w (r.cap w) 1 := by
  refine (((r.sym_br w).inv ?_ ?_).smul (r.sym_k w)).mono ?_
  all_goals dominance only [br_facts w]

end Upright

/-! ## Two preliminaries -/

variable [Cut] [Run]

section
omit [Cut] [Run]

variable {g : Met} {z : Loc}
  (ht : Temporal (g z.1)) (hg : DifferentiableAt ℝ g z.1)
include ht hg

theorem pi_px (i) :
    px i (piField g) z = dpiField (g z.1) z.2 (DSS.rpd i g z.1, 0) := by
  change len z.1 • fderiv ℝ (piField g) z (axis (X 4) i, 0) = _
  rw [piField_fderiv ht hg, ← map_smul]
  simp only [Prod.smul_mk, smul_zero]
  rfl

end

omit [Cut] [Run] in
theorem dy_real (n : ℕ) (w : Loc) : star (dySym n w) = dySym n w := by
  cases n <;> simp [dySym, DSS.lowSym]

/-! ## Samples -/

section
omit [Run]
variable [Trial]

/-- The increment at an arbitrary low cutoff (samples use this at the rear). -/
@[expose] def hear (s : Book) (u : X 4) (x : State) (j : ℕ) :=
  wave s u x + low (DSS.level j) x.2

/-- `Para.sample` at the state, i.e. `hear` at rear. -/
abbrev imageAt (s : Book) (u : X 4) (x : State) (n : ℕ) :=
  hear s u x (rear n)

/-- Principal perturbation at sample. Gets blended to yield `stiff`. -/
@[expose] def topAt (s : Book) (u : X 4) (x : State) (n : ℕ) :=
  principalGap (bg u) (imageAt s u x n)

/-- Lower symbol perturbation at sample. Gets blended to yield `soft`. -/
@[expose] def tailAt (s : Book) (u : X 4) (x : State) (n : ℕ) :=
  lowerGap (bg u) (imageAt s u x n)

theorem kick_eq_blend (s u x) :
    kickSymbol s u x = blend (fun n => topAt s u x n + tailAt s u x n) :=
  blend_add ..

omit [Cut] in
theorem run_op {m C : ℝ} {a : PDO.Symb 4} (ha : DSS.Temper m C a)
    (hr : DSS.Ready 4 m 30)
    {v : Bool → Met} (hv : ∀ k, DSS.Has per 30 (v k)) (δ i) :
    run δ i (fun k => DSS.op a (v k)) =
      DSS.op a (run δ i v) :=
  run_diff _ _ (DSS.op a) fun _ => by rw [DSS.op_smul_right, ha.op_sub hr (hv _) (hv _)]

omit [Cut] in
theorem pulse_sub {v w : Met} (hv : COn 2 v {0}ᶜ) (hw : COn 2 w {0}ᶜ) :
    pulse (v-w) = pulse v - pulse w := by
  rw [← sub_add_cancel v w, add_sub_cancel_right, pulse_add _ hw, add_sub_cancel_right]
  exact fun x hx => (hv x hx).sub (hw x hx)

omit [Cut] in
theorem run_pulse {v : Bool → Met} (hv : ∀ k, COn 2 (v k) {0}ᶜ) (δ i) :
    run δ i (fun k => pulse (v k)) =
      pulse (run δ i v) := by
  refine run_diff _ _ pulse fun _ => ?_
  rw [pulse_smul _ _, pulse_sub (hv _) (hv _)]
  exact fun x hx => (hv _ x hx).sub (hv _ x hx)

end

variable {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}
  {n : ℋ ℕ}

theorem Tune.hear_sym (h : Tune η s u j x) (n : ℋ ℕ) :
    Ev ((hear s u x n).Symm) := by
  evt [h.data.sym, h.reg_h] with hw hv
  exact hw.2.2.add (scalar_symm (DSS.low_temp _ (DSS.level_one _)) ok0_30 hv)

namespace Duet

variable (h : Duet η s u j d z)
include h

theorem arena (hn : Ev (freq ≤ DSS.level n)) : Pulse.Arena u d (DSS.level n) := by
  have hg := Ev.and_iff.mp h.gap
  exact ⟨h.here, ⟨hg.1, by dominance only [hg]⟩, by dominance only [hn, N_facts]⟩

theorem clear_sides : Ev (∀ k, Gear.Has per 30 (z k).2) :=
  Ev.forall_finite.mpr fun k => (h.tune k).reg_h.mono fun h => h.2

theorem low_eq (i : Probe) (n : ℋ ℕ) :
    Ev (run d i (fun k => low (DSS.level n) (z k).2) =
        low (DSS.level n) (run d i (fun k => (z k).2))) :=
  h.clear_sides.mono fun hv => run_op (DSS.low_temp _ (DSS.level_one _))
    ok0_30 (fun k => (hv k).2) _ _

theorem low_echo (i : Probe) (n : ℋ ℕ) :
    Ev (Echo (run d i (fun k => low (DSS.level n) (z k).2))) := by
  evt [h.low_eq i n, (h.probe i).reg_h] with he hv
  rw [he, run_snd]
  have b := has_low (hv.2.lower priced) (DSS.level_one n) 10
  exact ⟨b.1, b.2.per⟩

theorem low_jet (hn : Ev (freq ≤ DSS.level n)) (i : Probe) (k : ℕ) :
    Jet (↑k+5) freq (run d i (fun b => low (DSS.level n) (z b).2))
      (R * (DSS.level n / freq)^k) :=
  ((h.X_norm i).low_jet h.level.huge hn k).congr ((h.low_eq i n).mono Eq.symm)

theorem hear_jet (hn : Ev (freq ≤ DSS.level n)) (i : Probe) (k : ℕ) :
    Jet (↑k+5) freq (run d i (fun b => hear s u (z b) n))
      (powN (-1) * (DSS.level n / freq)^k) := by
  unfold hear
  simp only [run_add]
  exact (((h.wave_cost i).jet.lower le_top).mono
    (by dominance only [hn, N_facts])).add
      ((h.low_jet hn i k).mono (by dominance only [hn, N_facts, rad_eq]))

theorem hear_echo (n : ℋ ℕ) (i : Probe) :
    Ev (Echo (run d i (fun k => hear s u (z k) n))) := by
  unfold hear
  simp only [run_add]
  evt [(h.wave_cost i).echo, h.low_echo i n] with hw hl
  exact hw.add hl

theorem hear_pair (hn : Ev (freq ≤ DSS.level n)) :
    PairFull d (DSS.level n) (fun k => hear s u (z k) n) (powN (-1)) := fun i =>
  ⟨h.hear_echo n i, Jet.retune (q := freq) (fun k _ => (h.hear_jet hn i k).lower
    (by exact le_self_add))⟩

theorem run_hear_pulse (hn : Ev (freq ≤ DSS.level n)) (i : Probe) :
    Ev (run d i (fun k => pulse (hear s u (z k) n)) =
      pulse (run d i (fun k => hear s u (z k) n))) := by
  have hr := Ev.forall_finite.mpr fun k => ((h.hear_pair hn).side k).reg 2
  exact hr.mono fun hr => run_pulse hr _ _

theorem hear_pulse (hn : Ev (freq ≤ DSS.level n)) :
    Pulse.Hard d (DSS.level n) (fun k => pulse (hear s u (z k) n)) := by
  intro i
  apply (full_pulse (h.hear_echo n i)
    (fun k => (h.hear_jet hn i k).lower (add_le_add le_rfl (by norm_num)))).congr
  exact (h.run_hear_pulse hn i).mono Eq.symm

theorem rows_pair (hn : Ev (freq ≤ DSS.level n)) :
    PairFull d (DSS.level n) (fun k => Pulse.gapF u (pulse (hear s u (z k) n))) (powN (-1)) :=
  (h.arena hn).gap_pair (h.hear_pulse hn)

end Duet

namespace Tune

variable (h : Tune η s u j x)
include h

theorem hear_full (hn : Ev (freq ≤ DSS.level n)) :
    Full (DSS.level n) (hear s u x n) (powN (-1)) :=
  h.duet.hear_pair hn .atLeft

theorem plus_sound (hn : Ev (freq ≤ DSS.level n)) {y : ℋ (X 4)} (hy : Ev (y ≠ 0)) :
    InBank ((bg u + hear s u x n) y) := by
  refine (h.here.sound_bg hy).perturb (e := -1)
    ((h.here.allowed.and (h.hear_sym n)).mono fun h => h.1.1.add h.2 y) priced ?_
  simp only [Pi.add_apply, add_sub_cancel_left]
  dominance only [(h.hear_full hn).sup y hy, N_facts]

theorem rows_full (hn : Ev (freq ≤ DSS.level n)) :
    Full (DSS.level n) (Pulse.gapF u (pulse (hear s u x n))) (powN (-1)) :=
  h.duet.rows_pair hn .atLeft

open DSS (rpd)

/-- First derivative at cost only `freq`, retaining all further
derivatives at the sample scale. -/
theorem hear_grad (hn : Ev (freq ≤ DSS.level n)) (i : Fin 4) :
    Full (DSS.level n) (rpd i (hear s u x n)) 1 := by
  have f := h.hear_full hn
  refine ⟨(f.rpd (.all (DSS.level_one _)) i).echo, Jet.retune (q := freq) ?_⟩
  intro k _
  apply ((h.duet.hear_jet hn .atLeft k).rpd ge_freq i
    (add_le_add le_rfl (by norm_num))).mono
  dominance only [hn, N_facts]

end Tune

/-- Coefficient gap in wavelength units at sample. -/
abbrev rowsAt [Trial] (s : Book) (u : X 4) (x : State) (n : ℕ) :=
  Pulse.gapF u (pulse (imageAt s u x n))

/-- Sample symbol parts from the `rowsAt`; this also ties in with the telescope
(band of the operator realizes an action by these rows). -/
theorem Tune.top_tail (h : Tune η s u j x) (hn : Above n) :
    Ev (∀ w : Loc, w.1 ≠ 0 →
      topAt s u x n w = rowTwo (rowsAt s u x n w.1) w.2 ∧
      tailAt s u x n w = Pulse.tail (rowsAt s u x n w.1) w.2) := by
  refine Ev.forall_imp.mpr fun w hw => ?_
  evt [h.here.background.reg 2, (h.hear_full hn.high).reg 2, hw,
    (h.here.sound_bg hw).temporal, (h.plus_sound hn.high hw).temporal]
    with cg ch hw ta tb
  exact Pulse.gaps_eq (cg _ hw) (ch _ hw) ta tb w.2

/-! ## Assembled symbol estimates -/

theorem Chosen.lift {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {w : ℋ Loc} (hn : Chosen w n) {r : ℋ ℝ} {v : ℋ (X 4 → Y)}
    (hv : Full (DSS.level (rear n)) v r) :
    N.g.Sym ⊤ (fun y => v y.1) w (crisp.cap w) r :=
  crisp.lift_x ((hv.scale hn.rear_le).jet _ hn.x)

namespace Duet

variable (h : Duet η s u j d z)
include h

private theorem poly_germ (i : Probe) {w : ℋ Loc} (hw : Ev (w.1 ≠ 0)) (hn : Above n) :
    Ev (run d i (fun k => topAt s u (z k) n) =ᶠ[𝓝 w]
          (fun y => rowTwo (run d i (fun k => rowsAt s u (z k) n) y.1) y.2) ∧
        run d i (fun k => tailAt s u (z k) n) =ᶠ[𝓝 w]
          (fun y => Pulse.tail (run d i (fun k => rowsAt s u (z k) n) y.1) y.2)) := by
  have he := Ev.forall_finite.mpr fun k => (h.tune k).top_tail hn
  evt [hw, he]
  have hx : ∀ᶠ y : Loc in 𝓝 w, y.1 ≠ 0 := continuousAt_fst.eventually_ne hw
  constructor
  · filter_upwards [hx] with y hy
    rw [run_apply, run_apply, ← Pulse.run_top]
    simp only [fun k => (he k y hy).1]
  · filter_upwards [hx] with y hy
    rw [run_apply, run_apply, ← Pulse.run_tail]
    simp only [fun k => (he k y hy).2]

theorem spray_top (i : Probe) :
    Spray 2 (powN (-1)) (fun n => run d i (fun k => topAt s u (z k) n)) := by
  intro w n hn
  have hs := Pulse.sym_top (hn.lift (h.rows_pair hn.above.high i)) (crisp.sym_k w)
  exact (hs.mono (by simp only [Real.rpow_two]; exact .refl)).congr
    ((h.poly_germ i hn.x hn.above).mono And.left)

theorem spray_tail (i : Probe) :
    Spray 1 1 (fun n => run d i (fun k => tailAt s u (z k) n)) := by
  intro w n hn
  have hs := Pulse.sym_tail (hn.lift (h.rows_pair hn.above.high i)) (crisp.sym_k w)
    hn.toHot.freq_le
  exact (hs.mono (by dominance only [br_facts w])).congr
    ((h.poly_germ i hn.x hn.above).mono And.right)

theorem spray_kick (i : Probe) :
    Spray 2 (powN (-1))
      (fun n => run d i (fun k => topAt s u (z k) n + tailAt s u (z k) n)) := by
  simp only [run_add]
  exact (h.spray_top i).add
    (fun w n hn => (h.spray_tail i w n hn).mono
      (by dominance only [N_facts, hn.toHot.freq_le, br_facts w]))

/-- Operator symbol at cost `N⁻¹`, even on secants. -/
theorem kick_symbol (i : Probe) :
    rapid.S 2 (powN (-1)) (run d i (fun k => kickSymbol s u (z k))) := by
  simp only [kick_eq_blend, run_blend]
  exact from_crisp (h.spray_kick i).sym

end Duet

open DSS (rpd)

/-- Principal x-derivative at a sample pair. -/
@[expose] def dxPi (g : Met) (i : Fin 4) (w : Loc) :=
  dpiField (g w.1) w.2 (rpd i g w.1, 0)

namespace Upright

omit [Run] [Cut] in
theorem dxPi_scale {g : Met} {w : Loc} (ht : Temporal (g w.1)) (i) :
    mass w ^ (-2:ℝ) • dxPi g i w = rise (g w.1, unitK w) (rpd i g w.1, 0) := by
  rw [Real.rpow_neg (mass_pos _).le, Real.rpow_two, ← inv_pow]
  simpa only [smul_zero] using!
    (rise_smul (z := (g w.1, w.2)) ht (mass w)⁻¹ (rpd i g w.1) 0).symm

omit [Run] [Cut] in
private theorem rise_sym {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : DSS.Regime} {w : ℋ Loc} {a v : ℋ (Loc → Plane)}
    (ha : r.g.Sym ⊤ a w (r.cap w) 1)
    (hv : r.g.Sym ⊤ v w (r.cap w) 1) (hs : r.g.Safe zone (a w))
    {f : Plane → Y} (hf : COn ⊤ f zone) :
    r.g.Sym ⊤ (fun z => fderiv ℝ f (a z) (v z)) w (r.cap w) 1 :=
  ((ha.smooth (g := fderiv ℝ f) (fun _ hz => (hf _ hz).fderiv_right (by simp)) hs).eval hv).mono
    (by dominance only)

end Upright

open Upright in
theorem Chosen.dx_pi {w : ℋ Loc} (hn : Chosen w n) {g : ℋ Met}
    (hg : Full (DSS.level (rear n)) g 1)
    (hs : ∀ {z : ℋ (X 4)}, Ev (z ≠ 0) → InBank (g z))
    (i : Fin 4) (hd : Full (DSS.level (rear n)) (rpd i g) 1) :
    N.g.Sym ⊤ (dxPi g i) w (crisp.cap w) (br w.2 ^ 2) := by
  have h := rise_sym (r := crisp) (a := fun z => (g z.1, unitK z))
    (v := fun z => (rpd i g z.1, 0))
    ((hn.lift hg).prodMk (unitK_sym crisp)) ((hn.lift hd).prodMk (.zero))
    ((hs hn.x).safe.prod (unitK_safe hn.toHot))
    (f := lamp) (fun _ hz => principal_smooth _ hz.1)
  apply (((crisp.sym_br w).pow 2).smul h |>.mono (by dominance only)).congr
  have ht : Ev (∀ z, z ≠ 0 → Temporal (g z)) :=
    Ev.forall_imp.mpr fun _ hz => (hs hz).temporal
  evt [hn.x, ht] with hw ht
  filter_upwards [continuousAt_fst.eventually_ne hw] with y hy
  change _ = Upright.mass y ^ 2 • rise (g y.1, unitK y) (rpd i g y.1, 0)
  rw [← dxPi_scale (ht _ hy), Real.rpow_neg (mass_pos _).le,
    Real.rpow_two, smul_inv_smul₀ (pow_ne_zero _ (mass_pos _).ne')]

namespace Tune

variable (h : Tune η s u j x)
include h

theorem spray_top : Spray 2 (powN (-1)) (topAt s u x) :=
  h.duet.spray_top .atLeft

theorem spray_tail : Spray 1 1 (tailAt s u x) :=
  h.duet.spray_tail .atLeft

theorem px_top_eq (hn : Above n) (i : Fin 4) :
    Ev (∀ w : Loc, w.1 ≠ 0 →
      px i (topAt s u x n) w =
        dxPi (bg u + imageAt s u x n) i w - dxPi (bg u) i w) := by
  refine Ev.forall_imp.mpr fun w hw => ?_
  evt [h.here.background.reg 1, (h.hear_full hn.high).reg 1, hw,
    (h.here.sound_bg hw).temporal, (h.plus_sound hn.high hw).temporal]
      with cg ch hw ta tb
  have dg := (cg _ hw).diff1
  have dv := dg.add (ch _ hw).diff1
  dsimp only [dxPi, imageAt]
  rw [← pi_px ta dg, ← pi_px tb dv]
  unfold px
  rw [← smul_sub]
  exact congrArg (len w.1 • ·) (pd_sub _
    (piField_der tb dv).differentiableAt (piField_der ta dg).differentiableAt)

theorem image_grad (hn : Above n) (i : Fin 4) :
    Ev (rpd i (bg u + imageAt s u x n) =
        rpd i (bg u) + rpd i (imageAt s u x n)) := by
  evt [h.here.background.reg 1, (h.hear_full hn.high).reg 1] with cg ch
  funext y
  simp only [Pi.add_apply, rpd, ← smul_add, imageAt]
  by_cases hy : y = 0
  · simp [hy]
  exact congrArg (len y • ·) (pd_add i (cg _ hy).diff1 (ch _ hy).diff1)

/-- Symbol estimates after x-derivative: lose `N`, not the full sample scale. -/
theorem spray_px (i : Fin 4) :
    Spray 2 1 (fun n => px i (topAt s u x n)) := by
  intro w n hn
  have ge := hn.above.high
  have cost : N.g.Dom (fun [Cur] => (1:ℝ)) (DSS.level (rear n)) := by
    dominance only [ge, N_facts]
  have bg := h.here.background.scale cost
  have dbg := ((h.here.background.rpd (.all le_rfl) i).mono
    (show N.g.Dom (fun [Cur] => (1:ℝ)*1) 1 by dominance only)).scale cost
  have e := h.image_grad hn.above i
  have s₀ := hn.dx_pi bg h.here.sound_bg i dbg
  have s₁ := hn.dx_pi (bg.add ((h.hear_full ge).mono (by dominance only [N_facts])))
    (h.plus_sound ge) i
    ((dbg.add (h.hear_grad ge i)).congr (e.mono Eq.symm))
  apply ((s₁.sub s₀).mono (by dominance only [br_facts w])).congr
  evt [h.px_top_eq hn.above i, hn.x] with he hw
  exact (continuousAt_fst.eventually_ne hw).mono he

theorem stiff_full : crisp.S 2 (powN (-1)) (stiff s u x) := h.spray_top.sym

theorem stiff_px (i) : crisp.S 2 1 (px i (stiff s u x)) :=
  (h.spray_px i).sym.congr ((h.spray_top.px_eq i).mono fun h w hw => (h w hw).symm)

theorem soft_full : crisp.S 1 1 (soft s u x) := h.spray_tail.sym

private theorem trade {a : ℋ (ℕ → Loc → Staff)} {t : ℝ} (ha : Spray t 1 a) :
    crisp.S (t+slack) (powN (-100*η)) (blend a) :=
  Spray.sym (fun w n hn => (ha w n hn).mono
    (by dominance only [N_facts, U_facts, beta_info, hn.toHot.price, h.tiny]))

private theorem sharp :
    Sharp rapid (2+slack) (powN (-100*η)) (stiff s u x) :=
  crisp_sharp
    (h.stiff_full.mono (by price only [beta_info])
      (by dominance only [N_facts, h.tiny, beta_info]))
    (fun i => (h.trade (h.spray_px i)).congr
      ((h.spray_top.px_eq i).mono fun h w hw => (h w hw).symm))

theorem reality :
    Ev (∀ n, Ktop < n → Reality per (topAt s u x n) ∧ Reality per (tailAt s u x n)) := by
  refine Ev.forall_imp.mpr fun n hn => ?_
  evt [h.here.background.echo, (h.hear_full (Above.high hn)).echo] with hg hv
  have hs : Echo (bg u + imageAt s u x n) := hg.add hv
  exact ⟨hs.principal.sub hg.principal,
    ((hg.leftSub hs).add (hg.leftZero hs)).sub ((hg.leftSub hg).add (hg.leftZero hg))⟩

/-- Estimate for coercivity comparison, with improved first derivatives.
Also reality and echo condition. -/
theorem stiff_symbol :
    Sharp rapid (2+slack) (powN (-100*η)) (stiff s u x) ∧
    Ev (Reality per (stiff s u x)) :=
  ⟨h.sharp, h.reality.mono fun h => blend_reality _ (fun n hn => (h n hn).1)⟩

/-- Subprincipal estimate for coercivity comparison.
Also reality and echo condition. -/
theorem soft_symbol :
    rapid.S (1+slack) (powN (-100*η)) (soft s u x) ∧
    Ev (Reality per (soft s u x)) :=
  ⟨from_crisp (h.trade h.spray_tail),
    h.reality.mono fun h => blend_reality _ (fun n hn => (h n hn).2)⟩

theorem top_symmetry :
    Ev (∀ n, Ktop < n → ∀ w : Loc, w.1 ≠ 0 →
      Commutes (topAt s u x n w) ∧ star (topAt s u x n w) = topAt s u x n w) := by
  refine Ev.forall_imp.mpr fun n hn =>
    Ev.forall_imp.mpr fun w hw => ?_
  evt [(h.here.sound_bg hw).temporal, (h.plus_sound (Above.high hn) hw).temporal] with ta tb
  unfold topAt principalGap imageAt
  constructor
  · intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply, principal_commutes _ ta, principal_commutes _ tb]
  · rw [star_sub, principal_star _ ta, principal_star _ tb]

theorem kick_commutes :
    Ev (∀ w : Loc, w.1 ≠ 0 → Commutes (kickSymbol s u x w)) := by
  evt [h.top_symmetry] with ht
  intro w hw i j
  rw [kick_eq_blend, blend_eq, Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  have h : Commutes (tailAt s u x (pick w.2 r) w) := Pulse.lower_commutes _ _ _ _
  simp only [Matrix.smul_apply, Pi.add_apply, Matrix.add_apply]
  rw [(ht _ (pick_large w.2 r) w hw).1 i j, h i j]

theorem stiff_star :
    Ev (∀ w : Loc, w.1 ≠ 0 → star (stiff s u x w) = stiff s u x w) := by
  evt [h.top_symmetry] with ht
  intro w hw
  change star (blend (topAt s u x) w) = blend (topAt s u x) w
  rw [blend_eq, star_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [star_smul, dy_real, (ht _ (pick_large w.2 r) w hw).2]

end Tune

/-! ## The exact Weyl-subprincipal cancellation

In `soft + i/2 ∂ξ∂x stiff` we need only the skew-Hermitian part.
Here temporarily compute with ∂x = `px` (holding relative frequency fixed);
the cost of putting back the radial-frequency term is lower. The Einstein
identity cancels between `soft` and differentiating the coefficients in
`stiff`. What's left, besides the order-zero row, is differentiating the
dyadic cutoffs themselves. -/

open Tay

@[expose] def skewPart (m : Staff) : Staff := m - star m

section
omit [Cut] [Run]

variable {g : Met} {y : X 4}

private theorem diff_der {V W Z : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : V × W → Z} {v : V} {w : W} (hf : CAt ⊤ f (v, w)) (d : V × W) :
    DifferentiableAt ℝ (fun k => fderiv ℝ f (v, k) d) w := by
  have h : CAt 1 (fderiv ℝ f) (v, w) :=
    ContDiffAt.fderiv_right hf
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞)+1 ≤ ⊤ from le_top))
  exact (h.diff1.comp w (f := fun k => (v, k))
    ((differentiableAt_const _).prodMk differentiableAt_id)).clm_apply
      (differentiableAt_const _)

private theorem dx_diff (ht : Temporal (g y)) (i : Fin 4) (ξ : X 4) :
    DifferentiableAt ℝ (fun k => dxPi g i (y, k)) ξ :=
  diff_der (principal_smooth ξ ht) (rpd i g y, 0)

private theorem one_star (ht : Temporal (g y)) (ξ : X 4) :
    skewPart (Complex.I • rowOne (Tay.d (atx g y)) ξ) =
      -(Complex.I • ∑ i, pd i (fun k => dxPi g i (y, k)) ξ) := by
  rw [skewPart, star_smul, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add,
    ← smul_add, first_coeff_at ht, smul_neg]
  rfl

private theorem lower_skew {h : Met}
    (tg : Temporal (g y)) (th : Temporal ((g+h) y))
    {a : Fin 4 → Loc → Staff}
    (e : ∀ i k, a i (y, k) = dxPi (g+h) i (y, k) - dxPi g i (y, k)) (ξ : X 4) :
    skewPart (lowerGap g h (y, ξ)) +
        Complex.I • (∑ i, pd i (fun k => a i (y, k)) ξ) =
      skewPart (lowerGap g h (y, 0)) := by
  have add (u v : Staff) : skewPart (u+v) = skewPart u + skewPart v := by
    unfold skewPart; rw [star_add]; abel
  have sub (u v : Staff) : skewPart (u-v) = skewPart u - skewPart v := by
    unfold skewPart; rw [star_sub]; abel
  have dz b : rowOne b 0 = 0 := by simp [rowOne]
  rw [Pulse.lower_coeff, Pulse.lower_coeff, dz, dz, sub_self, smul_zero, zero_add, add, smul_sub,
    sub, one_star tg, one_star th]
  have dp (i) : pd i (fun k => a i (y, k)) ξ =
      pd i (fun k => dxPi (g+h) i (y, k)) ξ - pd i (fun k => dxPi g i (y, k)) ξ := by
    simp only [e]
    exact pd_sub _ (dx_diff th _ _) (dx_diff tg _ _)
  simp only [dp, Finset.sum_sub_distrib, smul_sub]
  abel

end

namespace Tune

variable (h : Tune η s u j x) {w : ℋ Loc}
include h

private theorem sample_skew (hn : Chosen w n) :
    Ev (skewPart (tailAt s u x n w) +
        Complex.I • (∑ i, nk i (px i (topAt s u x n)) w) =
      skewPart (tailAt s u x n (w.1, 0))) := by
  have hd := Ev.forall_finite.mpr fun i =>
    ((h.spray_px i w n hn).uc 1 le_top).mono CAt.diff1
  have he := Ev.forall_finite.mpr fun i => h.px_top_eq hn.above i
  evt [hd, he, hn.x, (h.here.sound_bg hn.x).temporal,
    (h.plus_sound hn.above.high hn.x).temporal] with hd he hw tg th
  simp only [nk, fun i => pd_inr i (hd i)]
  exact lower_skew tg th (fun i k => he i (w.1, k) hw) w.2

private theorem nk_stencil (hw : Hot w) (i : Fin 4) :
    Ev (nk i (px i (stiff s u x)) w =
      ∑ j : Fin 3, let m := pick w.2 j
                   nk i (dySym m) w • px i (topAt s u x m) w +
                   dySym m w • nk i (px i (topAt s u x m)) w) := by
  have hd := Ev.forall_finite.mpr fun j =>
    ((h.spray_px i w _ (hw.chosen j)).uc 1 le_top).mono CAt.diff1
  have dy := Ev.forall_finite.mpr fun j =>
    ((dy_sym hw.x (pick w.2 j)).uc 1 le_top).mono CAt.diff1
  evt [hd, dy, hw.x, h.spray_top.px_eq i] with hd dy hx he
  have eq : px i (stiff s u x) =ᶠ[𝓝 w] blend (fun n => px i (topAt s u x n)) :=
    (continuousAt_fst.eventually_ne hx).mono he
  dsimp only [nk]
  rw [pd_congr _ (eq.trans (blend_stencil _ _)), pd_sum]
  · exact Finset.sum_congr rfl (fun j _ => pd_smul _ (dy j) (hd j))
  · exact fun j _ => (dy j).smul (hd j)

/-- Subprincipal cancellation identity. -/
theorem Weyl (hw : Hot w) :
    Ev (skewPart (soft s u x w) + Complex.I • (∑ i, nk i (px i (stiff s u x)) w) =
      ∑ j : Fin 3,
        let m := pick w.2 j
        dySym m w • skewPart (tailAt s u x m (w.1, 0)) +
        Complex.I • (∑ i, nk i (dySym m) w • px i (topAt s u x m) w)) := by
  evt [Ev.forall_finite.mpr (h.nk_stencil hw),
    Ev.forall_finite.mpr (fun j => h.sample_skew (hw.chosen j))] with he hc
  have es : soft s u x w = blend (tailAt s u x) w := rfl
  dsimp only
  rw [es, blend_eq]
  simp only [he]
  conv_lhs =>
    lhs
    rw [skewPart, star_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun (i : Fin 4) (j : Fin 3) =>
      nk i (dySym (pick w.2 j)) w • _ + _), Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hc j, Finset.sum_add_distrib, ← Finset.smul_sum, star_smul, dy_real, ← smul_sub,
    smul_add, smul_add, smul_comm (dySym _ w) Complex.I]
  unfold skewPart
  abel

end Tune

end

/-! ## Operator estimates -/

open Solve
open scoped Matrix.Norms.Elementwise

variable [Cut] [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}
  {t : ℝ} {r : ℋ ℝ} {v w : ℋ Met}

theorem Tune.kick_order (h : Tune η s u j x) :
    MatOrder 2 (powN (-1)) (kickSymbol s u x) where
  sym := h.duet.kick_symbol .atLeft
  reality := by
    evt [h.stiff_symbol.2, h.soft_symbol.2] with a b
    exact a.add b

theorem Duet.slope_order (h : Duet η s u j d z) :
    MatOrder 2 (powN (-1)) (fd d (kickSymbol s u (z true)) (kickSymbol s u (z false))) where
  sym := h.kick_symbol .slope
  reality := by
    evt [(h.tune true).kick_order.reality, (h.tune false).kick_order.reality] with a b
    exact (a.sub b).smul _

omit [Cut] in
private theorem reg20 (ht : 100 ≤ t) (hv : F (t+1) 1 v r) :
    Ev (Gear.Has per 20 v) :=
  (hv.hi.lower (by price)).has

/-- Exchange one level for a factor of N in the hybrid norm. -/
theorem MatOrder.trade {a : ℋ (Loc → Staff)}
    (ha : MatOrder 2 (powN (-1)) a)
    (ht : 100 ≤ t) (hv : F (t+1) 1 v r) :
    F t 0 (op a v) r := by
  constructor
  · apply (ha.bound ok2_20 (reg20 ht hv) (hv.middle (by price) (by price))).mono
    dominance only [N_facts]
  · apply (ha.bound ok2_20 (reg20 ht hv) (hv.hi.lower priced)).mono
    dominance only [N_facts]

namespace Tune

theorem kick_add (h : Tune η s u j x)
    (hv : Ev (Gear.Has per 30 v)) (hw : Ev (Gear.Has per 30 w)) :
    Ev (kick s u x (v+w) = kick s u x v + kick s u x w) :=
  h.kick_order.op_add ok2_30 hv hw

theorem kick_symm (h : Tune η s u j x)
    (hv : Ev (v.Symm)) :
    Ev ((kick s u x v).Symm) := by
  evt [h.kick_commutes, hv] with hk hv
  exact op_symm hk hv

theorem kick_bound (h : Tune η s u j x)
    (hreg : Ev (Gear.Has per 20 v)) (hv : H (t+2) v r) :
    H t (kick s u x v) (r * powN (-1)) :=
  h.kick_order.bound ok2_20 hreg hv

theorem kick_F (h : Tune η s u j x)
    (ht : 100 ≤ t) (hv : F (t+1) 1 v r) :
    F t 0 (kick s u x v) r :=
  h.kick_order.trade ht hv

end Tune

namespace Duet

/-- Frozen error from changing operator in a comparison of two solutions.
Only the second solution needs the full bound. -/
theorem change (h : Duet η s u j d z)
    (ht : 100 ≤ t) (hv : Ev (Gear.Has per 20 v)) (hw : F (t+1) 1 w r) :
    F t 0 (fd d (kick s u (z true) v) (kick s u (z false) w) -
      kick s u (z true) (fd d v w)) r := by
  apply (h.slope_order.trade ht hw).congr
  evt [(h.tune true).kick_order.diff_op (h.tune false).kick_order ok2_20 d hv
    (reg20 ht hw)] with h
  exact (sub_eq_iff_eq_add'.mpr h).symm

theorem kick_F (h : Duet η s u j d z)
    (ht : 100 ≤ t)
    {v : ℋ (Bool → Met)} (hv : ∀ i, F (t+1) 1 (run d i v) r)
    (i : Probe) :
    F t 0 (run d i (fun k => kick s u (z k) (v k))) r := by
  cases i with
  | atLeft => exact (h.tune false).kick_F ht (hv .atLeft)
  | atRight => exact (h.tune true).kick_F ht (hv .atRight)
  | slope =>
    exact ((h.change ht (reg20 ht (hv .atRight)) (hv .atLeft)).add
      ((h.tune true).kick_F ht (hv .slope))).congr (.all (sub_add_cancel _ _))

end Duet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
