module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Timing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.First

/-!
# Applying the two averaging transformations

First specialize the averaging to the cap (second averaging), whose
high frequencies are just one conjugate pair. The `extra` field during
this averaging will be the plate-slip flow (for cold paths through cap),
or zero for the isolated cap change, `umbrella`.

Apply the first averaging to the scene decomposition for the design.
Use the prescribed slip match. The resulting `Canvas` is sufficient
input for all the deterministic estimates.

The last result, `second_compare`, justifies moving from the first to
the second averaging after startup on cold plate layers in the cap.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

variable {p : BX}

/-! ## Second averaging -/
section

theorem Studio.lift_identity {ι : Type} (s : Studio ι)
    (h : ∀ i, s.v i =ᶠ[𝓝 p] (fun _ => 0)) : s.lift p = p.2 := by
  have hv (i) : s.χ i =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [h i] with q hq
    simp [Studio.χ, prim, hq]
  have he (i) := (hv i).self_of_nhds
  have hd (i j) : dx j (s.χ i) p = 0 :=
    (dirDerivWithin_congr_near (hv i) _).trans (dirDerivWithin_const ..)
  have hpair (i j) : s.pair i j p = 0 := by simp [Studio.pair, diff_eq, hd]
  have hcross (i) : s.cross i p = 0 := by simp [Studio.cross, diff_eq, hd, he]
  have hh (i) : pulse (s.ω i) (s.v i) p = 0 := by
    have := (h i).self_of_nhds
    simp [pulse, play, prim, this]
  have hc : s.chi p = 0 := by simp [Studio.chi, hh]
  simp [Studio.lift, Studio.δ, hc, Studio.echo, Studio.second, pulse, play, prim, hpair, hcross]

variable [Cap.Modulation] {n : ℕ} (C : Cap.Crown n)

def rotor := tinted (fun p => ribbon p.1) C.rotary

def steady (p : BX) := modulate p.1 • C.steady p.2

def spinner (extra : Flow) : Studio Bool where
  modes := Finset.univ
  ω := fun | false => Cap.ν | true => -Cap.ν
  v := fun | false => rotor C | true => conj (rotor C)
  base p := steady C p + extra p

theorem cap_book (p) :
    cap C p = steady C p + (re (play Cap.ν (rotor C) p) + re (play Cap.ν (rotor C) p)) := by
  unfold steady cap Cap.Crown.velocity
  congr 1
  simp only [play, rotor, tinted, smul_comm _ (ribbon _), map_smul, ← smul_add]
  congr 1
  funext i
  rw [two_mul]
  rfl

namespace Spinner

variable {extra : Flow}

theorem high (p) : (spinner C extra).high p =
    star (play Cap.ν (rotor C) p) + play Cap.ν (rotor C) p := by
  have h : wave (- -Cap.ν * p.1) = star (wave (-Cap.ν * p.1)) := by
    rw [neg_mul, star_wave]
  simp only [Studio.high, spinner, Fintype.sum_bool, play, conj, h, star_smul]

theorem old (p) : (spinner C extra).old p = cap C p + extra p := by
  rw [Studio.old, high, map_add, re_star]
  exact (add_right_comm ..).trans (congrArg (· + _) (cap_book C p).symm)

theorem steady_reg : RegularOn (steady C) region :=
  (Cap.Modulation.reg.after RegularOn.id.fst).smul
    (C.reg_steady.comp RegularOn.id.snd (fun _ hp => hp.2))

theorem rotor_reg : RegularOn (rotor C) region :=
  (ribbon_regular.after RegularOn.id.fst).smul
    (C.reg_rotary.comp RegularOn.id.snd (fun _ hp => hp.2))

theorem sound (he : RegularOn extra region) : (spinner C extra).Sound region where
  isOpen := op_region
  ne i _ := by
    have h : Cap.ν ≠ 0 := (cpowN_pos _).ne'
    cases i <;> simp [spinner, h]
  reg_base := (steady_reg C).add he
  reg_v i _ := by
    cases i
    · exact rotor_reg C
    · exact Asymptotic.RegOn.b_star (rotor_reg C)
  real p _ := by rw [high, star_add, star_star, add_comm]

theorem slip (he : RegularOn extra region) (hp : p ∈ region) :
    (spinner C extra).slip p =
      modulate p.1 • Cap.ν⁻¹ • Cap.drift C.rotary p.2 := by
  have hs := sound C he
  have hi : false ∈ (spinner C extra).modes := Finset.mem_univ _
  have hj : true ∈ (spinner C extra).modes := Finset.mem_univ _
  have hv := (hs.reg_v false hi).regAt (op_region.mem_nhds hp)
  rw [hs.slip_sum hp, slipSum_two hi hj rfl (hs.ne _ hi) (fun _ => rfl)
    (by intro k _ _ _; cases k <;> contradiction) hv]
  have hr := ribbon_regular.regAt (x := p.1) univ_mem
  have hc : RegularAt (fun q => ribbon q.1) p := hr.comp RegularAt.id.fst
  have hrot := C.reg_rotary.regAt (Cap.op_bore.mem_nhds hp.2)
  have hzero (j) : dx j (fun q => ribbon q.1) p = 0 :=
    ((HasRegularDerivAlongAt.id (x := p) (v := (0, asymptoticUnitVec j))).fst.after
      ribbon hr).eqn.trans (dirDerivWithin_zero_dir ..)
  refine (kick_tint hc hrot Cap.ν).trans ?_
  rw [ribbon_sq, border_zero hzero, div_eq_mul_inv, mul_smul, add_zero]

theorem new (he : RegularOn extra region) (hp : p ∈ region) :
    (spinner C extra).new p = averaged C p + extra p := by
  rw [Studio.new, slip C he hp]
  change steady C p + extra p + _ = _
  rw [steady, add_right_comm, ← smul_add, C.average _ hp.2]
  rfl

omit [Cap.Modulation] in
private theorem x_one {τ} : PositiveOrderJetBound (pane τ 1) Prod.snd p {x | ‖x‖ ≤ 1} := by
  simpa using pane_x (τ := τ) (p := p) zero_le_one

theorem steady_jet (hp : p ∈ region) :
    JetBound (pane (je (-0.015)) 1) (steady C) p (je 1.01) := by
  exact (((modulate_jet p.1).comp (pane_t (Real.exp_pos _).le)).smul
    ((C.jet_steady p.2 hp.2).comp x_one)).mono (by trop)

theorem rotor_jet (hp : p ∈ region) :
    JetBound (pane (je (-0.015)) 1) (rotor C) p (je 0.9) :=
  ((ribbon_jet p.1).comp (pane_t (Real.exp_pos _).le)).smul_one_left
    ((C.jet_rotary p.2 hp.2).comp x_one)

theorem mode_jet (hp : p ∈ region) (i) :
    JetBound (pane (je (-0.015)) 1) ((spinner C extra).v i) p (je 0.9) := by
  cases i
  · exact rotor_jet C hp
  · exact Asymptotic.CJet.b_star (rotor_jet C hp)

end Spinner

abbrev secondA := je 1.085
abbrev secondB := je (-0.61)

theorem Spinner.price {extra : Flow} (hp : p ∈ region) {r}
    (hr : 1 ≤ r) (hr' : r ≤ dRate)
    (h : JetBound (pane (je (-0.015)) r) extra p (je 1.08)) :
    (spinner C extra).Price p r secondA secondB := by
  let s := spinner C extra
  let P := pane (r * secondB * secondA)⁻¹ r
  have hnr : 0 < r := zero_lt_one.trans_le hr
  have hω (i) : ‖s.ω i‖ = je 1.7 := by
    cases i <;> simp [s, spinner, Cap.ν, je]
  have he : P ⊆ pane (je (-0.015)) r :=
    pane_sub (by trop [hr]) le_rfl hnr
  have hi := he.trans (pane_sub le_rfl hr zero_lt_one)
  have hv (i) := (Spinner.mode_jet (extra := extra) C hp i).mono_set hi
  exact {
    rate := hr
    amplitude := Real.exp_pos _
    primitive := Real.exp_pos _
    small := by trop [hr, hr']
    base := (((Spinner.steady_jet C hp).mono_set hi).add
      (h.mono_set he)).mono (by trop [hr, hr'])
    mode := fun i _ => (hv i).mono (by trop)
    dx := fun i _ j =>
      (Asymptotic.CJet.pane_dx (Asymptotic.CJet.b_prim (hv i) (s.ω i))
        (by trop [hnr]) hnr j).mono (by trop [hr, hr', hω i])
    one := fun i _ => by trop [hω i]
    two := by
      rintro (_|_) _ (_|_) _
      · rw [← two_mul]; trop [hω false]
      · simp [spinner, μ, secondB, je, Real.exp_nonneg]
      · simp [spinner, μ, secondB, je, Real.exp_nonneg]
      · rw [← two_mul]; trop [hω true]
  }

/-! ### Isolated cap -/

theorem cap_jet (hp : p ∈ region) :
    JetBound (box 1) (cap C) p (je 1.01) := by
  have hsub : box 1 ⊆ pane (je (-0.015)) 1 :=
    pane_sub (by trop) le_rfl zero_lt_one
  have hv : JetBound (box 1) (play Cap.ν (rotor C)) p (je 1.01) :=
    (Asymptotic.CJet.b_play ((Spinner.rotor_jet C hp).mono_set hsub) _
      (by intro v hv; trop [hv.1])).mono (by trop)
  rw [funext (cap_book C)]
  exact ((Spinner.steady_jet C hp).mono_set hsub).add_same
    ((Asymptotic.CJet.b_re hv).add_same (Asymptotic.CJet.b_re hv))

private theorem exterior_nhds (hp : p ∈ region) (hz : ‖W‖ < ‖p.2 2‖) :
    ∀ᶠ q in 𝓝 p, C.steady q.2 = (2 * Cap.outer) • asymptoticUnitVec 2 ∧ rotor C q = 0 := by
  have ho : IsOpen {p : BX | ‖W‖ < ‖p.2 2‖} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [op_region.mem_nhds hp, ho.mem_nhds hz] with q hq hz'
  obtain ⟨h1, h2⟩ := C.exterior _ hq.2 hz'
  exact ⟨h1, by rw [rotor, tinted, h2, smul_zero]⟩

theorem cap_exterior (hp : p ∈ region) (hz : ‖W‖ < ‖p.2 2‖) :
    cap C =ᶠ[𝓝 p] (fun q => wind q.1 • asymptoticUnitVec 2) := by
  filter_upwards [exterior_nhds C hp hz] with q hq
  simp [cap_book, steady, hq.1, play, hq.2, wind, modulate, mul_smul]

theorem Spinner.identity (extra : Flow) (hp : p ∈ region) (hz : ‖W‖ < ‖p.2 2‖) :
    (spinner C extra).lift p = p.2 := by
  apply Studio.lift_identity
  intro i
  filter_upwards [exterior_nhds C hp hz] with q hq
  cases i <;> simp [spinner, hq.2, conj]

namespace Spinner
abbrev alone := spinner C (fun _ => 0)

theorem sound_alone : (alone C).Sound region := sound C (.const 0)

theorem price_alone (hp : p ∈ region) :
    (alone C).Price p 1 secondA secondB :=
  price C hp le_rfl (by trop) (.zero (Real.exp_pos _).le)

omit [Cap.Modulation] in
private theorem shift_alone (hp : p ∈ hub) (v : AsymptoticVector3) (hv : ‖v‖ ≤ secondB) :
    offset p v ∈ region := by
  refine ⟨hp.1.1, in_bore ?_⟩
  have ha := (area_shift hp.1.2 (v := v) (by trop [hv])).trans hv
  have hd : area (p.2 + v) - area p.2 < 1 / 4 :=
    col_lt (by norm_num) (by trop [ha])
  exact ((sub_lt_iff_lt_add.mp hd).trans (add_lt_add_right hp.2.1 _)).le.trans (by norm_num)

private theorem stays_alone (hp : p ∈ hub) :
    (p.1, (alone C).lift p) ∈ region :=
  shift_alone hp _ ((price_alone C hp.1).small_δ (sound_alone C)).norm

@[no_expose] def umbrella : Umbrella (cap C) (averaged C) where
  y := (alone C).lift
  reg := (sound_alone C).reg_lift.mono fun _ hp => hp.1
  stays := stays_alone C
  small hp := by
    simp only [Studio.lift, add_sub_cancel_left]
    exact ((price_alone C hp.1).small_δ (sound_alone C)).mono (by trop)
  error hp := by
    have hd := (sound_alone C).discrepancy_bound hp.1 (price_alone C hp.1)
      (fun v hv => ⟨shift_alone hp v hv, price_alone C (shift_alone hp v hv)⟩)
    refine (hd.mono (by trop)).congr ?_
    filter_upwards [op_hub.mem_nhds hp] with q hq
    simp only [discrepancy, alone, old, new C (.const 0) (stays_alone C hq), add_zero]

end Spinner

end

/-! ## First averaging -/
variable [Cap.Modulation] (d : Design)

namespace Design

/-- Unsuppressed plate slip and its valuation size. -/
def plate (x : AsymptoticVector3) := d.slip.S (area x)

def heat (x : AsymptoticVector3) := ‖d.plate x‖

def express (p : BX) : AsymptoticVector3 := d.plate p.2 • asymptoticUnitVec 2

/-- Leading D-slip, with actual width and timing. -/
def signal (p : BX) := (d.shade p) ^ 2 • d.express p

end Design

def Away (p : BX) : Prop := ‖W‖ < ‖p.2 2‖ ∨ p.1 ≤ launch

/-- Decomposition of the field after first averaging, with plate and K slips separated. -/
structure Canvas (U : Flow) where
  reg : RegularOn U near
  f : BX → 𝓡
  flank : Flank f
  wallFlow : Flow
  gust {p : BX} : p ∈ near → Gust p wallFlow
  rem : Flow
  size {p : BX} : p ∈ near → JetBound (box dRate) rem p (je 0.001)
  away {p : BX} : p ∈ near → Away p → JetBound (box dRate) rem p hush
  split {p : BX} : p ∈ near →
    U p = d.back p + d.signal p + f p • asymptoticUnitVec 2 + wallFlow p + rem p

/-! ## The plate match -/

namespace Design

def lamp (p : BX) := emissionTimescale * d.shade p

private theorem lamp_jet (p) : JetBound (box widthRate) d.lamp p ‖emissionTimescale‖ :=
  (JetBound.const _).mul_one_right (d.shade_latch p).jet

theorem film_reg (hp : p ∈ near) : RegularAt d.film p :=
  (d.lamp_jet p).reg.smul ((d.plate_jet p.2 hp.1.2).reg.comp RegularAt.id.snd)

theorem print_slip (hp : p ∈ near) :
    JetBound (box dRate) (fun q => Scene.printSlip d.film q - d.signal q) p hush := by
  have inc : box dRate ⊆ box widthRate := box_sub (by trop) (by trop)
  have hv : JetBound (box dRate) (fun q => d.v q.2) p (‖Ad‖ * ‖kd‖ ^ 5) :=
    ((d.plate_jet _ hp.1.2).mono_ball (by trop)).comp (pane_x (by trop))
  have hb := border_jet ((d.lamp_jet p).mono_set inc) hv
    (fun j => (Asymptotic.CJet.box_dx (d.lamp_jet p) (by trop) j).mono_set inc)
    (freq Label.plate)
  refine (hb.mono (by trop [μ_freq Label.plate])).congr ?_
  filter_upwards [op_near.mem_nhds hp] with q hq
  have fac : (d.lamp q) ^ 2 / freq Label.plate =
    (d.shade q) ^ 2 * (emissionTimescale / (2 * kd)) := by
    rw [lamp, freq, Label.ω_plate]
    have := emissionTimescale_pos.ne'
    field_simp
  change (2 : 𝓡) • kick _ (tinted d.lamp d.v) (conj (tinted d.lamp d.v)) q - _ = _
  rw [kick_tint (d.lamp_jet q).reg (d.plate_jet q.2 hq.1.2).reg,
    fac, mul_smul, d.match_slip _ hq.1.2, signal, express, plate, add_sub_cancel_left]

/-! ## Backdrop in the center -/

theorem back_jet (hp : p ∈ region) :
    JetBound (box 1) d.back p ‖Bd‖ := by
  have hb := (d.bias_jet p).mono_set (box_sub (r := 1) (by trop) (by trop))
  unfold back
  jets [power_jet p 1, cap_jet d.crown hp, hb]
  trop

theorem slide_center (hp : p ∈ long) :
    (fun q => d.back q - slide d.pedestal q.1 • asymptoticUnitVec 2) =ᶠ[𝓝 p]
      (fun q => power q.1 • (cap d.crown q + d.miss q.1 • asymptoticUnitVec 2)) := by
  filter_upwards [d.bias_center (p := p) (by trop [hp.2.2])] with q hq
  rw [back, hq, add_smul, mul_smul (power _), smul_add]
  abel

theorem back_post (hp : p ∈ hub) (ht : -1 ≤ p.1) :
    JetBound (box 1) (fun q => d.back q - cap d.crown q) p hush := by
  refine ((d.bias_post ht
    (by trop [hp.2.2])).smul_one_right (.const_of (norm_asymptoticUnitVec 2).le)).congr ?_
  filter_upwards [power_post ht] with q hq
  rw [back, hq, one_smul, add_sub_cancel_left]

end Design

variable {d} {quiet : Set 𝓡} {V : Flow}

namespace Scene
open Design

variable (c : Scene quiet d.back d.film V)

theorem d_error (hp : p ∈ near) :
    JetBound (box dRate) (fun q => c.dSlip q - d.signal q) p hush :=
  Asymptotic.CJet.b_eq ((c.print_error hp (d.film_reg hp)).add_same (d.print_slip hp)) fun _ =>
    (sub_add_sub_cancel ..).symm

theorem canvas : Nonempty (Canvas d c.studio.new) := by
  obtain ⟨f, hf, hl⟩ := c.flanks
  let E := leftover d.back f c.base
  have inc : box dRate ⊆ box 1 := box_sub (by trop) zero_lt_one
  refine ⟨{
    reg := c.sound.reg_new
    f := f
    flank := hf
    wallFlow := c.kSlip
    gust := c.gust
    rem := fun q => E q + (c.dSlip q - d.signal q)
    size := fun hp =>
      ((hl.size hp).mono_set inc).add_same ((c.d_error hp).mono (by trop))
    away := fun hp h =>
      ((h.elim (hl.exterior hp) (hl.startup hp)).mono_set inc).add_same (c.d_error hp)
    split := ?_
  }⟩
  intro p hp
  unfold Studio.new E leftover
  rw [c.slip_split hp]
  rw [show c.studio.base = c.base from rfl]
  abel

private theorem base_eq (f : BX → 𝓡) (q) :
    c.base q = d.back q + f q • asymptoticUnitVec 2 + leftover d.back f c.base q := by
  rw [leftover, sub_sub, add_sub_cancel]

theorem price (hp : p ∈ near) :
    c.studio.Price p (firstR p.2) firstA firstB := by
  apply c.first_price hp
  obtain ⟨f, hf, hl⟩ := c.flanks
  refine Asymptotic.CJet.b_eq ?_ (c.base_eq f)
  jets [d.back_jet hp.1, hf.size hp, hl.size hp]
  trop

theorem average_error (hp : p ∈ near) :
    JetBound (space (firstR p.2)) (discrepancy c.studio.old c.studio.new c.studio.lift)
      p (firstR p.2 * firstB ^ 2 * firstA) := by
  refine c.sound.discrepancy_bound hp (c.price hp) ?_
  intro v hv
  have hn := near_shift hp (show ‖v‖ ≤ PhysicalExtension.depth by trop [hv])
  refine ⟨hn, ?_⟩
  rw [← firstR_shift hp.1.2 hv]
  exact c.price hn

/-! ## Near-axis conclusion (before averaging) -/

include c in
private theorem compare (hp : p ∈ long) {v : Flow} {f : BX → 𝓡} {M}
    (hv : JetBound (box 1) (fun q => d.back q - v q) p M)
    (hf : JetBound (box 1) f p M)
    (hl : JetBound (space 1) (leftover d.back f c.base) p M) :
    JetBound {u | ‖u‖ ≤ 1} (fun x => V (p.1, x) - v (p.1, x)) p.2 M := by
  have h : JetBound (space 1) (fun q => V q - v q) p M := by
    have g := (Asymptotic.CJet.b_space hf).smul_one_right
      (.const_of (norm_asymptoticUnitVec (2 : Fin 3)).le)
    refine (((Asymptotic.CJet.b_space hv).add_same g).add_same hl).congr ?_
    have ha : IsOpen {q : BX | area q.2 < 1 / 4} :=
      isOpen_lt (by unfold area; fun_prop) continuous_const
    filter_upwards [op_near.mem_nhds (long_near hp),
      ha.mem_nhds (hp.2.1.trans (by norm_num))] with q hq (hq' : area q.2 < _)
    rw [c.interior hq hq'.le, c.base_eq f]
    abel
  simpa using Asymptotic.CJet.b_slice h

include c in
theorem nearAxis : NearAxis V (cap d.crown) (slide d.pedestal) quiet := by
  obtain ⟨f, hf, hl⟩ := c.flanks
  let v (q : BX) := (slide d.pedestal q.1 • asymptoticUnitVec 2 : AsymptoticVector3)
  refine ⟨d.slide_regular.ni, d.slide_size, fun
    {s} hs => (d.slide_zero (p := (s, 0)) hs).self_of_nhds,
      d.slide_before, ?_, ?_, ?_, ?_⟩
  · intro p hp ht
    have hn := long_near hp
    refine c.compare hp (v := v) ?_
      ((hf.startup hn ht).mono
        (by trop)) ((Asymptotic.CJet.b_space (hl.startup hn ht)).mono (by trop))
    refine (JetBound.zero (Real.exp_pos _).le).congr ?_
    filter_upwards [d.slide_center hp, power_early ht] with q hq ht'
    unfold v
    rw [hq, ht', zero_smul]
  · intro p hp _
    have hn := long_near hp
    refine c.compare hp (v := v) ?_
      ((hf.size hn).mono (by trop)) ((Asymptotic.CJet.b_space (hl.size hn)).mono (by trop))
    refine JetBound.congr ?_ (d.slide_center hp)
    jets [power_jet p 1, cap_jet d.crown hp.1, Asymptotic.CJet.box_time (d.miss_jet p.1) 1]
    trop
  · intro p hp ht
    have hn := hub_near hp
    exact c.compare (hub_long hp) ((d.back_post hp ht).mono (by trop))
      ((hf.center hn (by trop [hp.2.2])).mono (by trop)) (Asymptotic.CJet.b_space (hl.size hn))
  · intro p hp ht hq
    have hn := hub_near hp
    exact c.compare (hub_long hp) ((d.back_post hp ht).mono (by trop))
      ((hf.center hn (by trop [hp.2.2])).mono (by trop)) (hl.calm hn hq)

end Scene

/-! ## Hot and cold plate zones -/

abbrev boiling := je 1.08
abbrev peak := ‖Bd‖ * ‖kd‖

namespace Design
variable (d)
variable {x y : AsymptoticVector3}

section Plate
omit [Cap.Modulation]

abbrev cold (x) := d.heat x < boiling

theorem plate_nonneg (hx : x ∈ bore) : 0 ≤ d.plate x :=
  d.slip.nonneg _ (Cap.area_bore hx)

@[scoped trop_rule]
theorem heat_eq (x) : d.heat x = ‖d.plate x‖ := rfl

theorem heat_le (hx : x ∈ bore) : d.heat x ≤ peak :=
  d.slip.size _ (Cap.area_bore hx)

theorem heat_center (hx : area x ≤ 1 / 4) : d.heat x = 0 := by
  have hx' := in_bore (hx.trans (by norm_num))
  simp [heat, plate, d.slip.center _ (Cap.area_bore hx') hx]

theorem cold_center (hx : area x ≤ 1 / 4) : d.cold x :=
  (d.heat_center hx).trans_lt (Real.exp_pos _)

theorem same_heat (hx : x ∈ bore) (hy : y ∈ bore)
    (h : ‖area x - area y‖ < ‖kd‖⁻¹) : d.heat x = d.heat y :=
  d.slip.stable _ (Cap.area_bore hx) _ (Cap.area_bore hy) h

theorem same_heat_shift (hx : x ∈ bore) {v} (hy : x + v ∈ bore)
    (h : ‖v‖ < ‖kd‖⁻¹) : d.heat (x + v) = d.heat x :=
  d.same_heat hy hx ((area_shift hx (by trop [h])).trans_lt h)

theorem heat_peak (hx : x ∈ bore) (h : ‖area x - 1 / 2‖ < ‖kd‖⁻¹) :
    d.heat x = peak :=
  (d.slip.stable _ (Cap.area_bore hx) _ Cap.wall_areas h).trans d.slip.wall

theorem heat_wall (hx : x ∈ bore) (hw : wall x) : d.heat x = peak :=
  d.heat_peak hx (hw.1.trans_lt (by trop))

theorem cold_nonwall (hx : x ∈ bore) (hc : d.cold x) : ¬wall x :=
  fun hw => (d.heat_wall hx hw).not_lt (hc.trans (by trop))

theorem clearance (hx : x ∈ bore) (hc : d.cold x) :
    0 ≤ (1 / 2 - area x) ∧ ‖kd‖⁻¹ ≤ ‖1 / 2 - area x‖ := by
  have hge : ‖kd‖⁻¹ ≤ ‖area x - 1 / 2‖ := le_of_not_gt fun hlt =>
    (d.heat_peak hx hlt).not_lt (hc.trans (by trop))
  have ha : area x ≤ 1 / 2 :=
    hx.2.resolve_right fun h => by trop [hge, h]
  exact ⟨sub_nonneg.mpr ha, by rwa [norm_sub_rev]⟩

theorem collar (hx : x ∈ bore) (hc : d.cold x) :
    area x ≤ 1 / 2 - kd⁻¹ ^ 2 / 100 :=
  le_sub_comm.mp
    (col_lt (d.clearance hx hc).1 (by trop [(d.clearance hx hc).2])).le

theorem bore_cold_shift (hx : x ∈ bore) (hc : d.cold x) {v}
    (hv : ‖v‖ < ‖kd‖⁻¹) : x + v ∈ bore := by
  have h := d.clearance hx hc
  refine in_bore (sub_le_sub_iff_right (area x) |>.mp ?_)
  exact (col_lt h.1
    (((area_shift hx (by trop [hv])).trans_lt hv).trans_le h.2)).le

theorem plate_reg : RegularOn d.plate bore :=
  d.slip.reg.comp (Asymptotic.RegOn.area RegularOn.id) (fun _ hx => hx)

theorem express_reg : RegularOn d.express region :=
  (d.plate_reg.comp RegularOn.id.snd (fun _ hp => hp.2)).smul (.const _)

theorem plate_jet_at (hp : p.2 ∈ bore) (τ) :
    JetBound (pane τ dRate) (fun q => d.plate q.2) p (d.heat p.2) :=
  JetBound.comp (f := fun q : BX => area q.2)
    ((d.slip.jet _ (Cap.area_bore hp)).mono_ball (by trop)) (pane_area hp (by trop))

theorem express_jet (hp : p.2 ∈ bore) (τ) :
    JetBound (pane τ dRate) d.express p (d.heat p.2) :=
  (d.plate_jet_at hp τ).smul_one_right (.const_of (norm_asymptoticUnitVec _).le)

theorem plate_axial (hp : p.2 ∈ bore) :
    HasRegularDerivAlongAt p (0, asymptoticUnitVec 2) (fun q => d.plate q.2) 0 := by
  have h : HasRegularDerivAlongAt p (0, asymptoticUnitVec 2) (fun q => area q.2) 0 :=
    (Asymptotic.CDAt.area HasRegularDerivAlongAt.id.snd).of_eq (by simp [dArea, asymptoticUnitVec])
  exact (h.after d.slip.S (d.slip.reg.regAt (Cap.op_strip.mem_nhds hp))).of_eq
    (dirDerivWithin_zero_dir ..)

end Plate

/-! ## Second studio on cold region -/

def second := spinner d.crown d.express

theorem second_sound : d.second.Sound region :=
  Spinner.sound d.crown d.express_reg

theorem price (hp : p ∈ region) (hc : d.cold p.2) :
    d.second.Price p dRate secondA secondB :=
  Spinner.price d.crown hp (by trop) le_rfl ((d.express_jet hp.2 _).mono hc.le)

omit [Cap.Modulation] in
theorem shift_cold (hp : p ∈ region) (hc : d.cold p.2) {v} (hv : ‖v‖ ≤ secondB) :
    offset p v ∈ region ∧ d.cold (p.2 + v) := by
  have h : ‖v‖ < ‖kd‖⁻¹ := by trop [hv]
  have hy := d.bore_cold_shift hp.2 hc h
  exact ⟨⟨hp.1, hy⟩, (d.same_heat_shift hp.2 hy h).trans_lt hc⟩

theorem second_shift (hp : p ∈ region) (hc : d.cold p.2) :
    (p.1, d.second.lift p) ∈ region ∧ d.cold (d.second.lift p) :=
  d.shift_cold hp hc ((d.price hp hc).small_δ d.second_sound).norm

theorem second_error (hp : p ∈ region) (hc : d.cold p.2) :
    JetBound (space dRate) (discrepancy d.second.old d.second.new d.second.lift)
      p (dRate * secondB ^ 2 * secondA) := by
  refine d.second_sound.discrepancy_bound hp (d.price hp hc) fun v hv => ?_
  have h := d.shift_cold hp hc hv
  exact ⟨h.1, d.price h.1 h.2⟩

end Design

namespace Canvas

variable {U : Flow} (c : Canvas d U)

theorem local_nonwall (hp : p ∈ near) (hw : ¬wall p.2) :
    c.wallFlow =ᶠ[𝓝 p] (fun _ => 0) := by
  filter_upwards [op_near.mem_nhds hp, op_nonwall.mem_nhds hw] with q hq hq'
  simpa [kPrice, gain_out hq'] using (c.gust hq).full.norm

include c in
/-- In post-startup cap region on a cold plate layer, the field in first
coordinates differs little from second studio input. -/
theorem second_compare (hp : p ∈ near) (ht : -1 ≤ p.1)
    (hz : ‖p.2 2‖ ≤ je 50000) (hc : d.cold p.2) :
    JetBound (box dRate) (fun q => U q - d.second.old q) p (je 0.001) := by
  have hl : ‖p.2 2‖ < ‖L‖ := by trop [hz]
  have h : (fun q => U q - d.second.old q) =ᶠ[𝓝 p]
      (fun q => d.bias q • asymptoticUnitVec 2 - (1 - d.shade q ^ 2) • d.express q +
        c.f q • asymptoticUnitVec 2 + c.rem q) := by
    filter_upwards [op_near.mem_nhds hp, power_post ht,
        c.local_nonwall hp (d.cold_nonwall hp.1.2 hc)] with q hq ht' hw
    rw [c.split hq, hw, Design.second, Spinner.old, Design.back, ht', one_smul, Design.signal,
      sub_smul, one_smul]
    abel
  have inc : box dRate ⊆ box 1 := box_sub (by trop) zero_lt_one
  have inc' : box dRate ⊆ box Design.widthRate := box_sub (by trop) (by trop)
  refine JetBound.congr ?_ h
  have he : JetBound (box dRate) d.express p (d.heat p.2) := d.express_jet hp.1.2 _
  jets [(d.bias_post ht hl).mono_set inc, (d.shade_post_loss ht hl).mono_set inc', he,
    (c.flank.center hp hz).mono_set inc, c.size hp]
  trop [show d.heat p.2 < boiling from hc]

end Canvas

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
