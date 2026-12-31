module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism.Peel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver

/-!
# Tune a packet for the whole correction process
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism.Desk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

-- Internal lemmas, fixed collection of optical toolbox assumptions.

set_option linter.unusedSectionVars false

section
open ZoomCalc
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]
open Tuning Plate Avg Lucid

/-! ## The grammars

`full` would be for solving on a stack; `frame` is its specialization
for the lone tone clock. `hue` and `fade` are optical membership
before and after the packet; tinting uses backdrop `ether`.
-/

abbrev Cases := Score.Cases Unit Unit
abbrev shading (f : V → OP Key) : Cases → GO tune.key :=
  fun b => only axis (f b.2)
variable (d : Desk) (l : ℕ)

abbrev ether : Ether Unit Unit := light d.page d.scene (angle d.y l)

abbrev hall : Score.Hall (Tag d.y) Unit Unit :=
  ⟨run d.y, 0, d.rate, d.rate, d.s 1000, fun _ => fullBand, d.ether l⟩

abbrev full := (d.hall l).opt (d.hum l)
abbrev frame := alone axis (d.full l)
abbrev hue n (f : V → OP Key) := (d.frame l).G n (fun b => f b.2)
abbrev black := fun n => ((d.film l).silent d.ground).raise (ι := tune.key) n
variable [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory]

variable [FilterTheory] [TransferTheory] [ElemTheory] [IntegrationTheory] [LucidTheory]

lemma wide {r} (hr : 0 ≤ r) : Wide r fullBand := fun _ hz _ hu => port _ hz (disc_anti hr hu)
lemma see : See d.page fullBand := ⟨wide (by change 0 ≤ d.s _; prismprice d.y []), fun _ h => h⟩
lemma fluid : (d.ether l).Fluid := Prism.fluid d.cone

lemma ok_hall : (d.hall l).OK where
  down := run_down
  pos := by change 0 < d.s _; prismprice d.y []
  le_w := by change d.s _ ≤ d.rate; prismprice d.y []
  le_ow := by change d.s _ ≤ d.rate; prismprice d.y []
  lambda _ := .zero
  fluid := d.fluid l
  covers := covers (by change d.s _ ≤ d.rate; prismprice d.y [])
  wide _ := d.room.wide
  momentum _ _ hz := (ExactPrice.price hz).mono (by change -(d.rate/_) ≤ _; prismprice d.y [])

lemma licensed_hall (hl : l ≤ d.y.steps) : (d.film l).Hall (d.hall l) where
  licensed := d.licensed hl
  ok := d.ok_hall l
  see _ := d.see
  covers := covers le_rfl
  factors := ⟨angle d.y l, (schedule d.y hl).1, fun i hi => by
    change d.badge.aperture i < _
    rw [d.apertures]; prismprice d.y [show (i:ℕ)+1 ≤ l from hi], fun _ h _ => h⟩
  w := le_rfl
  ow := le_rfl
  gain := le_rfl
  lambda _ := .zero

abbrev invLift := Lifts (fun z : Site => (d.g (z.1 ()) z.2)⁻¹)

lemma ether_Q (hl : l ≤ d.y.steps) (h : d.invLift) :
    d.ether l (fun _ z => d.Qc z.1 z.2) := by
  refine light_of_uniform (w := w d.y) (fun _ => ⟨?_, ?_⟩)
    (by change _ ≤ d.s _; prismprice d.y [])
    (by prismprice d.y [schedule d.y hl])
  · have id : Lifts (fun x : Screen => x) := LiftsOn.id
    have m := (id.fst.pair id.snd.fst).post h
    exact (LiftsOn.sum (s := Finset.univ) fun i _ => (id.snd.snd.apply i).mul ((m.mulVec id.snd.snd).apply i)).ofK
  · exact fun z _ hu hd => (d.Q_hol z hu hd).ofK

abbrev extP (_ : Unit) (z : Screen) : KC :=
  Pad.pad (w d.y) (Function.uncurry d.P) (z.1 (), z.2)

lemma extP_eq (b : Unit) (v : V) {z} (hz : z ∈ fullBand) :
    d.extP b (v, z) = d.Pc v z :=
  congrArg KC.ofK (Pad.pad_eq (P := Function.uncurry d.P)
    d.ok.dilate d.ok.film.lifts d.ok.film.width_pos hz)

lemma ether_P (hl : l ≤ d.y.steps) : d.ether l d.extP := by
  have h := Pad.pad_uniform d.ok.film.width_pos d.ok.film.lifts d.ok.film.hol
  refine light_of_uniform (w := 2*w d.y) (fun _ => ⟨?_, ?_⟩)
    (by change _ ≤ d.s _; prismprice d.y [])
    (by prismprice d.y [schedule d.y hl])
  · have id : Lifts (fun u : Screen => u) := LiftsOn.id
    exact (((id.fst.apply ()).pair id.snd).post h.lifts).ofK
  · intro z _ hu hd
    refine (h.hol (z.1 (), z.2) ((hu.fst.apply ()).pair hu.snd) ?_).ofK
    intro _ ht; rw [disc_prod]; exact ⟨(hd ht).fst.apply (), (hd ht).snd⟩

lemma ether_sub {f g} (h : d.ether l f) (k : d.ether l g) : d.ether l (f-g) :=
  fun b => ⟨⟨(h b).global_width.lifts.sub (k b).global_width.lifts,
    fun z => ((h b).global_width.hol z).sub ((k b).global_width.hol z)⟩,
    fun _ hu i j a b' c => ((h b).along _ hu i j a b' c).sub ((k b).along _ hu i j a b' c)⟩

abbrev lead (b : Cases) := d.Qc b.2
abbrev feed (p : d.Program) (b : Cases) := d.H p b.2

lemma lead_price (b) {z} (hz : z ∈ fullBand) : Price 0 (d.lead b z) := (d.Q_price _ hz).ofK

namespace Heard
variable {d l} {p} (h : d.Heard l p)
include h

/-- Hamiltonian input is admissible for the series solver. -/
lemma start (hi : d.invLift) (m : (d.frame l).Master) :
    (d.frame l).Start d.lead (d.feed p) where
  lead b _ _ := congrFun (d.H0 ..) _
  price b _ hz := (d.lead_price b hz).mono (neg_nonpos.mpr d.room.pos.le)
  ok n hn := by
    have f := d.fluid l
    have q := d.ether_Q l h.le hi
    change tint (d.ether l) (d.hum l n) (fun _ => fullBand)
      (shading fun v => d.H p v n)
    have tp (n) (ne : n ≠ 0) (b) : Raw.Above fullBand (tariff n)
        (shading (fun v => d.H p v n) b) :=
      fun _ hz => h.tariff_H _ _ _ hz ne
    induction n using casesGrade with
    | zero =>
      simp only [H0]
      exact tint_like f (d.hum_one balance_zero) q (fun _ _ _ _ => rfl)
        (fun b _ hz => d.lead_price b hz)
    | init =>
      refine tint_like f (d.hum_one balance_initial) (d.ether_sub l (d.ether_P l h.le) q)
        ?_ (tp _ (MI.basis_ne_zero _))
      simp only [HP]
      intro b θ z hz
      exact congrArg (· - d.lead b z) (d.extP_eq _ _ hz).symm
    | pair i =>
      refine tint_quad f (fun _ hu => hu.good) (fun _ z => d.N p i z.2)
        (h.humN i) ?_ (tp _ (pair_ne_zero _))
      simp only [HN]; intros; rfl
    | voice i c =>
      refine tint_quad f (fun _ hu => hu.good) (fun _ z => d.W p i c (z.1 axis) z.2)
        (h.humW i c) ?_ (tp _ (MI.basis_ne_zero _))
      simp only [HW]; intros; rfl
    | other n hr =>
      simp only [d.Hr _ _ hr]
      exact m.zero hn

end Heard

/-! ## Extracting consequences of optical membership -/

abbrev wideHue := ∀ ⦃n f⦄, n ∈ run d.y → d.hum l n f → ∀ b, UniformZ d.rate (f b)
abbrev link := DSL.Link (run d.y) seat.packet.pre seat.packet.post (d.hum l) (d.black l)

namespace hue

variable {d l} {n} {f} (h : d.hue l n f)
include h

lemma tinted : tint (d.ether l) (d.hum l n) (fun _ => fullBand) (shading f) := h

abbrev clocks (θ : Θ) : Clocks tune.key := reel axis θ
lemma view (v θ z) : shading f ((), v) (clocks θ, z) = f v (θ, z) := by
  rw [shading, only]
  simp [clocks, reel_apply]

lemma off (v θ θ') {z} (hz : z ∈ fullBand) (hx : z.1 ∉ d.air l) :
    f v (θ, z) = f v (θ', z) := by
  rw [← h.view, ← h.view]
  exact h.tinted.eqAt hz hz (fun _ _ => rfl)
    (fun _ hg => hg.mute (z := (v, z.1)) hx _ _)

lemma smooth_zero (hw : d.wideHue l) (hn : n ∈ run d.y) :
    d.smooth fun v z => f v (0, z) where
  lifts := (h.tinted.lifts ()).comp (.pair (.const 0) .id) (fun _ hz => hz)
  hol z hz γ ga gd := by
    refine h.tinted.arc (b := ()) ((Arc.const 0).pair ga)
      (fun _ ht => d.room.wide _ hz (gd ht).snd) ?_ ?_
    · exact fun _ hc => ((hc ()).global_width.hol z) ga (fun _ ht =>
        disc_anti (by change d.s _ ≤ _; prismprice d.y []) (gd ht))
    · intro g hg
      exact ((hw hn hg ()).hol (0, z.1, z.2.1)) ((Arc.const 0).pair (ga.fst.pair ga.snd.fst))
        (fun _ ht => by
          rw [disc_prod, disc_prod]
          exact ⟨mem_disc_self, (gd ht).fst, (gd ht).snd.fst⟩)
end hue

abbrev fade n (g : V → OH) := tint (d.ether l) (d.black l n)
  (fun _ => fullBand) (shading (fun v => inert (g v)))

lemma shift {n} {g : V → OH} (hl : d.link l) (hn : n ∈ run d.y)
    (h : d.hue l n (fun v => inert (g v))) : d.fade l n g :=
  toSlower hl hn h.tinted fun _ _ _ _ _ _ => rfl

namespace fade
variable {d l} {n} {f} (h : d.fade l n f)
include h

lemma vanish (hu : balance n ≠ 0) (v : V) {z} (hz : z ∈ fullBand) : f v z = 0 := by
  refine tint.zeroAt h (b := ((), v)) (θ := 0) hz ?_
  rintro _ ⟨g, ⟨_, hg⟩, rfl⟩
  rw [hg (neg_ne_zero.mpr hu)]
  rfl

/-- After eliminating the tone clock we recover sharp width
along the target shell. -/
lemma path (hl : l ≤ d.y.steps) {z} (hz : z ∈ square) :
    Hol (fun u => f (d.path u).1 (d.path u).2) (d.box (angle d.y l) z) := by
  have ha := d.angle_mem hl
  intro γ ga gd
  refine tint.arc h (b := ()) ((Arc.const 0).pair (d.path_hol ha hz.2 ga gd))
    (fun _ ht => d.test_mem _ (sphere_exact (gd ht).2.2)) ?_ ?_
  · exact fun _ hc => d.path_key ha hz.2 (hc ()) ga gd
  · rintro _ ⟨g, ⟨hg, _⟩, rfl⟩
    exact ((hg ()).hol z.1) ga.fst (fun _ ht => (gd ht).1)
end fade

lemma smooth_eval {F : V → Series (Tag d.y) (OP Key)}
    (hw : d.wideHue l)
    (h : ∀ ⦃n⦄, n ∈ run d.y → d.hue l n (fun v => F v n)) :
    d.smooth fun v z => (F v).eval d.y.depth (0, z) := by
  simp only [Series.eval, Finset.sum_apply]
  exact ⟨LiftsOn.sum (fun _ hn => ((h hn).smooth_zero hw hn).lifts),
    fun _ hz => Hol.sum (fun _ hn => ((h hn).smooth_zero hw hn).hol _ hz)⟩

lemma smooth_eval' {F : V → Series (Tag d.y) OH}
    (hw : d.wideHue l)
    (h : ∀ ⦃n⦄, n ∈ run d.y → d.hue l n (fun v => inert (F v n))) :
    d.smooth fun v => (F v).eval d.y.depth := by
  unfold smooth Function.uncurry
  simp only [Series.eval, Finset.sum_apply]
  exact ⟨LiftsOn.sum (fun _ hn => ((h hn).smooth_zero hw hn).lifts),
    fun _ hz => Hol.sum (fun _ hn => ((h hn).smooth_zero hw hn).hol _ hz)⟩

namespace Heard
variable {d l} {p} (h : d.Heard l p)
include h

lemma uniformL (hw : d.wideHue l) :
    UniformZ (width d.y) (Function.uncurry (d.L p)) := by
  let j (z : K × K4) : DSL.Site tune.key Unit := (0, here z.1, z.2)
  have jl : Lifts j := .pair (.const _) (.pair (.pi fun _ => .fst .id) (.snd .id))
  have W i b r s := hw (run_basis _) (h.humW i b r s) ()
  have N i r s := hw (run_pair i) (h.humN i r s) ()
  constructor
  · apply LiftsOn.matrix; intro r s
    simp only [Function.uncurry, L, addition, rx, Matrix.of_apply, Matrix.sum_apply,
      Matrix.add_apply]
    exact (LiftsOn.sum fun i _ => (jl.post (N i r s).lifts).add
      (.sum fun b _ => jl.post (W i b r s).lifts)).re
  · intro z γ ga gd r s
    have ja : Arc (fun t => j (γ t)) := .pair (.const _) (.pair (fun _ => ga.fst) ga.snd)
    have jd : Set.MapsTo (fun t => j (γ t)) delta (disc d.rate (j z)) := by
      intro t ht
      have hm := disc_anti (show d.rate ≤ width d.y by prismprice d.y []) (gd ht)
      rw [disc_prod, disc_prod]; refine ⟨mem_disc_self, ?_, hm.snd⟩
      obtain ⟨_, he, pe⟩ := hm.fst
      exact ⟨_, he, fun _ => pe⟩
    simp only [Function.uncurry, L, addition, rx, Matrix.of_apply, Matrix.sum_apply,
      Matrix.add_apply]
    exact (Arc.sum fun i _ => ((N i r s).hol _ ja jd).add
      (.sum fun b _ => (W i b r s).hol _ ja jd)).re

lemma additive (v θ) {z} (hz : z ∈ fullBand) :
    Price (Prism.start d.y / 3) (d.wave p v (θ, z) - d.Pc v z) := by
  rw [wave, eval_H, add_sub_cancel_left]
  exact quad_price (Price.sum fun _ _ =>
    ((h.priceN _ _).mono (by prismprice d.y [])).add
    (Price.sum fun _ _ => (h.priceW _ _ _ _).mono (by prismprice d.y [])))
    (ExactPrice.price hz)

lemma osc_wave [RawTheory] (v) (hw : Well d.rate (over fullBand) (d.wave p v)) :
    Raw.Above fullBand (Prism.start d.y / 3) (Clock.osc (d.wave p v)) := by
  rintro ⟨θ, z⟩ hz
  have k : Price (Prism.start d.y / 3) (Clock.mean (d.wave p v - inert (d.Pc v)) z) :=
    RawTheory.clockMean_price
      ((hw.lifts.comp (.pair .id (.const z)) (fun _ _ => hz)).sub (.const (d.Pc v z)))
      (fun _ => h.additive _ _ hz)
  rw [Clock.mean_sub, Clock.mean_inert, Pi.sub_apply] at k
  exact (h.additive _ _ hz).sub_trans k.sub_symm

/-- Although there can be very large perturbations compared to the fee,
they are already constant in the clock. Use a generator estimate in
terms of the oscillation. -/
lemma fee_gen [RawTheory] [PassageTheory] {D : Devices} {v} {B : Guard Key}
    (hq : ∀ z ∈ fullBand, Hol (d.Qc v) (disc (10*d.rate) z))
    (hs : B.Secures fullBand d.rate (d.s 1000) (D v) (d.Qc v))
    (hc : (d.pass D p v).Claim fullBand d.rate d.reserve (finish d.y)
      (D v) B (d.wave p v) (d.total D p v))
    (ℓ) {z} (hz : z ∈ fullBand) :
    Price (fee d.y) ((d.pass D p v).G ℓ (0, z)) := by
  have hm : Raw.PriceOn fullBand d.reserve (Clock.mean (d.wave p v) - d.Qc v) := by
    intro u hu
    have hw : Price d.reserve (d.wave p v (0, u) - d.Qc v u) :=
      ((h.additive v 0 hu).mono (by prismprice d.y [])).sub_trans (by
        rw [Pc, Qc, ←KC.ofK_sub]; exact (d.ok.film.price _ _ hu).ofK.mono (by prismprice d.y []))
    have ho : Price d.reserve (d.wave p v (0, u) - Clock.mean (d.wave p v) u) :=
      hc.osc (0, u) hu
    exact ho.sub_symm.sub_trans hw
  exact ((PassageTheory.small hc d.room hq hm hs (by prismprice d.y [])
    (h.osc_wave v hc.well)).1 ℓ (0, z) hz).mono (by
      rw [min_eq_right (by prismprice d.y [])]; prismprice d.y [])

end Heard

variable [HullTheory] [Tuning.Theory] [Rotate.OpticsTheory]

/-! ## Compiling the packet -/

def machine : Devices := fun v => (pilot d.page (d.scene v)).device
abbrev unitDev (b : Cases) := d.machine b.2
abbrev unitGuard (b : Cases) := (pilot d.page (d.scene b.2)).guard fullBand

section
variable (hl : l ≤ d.y.steps)
include hl

lemma compile : Compiles (d.film l) (d.hall l) d.ground :=
  Theory.single (d.licensed_hall l hl) (foundation run_down)

lemma master : (d.full l).Master :=
  (d.compile l hl).stage.master (d.ok_hall l)

lemma axis_ok :
    (d.full l).At axis (fun b _ => d.unitDev b) (fun b _ => d.unitGuard b) d.lead := by
  have e : (fun b => Score.Q ((d.film l).metric b)) = d.lead :=
    funext fun b => score_Q _ (fun _ => (d.healthy _ _).det_low.ne_zero)
  rw [← e]
  have k := d.compile l hl
  exact (k.fit (0 : Fin 1)).optical k.nominal (d.film l).accepts

lemma single : (d.frame l).Single d.unitDev d.unitGuard d.lead :=
  single_alone axis (d.master l hl) (d.axis_ok l hl)
end

lemma cut (v) {z} (hz : z ∈ fullBand) (hp : Price d.reserve (d.Q (v ()) z)) :
    (d.machine v).χ z = 1 :=
  Theory.active hz (hp.mono (by change d.s _ ≤ _; prismprice d.y []))

lemma mirror {v v' : V} {t ζ c : K} (hj : d.group.Jump (v ()) (v' ()) t ζ)
    (hc : High 0 (c-1)) (b) :
    Rotate.PilotMatch (motion t ζ b) Set.univ fullBand c false fullBand fullBand
      (pilot d.page (d.scene v)) (pilot d.page (d.scene v')) :=
  Theory.rotate (Theory.snapshot d.suit v) (Theory.snapshot d.suit v') d.see d.see
    le_rfl (domain _ hc).mapsTo (fun _ _ => trivial)
    ⟨rfl, m_time _, fun _ _ => d.ok.deck_g hj _, fun _ _ => d.ok.deck_jac hj _⟩
    (domain (motion t ζ b) hc).ne_zero

namespace Heard

variable {d l} {p} (h : d.Heard l p)
include h

lemma entry : (d.frame l).Start d.lead (d.feed p) :=
  h.start (Theory.inv d.suit).lifts (d.single l h.le).master

lemma mobility : d.Mobility d.machine p where
  zero _ := rfl
  move {v v'} _ _ _ hj hc b := by
    let : Subsingleton tune.Note := ⟨fun a a' => (sole_axis a).trans (sole_axis a').symm⟩
    exact track (d.master l h.le) (d.axis_ok l h.le) h.entry
      (b := ((), v)) (b' := ((), v')) (d.coverage b) (domain _ hc)
      (d.mirror hj hc b).device (h.matchH hj b hc)
end Heard

lemma hue.strip (hl : l ≤ d.y.steps) {f i b} (h : d.hue l (voice i b) f)
    (v : V) {z} (hz : z ∈ fullBand) :
    Tone.ToneStrip (d.s 300000) (d.scene v) d.badge i b z (f v) := by
  intro θ k hk
  have ec : (d.film l).total (clocks θ, v, z.1) = θ + (d.scene v).shift z.1 :=
    congrArg (· + _) (reel_apply (ι := tune.key) axis θ)
  rw [←ec] at hk
  have e := Theory.unwind_tint (d.licensed hl) h.tinted
    (covers (by change d.s _ ≤ d.s _; prismprice d.y []))
    (b := ((), v)) hz (wide (by change 0 ≤ d.s _; prismprice d.y []))
    hk (fun _ hg => ((hg _).hol _).mono (disc_anti (by change d.s _ ≤ d.s _; prismprice d.y [])))
  have charge : (d.film l).charge (voice i b) i = Tone.polarity b := by
    rw [d.wave_charge]; simp
  rw [charge] at e
  simp only [h.view] at e
  exact e

variable [SolverTheory]

/-! ## The averaging solve. With instruments tuned, certify
all averaging conditions (`Session` and `Finish` in `Peel`). -/

abbrev fees : PayScale (Tag d.y) := ⟨run d.y, tariff, post d.y, d.rate⟩

lemma fits : d.fees.Fits (run d.y) d.rate :=
  ⟨run_down, le_rfl, le_rfl, by change 100*d.rate ≤ post d.y; prismprice d.y [],
    fun _ _ _ => by simp only [tariff_add]; rw [sub_add_cancel]⟩

lemma linear_bound {n : Grade d.y} (hn : n ≠ 0) :
    d.reserve*n.size + d.reserve + 1000*d.rate ≤ tariff n := by
  have h : (1 : ℝ) ≤ n.size := by exact_mod_cast MI.size_pos.mpr hn
  refine le_trans ?_ (tariff_size n)
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ pay d.y by prismprice d.y [])
  unfold reserve
  linarith [show 1000*d.rate ≤ post d.y by prismprice d.y [],
    show 0 ≤ pay d.y by prismprice d.y []]

namespace Heard
variable {d l} {p} (h : d.Heard l p)
include h

lemma solve : (d.frame l).Solved d.unitDev d.unitGuard d.lead (d.feed p) :=
  (d.single l h.le).solve h.entry

lemma device (v) :
    (d.machine v).Session (run d.y) fullBand d.rate (d.s 1000)
      (d.unitGuard ((), v)) (d.Qc v) (d.H p v) :=
  h.solve.session ((), v)

lemma paid (v) :
    (d.machine v).Paid fullBand d.fees (d.s 1000) (d.H p v) :=
  (h.device v).pay d.fits fun _ _ hn _ hz => h.tariff_H _ _ _ hz hn

lemma wide : d.wideHue l := fun _ _ hn hm => (d.compile l h.le).uniform hn hm

lemma gen (ℓ) {n} (hn : n ∈ run d.y) :
    d.hue l n (fun v => d.gens d.machine p v ℓ n) := h.solve.gen ℓ _ hn

lemma turn {n} (hn : n ∈ run d.y) :
    d.hue l n (fun v => inert (d.turns d.machine p v n)) := h.solve.turn.ok _ hn

lemma fade {n} (hn : n ∈ run d.y) :
    d.fade l n (fun v => d.turns d.machine p v n) :=
  d.shift l (d.compile l h.le).link hn (h.turn hn)

lemma session : d.Session d.machine p l where
  heard := h
  mobile := h.mobility
  cut := d.cut
  fault v ℓ _ hn θ z hz := (h.device v).fault ℓ _ hn (show (θ, z) ∈ over fullBand from hz)
  short v ℓ _ hn hr θ z hz := (h.device v).gen.tailG ℓ _ hn hr
    (show (θ, z) ∈ over fullBand from hz)
  well v _ hn := (h.device v).well _ hn
  gen v ℓ _ hn := (h.device v).gen.wellG ℓ _ hn
  gen_price v ℓ _ hn he θ z := (h.paid v).gen ℓ _ hn he (θ, z)
  turn hn := (h.turn hn).smooth_zero h.wide hn
  turn_price v _ hn := (h.paid v).turn _ hn
  vanish v _ hn hu _ hz := (h.fade hn).vanish hu v hz
  path hn _ hz := (h.fade hn).path h.le hz
  strip v _ _ _ hz _ := hue.strip d l h.le (h.gen 0 (run_basis _)) v
    (d.bare_mem _ (sphere_band hz))

lemma gen_off (v ℓ) {n} (hn : n ∈ run d.y) {z} (hz : z ∈ fullBand) (hx : z.1 ∉ d.air l) :
    d.gens d.machine p v ℓ n (0, z) = 0 := by
  have e : Clock.mean (d.gens d.machine p v ℓ n) z = 0 :=
    ((h.device v).gen.admitG ℓ _ hn).hard.mean hz
  let g : OH := fun u => d.gens d.machine p v ℓ n (0, u)
  rw [Clock.mean_congr (g := inert g) (y := z)
    (fun θ => (h.gen ℓ hn).off v θ 0 hz hx), Clock.mean_inert] at e
  exact e

lemma passage (v) :
    (d.pass d.machine p v).Claim fullBand d.rate d.reserve (finish d.y) (d.machine v)
      (d.unitGuard ((), v)) (d.wave p v) (d.total d.machine p v) :=
  ((h.device v).eval (c := d.reserve) (fun _ hn => MI.mem_cap.mpr hn)
    le_rfl d.room.le (by prismprice d.y []) (fun _ _ hn _ hz =>
      (h.tariff_H _ _ _ hz hn).mono (d.linear_bound hn))).claim.restrict
    le_rfl le_rfl le_rfl (ignored d.y)

lemma input {n} (hn : n ∈ run d.y) :
    d.hue l n (fun v => d.H p v n) := h.entry.ok _ hn

lemma mean {n} (hn : n ∈ run d.y) :
    d.hue l n (fun v => inert (meanS (d.H p v) n)) :=
  (d.single l h.le).mean hn (h.entry.ok _ hn)

lemma flux (ℓ) {n} (hn : n ∈ run d.y) :
    d.hue l n (fun v => inert (flux (d.H p v) (d.gens d.machine p v) ℓ n)) :=
  h.solve.flux ℓ _ hn

omit h in private lemma inert_hol {z : Full K} {r r' : ℝ} {g : OH} (hr : r ≤ r')
    (k : Hol (inert (θ := Θ) g) (disc r (0, z))) : Hol g (disc r' z) := by
  intro _ hu hd
  refine k ((Arc.const 0).pair hu) fun _ ht => ?_
  rw [disc_prod]; exact ⟨mem_disc_self, disc_anti hr (hd ht)⟩

lemma Q (v) (z) (hz : z ∈ fullBand) : Hol (d.Qc v) (disc (10*d.rate) z) := by
  have k := ((h.device v).well 0 (MI.mem_cap.mpr (by simp))).hol (0, z) hz
  rw [H0] at k
  exact inert_hol (by prismprice d.y []) k

end Heard

variable [PassageTheory] [RawTheory]

lemma ready : d.Ready d.machine where
  session h := h.session
  finish {p} h he := {
    heard := h
    uniform := h.uniformL h.wide
    mobile := h.mobility
    end_cost v _ := he v _
    claim v := ⟨_, h.passage v⟩
    cut := d.cut
    wave := d.smooth_eval _ h.wide (fun _ => h.input)
    mean := by
      simp only [wave, mean_eval]
      exact d.smooth_eval' _ h.wide (fun _ => h.mean)
    add ℓ := by
      by_cases hl : ℓ < d.y.depth <;> simp only [pass, Device.passage, hl, ↓reduceIte]
      · exact d.smooth_eval' _ h.wide (fun _ => h.flux ℓ)
      · exact ⟨.const _, fun _ _ => .const _⟩
    gen ℓ := by
      by_cases hl : ℓ < d.y.depth <;> simp only [pass, Device.passage, hl, ↓reduceIte]
      · exact d.smooth_eval _ h.wide (fun _ => h.gen ℓ)
      · exact ⟨.const _, fun _ _ => .const _⟩
    fee _ v := h.fee_gen (h.Q v) (h.device v).secure (h.passage v) _
    off ℓ v {z} hz hx := by
      rw [←time_final d.y] at hx
      simp only [pass, Device.passage]
      split
      · rw [Series.eval, Finset.sum_apply]
        exact Finset.sum_eq_zero fun _ hn => h.gen_off v ℓ hn hz hx
      · rfl
  }

lemma conclusion [PeelTheory] : ∃ L E G, d.toStage.Claim L E G :=
  d.solve d.machine d.ready

end

/-! ## Setup: choice of compatible scales and allocation of slots -/

section
open ZoomCalc Tuning

theorem prism
    [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [Plate.ShellTheory]
    [FilterTheory] [TransferTheory] [ElemTheory] [IntegrationTheory] [Lucid.LucidTheory]
    [HullTheory] [Tuning.Theory] [Rotate.OpticsTheory] [Avg.SolverTheory]
    [Avg.PassageTheory] [RawTheory] [Plate.PeelTheory] [Tone.InviteTheory] :
    Prism where
  solve := by
    intro _ _ _ _ s h
    obtain ⟨hard, hpos, hprice, hj⟩ := h.group.exists_frequency (r := shelf s.y 400000)
      (by prismprice s.y [])
    obtain ⟨mask, mpos, mprice, mj⟩ := h.group.exists_frequency (r := shelf s.y 200000)
      (by prismprice s.y [])
    obtain ⟨badge, he, ok⟩ := Tone.InviteTheory.allocate (service s.y) 0
      (fun i : Stamp s.y => aperture s.y i)
      (fun i => ⟨(schedule s.y i.isLt.le).1.trans (by prismprice s.y []),
        (schedule s.y i.isLt.le).2⟩)
    exact conclusion {
      toStage := s
      ok := h
      scale := ⟨mon _, hard, mask⟩
      good := ⟨mon_pos _, ExactPrice.mon _, hpos, hprice, mpos, mprice⟩
      hard jump := hj jump
      mask jump := mj jump
      badge := badge
      apertures := congrFun he
      issued := ok }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.Prism.Desk.prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism.Desk
