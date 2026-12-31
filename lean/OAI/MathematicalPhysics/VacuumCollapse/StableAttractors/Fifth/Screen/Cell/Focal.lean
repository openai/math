module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.RetKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanKit

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PlaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Patch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotNodes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Cell.Cell

/-!
# Sharp variation on the print slice

Finishes single-mode readout from `Cell`, to obtain `PlateKit` from
`RetKit` (plus auxiliary results).

* `dCon`: vary the constraint rows of the output by the packet test.
* `fine`: sharp estimates for metric inputs after canonical comparison.
* `transfer_red`: use packet and retarded comparisons to estimate
  physical row variation (after the reset term). This yields `sharp`
  and the discrepancy estimate `disc`.
* `kit` below assembles the results; used in `API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Cell

set_option autoImplicit false

noncomputable section

open Ep (K FilmKit PrintKit linLowLF lineScene printGain printVar printBias printChange)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate

open scoped BdRewrite Dominance EvRW Price

/-! ## Preparation -/

theorem unmod {a : ℝ} {r : ℋ ℝ} {u : ℋ (Ten ℂ)}
    (hu : K.Bd a (Ret.expi r • u)) : K.Bd a u := by
  have : Ev (‖u‖ = ‖Ret.expi r • u‖) := by
    evt []
    simp [Ret.expi, norm_smul, Complex.norm_exp]
  dominance

variable [Epoch] {c : Tint}
variable {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph} {x : ℋ (X 3)}
variable (s : Cell q k b x)

section Columns

theorem det_eq [Cur] (q r : Seat c) :
    wedge q.M r.M = q.scalar * r.scalar * Trio.wedge q.pol r.pol := by
  simp only [wedge, Seat.M, Pi.smul_apply, smul_eq_mul, Trio.wedge, Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

variable [RetKit] [Ep.TiltKit]

theorem column (hq : Seated q) : K.Bd 0 q.M := by
  have h : K.Bd 0 (fun i => (q.pol i : ℂ)) :=
    Scale.Bd.pi fun j => by dominance only [hq.pol_mag.bd.coord j]
  exact ((RetKit.scalar hq).bd.smul h).mono (by price)

theorem det {p : ℋ (Canvas c)} (hp : Ready p)
    {i j : Fin 3} (hi : Ev (i ∈ p.aim.slots)) (hj : Ev (j ∈ p.aim.slots)) (ne : i ≠ j) :
    K.Mag 0 (wedge (p.seat i).M (p.seat j).M) := by
  have qi : Seated (p.seat i) := ⟨hp, hi⟩
  have qj : Seated (p.seat j) := ⟨hp, hj⟩
  simp only [det_eq]
  dominance only [RetKit.scalar qi, RetKit.scalar qj, hp.wedge hi hj ne]

end Columns

/-! ### Variations along print lines -/

abbrev G [Cur] (c : Tint) (i : ℤ) (f : LF) (t : ℝ) :=
  lens c (lineScene f t) i

abbrev u (_s : Cell q k b x) [Cur] (i : ℤ) (f : LF) (t : ℝ) :=
  q.U k b (lineScene f t) i

theorem base [Cur] (data : Ep.FilmExact) (hc : c ≠ .act) (i : ℤ) (f : LF) :
    G c i f 0 = Ep.printGlass false 0 0 := by
  rw [G, line_scene_zero hc, lens, early_sender hc]
  exact data.base _ _

theorem var {ι : Type} (f : ℋ LF)
    {A : ℋ (Low → X 3 → ι → ℂ)} {B : ℋ (Low → CF ι)}
    (h : s.LowMatch A B) :
    Ev (printVar f (fun L => A (L, 0) x) = factor k • printGain •
      K.pcoeff .arc (fun t => B (lineScene f t) (X.cons 0 x)) 1) := by
  have e : Ev (∀ v, A v x = factor k • B v (X.cons 0 x)) :=
    Ev.forall_iff.mpr (fun v => h v x s.here)
  evt [e] with e
  simp only [printVar, e, Scale.pcoeff_smul, lineScene, smul_comm printGain (factor k)]

abbrev bias [Cur] (i : ℤ) (f : LF) := 4 * printBias i f

theorem bias_bd [Ep.FaceKit] (i : ℋ ℤ) {f : ℋ LF} (hf : Ep.PrintDir f) :
    K.Bd 1.06 (bias i f) := by
  unfold bias
  dominance only [Ep.FaceKit.bias i hf]

/-! ## Small canonical glass variation

This is the `Fine` input of the packet comparison. Nominal
axis settings are fixed. After chart change the metric variation is
exactly the one controlled by SZ; and for clean directions
the scale-form variation is negligible. -/

theorem glass_coeff [PrintKit] (hc : c ≠ .act) (i : ℋ ℤ) (f : ℋ LF) :
    Ev (∀ y,
      printGain • K.pcoeff .arc (fun t => (G c i f t).g y) 1 =
          (Ep.dPrint false i f).g y ∧
      ∀ j, printGain * K.pcoeff .arc (fun t => Raw.z ((G c i f t).fr.a y) j) 1 =
          Raw.z ((Ep.dPrint false i f).a y) j) := by
  evt [PrintKit.coeff] with H
  intro y
  have e := congrArg Prod.fst (H false i f y)
  simp only [printVar, Prod.smul_fst, Scale.pcoeff_fst] at e
  simp only [G, lens, early_sender hc]
  constructor
  · simpa only [Prod.smul_fst, Scale.pcoeff_fst] using! congrArg Prod.fst e
  · intro j
    simpa only [Prod.smul_snd, Pi.smul_apply, Scale.pcoeff_snd, Scale.pcoeff_apply]
      using! congrArg (fun p => p.2 (.z j)) e

variable {y : ℋ (X 4)}

variable [Ladder] [Ep.Photo]

theorem near_out (hx : Near q.page x) (hy : s.P.near y) : NearOut q.page y := by
  change K.Bd (-0.02*c.r) (y - X.cons 0 x) at hy
  exact (hy.mono (by price only [gaps c])).sub_tri hx.out

theorem near_spot (hy : s.P.spot y) : s.P.near y := by
  exact Scale.Bd.mono hy (by
    change -0.63*c.r ≤ -0.02*c.r
    price only [gaps c])

theorem fine [PrintKit] [Ep.FlightFilm]
    (hc : c ≠ .act) (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
    {e : ℝ} (sz : Ep.SZ e i (linLowLF h)) (hx : Near q.page x) :
    s.P.Fine (G c i (linLowLF h)) (printChange i (linLowLF h)) printGain
      (e - Ep.q) where
  metric y hy := by
    refine ((sz.metric ((s.near_out hx hy).prism s.seated.toReady)).kcost
      (show Ep.j ≤ c.h by price only [gaps c])).congr ?_
    evt [FilmKit.data, glass_coeff hc i (linLowLF h)] with d g
    refine Filter.Eventually.of_forall fun z => ?_
    dsimp only
    rw [base d hc]
    exact congrArg (· + _) (g z).1
  form j y hy := by
    refine (((PrintKit.clean i hh).boost_form (s.region.patch_near hy) j (e-Ep.q)).kcost
      (show Ep.z ≤ c.h by price only [gaps c])).congr ?_
    evt [glass_coeff hc i (linLowLF h)] with g
    exact Filter.Eventually.of_forall fun z => congrArg (· - _) ((g z).2 j)
  axes y _ := by
    -- Axis fields don't depend on LF; writing them explicitly gives
    -- a cheap defeq without comparing the metrics.
    let w : ℋ (X 4 → X 4) := fun z => z + Ep.vertexAt c.sender i
    change K.Sym c.h _ (fun z => printGain • K.pcoeff .arc
      (fun _ => (jac Ep.chart (w z), (Ep.uframe (w z 0)).2)) 1) y
    simp only [Scale.pcoeff_const, one_ne_zero, ↓reduceIte, smul_zero]
    exact Gauge.Sym.kconst Scale.Bd.zero

/-! ## Variations on the slice -/

variable [RetKit]

theorem con_line (hc : c ≠ .act) (i : ℋ ℤ) (f : ℋ LF) :
    s.P.Cost (-1.95*Ep.b) ((G c i f 0).fr.linCℂ (G c i f 0).g (s.u i f 0)) := by
  simp only [u, G, fun [Cur] => line_scene_zero hc]
  exact fun _ hy => (RetKit.coat s.toShot).con i (s.out_here hy)

abbrev yy [Cur] (i : ℤ) (f : LF) (t : ℝ) :=
  s.P.outY s.time (G c i f t) (s.u i f t)

theorem y_eq (hc : c ≠ .act) (i : ℋ ℤ) (f : ℋ LF) :
    s.Matches (q.y k b i) (s.yy i f 0) := by
  simp only [yy, G, u, fun [Cur] => line_scene_zero hc]
  exact s.phys_eq i _

abbrev back [Cur] (c : Tint) (i : ℤ) (f : LF) :=
  (scope c).back (G c i f 0) (printChange i f) 1

variable [Ep.FlightFilm]

theorem wipe_eq (hc : c ≠ .act) (i : ℋ ℤ) (f : ℋ LF) :
    Ev (play c k (wipe c i f) (q.y k b i) x =
      factor k • s.P.run (back c i f) (s.yy i f 0) (X.cons 0 x) +
      play c k (fun _ => bias i f • 1) (q.y k b i) x) := by
  have h := (s.y_eq hc i f).run (back c i f) x s.here
  evt [h, FilmKit.data] with e d
  have w : wipe c i f = fun z => back c i f (slice z) + bias i f • 1 := by
    ext z : 1
    rw [wipe, Ep.reset, back, base d hc, mul_one]
    rfl
  rw [← e, w]
  exact Plan.prod_add_left _ _ (fun z => back c i f (slice z)) (fun _ => bias i f • 1) _ _

include s in
/-- Recovery of differentiated constraints from the packet constraint test. -/
theorem dCon [PrintKit] (hc : c ≠ .act) (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h) :
    K.Bd (-0.065*Ep.b)
      (printVar (linLowLF h) (fun L => constraint (q.out k b (L, 0) i x))) := by
  have g := (s.arc (RetKit.line (PrintKit.clean_dir hh)) i).constraint
    PrintKit.gain.bd (s.con_line hc i _)
    (fun _ hy => (RetKit.coat s.toShot).dCon hc i hh (s.out_here hy)) _ s.self
  evrw [s.var (linLowLF h) (s.con_eq i)]
  exact (s.factor_bd.smul g).mono (by price only [gaps c])

variable [Ep.FaceKit]

include s in
theorem bias_negl (i : ℋ ℤ) {f : ℋ LF} (hf : Ep.PrintDir f) :
    K.Negl (play c k (fun _ => bias i f • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (q.y k b i) x -
      bias i f • q.y k b i x) := by
  have sy (z : ℋ (X 3)) (hz : Here z) : K.Sym c.h 0 (q.y k b i) z :=
    Gauge.Sym.pi fun j => ((s.move hz).sym .nominal i).apply (.y j)
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec] using
    play_constant_left (c := c) (k := k)
      ((bias_bd i hf).smul (K.const_bd (1 : Matrix (Fin 2) (Fin 2) ℂ))).modt
      (fun _ dz => sy _ (s.here.shift_fine dz))

abbrev backRed [Cur] (i : ℤ) (f : LF) (D : ℂ) :=
  printGain • K.pcoeff .arc (fun t => s.yy i f t (X.cons 0 x)) 1 -
    bias i f • s.yy i f 0 (X.cons 0 x) -
    s.P.run (back c i f) (s.yy i f 0) (X.cons 0 x) -
    D • s.yy i f 0 (X.cons 0 x)

/-- The reduced variation on the slice agrees, up to the frequency
normalization, with that in the packet chart comparison. The
packet `back` symbol is exactly the one in the `wipe` operator;
the remaining scalar reset acts as pointwise multiplication. -/
theorem red_eq (hc : c ≠ .act) (i : ℋ ℤ) {f : ℋ LF}
    (hf : Ep.PrintDir f) (D : ℋ ℂ) :
    K.Negl (factor k • s.backRed i f D -
      (q.red k b i f x - D • q.y k b i x)) := by
  have h := s.var f (s.phys_eq i)
  refine (s.bias_negl i hf).congr ?_
  evt [h, s.wipe_eq hc i f, s.y_eq hc i f x s.here] with v w y
  rw [Seat.red, v, w, y, backRed, smul_sub, smul_sub, smul_sub,
    smul_comm (factor k) D, smul_comm (factor k) (bias _ _)]
  abel

variable [PrintKit]

/-! ## Packet comparison -/

variable (clean : Ep.CleanKit)
include clean

omit [RetKit] [Ep.FaceKit] [PrintKit] in
theorem nominal_clean (hc : c ≠ .act) (i : ℋ ℤ) (f : ℋ LF) :
    s.P.Clean (-0.07*Ep.b) (G c i f 0) := by
  simp only [G, fun [Cur] => line_scene_zero hc]
  have h := FilmKit.clean i (s.region.print c.sender) (c := 1)
    (by exact View.Band.zero) (by norm_num) clean.nominal20.toEulerClean
  have e : -50*Ep.theta ≤ -0.07*Ep.b := by price
  exact ⟨h.closed, h.lam,
    fun _ hy => (h.constraint _ hy).mono e,
    fun _ hy => (h.residual _ hy).mono e,
    fun _ hy => (h.stress _ hy).mono e⟩

variable {i : ℋ ℤ} {w : ℋ CT} {V : ℋ (CF (Fin 4))}

theorem canon (hc : c ≠ .act) {f : ℋ LF} (hf : Ep.PrintDir f)
    {a : ℝ} (cmp : Comparison q k b i f a w V) :
    s.P.Canon s.time (G c i f) (s.u i f) (printChange i f)
      printGain (bias i f) w V (-0.07*Ep.b) where
  toPulseArc := s.arc (RetKit.line hf) i
  clean := s.nominal_clean clean hc i f
  nom := by
    simp only [u, fun [Cur] => line_scene_zero hc]
    exact s.droppable fun _ hy => (RetKit.coat s.toShot).nom i (s.out_here hy)
  constraint _ hy := (s.con_line hc i f _ hy).mono (by price)
  field _ hy :=
    ((PrintKit.change_sym i hf (s.region.patch_near hy)).kcost
      (show Ep.z ≤ c.h by price only [gaps c])).kmono (by norm_num)
  gain_ok := PrintKit.gain.bd.modt
  bias_ok := (bias_bd i hf).modt
  gauge := ⟨_, s.droppable fun _ hy => cmp.gauge (s.out_here hy)⟩
  agree _ hy := cmp.agree (s.out_here hy)

variable {h : ℋ TenF} {e : ℝ}

theorem transfer_red (hc : c ≠ .act) (hh : Ep.Clean h)
    (lo : -0.44 ≤ e) (sz : Ep.SZ e i (linLowLF h)) (hx : Near q.page x)
    (cmp : Comparison q k b i (linLowLF h) (e+c.loss) w V)
    {D : ℋ ℂ} (hD : K.Bd (e+c.loss) D)
    {a : ℝ} (ha : e - Ep.q ≤ a) (hb : e+c.loss-0.32*c.r ≤ a)
    (he : K.Bd a (w (X.cons 0 x) - D • s.u i (linLowLF h) 0 (X.cons 0 x))) :
    K.Bd a (q.red k b i (linLowLF h) x - D • q.y k b i x) := by
  have hf := PrintKit.clean_dir hh
  have raw : K.Bd (c.x/2 + max (-0.07*Ep.b + 20000*(c.r+1))
      (max (e-Ep.q) (max a (e+c.loss-0.32*c.r)))) (s.backRed i (linLowLF h) D) :=
    (s.canon clean hc hf cmp).compare (s.fine hc i hh sz hx)
      (s.droppable fun _ hy => cmp.sharp (s.near_out hx (s.near_spot hy))) hD he
  bdrew [← s.red_eq hc i hf D] only
  exact (s.factor_bd.smul raw).mono (by price only [gaps c, lo, ha, hb])

include s in
/-- The reduced variation of physical output is sharp under the SZ
condition: compare to canonical variation with D=0, throughout
the exit patch. -/
theorem sharp (hc : c ≠ .act) (hh : Ep.Clean h)
    (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h)) (hx : Near q.page x) :
    K.Bd (e+c.loss) (q.red k b i (linLowLF h) x) := by
  have a : e - Ep.q ≤ e+c.loss := by cases c <;> simp only [Tint.loss] <;> price
  obtain ⟨_, _, cmp⟩ := (RetKit.coat s.toShot).compare hc i hh lo hi sz
  have d := unmod (cmp.sharp hx.out).kval
  simpa only [zero_smul, sub_zero] using
    s.transfer_red clean hc hh lo sz hx cmp Scale.Bd.zero a
      (by price only [gaps c]) (by simpa only [zero_smul, sub_zero] using d)

/-- At Q, test also the scalar discrepancy law at the central
frequency and position. The reset is tested on the *full* nominal
physical output, precisely as for the uniform estimate. -/
theorem disc (hq : Seated q) (hc : c = .Q) (hb : UnitInk c b) (hh : Ep.Clean h)
    (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h)) :
    K.Bd (e - 0.02*Ep.q)
      (q.red q.aim.ξ b i (linLowLF h) q.aim.z -
        q.aim.disc i (linLowLF h) q.j • q.y q.aim.ξ b i q.aim.z) := by
  subst c
  have early : Tint.Q ≠ .act := by decide
  have s : Cell q q.aim.ξ b q.aim.z :=
    ⟨⟨hq, hq.toReady.central, hb⟩, hq.toReady.z_here⟩
  have near : Near q.page q.aim.z := Scale.Bd.sub_diag
  obtain ⟨_, _, cmp⟩ := (RetKit.coat s.toShot).compare early i hh lo hi sz
  obtain ⟨hD, d⟩ := cmp.disc rfl rfl
  exact s.transfer_red clean early hh lo sz near cmp hD
    (by price) (by simp only [Tint.loss, Tint.r]; price)
    (d.mono (by simp only [Tint.loss]; price))

/-! ## Assembly -/

variable [Ep.TiltKit] [Ep.SightKit]

theorem mode (hs : Shot q k b) : Mode q k b where
  principal i _ hx := principal ⟨hs, hx.here hs.seated.toReady⟩ i hx
  con i _ hx := con ⟨hs, hx⟩ i
  sym hv i _ hx := sym ⟨hs, hx⟩ hv i
  transfer hc _ hv i _ hr p hp close _ hx := transfer ⟨hs, hx⟩ hc hv i hr p hp close
  wave := wave hs
  plot hv hp i := ⟨fun _ hx => (RetKit.base hs).plot ⟨hv, hp⟩ i hx,
    fun _ hx => plot ⟨hs, hx⟩ ⟨hv, hp⟩ i⟩
  sync hv hv' _ lf drive _ hi := ⟨fun _ hx => (RetKit.base hs).sync hv hv' lf drive hi hx,
    fun _ hx => sync ⟨hs, hx⟩ hv hv' lf drive hi⟩
  dCon hc i _ hh _ hx := dCon ⟨hs, hx⟩ hc i hh
  sharp hc _ _ hh _ lo hi sz _ hx :=
    sharp ⟨hs, hx.here hs.seated.toReady⟩ clean hc hh lo hi sz hx
  sample σ _ hj := ⟨(hs.sample σ hj).valid.ready, hs.sample_amp σ hj⟩
  sample_left := hs.sample_left

public theorem kit [Ep.ResetKit] : PlateKit where
  scene_good := RetKit.scene_good
  drive := RetKit.drive
  box hp := ⟨hp.offset, hp.radius⟩
  column := column
  det := det
  card := mesh_card
  weight := Seated.weight_bd
  mode hq _ hk _ hb := mode clean ⟨hq, hk, hb⟩
  tune hq _ _ hk _ hb _ hv i _ hx := tune hq hk hb hv i hx
  disc hq hc _ hb _ _ hh _ lo hi sz := disc clean hq hc hb hh lo hi sz
  lift := lifting_pane
  vel := velocity_pane
  wipe_law := page_wipe_law

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Cell
