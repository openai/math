module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.SeatWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenReprise
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Panel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Picard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Response
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

/-!
# Whole-screen broadcast

Assemble the complex waves (`SeatWave`) for a whole song.
Construction in `Palette`; specifications in `Kit`.

* `Ready.equation`: equation for the priced real displacement,
  all spots. Also support, plot and sync estimates.
* `Ready.data_word`: Cauchy data at the slice, obtained from
  superposition of mode readouts.
* `result`: conclude `ScreenKit`.
* `reprise`: estimates supplement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped EvRW Price

open Ep (K)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate
open Wave Ret
open ShortWave (P)
open Ep (workV metric frozen fromPrint centerCT rasterAt)

/-! ## Algebra -/

theorem play_split {ι : Type} (s : Song) (f : Z3 → Matrix ι (Fin 2) ℂ) (x : X 3) :
    s.play f x =
      ∑ n ∈ terms s, n.coeff • ex (x ⬝ᵥ n.k) • (f (x, n.k)).col n.2 := by
  simp only [terms, Finset.sum_product, Term.coeff, Term.k]
  unfold Song.play
  conv_lhs => rw [← s.map_toEnumFinset_fst, Multiset.map_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  ext
  simp only [Function.comp_apply, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply, smul_eq_mul, Finset.mul_sum, ex]
  exact Finset.sum_congr rfl fun _ _ => by ring

def twiceAux : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.reCLM
def twice : Ten ℂ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.pi fun i => twiceAux.comp (ContinuousLinearMap.proj i)

theorem twice_apply (z : Ten ℂ) (i : IdS) :
    twice z i = 2 * (z i).re := rfl

theorem twice_negl {z : ℋ (Ten ℂ)} (h : K.Negl z) : K.Negl (twice z) :=
  fun b => ((K.const_bd twice).clm_apply (h b)).mono (by price)

theorem lin_twice {u : CT} {g : TenF} {x : X 4}
    (s : Frozen) (r : ℝ) (ht : Temporal (unpack (g x))) (hu : CAt 2 u x) :
    s.linF g (r • fun y => twice (u y)) x = r • twice (P (s.eWave g) u x) :=
  (s.linF_eq_acc ht (hu.clm (r • twice))).trans (Coeff.lhs_clm _ (r • twiceAux) hu)

variable [Epoch]
  {c : Tint} {p : ℋ (Canvas c)} {s : ℋ Song} {x : ℋ (X 4)} {v : ℋ Low}

def bill [Cur] (c : Tint) : ℝ := K.val ^ (-c.price)

theorem bill_negl (c : Tint) {z : ℋ (Ten ℂ)} (h : K.Negl z) :
    K.Negl (bill c • twice z) :=
  (K.pow_mag (-c.price)).bd.modt.smul_negl (twice_negl h)

theorem twice_emit [Cur] (v : Low) (i : ℤ) (x : X 4) (t : Spot) :
    twice (emit false t v i x) = Ep.spray v t i x := by
  funext j
  simp only [emit, twice_apply, Finset.sum_apply, Ep.spray_gleam, Complex.re_sum]

theorem Ready.pull_disp (hp : Ready p) (i : ℋ ℤ) :
    Ev (pullTen (fromPrint c.sender i) (p.aim.disp s v i) =
      (fun x => twice (centerCT c.sender i (p.signal s v i) x))) := by
  evt [hp.disp_eq] with e
  rw [e]
  let u : TenF := fun x j => (p.signal s v i x j).re
  change pullTen _ ((2 : ℝ) • u) = (2 : ℝ) • pullTen _ u
  rw [pullTen_smul]

theorem ready {a : ℋ Aim} (ha : Aim.Valid a c) : Ready (c := c) ⟨a⟩ := ⟨ha⟩

/-! ## Single-mode Cauchy amplitudes -/

variable [Ladder] [Ep.Photo] [PlateKit]

def Canvas.symbol [Cur] (p : Canvas c) (v : Low) (i : ℤ) :
    Bool → MatSym IdS (Fin 2)
  | false => p.aim.displacement c v i
  | true => p.aim.velocity c v i

variable {n : ℋ Term} {y : ℋ (X 3)}

namespace Pitch

variable (hn : Pitch p n) (hv : Low.Good v) (i : ℋ ℤ)
include hn hv

theorem amplitude_false (hy : Here y) :
    K.Negl ((p.aim.displacement c v i (y, n.k)).col n.2 -
      ∑ j ∈ p.aim.slots, (p.seat j).amplitude n v i false y) := by
  change K.Negl ((((scope c).plan.prod 1 (lifting c v i)
    (p.aim.branch v i) (y, n.k)).col n.2) - _)
  simp only [prod_col, Seat.amplitude, Seat.lifted, ← play_sum]
  refine (PlateKit.lift p hv i).play_congr hn.wide hy fun y' hy' => ?_
  have hz : Region p (y', n.k) := ⟨hy.shift_fine hy', hn.wide⟩
  exact (branch_est p hv i).raw hz _

/-- The single-mode Cauchy data amplitudes, summed over seats,
match Packet reconstruction from our final branch. Actually
`amplitude_false` does displacement via the lifting stencil;
for velocity, just apply the velocity stencil as well. -/
theorem amplitudes (hy : Here y) (b : Bool) :
    K.Negl ((p.symbol v i b (y, n.k)).col n.2 -
      ∑ j ∈ p.aim.slots, (p.seat j).amplitude n v i b y) := by
  cases b
  · exact hn.amplitude_false hv i hy
  · change K.Negl ((((scope c).plan.prod 1 (velocity c v i)
      (p.aim.displacement c v i) (y, n.k)).col n.2) - _)
    simp only [prod_col, Seat.amplitude, ← play_sum]
    refine (PlateKit.vel p hv i).play_congr hn.wide hy fun y' hy' => ?_
    exact hn.amplitude_false hv i (hy.shift_fine hy')

end Pitch

theorem both (p : ℋ (Canvas c)) (hv : Low.Good v) (i : ℋ ℤ) :
    Pane p 2000 (p.aim.displacement c v i) ∧ Pane p 2000 (p.aim.velocity c v i) := by
  have d := (PlateKit.lift p hv i).prod (branch_est p hv i).pane
  exact ⟨d.mono (by norm_num), ((PlateKit.vel p hv i).prod d).mono (by norm_num)⟩

public theorem reprise : RepriseKit where
  sym {a c} ha _ hv i _ hz := by
    have hp := ready ha
    obtain ⟨d, w⟩ := both (c := c) ⟨a⟩ hv i
    exact ⟨d.sym (hp.zone hz), w.sym (hp.zone hz)⟩
  radial {a c} ha _ hv i _ hz := by
    have hp := ready ha
    obtain ⟨d, w⟩ := both (c := c) ⟨a⟩ hv i
    exact ⟨d.radial hp hz, w.radial hp hz⟩

/-! ## Signal -/

def Canvas.source [Cur] (p : Canvas c) (s : Song) (v : Low) (i : ℤ) : CT :=
  ∑ j ∈ p.aim.slots, emit false ((p.seat j).spot s) v i

namespace Ready
open scoped Dominance

variable (hp : Ready p) (hs : Book p s)
include hp hs

theorem raster_eq (v : ℋ Low) (i : ℋ ℤ) (x : ℋ (X 4)) :
    Ev (rasterAt (p.aim.album s) v i x = bill c • twice (p.source s v i x)) := by
  have tint : Ev (∀ j ∈ p.aim.slots, ((p.seat j).spot s).tint = c) :=
    Ev.forall_imp.mpr fun _ hj => ((hp.seat hj).spot_ready hs).tint
  evt [tint, hp.spot_eq] with tint spot
  rw [rasterAt, Aim.album, spot, Multiset.map_map]
  change (∑ j ∈ p.aim.slots, bill ((p.seat j).spot s).tint • Ep.spray v _ i) x = _
  simp only [Canvas.source, Finset.sum_apply, Pi.smul_apply, map_sum, Finset.smul_sum, twice_emit]
  exact Finset.sum_congr rfl fun j hj => by rw [tint j hj]

theorem early (hc : c ≠ .act) (v : ℋ Low) (i : ℋ ℤ) (x : ℋ (X 4)) :
    K.Negl (rasterAt (p.aim.album s) v i x -
      rasterAt (p.aim.album s) (v.lf, 0) i x) := by
  have hc : c.sender = false := by cases c <;> first | rfl | exact (hc rfl).elim
  have ok : Ev (∀ t ∈ p.aim.album s, t.loom.sender = false) :=
    Ev.forall_imp.mpr fun t ht => (hp.ready hs t ht).sender.mono (·.trans hc)
  exact Scale.Negl.zero.congr (ok.mono fun h =>
    (sub_eq_zero.mpr (congrFun (Ep.rasterAt_early _ h (by rfl) i) x)).symm)

variable [Ep.GleamKit]

theorem future (hv : Low.Good v) (i : ℋ ℤ) (x : ℋ (X 4))
    (ht : Ev (Ep.printTime c.sender + Ep.mark i - K.val ^ (-0.9 : ℝ) ≤ x 0)) :
    K.Negl (rasterAt (p.aim.album s) v i x) := by
  evrw [hp.raster_eq hs v i x]
  apply bill_negl
  simp only [Canvas.source, Finset.sum_apply]
  refine negl_slots fun j hj => ?_
  by_contra hit
  have h := (emit_hit false ((hp.seat hj).spot_ready hs) hv i x hit).2
  have small : Ev (10 * K.val ^ (-0.9 : ℝ) ≤ flight) := by
    unfold flight
    dominance only
  refine (Ev.not_iff.mp ?_) h
  evt [small, ht, Ep.Photo.data] with small ht e
  rw [e.to_time]
  price

theorem signal_sym (hv : Low.Good v) (i : ℋ ℤ) (x : ℋ (X 4)) :
    K.Sym c.x 8500 (p.signal s v i) x := by
  simp only [Canvas.signal, Finset.sum_fn (α := X 4)]
  exact sym_slots fun _ hj => (hp.seat hj).response_sym hs hv i x

section PDE

variable [Ep.ToneKit] [Ep.Recenter] [Ep.PrintKit] [Ep.PDEKit]

theorem signal_eqn (hv : Low.Good v) (i : ℋ ℤ) (hx : (workV 55).has x)
    (ht : Ev (x 0 ≤ Ep.printTime c.sender + Ep.mark i)) :
    K.Negl (P (lab v) (p.signal s v i) x - p.source s v i x) := by
  have e : Ev (P (lab v) (p.signal s v i) x =
      ∑ j ∈ p.aim.slots, P (lab v) ((p.seat j).response s v i) x) := by
    have reg : Ev (∀ j ∈ p.aim.slots, CAt 2 ((p.seat j).response s v i) x) :=
      UCAt.summands (fun _ hj => ((hp.seat hj).response_sym hs hv i x).uc) _ le_top
    exact reg.mono fun h => P_finset _ _ _ _ h
  evrw [e]
  simp only [Canvas.source, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact negl_slots fun _ hj => (hp.seat hj).response_eqn hs hv i hx ht

theorem equation (hv : Low.Good v) (i : ℋ ℤ) (hx : (workV 55).has x)
    (ht : Ev (x 0 ≤ Ep.printTime c.sender + Ep.mark i)) :
    K.Negl ((frozen v.lf).linF (metric v.lf) (K.val ^ (-c.price) • p.aim.disp s v i) x -
      rasterAt (p.aim.album s) v i x) := by
  refine (bill_negl c (hp.signal_eqn hs hv i hx ht)).congr ?_
  evt [hp.disp_eq, hp.raster_eq hs v i x, (Ep.PDEKit.actual hv.lf).2 x hx,
    (hp.signal_sym hs hv i x).uc 2 le_top] with e r temp reg
  rw [e, r, map_sub, smul_sub]
  exact congrArg (· - _) (lin_twice _ _ temp reg).symm

end PDE

/-! ## Song Cauchy data -/

variable (hv : Low.Good v) (i : ℋ ℤ)
include hv

theorem center_data (hy : Here y) (b : Bool) :
    K.Negl (pds (word b) (centerCT c.sender i (p.signal s v i)) (X.cons 0 y) -
      s.play (p.symbol v i b) y) := by
  refine Scale.Negl.trans (y := ∑ n ∈ terms s, n.coeff • ex (y ⬝ᵥ n.k) •
    ∑ j ∈ p.aim.slots, (p.seat j).amplitude n v i b y) ?_ ?_
  · have reg : Ev (∀ j ∈ p.aim.slots,
        CAt (word b).length (centerCT c.sender i ((p.seat j).response s v i)) (X.cons 0 y)) :=
      UCAt.summands (fun _ hj => (hp.seat hj).center_reg hs hv i _) _ le_top
    have e := reg.mono fun h => pds_finset _ _ _ _ h
    simp only [Canvas.signal, center_sum]
    evrw [e]
    simp only [Finset.smul_sum, Finset.sum_comm (t := (_ : Finset (Fin 3))),
      ← Finset.sum_sub_distrib]
    exact negl_slots fun _ hj => (hp.seat hj).response_data hs hv i hy b
  · refine Scale.Negl.symm ?_
    simp only [play_split, ← Finset.sum_sub_distrib, ← smul_sub]
    refine .hsum hs.card.modt fun n hn => ?_
    have hn := hp.pitch hs hn
    have he : K.Bd 0 (ex (y ⬝ᵥ n.k)) := .of_le (.all (by simp [ex]))
    exact hn.coeff.modt.smul_negl (he.modt.smul_negl (hn.amplitudes hv i hy b))

/-- Both Cauchy data: the real displacement, pulled back to centered
coordinates, matches the synthesized branch data through all powers. -/
theorem data_word (hy : Here y) (b : Bool) :
    K.Negl (pds (word b) (pullTen (fromPrint c.sender i) (p.aim.disp s v i)) (X.cons 0 y) -
      twice (s.play (p.symbol v i b) y)) := by
  refine (twice_negl (hp.center_data hs hv i hy b)).congr ?_
  evt [(Ep.Wider.pull_sym c.sender i (x := X.cons 0 y)
      (chart_cost c) (hp.signal_sym hs hv i _)).uc (word b).length le_top,
    hp.pull_disp (s := s) (v := v) i] with reg e
  rw [e, map_sub, pds_clm twice (word b) reg]

theorem data : Aim.Data p.aim c s v i where
  reg x := by
    evrw [hp.disp_eq]
    exact ((hp.signal_sym hs hv i x).clm twice).kmono (by price)
  support x h := by
    by_contra hx
    apply h
    evrw [hp.disp_eq]
    apply twice_negl (z := p.signal s v i x)
    simp only [Canvas.signal, Finset.sum_apply]
    exact negl_slots fun _ hj => (hp.seat hj).response_far hs hv i hx
  val _ hy := hp.data_word hs hv i hy false
  vel _ hy := hp.data_word hs hv i hy true

end Ready

/-! ## The theorem -/

variable [Ep.GleamKit]

theorem Ready.report (hp : Ready p) : Aim.Report p.aim c where
  offset := (PlateKit.box hp).1
  radius := (PlateKit.box hp).2
  album hs := hp.album hs
  ready hs := hp.ready hs
  data hs _ hv i := hp.data hs hv i
  branch hv i _ hz d hd cost := (branch_priced p (.general hv d hd cost) i).pane.sym (hp.zone hz)
  radial hv i _ hz := (branch_est p hv i).pane.radial hp hz
  early hc i := by
    cases c
    · exact hp.nominal i
    · exact hp.nominal i
    · exact (hc rfl).elim
  branch_plot hv plot i _ hz := (hp.zone hz).branch_plot hv plot i
  branch_sync hv hv' _ lf drive _ hi _ hz := (hp.zone hz).sync hv hv' lf drive hi
  disp_plot {s} hs v hv plot i x := by
    evrw [hp.disp_eq]
    suffices K.Plot .arc (fun t => p.signal s (v t) i x) from this.clm (K.const_bd twice).modt
    simp only [Canvas.signal, Finset.sum_apply]
    exact plot_slots fun _ hj => (hp.seat hj).response_plot hs hv plot i x
  disp_sync {s} hs v v' hv hv' τ lf drive i hi x := by
    evrw [hp.disp_eq]
    suffices K.Negl (p.signal s v i x - p.signal s v' (i + τ.epochs) (x + τ.offset)) from
      (twice_negl this).congr (.all (map_sub ..))
    simp only [Canvas.signal, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact negl_slots fun _ hj => (hp.seat hj).response_sync hs hv hv' lf drive hi x

variable [Ep.ToneKit] [Ep.Recenter] [Ep.PrintKit] [Ep.PDEKit]

public theorem result : ScreenKit where
  report ha := (ready ha).report
  response ha := (ready ha).response
  equation ha _ hs _ hv i x hx ht := by
    apply (ready ha).equation hs hv i _ ht
    change Ev (x ∈ Ep.work 35) at hx
    exact hx.mono fun hx => Ep.mono_work (by norm_num) hx
  future ha _ hs _ hv i x _ ht := (ready ha).future hs hv i x ht
  early ha hc _ hs v _ i x _ := (ready ha).early hs hc v i x
  drive := PlateKit.drive
  late ha i := (ready ha).nominal i
  transfer ha _ hv i _ hr b hb close _ hz := transfer hv i hr b hb close ((ready ha).zone hz)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
