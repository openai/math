module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.FabCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Canonical single slots and helicity reading

Here we drill down into the corrected wave at one slot. Three key
features are its near-Lorenz condition, boundary row condition in
variation, and almost-preservation of the helicity reading (with the
reset and chart terms taken into account). For the latter we have to
allow both a large incoming variation and a large gauge correction,
and use an improved cancellation.

Route:

* `tap`: chart action on a tensor slot with the phase restored.
  Used to compute `voice` (the new canonical amplitude) at a single
  slot in terms of the old amplitude plus chart and gauge.
* `Staff`: error identity for the helicity reading, used to prove
  `Key.drift_error`. Because of the strong gauge cancellation
  `score_gauge`, it is enough here to estimate the gauge correction
  from the change in amplitude (this will close in the bootstrap).
* `Room`: reconstruct from Lorenz, circular components, and gauge;
  also read off DeWitt energy from circular components.
* `Key.fit`: helicity readings give the circular components on a
  current screen through error. `Key.cheap`: recover amplitude cost by
  reconstruction in a trace ledger, propagation, and bootstrap.
  `Key.face`: combine the circular readings for the intensity law,
  still only at the trace.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open scoped ER.Tensor Price Reckon

open ER Finset DualNumber
open Ring (inverse)
open scoped Reckon.DualCache

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : Diff (Fin 4) R}
variable {W : Worth R} {ι : Type}

attribute [local reckon_unfold] Helix.bil Helix.W

namespace Fab

open ER.Raw

/-- Action part where the chart generator has no slot frequency. -/
def tap (D : Diff (Fin 4) R) (p z Z : Four R) (b : R) (x : Ten R) : Ten R :=
  J x (D.sh p x) z Z (d4 D Z) + b • x

section
variable (D) (p z Z : Four R) (b : R)

theorem tap_shift (P : Four R) (k : R) (x : Ten R) :
    tap D (p + k • P) z Z b x =
      tap D p z Z b x + (k * (Z ⬝ᵥ P)) • x := by
  ein_tensor [tap, J, physD, Diff.sh, Diff.shift, dotProduct]

theorem tap_smul {c} (h : ∀ i, D i c = 0) (x : Ten R) :
    tap D p z Z b (c • x) = c • tap D p z Z b x := by
  ein_tensor [tap, J, physD, mv, Diff.sh, Diff.shift, smul_eq_mul, D.mul, h]

variable {D}
open Nil

/-- Pick arbitrary coefficient of a wave against constant fields. -/
private def pick (s : Chord) :
    MidGrades (Diff.silent (Fin 4) (Band R)) (Diff.silent (Fin 4) R) where
  p x y := x = Nil.C y
  q x y := x.coeff s = y
  p_zero := (RingHom.map_zero _).symm
  q_zero := rfl
  rat _ := (Nil.C.map_rat_algebraMap _).symm
  p_add h g := by rw [h, g, RingHom.map_add]
  p_mul h g := by rw [h, g, RingHom.map_mul]
  q_add h g := congrArg₂ (·+·) h g
  q_mul h g := by rw [h, coeff_C_mul, g]
  p_diff _ _ := (RingHom.map_zero _).symm
  q_diff _ _ := rfl

theorem tap_coeff (w : D.Twist Slot) (s : Chord)
    {y : Sheet (Band R)} (hz : y.z = vecMap Nil.C z) (x : Ten (Band R)) :
    coeffV (y.act w.diff (vecMap Nil.C Z) (Nil.C b) x) s =
      tap D (w.freqAt s) z Z b (coeffV x s) := by
  let t := pick (R := R) s
  have h : t.link.vec 1 x (coeffV x s) := fun _ => (t.link_one ..).mpr rfl
  have j (i) : t.link.vec 1 (d4 w.diff x i) (D.sh (w.freqAt s) (coeffV x s) i) :=
    fun _ => (t.link_one ..).mpr rfl
  have v : t.link.vec 0 (vecMap Nil.C Z) Z := fun _ => (t.link_zero ..).mpr rfl
  have a (i) : t.link.vec 0 (d4 w.diff (vecMap Nil.C Z) i) (d4 D Z i) :=
    fun _ => (t.link_zero ..).mpr (w.diff_C ..)
  have r : t.link.vec 0 y.z z := hz ▸ (show t.link.vec 0 (vecMap Nil.C z) z from
    fun _ => (t.link_zero ..).mpr rfl)
  have c : t.link.rel 0 (Nil.C b) b := (t.link_zero ..).mpr rfl
  have e : t.link.vec 1 (y.act w.diff (vecMap Nil.C Z) (Nil.C b) x)
      (tap D (w.freqAt s) z Z b (coeffV x s)) := by
    unfold Sheet.act tap; reckon
  exact funext fun i => (t.link_one ..).mp (e i)

end

open Nil RateLink

variable (D)

private theorem shifted (p : Four R[ε]) (x : ι → R[ε]) (i) :
    (atFst D).vec 0 (D.onDual.sh p x i) (D.sh (fstV p) (fstV x) i) :=
  fun _ => rfl

theorem fst_tap (p z Z : Four R[ε]) (b : R[ε]) (x) :
    fstV (tap D.onDual p z Z b x) =
      tap D (fstV p) (fstV z) (fstV Z) b.fst (fstV x) := by
  apply funext
  change (atFst D).vec 0 (tap D.onDual p z Z b x) _
  unfold tap
  have c : (atFst D).rel 0 b b.fst := rfl
  reckon [vec_fst D x, vec_fst D z, vec_fst D Z, shifted D p x]

theorem fst_slotJ (y : Sheet R[ε]) (p w : Four R[ε]) :
    fstV (y.slotJ D.onDual p w) = y.fst.slotJ D (fstV p) (fstV w) := by
  apply funext
  change (atFst D).vec 0 (y.slotJ D.onDual p w) _
  unfold Sheet.slotJ
  have a : (atFst D).vec 0 y.g y.fst.g := fun _ => rfl
  have c : (atFst D).vec 0 y.z y.fst.z := fun _ => rfl
  reckon [vec_fst D w, shifted D p w]

/-! ## Reading the equation at a single slot -/

variable {D} {y : Sheet (Band R)} {b : Sheet R}

omit [Algebra ℚ R] in
private theorem gap (h : Lineup b y) (j : Slot) :
    FaceV {j} (y - vecMap Nil.C b) (Sheet.wave (coeffV y.g {j})) := by
  have e : y - vecMap Nil.C b = Sheet.wave (y.g - vecMap Nil.C b.g) := by
    have r : mix b (vecMap Nil.C b.g) = vecMap Nil.C b := by funext i; cases i <;> rfl
    simpa only [h.mix_form, r] using mix_sub b y.g (vecMap Nil.C b.g)
  rw [e]
  apply FaceV.wave
  refine FaceV.mk ?_ ?_
  · funext i; simp [coeffV, vecMap, coeff_C]
  · intro s hs
    have n := card_lt_card hs
    rw [card_singleton] at n
    rw [show s = ∅ from card_eq_zero.mp (by omega), ← coeffV_sub, h.anchor]
    funext i; simp [coeffV, vecMap, coeff_C]

private theorem read_gap (w : D.Twist Slot) {x z : ι → Band R} {u v : ι → R} {j : Slot}
    (f : FaceV {j} (x - z) u)
    {a} (e : (graph Nil.C (fun i x => (w.diff_C i x).symm)).vec a v z) :
    coeffV x {j} = u := by
  have k := f.coeff
  have zero : coeffV z {j} = 0 := by
    funext i
    have l : Nil.C (v i) = z i := e i
    simp [coeffV, ← l, coeff_C]
  rwa [← coeffV_sub, zero, sub_zero] at k

/-- At a single slot both equations reduce to shifted linearized equations. -/
theorem single_eq (w : D.Twist Slot) (g : b.Good) (h : Lineup b y) (j : Slot) :
    coeffV (y.F w.diff) {j} = b.slotF D (w.freq j) (coeffV y.g {j}) ∧
    coeffV (y.C w.diff) {j} = b.slotC D (w.freq j) (coeffV y.g {j}) := by
  have gr : coeffV (vecMap (Nil.C (ι := Slot)) b) ∅ = b :=
    funext fun i => base_C (ι := Slot) (b i)
  have f : (graph Nil.C (fun i x => (w.diff_C i x).symm)).Fields b (vecMap Nil.C b) :=
    g.graph _ _
  have n := singleton_nonempty j
  rw [← w.freqAt_singleton]
  with_reducible_and_instances
    exact ⟨read_gap w (w.tri.F n (h.good g) (g.map _) gr (gap h j)) f.F,
      read_gap w (w.tri.C n (h.good g) (g.map _) gr (gap h j)) f.C⟩

variable (D b)

theorem slotC_eq (p : Four R) (v : Ten R) :
    b.slotC D p v = b.linC D (Sheet.wave v) + symC b.u p v := by
  let w := (Sheet.wave v).inp D
  let s := Sheet.slotInp D p v
  have e : (Inp.mk w.g 0 0 w.data) = (Inp.mk s.g 0 0 s.data) := by
    unfold w
    rw [Sheet.wave_inp]
    rfl
  have l : lorenz b.u s.p = lorenz b.u w.p + symC b.u p v := by
    change lorenz b.u (D.sh p v) = lorenz b.u (d4 D v) + _
    rw [← lorenz_symbol]
    ein_tensor [lorenz, d4, Diff.sh, Diff.shift]
  unfold Sheet.slotC Sheet.linC
  rw [Inp.linC_decomp _ _ s, Inp.linC_decomp _ _ w, e, l, add_right_comm]

variable {b D} [Epoch] {e d : ℝ} {r : Rig D} {j : Slot}
variable {V : Four R} {T : R →+* R}

namespace Track

variable (g : Track r W e d b j V T) {a : ℝ}
variable (h : Lineup b y)
include g h

/-- Symbol constraint of the singleton amplitude. -/
theorem symbol (pos : 0 ≤ a) (c : W.vec a (r.amp y j))
    (res : W.vec (-200) (coeffV (y.C r.high.diff) {j})) :
    W.vec (a + (e-1)) (symC b.u (r.P j.1) (r.amp y j)) := by
  have w := amp_to_slot g.sized c
  have l : ∀ p P : Four R, ∀ k : R, ∀ v, symC b.u (p + k • P) v =
      symC b.u p v + k • symC b.u P v := by
    intro p P k v; ein_tensor [symC, mv]
  rw [(single_eq r.high g.funded.toGood h j).2, slotC_eq, freq, l, ← add_assoc] at res
  have u : W.vec (a+(e-1)) (b.linC D (Sheet.wave (coeffV y.g {j})) +
      symC b.u (r.low.freq j) (coeffV y.g {j})) := by
    reckon [g.low j, g.funded, g.slope, g.lt]
  have v := (res.mono (by price [g.lt, g.nonneg])).sub u
  rw [add_sub_cancel_left] at v
  have z := v.smul (g.sharp_stamp j).inv
  rw [(g.sharp_stamp j).undo] at z
  rw [Rig.amp, (symC_linear ..).map_smul]
  exact (z.smul g.sized.inv_h).mono (by price)

theorem steering (pos : 0 ≤ a) (c : W.vec a (r.amp y j))
    (res : W.vec (-200) (coeffV (y.F r.high.diff) {j})) :
    W.vec (a + (Ep.z-e)) (steer D V (r.amp y j)) := by
  rw [(single_eq r.high g.funded.toGood h j).1] at res
  have o : W.vec (-190) (op D b .e (r.high.freq j) (r.amp y j)) := by
    rw [Rig.amp, (op_linear D g.funded.toGood ..).smul (r.const_inverse)]
    exact (res.smul g.sized.inv_h).mono (by price [g.lt, g.nonneg])
  have err := g.error .e c
  have k := ((o.smul g.stamp.inv).mono (by price [g.hi, g.z_nonneg])).sub err
  rw [sub_sub_cancel] at k
  exact k.mono (by price)

end Track
end Fab

/-! ## Canonical voices -/

open Fab
namespace Engine

variable (u : Engine D) (U : Four (Band R[ε])) (j : Slot)

/-- Canonical amplitude. -/
def voice : Ten R[ε] := u.rig.amp (u.clean U) j

/-- gauge vector in nominal amplitude units -/
def bend : Four R := (inverse u.rig.h).fst • fstV (coeffV U {j})

variable {u U} [Epoch] {e d : ℝ}

namespace Ready
variable (h : u.Ready U e d)

include h in
theorem correction :
    coeffV (u.curr U).g {j} =
    tap D.onDual (u.freq j) u.actual.z (vecMap still u.chart) (still u.boost)
      (coeffV u.sol.g {j}) +
    u.actual.slotJ D.onDual (u.freq j) (coeffV U {j}) := by
  have z : u.sol.z = vecMap Nil.C u.actual.z := funext fun _ => congrFun h.lineup.aux _
  have x : coeffV u.first.g {j} =
      tap D.onDual (u.rig.high.freqAt {j}) u.actual.z (vecMap still u.chart) (still u.boost)
        (coeffV u.sol.g {j}) := tap_coeff _ _ _ _ _ z _
  have k := (u.rig.high.tri.J h.good h.lineup.base (h.toSettled.face j)).coeff
  rw [u.rig.high.freqAt_singleton] at x k
  exact congrArg₂ (·+·) x k

omit [Epoch] in
set_option backward.isDefEq.respectTransparency.types false in
theorem pert : u.voice U j = u.amp j +
    pairVar 0 ((inverse u.rig.h).fst • fstV (coeffV (u.curr U).g {j})) := by
  have m := u.clean_coeff U (slot_ne_top j)
  rw [voice, Rig.amp, m, smul_add]
  refine congrArg₂ (·+·) rfl ?_
  funext i
  ext <;> simp [pairVar]

omit [Epoch] in
theorem voice_fst : fstV (u.voice U j) = fstV (u.amp j) := by
  rw [pert]; funext i; exact add_zero _

include h in
theorem voice_snd :
    sndV (u.voice U j) = sndV (u.amp j) +
      (tap D (fstV (u.freq j)) u.rig.base.fst.z u.chart u.boost (fstV (u.amp j)) +
       u.rig.base.fst.slotJ D (fstV (u.freq j)) (u.bend U j)) := by
  have c : ∀ i, D i (inverse u.rig.h).fst = 0 :=
    fun i => congrArg TrivSqZeroExt.fst (u.rig.const_inverse i)
  rw [pert, h.correction, h.repositions.same, bend, slotJ_smul (hc := c)]
  have k : fstV (u.amp j) = (inverse u.rig.h).fst • fstV (coeffV u.sol.g {j}) := rfl
  rw [k, tap_smul (h := c)]
  have add (x y : Ten R[ε]) : fstV (x+y) = fstV x + fstV y := rfl
  rw [add, fst_tap, fst_slotJ, smul_add]
  rfl

include h in
private theorem deposit :
    fstV (u.debt j + u.actual.slotJ D.onDual (u.freq j) (coeffV U {j})) =
      sndV (coeffV (u.clean U).g {j}) := by
  have k := (u.rig.high.tri.J h.good h.lineup.base (h.toSettled.face j)).coeff
  rw [u.rig.high.freqAt_singleton] at k
  have m := u.clean_coeff U (slot_ne_top j)
  rw [debt, add_assoc, Engine.freq, ← k, m]
  rfl

open RateLink

include h in
private theorem fst_row (x : Ten R[ε]) :
    fstV (Helix.W u.actual.u (u.rig.P j.1) (partner u j.1) x) =
      Helix.W u.rig.base.fst.u (fstV (u.rig.P j.1)) (u.n j.1) (fstV x) := by
  rw [h.repositions.same, ← h.home.partner_fst]
  apply funext
  change (atFst D).vec 0 (Helix.W u.actual.u (u.rig.P j.1) _ x) _
  reckon [h.actual.toGood.fst_link D, vec_fst D (u.rig.P j.1),
    vec_fst D (partner u j.1), vec_fst D x]

include h

theorem h_mul_snd (x : ι → R[ε]) :
    sndV (u.rig.h • x) = u.rig.h.fst • sndV x := by
  funext i; simp [sndV, h.h_fixed]

theorem boundary [Ladder] :
    vecMap (u.trace j.1)
      (Helix.W u.rig.base.fst.u (fstV (u.rig.P j.1)) (u.n j.1)
        (sndV (u.voice U j))) = 0 := by
  let x := u.debt j + u.actual.slotJ D.onDual (u.freq j) (coeffV U {j})
  have a : vecMap (u.trace j.1)
      (fstV (Helix.W u.actual.u (u.rig.P j.1) (partner u j.1) x)) = 0 :=
    congrArg fstV ((h.home.track_dirty j).boundary (h.single j) (h.home.normal j.1))
  unfold x at a
  rw [h.fst_row, h.deposit, ← restore u.rig, h.h_mul_snd, row_smul] at a
  have unit : IsUnit u.rig.h.fst :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mp u.rig.unit_h
  funext i
  apply (unit.map (u.trace j.1)).mul_left_cancel
  rw [vecMap, Pi.zero_apply, ← RingHom.map_mul, mul_zero]
  exact congrFun a i

end Ready

end Engine

/-! ## Error identity for helicity

We isolate the fixed-frame algebra and gauge cancellation before
pricing. -/

namespace Fab

open ER.Raw
variable (D) (y : Sheet R) (p P n e : Four R) (k : R)

/-- Circular component (when e is the circular axis). -/
def note (e : Four R) (a : Ten R) : R := half * bil a e e

/-- How a modulating factor enters the reading. -/
def mark (r : Four R) (a : Ten R) (n e : Four R) : R :=
  half * Helix.row (fun i => r i • a) n e

/-- lower order part (still to be divided by k) -/
def tail (a : Ten R) : R :=
  half * (Helix.row (D.sh p a) n e -
    Helix.r y.g (d4 D y.g) y.z (d4 D P) n e (Helix.W y.u P n a))

def score (a : Ten R) : R :=
  note e a + inverse k * tail D y p P n e a

theorem score_eq (a : Ten R) :
    Helix.T y.g y.u (d4 D y.g) y.z P (d4 D P) n e (inverse k) a (D.sh p a) =
      score D y p P n e k a := by
  rw [Helix.T, helix_bil, score, note, tail, mul_add]
  rw [mul_left_comm half (inverse k)]

private theorem r_add (v w : Four R) :
    Helix.r y.g (d4 D y.g) y.z (d4 D P) n e (v+w) =
      Helix.r y.g (d4 D y.g) y.z (d4 D P) n e v +
        Helix.r y.g (d4 D y.g) y.z (d4 D P) n e w := by
  ein_tensor [Helix.r, Helix.row, helix_bil, bil, dotProduct]

private theorem r_smul (c : R) (v : Four R) :
    Helix.r y.g (d4 D y.g) y.z (d4 D P) n e (c • v) =
      c * Helix.r y.g (d4 D y.g) y.z (d4 D P) n e v := by
  ein_tensor [Helix.r, Helix.row, helix_bil, bil, dotProduct]

theorem score_add (a b) :
    score D y p P n e k (a+b) =
      score D y p P n e k a + score D y p P n e k b := by
  unfold score tail; rw [row_add, r_add]
  ein_tensor [note, Helix.row, helix_bil, bil, Diff.sh, Diff.shift, D.add]

theorem score_smul (c : R) (a) :
    score D y p P n e k (c • a) =
      c * score D y p P n e k a + inverse k * mark (fun i => D i c) a n e := by
  unfold score tail; rw [row_smul, r_smul]
  ein_tensor [note, mark, Helix.row, helix_bil, bil, Diff.sh, Diff.shift, smul_eq_mul, D.mul]

theorem mark_add (r s : Four R) (a) :
    mark (r+s) a n e = mark r a n e + mark s a n e := by
  ein_tensor [mark, Helix.row, helix_bil, bil]

theorem mark_smul (c : R) (r : Four R) (a) :
    mark (c • r) a n e = c * mark r a n e := by
  ein_tensor [mark, Helix.row, helix_bil, bil]

theorem mark_zero (a) : mark 0 a n e = 0 := by
  ein_tensor [mark, Helix.row, helix_bil, bil]

variable {D P n e}

private theorem symJ_note (he : P ⬝ᵥ e = 0) (v) :
    note e (symJ y.g P v) = 0 := by
  ein_tensor [note, symJ, bil, symMul, dotProduct] with [he]

/-- Cancellation across orders. The r-term accounts for the metric
and carrier derivatives here; derivative of the gauge vector always
drops out. -/
theorem across (g : y.Good) (he : P ⬝ᵥ e = 0) (hn : P ⬝ᵥ n = 1)
    (h : D.CurlFree P) (v) :
    tail D y p P n e (symJ y.g P v) = - note e (y.slotJ D p v) := by
  rw [tail, row_symJ g.inv hn]
  ein_tensor [Helix.r, Helix.row, helix_bil, bil, note, d4, Sheet.slotJ, J, physD, symJ, symMul,
    mv, dotProduct, Diff.sh, Diff.shift, smul_eq_mul, D.mul, D.sum, D.add, D.rat, D.ofNat]
    with [he, hn, h]

variable {k}

theorem score_gauge (g : y.Good) (he : P ⬝ᵥ e = 0) (hn : P ⬝ᵥ n = 1)
    (h : D.CurlFree P) (const : ∀ i, D i k = 0) (unit : IsUnit k) (v) :
    score D y p P n e k (y.slotJ D (p + k • P) v) =
      inverse k * tail D y p P n e (y.slotJ D p v) := by
  rw [slotJ_shift, score_add, score_smul,
    show (fun i => D i k) = 0 from funext const,
    mark_zero, mul_zero, add_zero, score, score, symJ_note y he,
    zero_add, across y p g he hn h, ← mul_assoc k, Ring.mul_inverse_cancel k unit,
    one_mul]
  ring

variable (D P n e)

/-- Variation of the leading circular component on the current
screen (verification when we build the screen). -/
def shiftNote (δg : Ten R) (δP : Four R) (es : Basis2 R)
    (a δ : Ten R) : R :=
  note e δ + bil a (Helix.de δg es e) e + mark δP a n e

private theorem chart_eq (δg : Ten R) (es : Basis2 R) (a : Ten R) (Z : Four R) (b : R) :
    Helix.chart δg Z (d4 D Z) b y.z P (d4 D P) n es e a (D.sh p a) =
      bil a (Helix.de δg es e) e + note e (tap D p y.z Z b a) +
        mark (fun i => D i (Z ⬝ᵥ P)) a n e := by
  have dp (i) : D i (Z ⬝ᵥ P) = (d4 D Z i ⬝ᵥ P) + (Z ⬝ᵥ d4 D P i) := by
    simp [d4, dotProduct, D.sum, D.mul, sum_add_distrib]
  rw [Helix.chart, mul_add, ← add_assoc, helix_bil, helix_bil]
  simp only [dp]; rfl

variable {D P n e}

theorem score_phase (const : ∀ i, D i k = 0) (unit : IsUnit k) (c : R) (a) :
    score D y p P n e k ((k*c) • a) =
      k*c * score D y p P n e k a + mark (fun i => D i c) a n e := by
  have d : (fun i => D i (k*c)) = k • fun i => D i c := by
    funext; rw [D.mul, const, zero_mul, zero_add]; rfl
  rw [score_smul, d, mark_smul, ← mul_assoc (inverse k),
    Ring.inverse_mul_cancel k unit, one_mul]

theorem score_reset (unit : IsUnit k) (c : R) (δP w : Four R)
    (dc : (fun i => D i c) = k • δP + w) (a) :
    score D y p P n e k (c • a) =
      c * score D y p P n e k a + (mark δP a n e + inverse k * mark w a n e) := by
  rw [score_smul, dc, mark_add, mark_smul, mul_add]
  rw [← mul_assoc (inverse k), Ring.inverse_mul_cancel k unit, one_mul]

theorem remainder (g : y.Good) (he : P ⬝ᵥ e = 0) (hn : P ⬝ᵥ n = 1)
    (h : D.CurlFree P) (const : ∀ i, D i k = 0) (unit : IsUnit k)
    {Z δP w v : Four R} {a δ A : Ten R} {b c : R} (es : Basis2 R) (δg)
    (dc : (fun i => D i c) = k • δP + w)
    (eq : δ = A + (tap D (p + k • P) y.z Z b a + y.slotJ D (p + k • P) v)) :
    score D y p P n e k (A + c • a) +
        Helix.chart δg Z (d4 D Z) b y.z P (d4 D P) n es e a (D.sh p a) -
        (c - k * (Z ⬝ᵥ P)) * score D y p P n e k a -
        shiftNote n e δg δP es a δ =
      inverse k * (tail D y p P n e δ + mark w a n e -
        tail D y p P n e (tap D p y.z Z b a) -
        tail D y p P n e (y.slotJ D p v)) := by
  have r := congrArg (score D y p P n e k) eq
  rw [tap_shift, score_add, score_add, score_add, score_phase y p const unit,
    score_gauge y p g he hn h const unit, score,
    score.eq_def (a := tap D p y.z Z b a)] at r
  rw [score_add, score_reset y p unit c δP w dc, chart_eq, shiftNote]
  linear_combination -r

attribute [local reckon_unfold] Helix.r Helix.row mark Diff.sh Diff.shift

/-- Nominal reading and correction algebra inputs. -/
structure Staff (D : Diff (Fin 4) R) (W : Worth R) (H : ℝ)
    (y : Sheet R) (p P n : Four R) (k : R) : Prop where
  slope : W.Slope 0 D
  funds : y.Funded W 0
  low : W.vec 0 p
  carrier : W.vec 0 P
  axis : W.vec 0 n
  stamp : Stamp W H k
  pos : 0 < H
  curl : D.CurlFree P
  const (i) : D i k = 0
  norm : P ⬝ᵥ n = 1

namespace Staff

variable {y p} {H : ℝ} (s : Staff D W H y p P n k)
variable {a : Ten R} {m : ℝ}
include s

theorem tail_cost (ce : W.vec 0 e) (h : W.vec m a) :
    W.pay m (tail D y p P n e a) := by
  unfold tail
  reckon [s.slope, s.funds, s.low, s.carrier, s.axis]

theorem nominal (ce : W.vec 0 e) (h : W.vec m a) :
    W.pay (m-H) (score D y p P n e k a - note e a) := by
  rw [score, add_sub_cancel_left]
  reckon [s.stamp.inv, s.tail_cost ce h]

/-- A posteriori price for the gauge mover from the metric change. -/
theorem mover {v} (h : W.vec (m+H) (y.slotJ D (p+k • P) v))
    (c : Priced W v) : W.vec m v := by
  apply c.boost (neg_lt_zero.mpr s.pos)
  intro z _ cv
  have eq : k • v = Helix.W y.u P n (y.slotJ D (p + k • P) v - y.slotJ D p v) := by
    rw [slotJ_shift, add_sub_cancel_left, row_smul, row_symJ s.funds.inv s.norm]
  rw [← s.stamp.undo v, eq]
  reckon [slotJ_cost D y p s.slope s.funds s.low cv, s.funds, s.carrier, s.axis, s.stamp.inv]

/-- No bound on the reset itself is needed. -/
theorem drift (ce : W.vec 0 e) (he : P ⬝ᵥ e = 0)
    {Z δP w v : Four R} {δ A : Ten R} {b c : R} (es : Basis2 R) (δg)
    (dc : (fun i => D i c) = k • δP + w)
    (eq : δ = A + (tap D (p + k • P) y.z Z b a + y.slotJ D (p + k • P) v))
    (cz : W.vec 0.005 Z) (cb : W.pay 0.005 b) (cw : W.vec 0.12 w)
    (priced : Priced W v) (ca : W.vec 0.006 a)
    (actual : W.vec (m+H) A) (cheap : W.vec m δ) (bound : 0.126 ≤ m) :
    W.pay (m-H) (score D y p P n e k (A + c • a) +
      Helix.chart δg Z (d4 D Z) b y.z P (d4 D P) n es e a (D.sh p a) -
      (c - k * (Z ⬝ᵥ P)) * score D y p P n e k a -
      shiftNote n e δg δP es a δ) := by
  rw [remainder y p s.funds.toGood he s.norm s.curl s.const s.stamp.unit es δg dc eq]

  have t : W.vec m (tap D p y.z Z b a) := by
    unfold tap; reckon [s.funds, s.slope, s.low]
  have mv : W.vec m v := by
    apply s.mover _ priced
    rw [← sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add'.mpr eq), tap_shift]
    reckon [s.carrier, s.stamp.cost, s.pos]
  reckon [s.tail_cost ce cheap, s.tail_cost ce t, s.stamp.inv, s.axis,
    s.tail_cost ce (slotJ_cost D y p s.slope s.funds s.low mv)]

end Staff

/-- First component of a unit stamp. -/
theorem Stamp.fst {addr : ℝ} {x : R[ε]} {a} (h : Stamp (W.dual addr) a x) :
    Stamp W a x.fst :=
  .of_product h.cost.1 h.inv.1 (congrArg TrivSqZeroExt.fst h.right)

end Fab

/-! ## Screen reconstruction and energy

Only need a screen for the carrier; adaptation also to an auxiliary
null partner is handled inside the pointwise symbol algebra.
-/

namespace Fab

open ER.Raw

variable {I k : R} {x y : Ten R} {es : Basis2 R}

/-- Circular note adjusted for the partner normalization. -/
def lead (es : Basis2 R) (k I : R) (x : Ten R) : R :=
  k * note (Helix.circ I es) x

variable (es) in
theorem circular (h : I * I = -1) (x) :
    note (Helix.circ I es) x = readTT es x 0 + I * readTT es x 1 := by
  change note _ x =
    half * (bil x (es 0) (es 0) - bil x (es 1) (es 1)) + I * bil x (es 0) (es 1)
  ein_tensor [note, bil, Helix.circ] with [h]

/-- Budgeted room for a pair of waves. -/
structure Room (W : Worth R) (g u : Ten R) (P Q : Four R)
    (es : Basis2 R) (k I : R) : Prop where
  inv : IsInv g u
  pair : PairNull u P Q
  screen : Screen g P es
  sq : I*I = -1
  g_cost : W.vec 0 g
  u_cost : W.vec 0 u
  P_cost : W.vec 0 P
  Q_cost : W.vec 0 Q
  axes (i) : W.vec 0 (es i)
  stamp : Stamp W 0 k
  imag : W.pay 0 I

variable {g u : Ten R} {P Q : Four R} {a : ℝ}
variable (h : Room W g u P Q es k I)
include h

namespace Room

theorem carry {V : Worth R} (c : Carry W V 0) : Room V g u P Q es k I :=
  ⟨h.inv, h.pair, h.screen, h.sq, c.same_vec h.g_cost, c.same_vec h.u_cost, c.same_vec h.P_cost,
    c.same_vec h.Q_cost, fun i => c.same_vec (h.axes i),
    ⟨h.stamp.unit, c.same h.stamp.cost, c.same h.stamp.inv⟩, c.same h.imag⟩

theorem neg : -I * -I = -1 := by rw [neg_mul_neg, h.sq]

theorem read_tt (pos : W.pay a (lead es k I x)) (neg : W.pay a (lead es k (-I) x)) :
    W.vec a (readTT es x) := by
  have p := h.stamp.inv.mul pos
  have q := h.stamp.inv.mul neg
  rw [lead, ← mul_assoc, h.stamp.left, one_mul, circular _ h.sq] at p
  rw [lead, ← mul_assoc, h.stamp.left, one_mul, circular _ h.neg] at q
  have x0 (u v : R) : u = half*(u+I*v + (u + -I*v)) := by ein_tensor
  have x1 (u v : R) : v = -I*(half*(u+I*v - (u + -I*v))) := by ein_tensor with [h.sq]
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [x0 (readTT es x 0) (readTT es x 1)]; reckon
  · rw [x1 (readTT es x 0) (readTT es x 1)]; reckon [h.imag]

theorem trim (c : W.vec a (symC u P x)) :
    ∃ z, symC u P (x-z) = 0 ∧ W.vec a z :=
  ⟨liftC g u P Q (symC u P x),
    by rw [(symC_linear u P).map_sub, liftC_right h.inv h.pair, sub_self],
    by reckon [h.g_cost, h.u_cost, h.P_cost, h.Q_cost]⟩

theorem build (c : W.vec a (symC u P x))
    (pos : W.pay a (lead es k I x)) (neg : W.pay a (lead es k (-I) x))
    (r : W.vec a (readX u P Q x)) :
    W.vec a x := by
  obtain ⟨z, e, w⟩ := h.trim c
  have d := gauge_sub h.inv h.pair h.screen e
  rw [(readTT_linear es).map_sub, (readX_linear u P Q).map_sub,
    eq_sub_iff_add_eq, eq_sub_iff_add_eq] at d
  rw [← d]
  reckon [h.read_tt pos neg, h.g_cost, h.u_cost, h.P_cost, h.Q_cost, h.axes]

omit h in
private def remainder (u : Ten R) (es : Basis2 R) (x y : Ten R) : R :=
  deWitt u x y - 2 * (readTT es x ⬝ᵥ readTT es y)

omit h in
private theorem comm (x y) : remainder u es x y = remainder u es y x := by
  unfold remainder
  rw [dotProduct_comm]
  ein_tensor [deWitt, Raw.pair, tr, raiseBoth]

omit h in
private theorem sub (x y z) :
    remainder u es x (y-z) = remainder u es x y - remainder u es x z := by
  unfold remainder
  rw [(deWitt_linear u x).map_sub, (readTT_linear es).map_sub, dotProduct_sub,
    mul_sub, sub_sub_sub_comm]

private theorem echo {a b : ℝ} (le : a ≤ b) (cx : W.vec a (symC u P x))
    (cy : W.vec a (symC u P y)) (xb : W.vec b x) (yb : W.vec b y) :
    W.pay (a+b) (remainder u es x y) := by
  obtain ⟨z, d, xz⟩ := h.trim cx
  obtain ⟨w, e, yw⟩ := h.trim cy
  have r : remainder u es (y-w) (x-z) = 0 :=
    sub_eq_zero.mpr (deWitt_screen h.inv h.pair h.screen e d)
  rw [sub, sub_eq_zero, comm (y-w) x, sub, sub_eq_iff_eq_add] at r
  rw [r]
  unfold remainder
  reckon [h.axes, h.u_cost]

theorem energy {a b} (le : a ≤ b) (cx : W.vec a (symC u P x))
    (cy : W.vec a (symC u P y)) (xb : W.vec b x) (yb : W.vec b y) :
    W.pay (a+b) (half * k^2 * deWitt u x y -
      half * (lead es k I x * lead es k (-I) y + lead es k (-I) x * lead es k I y)) := by
  have c : half * k^2 * (2 * (readTT es x ⬝ᵥ readTT es y)) =
      half * (lead es k I x * lead es k (-I) y + lead es k (-I) x * lead es k I y) := by
    unfold lead dotProduct
    rw [Fin.sum_univ_two, circular _ h.sq, circular _ h.neg, circular _ h.neg, circular _ h.sq]
    ein_tensor with [h.sq]
  rw [← c, ← mul_sub]
  change W.pay _ (_ * remainder u es x y)
  reckon [h.stamp.cost, h.echo le cx cy xb yb]

end Room

end Fab
namespace Fab

open ER.Raw

/-! ### Screen in the current geometry -/

def swivel (δg : Ten R) (δP n : Four R) (es : Basis2 R) (e : Four R) : Four R :=
  Helix.de δg es e - (δP ⬝ᵥ e) • n

def turned (δg : Ten R) (δP n : Four R) (es : Basis2 R) : Basis2 R[ε] :=
  fun i => pairVar (es i) (swivel δg δP n es (es i))

variable {δg : Ten R} {P δP n : Four R} {es : Basis2 R}

set_option backward.isDefEq.respectTransparency.types false in
theorem swivel_circ (I : R) :
    Helix.circ (still I) (turned δg δP n es) =
      pairVar (Helix.circ I es) (swivel δg δP n es (Helix.circ I es)) := by
  funext i; ext
  · rfl
  simp only [Helix.circ, turned, pairVar, still, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mk, DualNumber.snd_mul, TrivSqZeroExt.fst_mk]
  ein_tensor [swivel, dotProduct, Helix.de, helix_bil, bil]

omit [Algebra ℚ R] in
theorem dot_dual (x y : Four R[ε]) : x ⬝ᵥ y =
    ⟨fstV x ⬝ᵥ fstV y, sndV x ⬝ᵥ fstV y + fstV x ⬝ᵥ sndV y⟩ := by
  ext <;> simp [dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
    fstV, sndV, sum_add_distrib, add_comm]

omit [Algebra ℚ R] in
theorem bil_dual (g : Ten R[ε]) (x y : Four R[ε]) :
    bil g x y =
      ⟨bil (fstV g) (fstV x) (fstV y),
       bil (sndV g) (fstV x) (fstV y) +
       bil (fstV g) (sndV x) (fstV y) +
       bil (fstV g) (fstV x) (sndV y)⟩ := by
  have e (i) := dot_dual (unpack g i) y
  have f : fstV (mv g y) = mv (fstV g) (fstV y) :=
    funext fun i => congrArg TrivSqZeroExt.fst (e i)
  have s : sndV (mv g y) = mv (sndV g) (fstV y) + mv (fstV g) (sndV y) :=
    funext fun i => congrArg TrivSqZeroExt.snd (e i)
  simp only [← helix_bil, Helix.bil]
  rw [dot_dual, f, s, dotProduct_add, ← add_assoc, add_comm (_ ⬝ᵥ _) (_ ⬝ᵥ _)]

theorem screen_turned {g : Ten R[ε]} {P : Four R[ε]}
    (s : Screen (fstV g) (fstV P) es)
    (p : fstV P ⬝ᵥ n = 1)
    (transverse : ∀ i, bil (fstV g) (es i) n = 0) :
    Screen g P (turned (sndV g) (sndV P) n es) where
  ker i := by
    rw [dot_dual]
    refine TrivSqZeroExt.ext (s.ker i) ?_
    change sndV P ⬝ᵥ es i + fstV P ⬝ᵥ swivel (sndV g) (sndV P) n es (es i) = 0
    rw [swivel, dotProduct_sub, dotProduct_smul, p, Helix.de]
    simp [s.ker]
  ortho i j := by
    rw [bil_dual]
    have r : bil (sndV g) (es i) (es j) +
        bil (fstV g) (swivel (sndV g) (sndV P) n es (es i)) (es j) +
        bil (fstV g) (es i) (swivel (sndV g) (sndV P) n es (es j)) = 0 := by
      ein_tensor [swivel, Helix.de, helix_bil, bil] with [transverse, s.ortho]
    have k := s.ortho i j
    split
    · rw [ite_eq_left ‹_›] at k
      exact TrivSqZeroExt.ext k r
    · rw [ite_eq_right ‹_›] at k
      exact TrivSqZeroExt.ext k r

set_option backward.isDefEq.respectTransparency.types false in
theorem derivative (k : R[ε]) (fst : k.fst = 1) (snd : k.snd = δP ⬝ᵥ n)
    (x : Ten R[ε]) (e : Four R) :
    k * note (pairVar e (swivel δg δP n es e)) x =
      ⟨note e (fstV x), shiftNote n e δg δP es (fstV x) (sndV x)⟩ := by
  have half_dual : (half : R[ε]) = still half :=
    ((algebraMap R R[ε]).map_rat_algebraMap _).symm
  rw [note, bil_dual, half_dual]
  have f (z) : fstV (pairVar e z) = e := rfl
  have g (z) : sndV (pairVar e z) = z := rfl
  rw [f, g]
  ext
  · rw [TrivSqZeroExt.fst_mul, fst, one_mul]; rfl
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, still, fst, snd,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
    ein_tensor [swivel, bil, shiftNote, note, mark, dotProduct, Helix.row, helix_bil]

/-- Partner from vector n. -/
def partnerQ (g : Ten R) (P n : Four R) : Four R :=
  mv g n - (half * quad g n) • P

theorem pairQ {g u} (h : IsInv g u) (null : quad u P = 0) (p : P ⬝ᵥ n = 1) :
    PairNull u P (partnerQ g P n) := by
  have q : quad g n = quad u (mv g n) := by
    ein_tensor [quad, bil, mv] with [h]
  rw [partnerQ, q]
  exact partner_pair null (by ein_tensor [mv, bil, dotProduct] with [h, p])

theorem fstQ {g u : Ten R[ε]} (h : IsInv g u) (P n : Four R[ε])
    (null : quad (fstV g) (fstV n) = 0) :
    fstV (mv u (partnerQ g P n)) = fstV n := by
  rw [partnerQ, Engine.mv_sub, Engine.mv_smul, h.symm.mv_mv]
  have z : (quad g n).fst = 0 := by rw [quad, bil_dual]; exact null
  funext i; simp [fstV, z]

/-- Price after applying a hom (here trace). -/
def atMap (W : Worth R) (T : R →+* R) : Worth R where
  pay a x := W.pay a (T x)
  mono' h e := h.mono e
  zero' := by rw [RingHom.map_zero]; exact .zero
  add' h k := by rw [RingHom.map_add]; exact h.add k
  mul' h k := by rw [RingHom.map_mul]; exact h.mul k
  rat' q := by rw [T.map_rat_algebraMap]; exact W.rat' _

open RateLink

set_option backward.isDefEq.respectTransparency.types false in
theorem read_trace {u x : Ten R[ε]} {P Q : Four R[ε]} {T : R[ε] →+* R[ε]}
    (kill : vecMap T (pairVar 0
      (Helix.W (fstV u) (fstV P) (fstV (mv u Q)) (sndV x))) = 0) :
    vecMap T (readX u P Q x) = vecMap T (readX u P Q (vecMap still (fstV x))) := by
  let B := shadow (Diff.silent (Fin 4) R)
  let y := vecMap still (fstV x)
  have dx : B.vec 1 (x-y) (sndV x) := shadow_one.mpr (by
    funext i; ext <;> simp [y, vecMap, still, fstV, pairVar, sndV])
  have un : B.vec 0 (mv u Q) (fstV (mv u Q)) := shadow_zero.mpr rfl

  have cu : B.vec 0 u (fstV u) := shadow_zero.mpr rfl
  have cp : B.vec 0 P (fstV P) := shadow_zero.mpr rfl
  have s : B.vec 1 (Helix.W u P (mv u Q) (x-y))
      (Helix.W (fstV u) (fstV P) (fstV (mv u Q)) (sndV x)) := by reckon
  have E : Helix.W u P (mv u Q) (x-y) = readX u P Q (x-y) := by
    rw [Helix.W, helix_bil]; rfl
  rw [E] at s
  rw [← shadow_one.mp s, (readX_linear u P Q).map_sub] at kill
  funext i
  have h := congrFun kill i
  rw [vecMap, Pi.sub_apply, RingHom.map_sub] at h
  exact sub_eq_zero.mp h

end Fab

namespace Engine

open ER.Raw

/-! ## Sharp estimate -/

/-- The outlook includes clear readings. -/
structure Key [Epoch] (u : Engine D) (U : Four (Band R[ε]))
    (e d : ℝ) (v : Option Bool → Worth R) (r : ℝ) (q : Reading R) : Prop
    extends u.Visit U e d v r where
  reads : u.Clear e v r q

section
variable (u : Engine D) (U : Four (Band R[ε])) (q : Reading R)

def partnerCov (i : Bool) :=
  partnerQ u.rig.base.g (u.rig.P i) (Fab.partner u i)

def spun (i : Bool) :=
  turned u.rig.base.snd.g (sndV (u.rig.P i)) (u.n i) (q.screen i)

def goodTone (j : Slot) :=
  lead (u.spun q j.1) (u.everywhere.k j.1) (u.rig.imag j) (u.voice U j)

def badTone (j : Slot) :=
  lead (u.spun q j.1) (u.everywhere.k j.1) (-u.rig.imag j) (u.voice U j)

/-- Oscillatory reading as a pair of coefficients, before taking trace. -/
def test (j : Slot) (axis : Four R) : R[ε] :=
  ⟨u.T j axis (fstV (u.amp j)), u.dT q j axis⟩

/-- Ideal dual endpoint amplitude. -/
def Reading.tag (j : Slot) : R[ε] :=
  ⟨q.lead j, q.shift j * q.lead j⟩

def variation (j : Slot) (axis : Four R) : R :=
  shiftNote (u.n j.1) axis u.rig.base.snd.g (sndV (u.rig.P j.1)) (q.screen j.1)
    (fstV (u.voice U j)) (sndV (u.voice U j))

end

namespace Key

variable [Epoch] [Ladder] {u : Engine D} {U : Four (Band R[ε])}
variable {e d : ℝ} {v : Option Bool → Worth R} {r : ℝ} {q : Reading R}
variable (h : u.Key U e d v r q)
include h

section
variable (j : Slot)

local notation "V" => (v (some (Prod.fst j)))
local notation "W'" => (Worth.dual (v (some (Prod.fst j))) (lid r))

theorem track :
    Track u.rig W' e d u.rig.base j (go u j.1) (foot u j.1) :=
  h.track_canon h.reads j

omit [Ladder] in
theorem bias : (V).vec 0.006 (fstV (u.voice U j)) := by
  rw [Ready.voice_fst]
  exact (h.inherit_cost _).same_vec (h.nominal j)

set_option backward.isDefEq.respectTransparency.types false in
theorem staff : Staff D V (1-e)
    u.rig.base.fst (fstV (u.low j)) (fstV (u.rig.P j.1)) (u.n j.1) (u.k j) where
  slope := (h.budget _).slope.mono (by price [(h.track j).lt])
  funds := (Sheet.funded_dual.mp (h.track j).funded).1.mono (by price [(h.track j).lt])
  low _ := ((h.track j).low j _).1
  carrier _ := ((h.track j).sized.P _ _).1
  axis := h.toDesk.n _ _
  stamp := ((h.track j).sharp_stamp j).fst
  pos := by price [(h.track j).hi]
  curl _ _ := congrArg TrivSqZeroExt.fst (u.rig.P_closed ..)
  const i := congrArg TrivSqZeroExt.fst (sharp_const u.rig j i)
  norm := by
    have k := h.kfst j.1
    change (u.rig.P _ ⬝ᵥ vecMap still (u.n j.1)).fst = 1 at k
    simpa [dotProduct, vecMap, still, fstV, TrivSqZeroExt.fst_sum] using k

omit [Ladder] in
theorem fixed_imag : (u.rig.imag j).snd = 0 := by
  unfold Rig.imag
  split <;> simp [h.I_fixed]

omit [Ladder] in
theorem fixed_sharp : (sharp u.rig j).snd = 0 := by
  have unit : IsUnit u.rig.h.fst :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mp u.rig.unit_h
  apply unit.mul_left_cancel
  have e := congrArg TrivSqZeroExt.snd (show u.rig.h * sharp u.rig j = u.rig.imag j from by
    rw [sharp, ← mul_assoc, Ring.mul_inverse_cancel _ u.rig.unit_h, one_mul])
  simpa only [DualNumber.snd_mul, h.h_fixed, h.fixed_imag, zero_mul, add_zero, mul_zero] using e

omit [Ladder] in
theorem reset : (fun i => D i (q.reset j)) =
    u.k j • sndV (u.rig.P j.1) + sndV (u.low j) := by
  funext i
  rw [h.reads.reset, Engine.freq, Fab.freq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.snd_add, DualNumber.snd_mul,
    h.fixed_sharp, zero_mul, add_zero]
  exact add_comm ..

theorem dlow : (V).vec 0.12 (sndV (u.low j)) := by
  unfold low Rig.low
  dsimp only
  split
  · have e : sndV (u.rig.i • u.rig.a j.1) = u.rig.i.fst • sndV (u.rig.a j.1) := by
      have t : u.rig.i.snd = 0 := h.ok.i_snd
      funext; simp [sndV, t]
    rw [e]
    reckon [(h.track j).sized.i, h.reads.da j.1]
  · exact .zero

omit h [Epoch] [Ladder] in
private theorem T_eq (axis a) :
    u.T j axis a =
      score D u.rig.base.fst (fstV (u.low j)) (fstV (u.rig.P j.1)) (u.n j.1) axis (u.k j) a :=
  score_eq ..

theorem nominal_error {axis} (ca : (V).vec 0 axis) :
    (V).pay (-0.97)
      (u.T j axis (fstV (u.amp j)) - note axis (fstV (u.voice U j))) := by
  rw [T_eq, ← Ready.voice_fst (U := U)]
  exact ((h.staff j).nominal ca (h.bias j)).mono (by price [(h.track j).hi])

theorem drift_error {axis} (ca : (V).vec 0 axis) (he : fstV (u.rig.P j.1) ⬝ᵥ axis = 0)
    {a : ℝ} (pa : 0 ≤ a) (c : (W').vec a (u.voice U j)) :
    (V).pay (a + lid r - (1-e)) (u.dT q j axis - u.variation U q j axis) := by
  have t := h.toReady.voice_snd j
  have eq : fstV (u.freq j) = fstV (u.low j) + u.k j • fstV (u.rig.P j.1) := by
    rw [Engine.freq, Fab.freq]; rfl
  rw [eq, ← Ready.voice_fst (U := U)] at t
  have g := h.inherit_cost (some j.1)
  rw [dT]
  rw [T_eq, T_eq, ← Ready.voice_fst (U := U)]
  exact (h.staff j).drift ca he _ _ (h.reset j) t
    (g.same_vec h.chart) (g.same h.boost) (h.dlow j) ((h.budget _).vector _)
    (h.bias j) ((h.reads.amp j).mono (by price [(h.track j).hi]))
    (fun i => (c i).2) (by price)

theorem lorenz {a} (pa : 0 ≤ a) (c : (W').vec a (u.voice U j)) :
    (W').vec (a + (e-1))
      (Raw.symC u.rig.base.u (u.rig.P j.1) (u.voice U j)) :=
  (h.track j).symbol h.clean_lineup pa c (h.tiny_C _ (slot_ne_top j))

theorem steering {a} (pa : 0 ≤ a) (c : (W').vec a (u.voice U j)) :
    (W').vec (a + (Ep.z-e))
      (steer D.onDual (go u j.1) (u.voice U j)) :=
  (h.track j).steering h.clean_lineup pa c (h.tiny_F _ (slot_ne_top j))

attribute [local reckon_unfold] swivel Helix.de

set_option backward.isDefEq.respectTransparency.types false in
theorem room : Room W' u.rig.base.g u.rig.base.u (u.rig.P j.1) (u.partnerCov j.1)
    (u.spun q j.1) (u.everywhere.k j.1) (u.rig.imag j) := by
  have t := h.track j
  exact {
    inv := t.funded.inv
    pair := pairQ t.funded.inv (h.ok.null j.1) (h.normal j.1)
    screen := screen_turned (h.reads.screen _) (h.staff j).norm (h.reads.transverse _)
    sq := by unfold Rig.imag; split <;> simp [u.rig.I_sq]
    g_cost := t.funded.metric
    u_cost := t.funded.u
    P_cost := t.sized.P _
    Q_cost := by
      unfold partnerCov partnerQ
      reckon [t.funded, t.sized.P, h.partner_cost (some j.1) j.1 le_rfl]
    stamp := h.k_stamp _ _
    imag := t.imag_cost j
    axes := by
      have m : (V).vec (lid r) u.rig.base.snd.g :=
        (Sheet.funded_dual.mp t.funded).2.metric
      have c : (V).vec (lid r) (sndV (u.rig.P j.1)) := by
        unfold sndV; reckon [t.sized.P]
      intro i; unfold spun turned pairVar
      reckon [h.reads.axes, h.toDesk.n j.1 (some j.1)]
  }

theorem to_trace : Carry W' (atMap W' (foot u j.1)) 0 := .free (fun c => (h.track j).trace c)

set_option backward.isDefEq.respectTransparency.types false in
theorem readX_cost : (atMap W' (foot u j.1)).vec 0.006
    (readX u.rig.base.u (u.rig.P j.1) (u.partnerCov j.1) (u.voice U j)) := by
  have z : fstV (mv u.rig.base.u (u.partnerCov j.1)) = u.n j.1 := by
    rw [partnerCov, fstQ (h.room j).inv, h.partner_fst]
    rw [h.partner_fst]; exact h.reads.null _
  have ueq : fstV u.rig.base.u = u.rig.base.fst.u := funext (u.rig.good.fst_link D).u
  change (W').vec _ (vecMap (foot u j.1) _)
  rw [read_trace]
  · apply (h.track j).vec
    unfold vecMap still
    reckon [(h.room j).u_cost, (h.room j).P_cost, (h.room j).Q_cost, h.bias j]
  rw [z, ueq]
  funext i
  exact TrivSqZeroExt.ext (RingHom.map_zero (u.trace j.1)) (congrFun (h.boundary j) i)

/-- Leading component on each circular axis, through error. -/
theorem fit {I : R[ε]} (ci : (W').pay 0 I) (fix : I.snd = 0)
    {a} (pa : 0 ≤ a) (c : (W').vec a (u.voice U j)) :
    (W').pay (a-0.97)
      (foot u j.1 (u.test q j (Helix.circ I.fst (q.screen j.1))) -
        foot u j.1 (lead (u.spun q j.1) (u.everywhere.k j.1) I (u.voice U j))) := by
  let e := Helix.circ I.fst (q.screen j.1)
  have ce : (V).vec 0 e := by unfold e Helix.circ; reckon [h.reads.axes]
  have ker : fstV (u.rig.P j.1) ⬝ᵥ e = 0 := by
    simp [e, Helix.circ, dotProduct_add, dotProduct_smul, (h.reads.screen j.1).ker]
  have snd : (u.everywhere.k j.1).snd = sndV (u.rig.P j.1) ⬝ᵥ u.n j.1 := by
    change (u.rig.P _ ⬝ᵥ vecMap still (u.n j.1)).snd = _
    rw [dot_dual]
    change sndV _ ⬝ᵥ u.n j.1 + fstV _ ⬝ᵥ 0 = _
    rw [dotProduct_zero, add_zero]
  rw [← RingHom.map_sub]
  apply (h.track j).trace
  change (W').pay _ (u.test q j e - _)
  rw [show I = still I.fst from TrivSqZeroExt.ext rfl fix, lead, spun,
    swivel_circ, derivative _ (h.kfst _) snd]
  exact ⟨(h.nominal_error j ce).mono (by price),
    (h.drift_error j ce ker pa c).mono (by price [(h.track j).hi])⟩

omit [Ladder] in
theorem down : Carry W' ((V).dual r) 0.85 :=
  (Carry.refl _).dual (by price) (by price [h.floor])

/-- Good and bad axis estimates work with a provisional loss b. -/
theorem good_match {b} (p : 0 ≤ b) (c : (W').vec (b+0.008) (u.voice U j)) :
    ((V).dual r).pay (b-0.95*e) (foot u j.1 (u.goodTone U q j) - q.tag j) := by
  have tag : ((V).dual r).pay (b-0.95*e)
      (foot u j.1 (u.test q j (u.pos q j)) - q.tag j) :=
    ⟨(h.reads.plus _).mono (by price), (h.reads.dPlus _).mono (by price)⟩
  have f := h.fit j (h.room j).imag (h.fixed_imag _) (by price) c
  rw [← sub_sub_sub_cancel_left (q.tag j) _ (foot u j.1 (u.test q j (u.pos q j)))]
  exact tag.sub (((h.down j).pay f).mono (by price [(h.track j).hi]))

theorem bad {b} (p : 0 ≤ b) (c : (W').vec (b+0.008) (u.voice U j)) :
    ((V).dual (lid r+0.869)).pay (b-0.869) (foot u j.1 (u.badTone U q j)) := by
  have k : Carry W' ((V).dual (lid r+0.869)) 0 := (Carry.refl _).raise (by price)
  have f := h.fit j (h.room j).imag.neg (by simp [h.fixed_imag]) (by price) c
  rw [← sub_sub_cancel (foot u j.1 (u.test q j (u.neg q j))) (foot u j.1 (u.badTone U q j))]
  refine Worth.pay.sub ?_ ((k.same f).mono (by price))
  exact ⟨(h.reads.minus _).mono (by price), (h.reads.dMinus _).mono (by price)⟩

omit [Ladder] in
theorem tag : ((V).dual r).pay 0 (q.tag j) :=
  ⟨h.reads.lead _, ((h.reads.shift _).mul (h.reads.lead _)).mono (by price)⟩

private theorem tones {b} (p : 0 ≤ b) (c : (W').vec (b+0.008) (u.voice U j)) :
    (W').pay b (foot u j.1 (u.goodTone U q j)) ∧ (W').pay b (foot u j.1 (u.badTone U q j)) := by
  have g : Carry ((V).dual r) W' 0 := (Carry.refl _).raise (by price)
  have k : Carry ((V).dual (lid r+0.869)) W' 0.869 :=
    (Carry.refl _).dual (by price) (by price)
  refine ⟨g.same ?_, (k.pay (h.bad j p c)).mono (by price)⟩
  rw [← sub_add_cancel (foot u j.1 _) (q.tag j)]
  exact ((h.good_match j p c).mono (by price [(h.track j).lt, (h.track j).nonneg])).add
    ((h.tag j).mono p)

/-- Recover price of the variation from row and symbol readings
at the trace, then from steering into the interior. -/
theorem cheap : (W').vec 0.008 (u.voice U j) := by
  have priced := (h.toDesk.all (some j.1) (lid r)).vector (u.voice U j)
  apply priced.boost (q := -(0.5*Ep.l)) (by price)
  intro a ha c
  have pa : 0 ≤ a := by price
  obtain ⟨g, f⟩ := h.tones j (b := max 0.008 (a + -(0.5*Ep.l))) (by price) (c.mono (by price))
  exact (h.track j).bound
    ((h.steering j pa c).mono (by price))
    (((h.room j).carry (h.to_trace j)).build
      (((h.to_trace j).same_vec (h.lorenz j pa c)).mono (by price [(h.track j).hi]))
      g f
      ((h.readX_cost j).mono (by price)))

end

/-! ### Trace intensity on each beam -/

variable (a : Bool)

private theorem dark :
    ((v (some a)).dual r).pay (-0.95*e)
      (foot u a (u.badTone U q (a, true)) * foot u a (u.badTone U q (a, false))) := by
  have drop : Carry ((v (some a)).dual (lid r+0.869)) ((v (some a)).dual r) 1.719 :=
    (Carry.refl _).dual (by price) (by price [h.floor])
  have k (b) := h.bad (a, b) le_rfl ((h.cheap _).mono (by price))
  exact (drop.pay ((k true).mul (k false))).mono (by price [(h.track (a, true)).hi])

omit h [Epoch] [Ladder] in
private theorem shiny {b} (hb : b ≤ 0) {x y : Bool → R}
    (c : ∀ i, W.pay b (x i - y i)) (p : ∀ i, W.pay 0 (y i)) :
    W.pay b (x true * x false - y true * y false) := by
  have t : W.pay 0 (x false) := by
    rw [← sub_add_cancel (x false) (y false)]
    exact ((c _).mono hb).add (p _)
  rw [← sub_add_sub_cancel (x true * x false) (y true * x false), ← sub_mul, ← mul_sub]
  reckon

private theorem bright :
    ((v (some a)).dual r).pay (-0.95*e)
      (foot u a (u.goodTone U q (a, true)) * foot u a (u.goodTone U q (a, false)) -
        q.tag (a, true) * q.tag (a, false)) :=
  shiny (x := fun b => foot u a (u.goodTone U q (a, b))) (y := fun b => q.tag (a, b))
    (by price [h.speeds.slow, h.speeds.gap])
    (fun b => (h.good_match (a, b) le_rfl ((h.cheap _).mono (by price))).mono (by price))
    (fun b => h.tag (a, b))

private theorem physical :
    ((v (some a)).dual (lid r)).pay (-0.97)
      ((u.view v r).intensity a (u.voice U (a, true)) (u.voice U (a, false)) -
       half * (u.goodTone U q (a, true) * u.goodTone U q (a, false) +
         u.badTone U q (a, true) * u.badTone U q (a, false))) := by
  have hi := (h.track (a, true)).hi
  have ca (b) := h.lorenz (a, b) (by price) (h.cheap (a, b))
  have t := (h.room (a, true)).energy (by price) (ca true) (ca false)
    (h.cheap (a, true)) (h.cheap (a, false))
  unfold goodTone badTone
  rw [show u.rig.imag (a, false) = -u.rig.imag (a, true) from rfl, neg_neg]
  exact t.mono (by price)

omit h [Epoch] [Ladder] in
private theorem stitch {x y u v : R} {b} (p : W.pay b (x - half * (u+v)))
    (c : W.pay b (u-y)) (d : W.pay b v) :
    W.pay b (x - half * y) := by
  rw [← sub_add_sub_cancel x (half * (u+v)), ← mul_sub, add_sub_right_comm u]
  reckon

theorem intensity :
    ((v (some a)).dual r).pay (-0.95 * e)
      (foot u a ((u.view v r).intensity a (u.voice U (a, true)) (u.voice U (a, false))) -
        half * (q.tag (a, true) * q.tag (a, false))) := by
  have hi := (h.track (a, true)).hi
  have p : ((v (some a)).dual r).pay (-0.95 * e) (foot u a _) :=
    ((h.down (a, true)).pay ((h.track (a, true)).trace (h.physical a))).mono (by price)
  have half' : foot u a half = half := (foot u a).map_rat_algebraMap _
  rw [RingHom.map_sub, RingHom.map_mul, half', RingHom.map_add, RingHom.map_mul, RingHom.map_mul] at p
  exact stitch p (h.bright a) (h.dark a)

omit h [Epoch] [Ladder] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem simplify :
    half * (q.tag (a, true) * q.tag (a, false)) =
      ⟨half * q.leadPair a, q.shiftPair a * (half * q.leadPair a)⟩ := by
  have e : (half : R[ε]) = still half :=
    ((algebraMap R R[ε]).map_rat_algebraMap _).symm
  rw [e]
  ext <;> simp [still, Reading.tag, Reading.leadPair, Reading.shiftPair]
  ring

/-- Endpoint readings of the canonical wave on this beam. -/
theorem face :
    (u.view v r).Face e a (q.leadPair a) (q.shiftPair a)
      ((u.view v r).intensity a (u.voice U (a, true)) (u.voice U (a, false))) := by
  let I := (u.view v r).intensity a (u.voice U (a, true)) (u.voice U (a, false))
  have m := h.intensity a
  rw [simplify] at m
  have nom : (v (some a)).pay (-0.95*e) (u.trace a I.fst - half * q.leadPair a) := m.1
  have var : (v (some a)).pay (-0.95*e+r)
      (u.trace a I.snd - q.shiftPair a * (half * q.leadPair a)) := m.2
  have sh : (v (some a)).pay r (q.shiftPair a) :=
    (h.reads.shift (a, true)).add (h.reads.shift (a, false))
  have same : u.trace a (q.shiftPair a) = q.shiftPair a := by
    rw [Reading.shiftPair, RingHom.map_add]
    exact congrArg₂ _ (h.reads.trace (a, true)) (h.reads.trace (a, false))
  obtain ⟨slow, gap, _⟩ := h.speeds
  refine ⟨?_, sh, same, ?_, nom.mono (by price), ?_⟩
  · exact ((h.reads.lead (a, true)).mul (h.reads.lead (a, false))).mono (by price)
  · rw [← same]
    exact h.along_trace ..
  · have p := var.sub ((sh.mul nom).mono (by price))
    rw [mul_sub, sub_sub_sub_cancel_right] at p
    exact p.mono (show _ ≤ r - 0.9*e by price)

theorem amplitude (i : Option Bool) (j : Slot) :
    ((v i).dual (lid r)).vec (Outlook.fare i j) (u.voice U j) := by
  cases i with
  | none => exact ((h.localize j.1).raise le_rfl).same_vec (h.cheap j)
  | some i =>
    unfold Outlook.fare
    split
    · exact (h.rough (some i) j).mono (by price)
    · next ne =>
        have eq : i = j.1 := by
          revert ne; cases i <;> cases j.1 <;> simp
        subst i; exact h.cheap j

end Key
end Engine

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
