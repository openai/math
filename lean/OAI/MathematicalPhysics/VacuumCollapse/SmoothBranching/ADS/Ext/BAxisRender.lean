module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisButton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorBRawRender

/-!
# Rendering oscillator operators

* FFT on profiles. Synthesis with a cutoff at the inverse square of
  the small scale given as input. Only need models at integer frequencies,
  even exactly-integer on the raw side.
* Ruling primitives. Use the scale also for a derivative of the latch.
* Pulses, branch sums, and the operators made from the ingredients.

This implements both operators of the horn directly -- not the windows
or boosts used in estimates. The renderer is verified without calibration,
using just range, scale, width, and zero-preservation conditions in addition
to bringing renderings of the component data.

Contract: `Axis.RenderTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open Axis DSL Ultra ZoomCalc

/-! ## Analytic primitives -/

namespace Clock

variable {i : Type}

/-- Real frequencies, from integers. -/
def freqR (n : i → ℤ) : ClockR i := fun j => n j

section
variable [Zoom]

/-- Representatives are integers, reading to give a frequency. -/
def LatticeReads (k : Clock i) (n : Hy (i → ℤ)) : Prop := Reads k (freqR n)

theorem LatticeReads.reads {k : Clock i} {n : Hy (i → ℤ)}
    (h : LatticeReads k n) : Reads k (freqR n) := h

end

variable [Finite i]

def waveR (k t : ClockR i) : ℂ :=
  letI := Fintype.ofFinite i
  Complex.exp (Complex.ofReal (2 * Real.pi * ∑ j, k j * t j) * Complex.I)

variable {R S : Type} [AddCommGroup S]

def modeR [Module ℝ S] [Module ℂ S] (f : ClockR i × R → S) (k : ClockR i) : R → S :=
  meanR (fun z => waveR (-k) z.1 • f z)

open Classical in
def paintR [Module ℂ S] (scale : ℝ) (f : ClockR i → R → S) : ClockR i × R → S :=
  letI := Fintype.ofFinite i
  let cutoff : i → ℤ := fun _ => ⌈(scale⁻¹)^2⌉
  fun z => ∑ n ∈ Finset.Icc (-cutoff) cutoff, waveR (freqR n) z.1 • f (freqR n) z.2

end Clock

namespace Wing

variable (f : Wing ℝ) (l : Launch ℝ)

def latchR (s : ℝ) : ℝ := f.hinge (l, s)

def lowR : ℝ := f.warp.aff (l, -2)

def highR : ℝ := f.warp.aff (l, 2)

def tickR (scale s : ℝ) : ℝ := Render.difZ scale (f.latchR l) s 1

def ringR (scale : ℝ) (o : Use) (v : ℝ → ℂ) (s : ℝ) : ℂ :=
  match o with
  | .C => Render.intervalIntegral (f.lowR l) (f.highR l) (fun t => f.tickR l scale t • v t)
  | .T => Render.intervalIntegral (f.lowR l) s (fun t => f.latchR l t • v t) +
          Render.intervalIntegral (f.highR l) s (fun t => (1 - f.latchR l t) • v t)

def carryR (scale : ℝ) (o : Use) (v : ℝ → SW.Lane ℂ) (s : ℝ) : SW.Lane ℂ :=
  fun j => f.ringR l scale o (fun t => v t j) s

/-- Rendering data on one launch sufficient for the ruling primitives
at a given input scale. -/
structure TracksR [Zoom] (w : Wing K) (l : Launch K)
    (g : Hy (Wing ℝ)) (a : Hy (Launch ℝ)) (scale : Hy ℝ) : Prop where
  low : Reads (w.low l) (g.lowR a)
  high : Reads (w.high l) (g.highR a)
  latch : Models (w.latch l) (g.latchR a)
  tick : Models (w.tick l) (g.tickR a scale)

end Wing

/-! ## Contract -/

namespace Axis

local macro "∀freq " i:ident ", " e:term : term =>
  `(∀ [Zoom] {$i : Type} [Finite $i], $e)

local macro "∀shape " B:ident " / " S:ident ", " e:term : term =>
  `(∀ {$B $S : Type} [AddCommGroup $B] [Module K $B] [Prices $B] [Arcs $B] [Cart $B]
    [Reps $B $S] [AddCommGroup $S] [Module ℝ $S] [RepsCart $B $S]
    [Module KC $B] [Module ℂ $S] [RepsSMul KC ℂ $B $S], $e)

class RenderTheory : Prop where
  models_modeR : ∀freq i, ∀shape B / S, ∀ {X R : Type} [Reps X R] {U : Set X}
    {f : Clock i × X → B} {g : Hy (ClockR i × R → S)},
    ModelsOn f g (Prod.snd ⁻¹' U) →
    ∀ {k : Clock i} {t : Hy (ClockR i)}, Reads k t →
    ModelsOn (Clock.mode f k) (Clock.modeR g t) U
  models_paintR : ∀freq i, ∀shape B / S, ∀ {X R : Type} [Reps X R] {U : Set X}
    {f : Clock i → X → B} {g : Hy (ClockR i → R → S)}
    {w : ℝ} {scale : Hy ℝ}, RenderCost.Scale scale w →
    (∀ k, CartInt k → ¬ Price (-w) k → ∀ x ∈ U, f k x = 0) →
    (∀ ⦃k⦄ ⦃n : Hy (i → ℤ)⦄, Clock.LatticeReads k n → ModelsOn (f k) (g (Clock.freqR n)) U) →
    ModelsOn (Clock.paint f) (Clock.paintR scale g) (Prod.snd ⁻¹' U)
  models_tickR : ∀ [Zoom] {f : Wing K} {l} {g : Hy (Wing ℝ)} {a : Hy (Launch ℝ)}
    {w : ℝ} {scale : Hy ℝ}, RenderCost.Scale scale w →
    Models (f.latch l) (g.latchR a) → (∀ x, Hol (f.latch l) (disc w x)) →
    Models (f.tick l) (g.tickR a scale)
  tracksR : ∀ [Zoom] {f : Wing K} {g : Hy (Wing ℝ)}, f.Renders g →
    ∀ {w : ℝ} {scale : Hy ℝ}, RenderCost.Scale scale w → UniformZ w f.hinge →
    ∀ {l : Launch K} {a : Hy (Launch ℝ)}, Reads l a → f.TracksR l g a scale
  ring : ∀ [Zoom] {f : Wing K} {l} {g : Hy (Wing ℝ)} {a : Hy (Launch ℝ)}
    {scale : Hy ℝ}, f.TracksR l g a scale →
    ∀ {v} {y : Hy (ℝ → ℂ)}, Models v y → ∀ o, Models (f.ring l o v) (g.ringR a scale o y)

end Axis

namespace Clock

export Axis.RenderTheory (models_modeR models_paintR)

variable [Zoom] {i : Type} [Finite i]

theorem LatticeReads.cartInt {k : Clock i} {n : Hy (i → ℤ)} (h : LatticeReads k n) :
    CartInt k :=
  cartInt_pi.mpr fun j => cartInt_k.mpr ⟨n j, h.reads.apply j⟩

/-- Recover integer labels from real inputs at lattice points. -/
def labelsR {ι : Type} (x : ClockR ι) : ι → ℤ := fun j => round (x j)

omit [Zoom] in
theorem labelsR_freqR {ι : Type} (n : ι → ℤ) : labelsR (freqR n) = n :=
  funext fun j => round_intCast (n j)

theorem latticeReads_labelsR {k : Clock i} {x : Hy (ClockR i)}
    (hk : CartInt k) (hx : Reads k x) : LatticeReads k (labelsR x) := by
  intro j
  -- As in box integration, round when within 1/2.
  obtain ⟨n, hn⟩ := cartInt_k.mp (cartInt_pi.mp hk j)
  have hr : Reads ((1:K)/2) ((1:ℝ)/2) := Reads.one.div (.ofNat 2) (by norm_num)
  have hlo := (hn.sub hr).ev_lt (hx.apply j) (sub_lt_self _ one_half_pos)
  have hhi := (hx.apply j).ev_lt (hn.add hr) (lt_add_of_pos_right _ one_half_pos)
  exact hn.congr ((hlo.and hhi).mono fun h =>
    congrArg Int.cast (round_eq_iff.mpr ⟨h.1.le, h.2⟩).symm)

theorem reads_waveR {k t : Clock i} {x y : Hy (ClockR i)}
    (hk : Reads k x) (ht : Reads t y) :
    Reads (waveZ k t) (waveR x y) := by
  let := Fintype.ofFinite i
  simp only [waveZ, pairZ_pi, pairZ_k]
  exact Reads.wave (Reads.sum fun j _ => (hk.apply j).mul (ht.apply j))

theorem models_paintR_univ [Axis.RenderTheory]
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [Module KC B] [Module ℂ S] [RepsSMul KC ℂ B S]
    {X R : Type} [Reps X R]
    {f : Clock i → X → B} {g : Hy (ClockR i → R → S)}
    {w : ℝ} {scale : Hy ℝ} (hc : RenderCost.Scale scale w)
    (hf : Supported {k | Price (-w) k} f)
    (hm : ∀ ⦃k⦄ ⦃n : Hy (i → ℤ)⦄, LatticeReads k n → Models (f k) (g (freqR n))) :
    Models (paint f) (paintR scale g) :=
  models_paintR hc (fun k hi hp x _ => congrFun (hf k hi hp) x) hm

end Clock

namespace Wing

export Axis.RenderTheory (models_tickR)

namespace Renders
export Axis.RenderTheory (tracksR)
end Renders

namespace TracksR
export Axis.RenderTheory (ring)

theorem carry [Zoom] [Axis.RenderTheory]
    {f : Wing K} {l} {g : Hy (Wing ℝ)} {a : Hy (Launch ℝ)}
    {scale : Hy ℝ} (h : f.TracksR l g a scale)
    {v} {y : Hy (ℝ → SW.Lane ℂ)} (hv : Models v y) (o) :
    Models (f.carry l o v) (g.carryR a scale o y) := by
  intro t ht x hx j
  exact h.ring (v := fun t => v t j) (y := fun t => y t j)
    (fun _ hr _ hz => (hv hr hz).apply j) o ht hx

end TracksR
end Wing

/-! ## Pulse rendering -/

namespace Axis

namespace Pulse

def evalR (p : ℝ → Pulse ℂ) (f : Wing ℝ) (l : Launch ℝ) (scale : ℝ)
    (o : Use) (v : ℝ → KMR) (s : ℝ) : KMR :=
  let e := (p s).emit (f.carryR l scale o (fun t => (p t).send o (v t)) s)
  match o with
  | .C => (p s).point .C (v s) - e
  | .T => (p s).point .T (v s) + e

variable [Zoom]

/-- Representing each part on all inputs. -/
structure Renders (p : Pulse KC) (r : Hy (Pulse ℂ)) : Prop where
  point (o) : Models (p.point o) (r.point o)
  send (o) : Models (p.send o) (r.send o)
  emit : Models p.emit r.emit

theorem models_evalR [RenderTheory] {f : Wing K} {l} {g : Hy (Wing ℝ)}
    {a : Hy (Launch ℝ)} {scale : Hy ℝ}
    {p : K → Pulse KC} {r : Hy (ℝ → Pulse ℂ)}
    (hp : ∀ ⦃t⦄ ⦃x : Hy ℝ⦄, Reads t x → (p t).Renders (r x))
    (h : f.TracksR l g a scale) {v : K → KM} {y : Hy (ℝ → KMR)}
    (hv : Models v y) (o) :
    Models (eval p f l o v) (evalR r g a scale o y) := by
  intro s hs x hx
  have hloc := (hp hx).point o trivial (hv hs hx)
  have hsnd : Models (fun t => (p t).send o (v t)) (fun t => (r t).send o (y t)) :=
    fun _ ht _ hz => (hp hz).send o trivial (hv ht hz)
  have he := (hp hx).emit trivial (h.carry hsnd o hs hx)
  cases o with
  | C => exact hloc.sub he
  | T => exact hloc.add he

namespace Renders

variable {p p' : Pulse KC} {r r' : Hy (Pulse ℂ)} {a b : KC} {x y : Hy ℂ}

theorem zero : Renders 0 0 where
  point _ := fun _ _ _ _ => Reads.zero
  send _ := fun _ _ _ _ => Reads.zero
  emit := fun _ _ _ _ => Reads.zero

theorem add (h : p.Renders r) (h' : p'.Renders r') :
    (p.add p').Renders (r.add r') where
  point o := fun _ hu _ hv => (h.point o hu hv).add (h'.point o hu hv)
  send o := fun _ hu _ hv => (h.send o hu hv).add (h'.send o hu hv)
  emit := fun _ hu _ hv => (h.emit hu hv).add (h'.emit hu hv)

theorem tone (h : p.Renders r) (ha : Reads a x) (hb : Reads b y) :
    (p.tone a b).Renders (r.tone x y) where
  point := h.point
  send o := fun _ hu _ hv => hb.smul (h.send o hu hv)
  emit := fun _ hu _ hv => ha.smul (h.emit hu hv)

theorem scale (h : p.Renders r) (ha : Reads a x) :
    (p.scale a).Renders (r.scale x) where
  point o := fun _ hu _ hv => ha.smul (h.point o hu hv)
  send := h.send
  emit := fun _ hu _ hv => ha.smul (h.emit hu hv)

theorem gate (h : p.Renders r) (ha : Reads a x) :
    (p.gate a).Renders (r.gate x) where
  point o := fun _ hu _ hv => ha.smul (h.point o hu hv)
  send o := fun _ hu _ hv => ha.smul (h.send o hu hv)
  emit := fun _ hu _ hv => ha.smul (h.emit hu hv)

theorem shift (h : p.Renders r) (ha : Reads a x) :
    (p.shift a).Renders (r.shift x) where
  point
    | .C => h.point _
    | .T => fun _ hu _ hv => (ha.pow 2).smul (h.point .T hu hv)
  send
    | .C => h.send _
    | .T => fun _ hu _ hv => ha.smul (h.send .T hu hv)
  emit := h.emit

theorem congr (h : p.Renders r) (he : Ev (r = r')) : p.Renders r' where
  point o := (h.point o).congr_raw (he.mono fun e => by rw [e])
  send o := (h.send o).congr_raw (he.mono fun e => by rw [e])
  emit := h.emit.congr_raw (he.mono fun e => by rw [e])

theorem pile {ι : Type*} [Fintype ι] {p : ι → Pulse KC} {r : Hy (ι → Pulse ℂ)}
    (h : ∀ i, (p i).Renders (r i)) :
    (pile p).Renders (pile r) where
  point o := by
    intro _ hu _ hv
    simp only [Pulse.pile, Finset.sum_apply]
    exact Reads.sum fun i _ => (h i).point o hu hv
  send o := by
    intro _ hu _ hv
    simp only [Pulse.pile, Finset.sum_apply]
    exact Reads.sum fun i _ => (h i).send o hu hv
  emit := by
    intro _ hu _ hv
    simp only [Pulse.pile, Finset.sum_apply]
    exact Reads.sum fun i _ => (h i).emit hu hv

end Renders
end Pulse

/-! ### Algebraic response ingredients -/

namespace PolyRead

open scoped Matrix
variable [Zoom]
    {p v : SW.Vec KC} {P V : Hy (SW.Vec ℂ)}
    {y m : KM} {Y M : Hy KMR}

theorem reads_half : Reads (EE.half : KC) EE.half := by
  simp only [EE.half, map_inv₀, map_ofNat]
  exact (Reads.ofNat 2).inv (by norm_num)

theorem reads_tr (hy : Reads y Y) : Reads yᵀ Yᵀ :=
  fun i j => hy j i

theorem reads_vmv (hp : Reads p P) (hv : Reads v V) :
    Reads (Matrix.vecMulVec p v) (Matrix.vecMulVec P V) :=
  fun i j => (hp.apply i).mul (hv.apply j)

theorem reads_pair (hm : Reads m M) (hy : Reads y Y) :
    Reads (EE.pair m y) (EE.pair M Y) :=
  Reads.sum fun i _ => Reads.sum fun j _ => (hm.entry i j).mul (hy.entry i j)

theorem reads_sym (hp : Reads p P) (hv : Reads v V) :
    Reads (EE.sym p v) (EE.sym P V) :=
  (reads_vmv hp hv).add (reads_vmv hv hp)

theorem reads_raise (hm : Reads m M) (hy : Reads y Y) :
    Reads (EE.raise m y) (EE.raise M Y) :=
  (hm.mul hy).mul hm

theorem reads_sq (hm : Reads m M) (hp : Reads p P) :
    Reads (SW.sq m p) (SW.sq M P) := by
  unfold SW.sq dotProduct
  exact Reads.sum fun i _ => (hp.apply i).mul ((hm.mulVec hp).apply i)

theorem reads_proj (hp : Reads p P) (hv : Reads v V) :
    Reads (SW.proj p v) (SW.proj P V) :=
  Reads.one.sub (reads_vmv hv hp)

theorem reads_symm (hy : Reads y Y) :
    Reads (SW.symm y) (SW.symm Y) :=
  reads_half.smul (hy.add (reads_tr hy))

theorem reads_cut (hp : Reads p P) (hv : Reads v V) (hy : Reads y Y) :
    Reads (SW.cut p v y) (SW.cut P V Y) :=
  let h := reads_proj hp hv
  ((reads_tr h).mul (reads_symm hy)).mul h

theorem reads_test (hp : Reads p P) (hv : Reads v V) (hy : Reads y Y) :
    Reads (SW.test p v y) (SW.test P V Y) :=
  let h := reads_proj hp hv
  (h.mul (reads_symm hy)).mul (reads_tr h)

theorem reads_virtualTop (hm : Reads m M) (hp : Reads p P) (hv : Reads v V) (hy : Reads y Y) :
    Reads (SW.virtualTop m p v y) (SW.virtualTop M P V Y) :=
  let hz := reads_test hp hv hy
  reads_cut hp hv ((reads_raise hm hz).sub ((reads_half.mul (reads_pair hm hz)).smul hm))

theorem reads_partner (hm : Reads m M) (hp : Reads p P) (hv : Reads v V) :
    Reads (SW.partner m p v) (SW.partner M P V) :=
  (hm.mulVec hv).sub ((reads_half.mul (reads_sq hm hv)).smul hp)

theorem reads_screen (hm : Reads m M) (hp : Reads p P) (hv : Reads v V) :
    Reads (SW.screen m p v) (SW.screen M P V) :=
  hm.sub (reads_sym hp (reads_partner hm hp hv))

theorem reads_complement (hm : Reads m M) (hp : Reads p P) (hv : Reads v V) (hy : Reads y Y) :
    Reads (SW.complement m p v y) (SW.complement M P V Y) :=
  let hr := reads_partner hm hp hv
  let he := reads_screen hm hp hv
  let hz := reads_test hp hv hy
  reads_cut hp hv <|
    (((reads_half.mul (reads_pair he hz)).smul (reads_vmv hr hr)).sub
      (reads_sym hr (he.mulVec (hz.mulVec hr)))).add
        ((reads_half.mul (reads_sq hz hr)).smul he)

theorem reads_virtual {q : KC} {Q : Hy ℂ}
    (hm : Reads m M) (hp : Reads p P) (hv : Reads v V) (hq : Reads q Q) (hy : Reads y Y) :
    Reads (SW.virtual m p v q y) (SW.virtual M P V Q Y) :=
  hq.smul (reads_virtualTop hm hp hv hy)

variable {h : Fin 2 → KM} {H : Hy (Fin 2 → KMR)}

theorem reads_readTT (hm : Reads m M) (hh : Reads h H) (hy : Reads y Y) :
    Reads (SW.readTT m h y) (SW.readTT M H Y) :=
  fun j => reads_half.mul (reads_pair (reads_raise hm (hh.apply j)) hy)

theorem reads_writeTT {t : SW.Lane KC} {T : Hy (SW.Lane ℂ)}
    (hh : Reads h H) (ht : Reads t T) :
    Reads (SW.writeTT h t) (SW.writeTT H T) :=
  Reads.sum fun j _ => (ht.apply j).smul (hh.apply j)

end PolyRead

namespace Pixel

variable [Zoom]

/-- Pixel representation data. -/
structure Renders (z : Pixel KC) (r : Hy (Pixel ℂ)) : Prop where
  jac : Reads z.jac r.jac
  ijac : Reads z.ijac r.ijac
  scale : Reads z.scale r.scale
  iscale : Reads z.iscale r.iscale
  m : Reads z.m r.m
  u : Reads z.u r.u
  p : Reads z.p r.p
  v : Reads z.v r.v
  iq : Reads z.iq r.iq
  h : Reads z.h r.h
  amp : Reads z.amp r.amp
  iamp : Reads z.iamp r.iamp
  b : Reads z.b r.b
  factor : Reads z.factor r.factor
  n1 : Reads z.n1 r.n1
  n2 : Reads z.n2 r.n2

namespace Renders

variable {z : Pixel KC} {r : Hy (Pixel ℂ)}
  {y : KM} {x : Hy KMR}
  {a : KC} {b : Hy ℂ}

theorem shift (hz : z.Renders r) (ha : Reads a b) :
    (z.shift a).Renders (r.shift b) :=
  { hz with
    n1 := ha.mul hz.n1
    n2 := (ha.pow 2).mul hz.n2 }

open Axis.PolyRead

variable (hz : z.Renders r)
include hz

theorem Y (hy : Reads y x) : Reads (z.Y y) (r.Y x) :=
  hz.scale.smul (((reads_tr hz.jac).mul hy).mul hz.jac)

theorem back (hy : Reads y x) : Reads (z.back y) (r.back x) :=
  hz.iscale.smul (((reads_tr hz.ijac).mul hy).mul hz.ijac)

theorem load (hy : Reads y x) : Reads (z.load y) (r.load x) :=
  hz.factor.smul ((hz.ijac.mul hy).mul (reads_tr hz.ijac))

theorem slice (hy : Reads y x) : Reads (z.slice y) (r.slice x) :=
  hz.back (reads_cut hz.p hz.v (hz.Y hy))

theorem invert (hy : Reads y x) : Reads (z.invert y) (r.invert x) :=
  hz.n2.smul (hz.back (reads_virtual hz.m hz.p hz.v hz.iq (hz.load hy)))

theorem comp (hy : Reads y x) : Reads (z.comp y) (r.comp x) :=
  hz.n2.smul (hz.back (reads_complement hz.m hz.p hz.v (hz.load hy)))

theorem label (hy : Reads y x) : Reads (z.label y) (r.label x) :=
  hz.iamp.smul (reads_readTT hz.u hz.h (hz.Y hy))

theorem emit {t : SW.Lane KC} {T : Hy (SW.Lane ℂ)}
    (ht : Reads t T) : Reads (z.emit t) (r.emit T) :=
  hz.back (hz.amp.smul (reads_writeTT hz.h ht))

theorem make (hy : Reads y x) : Reads (z.make y) (r.make x) :=
  fun j => ((((hz.n1.mul reads_half).mul reads_half).mul hz.iamp).mul hz.b).mul
    (reads_pair (hz.h.apply j) (hz.load hy))

theorem virtual : z.virtual.Renders r.virtual where
  point
    | .C => fun _ _ _ hy => hz.slice hy
    | .T => fun _ _ _ hy => hz.invert hy
  send _ := fun _ _ _ _ => Reads.zero
  emit := fun _ _ _ _ => Reads.zero

theorem plugged (ha : Reads a b) : (z.plugged a).Renders (r.plugged b) where
  point
    | .C => fun _ _ _ hy => hz.slice hy
    | .T => fun _ _ _ hy => (hz.comp hy).add (hz.emit (ha.smul (hz.make hy)))
  send _ := fun _ _ _ _ => Reads.zero
  emit := fun _ _ _ _ => Reads.zero

theorem along : z.along.Renders r.along where
  point
    | .C => fun _ _ _ hy => hz.slice hy
    | .T => fun _ _ _ hy => hz.comp hy
  send
    | .C => fun _ _ _ hy => hz.label hy
    | .T => fun _ _ _ hy => hz.make hy
  emit := fun _ _ _ ht => hz.emit ht

end Renders
end Pixel
end Axis

/-! ## Stave and button -/

namespace Stave

def flareR (n : ℕ) (x : ℝ) : ℂ :=
  Real.smoothTransition (2 ^ (n + 1) * x - 1)

def soundR {S : Type} [AddCommMonoid S] [Module ℂ S]
    (s : Stave ℝ) (clk : ℝ) (u : Bool → ℝ → Coord ℝ → S) (x : K4R) : S :=
  ∑ e : Bool,
    let w := s.wing e
    flareR 2 (w.chart.pad x) •
      ∑ j : Branch,
        let a := w.chart.back j x
        let z := w.read e clk a
        (w.chart.share j x : ℂ) • u e z (w.leave z a)

variable [Zoom]

theorem reads_flareR (n : ℕ) {x : K} {y : Hy ℝ} (hx : Reads x y) :
    Reads (flare n x) (flareR n y) :=
  ((((Reads.ofNat 2).pow _).mul hx).sub .one).smoothTransition.ofK

theorem Renders.sound {s : Stave K} {t : Hy (Stave ℝ)} (hs : s.Renders t)
    {B S : Type} [Reps B S] [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
    [Module KC B] [Module ℂ S] [RepsSMul KC ℂ B S]
    {clk : K} {c : Hy ℝ} (hc : Reads clk c)
    {u : Bool → K → Coord K → B} {v : Hy (Bool → ℝ → Coord ℝ → S)}
    (h : ∀ e ⦃z⦄ ⦃r : Hy ℝ⦄, Reads z r → Models (u e z) (v e r)) :
    Models (s.sound clk u) (t.soundR c v) := by
  intro _ _ _ hx
  apply Reads.sum
  intro e _
  have hw := hs.wing e
  refine (reads_flareR _ (hw.chart.pad trivial hx)).smul (Reads.sum ?_)
  intro j _
  have ha := hw.chart.back j trivial hx
  have hz := hw.read e trivial (hc.pair ha)
  exact (hw.chart.share j trivial hx).ofK.smul (h e hz trivial (hw.leave trivial (hz.pair ha)))

/-- Scale sufficient for rendering a stave. -/
structure Trackable (s : Stave K) (scale : Hy ℝ) : Prop where
  port : s.port ≠ 0
  hinge : ∃ w, RenderCost.Scale scale w ∧ ∀ e, UniformZ w (s.wing e).hinge

theorem Rich.trackable {r : Gear} {g} {s : Stave K} (h : s.Rich r g)
    {scale : Hy ℝ} (hc : RenderCost.Scale scale r.b) :
    s.Trackable scale where
  port := h.port.trans_ne h.valid.port_pos.ne'
  hinge := ⟨_, hc, fun e => (h.pen e).smooth.hinge⟩

end Stave

namespace Axis

structure ButtonR where
  stave : Stave ℝ
  clk : ℝ
  pulse : Bool → ℝ → Coord ℝ → Pulse ℂ

def ButtonR.op (b : ButtonR) (scale : ℝ) (o : Use) (y : MFR) : MFR :=
  b.stave.soundR b.clk (fun e z a =>
    (b.stave.taperR e z a : ℂ) •
      Pulse.evalR (fun t => b.pulse e z (a.1, t)) (b.stave.wing e) a.1 scale
        o (fun t => y ((b.stave.wing e).hit z (a.1, t))) a.2)

namespace Button

variable [Zoom]

structure Renders (b : Button) (r : Hy ButtonR) : Prop where
  stave : b.stave.Renders r.stave
  clk : Reads b.clk r.clk
  pulse : ∀ e ⦃z⦄ ⦃t : Hy ℝ⦄, Reads z t → ∀ ⦃a⦄ ⦃u : Hy (Coord ℝ)⦄, Reads a u →
    (b.pulse e z a).Renders (r.pulse e t u)

theorem Renders.op [RenderTheory]
    {b : Button} {r : Hy ButtonR} (hb : b.Renders r)
    {scale : Hy ℝ} (hc : b.stave.Trackable scale)
    {f : MF} {g : Hy MFR} (hm : Models f g) (o) :
    Models (b.op o f) (r.op scale o g) := by
  unfold Button.op ButtonR.op
  apply hb.stave.sound hb.clk
  intro e z t hz a _ u ha
  refine (hb.stave.taper hc.port e hz ha).ofK.smul ?_
  obtain ⟨_, hs, hh⟩ := hc.hinge
  have hw := hb.stave.wing e
  exact Pulse.models_evalR
    (p := fun s => b.pulse e z (a.1, s)) (r := fun x => r.pulse e t (u.1, x))
    (v := fun s => f ((b.stave.wing e).hit z (a.1, s)))
    (y := fun x => g ((r.stave.wing e).hit t (u.1, x)))
    (fun _ _ hx => hb.pulse e hz (ha.fst.pair hx))
    (hw.tracksR hs (hh e) ha.fst)
    (fun _ _ _ hx => hm trivial (hw.hit trivial (hz.pair (ha.fst.pair hx))))
    o trivial ha.snd

end Button

/-! ## Operators -/

abbrev KernelR (i : Type) := ClockR i → MFR → MFR

def KernelR.play {i : Type} [Finite i] (u : KernelR i) (scale : ℝ)
    (f : MPR i) : MPR i :=
  Clock.paintR scale (fun k => u k (Clock.modeR f k))

structure HornR (i : Type) where
  C : KernelR i
  T : KernelR i

def HornR.ops {i : Type} [Finite i] (h : HornR i) (scale : ℝ) : Raw.OpsR (ClockR i) where
  C := h.C.play scale
  T := h.T.play scale

variable {i : Type}

def ButtonR.horn (scale : ℝ) (btn : ClockR i → ButtonR) : HornR i where
  C k := (btn k).op scale .C
  T k := (btn k).op scale .T

variable [Zoom]

def Kernel.Renders (u : Kernel i) (v : Hy (KernelR i)) : Prop :=
  ∀ ⦃k⦄ ⦃n : Hy (i → ℤ)⦄, Clock.LatticeReads k n → ∀ ⦃f⦄ ⦃g : Hy MFR⦄, Models f g →
    Models (u k f) (v (Clock.freqR n) g)

structure Horn.Renders (h : Horn i) (v : Hy (HornR i)) : Prop where
  C : h.C.Renders v.C
  T : h.T.Renders v.T

variable [RenderTheory] [Finite i] {w : ℝ} {scale : Hy ℝ}

theorem Button.renders_horn {btn : Clock i → Button}
    {r : Hy (ClockR i → ButtonR)}
    (hb : ∀ ⦃k⦄ ⦃n : Hy (i → ℤ)⦄, Clock.LatticeReads k n → (btn k).Renders (r (Clock.freqR n)))
    (hc : ∀ k, CartInt k → (btn k).stave.Trackable scale) :
    (horn btn).Renders (ButtonR.horn scale r) where
  C _ _ hk _ _ hm := (hb hk).op (hc _ hk.cartInt) hm .C
  T _ _ hk _ _ hm := (hb hk).op (hc _ hk.cartInt) hm .T

theorem Kernel.Renders.play {u : Kernel i} {v : Hy (KernelR i)}
    (h : u.Renders v) (hc : RenderCost.Scale scale w)
    (hz : ∀ k, CartInt k → u k 0 = 0)
    {f : MP i} (hf : Clock.Supported {k | Price (-w) k} (Clock.mode f))
    {g : Hy (MPR i)} (hm : Models f g) :
    Models (u.play f) (v.play scale g) := by
  apply Clock.models_paintR_univ hc
  · intro k hk hp
    exact (congrArg (u k) (hf k hk hp)).trans (hz k hk)
  · exact fun _ _ hr => h hr (Clock.models_modeR hm.allSnd hr.reads)

namespace Horn.Renders

variable {m : Plan i} {h : Horn i} {v : Hy (HornR i)}

theorem runs (hr : h.Renders v) (hc : RenderCost.Scale scale w)
    (hb : ∀ k, m.Has k → Price (-w) k)
    (hzC : ∀ k, CartInt k → h.C k 0 = 0)
    (hzT : ∀ k, CartInt k → h.T k 0 = 0) :
    h.ops.Runs m.zone (v.ops scale) where
  C _ hf _ hm := by
    refine hr.C.play hc hzC ?_ hm
    intro k hk hp
    funext x a b
    rw [Clock.mode_entry, (hf.1 a b).band.spectrum k hk (fun he => hp (hb k ⟨hk, he⟩))]
    rfl
  T _ hf _ hm := by
    refine hr.T.play hc hzT ?_ hm
    intro k hk hp
    exact hf.spectrum k hk fun he => hp (hb k ⟨hk, he⟩)

theorem runs_cal (hr : h.Renders v) (hc : RenderCost.Scale scale w)
    (hb : ∀ k, m.Has k → Price (-w) k)
    (hh : m.Calibrated h) :
    h.ops.Runs m.zone (v.ops scale) :=
  hr.runs hc hb (fun k hk => (hh.C_safe.linear k hk).map_zero)
    (fun k hk => (hh.T_safe.linear k hk).map_zero)

end Horn.Renders
end Axis

end

/-! ## Contract proof -/

namespace Axis

open ZoomCalc Ultra

section

variable [Zoom]

private theorem tick_impl [TransferTheory] [FilterTheory]
    {f : Wing K} {l} {g : Hy (Wing ℝ)} {a : Hy (DSL.Launch ℝ)}
    {w : ℝ} {scale : Hy ℝ} (hc : RenderCost.Scale scale w)
    (hm : Models (f.latch l) (g.latchR a)) (hh : ∀ x, Hol (f.latch l) (disc w x)) :
    Models (f.tick l) (g.tickR a scale) :=
  fun s _ _ hx =>
    hc.reads_difZ (hm.mono (Set.subset_univ _)) (hh s) hx .one

private theorem get_bound {w : ℝ} {scale : Hy ℝ} (hc : RenderCost.Scale scale w) :
    ∃ b : K, Reads b (↑⌈(scale⁻¹)^2⌉) ∧ (∀ x : K, Price (-w) x → |x| ≤ b) := by
  obtain ⟨p, hp, hw, s, he, hs⟩ := hc
  have hr := (hs.inv he.ne_zero).pow 2
  have hm : Moderate ↑⌈(scale⁻¹)^2⌉ :=
    (hr.add .one).moderate.of_bound (.of_le
      (.of_forall ((sq_nonneg _).trans (Int.le_ceil _))) (.of_forall (Int.ceil_lt_add_one _).le))
  obtain ⟨b, hb⟩ := hm.exists_value
  refine ⟨b, hb, fun x hx => le_trans ?_ (hr.le hb (.of_forall (Int.le_ceil _)))⟩
  exact ((hx.high (by push_cast; linarith)).abs_lt (he.inv.pow 2).low).le.trans
    (abs_of_nonneg (sq_nonneg _)).le

private theorem reads_cut [IntegrationTheory]
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {i : Type} [Fintype i] [DecidableEq i]
    {w : ℝ} {scale : Hy ℝ} (hc : RenderCost.Scale scale w)
    {f : Clock i → B} (hf : ∀ k, CartInt k → ¬ Price (-w) k → f k = 0)
    {g : Hy ((i → ℤ) → S)}
    (hm : ∀ ⦃k⦄ ⦃n : Hy (i → ℤ)⦄, Clock.LatticeReads k n → Reads (f k) (g n)) :
    let c : Hy (i → ℤ) := fun _ => ⌈(scale⁻¹)^2⌉
    Reads (integralZ gridZ f) (∑ n ∈ Finset.Icc (-c) c, g n) := by
  intro c
  have h : ModelsOn f (fun z => g (Clock.labelsR z)) gridZ.set :=
    fun _ hk _ hx => hm (Clock.latticeReads_labelsR hk hx)
  obtain ⟨b, hb, hb'⟩ := get_bound hc
  let d : Clock i := fun _ => b
  have hr : Reads d (fun j => ↑(c j)) := fun _ => hb
  have hl : Reads (-d) (fun j => ↑((-c) j)) := by
    simp only [Pi.neg_apply, Int.cast_neg]
    exact hr.neg
  have hs : ∀ k, CartInt k → f k ≠ 0 → k ∈ (gridBoxZ (-d) d).set := by
    intro k hk hne
    have hi j := abs_le.mp (hb' _ ((not_not.mp (mt (hf k hk) hne)).apply j))
    exact ⟨hk, fun a => (hi a.1).1, fun a => (hi a.1).2⟩
  rw [gridZ_eq_gridBoxZ h.lifts hs]
  refine (reads_gridBoxZ_pi (h.mono fun _ hz => hz.1) hl hr).congr ?_
  apply Ev.of_forall
  intro
  apply Finset.sum_congr rfl
  intro n _
  exact congrArg _ (Clock.labelsR_freqR n)

end

theorem makeRenderTheory [IntegrationTheory] [RenderIntegrationTheory]
    [TransferTheory] [FilterTheory] : RenderTheory where
  models_tickR := fun hc hm hh => tick_impl hc hm hh
  tracksR := by
    intro _ f g h w scale hc hh l a hl
    have hm : Models (f.latch l) (g.latchR a) :=
      fun _ _ _ hx => h.hinge trivial (hl.pair hx)
    refine {
      low := h.warp.aff trivial (hl.pair (.neg (.ofNat 2)))
      high := h.warp.aff trivial (hl.pair (.ofNat 2))
      latch := hm
      tick := tick_impl hc hm (fun x => ?_)
    }
    refine (hh.hol (l, x)).comp ((Hol.const l).pair .id) ?_
    rw [disc_prod]
    exact fun _ hx => ⟨mem_disc_self, hx⟩
  ring := by
    intro _ f l g a scale h v y hv o _ _ _ hx
    cases o with
    | C =>
      exact render_boxZ_k h.low h.high
        (fun _ _ _ hz => (h.tick trivial hz).smul (hv trivial hz))
    | T =>
      exact (render_boxZ_k h.low hx
        (fun _ _ _ hz => (h.latch trivial hz).smul (hv trivial hz))).add
          (render_boxZ_k h.high hx
            (fun _ _ _ hz => (Reads.one.sub (h.latch trivial hz)).smul (hv trivial hz)))
  models_modeR := by
    intro _ i _ B S _ _ _ _ _ _ _ _ _ _ _ _ X R _ U f g hm k t hk _ hx _ hy
    let := Fintype.ofFinite i
    rw [Clock.mode, fourierCoeffZ_apply]
    apply render_boxZ_pi .zero .one
    exact fun _ _ _ hz => (Clock.reads_waveR hk.neg hz).smul (hm hx (hz.pair hy))
  models_paintR := by
    classical
    intro _ i _ B S _ _ _ _ _ _ _ _ _ _ _ _ X R _ U f g w scale hc hf hm _ hx y hy
    let := Fintype.ofFinite i
    rw [Clock.paint, synthZ_apply]
    refine reads_cut hc ?_
      (g := fun n => Clock.waveR (Clock.freqR n) y.1 • g (Clock.freqR n) y.2)
      (fun _ _ hk => (Clock.reads_waveR hk.reads hy.fst).smul (hm hk hx hy.snd))
    intro k hk hp
    rw [hf k hk hp _ hx, smul_zero]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Axis.makeRenderTheory

end Axis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
