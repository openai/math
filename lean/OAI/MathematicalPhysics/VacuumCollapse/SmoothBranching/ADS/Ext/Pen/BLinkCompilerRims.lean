module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerGold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Scalar ringing

An elementary operation `chime` used to process wave expansions
in compiling an ordinary pen (ADS bchirp). At a point on a ruling
the response is of the form

    d · x + fringe · ∑ i, echo_i · ring (send_i · y)

with two stream channels. The inputs have already been prepared
(e.g. peeled off a fast phase) and this response is in peeled form
as well.

* Derive this equation from pulse formulas at a mode.
* Show how to lift a response formula from the modes to a
  whole waveform.
* Track the stock of coefficients required for such responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section

noncomputable section

open DSL ZoomCalc
variable [Zoom]

open Axis

section

/-- Scalar coefficients. -/
structure Bell where
  d : KC
  echo : Fin 2 → KC
  send : Fin 2 → KC

def chime (w : Wing K) (l : Launch K) (o : Use) (s : K)
    (B : K → Bell) (x : KC) (y : K → KC) : KC :=
  (B s).d * x + (w.fringe (l, s) : KC) *
    ∑ i, (B s).echo i * w.ring l o (fun t => (B t).send i * y t) s

variable {w : Wing K} {l : Launch K} {o : Use} {s : K}

theorem chime_congr [RingTheory] (hw : w.Channel l)
    {B B' : K → Bell} {x : KC} {y y' : K → KC}
    (hB : ∀ t, w.Pass l s t → B t = B' t)
    (hy : ∀ t, w.Pass l s t → y t = y' t) :
    chime w l o s B x y = chime w l o s B' x y' := by
  unfold chime
  rw [hB s (.inl rfl)]
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine congrArg _ (hw.ring_congr (fun t ht => ?_) o)
  rw [hB t ht, hy t ht]

theorem chime_zero (B : K → Bell) :
    chime w l o s B 0 (fun _ => 0) = 0 := by
  have hr : w.ring l o (fun _ => 0) s = 0 :=
    congrFun (w.ring_linear l o).map_zero s
  simp only [chime, mul_zero, hr, Finset.sum_const_zero, add_zero]

theorem chime_single {B : K → Bell} (he : (B s).echo = 0) (x y) :
    chime w l o s B x y = (B s).d * x := by
  simp only [chime, he, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]

namespace Bell

/-- Responses with no ringing. -/
def plain (d : KC) : Bell := ⟨d, 0, 0⟩

def polarity : Use → KC
  | .C => -1
  | .T => 1

/-- Bell from an ideal pulse by matrix entry selection. -/
def make (o : Use) (a b c d : Fin 4) (fringe : K) (p : Pulse KC) : Bell where
  d := fringe * p.point o (Matrix.single c d 1) a b
  echo i := polarity o * p.emit (Pi.single i 1) a b
  send := p.send o (Matrix.single c d 1)

def headPow : Use → ℕ
  | .C => 0
  | .T => 2

def sendPow : Use → ℕ
  | .C => 0
  | .T => 1

theorem head_shift (o) (p : Pulse KC) (q : KC) :
    (p.shift q).point o = (q ^ headPow o) • p.point o := by
  cases o
  · rw [headPow, pow_zero, one_smul]; rfl
  · rfl

theorem send_shift (o) (p : Pulse KC) (q : KC) :
    (p.shift q).send o = (q ^ sendPow o) • p.send o := by
  cases o
  · rw [sendPow, pow_zero, one_smul]; rfl
  · rw [sendPow, pow_one]; rfl

private theorem cell_smul (c d : Fin 4) (x : KC) :
    Matrix.single c d x = x • Matrix.single c d 1 := by
  simp

private theorem emit_sum {p : Pulse KC} (hp : p.Linear)
    (v : Fin 2 → KC) (a b : Fin 4) :
    p.emit v a b = ∑ i, p.emit (Pi.single i 1) a b * v i := by
  have eq : v = ∑ i, v i • Pi.single i (1 : KC) := by
    funext i
    fin_cases i <;> simp
  nth_rw 1 [eq]
  change (hp.emit.mk' _) _ a b = _
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

theorem shift_one (p : Pulse KC) : p.shift 1 = p := by
  cases p with
  | mk point send emit =>
    unfold Pulse.shift
    dsimp only
    congr
    · funext o; cases o <;> simp
    · funext o; cases o <;> simp

theorem virtual_tone (p : Pixel KC) (r s) : p.virtual.tone r s = p.virtual := by
  unfold Pulse.tone Pixel.virtual
  simp

private theorem eval_eq (p) (v : K → KM) (a b) :
    Pulse.eval p w l o v s a b =
    (p s).point o (v s) a b +
      polarity o * (p s).emit (w.carry l o (fun t => (p t).send o (v t)) s) a b := by
  cases o
  · rw [polarity, neg_one_mul, ← sub_eq_add_neg]
    rfl
  · rw [polarity, one_mul]; rfl

/-- Entry formula for an actual pulse response, if pulses match
shifted and toned ideal data along the ruling. -/
theorem chime_eval [RingTheory] (hw : w.Channel l)
    (o : Use) (a b c d : Fin 4)
    {P p : K → Pulse KC} {q : KC} {r : K → KC} (hr : r s ≠ 0)
    (h : ∀ t, w.Pass l s t → P t = ((p t).shift q).tone (r t) (r t)⁻¹)
    (hp : ∀ t, (p t).Linear)
    (y : K → KC) :
    (w.fringe (l,s) : KC) *
      Pulse.eval P w l o (fun t => Matrix.single c d (y t)) s a b / r s =
    chime w l o s (fun t => make o a b c d (w.fringe (l,t)) (p t))
      (q ^ headPow o * (y s / r s))
      (fun t => q ^ sendPow o * (y t / r t)) := by
  rw [eval_eq, mul_add, add_div]
  unfold chime
  congr 1
  · rw [h s (.inl rfl)]
    simp only [Pulse.tone, head_shift, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, make]
    rw [cell_smul c d (y s), ((hp s).point o).map_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [mul_div_assoc]
    congr 1
    rw [h s (.inl rfl)]
    simp only [Pulse.tone, Pulse.shift, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hr]
    rw [emit_sum (hp s), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    refine congrArg (fun z => _ * z) (hw.ring_congr (fun t ht => ?_) o)
    beta_reduce
    rw [h t ht]
    simp only [Pulse.tone, Pi.smul_apply, send_shift, smul_eq_mul, make]
    rw [cell_smul c d (y t), ((hp t).send o).map_smul, Pi.smul_apply, smul_eq_mul]
    ring

end Bell

/-! ## Passing between modes and full chimes -/

variable {ι : Type} [Finite ι]

/-- Bookkeeping for a Fourier identity. -/
structure Trill (f v : Clock ι → KC) : Prop where
  lifts : Lifts f
  periodic : PeriodicZ f
  coeff (κ) : fourierCoeffZ f κ = v κ

namespace Trill

variable {f v g u : Clock ι → KC}

theorem add (h : Trill f v) (k : Trill g u) :
    Trill (fun t => f t + g t) (fun κ => v κ + u κ) where
  lifts := h.lifts.add k.lifts
  periodic t k' hk := by beta_reduce; rw [h.periodic _ _ hk, k.periodic _ _ hk]
  coeff κ := by rw [fourierCoeffZ_add, h.coeff, k.coeff]

theorem mul (c : KC) (h : Trill f v) :
    Trill (fun t => c * f t) (fun κ => c * v κ) where
  lifts := (LiftsOn.const c).mul h.lifts
  periodic t k hk := by beta_reduce; rw [h.periodic _ _ hk]
  coeff κ := (fourierCoeffZ_smul c f κ).trans (congrArg _ (h.coeff κ))

theorem smul (c : K) (h : Trill f v) :
    Trill (fun t => c • f t) (fun κ => c • v κ) where
  lifts := (LiftsOn.const c).smul h.lifts
  periodic t k hk := by beta_reduce; rw [h.periodic _ _ hk]
  coeff κ := (fourierCoeffZ_smul_k c f κ).trans (congrArg _ (h.coeff κ))

theorem congr (h : Trill f v) (ef : ∀ t, f t = g t) (ev : ∀ κ, v κ = u κ) :
    Trill g u :=
  funext ef ▸ funext ev ▸ h

theorem at_mode {X R : Type} [Reps X R] {F : Clock ι × X → KC}
    (l : Lifts F) (p : Clock.Periodic F) (x) :
    Trill (fun t => F (t, x)) (fun κ => Clock.mode F κ x) :=
  ⟨LiftsOn.post (.pair .id (.const x)) l, p x, fun _ => rfl⟩

theorem uniq [ClockTheory] (hf : Trill f v) (hg : Trill g u)
    (he : ∀ κ, CartInt κ → v κ = u κ) (t) : f t = g t := by
  have e : (fun z : Clock ι × K => f z.1) = (fun z => g z.1) :=
    ClockTheory.ext_mode (LiftsOn.post (.fst .id) hf.lifts) (fun _ => hf.periodic)
      (LiftsOn.post (.fst .id) hg.lifts) (fun _ => hg.periodic)
      (fun κ hk => funext fun _ => (hf.coeff κ).trans ((he κ hk).trans (hg.coeff κ).symm))
  exact congrFun e (t, 0)

variable [IntegrationTheory] [GenericTheory]

theorem int {F V : Clock ι → K → KC}
    (h : ∀ r, Trill (fun t => F t r) (fun κ => V κ r))
    (l : Lifts (Function.uncurry F)) (a b : K) :
    Trill (fun t => ∫ᶻ r in a..b, F t r) (fun κ => ∫ᶻ r in a..b, V κ r) where
  lifts := liftsOn_boxZ (.const _) (.const _) (l.restrict _)
  periodic t k hk := integralZ_congr (fun r _ => (h r).periodic t k hk)
  coeff κ := by
    rw [fourierCoeffZ_apply]
    calc
      _ = ∫ᶻ t, ∫ᶻ r in a..b, waveZ (-κ) t • F t r ∂unitZ :=
        integralZ_congr fun t _ => map_integralZ _ _ (LinearMap.mulLeft K (waveZ (-κ) t))
      _ = ∫ᶻ r in a..b, ∫ᶻ t, waveZ (-κ) t • F t r ∂unitZ := by
        refine integralZ_swap_finite ?_
        exact (((LiftsOn.const (-κ)).pairZ (.fst .id)).wave.smul l).restrict _
      _ = ∫ᶻ r in a..b, V κ r := integralZ_congr fun r _ => by
        simpa only [fourierCoeffZ_apply] using (h r).coeff κ

theorem ring {F V : Clock ι → K → KC}
    (h : ∀ r, Trill (fun t => F t r) (fun κ => V κ r))
    (lf : Lifts (Function.uncurry F)) (hw : w.Channel l) :
    Trill (fun t => w.ring l o (F t) s) (fun κ => w.ring l o (V κ) s) := by
  have hi : ∀ {c : K → K}, Lifts c → ∀ a b,
      Trill (fun t => ∫ᶻ r in a..b, c r • F t r) (fun κ => ∫ᶻ r in a..b, c r • V κ r) :=
    fun {c} lc => int (F := fun t r => c r • F t r) (V := fun κ r => c r • V κ r)
      (fun r => (h r).smul (c r)) ((LiftsOn.post (.snd .id) lc).smul lf)
  cases o
  · exact hi hw.tick _ _
  · exact (hi hw.lifts _ _).add (hi ((LiftsOn.const 1).sub hw.lifts) _ _)

/-- Restoring a chime from its modes.
It suffices that each send coefficient admits a liftable surrogate
on passes from this root point. -/
theorem chime_modes [RingTheory] (hw : w.Channel l)
    {B : K → Bell}
    (hb : ∀ i, ∃ S, Lifts S ∧ ∀ r, w.Pass l s r → S r = (B r).send i)
    (hx : Trill f v)
    {y z : Clock ι → K → KC} (hy : ∀ r, Trill (fun t => y t r) (fun κ => z κ r))
    (ly : Lifts (Function.uncurry y)) :
    Trill (fun t => chime w l o s B (f t) (y t))
      (fun κ => chime w l o s B (v κ) (z κ)) := by
  have h : ∀ i,
      Trill (fun t => w.ring l o (fun r => (B r).send i * y t r) s)
        (fun κ => w.ring l o (fun r => (B r).send i * z κ r) s) := by
    intro i
    obtain ⟨S, ls, he⟩ := hb i
    have k := ring (o := o) (s := s)
      (F := fun t r => S r * y t r) (V := fun κ r => S r * z κ r)
      (fun r => (hy r).mul _) ((LiftsOn.post (.snd .id) ls).mul ly) hw
    refine k.congr (fun t => hw.ring_congr (fun r hr => ?_) o)
      (fun κ => hw.ring_congr (fun r hr => ?_) o)
    · rw [he r hr]
    · rw [he r hr]
  simp only [chime, Fin.sum_univ_two]
  exact (hx.mul _).add ((((h 0).mul _).add ((h 1).mul _)).mul _)

end Trill

end

/-!
## Coefficients for oscillator pulses

A tool when crossing oscillator operations and a wave grammar. To verify
membership of pulse coefficients in a given algebra, it suffices to stock
this algebra with certain entries of the `Axis.Pixel` data. See
`Enamel`. This is just using the polynomial nature of the expressions in
the data; in particular special inverse powers that occur in virtual and
resonant responses are accounted for already as data.
-/

namespace Filigree

open scoped Matrix

variable {α : Type}

/-! ## Elementary closure tools -/

section
variable {ι ν κ : Type}

/-- Stock all components of a vector. -/
def Wire (P : Filigree α) (v : α → ι → KC) : Prop :=
  ∀ i, P.Gold fun a => v a i

/-- Stock all entries of a matrix. -/
def Plate (P : Filigree α) (m : α → Matrix ι κ KC) : Prop :=
  ∀ i j, P.Gold fun a => m a i j

variable {P : Filigree α} {v w : α → ι → KC} {m n : α → Matrix ι κ KC} {f : α → KC}

theorem Wire.const (b : ι → KC) : P.Wire (fun _ => b) :=
  fun _ => .const _

theorem Wire.add (hv : P.Wire v) (hw : P.Wire w) : P.Wire (fun a => v a + w a) :=
  fun i => (hv i).add (hw i)

theorem Wire.sub (hv : P.Wire v) (hw : P.Wire w) : P.Wire (fun a => v a - w a) :=
  fun i => (hv i).sub (hw i)

theorem Wire.smul (hf : P.Gold f) (hv : P.Wire v) : P.Wire (fun a => f a • v a) :=
  fun i => hf.mul (hv i)

theorem Wire.dotProduct [Fintype ι] (hv : P.Wire v) (hw : P.Wire w) :
    P.Gold (fun a => v a ⬝ᵥ w a) :=
  .sum fun i _ => (hv i).mul (hw i)

theorem Wire.vecMulVec {u : α → κ → KC} (hv : P.Wire v) (hu : P.Wire u) :
    P.Plate (fun a => Matrix.vecMulVec (v a) (u a)) :=
  fun i j => (hv i).mul (hu j)

theorem Wire.sym (hv : P.Wire v) (hw : P.Wire w) :
    P.Plate (fun a => EE.sym (v a) (w a)) :=
  fun i j => ((hv i).mul (hw j)).add ((hw i).mul (hv j))

theorem Plate.const (m : Matrix ι κ KC) : P.Plate (fun _ => m) :=
  fun _ _ => .const _

theorem Plate.add (hm : P.Plate m) (hn : P.Plate n) : P.Plate (fun a => m a + n a) :=
  fun i j => (hm i j).add (hn i j)

theorem Plate.sub (hm : P.Plate m) (hn : P.Plate n) : P.Plate (fun a => m a - n a) :=
  fun i j => (hm i j).sub (hn i j)

theorem Plate.smul (hf : P.Gold f) (hm : P.Plate m) : P.Plate (fun a => f a • m a) :=
  fun i j => hf.mul (hm i j)

theorem Plate.transpose (hm : P.Plate m) : P.Plate (fun a => (m a)ᵀ) :=
  fun i j => hm j i

theorem Plate.mul [Fintype κ] {p : α → Matrix κ ν KC} (hm : P.Plate m) (hp : P.Plate p) :
    P.Plate (fun a => m a * p a) :=
  fun i j => .sum fun k _ => (hm i k).mul (hp k j)

theorem Plate.mulVec [Fintype κ] {u : α → κ → KC} (hm : P.Plate m) (hu : P.Wire u) :
    P.Wire (fun a => m a *ᵥ u a) :=
  fun i => .sum fun j _ => (hm i j).mul (hu j)

theorem Plate.sum {s : Finset ν} {u : α → ν → Matrix ι κ KC}
    (h : ∀ k ∈ s, P.Plate fun a => u a k) :
    P.Plate (fun a => ∑ k ∈ s, u a k) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact .sum fun k hk => h k hk i j

theorem Plate.pair [Fintype ι] {b c : α → Matrix ι ι KC}
    (hb : P.Plate b) (hc : P.Plate c) :
    P.Gold (fun a => EE.pair (b a) (c a)) :=
  .sum fun i _ => .sum fun j _ => (hb i j).mul (hc i j)

end

/-! ## SW expressions -/

section
variable {P : Filigree α} {p v : α → SW.Vec KC} {m f : α → SW.Mat KC}

theorem Plate.sq (hm : P.Plate m) (hp : P.Wire p) :
    P.Gold (fun a => SW.sq (m a) (p a)) :=
  hp.dotProduct (hm.mulVec hp)

theorem Plate.raise (hm : P.Plate m) (hf : P.Plate f) :
    P.Plate (fun a => EE.raise (m a) (f a)) :=
  (hm.mul hf).mul hm

theorem Plate.symm (hm : P.Plate m) :
    P.Plate (fun a => SW.symm (m a)) :=
  .smul (.const _) (hm.add hm.transpose)

theorem Wire.proj (hp : P.Wire p) (hv : P.Wire v) :
    P.Plate (fun a => SW.proj (p a) (v a)) :=
  .sub (.const _) (hv.vecMulVec hp)

theorem Plate.partner (hm : P.Plate m) (hp : P.Wire p) (hv : P.Wire v) :
    P.Wire (fun a => SW.partner (m a) (p a) (v a)) :=
  (hm.mulVec hv).sub (.smul (.mul (.const _) (hm.sq hv)) hp)

theorem Plate.cut (hp : P.Wire p) (hv : P.Wire v) (hf : P.Plate f) :
    P.Plate (fun a => SW.cut (p a) (v a) (f a)) :=
  ((hp.proj hv).transpose.mul hf.symm).mul (hp.proj hv)

theorem Plate.test (hp : P.Wire p) (hv : P.Wire v) (hf : P.Plate f) :
    P.Plate (fun a => SW.test (p a) (v a) (f a)) :=
  ((hp.proj hv).mul hf.symm).mul (hp.proj hv).transpose

theorem Plate.virtual {q : α → KC} (hm : P.Plate m) (hp : P.Wire p) (hv : P.Wire v)
    (hq : P.Gold q) (hf : P.Plate f) :
    P.Plate (fun a => SW.virtual (m a) (p a) (v a) (q a) (f a)) :=
  have hz := hf.test hp hv
  .smul hq (.cut hp hv ((hm.raise hz).sub (.smul (.mul (.const _) (hm.pair hz)) hm)))

theorem Plate.complement (hm : P.Plate m) (hp : P.Wire p) (hv : P.Wire v) (hf : P.Plate f) :
    P.Plate (fun a => SW.complement (m a) (p a) (v a) (f a)) :=
  have hr := hm.partner hp hv
  have he := hm.sub (hp.sym hr)
  have hz := hf.test hp hv
  .cut hp hv <|
    .add (.sub (.smul (.mul (.const _) (he.pair hz)) (hr.vecMulVec hr))
      (hr.sym (he.mulVec (hz.mulVec hr)))) (.smul (.mul (.const _) (hz.sq hr)) he)

variable {h : α → Fin 2 → SW.Mat KC}

theorem Plate.readTT (hm : P.Plate m) (hh : ∀ i, P.Plate (fun a => h a i)) (hf : P.Plate f) :
    P.Wire (fun a => SW.readTT (m a) (h a) (f a)) :=
  fun i => .mul (.const _) ((hm.raise (hh i)).pair hf)

theorem Wire.writeTT (hh : ∀ i, P.Plate (fun a => h a i)) {t : α → SW.Lane KC}
    (ht : P.Wire t) : P.Plate (fun a => SW.writeTT (h a) (t a)) :=
  .sum fun i _ => .smul (ht i) (hh i)

end

/-! ## Enamel -/

/-- Sufficient stock for responses defined by these pixels.
Use `lit` for the along-ray branch. -/
structure Enamel (P : Filigree α) (lit : Prop) (pix : α → Pixel KC) : Prop where
  jac : P.Plate fun a => (pix a).jac
  ijac : P.Plate fun a => (pix a).ijac
  scale : P.Gold fun a => (pix a).scale
  iscale : P.Gold fun a => (pix a).iscale
  m : P.Plate fun a => (pix a).m
  p : P.Wire fun a => (pix a).p
  v : P.Wire fun a => (pix a).v
  factor : P.Gold fun a => (pix a).factor
  n2 : P.Gold fun a => (pix a).n2
  iq : ¬lit → P.Gold fun a => (pix a).iq
  u : lit → P.Plate fun a => (pix a).u
  h : lit → ∀ i, P.Plate fun a => (pix a).h i
  amp : lit → P.Gold fun a => (pix a).amp
  iamp : lit → P.Gold fun a => (pix a).iamp
  b : lit → P.Gold fun a => (pix a).b
  n1 : lit → P.Gold fun a => (pix a).n1

/-- Pulse factors preserve gold. -/
structure Emboss (P : Filigree α) (p : α → Pulse KC) : Prop where
  point (o) {f} : P.Plate f → P.Plate (fun a => (p a).point o (f a))
  send (o) {f} : P.Plate f → P.Wire (fun a => (p a).send o (f a))
  emit {t} : P.Wire t → P.Plate (fun a => (p a).emit (t a))

namespace Enamel

variable {P : Filigree α} {lit : Prop} {pix : α → Pixel KC}
variable (E : P.Enamel lit pix)
variable {f : α → SW.Mat KC}

include E

theorem Y (hf : P.Plate f) : P.Plate (fun a => (pix a).Y (f a)) :=
  .smul E.scale ((E.jac.transpose.mul hf).mul E.jac)

theorem back (hf : P.Plate f) : P.Plate (fun a => (pix a).back (f a)) :=
  .smul E.iscale ((E.ijac.transpose.mul hf).mul E.ijac)

theorem load (hf : P.Plate f) : P.Plate (fun a => (pix a).load (f a)) :=
  .smul E.factor ((E.ijac.mul hf).mul E.ijac.transpose)

theorem slice (hf : P.Plate f) : P.Plate (fun a => (pix a).slice (f a)) :=
  E.back (.cut E.p E.v (E.Y hf))

theorem invert (hl : ¬lit) (hf : P.Plate f) : P.Plate (fun a => (pix a).invert (f a)) :=
  .smul E.n2 (E.back (E.m.virtual E.p E.v (E.iq hl) (E.load hf)))

theorem comp (hf : P.Plate f) : P.Plate (fun a => (pix a).comp (f a)) :=
  .smul E.n2 (E.back (E.m.complement E.p E.v (E.load hf)))

theorem label (hl : lit) (hf : P.Plate f) : P.Wire (fun a => (pix a).label (f a)) :=
  .smul (E.iamp hl) ((E.u hl).readTT (E.h hl) (E.Y hf))

theorem emit (hl : lit) {t : α → SW.Lane KC} (ht : P.Wire t) :
    P.Plate (fun a => (pix a).emit (t a)) :=
  E.back (.smul (E.amp hl) (ht.writeTT (E.h hl)))

theorem make (hl : lit) (hf : P.Plate f) : P.Wire (fun a => (pix a).make (f a)) :=
  fun j => (((((E.n1 hl).mul (.const _)).mul (.const _)).mul (E.iamp hl)).mul (E.b hl)).mul
    ((E.h hl j).pair (E.load hf))

theorem virtual (hl : ¬lit) : P.Emboss (fun a => (pix a).virtual) where
  point
    | .C => E.slice
    | .T => E.invert hl
  send _ _ _ := .const 0
  emit _ := .const 0

theorem along (hl : lit) : P.Emboss (fun a => (pix a).along) where
  point
    | .C => E.slice
    | .T => E.comp
  send
    | .C => E.label hl
    | .T => E.make hl
  emit := E.emit hl

end Enamel

/-- All bell coefficients are gold. -/
structure Hears (P : Filigree α) (B : α → Bell) : Prop where
  d : P.Gold fun x => (B x).d
  echo (i) : P.Gold fun x => (B x).echo i
  send (i) : P.Gold fun x => (B x).send i

theorem Hears.plain {P : Filigree α} {d} (h : P.Gold d) : P.Hears (fun x => .plain (d x)) where
  d := h
  echo _ := .const _
  send _ := .const _

theorem Emboss.hears {P : Filigree α} {p} (h : P.Emboss p) (o a b c d)
    {fringe} (hf : P.Ore fringe) :
    P.Hears (fun x => .make o a b c d (fringe x) (p x)) where
  d := hf.cast.mul (h.point o (.const _) ..)
  echo _ := .mul (.const _) (h.emit (.const _) ..)
  send _ := h.send o (.const _) _

end Filigree

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
