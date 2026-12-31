module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RealPen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.DiagonalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilPoly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.WaveEinsteinTwin

-- internal

/-!
# Pointwise pencils and symbol estimates

An internal part of the final focused-wave estimates, independent of the
global geometry, splicing, construction of formal solutions or their
organization into finite series.

We work at one point x. The cost c on spacetime derivatives is such
that `r*c` is bounded, r > 0 the depth frozen at x. Symbol estimates
use the carrier gauge (allow subpower losses). `Engine` captures plot
estimates, formal vanishing after deletion through every standard Tick
(wave and, when optic, also eikonal), validity of temporal form for the
limit slow metric, and exact darkness when not optic.

Our dilated pointwise pencil `Q` includes one factor r per
spacetime derivative. All slots have bounded symbols. The quantity `pulse` is
polynomial through the plot origin, and actually period times the full
equation at nonzero period. Taylor then gives negligible symbols for
this pulse at the evaluation frequency, through first order in the
variation (`Engine.motor`). In particular substitution at running
phase gives the actual driven numerator residual (`Motor.resid`),
negligible up to paying two inverse powers of depth.

At optic points we also use the primal pulse after the solution
has been modified: negligible changes to settings, drive, slow metric.
See `Engine.ready`, `Trace.polish`. We estimate the eikonal residual
(when depth isn't negligible) and also the defect in acceleration
from changing the phase argument. For the latter, at each argument
the equation has negligible residual up to two inverse powers of depth;
in addition the difference has a bound gaining the amplitude depth
power by comparison with the no-wave case. This suffices for
`Trace.defect_bound` at all depths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
noncomputable section

open Filter Set Topology

open ER Gauge
open scoped Accelerate

/-! ## Dilation

Compare `Pencil.scale` and DiagonalAPI : here we keep period and
amplitude unscaled, simply paying a factor r per derivative.
-/

@[expose] public def Slot.orderX : Slot → ℕ
  | .p | .G .. | .A .. | .dot .. | .ddot .. => 0
  | .port i => i.weight
  | .G1 .. | .q .. | .A1 .. | .dot1 .. => 1
  | .G2 .. | .q1 .. | .A2 .. => 2

namespace Pencil

variable (P : Pencil ℝ) (r : ℝ)

@[expose] public def dil : Pencil ℝ := fun i => r^i.orderX * P i

-- begin internal

lemma dil_p : (P.dil r).p = P.p := by simp [p, dil, Slot.orderX]
lemma dil_G : (P.dil r).G = P.G := by funext i; simp [G, dil, Slot.orderX]
lemma dil_q : (P.dil r).q = r • P.q := by funext i; simp [q, dil, Slot.orderX]
lemma dil_A : (P.dil r).A = P.A := by funext i; simp [A, dil, Slot.orderX]
lemma dil_ddot : (P.dil r).ddot = P.ddot := by funext i; simp [ddot, dil, Slot.orderX]
lemma dil_drive : (P.dil r).drive = r^2 • P.drive := rfl

lemma dil_g : (P.dil r).g = P.g := by rw [g, g, dil_p, dil_G, dil_A]

lemma dil_g1 : (P.dil r).g1 = r • P.g1 := by
  funext i j
  simp [g1, G1, p, A1, q, dot, dil, Slot.orderX]
  ring

lemma dil_g2 : (P.dil r).g2 = r^2 • P.g2 := by
  funext i j k
  simp [g2, G2, p, A2, q1, q, dot, dot1, dil, Slot.orderX]
  ring

lemma dil_regular : (P.dil r).regular = P.regular.scale r := by
  rw [regular, regular, dil_g, dil_g1, dil_g2]
  funext i
  cases i <;> simp [Inp.mk, Inp.scale, IdI.weight, settings, dil, Slot.orderX, Port.weight]

lemma mv (g : Ten ℝ) (x : Four ℝ) :
    Raw.mv g (r • x) = r • Raw.mv g x :=
  Matrix.mulVec_smul (Matrix.of (unpack g)) r x

lemma bil (g : Ten ℝ) (x y : Four ℝ) :
    Raw.bil g (r • x) (r • y) = r^2 * Raw.bil g x y := by
  rw [← Raw.dot_mv, mv, smul_dotProduct, dotProduct_smul, Raw.dot_mv, smul_smul, smul_eq_mul, sq]

-- end internal

public lemma dil_eik : (P.dil r).eik = r^2 * P.eik := /-impl-/ by
  rw [eik, eik, dil_G, dil_q, Raw.quad, bil]
  rfl

public lemma dil_wave : (P.dil r).wave = r^2 • P.wave := /-impl-/ by
  rw [wave, wave, dil_G, dil_drive, dil_regular, dil_g, dil_A, dil_q, dil_ddot,
    mv, mv, bil, Inp.num_scale, Inp.den_scale]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Period times full equation: polynomial at period zero. -/
@[expose] public def pulse := P.p • P.wave + (P.eik * Raw.det P.g ^ 2) • P.ddot

-- begin internal

lemma full_pulse {a : ℝ} (h : P.p * a = 1) : P.full a = a • P.pulse := by
  rw [P.full_eq h, pulse, smul_add, smul_smul, mul_comm a P.p, h, one_smul, smul_smul, mul_assoc]

lemma dil_pulse : (P.dil r).pulse = r^2 • P.pulse := by
  rw [pulse, pulse, dil_p, dil_wave, dil_eik, dil_g, dil_ddot, smul_comm P.p, smul_add,
    mul_assoc, mul_smul]

-- end internal

end Pencil

namespace Bake
open scoped Dominance ER.PolyRel.Tactic

-- begin internal

section

/-! ## Calculus of pairs

We evaluate pencils simultaneously at two sets of inputs. Fields
have symbolic bounds of unit size; differences have an assigned
size d (later negligible or a power of depth).
-/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} [Axes E ι] {P : Gauge} {x : ℋ E} {c : ℋ (ι → ℝ)} {d : ℋ ℝ}

abbrev Close (P : Gauge) (x : ℋ E) (c : ℋ (ι → ℝ)) (d : ℋ ℝ) (f g : ℋ (E → F)) :=
  P.Twin ⊤ f g x c d

lemma weighted {f : ℋ (E → ℝ)} {r : ℋ ℝ} (h : P.Sym ⊤ f x c d)
    (i : ι) (hi : P.Dom (r * c i) 1) :
    P.Sym ⊤ (fun y => r * pd i f y) x c d := by
  apply ((Sym.const (Dom.refl (a := r))).mul (h.pd i le_top)).mono
  simpa [mul_left_comm] using Dom.mul (Dom.refl (a := d)) hi

lemma Close.weighted {f g : ℋ (E → ℝ)} {r : ℋ ℝ} (h : Close P x c d f g)
    (i : ι) (hi : P.Dom (r * c i) 1) :
    Close P x c d (fun y => r * pd i f y) (fun y => r * pd i g y) := by
  refine ⟨Bake.weighted h.left i hi, Bake.weighted h.right i hi,
    (Bake.weighted h.sub_sym i hi).congr ?_⟩
  evt [h.left.uc 1 le_top, h.right.uc 1 le_top] with cf cg
  filter_upwards [cf.ev_nat, cg.ev_nat] with y a b
  exact ((congrArg (r * ·) (pd_sub i a.diff1 b.diff1)).trans (mul_sub ..)).symm

namespace Close

lemma det {f g : ℋ (E → Ten ℝ)} (h : Close P x c d f g) :
    Close P x c d (fun y => Raw.det (f y)) (fun y => Raw.det (g y)) :=
  Raw.det.polyrel (pairRel P x c d f g) id 0 (fun i => h.apply i)

variable {p q : ℋ (E → Pencil ℝ)} (h : Close P x c d p q)

include h

lemma eik : Close P x c d (fun y => (p y).eik) (fun y => (q y).eik) :=
  Pencil.eik.polyrel (pairRel P x c d p q) id 0 (fun i => h.apply i)

lemma wave : Close P x c d (fun y => (p y).wave) (fun y => (q y).wave) :=
  Twin.pi (Pencil.wave.polyrel (pairRel P x c d p q) id 0 (fun i => h.apply i))

lemma detg : Close P x c d (fun y => Raw.det (p y).g) (fun y => Raw.det (q y).g) :=
  det (Twin.pi (Pencil.g.polyrel (pairRel P x c d p q) id 0 (fun i => h.apply i)))

lemma den : Close P x c d (fun y => (p y).regular.den) (fun y => (q y).regular.den) :=
  Inp.den.polyrel (pairRel P x c d p q) 0 (fun z => z.regular) ((0 : Pencil ℝ).regular)
    (Pencil.regular.polyrel (pairRel P x c d p q) id 0 (fun i => h.apply i))

lemma ddot : Close P x c d (fun y => (p y).ddot) (fun y => (q y).ddot) :=
  Twin.pi fun i => h.apply (.ddot i)

lemma pulse : Close P x c d (fun y => (p y).pulse) (fun y => (q y).pulse) := by
  simp only [Pencil.pulse, pow_two]
  exact ((h.apply .p).smul h.wave).add ((h.eik.smul (h.detg.smul h.detg)).smul h.ddot)

end Close

end

-- end internal

/-! ## Pencil estimates from fields -/

public abbrev Sp := X 4
public abbrev Cyl := Sp × ℝ
public abbrev Ax := Fin 4
public abbrev Coord := Ax ⊕ Unit
public abbrev Two := ℝ × ℝ
public abbrev Duo := Unit ⊕ Unit

/-- Fields to play (at each plot parameter). Think of the plot parameter
as (frequency-root variable, variation variable). `period` at actual play
is reciprocal frequency. -/
public structure Canvas where
  period : ℝ
  ports : Sp → Ports ℝ
  G : TenF
  phi : ScalF
  amp : Cyl → Ten ℝ

@[expose] public def Canvas.unit (s : Canvas) (z : Cyl) : Pencil ℝ :=
  (unitPen (fun i x => s.ports x i) s.period s.G s.phi s.amp).here z

@[expose] public def Canvas.Q (s : Canvas) (r : ℝ) (z : Cyl) := (s.unit z).dil r

@[expose] public def fee (c : Ax → ℝ) : Coord → ℝ := Sum.elim c 1

public structure Budget (P : Gauge) (r : ℋ ℝ) (c : ℋ (Ax → ℝ)) : Prop where
  pos : Ev (0 < r)
  bound : P.Dom r 1
  paid (i : Ax) : P.Dom (r * c i) 1

-- begin internal

lemma Close.comp
    {E F G : Type} {ι κ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ] [Fintype κ]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Gauge} {d : ℋ ℝ} {x : ℋ E} {c : ℋ (ι → ℝ)} {c' : ℋ (κ → ℝ)}
    {f : ℋ (E → F)} {g h : ℋ (F → G)}
    (b : P.Fits ⊤ f x c c') (a : Close P (f x) c' d g h) :
    Close P x c d (g ∘ f) (h ∘ f) :=
  ⟨a.left.comp b, a.right.comp b, a.sub_sym.comp b⟩

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable {P : Gauge} {c : ℋ (ι → ℝ)} {d r : ℋ ℝ}
  {x : ℋ (Two × E)}

lemma sew (f : Two × E → ℝ) (a b : ℝ) (i : ι) (z : Two × E)
    (h : CAt 1 (fun y => a * f y) z) :
    b * a * pd i (fun w => f (z.1, w)) z.2 =
      b * pd (.inr i) (fun y => a * f y) z := by
  rcases z with ⟨x, y⟩
  rw [pd_inr i h.diff1, mul_assoc]
  exact congrArg (b * ·) (congrFun (pd_const_real_smul i a (fun w => f (x, w))) y).symm

/-- `Close` (the unit-size symbolic pair bound) after paying n factors of r.
Takes care of differentiating holding plot parameters fixed; a spacetime
derivative needs one extra r, angle derivatives are free. -/
def Layer (P : Gauge) (x : ℋ (Two × E)) (c : ℋ (ι → ℝ)) (d r : ℋ ℝ)
    (n : ℕ) (f g : ℋ (Two × E → ℝ)) :=
  Close P x (Sum.elim 1 c) d (fun z => r^n * f z) (fun z => r^n * g z)

variable {f g : ℋ (Two × E → ℝ)} {n : ℕ}

lemma layer (r : ℋ ℝ) (h : Close P x (Sum.elim 1 c) d f g) :
    Layer P x c d r 0 f g := by
  unfold Layer
  simpa using h

lemma Layer.step (h : Layer P x c d r n f g) (i : ι) (m : ℕ)
    (cost : P.Dom (r^m * c i) 1) :
    Layer P x c d r (m+n)
      (fun z => pd i (fun w => f (z.1, w)) z.2)
      (fun z => pd i (fun w => g (z.1, w)) z.2) := by
  unfold Layer at *
  simp only [pow_add]
  refine (h.weighted (.inr i) cost).congr ?_ ?_
  · evt [h.left.uc 1 le_top] with hc
    exact hc.ev_nat.mono fun z hz => sew f _ _ i z hz
  · evt [h.right.uc 1 le_top] with hc
    exact hc.ev_nat.mono fun z hz => sew g _ _ i z hz

end

section
variable {P : Gauge} {c : ℋ (Ax → ℝ)} {d r : ℋ ℝ}
  {x : ℋ (Two × Cyl)}
variable {f g : ℋ (Two × Cyl → ℝ)} {n : ℕ}

lemma Layer.X (h : Layer P x (fee c) d r n f g) (bud : Budget P r c) (i : Ax) :
    Layer P x (fee c) d r (1+n)
      (fun z => pd (.inl i) (fun w => f (z.1, w)) z.2)
      (fun z => pd (.inl i) (fun w => g (z.1, w)) z.2) :=
  h.step _ _ (by simpa using! bud.paid i)

lemma Layer.ang (h : Layer P x (fee c) d r n f g) :
    Layer P x (fee c) d r (0+n)
      (fun z => pd (.inr ()) (fun w => f (z.1, w)) z.2)
      (fun z => pd (.inr ()) (fun w => g (z.1, w)) z.2) :=
  h.step _ _ (by simp only [pow_zero, one_mul]; exact (Dom.refl (a := (1 : ℋ ℝ))))

end

/-- Main pencil bound: two plots of canvases are Close; so are
their dilated pencils. Also used for ordinary unit-size estimates (same plot twice). -/
lemma joint {P : Gauge} {x : ℋ Sp} {θ : ℋ ℝ} {e : ℋ Two} {c : ℋ (Ax → ℝ)} {d r : ℋ ℝ}
    (bud : Budget P r c) (s t : ℋ (Two → Canvas))
    (period : Close P e 1 d (fun a => (s a).period) (fun a => (t a).period))
    (ports : Close P (e, x) (Sum.elim 1 c) d (fun y => (s y.1).ports y.2) (fun y => (t y.1).ports y.2))
    (slow : Close P (e, x) (Sum.elim 1 c) d (fun y => (s y.1).G y.2) (fun y => (t y.1).G y.2))
    (phi : Close P (e, x) (Sum.elim 1 c) d (fun y => (s y.1).phi y.2) (fun y => (t y.1).phi y.2))
    (amp : Close P (e, x, θ) (Sum.elim 1 (fee c)) d
      (fun y => (s y.1).amp y.2) (fun y => (t y.1).amp y.2)) :
    Close P (e, x, θ) (Sum.elim 1 (fee c)) d
      (fun y => (s y.1).Q r y.2) (fun y => (t y.1).Q r y.2) := by
  have proj : P.Fits ⊤ (fun z => (z.1, z.2.1)) (e, x, θ) (Sum.elim 1 (fee c)) (Sum.elim 1 c) :=
    Fits.fst_proj.prodMk (Fits.fst_proj.comp Fits.snd_proj)
  have G i := layer r (Close.comp proj (slow.apply i))
  have A i := layer r (amp.apply i)
  have q (i : Ax) : Layer P (e, x, θ) (fee c) d r 1
      (fun y => pd i (s y.1).phi y.2.1)
      (fun y => pd i (t y.1).phi y.2.1) := by
    have h := (layer r phi).step i 1 (by simpa using bud.paid i)
    unfold Layer at *
    exact h.comp proj
  refine Twin.pi ?_
  intro i
  -- Simplify corrections (ds = 0) before case splitting, as in UnitThrough.slots.
  simp only [Canvas.Q, Canvas.unit, Pencil.dil, Pencil.here, unitPen, pencil,
    Pi.zero_apply, zero_mul, sub_zero, mul_zero]
  cases i with
  | p => exact layer r (period.comp (x := (e, x, θ)) (f := Prod.fst) Fits.fst_proj)
  | port i =>
    exact (Twin.same (Sym.const (by simpa using bud.bound.pow i.weight :
      P.Dom (r ^ i.weight) 1))).smul (Close.comp proj (ports.apply i))
  | G l => exact G l
  | G1 i l => exact (G l).X bud i
  | G2 i j l => exact ((G l).X bud j).X bud i
  | q i => exact q i
  | q1 i j => exact (q j).X bud i
  | A l => exact A l
  | A1 i l => exact (A l).X bud i
  | A2 i j l => exact ((A l).X bud j).X bud i
  | dot l => exact (A l).ang
  | ddot l => exact (A l).ang.ang
  | dot1 i l => exact ((A l).X bud i).ang

lemma pair {P : Gauge} {x : ℋ Sp} {θ : ℋ ℝ} {c : ℋ (Ax → ℝ)} {d r : ℋ ℝ}
    (bud : Budget P r c) (s t : ℋ Canvas)
    (period : P.Dom s.period 1) (pe : Ev (s.period = t.period))
    (ports : Close P x c d s.ports t.ports)
    (slow : Close P x c d s.G t.G)
    (phi : Close P x c d s.phi t.phi)
    (amp : Close P (x, θ) (fee c) d s.amp t.amp) :
    Close P (x, θ) (fee c) d (s.Q r) (t.Q r) := by
  have p : Close P (0 : ℋ Two) 1 d (fun _ => s.period) (fun _ => t.period) :=
    (Twin.same (Sym.const period)).congr (Ev.all (EventuallyEq.refl ..))
      (pe.mono fun h => Eventually.of_forall fun _ => h.symm)
  have pr : P.Fits ⊤ Prod.snd ((0 : Two), x) (Sum.elim 1 c) c := Fits.snd_proj
  have pc : P.Fits ⊤ Prod.snd ((0 : Two), x, θ) (Sum.elim 1 (fee c)) (fee c) := Fits.snd_proj
  have back : P.Fits ⊤ (fun y => ((0 : Two), y)) (x, θ) (fee c) (Sum.elim 1 (fee c)) :=
    (Fits.const _).prodMk Fits.id
  exact (joint bud (fun _ => s) (fun _ => t) p (ports.comp pr) (slow.comp pr) (phi.comp pr)
    (amp.comp pc)).comp back

-- end internal

/-! ## Reading actual equations -/

public abbrev Temp (g : Ten ℝ) := Temporal (unpack g)

namespace Canvas

variable (s : Canvas) (r : ℝ) (z : Cyl)

@[expose] public def val := s.G z.1 + s.period • s.amp z

@[expose] public def eik (x : Sp) := Raw.quad (invTen (s.G x)) (grad4 s.phi x)

/-- The metric with frequency k and phase offset b. -/
@[expose] public def wave (k b : ℝ) : TenF := fun x => s.val (x, k*s.phi x+b)

@[expose] public def input (g : TenF) (x : Sp) : Inp ℝ :=
  Inp.mk (g x) (grad4 g x) (hes4 g x) (fun i => s.ports x (.setting i))

@[expose] public def resid (g : TenF) (x : Sp) :=
  driven (s.input g x) (fun i => s.ports x (.drive i))

public lemma resid_congr {g h : TenF} {x} (e : g =ᶠ[𝓝 x] h) :
    s.resid g x = s.resid h x := /-impl-/ by
  rw [resid, resid, input, input, e.self_of_nhds, grad4_congr e, hes4_congr e]

@[expose] public def Using (ice : Frozen) : Prop := ∀ x, s.ports x = Ports.mk (ice.data x) 0

@[expose] public def den (g : Ten ℝ) := Raw.det g * unpack (Raw.adj g) 0 0

public lemma den_ne {g : Ten ℝ} (ht : Temp g) : den g ≠ 0 := /-impl-/
  Inp.den_ne_zero (j := Inp.mk g 0 0 0) ht

public lemma den_reg (g : Ten ℝ) : CAt ⊤ den g := /-impl-/ by
  unfold den
  polysmooth

-- begin internal

lemma Q_g : (s.Q r z).g = s.val z := (s.unit z).dil_g r

lemma Q_eik (ht : Temp (s.G z.1)) :
    (s.Q r z).eik = r^2 * (Raw.det (s.G z.1) * s.eik z.1) := by
  rw [Q, Pencil.dil_eik, Pencil.eik_eq (P := s.unit z) (invTen_isInv_temporal ht)]
  rfl

variable {r z}

lemma Q_den : (s.Q r z).regular.den = den (s.val z) := by rw [← s.Q_g (r := r)]; rfl

structure Reg (s : Canvas) (z : Cyl) : Prop where
  phi : CAt 2 s.phi z.1
  slow : CAt 2 s.G z.1
  amp : CAt 2 s.amp z

lemma input_eq {k b : ℝ} (per : s.period * k = 1)
    (eq : k * s.phi z.1 + b = z.2) (h : s.Reg z) :
    (s.unit z).total k = s.input (s.wave k b) z.1 := by
  have hp : s.period ≠ 0 := left_ne_zero_of_mul (by rw [per]; simp)
  have ek : k = s.period⁻¹ := by field_simp; rwa [mul_comm]
  subst k
  rcases z with ⟨x, θ⟩
  dsimp only at eq
  subst θ
  exact unitPen.chain _ hp b h.phi h.slow h.amp

lemma det_ne {g : Ten ℝ} (ht : Temp g) : Raw.det g ≠ 0 := left_ne_zero_of_mul (den_ne ht)

lemma resid_F {ice : Frozen} (hi : s.Using ice)
    {g : TenF} {x} (ht : Temp (g x)) :
    s.resid g x = den (g x) • ice.F g x := by
  rw [resid, input, hi]
  change driven (ice.input g x) 0 = _
  rw [driven, smul_zero, sub_zero, Inp.num_eq (j := ice.input g x) ht]
  rfl

/-- The residual of the wave, via exact chain rule and principal deletion.
Use the singularity-free pulse for Taylor, paying powers `k`, `r⁻²` here. -/
lemma identity {k b : ℝ} (per : s.period * k = 1)
    (eq : k * s.phi z.1 + b = z.2) (h : s.Reg z) (ht : Temp (s.G z.1)) (hr : 0 < r) :
    s.resid (s.wave k b) z.1 =
      (k/r^2) • (Raw.det (s.G z.1))⁻¹ • (s.Q r z).pulse := by
  rw [Q, Pencil.dil_pulse, smul_comm (Raw.det _)⁻¹, smul_smul, div_mul_cancel₀ _ (by positivity),
    smul_comm k, ← Pencil.full_pulse _ (show (s.unit z).p * k = 1 from per), Pencil.full,
    s.input_eq per eq h]
  exact (inv_smul_smul₀ (det_ne ht) _).symm

def factor (z : Cyl) := (Raw.det (s.G z.1))⁻¹ * (den (s.val z))⁻¹

lemma reply {ice : Frozen} (hi : s.Using ice) {k b : ℝ} (per : s.period * k = 1)
    (eq : k * s.phi z.1 + b = z.2) (h : s.Reg z)
    (ht : Temp (s.G z.1)) (ht' : Temp (s.val z)) (hr : 0 < r) :
    ice.F (s.wave k b) z.1 = (k/r^2) • s.factor z • (s.Q r z).pulse := by
  have ew : s.wave k b z.1 = s.val z := by rw [wave, eq]
  rw [factor, mul_comm, mul_smul, smul_comm, ← s.identity per eq h ht hr,
    s.resid_F hi (by rwa [ew]), ew, inv_smul_smul₀ (den_ne ht')]

-- end internal

end Canvas

-- begin internal

lemma unpack_cont : Continuous (unpack (R := ℝ)) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

lemma temp_open {g : Ten ℝ} (ht : Temp g) : ∀ᶠ g' in 𝓝 g, Temp g' :=
  ((unpack_cont.tendsto g).eventually (Temporal.eventually ht)).mono fun _ h => h (unpack_swap _)

lemma det_reg (g : Ten ℝ) : CAt ⊤ Raw.det g := by polysmooth

-- end internal

/-- Converges to a temporal form. -/
@[expose] public def TrueMet (g : ℋ (Ten ℝ)) := ∃ m, Cv g m ∧ Temp m

variable {g g' : ℋ (Ten ℝ)}

public lemma TrueMet.temp (h : TrueMet g) : Ev (Temp g) := /-impl-/ by
  obtain ⟨_, c, t⟩ := h
  exact c.ev (temp_open t)

public lemma TrueMet.transfer (h : TrueMet g) (h' : Cv (g' - g) 0) : TrueMet g' := /-impl-/ by
  obtain ⟨m, c, t⟩ := h
  refine ⟨m, ?_, t⟩
  simpa using! h'.add c

-- begin internal

lemma TrueMet.detInv
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {P : Gauge} {f : ℋ (E → Ten ℝ)} {x : ℋ E} {c : ℋ (ι → ℝ)}
    (hf : P.Sym ⊤ f x c 1) (h : TrueMet (f x)) :
    P.Sym ⊤ (fun y => (Raw.det (f y))⁻¹) x c 1 := by
  obtain ⟨_, cv, t⟩ := h
  have low : P.Dom (1 : ℋ ℝ) (Raw.det (f x)) :=
    ((cv.post (det_reg _).continuousAt).lower_dom (Canvas.det_ne t)).of_ordinary
  exact ((Close.det (Twin.same (d := 1) hf)).inv low low).left

lemma TrueMet.den (h : TrueMet g) (P : Gauge) :
    P.Dom (1 : ℋ ℝ) (Canvas.den g) := by
  obtain ⟨_, cv, t⟩ := h
  exact ((cv.post (Canvas.den_reg _).continuousAt).lower_dom (Canvas.den_ne t)).of_ordinary

-- end internal

/-! ## Fast substitution -/
variable {K : Scale}
local notation "k" => (K.val)

section

variable {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {c : ℋ (ι → ℝ)} {f : ℋ (E → F)}
  {d : ℋ (κ → ℝ)} {M : Mask ι} {s : ℋ ℝ}

@[expose] public def fast (K : Scale) (c : ℋ (ι → ℝ)) : ℋ (ι → ℝ) := K.val • c

-- begin internal

lemma fast_dom (i : ι) : K.g.Dom (c i) (fast K c i) := by
  change K.g.Dom (c i) (k * c i)
  dominance only

-- end internal

public lemma fits_fast [Axes F κ] (h : K.g.Fits ⊤ f x c d M) :
    K.g.Fits ⊤ f x (fast K c) d M := /-impl-/
  h.cost_left fast_dom

public lemma inflate (h : K.g.Sym ⊤ f x c s M) : K.g.Sym ⊤ f x (fast K c) s M := /-impl-/
  h.cost fast_dom

public lemma fits_phase {f : ℋ (E → ℝ)} (h : K.g.Sym ⊤ f x c 1) :
    K.g.Fits ⊤ (fun z => k * f z) x (fast K c) 1 := /-impl-/ by
  have t : K.g.Sym ⊤ (fun z => k * f z) x c k := by
    simpa using (Sym.const (Dom.refl (a := k))).mul h
  exact (t.drift.reprice fast_dom (fun i => by simp only [one_mul]; exact Dom.refl)).fits_one

public lemma deflate (h : ∀ b : ℝ, K.g.Sym ⊤ f x (fast K c) (k^b*s) M)
    (a : ℝ) : K.g.Sym ⊤ f x c (k^a*s) M := /-impl-/
  Sym.absorb h (fun _ => ⟨1, by simp only [Real.rpow_one]; exact Dom.refl⟩) a

end

/-! ## Single canvas (at an optic point)

The depth r here is frozen at x; neighboring expressions use the
same r even as functions in the germ.
-/

variable {x : ℋ Sp} {c : ℋ (Ax → ℝ)} {r : ℋ ℝ} {m : ℝ} {s : ℋ Canvas}

public structure Steady (K : Scale) (x : ℋ Sp) (c : ℋ (Ax → ℝ)) (r : ℋ ℝ)
    (s : ℋ Canvas) : Prop where
  budget : Budget K.g r c
  period : Ev (s.period = K.val⁻¹)
  ports : K.g.Sym ⊤ s.ports x c 1
  slow : K.g.Sym ⊤ s.G x c 1
  trueMet : TrueMet (s.G x)
  phi : K.g.Sym ⊤ s.phi x c 1
  amp (θ : ℋ ℝ) : K.g.Sym ⊤ s.amp (x, θ) (fee c) 1

/-- Primal at an optics point, before or after correction. -/
public structure Trace (K : Scale) (x : ℋ Sp) (c : ℋ (Ax → ℝ)) (r : ℋ ℝ) (m : ℝ)
    (s : ℋ Canvas) : Prop extends Steady K x c r s where
  small (θ : ℋ ℝ) : K.g.Sym ⊤ s.amp (x, θ) (fee c) (r^m)
  pulse (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (fun z => (s.Q r z).pulse) (x, θ) (fee c) (K.val^b)
  eikQ (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (fun z => (s.Q r z).eik) (x, θ) (fee c) (K.val^b)

-- begin internal

namespace Steady

variable (h : Steady K x c r s)
include h

lemma dom : K.g.Dom s.period 1 := by dominance only [h.period]

lemma per : Ev (s.period * k = 1) := by
  evt [h.period] with hp
  rw [hp, inv_mul_cancel₀ K.pos.ne']

lemma det (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (Raw.det (s.G z.1))⁻¹) (x, θ) (fee c) 1 :=
  (h.trueMet.detInv h.slow).comp (x := (x, θ)) (f := Prod.fst) Fits.fst_proj

lemma real (θ : ℋ ℝ) : TrueMet (s.val (x, θ)) := by
  apply h.trueMet.transfer
  simp only [Canvas.val, add_sub_cancel_left, cv_zero_iff]
  dominance only [h.period, (h.amp θ).val]

lemma sound (θ : ℋ ℝ) : Ev (∀ᶠ z in 𝓝 (x, θ), s.Reg z ∧ Temp (s.G z.1) ∧ Temp (s.val z)) := by
  evt [h.phi.uc 2 le_top, h.slow.uc 2 le_top, (h.amp θ).uc 2 le_top,
    h.trueMet.temp, (h.real θ).temp] with cp cg ca tg tv
  have cv : ContinuousAt s.val (x, θ) :=
    (cg.continuousAt.comp (x := (x, θ)) (f := Prod.fst) continuousAt_fst).add
      ((continuousAt_const (y := s.period)).smul ca.continuousAt)
  have proj : Tendsto Prod.fst (𝓝 (x, θ)) (𝓝 x) := continuousAt_fst
  filter_upwards [proj.eventually cp.ev_nat, proj.eventually cg.ev_nat, ca.ev_nat,
    proj.eventually (cg.continuousAt.eventually (temp_open tg)), cv.eventually (temp_open tv)]
    with z p g a t u
  exact ⟨⟨p, g, a⟩, t, u⟩

end Steady

def Canvas.mute (s : Canvas) : Canvas := {s with amp := fun _ => 0}

lemma Steady.mute (h : Steady K x c r s) : Steady K x c r s.mute :=
  { h with amp := fun _ => Sym.zero }

-- end internal

/-- Acceleration at circle argument (phase offset frozen during the
derivatives in the equation). -/
@[expose] public def ringF (k' : ℝ) (ice : Frozen) (s : Canvas) (z : Cyl) :=
  ice.F (s.wave k' (z.2 - k' * s.phi z.1)) z.1

-- begin internal

lemma ringF_mute (k' : ℝ) (ice : Frozen) (s : Canvas) (z : Cyl) :
    ringF k' ice s.mute z = ice.F s.G z.1 := by
  unfold ringF Canvas.wave Canvas.val
  simp [Canvas.mute]

lemma Steady.echo (h : Steady K x c r s) (θ : ℋ ℝ)
    {ice : ℋ Frozen} (hi : Ev (s.Using ice)) :
    Ev (ringF k ice s =ᶠ[𝓝 (x, θ)] fun z => (k/r^2) • s.factor z • (s.Q r z).pulse) := by
  evt [hi, h.sound θ, h.per, h.budget.pos] with u h p hp
  filter_upwards [h] with z hz
  exact s.reply u p (by ring) hz.1 hz.2.1 hz.2.2 hp

namespace Trace

variable (h : Trace K x c r m s)
include h

lemma quieter (θ : ℋ ℝ) :
    Close K.g (x, θ) (fee c) (r^m) (s.Q r) (s.mute.Q r) := by
  refine pair h.budget _ _ h.dom (Ev.all rfl) (Twin.same h.ports)
    (Twin.same h.slow) (Twin.same h.phi) ⟨h.amp θ, Sym.zero, ?_⟩
  change K.g.Sym ⊤ (s.amp - 0) _ _ _
  simpa using! h.small θ

lemma factor (θ : ℋ ℝ) :
    Close K.g (x, θ) (fee c) (r^m) s.factor s.mute.factor := by
  have den := (h.quieter θ).den
  simp only [Canvas.Q_den] at den
  exact (Twin.same (h.det θ)).smul
    (den.inv ((h.real θ).den K.g) ((h.mute.real θ).den K.g))

lemma echoTiny {ice : ℋ Frozen} (hi : Ev (s.Using ice)) (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (ringF k ice s) (x, θ) (fee c) (k^b / r^2) := by
  refine ((Sym.const (Dom.refl (a := k/r^2))).smul
    ((h.factor θ).left.smul (h.pulse θ (b-1)))).congr (h.echo θ hi) |>.mono ?_
  dominance only

lemma echo_diff {ice : ℋ Frozen} (hi : Ev (s.Using ice)) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (ringF k ice s - ringF k ice s.mute) (x, θ) (fee c)
      (k / r^2 * r^m) := by
  have rep := (h.factor θ).smul (h.quieter θ).pulse
  refine ((Sym.const (Dom.refl (a := k/r^2))).smul rep.sub_sym).congr ?_
  evt [h.echo θ hi, h.mute.echo θ hi] with a b
  filter_upwards [a, b] with z hz hz'
  simp [hz, hz', smul_sub]

end Trace

-- end internal

/-- Defect, subtracting the circle value at actual phase. -/
@[expose] public def defect (k' : ℝ) (ice : Frozen) (s : Canvas) (z : Cyl) :=
  ringF k' ice s z - ringF k' ice s (z.1, k'*s.phi z.1)

public lemma Trace.defect_bound (h : Trace K x c r m s)
    {ice : ℋ Frozen} (hi : Ev (s.Using ice)) (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (defect k ice s) (x, θ) (fee c) (k^b * r^(m-10)) := /-impl-/ by
  have fit : K.g.Fits ⊤ (fun z => (z.1, k*s.phi z.1)) (x, θ) (fast K (fee c)) (fee c) :=
    (fits_fast Fits.fst_proj).prodMk (fits_phase
      (x := (x, θ)) (c := fee c) (h.phi.comp (x := (x, θ)) (f := Prod.fst) Fits.fst_proj))
  have pos := h.budget.pos
  have bd := h.budget.bound
  refine deflate (fun a => ?_) b
  by_cases tiny : K.Negl r
  · refine ((inflate (h.echo_diff hi θ)).sub
      ((h.echo_diff hi (k*s.phi x)).comp (f := fun z => (z.1, k*s.phi z.1)) fit)).congr
      ?_ |>.mono ?_
    · exact Ev.all (Eventually.of_forall fun z => by simp [defect, ringF_mute])
    · dominance only [pos, tiny]
  · obtain ⟨l, lo⟩ := Scale.not_negl_iff.mp tiny
    let d := a + min (l * (m-8)) 0
    refine ((inflate (h.echoTiny hi θ d)).sub
      ((h.echoTiny hi (k*s.phi x) d).comp (f := fun z => (z.1, k*s.phi z.1)) fit)).mono ?_
    unfold d
    dominance only [pos, bd, lo]

public lemma Trace.eik_bound (h : Trace K x c r m s) (b : ℝ) (hr : ¬ K.Negl r) :
    K.g.Sym ⊤ s.eik x c (k^b/r) := /-impl-/ by
  obtain ⟨l, lo⟩ := Scale.not_negl_iff.mp hr
  have t := (h.det 0).mul (h.eikQ 0 (b+l))
  have t' := ((Sym.const (Dom.refl (a := (r^2)⁻¹))).mul t).comp (x := x) (c := c) (m := ⊤)
    (f := fun z => (z, 0)) (Fits.id.prodMk (Fits.const _))
  refine (t'.mono (by dominance only [lo, h.budget.pos])).congr ?_
  evt [h.trueMet.temp, h.slow.uc.continuous, h.budget.pos] with ht hc rp
  filter_upwards [hc.eventually (temp_open ht)] with z hz
  dsimp only [Function.comp_apply]
  rw [Canvas.Q_eik _ _ _ hz]
  have := Canvas.det_ne hz
  field_simp

@[expose] public def Canvas.polish (s : Canvas) (G : TenF) (p : Sp → Ports ℝ) : Canvas :=
  { s with G := G, ports := p }

public lemma Trace.polish (h : Trace K x c r m s)
    {g : ℋ TenF} {p : ℋ (Sp → Ports ℝ)}
    (hv : ∀ b : ℝ, K.g.Sym ⊤ (p - s.ports) x c (k^b))
    (hg : ∀ b : ℝ, K.g.Sym ⊤ (g - s.G) x c (k^b)) :
    Trace K x c r m (s.polish g p) := /-impl-/ by
  have ports : K.g.Sym ⊤ p x c 1 := by
    have d := hv 0
    simp only [Real.rpow_zero] at d
    simpa using d.add h.ports
  have slow : K.g.Sym ⊤ g x c 1 := by
    have d := hg 0
    simp only [Real.rpow_zero] at d
    simpa using d.add h.slow
  have met : TrueMet (g x) := by
    refine h.trueMet.transfer ?_
    rw [cv_zero_iff]
    have hd : K.g.Dom (g x - s.G x) (k^(-1 : ℝ)) := (hg (-1)).val
    dominance only [hd]
  have tw (θ : ℋ ℝ) (b : ℝ) :=
    pair (θ := θ) h.budget (s.polish g p) s h.dom (Ev.all rfl)
      ⟨ports, h.ports, hv b⟩ ⟨slow, h.slow, hg b⟩ (Twin.same h.phi) (Twin.same (h.amp θ))
  exact {
    budget := h.budget
    period := h.period
    ports := ports
    slow := slow
    trueMet := met
    phi := h.phi
    amp := h.amp
    small := h.small
    pulse θ b := by simpa using (tw θ b).pulse.sub_sym.add (h.pulse θ b)
    eikQ θ b := by simpa using (tw θ b).eik.sub_sym.add (h.eikQ θ b)
  }

/-! ## Manifold of canvases in the variation parameter

Values and first variation get negligible residuals.
-/

public abbrev first (β : Type) : Mask (Unit ⊕ β) := (Mask.limit 1).left

/-- One actual frequency; primal + variation. Before correction. -/
public structure Motor (K : Scale) (x : ℋ Sp) (c : ℋ (Ax → ℝ)) (r : ℋ ℝ)
    (S : ℋ (ℝ → Canvas)) : Prop where
  budget : Budget K.g r c
  period : Ev (∀ y, (S y).period = K.val⁻¹)
  slow : K.g.Sym ⊤ (fun z => (S z.1).G z.2) (0, x) (Sum.elim 1 c) 1
  met : TrueMet ((S 0).G x)
  phi : K.g.Sym ⊤ (fun z => (S z.1).phi z.2) (0, x) (Sum.elim 1 c) 1
  amp (θ : ℋ ℝ) : K.g.Sym ⊤ (fun z => (S z.1).amp z.2) (0, x, θ)
    (Sum.elim 1 (fee c)) 1
  pulse (θ : ℋ ℝ) (b : ℝ) : K.g.Sym ⊤ (fun z => ((S z.1).Q r z.2).pulse)
    (0, x, θ) (Sum.elim 1 (fee c)) (K.val^b) (first _)

-- begin internal

def path (k' : ℝ) (S : ℝ → Canvas) (z : ℝ × Sp) :=
  (z.1, z.2, k'*(S z.1).phi z.2)

-- end internal

namespace Motor

variable {S : ℋ (ℝ → Canvas)} (h : Motor K x c r S)
include h

-- begin internal

lemma fit : K.g.Fits ⊤ (path k S) (0, x) (fast K (Sum.elim 1 c))
    (Sum.elim 1 (fee c)) :=
  (fits_fast Fits.fst_proj).prodMk ((fits_fast Fits.snd_proj).prodMk (fits_phase h.phi))

lemma contribution :
    K.g.Sym ⊤ (fun z => (S z.1).wave k 0 z.2 - (S z.1).G z.2)
      (0, x) (fast K (Sum.elim 1 c)) k⁻¹ := by
  refine (((Sym.const (Dom.refl (a := k⁻¹))).smul
    ((h.amp (k*(S 0).phi x)).comp (f := path k S) (x := ((0 : ℝ), x)) h.fit)).mono
      (by dominance only)).congr ?_
  evt [h.period] with p
  exact Eventually.of_forall fun z => by simp [Canvas.wave, Canvas.val, path, p]

-- end internal

public lemma coarse :
    K.g.Sym ⊤ (fun z => (S z.1).wave k 0 z.2) (0, x) (fast K (Sum.elim 1 c)) 1 := /-impl-/ by
  simpa [Pi.add_def] using
    (h.contribution.mono (by dominance only : K.g.Dom k⁻¹ 1)).add (inflate h.slow)

public lemma small : Cv ((S 0).wave k 0 x - (S 0).G x) 0 := /-impl-/ by
  rw [cv_zero_iff]
  have hd : K.g.Dom ((S 0).wave k 0 x - (S 0).G x) k⁻¹ := h.contribution.val
  dominance only [hd]

public lemma resid (b : ℝ) :
    K.g.Sym ⊤ (fun z => (S z.1).resid ((S z.1).wave k 0) z.2)
      (0, x) (Sum.elim 1 c) (k^b / r^2) (first _) := /-impl-/ by
  simp only [div_eq_mul_inv]
  refine deflate (fun a => ?_) b
  have pulse := (h.pulse (k*(S 0).phi x) (a-1)).comp_mask (f := path k S) (x := ((0 : ℝ), x))
    (a := Sum.elim some fun _ => none)
    (h.fit.mask le_top) (Tied.fst.prodMk Tied.untagged)
  have d := inflate (h.met.detInv h.slow)
  refine (((Sym.const (Dom.refl (a := k / r^2))).smul
    ((d.mask le_top).smul pulse)).mono (by dominance only)).congr ?_
  evt [h.period, h.budget.pos, h.slow.uc 2 le_top, h.met.temp, h.phi.uc 2 le_top,
    (h.amp (k*(S 0).phi x)).uc 2 le_top, h.fit.uc.continuous]
    with per pos cg t cp ca cp'
  filter_upwards [cg.ev_nat, cg.continuousAt.eventually (temp_open t), cp.ev_nat,
    cp'.eventually ca.ev_nat] with ⟨y, z⟩ g t p a
  have good : (S y).Reg (z, k*(S y).phi z) :=
    ⟨p.chain (contDiffAt_const.prodMk contDiffAt_id),
      g.chain (contDiffAt_const.prodMk contDiffAt_id),
      a.chain (x := (z, k*(S y).phi z)) (f := Prod.mk y) (contDiffAt_const.prodMk contDiffAt_id)⟩
  have py : (S y).period * k = 1 := by rw [per, inv_mul_cancel₀ K.pos.ne']
  dsimp only [path, Function.comp_apply]
  -- Rewrite (rather than direct `exact`: defeq cost).
  rw [(S y).identity py (add_zero _) good t pos]

end Motor

/-! ## Feeding in a plot -/

@[expose] public def ThickZero (x : ℋ Sp) (f : ℋ (Two × Cyl → ℝ)) : Prop :=
  ∀ u : Tick, Ev (∃ S, x ∈ closure (interior S) ∧
    ∀ y ∈ S, ∀ θ, plotCoeff u (fun a => f (a, y, θ)) = 0)

@[expose] public def line (A t : ℋ ℝ) : Prop := Ev (|t| ≤ |A|)

@[expose] public def row (A : ℝ) (s : Two → Canvas) : ℝ → Canvas := fun y => s (A, y)

/-- Main input: a plot of canvases. A will be frequency to power −1/4,
m is an extra depth weight earned by amplitudes. Thick vanishing means
the TC (Taylor coefficients, in the two plot variables) vanish on a
thick set at x; separate set even for each TC suffices. -/
public structure Engine (K : Scale) (A : ℋ ℝ) (x : ℋ Sp) (c : ℋ (Ax → ℝ))
    (r : ℋ ℝ) (m : ℝ) (optic : Prop) (s : ℋ (Two → Canvas)) : Prop where
  root : Ev (A^4 = K.val⁻¹)
  budget : Budget K.g r c
  exponent : 0 ≤ m
  period : Ev (∀ e, (s e).period = e.1 ^ 4)
  ports (t : ℋ ℝ) (_ : line A t) :
    K.g.Sym ⊤ (fun z => (s z.1).ports z.2) ((t, 0), x) (Sum.elim 1 c) 1
  slow (t : ℋ ℝ) (_ : line A t) :
    K.g.Sym ⊤ (fun z => (s z.1).G z.2) ((t, 0), x) (Sum.elim 1 c) 1
  met : TrueMet ((s (A, 0)).G x)
  phi (t : ℋ ℝ) (_ : line A t) :
    K.g.Sym ⊤ (fun z => (s z.1).phi z.2) ((t, 0), x) (Sum.elim 1 c) 1
  amp (t : ℋ ℝ) (_ : line A t) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (s z.1).amp z.2) ((t, 0), x, θ) (Sum.elim 1 (fee c)) (r ^ m)
  wave (l) : ThickZero x (fun z => ((s z.1).Q r z.2).wave l)
  eik (_ : optic) : ThickZero x (fun z => ((s z.1).Q r z.2).eik)
  mute (_ : ¬optic) : Ev (∀ᶠ y in 𝓝 x, ∀ a θ, (s a).amp (y, θ) = 0)

section Taylor

variable {A : ℋ ℝ}

public lemma endpoint : line A A := /-impl-/ Ev.all le_rfl

-- begin internal

lemma start : line A 0 := Ev.all (by simp)

lemma vanish {f : ℋ (Two × Cyl → ℝ)} (θ : ℋ ℝ) (h : ThickZero x f)
    (root : Ev (A^4 = k⁻¹))
    (bnd : ∀ t : ℋ ℝ, line A t → K.g.Sym ⊤ f ((t, 0), x, θ) (Sum.elim 1 (fee c)) 1) (b : ℝ) :
    K.g.Sym ⊤ (fun z => f ((A, z.1), z.2)) (0, x, θ) (Sum.elim 1 (fee c)) (k ^ b) (first _) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  refine (plot_taylor_zero (4*n) bnd ?_).mono ?_
  · intro u _ w
    evt [h u, (plot_est (bnd 0 start) u).uc w.length le_top] with hx hf
    obtain ⟨U, hx, hU⟩ := hx
    let S := U ×ˢ (univ : Set ℝ)
    have hz : (x, θ) ∈ closure (interior S) := by
      rw [interior_prod_eq, closure_prod_eq]
      exact ⟨hx, by simp⟩
    refine (pds_eq_boundary hz ?_ w hf contDiffAt_const).trans (pds_zero _)
    exact eventually_mem_nhdsWithin.mono fun z hz => hU _ hz.1 _
  · simp only [pow_mul]
    dominance only [hn, root]

-- end internal

end Taylor

section

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {y : ℋ E} {d : ℋ (ι → ℝ)} {A b : ℋ ℝ}

-- begin internal

lemma rowSym {f : ℋ (Two × E → F)}
    (h : K.g.Sym ⊤ f ((A, 0), y) (Sum.elim 1 d) b) :
    K.g.Sym ⊤ (fun z => f ((A, z.1), z.2)) (0, y) (Sum.elim 1 d) b := by
  refine h.comp (x := ((0 : ℝ), y)) (f := fun z => ((A, z.1), z.2)) ?_
  rw [← show (Sum.elim 1 1 : Duo → ℝ) = 1 from Sum.elim_const_const _]
  exact ((Fits.const _).prodMk Fits.fst_proj).prodMk Fits.snd_proj

-- end internal

omit [Fintype ι] in
public lemma get_value {f : ℋ (ℝ × E → F)}
    (h : K.g.Sym ⊤ f (0, y) (Sum.elim 1 d) b (first _)) :
    K.g.Sym ⊤ (fun z => f (0, z)) y d b := /-impl-/ by
  simpa using! h.slice_left [] (by simp)

omit [Fintype ι] in
public lemma get_var {c : ℋ (Unit → ℝ)} {f : ℋ (ℝ × E → F)}
    (h : K.g.Sym ⊤ f (0, y) (Sum.elim c d) b (first _)) :
    K.g.Sym ⊤ (fun z => deriv (fun a => f (a, z)) 0) y d (b * c ()) := /-impl-/ by
  have t := h.slice_left [()] (by simp [Mask.mem_limit])
  simp only [List.map_cons, List.map_nil, List.prod_singleton] at t
  refine t.congr ?_
  evt [h.uc 1 le_top] with hc
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hc.ev_nat] with z hz
  exact ((pd_inl _ hz.diff1).trans (pd_real ..)).symm

end

namespace Engine

variable {A : ℋ ℝ} {optic : Prop} {S : ℋ (Two → Canvas)}
    (h : Engine K A x c r m optic S)
include h

-- begin internal

lemma periodSym {t : ℋ ℝ} (ht : line A t) :
    K.g.Sym ⊤ (fun a => (S a).period) (t, 0) 1 1 := by
  have ft : K.g.Sym ⊤ (fun a : Two => a.1) (t, 0) 1 1 := by
    change K.g.Sym ⊤ (Axes.coord (E := Two) (.inl ())) (t, 0) 1 1
    apply (Drift.coord_self _ (by simp only [Pi.one_apply, mul_one]; exact Dom.refl)).sym
    change K.g.Dom t 1
    unfold line at ht
    dominance only [ht, h.root]
  have f := ft.pow 4
  simp only [one_pow] at f
  refine f.congr ?_
  evt [h.period] with hp
  exact Eventually.of_forall hp

lemma amp_one {t : ℋ ℝ} (ht : line A t) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (S z.1).amp z.2) ((t, 0), x, θ) (Sum.elim 1 (fee c)) 1 :=
  (h.amp _ ht θ).mono (by dominance only [h.budget.pos, h.budget.bound, h.exponent])

lemma tw {t : ℋ ℝ} (ht : line A t) (θ : ℋ ℝ) :
    Close K.g ((t, 0), x, θ) (Sum.elim 1 (fee c)) 1
      (fun z => (S z.1).Q r z.2) (fun z => (S z.1).Q r z.2) :=
  joint h.budget S S (Twin.same (h.periodSym ht)) (Twin.same (h.ports _ ht))
    (Twin.same (h.slow _ ht)) (Twin.same (h.phi _ ht)) (Twin.same (h.amp_one ht θ))

lemma wave_est (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (fun z => ((row A S z.1).Q r z.2).wave)
      (0, x, θ) (Sum.elim 1 (fee c)) (k^b) (first _) := by
  exact Sym.pi fun l => vanish θ (h.wave l) h.root (fun _ ht => (h.tw ht θ).wave.left.apply l) b

lemma eik_est (ho : optic) (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (fun z => ((row A S z.1).Q r z.2).eik)
      (0, x, θ) (Sum.elim 1 (fee c)) (k^b) (first _) :=
  vanish θ (h.eik ho) h.root (fun _ ht => (h.tw ht θ).eik.left) b

lemma dark (ho : ¬optic) (θ : ℋ ℝ) :
    Ev (∀ᶠ z in 𝓝 ((0 : ℝ), x, θ), ((row A S z.1).Q r z.2).ddot = 0) := by
  evt [h.mute ho] with quiet
  have tend : Tendsto (fun z => z.2.1) (𝓝 ((0 : ℝ), x, θ)) (𝓝 x) :=
    continuousAt_snd.fst
  filter_upwards [tend.eventually (eventually_eventually_nhds.mpr quiet)] with z hz
  rw [Canvas.Q, Pencil.dil_ddot]
  funext l
  change pds [.inr (), .inr ()] (fun w => (S (A, z.1)).amp w l) z.2 = 0
  refine (pds_congr _ ?_).trans (pds_zero _)
  have tf : Tendsto Prod.fst (𝓝 z.2) (𝓝 z.2.1) := continuousAt_fst
  filter_upwards [tf.eventually hz] with ⟨y, w⟩ hw
  simp [hw]

lemma pulse_est (θ : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (fun z => ((row A S z.1).Q r z.2).pulse)
      (0, x, θ) (Sum.elim 1 (fee c)) (k^b) (first _) := by
  have tw := h.tw endpoint θ
  unfold Pencil.pulse
  apply Sym.add
  · simpa using! ((rowSym (tw.apply .p).left).mask le_top).smul (h.wave_est θ b)
  by_cases ho : optic
  · have t := ((h.eik_est ho θ b).mul (((rowSym tw.detg.left).mask le_top).pow 2)).smul
      ((rowSym tw.ddot.left).mask le_top)
    simpa using! t
  · refine Sym.zero.congr ?_
    evt [h.dark ho θ] with hz
    filter_upwards [hz] with z hz
    simp [hz]

-- end internal

public lemma motor : Motor K x c r (row A S) := /-impl-/ {
  budget := h.budget
  period := by
    evt [h.period, h.root] with p r
    exact fun y => (p _).trans r
  slow := rowSym (h.slow A endpoint)
  met := h.met
  phi := rowSym (h.phi A endpoint)
  amp θ := rowSym (h.amp_one endpoint θ)
  pulse := h.pulse_est }

public lemma ready (ho : optic) : Trace K x c r m (S (A, 0)) := /-impl-/ {
  budget := h.budget
  period := h.motor.period.mono (fun e => e 0)
  ports := get_value ((rowSym (h.ports A endpoint)).mask le_top)
  slow := get_value (h.motor.slow.mask le_top)
  trueMet := h.met
  phi := get_value (h.motor.phi.mask le_top)
  amp θ := get_value ((h.motor.amp θ).mask le_top)
  small θ := get_value ((rowSym (h.amp A endpoint θ)).mask le_top)
  pulse θ b := get_value (h.motor.pulse θ b)
  eikQ θ b := get_value (h.eik_est ho θ b) }

end Engine
end Bake

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
