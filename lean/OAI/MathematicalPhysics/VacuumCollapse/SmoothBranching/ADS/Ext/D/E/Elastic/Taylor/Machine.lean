module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Propagation of comparison through the linear equations

Internal to the compact transaction expansion.
Here we transfer the asymptotics through:

* any momentum with constant leading covector after scaling;
* a sharper approximation on the two TT equations for the leg itself
  and the opposite debt momentum;
* the operator projecting to the kernel mod smaller order, and
  its complementary small error.

The estimates are stated as test transfers. Thus we get simultaneously
a comparison to the flat operator on each graded piece, and a
Lipschitz comparison on that piece (used to absorb small errors).

Also: virtual labels, and the synthesis and verification of
an approximate singleton solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Rack.InkTac
open ZoomCalc
open scoped Matrix
open Oven Place Family

open Place.Glass

variable [FrameTheory] {F : Family} {T : Type}

namespace Family
variable (F)

abbrev Pitch := ∀ (z : Zoom), F.Case z → SW.Vec KC

def offset : F.Signal := fun _ i => (F.scene i).offset

def dirs (j : Fin 4) : F.Drift := fun _ i _ => (F.scene i).partials j

omit [FrameTheory] in
/-- Directions without drift. -/
def flatDirs [Zoom] : Fin 4 → Pnt :=
  ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]

def lin (q : F.Signal) (y : F.Breeze) : F.Breeze :=
  fun z i => (F.scene i).lin (q z i) (y z i)

/-- Frequency-normalized linearization on the label. -/
def principal (N : ℕ) (q : F.Signal) (y : F.Breeze) : F.Breeze :=
  fun z i x => F.t N z i x ^ 2 • F.lin q y z i x

def sigma (k : F.Pitch) (y : F.Breeze) : F.Breeze :=
  fun z i x => EE.symbol plane plane (k z i) (y z i x)

def Symmetric (y : F.Breeze) :=
  F.Area fun z i x => (y z i x).IsSymm

def Sliced (y : F.Breeze) :=
  F.Area fun z i x => SW.Slice axis (y z i x)

def cut (y : F.Breeze) : F.Breeze :=
  fun z i x => SW.cut axis axis (y z i x)

theorem slice_cut [SW.Theory] (y : F.Breeze) : F.Sliced (F.cut y) :=
  Area.of_all fun _ _ _ _ => SW.Theory.slice_cut axis_axis _

def der (q : F.Signal) (j : Fin 4) (y : F.Breeze) : F.Breeze :=
  fun z i => (F.scene i).der (q z i) j (y z i)

def first (N : ℕ) (q : F.Signal) (j : Fin 4) (y : F.Breeze) : F.Breeze :=
  fun z i => (F.scene i).scaledDer ((F.scene i).t N) (q z i) (y z i) j

variable {F} {y y' : F.Breeze}

theorem Sliced.symm (h : F.Sliced y) : F.Symmetric y :=
  Area.mp h fun _ _ _ h => h.1

theorem Sliced.cut [SW.Theory] (h : F.Sliced y) : F.EqM (F.cut y) y :=
  Area.mp h fun _ _ _ h => SW.Theory.cut_slice _ h

open Filter in
theorem Area.near {P} (a : F.Area P) :
    F.Area fun z i x => ∀ᶠ y in nhdsZ x, P z i y :=
  Ev.mp a fun _ i h x hx => Eventually.mono (eventually_mem_set.mpr (disc_mem_nhdsZ (F.w i)))
    fun y hy =>
    h y ((F.sound i).wide x hx hy)

namespace EqM

theorem der (h : F.EqM y y') (q j) :
    F.EqM (F.der q j y) (F.der q j y') :=
  Area.pair h h.near fun _ _ _ h n =>
    congrArg₂ (· + ·) (difZ_congr n _) (congrArg (_ • ·) h)

theorem lin (h : F.EqM y y') (q) : F.EqM (F.lin q y) (F.lin q y') := by
  refine h.pair ((area_finite (h.der q)).and
    (area_finite fun i => area_finite fun j => (h.der q j).der q i)) ?_
  rintro z i x h ⟨d,dd⟩
  unfold Family.lin Patch.lin
  congr 1
  · exact funext d
  · exact funext fun i => funext (dd i)

theorem principal (h : F.EqM y y') (N q) :
    F.EqM (F.principal N q y) (F.principal N q y') :=
  Area.mp (h.lin q) fun _ _ _ h => congrArg (_ • ·) h

end EqM

theorem u_symm : F.Symmetric F.u :=
  F.symm.mp fun _ _ _ h => h.inv

end Family

namespace Rack

variable (R : Rack F T)

def Slow (o : F.Signal) := R.BaseV (chord o) (chord o)

def Heard (N : ℕ) (q : F.Signal) (k : F.Pitch) :=
  R.BaseV (F.normalized N q) (fun z i _ => k z i)

/-- Momentum with explicit slow part `o` and scaled fast part `p`. -/
structure Split (N : ℕ) (q : F.Signal) (k : F.Pitch)
    (o : F.Signal) (p : F.Rod) : Prop where
  slow : R.Slow o
  bar : R.BaseV p (fun z i _ => k z i)
  formula : F.Area fun z i x =>
    Patch.Split (q z i) (o z i) x (F.t N z i x) (p z i x)

variable {R}

theorem dirs (j : Fin 4) :
    R.Steering (F.dirs j) (fun _ _ _ => flatDirs j) := by
  intro k
  fin_cases j <;> fin_cases k <;>
    simp [Family.dirs, flatDirs, Patch.partials] <;>
    first | exact .zero | exact .one | simpa using! (ν (R := R)).neg

theorem slow_zero : R.Slow 0 := by
  intro j
  have e : (fun z i x => chord (F := F) 0 z i x j) = 0 := by
    funext z i x; exact KC.ofK_zero
  rw [e]; exact .zero

variable {N : ℕ} {q o : F.Signal} {k : F.Pitch} {p : F.Rod}

theorem Heard.split (h : R.Heard N q k) : R.Split N q k 0 (F.normalized N q) := by
  refine ⟨slow_zero, h, Area.of_all fun z i x _ => ⟨F.t_ne N i x, fun j => ?_⟩⟩
  change _ = _ * (KC.ofK 0) + _
  rw [KC.ofK_zero, mul_zero, zero_add]
  rfl

theorem Split.heard (s : R.Split N q k o p) (pos : 0 < N) : R.Heard N q k := by
  intro j
  exact (((t pos).act (s.slow j)).add (s.bar j)).congr
    (s.formula.mp fun _ _ _ e => (e.2 j).symm)
    (by rw [zero_mul, zero_add]; exact .refl)

namespace TestM
variable {s : Grade F T} {m : Bool}
    {f g : Bool → F.Breeze} {f' g' : F.Breeze}

theorem add (a : R.TestM s m f f') (b : R.TestM s m g g') :
    R.TestM s m (f+g) (f'+g') := fun i j => (a i j).add (b i j)

theorem sub (a : R.TestM s m f f') (b : R.TestM s m g g') :
    R.TestM s m (f-g) (f'-g') := fun i j => (a i j).sub (b i j)

theorem cut_axis (a : R.TestM s m f f') :
    R.TestM s m (fun b => F.cut (f b)) (F.cut f') :=
  a.cut axis_base axis_base

theorem right_congr (a : R.TestM s m f f') (e : F.EqM f' g') :
    R.TestM s m f g' :=
  a.congr (fun _ => .refl) e

variable [ArcTheory]

theorem slow (a : R.TestM s m f f') (h : R.Slow o) (j) :
    R.TestM s m (fun b => F.der o j (f b))
      (fun z i => δ flatDirs (o z i) j (f' z i)) :=
  (a.der (dirs j)).add (a.scale (Diff.I.act (h j)))

theorem firstSplit (a : R.TestM s m f f') (h : R.Split N q k o p)
    (pos : 0 < N) (j) :
    R.TestM s m (fun b => F.first N q j (f b))
      (fun z i => highOne (k z i) (f' z i) j) := by
  have g := ((a.slow h.slow j).scale (t pos)).add (a.scale (Diff.I.act (h.bar j)))
  refine g.congr (fun b => h.formula.mp fun z i x e =>
    ((F.scene i).first _ _ (f b z i) e j).symm) (Area.of_all fun z i x _ => ?_)
  dsimp [highOne]
  rw [zero_smul, zero_add]

theorem first (a : R.TestM s m f f') (h : R.Heard N q k)
    (pos : 0 < N) (j) :
    R.TestM s m (fun b => F.first N q j (f b))
      (fun z i => highOne (k z i) (f' z i) j) :=
  a.firstSplit h.split pos j

end TestM

variable [ArcTheory]

theorem DiffM.slow {s : Grade F T} {y y'} (a : R.DiffM s y y') (h : R.Slow o) (j) :
    R.DiffM s (F.der o j y)
      (fun z i => δ flatDirs (o z i) j (y' z i)) :=
  (a.absolute.slow h j).get

theorem Canvas.dg (a : R.Canvas) (j) : R.BaseM (F.der 0 j F.g) 0 := by
  refine (a.metric.slow slow_zero j).congr .refl (Area.of_all fun z i x _ => ?_)
  change δ _ 0 j (fun _ => plane) x = 0
  simp [δ, difZ_const]

theorem Canvas.ddg (a : R.Canvas) (j k) : R.BaseM (F.der 0 j (F.der 0 k F.g)) 0 := by
  refine ((a.dg k).slow slow_zero j).congr .refl (Area.of_all fun z i x _ => ?_)
  change δ _ 0 j (fun _ => 0) x = 0
  simp [δ, difZ_const]

end Rack

namespace Family
variable (F)

def lesser (N : ℕ) (q o : F.Signal) (p : F.Rod) (y : F.Breeze) : F.Breeze :=
  fun z i x => (F.scene i).lesser (F.t N z i x) (q z i) (o z i) (y z i) x (p z i x)

def middle (k : F.Pitch) (o : F.Signal) (y : F.Breeze) : F.Breeze :=
  fun z i x => KC.I • SW.mid plane plane 0 (k z i) 0 (y z i x)
    (fun j => δ flatDirs (o z i) j (y z i) x)

abbrev JetB := ∀ z : Zoom, F.Case z → Pnt → Fin 4 → SW.Mat KC
abbrev JetBB := ∀ z : Zoom, F.Case z → Pnt → Fin 4 → Fin 4 → SW.Mat KC

def linD (y : F.Breeze) (dy : F.JetB) (ddy : F.JetBB) : F.Breeze :=
  let r : F.Signal := 0
  fun z i x =>
    EE.linDensity (F.Λ z i x) (F.μ z i x) (F.g z i x) (F.u z i x)
      (fun j => F.der r j F.g z i x) (fun j k => F.der r j (F.der r k F.g) z i x)
      (y z i x) (dy z i x) (ddy z i x)

end Family

namespace Rack

variable {R : Rack F T} {N : ℕ} {q o : F.Signal} {p : F.Rod} {k : F.Pitch}
  [ArcTheory] [ElemTheory]

namespace TestM
variable {s : Grade F T} {m : Bool} {f : Bool → F.Breeze} {f' : F.Breeze}

theorem linD {d : Bool → F.JetB} {dd : Bool → F.JetBB}
    {d' : F.JetB} {dd' : F.JetBB}
    (a : R.TestM s m f f') (cv : R.Canvas)
    (h : ∀ j, R.TestM s m (fun b z i x => d b z i x j) (fun z i x => d' z i x j))
    (g : ∀ j k, R.TestM s m (fun b z i x => dd b z i x j k) (fun z i x => dd' z i x j k)) :
    R.TestM s m (fun b => F.linD (f b) (d b) (dd b))
      (fun z i x => EE.linDensity 0 1 plane plane 0 0 (f' z i x) (d' z i x) (dd' z i x)) := by
  unfold Family.linD
  exact a.linDensity cv.lambda cv.volume cv.metric cv.cometric cv.dg cv.ddg h g

theorem lesser (a : R.TestM s m f f') (cv : R.Canvas) (sp : R.Split N q k o p)
    (pos : 0 < N) :
    R.TestM s m (fun b => F.lesser N q o p (f b)) (F.middle k o f') := by
  have h₀ : R.TestM s m
      (fun b z i x => F.t N z i x • f b z i x) 0 :=
    (a.scale (t pos)).right_congr (Area.of_all fun _ _ _ _ => zero_smul KC _)
  have h₁ := a.firstSplit sp pos
  let d (b) : F.JetB := fun z i x j => F.first N q j (f b) z i x
  let d' : F.JetB := fun z i x j => highOne (k z i) (f' z i) j x
  let dd (b) : F.JetBB := fun z i x =>
    stepTwo (F.scene i).partials (o z i) (f b z i)
      (fun j => F.first N q j (f b) z i) x (p z i x)
  let dd' : F.JetBB := fun z i x =>
    stepTwo flatDirs (o z i) (f' z i) (highOne (k z i) (f' z i)) x (k z i)
  refine (h₀.linD (d := d) (dd := dd) (d' := d') (dd' := dd') cv h₁ ?_).right_congr ?_
  · exact fun i j =>
      ((h₁ j).slow sp.slow i).add ((a.slow sp.slow j).scale (Diff.I.act (sp.bar i)))
  · exact a.right.regular.warm.at.mp fun _ _ _ h => lesser_flat _ _ _ h

omit [ElemTheory] in
theorem split (a : R.TestM s m f f') (sp : R.Split N q k o p)
    (pos : 0 < N) (b) (hy : F.Symmetric (f b)) :
    F.Area (fun z i x =>
      F.t N z i x • F.lin q (f b) z i x =
        F.lesser N q o p (f b) z i x +
          (F.t N z i x)⁻¹ • F.μ z i x •
            EE.symbol (F.g z i x) (F.u z i x) (p z i x) (f b z i x)) := by
  have warm := area_finite fun j => ((a.firstSplit sp pos j).warm b).at
  exact (sp.formula.and warm).pair (Area.and F.u_symm hy)
    fun _ i _ hw gs => (F.scene i).split _ _ _ hw.1 hw.2 gs.1 gs.2

theorem principal (a : R.TestM s m f f') (cv : R.Canvas) (h : R.Heard N q k)
    (pos : 0 < N) (hy : ∀ b, F.Symmetric (f b)) :
    R.TestM s m (fun b => F.principal N q (f b)) (F.sigma k f') := by
  refine (((a.lesser cv h.split pos).scale (t pos)).add
    ((a.symbol cv.metric cv.cometric h).scale cv.volume)).congr ?_ ?_
  · refine fun b => (a.split h.split pos b (hy b)).mp fun z i x e => ?_
    dsimp [Family.principal]
    rw [sq, mul_smul, e, smul_add, smul_inv_smul₀ (F.t_ne N i x)]
  · refine Area.of_all fun _ _ _ _ => ?_
    simp [Family.flat, Family.sigma]

theorem slow_lin (a : R.TestM s m f f') (cv : R.Canvas) (h : R.Slow q) :
    R.TestM s m (fun b => F.lin q (f b))
      (fun z i x => EE.linDensity 0 1 plane plane 0 0 0 0
        (fun j k => δ flatDirs (q z i) j (δ flatDirs (q z i) k (f' z i)) x)) :=
  (a.linD
    (d := fun b z i x j => F.der q j (f b) z i x)
    (dd := fun b z i x j k => F.der q j (F.der q k (f b)) z i x)
    (d' := fun z i x j => δ flatDirs (q z i) j (f' z i) x)
    (dd' := fun z i x j k => δ flatDirs (q z i) j (δ flatDirs (q z i) k (f' z i)) x)
    cv (a.slow h) (fun j k => (a.slow h k).slow h j)).right_congr
    (Area.of_all fun _ _ _ _ => lin_flat ..)

end TestM

theorem DiffM.principal {s : Grade F T} {f f'} (a : R.DiffM s f f')
    (cv : R.Canvas) (h : R.Heard N q k) (pos : 0 < N) (hy : F.Symmetric f) :
    R.DiffM s (F.principal N q f) (F.sigma k f') :=
  (a.absolute.principal cv h pos (fun _ => hy)).get

end Rack

/-! ## Probe operators

Index the forward and backward fast pitches by `false` and `true`, respectively.
-/

omit [FrameTheory] in
section
variable [Zoom]

def sign (back : Bool) : KC := cond back (-1) 1

theorem sign_sq (back : Bool) : sign back ^ 2 = 1 := by
  cases back <;> simp [sign]

def Rail.weighted (l : Rail) (back : Bool) := sign back * l.W

def Rail.pitch (l : Rail) (back : Bool) := l.weighted back • l.P

theorem Rail.weighted_sq (l : Rail) (back : Bool) :
    l.weighted back ^ 2 = l.W ^ 2 := by rw [weighted, mul_pow, sign_sq, one_mul]

end

variable {N : ℕ}

namespace Route
variable (l : Route F N)

def pitch (back : Bool) : F.Pitch := fun z i => (l.rail z i).pitch back

def barSign (back : Bool) : F.Rod := fun z i x => sign back • l.bar z i x

def opp : F.Signal := F.offset - l.p

def write (a : F.Spin) : F.Breeze :=
  fun z i x => SW.writeTT (l.h z i x) (a z i x)

def writeFlat (a : F.Spin) : F.Breeze :=
  fun z i x => (l.rail z i).write (a z i x)

def lab (y : F.Breeze) : F.Spin :=
  fun z i => (F.scene i).lab (l.p z i) (y z i)

def labFlat (y : F.Breeze) : F.Spin :=
  fun z i x => (l.rail z i).lab (y z i x)

def solve (f : F.Breeze) : F.Breeze :=
  fun z i x => (l.w z i x)⁻¹ ^ 2 • (l.bench z i x).rest (f z i x)

def solveFlat (f : F.Breeze) : F.Breeze :=
  fun z i x => (l.rail z i).solve (f z i x)

def probe (f : F.Breeze) : F.Spin :=
  fun z i => (F.scene i).test (l.p z i) (f z i)

def probeFlat (f : F.Breeze) : F.Spin :=
  fun z i x j => EE.pair (l.H z i x j) (f z i x)

/-- Open TT response (from a linear correction). One less factor
of frequency to get the transport. -/
def response (q : F.Signal) (y : F.Breeze) : F.Spin :=
  fun z i x => F.t N z i x • l.probe (F.lin q y) z i x

/-- Recovered TT part, up to smaller order. -/
def recover (q : F.Signal) (y : F.Breeze) : F.Breeze :=
  F.cut y - l.solve (F.principal N q (F.cut y))

/-- Recovery error. -/
def shift (q : F.Signal) (y : F.Breeze) : F.Breeze :=
  l.recover q y - l.write (l.lab (F.cut y))

end Route

namespace Rack
variable {R : Rack F T} {l : Route F N}

abbrev HeardLeg (R : Rack F T) (l : Route F N) (back : Bool) (q : F.Signal) :=
  R.Heard N q (l.pitch back)

abbrev PureTone (R : Rack F T) (l : Route F N) (back : Bool) (q o : F.Signal) :=
  R.Split N q (l.pitch back) o (l.barSign back)

theorem Mounted.tune (a : R.Mounted l) (back : Bool) :
    R.BaseV (l.barSign back) (fun z i _ => l.pitch back z i) := by
  simp only [Route.pitch, Rail.pitch, Rail.weighted, mul_smul]
  intro j
  exact (show R.Base (fun _ _ _ => sign back) (fun _ _ _ => sign back) from
    by cases back; exact .one; exact .neg .one).act (a.bar j)

theorem Mounted.forward (a : R.Mounted l) :
    R.PureTone l false l.p 0 := by
  refine ⟨slow_zero, a.tune _, Area.of_all fun z i x _ => ⟨F.t_ne N i x, fun j => ?_⟩⟩
  change _ = _ * (KC.ofK 0) + 1 * _
  rw [KC.ofK_zero, mul_zero, zero_add, one_mul]
  rfl

theorem Mounted.backward (a : R.Mounted l) (h : R.Slow F.offset) :
    R.PureTone l true l.opp F.offset := by
  refine ⟨h, a.tune _, Area.of_all fun z i x _ => ⟨F.t_ne N i x, fun j => ?_⟩⟩
  change _ * KC.ofK (_ - _) = _ + (-1) * _
  rw [KC.ofK_sub, mul_sub, neg_one_mul]
  exact sub_eq_add_neg _ _

theorem PureTone.heard {back q o} (h : R.PureTone l back q o) :
    R.HeardLeg l back q :=
  Split.heard h l.pos

theorem Mounted.heard (a : R.Mounted l) :
    R.HeardLeg l false l.p :=
  a.forward.heard

variable {s : Grade F T} {m : Bool} [ArcTheory] [ElemTheory]

theorem TestV.write {f : Bool → F.Spin} {f'}
    (hf : R.TestV s m f f') (a : R.Mounted l) :
    R.TestM s m (fun b => l.write (f b)) (l.writeFlat f') :=
  hf.writeTT a.h

namespace TestM
variable {f : Bool → F.Breeze} {f' : F.Breeze}

theorem probe (hf : R.TestM s m f f') (a : R.Mounted l) :
    R.TestV s m (fun b => l.probe (f b)) (l.probeFlat f') := by
  change R.TestV _ _ (fun b z i x j => EE.pair (l.h z i x j) (f b z i x)) _
  ink [hf, a.h]

theorem lab (hf : R.TestM s m f f') (a : R.Mounted l) :
    R.TestV s m (fun b => l.lab (f b)) (l.labFlat f') := by
  change R.TestV _ _ (fun b z i x => SW.readTT (l.u z i x) (l.h z i x) (f b z i x)) _
  ink [hf, a.u, a.h]

omit [ElemTheory] in
theorem solve (hf : R.TestM s m f f') (a : R.Mounted l) :
    R.TestM s m (fun b => l.solve (f b)) (l.solveFlat f') :=
  (hf.complement a.g a.q axis_base).scale (a.iw.pow 2).same

variable [SW.Theory]

/-- Recovery operator transfers to flat TT projection. -/
theorem recover (hf : R.TestM s m f f') (a : R.Mounted l)
    {back q} (h : R.HeardLeg l back q) :
    R.TestM s m (fun b => l.recover q (f b))
      (l.writeFlat (l.labFlat (F.cut f'))) := by
  refine (hf.cut_axis.sub
    ((hf.cut_axis.principal a.toCanvas h l.pos (fun _ => (F.slice_cut _).symm)).solve a)).right_congr ?_
  exact Area.mp (F.slice_cut f') fun z i x sl =>
    (l.rail z i).solve_symbol (l.w_ne i x) ((l.rail z i).weighted_sq back) sl

end TestM

theorem Mounted.tiny_shift [SW.Theory] (a : R.Mounted l) {back q}
    (h : R.HeardLeg l back q) : R.TinyM (l.shift q) := by
  intro s m f f' hf
  unfold Route.shift
  simpa only [sub_self] using!
    (hf.recover a h).sub ((hf.cut_axis.lab a).write a)

theorem DiffV.write {f f' : F.Spin} (h : R.DiffV s f f') (a : R.Mounted l) :
    R.DiffM s (l.write f) (l.writeFlat f') :=
  (h.absolute.write a).get

omit [ElemTheory] in
theorem DiffM.solve {f f'} (h : R.DiffM s f f') (a : R.Mounted l) :
    R.DiffM s (l.solve f) (l.solveFlat f') :=
  (h.absolute.solve a).get

theorem DiffM.probe {f f'} (h : R.DiffM s f f') (a : R.Mounted l) :
    R.DiffV s (l.probe f) (l.probeFlat f') :=
  (h.absolute.probe a).get

theorem DiffM.lab {f f'} (h : R.DiffM s f f') (a : R.Mounted l) :
    R.DiffV s (l.lab f) (l.labFlat f') :=
  (h.absolute.lab a).get

end Rack

namespace Route
variable (l : Route F N)

/-- The factor which suppresses the singular symbol term on TT testing. -/
def factor : F.Gas :=
  fun z i x => (F.t N z i x)⁻¹ * SW.sq (F.u z i x) (l.bar z i x)

def residual (y : F.Breeze) : F.Spin :=
  fun z i x j => l.factor z i x * F.μ z i x *
    EE.pair (EE.raise (F.u z i x) (l.h z i x j)) (y z i x)

/-- Flat TT transport. -/
def advance (back : Bool) (o : F.Signal) (b : F.Spin) : F.Spin :=
  fun z i x j =>
    -4 * KC.I * (l.rail z i).weighted back *
      ((l.rail z i).Kvec ⬝ᵥ (fun a => δ flatDirs (o z i) a (b z i) x j))

end Route

namespace Rack
variable {R : Rack F T} {l : Route F N} {s : Grade F T} {m : Bool}

theorem TestV.add {f g : Bool → F.Spin} {f' g'}
    (a : R.TestV s m f f') (b : R.TestV s m g g') :
    R.TestV s m (f+g) (f'+g') :=
  fun j => (a j).add (b j)

namespace TestM
variable {f : Bool → F.Breeze} {f' : F.Breeze} [ArcTheory] [ElemTheory]

theorem residual (h : R.TestM s m f f') (a : R.Mounted l) :
    R.TestV s m (fun b => l.residual (f b)) 0 := by
  have b : R.TestV s m (fun b => l.residual (f b))
      (fun z i x j => 0 * 1 * EE.pair (EE.raise (F.flat z i x) (l.H z i x j)) (f' z i x)) := by
    ink [h, a.scaled, a.cometric, a.volume, a.h]
  simpa only [zero_mul] using! b

variable [SW.Theory]

/-- TT-response comparison to the subprincipal operator. -/
theorem response (h : R.TestM s m f f') (a : R.Mounted l)
    {back q o} (p : R.PureTone l back q o) (hy : ∀ b, F.Symmetric (f b)) :
    R.TestV s m (fun b => l.response q (f b))
      (l.probeFlat (F.middle (l.pitch back) o f')) := by
  have t := ((h.lesser a.toCanvas p l.pos).probe a).add (h.residual a)
  rw [add_zero] at t
  refine t.congr (fun b => ?_) .refl
  refine (h.split p l.pos b (hy b)).pair
    ((F.symm.and a.inverse).and (Area.and (hy b) l.tt)) ?_
  rintro z i x e ⟨⟨sg,inv⟩,sy,tt⟩
  funext j
  let probe := l.h z i x j
  change EE.pair probe _ + l.factor z i x * _ * EE.pair _ _ =
    _ * EE.pair probe (F.lin q (f b) z i x)
  rw [← EE.pair_smul probe, e, EE.pair_add, EE.pair_smul, EE.pair_smul,
    Route.barSign, pair_symbol sg inv (tt_scale (tt j) _) sy, sq_scale, sign_sq, one_mul,
    Route.factor]
  ring

/-- If the leading field is TT, the flat transport reads off the
response explicitly. -/
theorem advance {b : F.Spin} (h : R.TestM s m f (l.writeFlat b)) (a : R.Mounted l)
    {back q o} (p : R.PureTone l back q o) (hy : ∀ c, F.Symmetric (f c))
    (hb : F.WarmV b) :
    R.TestV s m (fun c => l.response q (f c)) (l.advance back o b) := by
  refine (h.response a p hy).congr (fun _ => .refl) ?_
  refine hb.at.mp fun z i x u => ?_
  let r := l.rail z i
  let db := fun j => δ flatDirs (o z i) j (b z i) x
  have e : (fun j => δ flatDirs (o z i) j (l.writeFlat b z i) x) =
      (fun j => r.write (db j)) := funext fun j => r.δ_write _ _ j u
  funext j
  change EE.pair (r.H j)
      (KC.I • SW.mid plane plane 0 (r.weighted back • r.P) 0 (r.write (b z i x)) _) =
    -4 * KC.I * r.weighted back * (r.Kvec ⬝ᵥ (fun i => db i j))
  rw [e, EE.pair_smul, Rail.mid_read]
  ring

end TestM
end Rack

/-! ## The four-equation recovery identity -/

namespace Family
variable (F)

def Controlled (y : F.Breeze) :=
  F.Ev fun z i => (F.scene i).Control (F.w i) (y z i)

variable {F} {y : F.Breeze}

theorem Controlled.sliced (h : F.Controlled y) : F.Sliced y :=
  Ev.mp h fun _ _ h => h.slice

theorem Controlled.regular (h : F.Controlled y) : F.RegularM y :=
  of_control h

end Family

namespace Route
variable (l : Route F N)

/-- No complementary source. -/
structure Free (q : F.Signal) (y : F.Breeze) : Prop where
  controlled : F.Controlled y
  four : F.Ev fun z i =>
    (F.scene i).Four (l.p z i) (F.lin q y z i)

variable {l} {q : F.Signal} {y : F.Breeze}

namespace Free

theorem solves (h : l.Free q y) :
    F.EqM (l.solve (F.principal N q y)) 0 := by
  refine Ev.mp h.four fun z i h x hx => ?_
  change _ • SW.complement _ _ _ (_ • F.lin q y z i x) = 0
  have e : SW.complement _ _ _ _ = 0 := h x hx
  rw [(SW.lin_complement ..).map_smul, bench, e, smul_zero, smul_zero]

variable [SW.Theory]

theorem recover (h : l.Free q y) : F.EqM (l.recover q y) y := by
  have c := h.controlled.sliced.cut
  refine c.pair ((c.principal N q).and h.solves) ?_
  rintro z i x k ⟨d,e⟩
  dsimp [Route.recover, Route.solve] at e ⊢
  rw [k, d, e, sub_zero]

theorem eqn (h : l.Free q y) :
    F.EqM y (l.write (l.lab y) + l.shift q y) := by
  refine h.recover.pair h.controlled.sliced.cut (fun z i x d e => ?_)
  dsimp [shift, write, lab, Patch.lab]
  rw [d, e, add_sub_cancel]

theorem field [ArcTheory] [ElemTheory] (h : l.Free q y)
    {R : Rack F T} (a : R.Mounted l) {back} (g : R.HeardLeg l back q)
    {I : Set T} {b} (f : R.DiffV (.mask I 0) (l.lab y) b) :
    R.DiffM (.mask I 0) y (l.writeFlat b) :=
  (a.tiny_shift g).response h.controlled.regular (f.write a) h.eqn

theorem response [ArcTheory] [ElemTheory] (h : l.Free q y)
    {R : Rack F T} (a : R.Mounted l) {back o} (p : R.PureTone l back q o)
    {I : Set T} {b} (f : R.DiffV (.mask I 0) (l.lab y) b) :
    R.DiffV (.mask I 0) (l.response q y) (l.advance back o b) :=
  ((h.field a p.heard f).absolute.advance a p
    (fun _ => h.controlled.sliced.symm) f.right.warm).get

end Free
end Route

/-! ## Interaction sources

Here `f` stands for the frequency-normalized source. We do not need
to know which density interaction produced it for these estimates.
-/

namespace Family

def sumSource (F : Family) (N : ℕ) (q : F.Signal) (y f : F.Breeze) :=
  F.principal N q y + f

end Family

namespace Route
variable (l : Route F N)

/-- Missing moment solution, with source. -/
structure Missing (q : F.Signal) (y f : F.Breeze) : Prop where
  controlled : F.Controlled y
  zero : F.EqV (l.lab y) 0
  solves : F.EqM (l.solve (F.sumSource N q y f)) 0

variable {l} {q : F.Signal} {y f : F.Breeze}

namespace Missing
variable [SW.Theory]

theorem eqn (h : l.Missing q y f) : F.EqM y (-l.solve f + l.shift q y) := by
  have c := h.controlled.sliced.cut
  refine (c.and (c.principal N q)).pair (h.zero.and h.solves) ?_
  rintro z i x ⟨d,e⟩ ⟨u,v⟩
  dsimp [shift, recover, write, lab, Patch.lab, solve, sumSource, Bench.rest] at u v ⊢
  rw [d, e, u, (SW.lin_writeTT _).map_zero, sub_zero]
  rw [(SW.lin_complement ..).map_add, smul_add] at v
  rw [← eq_neg_of_add_eq_zero_left v, add_sub_cancel]

variable [ArcTheory] [ElemTheory] {R : Rack F T} {I : Set T} {back : Bool}

theorem field (h : l.Missing q y f) (a : R.Mounted l)
    (g : R.HeardLeg l back q)
    {f'} (d : R.DiffM (.mask I 0) f f') :
    R.DiffM (.mask I 0) y (-l.solveFlat f') :=
  (a.tiny_shift g).response h.controlled.regular (fun i j => (d.solve a i j).neg) h.eqn

theorem output (h : l.Missing q y f) (a : R.Mounted l)
    (g : R.HeardLeg l back q)
    {f'} (d : R.DiffM (.mask I 0) f f') :
    R.DiffV (.mask I 0) (l.probe (F.sumSource N q y f)) (l.probeFlat f') := by
  -- Use Good y without identifying its leading term: the principal
  -- symbol from it drops out of the leading response tested in TT.
  have v := h.controlled.sliced.symm
  have u := (h.field a g d).left.same.principal a.toCanvas g l.pos v
  refine ((u.absolute.add d.absolute).get.probe a).congr .refl ?_
  refine Area.mp v fun z i x hv => ?_
  funext j
  dsimp [probeFlat, Route.H, sigma, Route.pitch, Rail.pitch]
  rw [EE.pair_add, Rail.probe_symbol _ _ hv, zero_add]

end Missing
end Route

/-! ## Virtual momenta

Without a kernel, we recover by the *flat* virtual inverse as principal
preconditioner. This allows us to use just the two denominator knobs
from plane kinematics.
-/

omit [FrameTheory] in
section
variable [Zoom] (k : SW.Vec KC)

def virtualAxis := (k 0)⁻¹ • (axis : SW.Vec KC)
def virtual := SW.virtual plane k (virtualAxis k) (SW.sq plane k)⁻¹

structure Gap : Prop where
  long : k 0 ≠ 0
  square : SW.sq plane k ≠ 0

variable {k}

theorem Gap.setup (a : Gap k) :
    SW.Setup plane plane k (virtualAxis k) :=
  ⟨plane_symm, plane_mul, by rw [virtualAxis, dotProduct_smul]; simp [axis, a.long]⟩

variable [SW.Theory]

theorem Gap.inverse (a : Gap k) {y} (h : SW.Slice axis y) :
    virtual k (EE.symbol plane plane k y) = y := by
  rw [virtual, SW.Theory.virtual_symbol a.setup (inv_mul_cancel₀ a.square) h.1]
  exact SW.Theory.cut_slice k (slice_scale h _)

theorem Gap.eqn (a : Gap k) {loss f : SW.Mat KC}
    (h : SW.test axis axis (loss + f) = 0) :
    virtual k loss = -virtual k f := by
  rw [virtual, ← add_eq_zero_iff_eq_neg, ← (SW.lin_virtual ..).map_add]
  exact kills_virtual (mul_inv_cancel₀ a.long) a.setup h _

end

namespace Family
variable (F)

def off (k : F.Pitch) (y : F.Breeze) : F.Breeze :=
  fun z i x => virtual (k z i) (y z i x)

def tail (N : ℕ) (q : F.Signal) (k : F.Pitch) (y : F.Breeze) :=
  F.cut y - F.off k (F.principal N q (F.cut y))

structure Forced (N : ℕ) (q : F.Signal) (y f : F.Breeze) : Prop where
  controlled : F.Controlled y
  solves : F.Area fun z i x => SW.test axis axis (F.sumSource N q y f z i x) = 0

end Family

namespace Rack

structure Virtual (R : Rack F T) (N : ℕ) (q : F.Signal) (k : F.Pitch) : Prop where
  pos : 0 < N
  cv : R.Canvas
  heard : R.Heard N q k
  gap (z : Zoom) (i) : Gap (k z i)
  long : R.Shade fun z i _ => (k z i 0)⁻¹
  square : R.Shade fun z i _ => (SW.sq plane (k z i))⁻¹

namespace Virtual
variable {R : Rack F T} {q : F.Signal} {k : F.Pitch}

theorem off (a : R.Virtual N q k)
    {s m f f'} (h : R.TestM s m f f') :
    R.TestM s m (fun b => F.off k (f b)) (F.off k f') :=
  h.virtual flat (a.heard.right.same)
    (fun j => a.long.same.act (axis_base j)) a.square.same

variable [ArcTheory] [ElemTheory] [SW.Theory]

theorem tiny (a : R.Virtual N q k) : R.TinyM (F.tail N q k) := by
  intro s m y y' h
  have d := a.off (h.cut_axis.principal a.cv a.heard a.pos (fun _ => (F.slice_cut _).symm))
  refine (h.cut_axis.sub d).right_congr ?_
  exact Area.mp (F.slice_cut y') fun z i _ hy =>
    sub_eq_zero.mpr ((a.gap z i).inverse hy).symm

theorem field (a : R.Virtual N q k)
    {y f f' I} (w : F.Forced N q y f)
    (h : R.DiffM (.mask I 0) f f') :
    R.DiffM (.mask I 0) y (-F.off k f') := by
  have d : R.DiffM _ (-F.off k f) (-F.off k f') :=
    fun i j => ((a.off h.absolute).get i j).neg
  refine a.tiny.response w.controlled.regular d ?_
  have c := w.controlled.sliced.cut
  refine (c.and (c.principal N q)).pair w.solves ?_
  rintro z i x ⟨e,g⟩ s
  dsimp [sumSource] at s
  dsimp [Family.tail, Family.off]
  rw [e, g, (a.gap z i).eqn s, add_sub_cancel]

end Virtual
end Rack

end

/-!
# The singleton transport step

Internal to the compact transaction expansion.

We use a straight auxiliary flow preserving the intercepts; its direction
is the leading (negative) ray, with the drift. We rewrite the six equations as:

* an algebraic recovery up to a small differential operator;
* transport along the auxiliary flow up to a small differential operator.

This is for comparison only, not asserting a method of solving the exact
equations. The key facts:

* Both error operators improve the filtration *on every grade*.
* Transport can be integrated within the stencil module (abstracted here).
* If the lab prescription is taken from this construction, the approximation
  applies to actual singleton solutions, by price improvement.

As before, improvement includes the corresponding Lipschitz statement.

-/

open ZoomCalc
open scoped Matrix
open Oven Place Family

/-! ## Transport operator -/

namespace Rail
variable [Zoom] (l : Rail)

def path := (![l.z, l.x, 1] : Pnt)

theorem ray_eq (s : Scene) : l.ray s = l.path - Pi.single 0 (s.ν * l.cost) := by
  ext j; fin_cases j <;> simp [ray, tilt, path]

def coeff := (-KC.I * (4:KC)⁻¹) * l.W⁻¹

theorem flux [ArcTheory] {b : Probe} {x} (h : HolAt b x) (j) :
    l.Kvec ⬝ᵥ (fun a => δ flatDirs 0 a b x j) = -difZ b x l.path j := by
  have e : l.path = l.z • flatDirs 1 + l.x • flatDirs 2 + flatDirs 3 := by
    ext i; fin_cases i <;> simp [path, flatDirs]
  rw [e, h.difZ_dir_add, h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul]
  simp [δ, Kvec, Z, X, flatDirs, dotProduct, Fin.sum_univ_four, KC.smul_def]
  abel

theorem coeff_mul (hw : l.W ≠ 0) :
    l.coeff * (4 * KC.I * l.weighted false) = 1 := by
  simp only [weighted, sign, Bool.cond_false, one_mul, coeff]
  linear_combination - (KC.I * KC.I) * (inv_mul_cancel₀ hw) - KC.I_mul_I

end Rail

variable [FrameTheory] {F : Family} {T : Type} {N : ℕ}

namespace Route
variable (l : Route F N)

def ray : F.Drift := fun z i _ => (l.rail z i).ray (F.scene i)
def path : F.Drift := fun z i _ => (l.rail z i).path

/-- Transport derivative. -/
def move (b : F.Spin) : F.Spin :=
  fun z i x => difZ (b z i) x (l.ray z i x)

def plain (b : F.Spin) : F.Spin :=
  fun z i x => difZ (b z i) x (l.path z i x)

/-- The second small error operator.

For better mapping properties we pass the response through `recover`;
this doesn't change its value on free solutions. -/
def slip (y : F.Breeze) : F.Spin :=
  fun z i x => l.move (l.lab (F.cut y)) z i x -
    (l.rail z i).coeff • l.response l.p (l.recover l.p y) z i x

theorem flow [ArcTheory] {b} (h : F.WarmV b) :
    F.EqV (fun z i x => (l.rail z i).coeff • l.advance false (fun _ _ => 0) b z i x) (l.plain b) := by
  refine h.at.mp fun z i x hx => ?_
  ext j : 1
  dsimp [advance, plain, path]
  rw [Rail.flux _ hx, neg_mul, neg_mul, neg_mul_neg, ← mul_assoc,
    Rail.coeff_mul _ (l.w_ne i x), one_mul]

theorem slice_recover [SW.Theory] (q : F.Signal) (y : F.Breeze) :
    F.Sliced (l.recover q y) :=
  l.setup.pair (F.slice_cut y) fun _ _ _ h sy =>
    sy.sub ((SW.Theory.slice_complement h.rules.gauge _ _).smul _)

end Route

namespace Rack
variable {R : Rack F T} {s : Grade F T} {m : Bool} {l : Route F N}

theorem Mounted.steer (a : R.Mounted l) : R.Steering l.ray l.path := by
  intro j; fin_cases j
  · simp [Route.ray, Route.path, Rail.ray, Rail.tilt, Rail.path]
    simpa only [zero_mul, sub_zero] using!
      a.z.shade.same.sub (ν.act a.cost.shade.same)
  · exact a.X.same
  · simp [Route.ray, Route.path, Rail.ray, Rail.path]
    exact .one

theorem Mounted.coeff (a : R.Mounted l) :
    R.Shade fun z i _ => (l.rail z i).coeff := by
  refine ((Shade.cplx (-Complex.I * 4⁻¹)).mul a.iw).congr (Area.of_all fun z i x _ => ?_)
  have e : KC.complex Complex.I = KC.I := by ext <;> simp
  simp [Family.cplx, Rail.coeff, Route.w, e, map_ofNat]

theorem TestV.move [ArcTheory] {f f'} (h : R.TestV s m f f')
    (a : R.Mounted l) :
    R.TestV s m (fun b => l.move (f b)) (l.plain f') :=
  h.der a.steer

theorem Mounted.tiny_slip [ArcTheory] [ElemTheory] [SW.Theory] (a : R.Mounted l) :
    R.TinyS l.slip := by
  intro s m f f' hf
  have lab := hf.cut_axis.lab a
  let b := l.labFlat (F.cut f')
  have w : F.WarmV b := lab.right.warm
  have t := (hf.recover a a.heard).advance a a.forward
    (fun _ => (l.slice_recover ..).symm) w
  have v : R.TestV s m
      (fun c z i x => (l.rail z i).coeff • l.response l.p (l.recover l.p (f c)) z i x)
      (l.plain b) := by
    refine TestV.congr ?_ (fun _ => .refl) (l.flow w)
    exact fun j => Test.act a.coeff.same (t j)
  intro j
  simpa only [b, sub_self] using! ((lab.move a) j).sub (v j)

end Rack

/-! ## Primary equations -/

namespace Route

def Primary (l : Route F N) (y : F.Breeze) :=
  F.Ev fun z i => (F.scene i).Primary (F.w i) (l.p z i) (y z i)

variable {l : Route F N} {y : F.Breeze} [SW.Theory]

theorem Primary.free (h : l.Primary y) : l.Free l.p y where
  controlled := Ev.mp h fun _ _ h => h.toControl
  four :=
    Ev.pair h l.setup fun _ _ h st x hx =>
      kills_complement (st x hx).rules (st x hx).null (h.solves x hx)

theorem Primary.response (h : l.Primary y) :
    F.EqV (l.response l.p y) 0 := by
  refine Ev.pair h l.setup fun z i h st x hx => ?_
  ext j : 1
  exact mul_eq_zero_of_right _ (kills (h.solves x hx) ((st x hx).frame.tt j).slice)

theorem Primary.move (h : l.Primary y) :
    F.EqV (l.move (l.lab y)) (l.slip y) := by
  have lab : F.EqV (l.lab (F.cut y)) (l.lab y) :=
    h.free.controlled.sliced.cut.mp fun _ _ _ e => congrArg (Bench.read _) e
  have mv : F.EqV (l.move (l.lab (F.cut y))) (l.move (l.lab y)) :=
    lab.near.mp fun _ _ _ e => difZ_congr e _
  have r : F.EqV (l.response l.p (l.recover l.p y)) (l.response l.p y) := by
    refine (h.free.recover.lin l.p).mp fun z i x e => ?_
    simp only [Route.response, probe, Patch.test, e]
  refine mv.pair (r.trans h.response) fun z i x m e => ?_
  rw [slip, m, e]
  simp

end Route

/-! ## Synthesis -/

namespace Family
variable (F)

def ErrM (q : F.Fee) (y : F.Breeze) :=
  ∀ j k, F.Err q (fun z i x => y z i x j k)

def ErrV (q : F.Fee) (y : F.Spin) :=
  ∀ j, F.Err q (fun z i x => y z i x j)

end Family

namespace Route

/-- Synthetic solution at the requested cap (residuals in both
equations). -/
structure Ghost (l : Route F N) (cut : ℕ) (y : F.Breeze) (b : F.Spin) : Prop where
  size : F.ErrM 0 y
  warm : F.WarmV b
  recovery : F.ErrM (F.digits cut) (l.write b + l.shift l.p y - y)
  motion : F.ErrV (F.digits cut) (l.slip y - l.move b)

def drift (l : Route F N) (f : F.Gas) : F.Gas :=
  fun z i x => difZ (f z i) x (l.ray z i x)

variable (l : Route F N)

theorem write_sub (f g) : l.write (f-g) = l.write f - l.write g := by
  funext z i x
  exact (SW.lin_writeTT (l.h z i x)).map_sub _ _

variable [ArcTheory]

theorem move_sub {f g} (a : F.WarmV f) (b : F.WarmV g) :
    F.EqV (l.move (f-g)) (l.move f - l.move g) :=
  a.at.pair b.at fun _ _ _ h k => h.difZ_sub k _

theorem move_slot {f} (a : F.WarmV f) (j) :
    F.Agree (l.drift (fun z i x => f z i x j))
      (fun z i x => l.move f z i x j) :=
  a.at.mp fun _ _ _ h => h.difZ_apply _ _
end Route

namespace Rack
variable {R : Rack F T} {s : Grade F T} {l : Route F N} {I : Set T}

/-- Primitive on ink in the singleton module. -/
def Primitive (R : Rack F T) (l : Route F N) (I : Set T) :=
  ∀ f, R.ink I f → ∃ g, R.ink I g ∧ F.Agree f (l.drift g)

/-- Exact ink at valuation step `n`. -/
def Exact (R : Rack F T) (I : Set T) (n : ℕ) (f : F.Gas) :=
  ∃ u, R.ink I u ∧ f = F.tau^n * u

namespace Exact
variable {n : ℕ} {f g : F.Gas}

theorem good (h : R.Exact I n f) : R.Good (.mask I n) f := by
  obtain ⟨u,i,rfl⟩ := h
  exact ⟨u,i, by rw [sub_self]; exact .zero⟩

theorem zero : R.Exact I n 0 := ⟨0, R.zero, (mul_zero _).symm⟩

theorem sub (h : R.Exact I n f) (k : R.Exact I n g) :
    R.Exact I n (f-g) := by
  obtain ⟨u,i,rfl⟩ := h; obtain ⟨v,j,rfl⟩ := k
  exact ⟨u-v, by rw [sub_eq_add_neg]; exact R.add i (R.neg j), (mul_sub ..).symm⟩

theorem one (h : R.Exact I (n+1) f) : R.Exact I 1 f := by
  obtain ⟨u,i,rfl⟩ := h
  exact ⟨_, (Shade.tau.pow n).act i, by rw [pow_succ', pow_one, mul_assoc]⟩

end Exact

theorem good_zeroM : R.GoodM s 0 := fun _ _ => .zero
theorem good_zeroV : R.GoodV s (0 : F.Spin) := fun _ => .zero

theorem good_negV {f : F.Spin} (h : R.GoodV s f) :
    R.GoodV s (-f) := fun j => (h j).neg

def ExactV (R : Rack F T) (I : Set T) (n : ℕ) (f : F.Spin) :=
  ∀ j, R.Exact I n (fun z i x => f z i x j)

theorem ExactV.good {n f} (h : R.ExactV I n f) :
    R.GoodV (.mask I n) f := fun j => (h j).good

variable [ArcTheory]

theorem Primitive.step {n} (p : R.Primitive l I)
    {f} (h : R.Good (.mask I n) f) :
    ∃ g, R.Exact I n g ∧ R.Good (.mask I (n+1)) (f - l.drift g) := by
  obtain ⟨u,i,e⟩ := h
  obtain ⟨v,j,w⟩ := p u i
  refine ⟨F.tau^n * v, ⟨_,j,rfl⟩, .of_cap (e.congr ?_)⟩
  refine w.pair (R.cost j).warm.at fun z i x d hw => ?_
  let c := F.tau z i x ^ n
  change _ - c * u z i x = _ - difZ (fun x => c * v z i x) x _
  rw [d]
  rw [(HolAt.const c).difZ_mul hw, difZ_const, zero_mul, zero_add]
  rfl

theorem Primitive.liftStep {n} (p : R.Primitive l I)
    {f : F.Spin} (h : R.GoodV (.mask I n) f) :
    ∃ g, R.ExactV I n g ∧ R.GoodV (.mask I (n+1)) (f - l.move g) := by
  choose u i v using fun j => p.step (h j)
  let g : F.Spin := fun z k x j => u j z k x
  have a : R.ExactV I n g := i
  refine ⟨g,a,fun j => (v j).congr ?_⟩
  exact (l.move_slot a.good.warm j).mp fun z i x => congrArg (f z i x j - ·)

variable [ElemTheory]

theorem GoodV.write {f : F.Spin} (h : R.GoodV s f) (a : R.Mounted l) :
    R.GoodM s (l.write f) := (h.same.write a).left

variable [SW.Theory]

/-- Synthesize a ghost. The lab amplitude differs from its leading term
by an ink tail; this is the piece we will use for the trace. -/
theorem Mounted.synthesize (a : R.Mounted l) (p : R.Primitive l I)
    {f : F.Spin} (hf : R.GoodV (.mask I 0) f) (hf0 : F.EqV (l.move f) 0) :
    ∃ y b, R.ExactV I 1 (b-f) ∧ l.Ghost R.cut y b := by
  let G n := Grade.mask (F := F) I n
  suffices aux : ∀ n, ∃ y b,
      R.ExactV I 1 (b-f) ∧ R.GoodM (G 0) y ∧ R.GoodV (G 0) b ∧
      R.GoodM (G n) (l.write b + l.shift l.p y - y) ∧
      R.GoodV (G (n+1)) (l.slip y - l.move b) by
    obtain ⟨y,b,e,r,s,t,u⟩ := aux R.cut
    exact ⟨y,b,e, fun j k => (r j k).cost, s.warm,
      fun j k => (t j k).cost_digits le_rfl le_rfl,
      fun j => (u j).cost_digits (Nat.le_succ _) le_rfl⟩
  have S := a.tiny_slip
  have B := a.tiny_shift a.heard
  have rhs {y b} (h : R.GoodM (G 0) y) (k : R.GoodV (G 0) b) :=
    (k.write a).add (B.gain h).down
  intro n
  induction n with
  | zero =>
    refine ⟨0, f, ?_, good_zeroM, hf, (rhs good_zeroM hf).sub good_zeroM, ?_⟩
    · rw [sub_self]; exact fun _ => .zero
    · exact (S.gain (s := G 0) good_zeroM).sub (good_zeroV.congr hf0.symm)
  | succ n ih =>
    obtain ⟨y,b,e,hy,hb,r,s⟩ := ih
    let y' := l.write b + l.shift l.p y
    have hy' : R.GoodM (G 0) y' := rhs hy hb
    change R.GoodM (G n) (y' - y) at r
    have sy := S.lip hy'.regular.warm hy.regular.warm r
    have plus := sy.add s
    rw [sub_add_sub_cancel] at plus
    obtain ⟨g,i,v⟩ := p.liftStep (good_negV plus)
    have j : R.GoodV (G 0) g :=
      (ExactV.good (n := 1) (fun k => (i k).one)).down
    refine ⟨y', b-g, ?_, hy', hb.sub j, ?_, ?_⟩
    · rw [sub_right_comm]
      exact fun k => (e k).sub (i k).one
    · rw [l.write_sub,
        show l.write b - l.write g + l.shift l.p y' - y' =
          (l.shift l.p y' - l.shift l.p y) - l.write g by unfold y'; abel]
      exact (B.lip hy'.regular.warm hy.regular.warm r).sub (i.good.write a)
    · refine (good_negV v).congr ?_
      refine (l.move_sub hb.warm j.warm).mp fun z i x h => ?_
      dsimp at h ⊢
      rw [h]
      abel

end Rack

/-! ## Integrating the transport estimate -/

namespace Rail
variable [Zoom]

omit [FrameTheory] in
private theorem mean_price [IntegrationTheory] {f g : K → KC} {p : ℝ}
    (l : LiftsOn f (Set.Icc 0 1))
    (d : ∀ t ∈ Set.Icc (0 : K) 1, HasDifZ f t 1 (g t) ∧ Price p (g t)) :
    Price p (f 1 - f 0) := by
  obtain ⟨a,ha,e⟩ := mean_valueZ zero_lt_one l.re
    (f' := fun t => (g t).re)
    (fun t ht => (d t (Set.Ioo_subset_Icc_self ht)).1.linear KC.reₗ)
  obtain ⟨b,hb,h⟩ := mean_valueZ zero_lt_one l.im
    (f' := fun t => (g t).im)
    (fun t ht => (d t (Set.Ioo_subset_Icc_self ht)).1.linear KC.imₗ)
  rw [price_kc_iff, KC.sub_re, KC.sub_im, e, h, sub_zero, mul_one, mul_one]
  exact ⟨(d a (Set.Ioo_subset_Icc_self ha)).2.re, (d b (Set.Ioo_subset_Icc_self hb)).2.im⟩

omit [FrameTheory] in
private theorem line_diff {f : Pnt → KC} {x v : Pnt} {t : K} {a}
    (h : HasDifZ f (x + t • v) v a) :
    HasDifZ (fun t => f (x + t • v)) t 1 a := by
  apply hasDifZ_line_iff.mp
  simpa only [smul_eq_mul, mul_one, add_smul, ← add_assoc] using hasDifZ_line_iff.mpr h

/-- Segment to the reference section. -/
def track (l : Rail) (s : Scene) (x : Pnt) (t : K) :=
  x + t • ((s.sRef - x 2) • l.ray s)

def Travel (l : Rail) (s : Scene) (f : Probe) :=
  ∀ x ∈ s.area, LiftsOn (fun t => f (l.track s x t)) (Set.Icc 0 1)

variable {l : Rail} {s : Scene}

theorem Valid.track (a : l.Valid s N) {x} (h : x ∈ s.area) {t} (ht : t ∈ Set.Icc 0 1) :
    l.track s x t ∈ s.area := by rw [Rail.track, smul_smul]; exact a.through _ h _ ht

theorem Valid.travel {f : Probe} (a : l.Valid s N) (hf : LiftsOn f s.area) :
    l.Travel s f :=
  fun _ hx => hf.comp ((LiftsOn.const _).add (.smul .id (.const _)))
    (fun _ ht => a.track hx ht)

omit [FrameTheory] in
theorem end_track (x : Pnt) : l.track s x 1 2 = s.sRef := by simp [track, ray]

theorem Valid.estimate [ArcTheory] [IntegrationTheory] (a : l.Valid s N) (h : s.Sound)
    {f : Pnt → KC} {p : ℝ} {x} (hx : x ∈ s.area)
    (lift : LiftsOn (fun t => f (l.track s x t)) (Set.Icc 0 1))
    (zero : ∀ u ∈ s.area, u 2 = s.sRef → f u = 0)
    (d : ∀ u ∈ s.area, HolAt f u ∧ Price p (difZ f u (l.ray s))) :
    Price p (f x) := by
  have e := a.track hx (Set.right_mem_Icc.mpr zero_le_one)
  have ref : Price 0 s.sRef := (end_track x).symm ▸ (h.box _ e).apply 2
  have n := ref.sub ((h.box _ hx).apply 2)
  have b : Price p (f (l.track s x 1) - f (l.track s x 0)) := by
    refine mean_price (g := fun t => difZ f (l.track s x t) ((s.sRef-x 2) • l.ray s)) lift ?_
    intro t ht
    obtain ⟨ht,pt⟩ := d _ (a.track hx ht)
    exact ⟨line_diff (ht.hasDifZ _), by rw [ht.difZ_dir_smul]; simpa using n.smul pt⟩
  rw [zero _ e (end_track x), zero_sub] at b
  simpa [Rail.track] using b.neg

end Rail

namespace Route
variable [ArcTheory] [IntegrationTheory] (l : Route F N)

/-- Infer amplitude bound from derivative bound. -/
theorem estimate {b q} (a : F.WarmV b) (d : F.ErrV q (l.move b))
    (t : F.Ev fun z i => (l.rail z i).Travel (F.scene i) (b z i))
    (e : F.Area fun z i x => x 2 = (F.scene i).sRef → b z i x = 0) :
    F.ErrV q b := by
  intro j
  obtain ⟨c,hc⟩ := (d j).bound
  refine ⟨a j, c, ?_⟩
  have h := (a j).at.pair ((l.move_slot a j).and hc)
    (fun _ _ _ w ⟨u,p⟩ => And.intro w (u.symm ▸ p))
  refine Ev.pair (Ev.and h e) t fun z i ⟨d,e⟩ u x hx =>
    (l.valid i).estimate (F.sound i) hx ((u x hx).apply j)
      (fun x hx p => congrFun (e x hx p) j) d

end Route

/-! ## Price bootstrap -/

namespace Family

theorem peakM {f q} (r : F.RegularM f)
    (h : ∀ p, F.ErrM p f → F.ErrM (q ⊓ (p+F.step)) f) :
    F.ErrM q f :=
  fun j k => peak (ι := Fin 4 × Fin 4) (fun a => r a.1 a.2)
    (fun p t a => h p (fun j k => t (j,k)) a.1 a.2) (j,k)

theorem ErrM.regular {f q} (r : F.ErrM q f) :
    F.RegularM f :=
  fun j k => (r j k).regular

theorem WarmV.sub {f g : F.Spin} (a : F.WarmV f) (b : F.WarmV g) :
    F.WarmV (f-g) :=
  fun j => Area.pair (a j) (b j) fun _ _ _ x y => x.sub y

theorem ErrV.mono {f p q} (a : F.ErrV p f) (h : F.Ev fun z i => q z i ≤ p z i) :
    F.ErrV q f :=
  fun j => (a j).mono h

end Family

namespace Rack

variable {R : Rack F T}

theorem GoodM.mono {f p q} (a : R.GoodM (.price p) f)
    (h : F.Ev fun z i => q z i ≤ p z i) :
    R.GoodM (.price q) f :=
  fun j k => Err.mono (a j k) h

namespace Mounted
variable {l : Route F N}
    [ArcTheory] [ElemTheory] [IntegrationTheory] [SW.Theory]

theorem verify (a : R.Mounted l) {y b f}
    (g : l.Ghost R.cut y b)
    (p : l.Primary f)
    (t : F.Ev fun z i => (l.rail z i).Travel (F.scene i) (b z i))
    (e : F.Area fun z i x => x 2 = (F.scene i).sRef → l.lab f z i x = b z i x) :
    F.ErrV R.cap (l.lab f - b) := by
  have rf := p.free.controlled.regular
  have ry := g.size.regular
  have w : F.WarmV (l.lab f) :=
    ((relative rf.warm rf.warm (R := R) (s := .base)
      (by rw [sub_self]; exact good_zeroM)).lab a).warm true
  have amp (q) (h : R.GoodM (.price q) (f-y)) :
      F.ErrV (R.cap ⊓ (q+F.step)) (l.lab f - b) := by
    refine l.estimate (w.sub g.warm) ?_ ?_ ?_
    · have x : R.GoodV (.price (R.cap ⊓ (q+F.step))) (l.slip f - l.slip y) :=
        ErrV.mono (a.tiny_slip.lip rf.warm ry.warm h) (.all fun _ _ => inf_le_right)
      have v := x.add (g.motion.mono (.all fun _ _ => inf_le_left))
      rw [sub_add_sub_cancel] at v
      refine v.congr (p.move.pair (l.move_sub w g.warm) ?_)
      intro z i x d m
      simp [m, d]
    · exact Ev.pair p t fun z i h k _ hx =>
        ((l.valid i).travel h.lifts _ hx).sub (k _ hx)
    · exact e.mp fun _ _ _ h d => sub_eq_zero.mpr (h d)
  have close : F.ErrM R.cap (f-y) := by
    refine peakM (fun j k => (rf j k).sub (ry j k)) ?_
    intro q h
    have z : R.GoodM (.price (R.cap ⊓ (q+F.step)))
        (l.shift l.p f - l.shift l.p y) :=
      GoodM.mono ((a.tiny_shift a.heard).lip (s := .price q) rf.warm ry.warm h)
        (.all fun _ _ => inf_le_right)
    have v := ((GoodV.write (s := .price _) (amp q h) a).add z).add
      (GoodM.mono g.recovery (.all fun _ _ => inf_le_left))
    rw [Route.write_sub, ← add_sub_add_comm, sub_add_sub_cancel] at v
    exact v.congr (p.free.eqn.mp fun z i x d => congrArg (· - y z i x) d.symm)
  refine (amp R.cap close).mono (F.dp.mp fun z i h => ?_)
  exact le_inf le_rfl (le_add_of_nonneg_right h.le)

/-- Verify the full field leading expression, when the behavior of
the synthetic lab has been transferred to the stencil module. -/
theorem launch (a : R.Mounted l) {I y b f v}
    (g : l.Ghost R.cut y b)
    (p : l.Primary f)
    (t : F.Ev fun z i => (l.rail z i).Travel (F.scene i) (b z i))
    (e : F.Area fun z i x => x 2 = (F.scene i).sRef → l.lab f z i x = b z i x)
    (h : R.DiffV (.mask I 0) b v) :
    R.DiffM (.mask I 0) f (l.writeFlat v) := by
  apply p.free.field a a.heard
  have d : R.GoodV (.mask I 1) (l.lab f - b) :=
    fun j => Good.of_cap (a.verify g p t e j)
  have k := d.add h.tail
  rw [sub_add_sub_cancel] at k
  exact fun j => ⟨(h j).right, k j⟩

end Mounted
end Rack

/-! ## Reindexing the ghost into any application -/

namespace Family
variable {Case' : Zoom → Type} (e : ∀ z : Zoom, Case' z → F.Case z)

def reindex : Family where
  Case := Case'
  scene {z} i := F.scene (e z i)
  sound {z} i := F.sound (e z i)

theorem Ev.reindex {P} (h : F.Ev P) :
    (F.reindex e).Ev (fun z i => P z (e z i)) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun z i => h z (e z i)⟩

theorem Area.reindex {P} (h : F.Area P) :
    (F.reindex e).Area (fun z i => P z (e z i)) :=
  Ev.reindex e h

theorem Warm.reindex {f} (h : F.Warm f) :
    (F.reindex e).Warm (fun z i => f z (e z i)) :=
  Area.reindex e h

theorem Err.reindex {p f} (h : F.Err p f) :
    (F.reindex e).Err (fun z i => p z (e z i)) (fun z i => f z (e z i)) := by
  obtain ⟨c,u⟩ := h.bound
  exact ⟨h.warm.reindex e, c, u.reindex e⟩

end Family

namespace Route

variable {Case' : Zoom → Type}

def reindex (l : Route F N) (e : ∀ z : Zoom, Case' z → F.Case z) :
    Route (F.reindex e) N where
  rail z i := l.rail z (e z i)
  valid _ := l.valid _
  pos := l.pos

theorem Ghost.reindex {l : Route F N} {cut y b} (h : l.Ghost cut y b)
    (e : ∀ z : Zoom, Case' z → F.Case z) :
    (l.reindex e).Ghost cut (fun z i => y z (e z i)) (fun z i => b z (e z i)) where
  size j k := (h.size j k).reindex e
  warm j := (h.warm j).reindex e
  recovery j k := (h.recovery j k).reindex e
  motion j := (h.motion j).reindex e

end Route

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
