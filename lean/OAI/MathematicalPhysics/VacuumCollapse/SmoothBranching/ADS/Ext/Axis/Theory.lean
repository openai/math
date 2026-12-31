module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.AxisWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisFourier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# One WKB axis

Putting oscillator windows together for a clock axis (ADS bchirp).
Here is an overview:

* `Horn`: a prescription of operators by Fourier multipliers.
* `Plan`: admissibility criteria for applying operators and verifying
  inversion properties; data to calibrate with windows.
* `Plan.Calibrated`: qualitative conditions. The modes in use lie in a
  specified range; each has a spacetime footprint ("face"). There are
  windows covering the face, and in each window the operator formulas are
  as required by the oscillator calculation.
* Contraction: in a region (possibly the whole spacetime) there are
  conditions on movement and admissible amplitudes to require. We
  can restrict to a subcollection of the windows, and to smaller patches
  within the windows. The weights and costs can also depend on region.
* Recovery uses other conditions on the region; in particular it doesn't
  need any movement closure (following rails). This uses the window test
  property from the **exact** fixed point equations in an application.

See `Axis.Theory` (API contract).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Raw

/-! ## Operators -/

section
variable [Zoom]

/-- A multiplier whose symbols are themselves operators in spacetime. -/
abbrev Kernel (i : Type) := Clock i → MF → MF

def Kernel.play {i : Type} [Finite i] (u : Kernel i) (f : MP i) : MP i :=
  Clock.paint (fun k => u k (Clock.mode f k))

structure Horn (i : Type) where
  C : Kernel i
  T : Kernel i

def Horn.ops {i : Type} [Finite i] (h : Horn i) : Ops (Clock i) where
  C := h.C.play
  T := h.T.play

namespace Kernel

variable {i : Type}

/-- Local kernel. -/
def localOp (b : Clock i → K4 → KM → KM) : Kernel i :=
  fun k f x => b k x (f x)

/-- A kernel sampling along a move. -/
def path (move : Clock i → K4 → K → K4) (b : Clock i → K4 → K → KM → KM) : Kernel i :=
  fun k f x => ∫ᶻ t in 0..1, b k x t (f (move k x t))

variable [Finite i]

/-- Sufficient conditions on a multiplier; below in the calibration
hypotheses we alternatively allow weaker conditions. -/
structure Good (u : Kernel i) : Prop where
  linear : ∀ k, CartInt k → IsLinearMap KC (u k)
  lifts : ∀ {f : Clock i → MF}, Clock.LiftsSeq f → Clock.LiftsSeq (fun k => u k (f k))

end Kernel

/-! ## Plan -/

/-- Frequency plan and window data. -/
structure Plan (i : Type) where
  /-- Allowed cosmological parameters. -/
  Λ : Set KC
  range : Set (Clock i)
  face : Clock i → Set K4
  windows : Clock i → Set Window
  /-- Optional extra admissibility criterion (e.g., helps verify
  a transverse condition for the driver test). -/
  extra : (Clock i × K4 → KC) → Prop

namespace Plan

variable {i : Type} (m : Plan i)

/-- Mode vanishes as a germ off its face. -/
def OnFace {B : Type} [Zero B] (k : Clock i) (y : K4 → B) : Prop :=
  ∀ x, x ∉ m.face k → NearZ x {x' | y x' = 0}

variable [Finite i]

def Has (k : Clock i) : Prop :=
  CartInt k ∧ k ∈ m.range

/-- Frequencies possible at this point. Used for synthesis entropy. -/
def here (x : K4) : Set (Clock i) :=
  {k | m.Has k ∧ x ∈ m.face k}

/-- Baseline admission: band and face support. -/
structure Basic (f : MP i) : Prop extends Clock.Band m.range f where
  face : ∀ k, m.Has k → m.OnFace k (Clock.mode f k)

/-- Admission with amplitude rates etc., at the scalar level. For example,
in assembly one may check that all grammatical waveforms (positive
or zero order) with mean subtracted meet this condition. -/
structure Fine (f : Clock i × K4 → KC) : Prop where
  band : Clock.Band m.range f
  face : ∀ k, m.Has k → m.OnFace k (Clock.mode f k)
  regular : ∃ t, UniformZ t f
  soft : ∀ k, m.Has k → ∀ w ∈ m.windows k, w.Soft (Clock.mode f k)
  extra : m.extra f

/-- Strict admission for matrices. -/
def FineM (f : MP i) : Prop :=
  ∀ a b, m.Fine (fun z => f z a b)

/-- Field in the slice. -/
def Sliced (f : MP i) : Prop :=
  ∀ k, m.Has k → ∀ w ∈ m.windows k, w.Sliced (Clock.mode f k)

/-- Acceptable background metric. The admissibility is independent
of region and cost. -/
structure Background (g : MF) : Prop where
  regular : ∃ t, UniformZ t g
  symm : ∀ x, (g x).IsSymm
  negative : ∀ x, (g x).det.re < 0
  fits : ∀ k, m.Has k → ∀ w ∈ m.windows k, ∀ Λ ∈ m.Λ, w.Fits Λ g

def zone : Zone (Clock i) where
  gw := m.Background
  saneF := m.Basic
  saneY y := m.FineM y ∧ m.Sliced y

/-! ## Calibration conditions -/

/-- A well behaved operator. It is enough to check liftability on the
inputs satisfying basic admission; alternatively use `Kernel.Good`.
There is no condition off the lattice. -/
structure Safe (u : Kernel i) : Prop where
  linear : ∀ k, CartInt k → IsLinearMap KC (u k)
  lifts : ∀ {f}, m.Basic f → Clock.LiftsSeq (fun k => u k (Clock.mode f k))

structure Calibrated (h : Horn i) : Prop where
  nonempty : m.Λ.Nonempty
  bounded : Clock.Bounded m.range
  good : ∀ k, m.Has k → ∀ w ∈ m.windows k, w.Good
  cover : ∀ k, m.Has k → ∀ x ∈ m.face k,
    ∃ w ∈ m.windows k, ∃ z ∈ w.S, w.chart z = x
  C_safe : m.Safe h.C
  T_safe : m.Safe h.T
  respects : ∀ k, m.Has k → ∀ {y}, m.OnFace k y → Lifts y →
    m.OnFace k (h.C k y) ∧ m.OnFace k (h.T k y)
  answers : ∀ k, m.Has k → ∀ {y f},
    m.OnFace k y → Lifts y → m.OnFace k f → Lifts f →
    ∀ w ∈ m.windows k, w.Answers y f (h.C k y - h.T k f)
  extra_zero : m.extra 0
  extra_sub : ∀ {f g}, m.Fine f → m.Fine g → m.extra (f - g)

/-! ## Contraction -/

end Plan

/-- Which window patches to use when verifying contraction. -/
abbrev Region (i : Type) := Clock i → Window → Set K4 → Prop

namespace Plan

variable {i : Type} [Finite i] (m : Plan i)

/-- Use all windows, on preimages of a set. -/
def above (U : Set K4) : Region i :=
  fun k w D => m.Has k ∧ w ∈ m.windows k ∧ D = w.S ∩ w.chart ⁻¹' U

/-- Use all windows, in their entirety. -/
def all : Region i :=
  fun k w D => m.Has k ∧ w ∈ m.windows k ∧ D = w.S

/-- Window weights throughout a region. -/
def ReadsWeight (r : Region i) (p : ℝ) (y : MP i) : Prop :=
  ∀ k w D, r k w D → w.Weight D p (Clock.mode y k)

/-- The weight used for contraction over `U`.

On the basic admitted class, this is just the window weights with an
allowance of `110*c`. We extend it to all profiles by allowing a more
expensive error. -/
def wtOn (U : Set K4) (r : Region i) (c p : ℝ) (y : MP i) : Prop :=
  ∃ x, m.Basic x ∧ ReadsWeight r (p + 110 * c) x ∧ Above U (p + 300 * c) (y - x)

abbrev wt (c : ℝ) := m.wtOn Set.univ m.all c

/-- Region condition for contraction.

* For calibration use the region windows; we don't need a global cost
  or gain. They see only `U`, cover the points needed in `U`, and allow
  movement (closure along rails).
* We have a driver condition for fields. It is here that one uses the extra
  regularity after stripping, and geometric properties like evolution
  of the polarization frame. -/
structure Stable (U : Set K4) (r : Region i) (c ε : ℝ) : Prop where
  cost : 0 ≤ c
  gain : 0 < ε
  entropy : ∀ x ∈ U, Clock.Weight (m.here x) c
  cover : ∀ x ∈ U, ∀ k ∈ m.here x,
    ∃ w D, r k w D ∧ ∃ z ∈ D, w.chart z = x
  has : ∀ k w D, r k w D → m.Has k
  window : ∀ k w D, r k w D → w ∈ m.windows k
  subset : ∀ k w D, r k w D → D ⊆ w.S
  maps : ∀ k w D, r k w D → Set.MapsTo w.chart D U
  wide : ∀ k w D, r k w D → w.Wide D
  closed : ∀ k w D, r k w D → w.Closed D
  bounds : ∀ k w D, r k w D → w.Bounds c
  fee : ∀ k w D, r k w D → ε ≤ w.fee
  tracks : ∀ {y p}, m.FineM y → m.Sliced y → ReadsWeight r p y →
    ∀ k w D, r k w D → w.Tracks D p (Clock.mode y k)

/-! ## Recovery -/

/-- Cover the modes nonzero at a point by patches over U on which a
test condition holds. No movement closure is needed here.
`P` needs checking only where the mode doesn't vanish. -/
structure Checked (U : Set K4) (c : ℝ) (f : MP i)
    (P : Clock i → Window → K4 → Prop) : Prop where
  cost : 0 ≤ c
  entropy : ∀ x ∈ U, Clock.Weight (m.here x) c
  cover : ∀ x ∈ U, ∀ k ∈ m.here x, Clock.mode f k x ≠ 0 →
    ∃ w ∈ m.windows k, w.Bounds c ∧ ∃ D, D ⊆ w.S ∧ Set.MapsTo w.chart D U ∧
      w.Wide D ∧ x ∈ w.chart '' D ∧
      ∀ z ∈ D, Clock.mode f k (w.chart z) ≠ 0 → P k w z

/-- Recovery hypotheses in addition to a fixed point equation.
Use the seed of that **exact** equation here. -/
def Clear (U : Set K4) (c : ℝ) (seed f : MP i) : Prop :=
  m.Checked U c f (fun k w z => w.Clear z (Clock.mode seed k))

/-- Allowing small inhomogeneous rail data. -/
def Pale (U : Set K4) (c : ℝ) (seed f : MP i) (p : ℝ) : Prop :=
  m.Checked U c f (fun k w z => w.Pale z (Clock.mode seed k) p)

/-- Alternative, allowing approximate tests directly. -/
def Tested (U : Set K4) (c : ℝ) (f : MP i) (p : ℝ) : Prop :=
  m.Checked U c f (fun k w z => Price p (w.tested (Clock.mode f k) z))

end Plan
end

/-! ## API -/

local macro "∀zi " i:ident ", " e:term : term =>
  `(∀ [Zoom] {$i : Type} [Finite $i], $e)

local macro "∀plan " i:ident ppSpace m:ident ", " e:term : term =>
  `(∀zi $i, ∀ {$m : Plan $i}, $e)

local macro "∀cal " i:ident ppSpace m:ident ppSpace h:ident ", " e:term : term =>
  `(∀plan $i $m, ∀ {$h}, Plan.Calibrated $m $h → $e)

class Theory : Prop where
  -- Kernels. Supply joint liftability on the lattice.
  kernel_localOp : ∀zi i, ∀ {b : Clock i → K4 → KM → KM},
    LiftsOn (fun z : Clock i × K4 × KM => b z.1 z.2.1 z.2.2) (Prod.fst ⁻¹' Clock.lattice i) →
    (∀ k, CartInt k → ∀ x, IsLinearMap KC (b k x)) → (Kernel.localOp b).Good
  kernel_path : ∀zi i, ∀ {move : Clock i → K4 → K → K4} {b : Clock i → K4 → K → KM → KM},
    LiftsOn (fun z : Clock i × K4 × K => move z.1 z.2.1 z.2.2)
      (Prod.fst ⁻¹' Clock.lattice i) →
    LiftsOn (fun z : Clock i × K4 × K × KM => b z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Prod.fst ⁻¹' Clock.lattice i) →
    (∀ k, CartInt k → ∀ x t, IsLinearMap KC (b k x t)) → (Kernel.path move b).Good
  good_safe : ∀plan i m, ∀ {u : Kernel i}, u.Good → m.Safe u

  -- Under basic admission, response modes are as expected.
  band_play : ∀plan i m, Clock.Bounded m.range → ∀ {u}, m.Safe u →
    ∀ {f}, m.Basic f → Clock.Band m.range (u.play f)
  mode_play : ∀plan i m, Clock.Bounded m.range → ∀ {u}, m.Safe u →
    ∀ {f}, m.Basic f → ∀ {k}, CartInt k → Clock.mode (u.play f) k = u k (Clock.mode f k)

  -- Admissibility.
  fineM_basic : ∀plan i m, ∀ {f}, m.FineM f → m.Basic f
  fineM_regular : ∀plan i m, ∀ {f}, m.FineM f → ∃ t, UniformZ t f
  fineM_zero : ∀cal i m h, m.FineM 0
  fineM_sub : ∀cal i m h, ∀ {f g}, m.FineM f → m.FineM g → m.FineM (f - g)
  basic_smul : ∀plan i m, ∀ {f}, m.Basic f → ∀ c : KC, m.Basic (c • f)
  fine_smul : ∀plan i m, (∀ f, m.Fine f → ∀ c : KC, m.extra (c • f)) →
    ∀ {f}, m.Fine f → ∀ c : KC, m.Fine (c • f)
  sliced_smul : ∀plan i m, ∀ {f}, m.Sliced f → ∀ c : KC, m.Sliced (c • f)
  sliced_limit : ∀plan i m, ∀ {yn y}, (∀ n, Lifts (yn n)) → Lifts y →
    (∀ n, m.Sliced (yn n)) → Convs yn y → m.Sliced y

  -- Results at basic admission (to apply with grammar closure).
  basic_lin : ∀plan i m, ∀ {y}, m.Basic y → ∀ {r}, UniformZ r y →
    ∀ {g}, m.Background g → ∀ Λ, m.Basic (lin Λ g y)
  sliced_symm : ∀cal i m h, ∀ {y}, m.Basic y → m.Sliced y → ∀ z, (y z).IsSymm
  T_response : ∀cal i m h, ∀ {f}, m.Basic f →
    m.Basic (h.ops.T f) ∧ m.Sliced (h.ops.T f)
  C_response : ∀cal i m h, ∀ {y}, m.Basic y →
    m.Basic (h.ops.C y) ∧ m.Sliced (h.ops.C y)

  -- Contraction over a region.
  linear : ∀cal i m h, h.ops.IsLinear m.zone
  contractsOn : ∀cal i m h, ∀ {U r c ε}, m.Stable U r c ε →
    ∀ Λ ∈ m.Λ, h.ops.ContractsOn m.zone Λ U (300 * c) ε (m.wtOn U r c)
  contracts : ∀cal i m h, ∀ {c ε}, m.Stable Set.univ m.all c ε →
    ∀ Λ ∈ m.Λ, h.ops.Contracts m.zone Λ (300 * c) ε (m.wt c)
  wtOn_iff : ∀cal i m h, ∀ {U r c ε}, m.Stable U r c ε →
    ∀ {p y}, m.Basic y →
      (m.wtOn U r c p y ↔ Plan.ReadsWeight r (p + 110 * c) y)

  -- Recovery.
  tested_zero : ∀cal i m h, ∀ {y seed f}, m.Basic y → m.Basic f → m.Sliced y →
    y = seed + h.ops.C y - h.ops.T f → ∀ {k}, m.Has k → ∀ {w}, w ∈ m.windows k →
    ∀ {z}, z ∈ w.S → w.Clear z (Clock.mode seed k) → w.tested (Clock.mode f k) z = 0
  recover : ∀cal i m h, ∀ {g U c seed y f},
    m.Background g → m.Basic y → m.FineM f → m.Sliced y → (∀ z, (f z).IsSymm) →
    (∃ q, Above U q f) →
    y = seed + h.ops.C y - h.ops.T f → m.Clear U c seed f →
    ∀ {p}, Above U p (divergence g f) → Above U (p - 300 * c) f
  recover_pale : ∀cal i m h, ∀ {g U c seed y f},
    m.Background g → m.Basic y → m.FineM f → m.Sliced y → (∀ z, (f z).IsSymm) →
    (∃ q, Above U q f) →
    y = seed + h.ops.C y - h.ops.T f →
    ∀ {p}, m.Pale U c seed f p →
    Above U p (divergence g f) → Above U (p - 300 * c) f
  recover_tested : ∀cal i m h, ∀ {g U c f},
    m.Background g → m.FineM f → (∀ z, (f z).IsSymm) → (∃ q, Above U q f) →
    ∀ {p}, m.Tested U c f p → Above U p (divergence g f) → Above U (p - 300 * c) f

namespace Plan.FineM

export Theory (fineM_basic fineM_regular)

end Plan.FineM

namespace Plan.Calibrated

export Theory (fineM_zero fineM_sub sliced_symm T_response C_response
  linear contractsOn contracts wtOn_iff tested_zero recover recover_pale recover_tested)

end Plan.Calibrated

/-! ## Helpers -/

section
variable [Zoom] {i : Type} [Finite i]

namespace Kernel

theorem good_zero : Good (i := i) 0 where
  linear _ _ := ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩
  lifts _ := LiftsOn.const 0

theorem Good.add {u v : Kernel i} (hu : u.Good) (hv : v.Good) : Good (u + v) where
  linear k hk := ((hu.linear k hk).mk' _ + (hv.linear k hk).mk' _).isLinear
  lifts hf := (hu.lifts hf).add (hv.lifts hf)

theorem Good.neg {u : Kernel i} (hu : u.Good) : Good (-u) where
  linear k hk := (-(hu.linear k hk).mk' _).isLinear
  lifts hf := (hu.lifts hf).neg

theorem Good.sub {u v : Kernel i} (hu : u.Good) (hv : v.Good) : Good (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

theorem good_sum {α : Type*} {s : Finset α} {u : α → Kernel i}
    (hu : ∀ a ∈ s, (u a).Good) : Good (∑ a ∈ s, u a) :=
  Finset.sum_induction _ _ (fun _ _ => Good.add) good_zero hu

theorem zero_play : play (i := i) 0 = 0 := funext fun _ => Clock.paint_zero

theorem add_play (u v : Kernel i) : play (u + v) = play u + play v :=
  funext fun f => Clock.paint_add (fun k => u k (Clock.mode f k)) _

theorem play_linear {u : Kernel i} (h : ∀ k, CartInt k → IsLinearMap KC (u k)) :
    IsLinearMap KC u.play where
  map_add f g := by
    rw [play, play, play, ← Clock.paint_add, Clock.mode_add]
    exact Clock.paint_congr fun k hk => (h k hk).map_add ..
  map_smul c f := by
    rw [play, play, ← Clock.paint_smul, Clock.mode_smul]
    exact Clock.paint_congr fun k hk => (h k hk).map_smul ..

theorem play_congr {u v : Kernel i} {f g : MP i}
    (h : ∀ k, CartInt k → u k (Clock.mode f k) = v k (Clock.mode g k)) :
    u.play f = v.play g := Clock.paint_congr h

end Kernel

namespace Plan

variable {m : Plan i}

theorem has_iff {k} : m.Has k ↔ CartInt k ∧ k ∈ m.range := Iff.rfl

theorem Has.int {k} (h : m.Has k) : CartInt k := h.1

theorem Has.mem {k} (h : m.Has k) : k ∈ m.range := h.2

omit [Finite i] in section
variable {k : Clock i} {B : Type} [AddGroup B] {f g : K4 → B}

theorem OnFace.zero : m.OnFace k (0 : K4 → B) :=
  fun _ _ => ⟨0, fun _ _ => rfl⟩

theorem OnFace.add (hf : m.OnFace k f) (hg : m.OnFace k g) : m.OnFace k (f + g) :=
  fun _ hx => ((hf _ hx).inter (hg _ hx)).mono fun z hz => by
    show f z + g z = 0
    rw [show f z = 0 from hz.1, show g z = 0 from hz.2, zero_add]

theorem OnFace.neg (hf : m.OnFace k f) : m.OnFace k (-f) :=
  fun _ hx => (hf _ hx).mono fun _ hz => neg_eq_zero.mpr hz

theorem OnFace.sub (hf : m.OnFace k f) (hg : m.OnFace k g) : m.OnFace k (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem OnFace.eq_zero (hf : m.OnFace k f) {x} (hx : x ∉ m.face k) : f x = 0 :=
  (hf x hx).mem

end

variable {f g : MP i}

theorem Basic.zero : m.Basic 0 where
  toBand := Clock.band_zero
  face _ _ := by rw [Clock.mode_zero]; exact OnFace.zero

theorem Basic.add (hf : m.Basic f) (hg : m.Basic g) : m.Basic (f + g) where
  toBand := hf.toBand.add hg.toBand
  face k hk := by rw [Clock.mode_add]; exact (hf.face k hk).add (hg.face k hk)

theorem Basic.neg (hf : m.Basic f) : m.Basic (-f) where
  toBand := hf.toBand.neg
  face k hk := by rw [Clock.mode_neg]; exact (hf.face k hk).neg

theorem Basic.sub (hf : m.Basic f) (hg : m.Basic g) : m.Basic (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem Basic.away (hf : m.Basic f) {x k} (hk : CartInt k) (hx : k ∉ m.here x) :
    Clock.mode f k x = 0 := by
  by_cases h : k ∈ m.range
  · exact (hf.face k ⟨hk, h⟩).eq_zero (fun hc => hx ⟨⟨hk, h⟩, hc⟩)
  · exact congrFun (hf.spectrum k hk h) _

theorem Sliced.zero : m.Sliced 0 := by
  intro k hk w hw
  rw [Clock.mode_zero]
  exact Window.Sliced.zero

theorem Sliced.sub (hf : m.Sliced f) (hg : m.Sliced g) : m.Sliced (f - g) := by
  intro k hk w hw
  rw [Clock.mode_sub]
  exact (hf k hk w hw).sub (hg k hk w hw)

variable {U : Set K4} {c : ℝ} {y seed : MP i}

theorem Checked.mono {P Q} (h : m.Checked U c f P) (hp : ∀ k w z, P k w z → Q k w z) :
    m.Checked U c f Q where
  cost := h.cost
  entropy := h.entropy
  cover x hx k hk hf := by
    obtain ⟨w, hw, hb, D, hd, hdu, hwide, hx', hv⟩ := h.cover x hx k hk hf
    exact ⟨w, hw, hb, D, hd, hdu, hwide, hx', fun z hz hf' => hp _ _ _ (hv z hz hf')⟩

theorem Clear.pale (h : m.Clear U c seed f) (p : ℝ) : m.Pale U c seed f p :=
  Checked.mono h (fun _ _ _ h => h.pale _)

theorem Pale.mono {p p'} (h : m.Pale U c seed f p) (hp : p' ≤ p) :
    m.Pale U c seed f p' := Checked.mono h (fun _ _ _ h => h.mono hp)

variable [Theory] {h : Horn i}

theorem sane_smul (he : ∀ f, m.Fine f → ∀ c : KC, m.extra (c • f))
    (hy : m.zone.saneY y) (c : KC) : m.zone.saneY (c • y) :=
  ⟨fun i j => Theory.fine_smul he (hy.1 i j) c, Theory.sliced_smul hy.2 c⟩

theorem Calibrated.mode_T (hh : m.Calibrated h) (hf : m.Basic f) {k} (hk : CartInt k) :
    Clock.mode (h.ops.T f) k = h.T k (Clock.mode f k) :=
  Theory.mode_play hh.bounded hh.T_safe hf hk

theorem Calibrated.mode_C (hh : m.Calibrated h) (hf : m.Basic f) {k} (hk : CartInt k) :
    Clock.mode (h.ops.C f) k = h.C k (Clock.mode f k) :=
  Theory.mode_play hh.bounded hh.C_safe hf hk

/-- In particular, in a fixed-point equation the response is `y - seed`. -/
theorem Calibrated.response [ClockTheory] (hh : m.Calibrated h)
    (hy : m.Basic y) (hf : m.Basic f) {k} (hk : m.Has k)
    {w} (hw : w ∈ m.windows k) :
    w.Answers (Clock.mode y k) (Clock.mode f k)
      (Clock.mode (h.ops.C y - h.ops.T f) k) := by
  rw [Clock.mode_sub, Pi.sub_apply, hh.mode_C hy hk.int, hh.mode_T hf hk.int]
  exact hh.answers k hk (hy.face k hk) (ClockTheory.lifts_mode hy.lifts k)
    (hf.face k hk) (ClockTheory.lifts_mode hf.lifts k) w hw

theorem fine_saneF (hf : m.FineM f) : m.zone.saneF f := Theory.fineM_basic hf

theorem basic_of_sane (hf : m.zone.saneY f) : m.Basic f := fine_saneF hf.1

theorem Calibrated.T_sane (hh : m.Calibrated h)
    (hf : m.FineM f) (ht : m.FineM (h.ops.T f)) : m.zone.saneY (h.ops.T f) :=
  ⟨ht, (hh.T_response (fine_saneF hf)).2⟩

theorem Calibrated.C_sane (hh : m.Calibrated h)
    (hf : m.FineM f) (hc : m.FineM (h.ops.C f)) : m.zone.saneY (h.ops.C f) :=
  ⟨hc, (hh.C_response (fine_saneF hf)).2⟩

theorem Calibrated.sane_symm (hh : m.Calibrated h) (hf : m.zone.saneY f) :
    ∀ z, (f z).IsSymm :=
  hh.sliced_symm (basic_of_sane hf) hf.2

theorem sane_of_convs {yn : ℕ → MP i} {y : MP i} (hn : ∀ n, m.zone.saneY (yn n))
    (hy : m.FineM y) (hlim : Convs yn y) : m.zone.saneY y :=
  ⟨hy, Theory.sliced_limit (fun n => (basic_of_sane (hn n)).lifts)
    (Theory.fineM_basic hy).lifts (fun n => (hn n).2) hlim⟩

end Plan

namespace Plan

variable {m : Plan i} {h : Horn i} {c ε : ℝ}

/-- A driver check for stability using the preimage regions. Here we give
the check localized to just one frequency label; `Stable` also allows
a more general test. -/
def Driver (m : Plan i) (U : Set K4) : Prop :=
  ∀ ⦃y⦄, m.FineM y → m.Sliced y →
    ∀ k, m.Has k → ∀ w ∈ m.windows k,
      ∀ ⦃p⦄,
      w.Weight (w.S ∩ w.chart ⁻¹' U) p (Clock.mode y k) →
      w.Tracks (w.S ∩ w.chart ⁻¹' U) p (Clock.mode y k)

theorem Calibrated.stable_above (hh : m.Calibrated h) (hc : 0 ≤ c) (hε : 0 < ε)
    {U : Set K4} (entropy : ∀ x ∈ U, Clock.Weight (m.here x) c)
    (checks : ∀ k, m.Has k → ∀ w ∈ m.windows k,
      w.Bounds c ∧ ε ≤ w.fee ∧ w.Wide (w.S ∩ w.chart ⁻¹' U) ∧ w.Closed (w.S ∩ w.chart ⁻¹' U))
    (driver : m.Driver U) : m.Stable U (m.above U) c ε where
  cost := hc
  gain := hε
  entropy := entropy
  cover x hx k hk := by
    obtain ⟨w, hw, z, hz, rfl⟩ := hh.cover k hk.1 x hk.2
    exact ⟨w, _, ⟨hk.1, hw, rfl⟩, z, ⟨hz, hx⟩, rfl⟩
  has _ _ _ ha := ha.1
  window _ _ _ ha := ha.2.1
  subset _ _ _ ha := ha.2.2 ▸ Set.inter_subset_left
  maps _ _ _ ha := ha.2.2 ▸ fun _ hz => hz.2
  wide _ _ _ ha := ha.2.2 ▸ (checks _ ha.1 _ ha.2.1).2.2.1
  closed _ _ _ ha := ha.2.2 ▸ (checks _ ha.1 _ ha.2.1).2.2.2
  bounds _ _ _ ha := (checks _ ha.1 _ ha.2.1).1
  fee _ _ _ ha := (checks _ ha.1 _ ha.2.1).2.1
  tracks hy hs hr := by
    rintro k w _ ⟨hk, hw, rfl⟩
    exact driver hy hs k hk w hw (hr _ _ _ ⟨hk, hw, rfl⟩)

theorem above_univ : m.above Set.univ = m.all := by
  funext k w D
  simp only [above, all, Set.preimage_univ, Set.inter_univ]

theorem Calibrated.stable_all (hh : m.Calibrated h) (hc : 0 ≤ c) (hε : 0 < ε)
    (entropy : ∀ x, Clock.Weight (m.here x) c)
    (checks : ∀ k, m.Has k → ∀ w ∈ m.windows k, w.Bounds c ∧ ε ≤ w.fee)
    (driver : m.Driver Set.univ) : m.Stable Set.univ m.all c ε := by
  rw [← above_univ]
  refine hh.stable_above hc hε (fun x _ => entropy x) ?_ driver
  intro k hk w hw
  obtain ⟨h₁, h₂⟩ := checks k hk w hw
  have hg := hh.good k hk w hw
  rw [Set.preimage_univ, Set.inter_univ]
  exact ⟨h₁, h₂, hg.wide, hg.closed⟩

end Plan
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis
