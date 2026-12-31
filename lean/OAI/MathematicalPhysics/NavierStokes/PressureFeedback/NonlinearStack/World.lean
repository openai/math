module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra.A.Evaluate
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StackedCells


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Cartesian label/angle worlds and their normalization into boxes -/

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type}

/-- Natural coordinates for a symbol ring. Time is centered at `start` when mapping
to a Box. `bt` is log bandwidth for time. The actual spatial and angular bandwidths
are the norms of `dx` and `da` componentwise. Angles have period 1 in natural
coordinates. -/
structure World (I : Type) where
  U : Set 𝓡
  W : Set AsymptoticVector3
  start : 𝓡
  bt : ℝ
  dx : AsymptoticVector3
  da : I → 𝓡

namespace World

variable (w : World I)

structure OK : Prop where
  bt : 0 ≤ w.bt
  dx (i) : 0 < w.dx i
  da (k) : 0 < w.da k
  start : w.start ∈ w.U
  ord : w.U.OrdConnected
  span : ∀ t ∈ w.U, ‖t - w.start‖ ≤ 1
  u_add {t s} : t ∈ w.U → ‖s‖ < Real.exp (-w.bt) → t + s ∈ w.U
  w_add {x y} : x ∈ w.W → ‖w.dx * y‖ < 1 → x + y ∈ w.W
  ne : w.W.Nonempty

def S : Set (Pt I) := w.U ×ˢ (w.W ×ˢ univ)

def cap (z : AsymptoticVector3 × (I → 𝓡)) : AsymptoticVector3 × (I → 𝓡) :=
  (w.dx * z.1, w.da * z.2)

def dirs [Fintype I] : Set (Pt I) :=
  {v | ‖v.1‖ ≤ Real.exp (-w.bt) ∧ ‖w.cap v.2‖ ≤ 1}

/-- Natural → normalized. -/
def here (p : Pt I) : Pt I := (p.1 - w.start, w.cap p.2)

/-- Normalized → natural. -/
def there (p : Pt I) : Pt I :=
  (p.1 + w.start, w.dx⁻¹ * p.2.1, w.da⁻¹ * p.2.2)

@[simp] theorem mem_S {p} : p ∈ w.S ↔ p.1 ∈ w.U ∧ p.2.1 ∈ w.W := by simp [S]

namespace OK
variable {w} (h : w.OK)
include h

theorem dx_inv (x : AsymptoticVector3) : w.dx * (w.dx⁻¹ * x) = x :=
  funext fun i => mul_inv_cancel_left₀ (h.dx i).ne' _

theorem inv_dx (x : AsymptoticVector3) : w.dx⁻¹ * (w.dx * x) = x :=
  funext fun i => inv_mul_cancel_left₀ (h.dx i).ne' _

theorem da_inv (a : I → 𝓡) : w.da * (w.da⁻¹ * a) = a :=
  funext fun i => mul_inv_cancel_left₀ (h.da i).ne' _

theorem inv_da (a : I → 𝓡) : w.da⁻¹ * (w.da * a) = a :=
  funext fun i => inv_mul_cancel_left₀ (h.da i).ne' _

theorem here_there (p) : w.here (w.there p) = p := by simp [here, there, cap, h.dx_inv, h.da_inv]

theorem there_here (p) : w.there (w.here p) = p := by simp [here, there, cap, h.inv_dx, h.inv_da]

open Metric

def normalize : Dom I where
  U := {t | t + w.start ∈ w.U}
  W := {x | w.dx⁻¹ * x ∈ w.W}
  bt := w.bt
  b := 0
  per := w.da
  per_pos := h.da
  bt_nonneg := h.bt
  b_nonneg := le_rfl
  U₀ := by simpa using h.start
  time_ord := ⟨fun _ hx _ hy _ hz => h.ord.out hx hy
    ⟨add_le_add_left hz.1 _, add_le_add_left hz.2 _⟩⟩
  time_norm t ht := by simpa using h.span (t + w.start) ht
  U_ball t ht s hs := by
    rw [mem_ball, dist_eq_norm] at hs
    have : (t + w.start) + (s - t) = s + w.start := by abel
    show s + w.start ∈ w.U
    exact this ▸ h.u_add ht hs
  W_ball x hx y hy := by
    rw [mem_ball, dist_eq_norm, neg_zero, Real.exp_zero] at hy
    have h' : ‖w.dx * (w.dx⁻¹ * y - w.dx⁻¹ * x)‖ < 1 := by
      rw [mul_sub, h.dx_inv, h.dx_inv]; exact hy
    simpa using h.w_add hx h'
  W_ne := let ⟨x, hx⟩ := h.ne; ⟨w.dx * x, by simpa [h.inv_dx]⟩

end OK

theorem unit_ok {W : Set AsymptoticVector3} {dx : AsymptoticVector3} {da : I → 𝓡}
    (hx : ∀ i, 0 < dx i) (ha : ∀ i, 0 < da i)
    (hW : ∀ {x y}, x ∈ W → ‖dx * y‖ < 1 → x + y ∈ W) (ne : W.Nonempty) :
    OK ⟨{t | ‖t‖ ≤ 1}, W, 0, 0, dx, da⟩ := by
  refine ⟨le_rfl, hx, ha, by simp, ?_, fun _ ht => by simpa using ht, ?_, hW, ne⟩
  · constructor
    intro x hx y hy z hz
    rcases le_total 0 z with h | h
    · exact (norm_mono h hz.2).trans hy
    · simpa using (norm_mono (neg_nonneg.mpr h) (neg_le_neg hz.1)).trans
        (by simpa using hx : ‖-x‖ ≤ 1)
  · intro t s ht hs
    simp at hs
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ht hs.le)

theorem dummy : Nonempty (Dom I) :=
  ⟨(unit_ok (dx := 1) (da := 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun _ _ => mem_univ _) univ_nonempty).normalize⟩

open Classical in
/-- Normalized box; arbitrary if world hypotheses fail. -/
@[irreducible] def box : Dom I :=
  if h : w.OK then h.normalize else Classical.choice dummy

/-- Symbols on the world (expressed in normalized coordinates). -/
abbrev Sym [Fintype I] [DecidableEq I] := A w.box

namespace OK
variable {w} (h : w.OK)
include h

theorem box_eq : w.box = h.normalize := by rw [box, dite_eq_left h]

theorem box_U : w.box.U = {t | t + w.start ∈ w.U} := by rw [h.box_eq]; rfl

theorem box_W : w.box.W = {x | w.dx⁻¹ * x ∈ w.W} := by rw [h.box_eq]; rfl

theorem box_b : w.box.b = 0 := by rw [h.box_eq]; rfl

theorem box_bt : w.box.bt = w.bt := by rw [h.box_eq]; rfl

theorem box_per : w.box.per = w.da := by rw [h.box_eq]; rfl

theorem there_mem {p} : w.there p ∈ w.S ↔ p ∈ w.box.S := by
  rw [h.box_eq]; rfl

theorem here_mem {p} : w.here p ∈ w.box.S ↔ p ∈ w.S := by rw [← h.there_mem, h.there_here]

theorem open_U : IsOpen w.U := by
  have e : w.U = (fun t => t - w.start) ⁻¹' w.box.U := by ext; simp [h.box_U]
  rw [e]
  exact w.box.isOpen_U.preimage (by fun_prop)

theorem open_W : IsOpen w.W := by
  have e : w.W = (fun x => w.dx * x) ⁻¹' w.box.W := by ext; simp [h.box_W, h.inv_dx]
  rw [e]
  exact w.box.isOpen_W.preimage (by fun_prop)

theorem open_S : IsOpen w.S := h.open_U.prod (h.open_W.prod isOpen_univ)

variable [Fintype I] [DecidableEq I]

theorem ext {f g : w.Sym} (e : ∀ p ∈ w.S, f (w.here p) = g (w.here p)) : f = g :=
  A.ext fun q hq => h.here_there q ▸ e _ (h.there_mem.mpr hq)

theorem vec_ext {f g : Vec w.Sym}
    (e : ∀ p ∈ w.S, A.vec (w.here p) f = A.vec (w.here p) g) : f = g :=
  funext fun i => h.ext fun p hp => congrFun (e p hp) i

theorem mat_ext {f g : Mat3 w.Sym}
    (e : ∀ p ∈ w.S, A.mat (w.here p) f = A.mat (w.here p) g) : f = g :=
  Matrix.ext fun i j => h.ext fun p hp => Matrix.ext_iff.mpr (e p hp) i j

theorem norm_le {f : w.Sym} {r : ℝ} : ‖f‖ ≤ r ↔ ∀ p ∈ w.S, ‖f (w.here p)‖ ≤ r :=
  ⟨fun e _ _ => (f.norm_apply_le _).trans e,
    fun e => A.norm_le_iff.mpr fun q hq => h.here_there q ▸ e _ (h.there_mem.mpr hq)⟩

end OK

variable [Fintype I] [DecidableEq I]

/-- Evaluation as a natural function. Prefer `fun p => f (w.here p)` in lemma statements. -/
abbrev play (f : w.Sym) (p : Pt I) : 𝓡 := f (w.here p)

/-- Periodicity in the natural unit angles. -/
def Loops {E : Type} (f : Pt I → E) : Prop :=
  ∀ k, ∀ p ∈ w.S, f (p + ea k) = f p

/-- Natural function with bounded jets at world rates.
Scalar Nice functions can be written (`write`) as symbols, and vice versa (Lens file). -/
structure Nice {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] (f : Pt I → E) : Prop where
  reg : RegularOn f w.S
  loops : w.Loops f
  jet : ∃ C, ∀ p ∈ w.S, JetBound w.dirs f p C

open Classical in
/-- Symbol from a natural function. -/
def write (f : Pt I → 𝓡) : w.Sym :=
  if h : SymbolAlgebra.Nice w.box (f ∘ w.there) then A.of h else 0

def writeV (f : Pt I → AsymptoticVector3) : Vec w.Sym := fun i => w.write (fun p => f p i)

def writeM (f : Pt I → AsymptoticMatrix3) : Mat3 w.Sym :=
  Matrix.of (fun i j => w.write (fun p => f p i j))

/-- Label derivative (not differentiating phase). -/
def dxLabel (i : Fin 3) : Der w.Sym :=
  (A.const (w.dx i) : w.Sym) • A.dx i

def daAngle (k : I) : Der w.Sym :=
  (A.const (w.da k) : w.Sym) • A.da k

/-- Natural angular primitive. -/
def anti (k : I) : w.Sym →+ w.Sym :=
  (AddMonoidHom.mulLeft (A.const (w.da k)⁻¹)).comp (A.anti k)

end World

/-! ## Reading symbols (natural coordinates) -/

section

variable {E : Type}

/-- Add dummy angles. -/
def aside (f : 𝓡 × AsymptoticVector3 → E) (p : SymbolAlgebra.Pt I) : E := f (p.1, p.2.1)

/-- Read with angles set to zero. -/
def mute (f : SymbolAlgebra.Pt I → E) (p : 𝓡 × AsymptoticVector3) : E := f (p.1, p.2, 0)

/-- Read after section substitution, with angle offset b. -/
def sample (θ : AsymptoticVector3 → I → 𝓡) (b : I → 𝓡)
    (f : SymbolAlgebra.Pt I → E) (p : 𝓡 × AsymptoticVector3) : E :=
  f (p.1, p.2, θ p.2 + b)

namespace World

variable [Fintype I] [DecidableEq I] (w : World I)

open Classical in
/-- Reading a symbol, zero outside the workspace. -/
def pad (f : w.Sym) (p : SymbolAlgebra.Pt I) : 𝓡 :=
  if p.2.1 ∈ w.W then f (w.here p) else 0

def padV (f : Vec w.Sym) (p : SymbolAlgebra.Pt I) : AsymptoticVector3 :=
  fun i => w.pad (f i) p

def padM (f : Mat3 w.Sym) (p : SymbolAlgebra.Pt I) : AsymptoticMatrix3 :=
  Matrix.of fun i j => w.pad (f i j) p

end World

namespace World

variable [Fintype I] [DecidableEq I] (w : World I)

/-- Read a matrix at angle zero on workspace, elsewhere zero. -/
def draw : Mat3 w.Sym →ₗ[𝓡] (𝓡 × AsymptoticVector3 → AsymptoticMatrix3) where
  toFun M := mute (w.padM M)
  map_add' M N := funext fun x => Matrix.ext fun i j => by
    by_cases h : x.2 ∈ w.W <;> simp [mute, padM, pad, h]
  map_smul' c M := funext fun x => Matrix.ext fun i j => by
    by_cases h : x.2 ∈ w.W <;> simp [mute, padM, pad, h]

variable (M : Mat3 w.Sym) {x : 𝓡 × AsymptoticVector3}

theorem draw_eq : w.draw M = mute (w.padM M) := rfl

theorem draw_apply (h : x.2 ∈ w.W) : w.draw M x = A.mat (w.here (x.1, x.2, 0)) M :=
  Matrix.ext fun _ _ => ite_eq_left h

theorem draw_of_notMem (h : x.2 ∉ w.W) : w.draw M x = 0 :=
  Matrix.ext fun _ _ => ite_eq_right h

end World

end

/-! ## Wave-slot scores -/

variable [Fintype I] [DecidableEq I] {w : World I} {J : ℕ}

/-- Natural carrier phase. The values of `theta` need only be meaningful modulo
the period lattice (see `Phase.OK`). -/
structure Phase (w : World I) where
  theta : AsymptoticVector3 → I → 𝓡
  grad : I → Vec w.Sym

namespace Phase

variable (φ : Phase w)

/-- A chart for each angle, modulo integers. -/
def Lift (k : I) (D : Set AsymptoticVector3) : Prop :=
  ∃ a : AsymptoticVector3 → 𝓡, RegularOn a (D ∩ w.W) ∧
    (∀ x ∈ D ∩ w.W, φ.theta x k - a x ∈ cInt) ∧
    ∀ p ∈ w.S, p.2.1 ∈ D → ∀ j, φ.grad k j (w.here p) =
      dirDerivWithin univ (asymptoticUnitVec j) a p.2.1

/-- Each phase coordinate admits local lifts on a countable OpenRep cover. -/
def OK : Prop :=
  ∀ k, ∃ D : ℕ → Set AsymptoticVector3, w.W ⊆ ⋃ n, D n ∧
    ∀ n, OpenRep (D n) ∧ φ.Lift k (D n)

/-- Evaluation index on a section. Output normalized (ready to apply symbols to).
Regularity holds *after* applying a symbol. -/
def seat (b : I → 𝓡) (p : 𝓡 × AsymptoticVector3) : Pt I :=
  w.here (p.1, p.2, φ.theta p.2 + b)

/-- Actual derivative in natural labels. -/
def d (j : Fin 3) : Der w.Sym :=
  w.dxLabel j + ∑ k, φ.grad k j • w.daAngle k

end Phase

/-- Score of slots (cells), from root to leaf. -/
structure Score (w : World I) (J : ℕ) where
  slot : I → Fin (J + 1)
  ell : Fin (J + 2) → 𝓡
  d0 : 𝓡
  phase : Phase w
  core : Set AsymptoticVector3
  /-- Gate of cell i for shift a. At positions in this set, shifting the angles by a
  should have no effect. -/
  gate : Fin (J + 1) → (I → 𝓡) → Set (AsymptoticVector3 × (I → 𝓡))

/-- Average over a list of angles. Also the definition of the cell average
(for the enumeration of `s.angles i`). -/
def World.avgList (w : World I) (l : List I) : w.Sym →+ w.Sym :=
  l.foldr (fun k m => (A.avg k).comp m) (AddMonoidHom.id _)

namespace Score

variable (s : Score w J)

structure OK : Prop extends world : w.OK where
  phase : s.phase.OK
  ell (n) : 0 < s.ell n
  d0 : 0 < s.d0
  core : IsOpen (w.W \ s.core)
  shift {i a x θ} : x ∈ w.W → (x, θ) ∈ s.gate i a → ∀ k, s.slot k ≠ i → a k = 0
  gate (i a) : IsOpen (s.gate i a ∩ (w.W ×ˢ univ))
  cylinder {i a x θ θ'} : x ∈ w.W → (x, θ) ∈ s.gate i a →
    (∀ k, s.slot k < i → θ' k = θ k) → (x, θ') ∈ s.gate i a

/-- Diagonal entries of depth normalization D. -/
def diag (j : Fin 3) : 𝓡 := if j = 2 then (s.d0 ^ 3)⁻¹ else 1

/-- Compact support. Actually only asks zero off core. -/
def Seal (f : w.Sym) : Prop :=
  ∀ p ∈ w.S, p.2.1 ∉ s.core → f (w.here p) = 0

/-- Invariance under all gates (in the natural coordinates). -/
def Gated (f : w.Sym) : Prop :=
  ∀ p ∈ w.S, ∀ i a, p.2 ∈ s.gate i a →
    f (w.here (p.1, p.2.1, p.2.2 + a)) = f (w.here p)

def angles (i : Fin (J + 1)) : Finset I := {k | s.slot k = i}

/-- Independence of all angles not yet resolved. Does *not* include gate
invariances, which are also required by `stack.pref`. -/
def Early (n : Fin (J + 2)) (f : w.Sym) : Prop :=
  ∀ k, n ≤ (s.slot k).castSucc → A.Indep k f

/-- Carrier covector in cell coordinates and wavelength units. -/
def wave (k : I) (j : Fin 3) : w.Sym :=
  (s.ell (s.slot k).castSucc * s.diag j) • s.phase.grad k j

/-- Label derivative in stack coordinates (includes depth normalization). -/
def full (j : Fin 3) : Der w.Sym :=
  (A.const (s.diag j) : w.Sym) • s.phase.d j

def fast (i : Fin (J + 1)) (j : Fin 3) : Der w.Sym :=
  ∑ k ∈ s.angles i, s.wave k j • w.daAngle k

/-- Angles through slot i only; includes wavelength scaling. -/
def partials (i : Fin (J + 1)) (j : Fin 3) : Der w.Sym :=
  (A.const (s.ell i.castSucc * s.diag j) : w.Sym) •
    (w.dxLabel j + ∑ k with s.slot k ≤ i, s.phase.grad k j • w.daAngle k)

/-- One solver cell per slot: phase-truncated derivative and average over the slot. -/
def cell (i : Fin (J + 1)) : Cell w.Sym where
  d := s.partials i
  b := s.fast i
  dt := A.dt
  avg := w.avgList (s.angles i).toList
  prim := A.prim
  init := A.start

/-- Solver stack, using gates and angle-independences for the prefix condition. -/
def stack : Stack w.Sym J where
  cell := s.cell
  ell n := A.const (s.ell n)
  ei n := A.const (s.ell n)⁻¹
  dx := s.full
  dt := A.dt
  init := A.start
  prim := A.prim
  pref n f := s.Early n f ∧ s.Gated f
  core := s.Seal

/-- Hypotheses for cell estimates: derivatives in layer units; d−b cheap.
Expressed here in world rates and amplitudes only. -/
structure Cost (i : Fin (J + 1)) (p gap : ℝ) : Prop where
  nn : 0 ≤ p
  pos : 0 < gap
  fast (k j) : s.slot k = i → ‖s.wave k j‖ * ‖w.da k‖ ≤ Real.exp p
  slow (j) : ‖s.ell i.castSucc * s.diag j * w.dx j‖ ≤ Real.exp (-gap)
  earlier (k j) : s.slot k < i →
    ‖s.ell i.castSucc * s.diag j‖ * ‖s.phase.grad k j‖ * ‖w.da k‖ ≤ Real.exp (-gap)

/-- Optional angular homotopy hypothesis, via full-rank carrier covectors. -/
def Dual (i : Fin (J + 1)) (p : ℝ) : Prop :=
  ∀ k, s.slot k = i → ∃ v : Vec w.Sym, (∀ j k', A.Indep k' (v j)) ∧
    (∀ j, ‖v j‖ ≤ Real.exp p) ∧
    ∀ k', s.slot k' = i → v ⬝ᵥ s.wave k' = if k' = k then 1 else 0

end Score

/-! ## Static label/angle and carrier data shared across time schedules

Two views of labels and waves:
* `Score`: labels, angles and time, fields in the world symbol ring.
* `Banner`: labels and angles, ordinary static functions, with parallel definitions
  of the relevant invariants. Thus launch constructions do not need a time region
  or budget already fixed.

Given world rates loose enough for a banner (`Fits`), the banner furnishes
a score there, and static hypotheses can be read as symbol hypotheses
(see Fit). `Banner.diag` for the chosen depth is then also `Score.diag`.
-/

section

/-- One set of spatial and angular data common to possibly many solves. Awards
a score on any fitting world. -/
structure Banner (I : Type) (J : ℕ) where
  W : Set AsymptoticVector3
  dx : AsymptoticVector3
  da : I → 𝓡
  slot : I → Fin (J + 1)
  ell : Fin (J + 2) → 𝓡
  theta : AsymptoticVector3 → I → 𝓡
  grad : I → AsymptoticVector3 → AsymptoticVector3
  core : Set AsymptoticVector3
  gate : Fin (J + 1) → (I → 𝓡) → Set (AsymptoticVector3 × (I → 𝓡))

namespace Banner

/-- Static domain type. -/
abbrev Z (I : Type) := AsymptoticVector3 × (I → 𝓡)

/-- Angle unit. -/
def e (k : I) : Z I := (0, Pi.single k 1)

variable (b : Banner I J)

def S : Set (Z I) := b.W ×ˢ univ

def cap (z : Z I) : Z I := (b.dx * z.1, b.da * z.2)

omit [Fintype I] [DecidableEq I] in
lemma cap_linear : IsLinearMap 𝓡 b.cap :=
  ⟨fun _ _ => Prod.ext (mul_add ..) (mul_add ..),
    fun _ _ => Prod.ext (mul_smul_comm ..) (mul_smul_comm ..)⟩

def dirs : Set (Z I) := {z | ‖b.cap z‖ ≤ 1}

def xdirs : Set AsymptoticVector3 := {x | ‖b.dx * x‖ ≤ 1}

def Lift (k : I) (D : Set AsymptoticVector3) : Prop :=
  ∃ a : AsymptoticVector3 → 𝓡, RegularOn a (D ∩ b.W) ∧
    (∀ x ∈ D ∩ b.W, b.theta x k - a x ∈ cInt) ∧
    ∀ x ∈ D ∩ b.W, ∀ j, b.grad k x j = dirDerivWithin univ (asymptoticUnitVec j) a x

/-- Just the gate conditions of Banner.OK. -/
structure Gates (b : Banner I J) : Prop where
  shift {i a x θ} : x ∈ b.W → (x, θ) ∈ b.gate i a → ∀ k, b.slot k ≠ i → a k = 0
  gate (i a) : IsOpen (b.gate i a ∩ b.S)
  cylinder {i a x θ θ'} : x ∈ b.W → (x, θ) ∈ b.gate i a →
    (∀ k, b.slot k < i → θ' k = θ k) → (x, θ') ∈ b.gate i a

/-- Stability also under slight changes to earlier angles and spatial coordinates. -/
def Stable (b : Banner I J) (r : ℝ) : Prop :=
  ∀ ⦃x y θ θ' i a⦄, x ∈ b.W → (x, θ) ∈ b.gate i a →
    ‖y - x‖ ≤ r → (∀ k, b.slot k < i → ‖θ' k - θ k‖ ≤ r) → (y, θ') ∈ b.gate i a

structure OK : Prop extends b.Gates where
  dx (i) : 0 < b.dx i
  da (k) : 0 < b.da k
  w_add {x y} : x ∈ b.W → ‖b.dx * y‖ < 1 → x + y ∈ b.W
  ne : b.W.Nonempty
  lift (k) : ∃ D : ℕ → Set AsymptoticVector3, b.W ⊆ ⋃ n, D n ∧
    ∀ n, OpenRep (D n) ∧ b.Lift k (D n)
  reg (k) : RegularOn (b.grad k) b.W
  jet (k) : ∃ C, ∀ x ∈ b.W, JetBound b.xdirs (b.grad k) x C
  ell (n) : 0 < b.ell n
  core : IsOpen (b.W \ b.core)

/-- Depth diagonal scale. -/
def diag (d : 𝓡) (j : Fin 3) : 𝓡 := if j = 2 then (d ^ 3)⁻¹ else 1

theorem diag_one (j) : diag 1 j = 1 := by simp [diag]

theorem diag_bound {d} (hd : 1 ≤ ‖d‖) (j) : ‖diag d j‖ ≤ 1 := by
  unfold diag
  split
  · simpa only [norm_inv, norm_pow] using inv_le_one_of_one_le₀ (one_le_pow₀ hd (n := 3))
  · exact (norm_one).le

/-- Budget for the fast part of the cell derivative. -/
structure Fast (d : 𝓡) (i : Fin (J + 1)) (p : ℝ) : Prop where
  nn : 0 ≤ p
  own (k j) : b.slot k = i → ∀ x ∈ b.W,
    ‖b.ell i.castSucc * diag d j‖ * ‖b.grad k x j‖ * ‖b.da k‖ ≤ Real.exp p

/-- Budget for the difference from the fast derivative, at given label rates. -/
structure Slow (dx : AsymptoticVector3) (d : 𝓡) (i : Fin (J + 1)) (gap : ℝ) : Prop where
  pos : 0 < gap
  label (j) : ‖b.ell i.castSucc * diag d j * dx j‖ ≤ Real.exp (-gap)
  earlier (k j) : b.slot k < i → ∀ x ∈ b.W,
    ‖b.ell i.castSucc * diag d j‖ * ‖b.grad k x j‖ * ‖b.da k‖ ≤ Real.exp (-gap)

/-- Static Nice scalar (independent of time). -/
structure Nice (f : Z I → 𝓡) : Prop where
  reg : RegularOn f b.S
  loops (k) : ∀ p ∈ b.S, f (p + e k) = f p
  jet : ∃ C, ∀ p ∈ b.S, JetBound b.dirs f p C

def Seal (f : Z I → 𝓡) : Prop :=
  ∀ p ∈ b.S, p.1 ∉ b.core → f p = 0

def Gated (f : Z I → 𝓡) : Prop :=
  ∀ p ∈ b.S, ∀ i a, p ∈ b.gate i a → f (p.1, p.2 + a) = f p

def Early (n : Fin (J + 2)) (f : Z I → 𝓡) : Prop :=
  ∀ x ∈ b.W, ∀ θ θ', (∀ k, (b.slot k).castSucc < n → θ k = θ' k) →
    f (x, θ) = f (x, θ')

def angles (i : Fin (J + 1)) : Finset I := {k | b.slot k = i}

def avgOne (k : I) (f : Z I → 𝓡) : Z I → 𝓡 :=
  fun p => intervalIntegral 0 1 fun t => f (p + t • e k)

def avg (i : Fin (J + 1)) (f : Z I → 𝓡) : Z I → 𝓡 :=
  (b.angles i).toList.foldr avgOne f

/-- Static scalar launch amplitude for a slot. -/
structure Voice (i : Fin (J + 1)) (f : Z I → 𝓡) : Prop extends b.Nice f where
  compact : b.Seal f
  gated : b.Gated f
  early : b.Early i.succ f
  mean : ∀ p ∈ b.S, b.avg i f p = 0

variable (w : World I)

/-- Banner fits a world of no better spatial rate. -/
structure Fits : Prop extends ok : b.OK where
  world : w.OK
  W : w.W = b.W
  rates (i) : ‖b.dx i‖ ≤ ‖w.dx i‖
  angles : w.da = b.da

theorem dx_le {x y : AsymptoticVector3} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) (v) :
    ‖x * v‖ ≤ ‖y * v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    le_trans ?_ (norm_le_pi_norm (y * v) i)
  simpa [norm_mul] using (mul_le_mul_of_nonneg_right (h i) (norm_nonneg (v i)))

theorem dx_lower {x : AsymptoticVector3} {d : ℝ} (hd : 0 < d)
    (h : ∀ i, d ≤ ‖x i‖) (v : AsymptoticVector3) :
    ‖v‖ ≤ ‖x * v‖ / d := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (le_div_iff₀' hd).mpr (le_trans ?_ (norm_le_pi_norm (x * v) i))
  simpa [norm_mul] using (mul_le_mul_of_nonneg_right (h i) (norm_nonneg (v i)))

end Banner

/-- Rendering static amplitudes on a world. -/
def World.printZ (w : World I) (f : Banner.Z I → 𝓡) : w.Sym := w.write fun p => f p.2

def Banner.score (b : Banner I J) (w : World I) (d : 𝓡) : Score w J where
  slot := b.slot
  ell := b.ell
  d0 := d
  phase := ⟨b.theta, fun k j => w.printZ fun z => b.grad k z.1 j⟩
  core := b.core
  gate := b.gate

end

/-! ## Scalar pulses -/

namespace Banner

/-- Static launch amplitudes, one per slot. -/
abbrev Choir (I : Type) (J : ℕ) := Fin (J + 1) → Z I → 𝓡

variable (b : Banner I J)

def Voices (m : Choir I J) (n : Fin (J + 2)) : Prop :=
  ∀ i, i.castSucc < n → b.Voice i (m i)

structure Loud (m : Choir I J) (n : Fin (J + 2)) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  voices : b.Voices m n
  bound : ∀ i, i.castSucc < n → ∀ z ∈ b.S, ‖m i z‖ ≤ M

/-- Launch pulse before section evaluation; padding by zero outside. -/
def chord (m : Choir I J) (n : Fin (J + 2)) : Z I → 𝓡 :=
  b.S.indicator fun z => ∑ i with i.castSucc < n, b.ell i.castSucc * m i z

def total (seed : AsymptoticVector3 → 𝓡) (m : Choir I J) (n : Fin (J + 2)) (z : Z I) : 𝓡 :=
  seed z.1 + b.chord m n z

/-- Horizontal prices for slot i. -/
structure Mast (i : Fin (J + 1)) (P : ℝ) : Prop where
  label (j) : j ≠ 2 → ‖b.ell i.castSucc * b.dx j‖ ≤ P
  wave (k j) : b.slot k ≤ i → j ≠ 2 → ∀ x ∈ b.W,
    ‖b.ell i.castSucc * b.grad k x j‖ * ‖b.da k‖ ≤ P

end Banner

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
