module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Dynamics near pin tangency

APIs:

* Pin detuning device: a finite-dimensional shooting problem. This uses a
  minimum-type reading (**Xa1.3**) instead of the normal-form-chart reading of
  **Ib1.1**. Supplies the useful exact displacement of a shot without constructing
  an E pin bridge chart.
* Wrap theorem: weak-*plus* comparisons to slowly varying (or fixed)
  tangencies, as in **Xd2**. See implementation for a finite cyclic
  alternative to the center graph. Same underlying center reduction:
  transverse control from frozen hyperbolicity, center comparison by contact,
  saddle sign via derivative of frequency.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

set_option autoImplicit false

open Bichar Filter Set Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise

/-- A device locates the mark near a given pin phase. -/
structure Device where
  dir : V 3
  seed : Phase
  radius : ℝ

namespace Device

def ball (D : Device) := Metric.closedBall (D.seed, (0 : ℝ)) D.radius

/-- Residual: shoot for spatial translation with a specified frequency ratio `k`. -/
def residual (D : Device) (g : Met) (P k : ℝ) (w : Phase × ℝ) : Phase × ℝ :=
  (ray g 0 w.1 P - (w.1.1 + w.2 • D.dir, k • w.1.2), rad w.1.2 - 1)

/-- The shot, if unique. -/
def shot (D : Device) (g : Met) (P k : ℝ) : Phase × ℝ :=
  Classical.epsilon fun w => w ∈ D.ball ∧ D.residual g P k w = 0

def state (D : Device) (g : Met) (P : ℝ) : Phase := (D.shot g P 1).1

/-- The detuning reading. -/
def read (D : Device) (g : Met) (P : ℝ) : ℝ := (D.shot g P 1).2

/-- Distinguished unit-frequency-change vector. -/
def axis (D : Device) (g : Met) (P : ℝ) : Phase := deriv (D.shot g P) 1 |>.1

/-- Positive for centered devices at tangency; when armed the shot
drift has second derivative minus this number at `k=1`. -/
def shape (D : Device) (g : Met) (P : ℝ) : ℝ :=
  taut (D.state g P) (D.axis g P) / ((D.state g P).2 ⬝ᵥ D.dir)

/-- Normalized scale for the log gain law (`2 √scale` to leading order).
Use this in place of the manuscript's normal-form detuning. -/
def scale (D : Device) (g : Met) (P : ℝ) : ℝ := D.read g P / (2 * D.shape g P)

/-- Regular device working inside `U`; the device domain (all trials
from `ball`) stays inside, and the shot is an isolated regular zero. -/
structure Armed (D : Device) (g : Met) (P k : ℝ) (U : Set (V 4)) : Prop where
  through : ∀ w ∈ D.ball, Through g (interior U) 0 w.1 P
  inside : D.shot g P k ∈ interior D.ball
  solves : D.residual g P k (D.shot g P k) = 0
  unique : ∀ w ∈ D.ball, D.residual g P k w = 0 → w = D.shot g P k
  sign : (D.shot g P k).1.2 ⬝ᵥ D.dir < 0
  invertible : (fderiv ℝ (D.residual g P k) (D.shot g P k)).IsInvertible

/-- Centered device has zero detuning and prescribed pin. -/
structure Centered (D : Device) (g : Met) (P : ℝ) (U : Set (V 4)) (e : Phase) : Prop
    extends Armed D g P 1 U where
  state_eq : D.state g P = e
  read_zero : D.read g P = 0

variable {D : Device} {g : Met} {P k : ℝ} {U V : Set (SmoothBranching.V 4)} {e : Phase}

lemma Armed.mono (h : D.Armed g P k U) (hUV : U ⊆ V) : D.Armed g P k V :=
  { h with
    through := fun w hw =>
      ⟨(h.through w hw).lives, fun t ht => interior_mono hUV ((h.through w hw).mem t ht)⟩ }

lemma Centered.mono (h : D.Centered g P U e) (hUV : U ⊆ V) : D.Centered g P V e :=
  { h.toArmed.mono hUV with state_eq := h.state_eq, read_zero := h.read_zero }

lemma Armed.path (h : D.Armed g P k U) :
    Through g (interior U) 0 (D.shot g P k).1 P :=
  h.through _ (interior_subset h.inside)

lemma Armed.unit (h : D.Armed g P k U) :
    rad (D.shot g P k).1.2 = 1 :=
  sub_eq_zero.mp (congrArg Prod.snd h.solves)

lemma Armed.endpoint (h : D.Armed g P k U) :
    ray g 0 (D.shot g P k).1 P =
      ((D.shot g P k).1.1 + (D.shot g P k).2 • D.dir, k • (D.shot g P k).1.2) :=
  sub_eq_zero.mp (congrArg Prod.fst h.solves)

lemma Armed.path_state (h : D.Armed g P 1 U) :
    Through g (interior U) 0 (D.state g P) P := h.path

lemma Armed.endpoint_state (h : D.Armed g P 1 U) :
    ray g 0 (D.state g P) P =
      ((D.state g P).1 + D.read g P • D.dir, (D.state g P).2) := by
  simpa only [one_smul, state, read] using h.endpoint

lemma Armed.sign_state (h : D.Armed g P 1 U) :
    (D.state g P).2 ⬝ᵥ D.dir < 0 := h.sign

lemma Armed.unit_state (h : D.Armed g P 1 U) :
    rad (D.state g P).2 = 1 := h.unit

lemma read_eq_scale_mul (h : D.shape g P ≠ 0) :
    D.read g P = D.scale g P * (2 * D.shape g P) :=
  (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h)).symm

end Device

class DeviceAPI : Prop where
  exists_centered {g : Met} {P : ℝ} {K : Set (V 3)} {e : Phase}
    (ht : Tangency g P K e) {U : Set (V 4)} (hU : Through g (interior U) 0 e P)
    (v : V 3) (hv : e.2 ⬝ᵥ v < 0) :
    ∃ D : Device, D.dir = v ∧ D.seed = e ∧ D.Centered g P U e
  persists {D : Device} {g : Met} {P k : ℝ} {U : Set (V 4)}
    (h : D.Armed g P k U)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Pi ki : ι → ℝ}
    (hg : Plus l gi (fun _ => Corr.unit) g (interior U))
    (hP : Tendsto Pi l (𝓝 P)) (hk : Tendsto ki l (𝓝 k)) :
    (∀ᶠ i in l, D.Armed (gi i) (Pi i) (ki i) U) ∧
      Tendsto (fun i => D.shot (gi i) (Pi i) (ki i)) l (𝓝 (D.shot g P k))
  persists_le {D : Device} {g : Met} {P k : ℝ} {U : Set (V 4)}
    (h : D.Armed g P k U)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Pi ki : ι → ℝ}
    (hg : Plus l gi (fun _ => Corr.unit) g (interior U))
    (hP : Tendsto Pi l (𝓝 P)) (hk : Tendsto ki l (𝓝 k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ w ∈ D.ball,
      dist w (D.shot (gi i) (Pi i) (ki i)) ≤ C * ‖D.residual (gi i) (Pi i) (ki i) w‖
  tends_shot {D : Device} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → Met} {P k : E → ℝ} {x : E} {U : Set (V 4)}
    (h : D.Armed (g x) (P x) (k x) U)
    {ι : Type} {l : Filter ι} {gi : ι → E → Met} {Pi ki : ι → E → ℝ}
    {n : ℕ} (hn : 1 ≤ n)
    (hs : ∀ y ∈ interior U, ∀ᶠ z in 𝓝 (x, y), Sliced (g z.1 z.2))
    (hsi : ∀ y ∈ interior U, ∀ᶠ z in l ×ˢ 𝓝 (x, y), Sliced (gi z.1 z.2.1 z.2.2))
    (hg : ∀ y ∈ interior U,
      TendsCAt (n + 1) l (fun i => Function.uncurry (gi i)) (Function.uncurry g) (x, y))
    (hP : TendsCAt n l Pi P x) (hk : TendsCAt n l ki k x) :
    TendsCAt n l (fun i t => D.shot (gi i t) (Pi i t) (ki i t))
      (fun t => D.shot (g t) (P t) (k t)) x
  cd_shot {D : Device} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → Met} {P k : E → ℝ} {x : E} {U : Set (V 4)}
    (h : D.Armed (g x) (P x) (k x) U)
    {n : ℕ} (hn : 1 ≤ n)
    (hs : ∀ y ∈ interior U, ∀ᶠ z in 𝓝 (x, y), Sliced (g z.1 z.2))
    (hg : ∀ y ∈ interior U, ContDiffAt ℝ (n + 1) (Function.uncurry g) (x, y))
    (hP : ContDiffAt ℝ n P x) (hk : ContDiffAt ℝ n k x) :
    ContDiffAt ℝ n (fun t => D.shot (g t) (P t) (k t)) x
  fderiv_read {D : Device} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → Met} {P : E → ℝ} {x : E} {U : Set (V 4)}
    (h : D.Armed (g x) (P x) 1 U)
    (hs : ∀ y ∈ interior U, ∀ᶠ z in 𝓝 (x, y), Sliced (g z.1 z.2))
    (hg : ∀ y ∈ interior U, ContDiffAt ℝ 2 (Function.uncurry g) (x, y))
    (hP : ContDiffAt ℝ 1 P x) (v : E) :
    let e := D.state (g x) (P x)
    (e.2 ⬝ᵥ D.dir) * fderiv ℝ (fun t => D.read (g t) (P t)) x v =
      taut e (fderiv ℝ (fun t => ray (g t) 0 e (P t)) x v)
  axis_fixed {D : Device} {g : Met} {P : ℝ} {U : Set (V 4)}
    (h : D.Armed g P 1 U) :
    phaseD (pRay g) 0 (D.state g P) P (D.axis g P) = D.axis g P
  axis_gain {D : Device} {g : Met} {P : ℝ} {U : Set (V 4)}
    (h : D.Armed g P 1 U) :
    fderiv ℝ (fun z => mult g 0 z P) (D.state g P) (D.axis g P) = -1
  persists_shape {D : Device} {g : Met} {P : ℝ} {U : Set (V 4)}
    (h : D.Armed g P 1 U)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Pi : ι → ℝ}
    (hg : Plus l gi (fun _ => Corr.unit) g (interior U))
    (hP : Tendsto Pi l (𝓝 P)) :
    Tendsto (fun i => D.axis (gi i) (Pi i)) l (𝓝 (D.axis g P)) ∧
      Tendsto (fun i => D.shape (gi i) (Pi i)) l (𝓝 (D.shape g P))
  shape_pos {D : Device} {g : Met} {P : ℝ} {U : Set (V 4)} {K : Set (V 3)} {e : Phase}
    (h : D.Centered g P U e) (ht : Tangency g P K e) :
    0 < D.shape g P
  cd_shape {D : Device} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → Met} {P : E → ℝ} {x : E} {U : Set (V 4)}
    (h : D.Armed (g x) (P x) 1 U)
    {n : ℕ}
    (hs : ∀ y ∈ interior U, ∀ᶠ z in 𝓝 (x, y), Sliced (g z.1 z.2))
    (hg : ∀ y ∈ interior U, ContDiffAt ℝ (n + 2) (Function.uncurry g) (x, y))
    (hP : ContDiffAt ℝ (n + 1) P x) :
    ContDiffAt ℝ n (fun t => D.shape (g t) (P t)) x

namespace Tangency
export DeviceAPI (exists_centered)
end Tangency

namespace Device.Armed
export DeviceAPI (persists tends_shot cd_shot fderiv_read axis_fixed axis_gain
  persists_le persists_shape cd_shape)

variable [DeviceAPI] {D : Device}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {g : E → Met} {P : E → ℝ} {x : E} {U : Set (V 4)}
  (h : D.Armed (g x) (P x) 1 U)
  {n : ℕ} (hn : 1 ≤ n)
  (hs : ∀ y ∈ interior U, ∀ᶠ z in 𝓝 (x, y), Sliced (g z.1 z.2))
  (hg : ∀ y ∈ interior U, ContDiffAt ℝ (n + 1) (Function.uncurry g) (x, y))
  (hP : ContDiffAt ℝ n P x)
include h hs

include hn hg hP in
lemma cd_state : ContDiffAt ℝ n (fun t => D.state (g t) (P t)) x :=
  (h.cd_shot (k := fun _ => 1) hn hs hg hP contDiffAt_const).fst

include hn hg hP in
lemma cd_read : ContDiffAt ℝ n (fun t => D.read (g t) (P t)) x :=
  (h.cd_shot (k := fun _ => 1) hn hs hg hP contDiffAt_const).snd

lemma cd_scale
    (hg : ∀ y ∈ interior U, ContDiffAt ℝ (n + 2) (Function.uncurry g) (x, y))
    (hP : ContDiffAt ℝ (n + 1) P x) (hshape : D.shape (g x) (P x) ≠ 0) :
    ContDiffAt ℝ n (fun t => D.scale (g t) (P t)) x := by
  have hr := h.cd_read (n := n + 1) (Nat.succ_pos _) hs
    (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hg)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hP)
  exact (hr.of_le (by exact_mod_cast Nat.le_succ n)).div
    (contDiffAt_const.mul (h.cd_shape hs hg hP)) (mul_ne_zero two_ne_zero hshape)

end Device.Armed

namespace Device.Centered
export DeviceAPI (shape_pos)
end Device.Centered

/-- One frozen tangency limit. K the cage constraint.
Lite convergence on the cage, Plus near the pin only. -/
structure RefLimit (g : Hy Met) (L : Hy ℝ) (c : Hy Corr) (K : Set (V 3))
    (g₀ : Met) (L₀ : ℝ) (e : Phase) : Prop where
  setup : Setup g₀ L₀ K
  tangency : Tangency g₀ L₀ K e
  tends : Tendsto @L uf (𝓝 L₀)
  lite : ∃ U, cage K ⊆ U ∧ Lite uf @g g₀ U
  plus : ∃ V, (∀ t, Through g₀ V 0 e t) ∧ Plus uf @g @c g₀ V

/-- Slowly changing weak-plus tracking of frozen tangencies.
Steps of length L, an integral number of steps per actual period P.
Requires tangency comparisons locally with respect to *all*
translated windows; use e.g. when translated models move slowly
around a compact standard family, or compare to one fixed repeated
tangency (Xd2). -/
structure Wrap (g : Hy Met) (P : Hy ℝ) (K : Set (V 3)) (c : Hy Corr) (L : Hy ℝ) : Prop where
  setup : Ev (Setup g P K)
  period : Ev (c.shift P = c)
  periods : Ev (∃ n : ℕ, n * L = P)
  frozen : ∀ i : Hy ℤ, ∃ g₀ L₀ e, RefLimit (shift (i * L) g) L (c.shift (i * L)) K g₀ L₀ e

class WrapAPI : Prop where
  crossing {g : Hy Met} {P : Hy ℝ} {K : Set (V 3)} {c : Hy Corr} {L : Hy ℝ}
    (h : Wrap g P K c L) : Ev (Crossing g P K)
  order {g : Hy Met} {P : Hy ℝ} {K : Set (V 3)} {c : Hy Corr} {L : Hy ℝ}
    (h : Wrap g P K c L) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x y, Up g P K x → Trapped g K y →
      dist x.1 y.1 ≤ C * taut x (y - x))
  exists_root {g : Hy Met} {P : Hy ℝ} {K : Set (V 3)} {c : Hy Corr} {L : Hy ℝ}
    (h : Wrap g P K c L) : Ev ((∃ x, Trapped g K x) → ∃ x, Root g P K x)
  hyper {g : Hy Met} {P : Hy ℝ} {K : Set (V 3)} {c : Hy Corr} {L : Hy ℝ}
    (h : Wrap g P K c L) : Ev (∀ x, Root g P K x → HyperSide g P x)

namespace Wrap
export WrapAPI (crossing order exists_root hyper)
end Wrap

namespace Device

/-- Bridge in the split case: interpolate the shot continuously to
the split upper orbit by varying its frequency ratio. -/
structure Bridge (D : Device) (g : Met) (P : ℝ) (K : Set (V 3)) (e : Phase) : Prop where
  split : Split g P K e
  armed : ∀ k ∈ Icc 1 (mult g 0 e P)⁻¹, D.Armed g P k (cage K)
  cont : ContinuousOn (D.shot g P) (Icc 1 (mult g 0 e P)⁻¹)
  pos : ∀ k ∈ Ico 1 (mult g 0 e P)⁻¹, 0 < (D.shot g P k).2
  last : D.shot g P (mult g 0 e P)⁻¹ = (e, 0)

/-- Sign test. Strictly negative gives true clearing. -/
structure Signed (D : Device) (g : Met) (P : ℝ) (K : Set (V 3)) : Prop where
  neg : D.read g P < 0 → ¬ ∃ e, Trapped g K e
  zero : D.read g P = 0 → Tangency g P K (D.state g P)
  pos : 0 < D.read g P → ∃ e, D.Bridge g P K e

end Device

class SignAPI : Prop where
  signed {g : Hy Met} {P : Hy ℝ} {K : Set (V 3)} {g₀ : Met} {P₀ : ℝ} {e : Phase}
    {D : Device}
    (hD : D.Centered g₀ P₀ (cage K) e)
    (hs₀ : Setup g₀ P₀ K)
    (ht : Tangency g₀ P₀ K e)
    (hs : Ev (Setup g P K))
    (hP : Tendsto @P uf (𝓝 P₀))
    {U : Set (V 4)} (hU : cage K ⊆ U)
    (hg : Plus uf @g (fun _ => Corr.unit) g₀ U) :
    Ev (D.Signed g P K)
  offset_limit {g : Hy Met} {P : Hy ℝ} {K : Set (V 3)} {g₀ : Met} {P₀ : ℝ} {e : Phase}
    {D : Device}
    (hD : D.Centered g₀ P₀ (cage K) e)
    (hs₀ : Setup g₀ P₀ K)
    (ht : Tangency g₀ P₀ K e)
    (hs : Ev (Setup g P K))
    (hP : Tendsto @P uf (𝓝 P₀))
    {U : Set (V 4)} (hU : cage K ⊆ U)
    (hg : Plus uf @g (fun _ => Corr.unit) g₀ U)
    {f : Hy Phase} (hf : Ev (Split g P K f)) :
    let v := Real.sqrt (2 / D.shape g₀ P₀) • D.axis g₀ P₀
    taut e v < 0 ∧
      Tendsto (fun [_i : UIdx] => (Real.sqrt (D.read g P))⁻¹ • (f - D.state g P)) uf (𝓝 v)

lemma SignAPI.offset [SignAPI]
    {g : Hy Met} {P : Hy ℝ} {K : Set (V 3)} {g₀ : Met} {P₀ : ℝ} {e : Phase}
    {D : Device}
    (hD : D.Centered g₀ P₀ (cage K) e)
    (hs₀ : Setup g₀ P₀ K)
    (ht : Tangency g₀ P₀ K e)
    (hs : Ev (Setup g P K))
    (hP : Tendsto @P uf (𝓝 P₀))
    {U : Set (V 4)} (hU : cage K ⊆ U)
    (hg : Plus uf @g (fun _ => Corr.unit) g₀ U)
    {f : Hy Phase} (hf : Ev (Split g P K f)) :
    ∃ v : Phase, taut e v < 0 ∧
      Tendsto (fun [_i : UIdx] => (Real.sqrt (D.read g P))⁻¹ • (f - D.state g P)) uf (𝓝 v) :=
  ⟨_, offset_limit hD hs₀ ht hs hP hU hg hf⟩

namespace Device.Centered
export SignAPI (signed offset_limit offset)
end Device.Centered

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin
