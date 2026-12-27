module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Control

/-!
# Profiles for long relays

Numerical geometry, in the convention of physical leaf units.
This file specifies only the properties we need. See SpecBuild
for the recipe.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open P3.Stars P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

def unitHeight (T : ℝ) := 4 * b₀ / (3 * T)

/-- Coarse mass bound. -/
def cap := 1000000 * b₀

/-- Endpoint majorant. -/
def slope (T x : ℝ) := unitHeight T * (1 + 10 * Real.exp (-x))

inductive Job | head | tail | exit
deriving Fintype, DecidableEq

def excess (T : ℝ) (j : Job) := if j = .exit then 1 else T⁻¹ ^ 2

/-- Narrower spoke covering a branch-window B near attachment
times [a,b]. The attachment's spoke is W. -/
structure FineGuard (T : ℝ) (B W : Window) (a b : ℝ) (m U : Window) : Prop where
  le : m ≤ U
  lower : b₀ * (1 + T⁻¹ ^ 2) ≤ m.mass
  error : T * (m.mass - b₀) ≤ cap * (T⁻¹ + (b-a))
  guard {x y} : x ∈ Set.Icc (a - T⁻¹) (b + T⁻¹) →
    0 < W x → 0 < B y → Real.exp (-y) * W x + B y ≤ m (x+y)

lemma FineGuard.mass {T a b : ℝ} {B W m U : Window} (h : FineGuard T B W a b m U) :
    b₀ ≤ m.mass :=
  (le_mul_of_one_le_right b₀_pos.le (le_add_of_nonneg_right (sq_nonneg _))).trans h.lower

/-- Geometry at a single horizon. -/
structure Profile (T : ℝ) where
  W : Job → Window
  F : Window
  V : Window
  Y : Window
  headBin : ℝ → ℝ → Window
  tailBin : ℝ → ℝ → Window
  head_mono {a b a' b'} : a' ≤ a → b ≤ b' → headBin a b ≤ headBin a' b'
  tail_mono {a b a' b'} : a' ≤ a → b ≤ b' → tailBin a b ≤ tailBin a' b'
  F_spec {x} : 0 < F x →
    x ∈ Set.Icc (0.08*T) (T - 20) ∧
    F x ≤ unitHeight T * (1 - 2 * Real.exp (-x))
  V_bound (x) : V x ≤ unitHeight T * 1000
  V_spec {x} : 0 < V x → x ∈ Set.Icc (2*T - 3) (5*T + 2)
  V_plateau {x} : x ∈ Set.Icc (2*T - 2) (5*T + 1) → unitHeight T ≤ V x
  Y_spec {x} : 0 < Y x → x ∈ Set.Icc (2*T - 1) (4.04*T + 1)
  Y_mass : b₀ ≤ Y.mass
  Y_cap : Y.mass ≤ cap
  V_cap : V.mass ≤ cap
  W_mass (j) : (W j).mass = b₀ * (1 + excess T j)

  head_spec {x} : 0 < W .head x → x ∈ Set.Icc (0.01*T) (0.03*T)
  tail_spec {x} : 0 < W .tail x → x ∈ Set.Icc (0.08*T) (0.93*T)
  exit_spec {x} : 0 < W .exit x → x ∈ Set.Icc (-2*T) (-2*T + 0.25)
  head_hi (x) : W .head x ≤ unitHeight T * 40
  tail_hi (x) : W .tail x ≤ unitHeight T * 0.9
  probe_head {a b} : 2*T - 4 ≤ a → a ≤ b → b ≤ 4*T + 1 →
    FineGuard T (W .head) V a b (headBin a b) Y
  probe_tail {a b} : 2*T - 1 ≤ a → a ≤ b → b ≤ 4.04*T + 1 →
    FineGuard T (W .tail) Y a b (tailBin a b) V
  end_tail {a b} : 0.01*T ≤ a → a ≤ b → b ≤ 0.03*T →
    FineGuard T (W .tail) (W .head) a b (tailBin a b) F
  entrance {x y} : 2.05*T ≤ x →
    Real.exp (x-y) * V x + V y ≤ slope T (y-x)
  exit_rev {x} : 0 < W .exit x → Real.exp x * W .exit x ≤ V (-x)
  exit {x y} : 0 < W .exit x → y ∈ Set.Icc (-0.1) (T + 0.1) →
    Real.exp (x-y) * W .exit x + slope T y ≤ V (y-x)


/-- A controlled profile schedule for all sufficiently large horizons. -/
structure Curve where
  threshold : ℝ
  large : 1000000 ≤ threshold
  profile (T : ℝ) (h : threshold ≤ T) : Profile T
  ctl_head : Window.Control (fun t : Set.Ici threshold => t.val)
    (fun t => (profile t t.property).W .head)
  ctl_tail : Window.Control (fun t : Set.Ici threshold => t.val)
    (fun t => (profile t t.property).W .tail)
  ctl_exit : Window.Control (fun t : Set.Ici threshold => t.val)
    (fun t => (profile t t.property).W .exit)
  ctl_V : Window.Control (fun t : Set.Ici threshold => t.val)
    (fun t => (profile t t.property).V)
  ctl_Y : Window.Control (fun t : Set.Ici threshold => t.val)
    (fun t => (profile t t.property).Y)
  ctl_headBin {I : Type} (T : I → ℝ) (h : ∀ i, threshold ≤ T i)
      {a b : I → ℝ} : Lin T a → Lin T b →
    Window.Control T (fun i => (profile _ (h i)).headBin (a i) (b i))
  ctl_tailBin {I : Type} (T : I → ℝ) (h : ∀ i, threshold ≤ T i)
      {a b : I → ℝ} : Lin T a → Lin T b →
    Window.Control T (fun i => (profile _ (h i)).tailBin (a i) (b i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
