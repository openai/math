module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Basic

/-!
# Orders of growth in [V], Chapter J

[V] J differentiates twice with a large frequency K and controls the
jets by polynomial bounds in K. In particular we need estimates on
distribution-valued jets, in two flavors:

* polynomial against oscillatory tests,
* sharp against slowly varying tests.

`Bound K U c a` is a symbol bound of order K^a at frequency cap K^c,
and `WBound K U c a` its weak analogue: against tests of order K^b
at the cap, pairings are of order K^(a+b). Subpower losses throughout.
Use caps c=1 (oscillatory) and c=0 (slow). The `Poly`/`Tiny` variants
mean some/all orders respectively at c=1.

We simulate these variations by finite differences on cubes. `CubePoly`
and `CubeWPoly` bound these differences for every partial variation
including order zero. We use two indices: `ℋ` is the large-frequency
sequence; inside it, `𝒲` is a sequence representing a weak limit.
`WBound` estimates that limit, not its approximants.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak

open MeasureTheory

section

variable {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Bound (K : Scale) (U : Set E) (c a : ℝ) (f : ℋ (E → V)) : Prop where
  smooth : Ev (COn ⊤ f U)
  sym : ∀ x : ℋ E, Ev (x ∈ U) → K.g.Sym ⊤ f x (fun _ => K.val ^ c) (K.val ^ a)

def Poly (K : Scale) (U : Set E) (f : ℋ (E → V)) : Prop :=
  ∃ a, Bound K U 1 a f

def Tiny (K : Scale) (U : Set E) (f : ℋ (E → V)) : Prop :=
  ∀ a, Bound K U 1 a f

variable [MeasureSpace E]

structure WBound (K : Scale) (U : Set E) (c a : ℝ) (u : ℋ (𝒲 (E → V))) : Prop where
  valid : Ev (Valid U u)
  test {b : ℝ} {φ : ℋ (E → ℝ)} :
    Ev (Test U φ) → Bound K Set.univ c b φ → K.Bd (a+b) (pair u φ)

def WPoly (K : Scale) (U : Set E) (u : ℋ (𝒲 (E → V))) : Prop :=
  ∃ a, WBound K U 1 a u

def WTiny (K : Scale) (U : Set E) (u : ℋ (𝒲 (E → V))) : Prop :=
  ∀ a, WBound K U 1 a u

end

section patches

variable {E : Type} [TopologicalSpace E] {x : E}

/-- Filter for "on sufficiently small open patches near x". -/
def patches (x : E) : Filter (Set E) :=
  (𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U}

theorem patches_iff {P : Set E → Prop} :
    (∀ᶠ U in patches x, P U) ↔
      ∃ S ∈ 𝓝 x, ∀ U ⊆ S, IsOpen U → P U := by
  rw [patches, eventually_inf_principal, eventually_smallSets]
  rfl

theorem patches_open (x : E) : ∀ᶠ U in patches x, IsOpen U :=
  patches_iff.mpr ⟨_, univ_mem, fun _ _ ho => ho⟩

theorem patches_subset {S : Set E} (h : S ∈ 𝓝 x) : ∀ᶠ U in patches x, U ⊆ S :=
  patches_iff.mpr ⟨_, h, fun _ hi _ => hi⟩

theorem get_patch {P : Set E → Prop} (h : ∀ᶠ U in patches x, P U) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ P U := by
  obtain ⟨_, hs, h⟩ := patches_iff.mp h
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hs
  exact ⟨U, ho, hx, h U hU ho⟩

theorem patches_near {P : Set E → Prop} (h : ∀ᶠ U in patches x, P U) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ U in patches y, P U := by
  obtain ⟨_, hs, h⟩ := patches_iff.mp h
  exact (eventually_eventually_nhds.mpr hs).mono fun _ hy => patches_iff.mpr ⟨_, hy, h⟩

end patches

section

variable {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Scale} {U D : Set E} {c a : ℝ}

variable {f : ℋ (E → V)}

theorem Bound.mono (h : Bound K D c a f) (sub : U ⊆ D) : Bound K U c a f where
  smooth := h.smooth.mono fun hs x hx => hs x (sub hx)
  sym x hx := h.sym x (hx.mono fun h => sub h)

theorem Poly.mono (h : Poly K D f) (sub : U ⊆ D) : Poly K U f :=
  let ⟨_, ha⟩ := h
  ⟨_, ha.mono sub⟩

theorem Tiny.mono (h : Tiny K D f) (sub : U ⊆ D) : Tiny K U f :=
  fun a => (h a).mono sub

variable [MeasureSpace E] {u : ℋ (𝒲 (E → V))}

theorem WBound.mono (h : WBound K D c a u) (sub : U ⊆ D) : WBound K U c a u where
  valid := by
    evt [h.valid] with hv
    exact ⟨fun x hx => hv.smooth x (sub hx),
      fun ht => hv.conv ⟨ht.smooth, ht.compact, ht.supp.trans sub⟩⟩
  test ht hb := h.test (ht.mono fun t => ⟨t.smooth, t.compact, t.supp.trans sub⟩) hb

theorem WPoly.mono (h : WPoly K D u) (sub : U ⊆ D) : WPoly K U u :=
  let ⟨_, ha⟩ := h
  ⟨_, ha.mono sub⟩

theorem WTiny.mono (h : WTiny K D u) (sub : U ⊆ D) : WTiny K U u :=
  fun a => (h a).mono sub

end

/-! ## Finite differences representing two complex directions -/

/-- Center, real or imaginary direction (`none`, `some false`, `some true`). -/
abbrev Slot := Option Bool

/-- Corners of the product, with center `(none, none)`. -/
abbrev Cube (E : Sort*) := Slot → Slot → E

namespace Cube

variable {E : Type*} [Sub E] [SMul ℝ E]

def diff1 (δ : ℝ) (u : Slot → E) : Slot → E
  | none => u none
  | some i => δ⁻¹ • (u (some i) - u none)

/-- Finite derivatives, using `none` to mean order zero on either axis. -/
def diff (δ : ℝ) (u : Cube E) (i j : Slot) : E :=
  diff1 δ (fun r => diff1 δ (u r) j) i

variable [Add E] [SMul ℂ E]

def cdiff1 (δ : ℝ) (u : Slot → E) : E :=
  diff1 δ u (some false) + Complex.I • diff1 δ u (some true)

def left (δ : ℝ) (u : Cube E) : E := cdiff1 δ (fun i => u i none)

def right (δ : ℝ) (u : Cube E) : E := cdiff1 δ (u none)

/-- Mixed finite derivative in complex directions. -/
def beat (δ : ℝ) (u : Cube E) : E :=
  cdiff1 δ (fun i => cdiff1 δ (u i))

/-- Relation between mixed complex and mixed real differences. -/
theorem beat_eq {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    [SMulCommClass ℝ ℂ F] (δ : ℝ) (v : Cube F) :
    beat δ v = (diff δ v false false + Complex.I • diff δ v false true) +
      Complex.I • (diff δ v true false + Complex.I • diff δ v true true) := by
  have h (i : Bool) :
      diff1 δ (fun i => cdiff1 δ (v i)) i = diff δ v i false + Complex.I • diff δ v i true := by
    simp only [diff, diff1, cdiff1]
    rw [add_sub_add_comm, ← smul_sub Complex.I, smul_add, smul_comm _ Complex.I]
  exact congrArg₂ (·+·) (h false) (congrArg _ (h true))

end Cube

/-- We take the finite-difference step much smaller than any fixed negative power.
All corners, not just the center, can be genuine solutions; yet extracting coefficients
obeys exact jet rules modulo negligible errors. -/
structure IsStep (K : Scale) (δ : ℋ ℝ) : Prop where
  positive : Ev (0 < δ)
  negl : K.Negl δ

def CubeModt {V : [Cur] → Type*} [∀ [Cur], Norm V] [∀ [Cur], Sub V]
    [∀ [Cur], SMul ℝ V] (K : Scale) (δ : ℋ ℝ) (u : ℋ (Cube V)) : Prop :=
  ∀ i j, K.Modt (Cube.diff δ u i j)

section

variable {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def CubePoly (K : Scale) (δ : ℋ ℝ) (U : Set E) (u : ℋ (Cube (E → V))) : Prop :=
  ∀ i j, Poly K U (Cube.diff δ u i j)

def CubeWPoly [MeasureSpace E] (K : Scale) (δ : ℋ ℝ) (U : Set E)
    (u : ℋ (𝒲 (Cube (E → V)))) : Prop :=
  ∀ i j, WPoly K U (Cube.diff δ u i j)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
