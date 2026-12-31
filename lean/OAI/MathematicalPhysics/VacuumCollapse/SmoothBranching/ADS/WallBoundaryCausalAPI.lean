module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush

/-!
# Causality up to the reflecting wall

Background toolkit for ADd, ADf, ADl–m and the wall records.
* Basic causal theory (push-up, null geodesics, etc.) even on local pieces
* Global hyperbolicity of a development; splitting into future and past
* The face in a development embeds in the cylinder with causally convex image

The last assertion concerns only the intrinsic causal structure of the face,
and does **not** assert absence of bulk shortcuts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff

/-- Cylinder causal order. -/
def cylLE (x y : cyl) : Prop :=
  Real.arccos (x.2.1 ⬝ᵥ y.2.1) ≤ y.1 - x.1

/-- Cylinder chronological order. -/
def cylLT (x y : cyl) : Prop :=
  Real.arccos (x.2.1 ⬝ᵥ y.2.1) < y.1 - x.1

namespace Wall

variable {M : Mfd 4} (W : Wall M) (U : Set M) (σ : V 3 → M)

/-- Graph time of the rim in the marked cylinder. -/
def cut (q : sph 2) : ℝ :=
  (W.rim σ (Function.invFun (fun x => (W.rim σ x).2) q)).1

/-- Null segment (compactified affine parameter). -/
structure NullSegment (γ : ℝ → Tangent M) : Prop where
  geo : W.h.GeoOn γ (Icc 0 1)
  mem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).base ∈ U
  causal : ∀ t ∈ Icc (0 : ℝ) 1, W.h.IsCausal (γ t)
  null : ∀ t ∈ Icc (0 : ℝ) 1, W.h.normSq (γ t) = 0
  ne : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).vec ≠ 0

/-- A comparison classifying the side of spacetime containing x,
by two real numbers (point time vs. slice time). -/
structure Side (x : M) (t c : ℝ) : Prop where
  future : x ∈ W.h.future U (σ '' disk) ↔ c ≤ t
  past : x ∈ W.h.past U (σ '' disk) ↔ t ≤ c
  chronFuture : x ∈ W.h.chronFuture U (σ '' disk) ↔ c < t
  chronPast : x ∈ W.h.chronPast U (σ '' disk) ↔ t < c
  mem : x ∈ σ '' disk ↔ t = c

class CausalAPI : Prop where
  pushUp {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Local k U) (hk : 30 ≤ k) :
    W.h.PushUp U
  eventually_chron_left {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Local k U) (hk : 30 ≤ k) {x y} :
    W.h.Chron U x y → ∀ᶠ z in 𝓝[U] x, W.h.Chron U z y
  eventually_chron_right {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Local k U) (hk : 30 ≤ k) {x y} :
    W.h.Chron U x y → ∀ᶠ z in 𝓝[U] y, W.h.Chron U x z
  exists_line {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Local k U) (hk : 30 ≤ k) {x} :
    x ∈ U → ∃ p, W.h.Line U p ∧ p 0 = x ∧ ∀ ⦃a b⦄, a < b → W.h.Chron U (p a) (p b)
  exists_nullSegment {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Local k U) (hk : 30 ≤ k) {x y} :
    W.h.Causal U x y → ¬ W.h.Chron U x y → x ≠ y →
    ∃ γ, W.NullSegment U γ ∧ (γ 0).base = x ∧ (γ 1).base = y
  nullSegment_cases {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Local k U) (hk : 30 ≤ k) {γ} :
    W.NullSegment U γ →
    ((∀ t ∈ Icc (0 : ℝ) 1, (γ t).base ∈ W.face U) ∧
      cylLE (W.mark (γ 0).base) (W.mark (γ 1).base)) ∨
    ((∀ t ∈ Ioo (0 : ℝ) 1, (γ t).base ∈ interior U) ∧
      ((γ 0).base ∈ W.face U → 0 < (jac M line W.Ω (γ 0).base *ᵥ (γ 0).vec) 0) ∧
      ((γ 1).base ∈ W.face U → (jac M line W.Ω (γ 1).base *ᵥ (γ 1).vec) 0 < 0))
  face_causal {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Good k U) {x y} :
    x ∈ W.face U → y ∈ W.face U → cylLE (W.mark x) (W.mark y) →
    (∀ z, cylLE (W.mark x) z → cylLE z (W.mark y) → z ∈ W.dom U) →
    W.h.Causal (W.face U) x y
  face_chron {M : Mfd 4} {W : Wall M} {U : Set M} {k : ℕ∞ω}
      (h : W.Good k U) {x y} :
    x ∈ W.face U → y ∈ W.face U → cylLT (W.mark x) (W.mark y) →
    (∀ z, cylLE (W.mark x) z → cylLE z (W.mark y) → z ∈ W.dom U) →
    W.h.Chron (W.face U) x y
  toGood {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    W.Good ∞ U
  gh {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    W.h.GH U
  trichotomy {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {x} :
    x ∈ U → x ∈ σ '' disk ∨ x ∈ W.h.chronPast U (σ '' disk) ∨
      x ∈ W.h.chronFuture U (σ '' disk)
  past_or_future {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {x} :
    x ∈ U → x ∈ W.h.past U (σ '' disk) ∨ x ∈ W.h.future U (σ '' disk)
  past_eq_diff {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    W.h.past U (σ '' disk) = U \ W.h.chronFuture U (σ '' disk)
  future_eq_diff {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    W.h.future U (σ '' disk) = U \ W.h.chronPast U (σ '' disk)
  past_eq_union {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    W.h.past U (σ '' disk) = σ '' disk ∪ W.h.chronPast U (σ '' disk)
  future_eq_union {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    W.h.future U (σ '' disk) = σ '' disk ∪ W.h.chronFuture U (σ '' disk)
  not_ray_past {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {p} :
    ¬ W.h.Ray (W.h.past U (σ '' disk)) p
  not_reverse_ray_future {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {p} :
    ¬ W.h.reverse.Ray (W.h.future U (σ '' disk)) p
  connected {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    IsConnected U
  connected_past {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    IsConnected (W.h.past U (σ '' disk))
  connected_future {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) :
    IsConnected (W.h.future U (σ '' disk))
  clock_side {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {x t} :
    x ∈ disk → W.Clock σ x t → ∀ᶠ y in 𝓝[U] (σ x), W.Side U σ y (t y) 0
  stamp {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {x} :
    x ∈ W.face U → W.Side U σ x (W.mark x).1 (W.cut σ (W.mark x).2)
  dom_between {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {x y z} :
    x ∈ W.dom U → y ∈ W.dom U → cylLE x z → cylLE z y → z ∈ W.dom U
  mem_smaller {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {V τ x y} :
    W.Whole V τ → V ⊆ U → τ '' disk = σ '' disk →
    x ∈ W.h.future U (σ '' disk) → y ∈ V → W.h.Causal U x y → x ∈ V
  span_after {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}
      (h : W.Whole U σ) {τ θ} :
    W.Span τ → MapsTo τ disk U → Disjoint (σ '' disk) (τ '' disk) →
    W.cut σ θ < W.cut τ θ → τ '' disk ⊆ W.h.chronFuture U (σ '' disk)

namespace Local
export CausalAPI (pushUp eventually_chron_left eventually_chron_right exists_line
  exists_nullSegment nullSegment_cases)
end Local

namespace Good
export CausalAPI (face_causal face_chron)
end Good

namespace Whole
export CausalAPI (toGood gh trichotomy past_or_future past_eq_diff future_eq_diff past_eq_union
  future_eq_union not_ray_past not_reverse_ray_future connected connected_past connected_future
  clock_side stamp dom_between mem_smaller span_after)
end Whole

variable {W U σ} [CausalAPI]

lemma Whole.causal_face (h : W.Whole U σ) {x y} (hx : x ∈ W.face U) (hy : y ∈ W.face U)
    (hle : cylLE (W.mark x) (W.mark y)) : W.h.Causal (W.face U) x y :=
  h.toGood.face_causal hx hy hle fun _ => h.dom_between ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩

lemma Whole.chron_face (h : W.Whole U σ) {x y} (hx : x ∈ W.face U) (hy : y ∈ W.face U)
    (hlt : cylLT (W.mark x) (W.mark y)) : W.h.Chron (W.face U) x y :=
  h.toGood.face_chron hx hy hlt fun _ => h.dom_between ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩

lemma Whole.causal_of_cylLE (h : W.Whole U σ) {x y} (hx : x ∈ W.face U) (hy : y ∈ W.face U)
    (hle : cylLE (W.mark x) (W.mark y)) : W.h.Causal U x y :=
  (h.causal_face hx hy hle).mono fun _ hz => hz.1

lemma Whole.chron_of_cylLT (h : W.Whole U σ) {x y} (hx : x ∈ W.face U) (hy : y ∈ W.face U)
    (hlt : cylLT (W.mark x) (W.mark y)) : W.h.Chron U x y :=
  (h.chron_face hx hy hlt).mono fun _ hz => hz.1

end Wall

namespace Wall

/-- Time delay argument for a putative bulk shortcut. At a would-be first arrival
point strictly ahead of the cylinder causal future, the reached part of the face
*cannot* have boundary, provided that reached part is locally closed there.

Cf. ADo1, ADo3; like `ShadeAPI`, we can use a terminal barrier of strictly negative
physical Hessian on the screen instead of invoking genericity or rigidity. This
uses the field equations along the optimizer in the physical interior. No global
hyperbolicity hypothesis here, for application to auxiliary spacetimes.
-/
class DelayAPI : Prop where
  open_shortcut {M : Mfd 4} {W : Wall M} {U : Set M}
      (h : W.Local ∞ U) {x y}
      (hx : x ∈ W.face U) (hy : y ∈ W.face U)
      (hc : W.h.Causal U x y) (hn : ¬ cylLE (W.mark x) (W.mark y))
      (hcl : ∀ᶠ z in 𝓝[W.face U] y,
        z ∈ closure (W.face U ∩ W.h.future U {x}) → W.h.Causal U x z) :
    ∀ᶠ z in 𝓝[W.face U] y, W.h.Causal U x z

namespace Local
export DelayAPI (open_shortcut)
end Local

end Wall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
