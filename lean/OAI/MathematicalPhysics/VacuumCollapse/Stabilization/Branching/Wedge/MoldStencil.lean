module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

/-!
# Extension and copies of wedge regions

The wedge domains enjoy uniform inward cones. This has two kinds of
applications:

1. On any slice they (periodized as in chamber evolution) admit a
   common spatial stencil, also inward on a range of balls.
2. They admit extension for ordinary smooth norms in **spacetime**.
   Here we can lose a few derivatives. We don't need the extension
   to act slice-by-slice; e.g. it's for transporting fields between
   a construction and an evolution, not for the evolution itself.

For 2 use `dress ε P D`. It preserves echo (at period `P`, when
`D` has the same periodicity). Use with any `ε, P > 0` and
`Roomy ε D`. In estimates, the operation is local in time to
within distance 1.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Wedge

open Branching.Ha SmoothBranching.Ha SmoothBranching.Micro SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {ε : ℝ} {D : Set (V 4)}

/-- Periodized spatial slices. -/
def replicate (D : Set (V 4)) (t : ℝ) : Set (V 3) :=
  copies {x | tx t x ∈ D}

lemma mem_replicate {t : ℝ} {x : V 3} :
    x ∈ replicate D t ↔ ∃ k, tx t (x + grid k) ∈ D := Iff.rfl

lemma replicate_mono {D' : Set (V 4)} (h : D ⊆ D') (t : ℝ) :
    replicate D t ⊆ replicate D' t :=
  fun _ hx => (mem_replicate.mp hx).imp fun _ hz => h hz

/-! ## Specification of dress -/

section

structure Dresser where
  op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ε P : ℝ) (D : Set (V 4)) : (V 4 → E) →ₗ[ℝ] (V 4 → E)

instance : Nonempty Dresser := ⟨⟨fun _ _ _ => 0⟩⟩

structure Dresser.Stats (R : Dresser) (ε P : ℝ) (D : Set (V 4))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Prop where
  eqOn (f : V 4 → E) : EqOn (R.op ε P D f) f D
  per (f : V 4 → E) (t) : TPer (fun z => R.op ε P D f (tx t z))
  localize {f g : V 4 → E} {x : V 4}
    (h : ∀ y ∈ D, |y 0 - x 0| < 1 → f y = g y) :
    R.op ε P D f x = R.op ε P D g x
  echo (he : Function.Periodic (· ∈ D) (tx P 0)) (f : V 4 → E) (x) :
    R.op ε P D f (x + tx P 0) = R.op ε P D (fun y => f (y + tx P 0)) x
  map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (f : V 4 → E) (x) :
    L (R.op ε P D f x) = R.op ε P D (fun y => L (f y)) x

open Function

structure Dresser.OK (R : Dresser) : Prop where
  stats {ε P : ℝ} {D : Set (V 4)} : 0 < ε → 0 < P → Roomy ε D →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    R.Stats ε P D E
  bd {ε P₀ : ℝ} (hε : 0 < ε) (hP₀ : 0 < P₀)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ≥ P₀, ∀ D, Roomy ε D →
      ∀ (f : V 4 → E) (x : V 4), ∀ A ≥ 0,
      (∀ y ∈ D, |y 0 - x 0| < 1 →
        ContDiffAt ℝ (k+8 : ℕ) f y ∧ jnorm (k+8) f y ≤ A) →
      ContDiffAt ℝ k (R.op ε P D f) x ∧ jnorm k (R.op ε P D f) x ≤ C * A
  bd_param {ε P₀ : ℝ} (hε : 0 < ε) (hP₀ : 0 < P₀)
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ≥ P₀, ∀ D, Roomy ε D →
      ∀ (f : X → V 4 → E) p (x : V 4), ∀ A ≥ 0,
      (∀ᶠ q in 𝓝 p, ∀ y ∈ D, |y 0 - x 0| < 1 →
        ContDiffAt ℝ (k+8 : ℕ) (uncurry f) (q,y) ∧ jnorm (k+8) (uncurry f) (q,y) ≤ A) →
      let g := fun q => R.op ε P D (f q)
      ContDiffAt ℝ k (uncurry g) (p,x) ∧ jnorm k (uncurry g) (p,x) ≤ C * A ∧
      (1 ≤ k → fderiv ℝ (g · x) p = R.op ε P D (fun y => fderiv ℝ (f · y) p) x)

def dresser : Dresser := Classical.epsilon Dresser.OK

/-- Extend from the open domain and periodize in space.
Use for `ε,P>0`, `D` roomy. -/
abbrev dress {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ε P : ℝ) (D : Set (V 4)) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  dresser.op ε P D

end

class MoldStencilAPI : Prop where
  dresser_ok : dresser.OK

  exists_roomy_stencil {ε δ : ℝ} : 0 < ε → 0 < δ → ∃ st : Stencil 3,
    st.Narrow δ ∧ ForBall st ∧ ∀ D, Roomy ε D → ∀ t, st.Inward (replicate D t)

  closure_slice {ε : ℝ} {D : Set (V 4)} : Roomy ε D → 0 < ε → ∀ t : ℝ,
    closure {x | tx t x ∈ D} = {x | tx t x ∈ closure D}

  closure_replicate {ε : ℝ} {D : Set (V 4)} : Roomy ε D → 0 < ε → ∀ t : ℝ,
    closure (replicate D t) = replicate (closure D) t

  replicate_iff {ε : ℝ} {D : Set (V 4)} : Roomy ε D → ∀ t : ℝ, ∀ x : V 3, ‖x‖ ≤ 0.5 →
    (x ∈ replicate D t ↔ tx t x ∈ D) ∧
    (x ∈ replicate (closure D) t ↔ tx t x ∈ closure D)

  past {ε : ℝ} {D : Set (V 4)} : Roomy ε D → 0 < ε →
    ∀ {g : V 4 → Mat 4 4} {T : Set ℝ},
    (∀ t ∈ T, TPer (fun x => g (tx t x))) →
    (∀ x ∈ closure D, x 0 ∈ T → PDE.PastStep g (closure D) x) →
    Shop.Past g T (replicate D)

export MoldStencilAPI (dresser_ok exists_roomy_stencil)

namespace Roomy
open SmoothBranching.Wedge.Roomy
export MoldStencilAPI (closure_slice closure_replicate replicate_iff past)
end Roomy

/-! ## Applications of dress -/

variable [MoldStencilAPI]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Roomy.dress_stats {P : ℝ} (h : Roomy ε D) (hε : 0 < ε) (hP : 0 < P) :
    dresser.Stats ε P D E :=
  dresser_ok.stats hε hP h E

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {B : Budget} {k : ℕ} {A : Hy ℝ} {x : Hy (V 4)}
variable {P : Hy ℝ} {P₀ : ℝ} {D' : Hy (Set (V 4))}

theorem jet_dress (hε : 0 < ε) (hP₀ : 0 < P₀) (hP : Ev (P₀ ≤ P)) (hD : Ev (Roomy ε D'))
    {f : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), Ev (y ∈ D' ∧ |y 0 - x 0| < 1) → JetAt B (k+8) A f y) :
    JetAt B k A (dress ε P D' f) x := by
  obtain ⟨C,hC,hc,hb⟩ := jetAt_uniform B (fun y => y ∈ D' ∧ |y 0 - x 0| < 1)
    (fun _ => k+8) (fun _ => A) (fun _ => f) id h
  obtain ⟨L,-,hl⟩ := dresser_ok.bd hε hP₀ E k
  refine JetAt.of_bound (B := L * (C * |A|)) (by ugrow [hC]) ?_
  filter_upwards [hP,hD,hc,hb] with i hi hd hc hb
  exact hl _ hi _ hd _ _ _ (by positivity) fun _ hy hz => hb _ ⟨hy,hz⟩

open Function

theorem jet_dress_param (hε : 0 < ε) (hP₀ : 0 < P₀) (hP : Ev (P₀ ≤ P)) (hD : Ev (Roomy ε D'))
    {f : Hy (X → V 4 → E)} {p : Hy X} {s : Hy (Set X)} (hp : Ev (s ∈ 𝓝 p))
    (h : ∀ (q : Hy X) (y : Hy (V 4)), Ev (q ∈ s ∧ y ∈ D' ∧ |y 0 - x 0| < 1) →
      JetAt B (k+8) A (uncurry f) (q,y)) :
    JetAt B k A (fun z => dress ε P D' (f z.1) z.2) (p,x) ∧
    Ev (1 ≤ k → fderiv ℝ (fun q => dress ε P D' (f q) x) p =
      dress ε P D' (fun y => fderiv ℝ (f · y) p) x) := by
  obtain ⟨C,hC,hc,hb⟩ := jetAt_uniform B (fun z : X × V 4 =>
    z.1 ∈ s ∧ z.2 ∈ D' ∧ |z.2 0 - x 0| < 1)
    (fun _ => k+8) (fun _ => A) (fun _ => uncurry f) id (fun z => h z.1 z.2)
  obtain ⟨L,-,hl⟩ := dresser_ok.bd_param hε hP₀ X E k
  suffices hg : Ev (
      let g := fun q => dress ε P D' (f q)
      ContDiffAt ℝ k (uncurry g) (p,x) ∧ jnorm k (uncurry g) (p,x) ≤ L * (C * |A|) ∧
      (1 ≤ k → fderiv ℝ (g · x) p = dress ε P D' (fun y => fderiv ℝ (f · y) p) x)) by
    exact ⟨JetAt.of_bound (B := L * (C * |A|)) (by ugrow [hC])
        (hg.mono fun hi => ⟨hi.1, hi.2.1⟩),
      hg.mono fun hi => hi.2.2⟩
  filter_upwards [hP,hD,hp,hc,hb] with i hi hd hp hc hb
  exact hl _ hi _ hd _ _ _ _ (by positivity)
    ((eventually_mem_set.mpr hp).mono fun q hq y hy hz => hb (q,y) ⟨hq,hy,hz⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
