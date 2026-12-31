module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

/-!
# Exterior extension and slab extension

Extension from the **exterior** of one of the roomy domains to the
whole chamber; spatially periodized as for `dress`. Here inward cones
are **outwards** near the inner boundary (the removed domain has
uniform radially inward cones). Also includes extension from the roomy domain within a
time slab.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Wedge

open SmoothBranching.Ultra _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def exterior (D : Set (V 4)) : Set (V 4) :=
  {x | rad (sp x) < 0.133} \ closure D

def Inside122 (D : Set (V 4)) : Prop :=
  ∀ x ∈ closure D, rad (sp x) ≤ 0.122

def roomSlab (D : Set (V 4)) (a b : ℝ) : Set (V 4) :=
  D ∩ {x | x 0 ∈ Set.Ioo a b}

/-- Additional domains for which we need extension. -/
inductive DressExtra (ε : ℝ) : Set (V 4) → Prop
| outer {D} (h : Roomy ε D) (hi : Inside122 D) : DressExtra ε (exterior D)
| slab {D a b} (h : Roomy ε D) (hab : a + ε ≤ b) : DressExtra ε (roomSlab D a b)

structure Dresser.ExtraOK (R : Dresser) : Prop where
  stats {ε P : ℝ} {D : Set (V 4)} : 0 < ε → 0 < P → DressExtra ε D →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    R.Stats ε P D E
  bd {ε P₀ : ℝ} (hε : 0 < ε) (hP₀ : 0 < P₀)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ≥ P₀, ∀ D, DressExtra ε D →
      ∀ (f : V 4 → E) (x : V 4), ∀ A ≥ 0,
        (∀ y ∈ D, |y 0 - x 0| < 1 →
          ContDiffAt ℝ (k+8 : ℕ) f y ∧ jnorm (k+8) f y ≤ A) →
        ContDiffAt ℝ k (R.op ε P D f) x ∧ jnorm k (R.op ε P D f) x ≤ C * A

def dresserExtra : Dresser := Classical.epsilon Dresser.ExtraOK

variable {ε : ℝ}

section
open scoped SmoothBranching.Ultra.Grow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exterior extension. -/
abbrev dressOuter (ε P : ℝ) (D : Set (V 4)) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  dresserExtra.op ε P (exterior D)

/-- Extension from a slab `a+ε ≤ b`. -/
abbrev dressSlab (ε : ℝ) (D : Set (V 4)) (a b : ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  dresserExtra.op ε 1 (roomSlab D a b)

class StencilOuterAPI : Prop where
  dresserExtra_ok : dresserExtra.ExtraOK

export StencilOuterAPI (dresserExtra_ok)

variable [StencilOuterAPI]

theorem Roomy.dressOuter_stats {P : ℝ} {D : Set (V 4)} (h : Roomy ε D) (hi : Inside122 D)
    (hε : 0 < ε) (hP : 0 < P) :
    dresserExtra.Stats ε P (exterior D) E :=
  dresserExtra_ok.stats hε hP (.outer h hi) E

theorem Roomy.dressSlab_stats {a b : ℝ} {D : Set (V 4)} (h : Roomy ε D)
    (hε : 0 < ε) (hab : a + ε ≤ b) :
    dresserExtra.Stats ε 1 (roomSlab D a b) E :=
  dresserExtra_ok.stats hε one_pos (.slab h hab) E

variable {B : Budget} {k : ℕ} {A : Hy ℝ} {x : Hy (V 4)}
variable {P : Hy ℝ} {P₀ : ℝ} {D : Hy (Set (V 4))}

theorem jet_dresserExtra (hε : 0 < ε) (hP₀ : 0 < P₀) (hP : Ev (P₀ ≤ P))
    (hD : Ev (DressExtra ε D))
    {f : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), Ev (y ∈ D ∧ |y 0 - x 0| < 1) → JetAt B (k+8) A f y) :
    JetAt B k A (dresserExtra.op ε P D f) x := by
  obtain ⟨C, hC, hc, hb⟩ := jetAt_uniform B (fun y => y ∈ D ∧ |y 0 - x 0| < 1)
    (fun _ => k+8) (fun _ => A) (fun _ => f) id h
  obtain ⟨L, -, hl⟩ := dresserExtra_ok.bd hε hP₀ E k
  refine JetAt.of_bound (B := L * (C * |A|)) (by ugrow [hC]) ?_
  filter_upwards [hP, hD, hc, hb] with i hp hd hc hb
  exact hl _ hp _ hd _ _ _ (by positivity) fun _ hy hz => hb _ ⟨hy, hz⟩

theorem jet_dressOuter (hε : 0 < ε) (hP₀ : 0 < P₀) (hP : Ev (P₀ ≤ P))
    (hD : Ev (Roomy ε D)) (hi : Ev (Inside122 D))
    {f : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), Ev (y ∈ exterior D ∧ |y 0 - x 0| < 1) → JetAt B (k+8) A f y) :
    JetAt B k A (dressOuter ε P D f) x := by
  refine jet_dresserExtra hε hP₀ hP ?_ h
  filter_upwards [hD, hi] with i hd hi using .outer hd hi

theorem jet_dressSlab {a b : Hy ℝ} (hε : 0 < ε) (hab : Ev (a+ε ≤ b))
    (hD : Ev (Roomy ε D))
    {f : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), Ev (y ∈ roomSlab D a b ∧ |y 0 - x 0| < 1) → JetAt B (k+8) A f y) :
    JetAt B k A (dressSlab ε D a b f) x := by
  refine jet_dresserExtra hε one_pos (.of_forall le_rfl) ?_ h
  filter_upwards [hD, hab] with i hd hi using .slab hd hi

end

/-! ## Regular openness -/

variable {D : Set (V 4)}
lemma Roomy.interior_closure (h : Roomy ε D) (hε : 0 < ε) :
    interior (closure D) = D := by
  refine subset_antisymm (fun x hx => ?_) (interior_maximal subset_closure h.isOpen)
  let v := - tx 0 (sp x)
  have hy : Tendsto (fun t : ℝ => x - t • v) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using tendsto_const_nhds (x := x) |>.sub ((tendsto_id (x := 𝓝 (0:ℝ))).smul_const v)
  have hc : Continuous (fun y : V 4 => ‖v + tx 0 (sp y)‖) :=
    (continuous_const.add (continuous_const.tx continuous_sp)).norm
  have hs : ∀ᶠ y in 𝓝 x, ‖v + tx 0 (sp y)‖ < ε :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [v]))
  obtain ⟨t, ⟨hc', ht⟩, hy'⟩ :=
    (((hy.eventually hs).and (eventually_mem_set.mpr <| Ioc_mem_nhdsGT hε)).and
      (hy.eventually <| mem_interior_iff_mem_nhds.mp hx)).exists
  simpa using h.cone hy' hc'.le ht

lemma exterior_open (D : Set (V 4)) : IsOpen (exterior D) :=
  (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).sdiff isClosed_closure

lemma periodic_closure {p : V 4} (h : Function.Periodic (· ∈ D) p) :
    Function.Periodic (· ∈ closure D) p := by
  let e := Homeomorph.addRight p
  have hD : e ⁻¹' D = D := Set.ext fun x => Iff.of_eq (h x)
  intro x
  change (x ∈ e ⁻¹' closure D) = _
  rw [e.preimage_closure, hD]

lemma periodic_exterior {P : ℝ} (h : Function.Periodic (· ∈ D) (tx P 0)) :
    Function.Periodic (· ∈ exterior D) (tx P 0) := by
  intro x
  simp [exterior, sp_add, periodic_closure h x]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
