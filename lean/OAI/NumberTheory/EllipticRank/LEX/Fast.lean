module

public import OAI.NumberTheory.EllipticRank.LEX.Price

/-! Divergence filter properties, cf. DeskTheory.Clock. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace fast
open Clock
variable {n : ℕ}

lemma succ {P : Clock → Prop} :
    (∀ᶠ κ in fast (n+1), P κ) ↔ ∀ᶠ d in atTop, ∀ᶠ κ in fast n, P (cons d κ) := by
  rw [Env.fast]; rfl

lemma horizon_le (n) : horizon ≤ fast n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    intro S h
    exact horizon_cons.mpr (((succ.mp h).filter_mono slow_le).mono fun _ k => ih k)

instance (n) : (fast n).NeBot := neBot_of_le (horizon_le n)

lemma coord {i} (h : i < n) : Tendsto (fun κ => κ i) (fast n) atTop := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tendsto_atTop]
    intro b
    apply succ.mpr
    cases i with
    | zero => exact (eventually_ge_atTop b).mono fun _ l => .of_forall fun _ => l
    | succ i =>
      exact .of_forall fun _ => (ih (Nat.lt_of_succ_lt_succ h)).eventually
        (eventually_ge_atTop b)

lemma lift (n) (f : ℕ → ℝ → ℝ) (h : ∀ i, Tendsto (f i) atTop atTop) :
    Tendsto (fun κ i => f i (κ i)) (fast n) (fast n) := by
  induction n generalizing f with
  | zero => exact tendsto_top

  | succ n ih =>
    intro S hS
    change ∀ᶠ κ in fast (n+1), (fun i => f i (κ i)) ∈ S
    apply succ.mpr
    refine ((h 0).eventually (succ.mp hS)).mono fun d hd => ?_
    refine ((ih (fun i => f (i+1)) (fun _ => h _)).eventually hd).mono fun κ hk => ?_
    rw [show (fun i => f i ((cons d κ) i)) = cons (f 0 d) (fun i => f (i+1) (κ i))
      by funext i; cases i <;> rfl]
    exact hk

lemma sub (n) (y) : Tendsto (fun κ => κ - y) (fast n) (fast n) :=
  lift n (fun i x => x - y i) (fun _ => tendsto_atTop_add_const_right _ _ tendsto_id)

lemma smul (n) {r : ℝ} (h : 0 < r) : Tendsto (fun κ => r • κ) (fast n) (fast n) :=
  lift n (fun _ x => r*x) (fun _ => Tendsto.const_mul_atTop h tendsto_id)

lemma limit_succ {A : Type*} [TopologicalSpace A] {a : A} {f : Clock → A} {g : ℝ → A}
    (h : ∀ᶠ d in atTop, Tendsto (fun κ => f (cons d κ)) (fast n) (𝓝 (g d)))
    (ha : Tendsto g atTop (𝓝 a)) :
    Tendsto f (fast (n+1)) (𝓝 a) := by
  apply tendsto_nhds.mpr
  intro U openU mem
  exact succ.mpr ((h.and (ha.eventually (openU.mem_nhds mem))).mono
    fun _ k => k.1.eventually (openU.mem_nhds k.2))

end fast

namespace Trace
variable (τ : E.Trace)

instance : τ.far.NeBot := by unfold far; infer_instance

lemma far_sub (y) : Tendsto (fun κ => κ - y) τ.far τ.far := fast.sub _ _
lemma far_smul {r : ℝ} (h : 0 < r) : Tendsto (fun κ => r • κ) τ.far τ.far :=
  fast.smul _ h
lemma far_w : Tendsto τ.w τ.far atTop := fast.coord (by omega)
lemma far_z : Tendsto τ.z τ.far atTop := fast.coord (by omega)
lemma far_pos : ∀ᶠ κ in τ.far, 0 < τ.w κ ∧ -τ.w κ ≤ τ.z κ := by
  filter_upwards [τ.far_w.eventually (eventually_gt_atTop 0),
    τ.far_z.eventually (eventually_ge_atTop 0)] with κ h k
  exact ⟨h,(neg_nonpos.mpr h.le).trans k⟩

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
