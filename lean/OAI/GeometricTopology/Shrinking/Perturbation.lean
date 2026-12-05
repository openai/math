module

public import OAI.GeometricTopology.Shrinking.Recentering
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

abbrev SupportedHomeomorphisms (S : Set X) :=
  {p : C(X, X) × C(X, X) | (∀ x, p.1 (p.2 x) = x ∧ p.2 (p.1 x) = x) ∧
    (∀ x ∉ S, p.1 x = x ∧ p.2 x = x)}
theorem aut_closed (U : Set X) : IsClosed (SupportedHomeomorphisms U) := by
  rw [SupportedHomeomorphisms, ofPred_and]
  apply IsClosed.inter
  · simp_rw [ofPred_forall]
    refine isClosed_iInter (fun x => ?_)
    exact (isClosed_eq (continuous_fst.eval ((continuous_snd).eval continuous_const)) continuous_const).inter
      (isClosed_eq (continuous_snd.eval (continuous_fst.eval continuous_const)) continuous_const)
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_eq (continuous_fst.eval continuous_const)
    continuous_const).inter (isClosed_eq (continuous_snd.eval continuous_const) continuous_const)

def act {S : Set X} (p : SupportedHomeomorphisms S) : X ≃ₜ X := {
  toFun := p.val.1
  invFun := p.val.2
  continuous_toFun := p.val.1.continuous
  continuous_invFun := p.val.2.continuous
  left_inv := fun x => (p.prop.1 x).2
  right_inv := fun x => (p.prop.1 x).1 }
def ofAct {S : Set X} (p : X ≃ₜ X) (h : ∀ x, x ∉ S → p x = x) : ↥(SupportedHomeomorphisms S) :=
  ⟨(p, p.symm), fun x => ⟨p.apply_symm_apply x, p.symm_apply_apply x⟩,
    fun x k => ⟨h x k, p.symm_apply_eq.mpr (h x k).symm⟩⟩
def rev {S : Set X} (p : SupportedHomeomorphisms S) : ↥(SupportedHomeomorphisms S) :=
  ⟨p.val.swap, fun x => (p.prop.1 x).symm, fun x h => (p.prop.2 x h).symm⟩

/-- Movement sufficient for relative countable general position. -/
def CanDisplace (U : Set X) := ∀ V : Set X, IsOpen V → Dense V → ∀ x ∈ U, ∀ ε > (0 : ℝ),
    ∃ p : X ≃ₜ X, p x ∈ V ∧ (∀ y, y ∉ U → p y = y) ∧ ∀ x, dist x (p x) < ε

/-- We move A-points outside even the **closure** of B, and similarly for the inverse movement
of B-points. Disjointness of the sets of singular *values* themselves will not be enough. -/
theorem exists_local_perturbation {U A B : Set X} (w : CanDisplace U) (a : A.Countable)
    (b : B.Countable)
    (c : IsNowhereDense A) (d : IsNowhereDense B) :
    ∃ f : X ≃ₜ X, (∀ x, x ∉ U → f x = x) ∧
      (∀ x ∈ A, x ∈ U → f x ∉ closure B) ∧ (∀ x ∈ B, x ∈ U → f.symm x ∉ closure A) := by
  let S (x : X) (E : Set X) := {p : SupportedHomeomorphisms U | act p x ∈ E}
  let K (x : X) (E : Set X) := {p : SupportedHomeomorphisms U | (act p).symm x ∈ E}
  have W {x : X} {V : Set X} (u : IsOpen V) (v : Dense V) (g : x ∈ U) : Dense (S x V) := by
    intro p; rw [Metric.mem_closure_iff]; intro ε h
    obtain ⟨r, k, i⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (act p).symm.continuous) ε h
    obtain ⟨q, c, d, v⟩ := w V u v (act p x) ((onto_self _ (fun a b => (p.prop.2 a b).1) _).mpr g)
      (min r ε) (lt_min k h)
    let s := ofAct (S := U) ((act p).trans q) (fun x h => by
      rw [Homeomorph.trans_apply, show act p x = x from (p.prop.2 x h).1]; exact d _ h)
    refine ⟨s, c, max_lt ((ContinuousMap.dist_lt_iff h).mpr ?_) ((ContinuousMap.dist_lt_iff h).mpr ?_)⟩
    · exact fun z => (v (act p z)).trans_le (min_le_right ..)
    intro x; change dist ((act p).symm x) ((act p).symm (q.symm x)) < _
    apply i; simpa [dist_comm] using (v (q.symm x)).trans_le (min_le_left r ε)
  have Q {x : X} {V : Set X} (u : IsOpen V) (v : Dense V) (g : x ∈ U) : Dense (K x V) := by
    intro p; rw [Metric.mem_closure_iff]; intro ε h
    obtain ⟨q, b, e⟩ := Metric.mem_closure_iff.mp (W u v g (rev p)) ε h
    refine ⟨rev q, b,?_⟩; rw [Subtype.dist_eq, Prod.dist_eq, max_comm]; exact e
  have := aut_closed U
  have : CompleteSpace ↥(SupportedHomeomorphisms U) := IsClosed.completeSpace_coe
  have : BaireSpace (SupportedHomeomorphisms U) := BaireSpace.of_completelyPseudoMetrizable
  have : Nonempty ↥(SupportedHomeomorphisms U) := ⟨ofAct (Homeomorph.refl X) (fun _ _ => rfl)⟩
  let L := ⋂ x ∈ A ∩ U, S x (closure B)ᶜ
  let R := ⋂ x ∈ B ∩ U, K x (closure A)ᶜ
  have L' {x V} (t : IsOpen V) : IsOpen (S x V) :=
    t.preimage ((continuous_fst.comp continuous_subtype_val).eval continuous_const)
  have R' {x V} (t : IsOpen V) : IsOpen (K x V) :=
    t.preimage ((continuous_snd.comp continuous_subtype_val).eval continuous_const)
  have lS : A ∩ U |>.Countable := a.mono inter_subset_left
  have rS : B ∩ U |>.Countable := b.mono inter_subset_left
  have l : L ∈ residual ↥(SupportedHomeomorphisms U) := (countable_bInter_mem lS).2 (fun x k =>
    residual_of_dense_Gδ (L' isClosed_closure.isOpen_compl).isGδ
      (W isClosed_closure.isOpen_compl (interior_eq_empty_iff_dense_compl.mp d) k.2))
  have r : R ∈ residual ↥(SupportedHomeomorphisms U) := (countable_bInter_mem rS).2 (fun x k =>
    residual_of_dense_Gδ (R' isClosed_closure.isOpen_compl).isGδ
      (Q isClosed_closure.isOpen_compl (interior_eq_empty_iff_dense_compl.mp c) k.2))
  obtain ⟨p, a, b⟩ := (dense_of_mem_residual (inter_mem l r)).nonempty
  exact ⟨act p, fun x h => (p.prop.2 x h).1, fun _ k c => mem_iInter₂.mp a _ ⟨k, c⟩,
    fun _ k c => mem_iInter₂.mp b _ ⟨k, c⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pushes {U : Set (Ball E)} (o : IsOpen U) (h : U ⊆ rimᶜ) : CanDisplace U := by
  intro V v d x e ε k
  obtain ⟨r, l, m⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds e)
  obtain ⟨a, b, b1, b2⟩ : ∃ a > (0 : ℝ), a < min r (ε/2) ∧ ball x.val a ⊆ closedUnitBall E := by
    have p1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min r (ε/2) ∧ ball x.val t ⊆ closedUnitBall E :=
      nhdsWithin_le_nhds (Eventually.and (gt_mem_nhds (lt_min l (half_pos k))) (some_radius (h e)))
    exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and p1).exists
  obtain ⟨y, u, f⟩ := d.inter_open_nonempty (ball x a) isOpen_ball ⟨x, by simpa⟩
  obtain ⟨p, L, g⟩ := recenter b2 (show dist y x < a from u)
  have F : ∀ z, z ∉ ball x a → p z = z := fun z t => g z (le_of_not_gt t)
  refine ⟨p, L.symm ▸ f, fun z e => F z (fun h => e (m (ball_subset_ball (show a ≤ r from
    b1.le.trans (min_le_left ..)) h))), fun b' => ?_⟩
  by_cases d : b' ∈ ball x a
  · have j : dist b' x < a := d; have l : dist (p b') x < a := (onto_self p F b').mpr d
    have k := dist_triangle_right b' (p b') x; have h := b1.trans_le (min_le_right ..); linarith
  rwa [F b' d, dist_self]

end
end GeometricTopology.Shrinking

end

end OAI
