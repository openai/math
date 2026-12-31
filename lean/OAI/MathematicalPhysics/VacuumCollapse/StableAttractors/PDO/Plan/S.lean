module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierOffset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.CV -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact

-- internal

/-!
# Operator estimates

Calderón–Vaillancourt boundedness and exact identities on Sobolev data.
We use the Sobolev norms with frequency floor `P.R` throughout.
For sharp estimates including sharp Gårding see `Sharp`.

All statements are uniform and at most lose according to the gauge.
If e.g. `a` has order 0 with amplitude 1 at gauge `ordinary`,
the L² operator norm stays bounded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S

set_option autoImplicit false

public section
noncomputable section

open Torus
open Impl HScale RuleAux Gauge -- internal

open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

variable {P : Plan d} {m n k l : ℝ} {s t : ℋ ℝ}

local notation "H" => torR d P.R
local notation "V" => HScale.pi (torR d P.R)

section
variable {a b : ℋ (Symb d)} {u v : ℋ (D d)}

set_option backward.isDefEq.respectTransparency false in
/-- Bounded linear operator, losing `m` derivatives. -/
lemma op_bound (ha : P.S m s a) (τ k : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev ((H).Op k H (k - m) (op τ a) C) := /-impl-/ by
  obtain ⟨_, hc, h⟩ := cv ha τ k
  exact ⟨_, hc, h.mono fun h => h.op (fun _ _ => rfl)⟩

lemma summable_op (ha : P.S m s a) (τ : ℝ) (hu : Ev ((H).Has k u)) :
    Ev (∀ i, Summable fun j => kernel τ a i j * u j) := /-impl-/ by
  obtain ⟨_, _, h⟩ := cv ha τ k
  evt [h, hu]
  exact h.summable (sq_of_has hu)

lemma op_has (ha : P.S m s a) (τ : ℝ) (hu : Ev ((H).Has k u)) :
    Ev ((H).Has (k - m) (op τ a u)) := /-impl-/ by
  obtain ⟨_, _, h⟩ := ha.op_bound τ k
  evt [h, hu]
  exact h.has hu

lemma op_dom (ha : P.S m s a) (τ : ℝ) (hu : Ev ((H).Has k u)) :
    P.g.Dom ((H).norm (k - m) (op τ a u)) (s * (H).norm k u) := /-impl-/ by
  obtain ⟨_, hc, h⟩ := ha.op_bound τ k
  apply Dom.trans _ (hc.mul_right _)
  apply Dom.of_le
  evt [h, hu]
  rw [Real.norm_of_nonneg (HScale.norm_nonneg ..)]
  exact (h.norm_le hu).trans (le_abs_self _)

lemma op_add_left (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ)
    (hu : Ev ((H).Has k u)) :
    Ev (op τ (a + b) u = op τ a u + op τ b u) := /-impl-/ by
  evt [kernel_add ha hb τ, ha.summable_op τ hu, hb.summable_op τ hu] with h ha hb
  funext i
  simp only [op, h, Pi.add_apply, add_mul]
  exact (ha i).tsum_add (hb i)

lemma op_sub_left (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ)
    (hu : Ev ((H).Has k u)) :
    Ev (op τ (a - b) u = op τ a u - op τ b u) := /-impl-/ by
  evt [ha.op_add_left (hb.const_smul (-1 : ℂ)) τ hu] with h
  rw [op_smul_left, neg_one_smul, neg_one_smul] at h
  simpa only [sub_eq_add_neg] using h

lemma op_add (ha : P.S m s a) (τ : ℝ)
    (hu : Ev ((H).Has k u)) (hv : Ev ((H).Has l v)) :
    Ev (op τ a (u + v) = op τ a u + op τ a v) := /-impl-/ by
  obtain ⟨_, _, h⟩ := ha.op_bound τ (min k l)
  evt [h, hu, hv]
  exact h.add (hu.lower (min_le_left ..)) (hv.lower (min_le_right ..))

/-- Exact composition identity on Sobolev input. -/
lemma op_comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ)
    (hu : Ev ((H).Has k u)) :
    Ev (op τ (PDO.comp τ a b) u = op τ a (op τ b u)) := /-impl-/ by
  obtain ⟨_, _, h⟩ := cv ha τ (k - n)
  obtain ⟨_, _, g⟩ := cv hb τ k
  evt [kernel_mm ha hb τ, h, g, hu] with e h g hu
  change mv _ u = _
  rw [e]
  exact h.mm_mv g (sq_of_has hu)

/-- Adjoint identity. `pair` conjugates its first argument. -/
lemma op_pair (ha : P.S m s a) (τ : ℝ)
    (hu : Ev ((H).Has k u)) (hv : Ev ((H).Has l v)) (h : m ≤ k + l) :
    Ev ((H).pair v (op τ a u) =
      (H).pair (op (1 - τ) (fun z => conj (a z)) v) u) := /-impl-/ by
  obtain ⟨_, _, g⟩ := cv ha τ k
  evt [g, hu, hv]
  change seqPair v (mv _ u) = seqPair (mv _ v) u
  rw [kernel_adj]
  exact g.pair_eq (sq_of_has hu) (sq_of_has (hv.lower (by linarith only [h])))

/-- Physical-space formula for left quantization. -/
lemma syn_op (ha : P.S m s a) (hu : Ev ((H).Has k u)) (h : m + d / 2 < k) :
    Ev (∀ x, HasSum (fun j => wave (lat j) x * a (x, lat j) * u j)
      (syn (op 0 a u) x)) := /-impl-/ by
  obtain ⟨_, _, g⟩ := cv ha 0 k
  evt [g, hu, tester_adj ha] with g hu e
  intro x
  simpa only [e] using! syn_mat g hu (by linarith only [h]) x

end

section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a b : ℋ (Symb d (Matrix ι κ ℂ))} {u v : ℋ (κ → D d)}

/-- Rectangular matrix version. -/
lemma opM_bound (ha : P.S m s a) (τ k : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev ((V κ).Op k (V ι) (k - m) (opM τ a) C) := /-impl-/ by
  exact fixed_op (fun i j => (ha.entry i j).op_bound τ k)

lemma opM_has (ha : P.S m s a) (τ : ℝ) (hu : Ev ((V κ).Has k u)) :
    Ev ((V ι).Has (k - m) (opM τ a u)) := /-impl-/ by
  obtain ⟨_, _, h⟩ := ha.opM_bound τ k
  evt [h, hu]
  exact h.has hu

lemma opM_dom (ha : P.S m s a) (τ : ℝ) (hu : Ev ((V κ).Has k u)) :
    P.g.Dom ((V ι).norm (k - m) (opM τ a u)) (s * (V κ).norm k u) := /-impl-/ by
  obtain ⟨_, hc, h⟩ := ha.opM_bound τ k
  apply Dom.trans _ (hc.mul_right _)
  apply Dom.of_le
  evt [h, hu]
  rw [Real.norm_of_nonneg (HScale.norm_nonneg ..)]
  exact (h.norm_le hu).trans (le_abs_self _)

lemma opM_add_left (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ)
    (hu : Ev ((V κ).Has k u)) :
    Ev (opM τ (a + b) u = opM τ a u + opM τ b u) := /-impl-/ by
  evt [ev_all.mpr fun i => ev_all.mpr fun j =>
    (ha.entry i j).op_add_left (hb.entry i j) τ (has_entry hu j)] with h
  funext i
  simp only [opM, entry_add, h, Finset.sum_add_distrib, Pi.add_apply]

lemma opM_sub_left (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ)
    (hu : Ev ((V κ).Has k u)) :
    Ev (opM τ (a - b) u = opM τ a u - opM τ b u) := /-impl-/ by
  evt [ha.opM_add_left (hb.const_smul (-1 : ℂ)) τ hu] with h
  rw [opM_smul_left, neg_one_smul, neg_one_smul] at h
  simpa only [sub_eq_add_neg] using h

lemma opM_add (ha : P.S m s a) (τ : ℝ)
    (hu : Ev ((V κ).Has k u)) (hv : Ev ((V κ).Has l v)) :
    Ev (opM τ a (u + v) = opM τ a u + opM τ a v) := /-impl-/ by
  obtain ⟨_, _, h⟩ := ha.opM_bound τ (min k l)
  evt [h, hu, hv]
  exact h.add (hu.lower (min_le_left ..)) (hv.lower (min_le_right ..))

/-- Composition: applying the scalar identity and distributing over sums. -/
lemma opM_compM (ha : P.S m s a) {b : ℋ (Symb d (Matrix κ ν ℂ))}
    (hb : P.S n t b) (τ : ℝ) {u : ℋ (ν → D d)} (hu : Ev ((V ν).Has k u)) :
    Ev (opM τ (PDO.compM τ a b) u = opM τ a (opM τ b u)) := /-impl-/ by
  have hsum (i : ι) (j : κ) :
      Ev (op τ (PDO.entry a i j) (opM τ b u j) =
        ∑ l, op τ (PDO.entry a i j) (op τ (PDO.entry b j l) (u l))) := by
    obtain ⟨_, _, h⟩ := (ha.entry i j).op_bound τ (k - n)
    evt [h, ev_all.mpr fun l => (hb.entry j l).op_has τ (has_entry hu l)] with h hb
    exact h.sum (fun l _ => hb l)
  evt [ev_all.mpr fun i => ev_all.mpr (hsum i),
    ev_all.mpr fun i => ev_all.mpr fun l => linear_sum (fun c => op τ c (u l))
      (fun g g' => g.op_add_left g' τ (has_entry hu l))
      (fun j => (ha.entry i j).comp (hb.entry j l) τ),
    ev_all.mpr fun i => ev_all.mpr fun j => ev_all.mpr fun l =>
      (ha.entry i j).op_comp (hb.entry j l) τ (has_entry hu l)] with hg he h
  funext i
  rw [opM, opM]
  simp only [entry_comp, he, h, hg]
  exact Finset.sum_comm

set_option backward.isDefEq.respectTransparency false in
lemma opM_pair (ha : P.S m s a) (τ : ℝ) {v : ℋ (ι → D d)}
    (hu : Ev ((V κ).Has k u)) (hv : Ev ((V ι).Has l v)) (h : m ≤ k + l) :
    Ev ((V ι).pair v (opM τ a u) =
      (V κ).pair (opM (1 - τ) (fun z => (a z).conjTranspose) v) u) := /-impl-/ by
  obtain ⟨_, _, h₁⟩ := ha.opM_bound τ k
  obtain ⟨_, _, h₂⟩ := ha.conjTranspose.opM_bound (1 - τ) (-(k - m))
  evt [h₁, h₂, hu, hv]
  rw [show -(k - m) - m = -k by ring] at h₂
  refine h₁.pair_eq h₂ ?_ hu (hv.lower (by linarith only [h]))
  rw [opM_mat, opM_mat, kernelM_adj]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
