module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev

-- internal

/-!
# The wave scale, componentwise

Finite arrays. The `Y` norm is the Euclidean sum over components (`norm_sq`);
at level 1 also given by level-0 masses of jet slots (`norm_sq_jet`). Choosing
any slot (even keeping all array entries) is a contraction, lowering the level
by one (`op_jet_all`).

Also convenient (coarser) bounds by uniform component bounds, and characterization
of data membership, limits, and path properties (`prim_iff` etc.) by components.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
open Torus Wave MeasureTheory HScale Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {s t r : ℝ} {x : State ι}

theorem Wave.Y.has_iff : (Y ι).Has s x ↔
    (∀ i, (tor 3).Has s (x.1 i)) ∧ ∀ i, (tor 3).Has (s-1) (x.2 i) := by
  simp only [Y, prod_has, pi_has_finite, shift_has, sub_eq_add_neg]

theorem HScale.Has.y1 (h : (Y ι).Has s x) (i : ι) :
    (tor 3).Has s (x.1 i) :=
  (Y.has_iff.mp h).1 i

theorem HScale.Has.y2 (h : (Y ι).Has s x) (i : ι) :
    (tor 3).Has (s-1) (x.2 i) :=
  (Y.has_iff.mp h).2 i

theorem HScale.Bd.y1 (h : (Y ι).Bd s x r) (i : ι) :
    (tor 3).Bd s (x.1 i) r :=
  h.fst.eval i

theorem Wave.Y.snd_bd (h : (Y ι).Bd s x r) :
    ((tor 3).pi ι).Bd (s-1) x.2 r :=
  shift_bd.mp h.snd

theorem HScale.Bd.y2 (h : (Y ι).Bd s x r) (i : ι) :
    (tor 3).Bd (s-1) (x.2 i) r :=
  (Y.snd_bd h).eval i

theorem HScale.Reg.y1 (h : (Y ι).Reg x) (i : ι) :
    (tor 3).Reg (x.1 i) := by
  obtain ⟨_, h⟩ := h
  exact (h.y1 i).reg

theorem HScale.Reg.y2 (h : (Y ι).Reg x) (i : ι) :
    (tor 3).Reg (x.2 i) := by
  obtain ⟨_, h⟩ := h
  exact (h.y2 i).reg

theorem HScale.Op.atIndex {E F : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {S : HScale E} {T : HScale F}
    {κ : Type} [Countable κ] {f : E → κ → F}
    (h : S.Op s (T.pi κ) t f r) (i : κ) :
    S.Op s T t (fun y => f y i) r :=
  ⟨fun hx hy => congrFun (h.add hx hy) i,
   fun z _ hx => congrFun (h.smul z hx) i, fun hx => (h.bd hx).eval i⟩

namespace Wave.Y

theorem norm_sq (h : (Y ι).Has s x) :
    (Y ι).norm s x ^ 2 =
      (∑ i, (tor 3).norm s (x.1 i) ^ 2) + ∑ i, (tor 3).norm (s-1) (x.2 i) ^ 2 := by
  unfold Y at *
  rw [h.prod_norm_sq, h.fst.pi_norm_sq, h.snd.pi_norm_sq]
  simp only [tsum_fintype, shift_norm, sub_eq_add_neg]

/-- Energy norm squared split over jet slots. -/
theorem norm_sq_jet (h : (Y ι).Has 1 x) :
    (Y ι).norm 1 x ^ 2 = ∑ i, ∑ k, (tor 3).norm 0 (x.jet k i) ^ 2 := /-impl-/ by
  rw [norm_sq h, ← Finset.sum_add_distrib, sub_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := norm_sq_dp (s := 0) (u := x.1 i) (by rw [zero_add]; exact h.y1 i)
  rw [zero_add] at e
  rw [e, Fintype.sum_option, Fin.sum_univ_succ (n := 3), add_assoc, add_comm (∑ _, _)]
  rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.bd_pi_sum {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E}
    {u : ι → E} {q : ι → ℝ} (h : ∀ i, S.Bd s (u i) (q i)) :
    (S.pi ι).Bd s u (∑ i, q i) :=
  (bd_pi_finite h).mono (Real.sqrt_le_iff.mpr
    ⟨Finset.sum_nonneg (fun i _ => (h i).nonneg),
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (h i).nonneg⟩)

theorem bd_l1 {p q : ι → ℝ}
    (h : ∀ i, (tor 3).Bd s (x.1 i) (p i))
    (k : ∀ i, (tor 3).Bd (s-1) (x.2 i) (q i)) :
    (Y ι).Bd s x ((∑ i, p i) + ∑ i, q i) := by
  rw [sub_eq_add_neg] at k
  exact (bd_pi_sum h).prod (bd_pi_sum fun i => shift_bd.mpr (k i))

theorem bd
    (h : ∀ i, (tor 3).Bd s (x.1 i) r)
    (k : ∀ i, (tor 3).Bd (s-1) (x.2 i) r) :
    (Y ι).Bd s x (2 * Fintype.card ι * r) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, two_mul, add_mul]
    using bd_l1 h k

theorem proper (ι : Type) [Fintype ι] : (Y ι).Proper := /-impl-/
  ((proper_tor 3).pi ι).prod (((proper_tor 3).shift (-1)).pi ι)

theorem op_map {A : D 3 → D 3} {C : ℝ}
    (h : (tor 3).Op s (tor 3) t A C)
    (k : (tor 3).Op (s-1) (tor 3) (t-1) A C) :
    (Y ι).Op s (Y ι) t (State.map A) C := by
  constructor
  · intro x y hx hy
    exact Prod.ext (funext fun i => h.add (hx.y1 i) (hy.y1 i))
      (funext fun i => k.add (hx.y2 i) (hy.y2 i))
  · intro z x hx
    exact Prod.ext (funext fun i => h.smul z (hx.y1 i))
      (funext fun i => k.smul z (hx.y2 i))
  · intro x r hx
    have ha : (Y ι).Has t (x.map A) :=
      has_iff.mpr ⟨fun i => h.has (hx.has.y1 i), fun i => k.has (hx.has.y2 i)⟩
    refine ha.bd.mono (le_trans ?_ (mul_le_mul_of_nonneg_left hx.norm_le h.nonneg))
    apply le_of_sq_le_sq _ (mul_nonneg h.nonneg ((Y ι).norm_nonneg _ _))
    rw [norm_sq ha, mul_pow, norm_sq hx.has, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
    · rw [← mul_pow]
      exact pow_le_pow_left₀ ((tor 3).norm_nonneg _ _) (h.norm_le (hx.has.y1 i)) _
    · rw [← mul_pow]
      exact pow_le_pow_left₀ ((tor 3).norm_nonneg _ _) (k.norm_le (hx.has.y2 i)) _

theorem fst_op (s : ℝ) : (Y ι).Op s ((tor 3).pi ι) s Prod.fst 1 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun h => by rw [one_mul]; exact h.fst⟩

theorem snd_op (s : ℝ) : (Y ι).Op s ((tor 3).pi ι) (s-1) Prod.snd 1 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun h => by rw [one_mul]; exact snd_bd h⟩

theorem op1 (s : ℝ) (i : ι) :
    (Y ι).Op s (tor 3) s (fun y => y.1 i) 1 :=
  (fst_op s).atIndex i

theorem op2 (s : ℝ) (i : ι) :
    (Y ι).Op s (tor 3) (s-1) (fun y => y.2 i) 1 :=
  (snd_op s).atIndex i

theorem op_jet_all (s : ℝ) (k) :
    (Y ι).Op s ((tor 3).pi ι) (s-1) (fun y => y.jet k) 1 := /-impl-/ by
  cases k with
  | none =>
    have he : s-1 ≤ s := sub_le_self _ zero_le_one
    exact ((((tor 3).pi ι).op_lower he).comp (fst_op s)).mono (one_mul _).le
  | some k =>
    refine Fin.cases ?_ (fun j => ?_) k
    · exact snd_op s
    · simp only [State.jet, Fin.cases_succ]
      exact (((op_dp s j).pi ι).comp (fst_op s)).mono (one_mul _).le

theorem op_jet (s : ℝ) (k) (i : ι) :
    (Y ι).Op s (tor 3) (s-1) (fun y => y.jet k i) 1 :=
  (op_jet_all s k).atIndex i

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Bd.jet (h : (Y ι).Bd s x r) (k) (i : ι) :
    (tor 3).Bd (s-1) (x.jet k i) r := by
  simpa only [one_mul] using (op_jet s k i).bd h

variable {α : Type*} {u : α → State ι}

theorem lim_iff {l : Filter α} : (Y ι).Lim s u l x ↔
    (∀ i, (tor 3).Lim s (fun z => (u z).1 i) l (x.1 i)) ∧
    ∀ i, (tor 3).Lim (s-1) (fun z => (u z).2 i) l (x.2 i) := by
  refine ⟨fun h => ⟨fun i => (op1 s i).lim h, fun i => (op2 s i).lim h⟩, ?_⟩
  rintro ⟨h, k⟩
  have hx : (Y ι).Has s x := has_iff.mpr ⟨fun i => (h i).has, fun i => (k i).has⟩
  have hl := (tendsto_finsetSum Finset.univ (fun i _ => (h i).tendsto)).add
    (tendsto_finsetSum Finset.univ (fun i _ => (k i).tendsto))
  simp only [Finset.sum_const_zero, add_zero] at hl
  refine hx.lim_const.of_close ?_ hl
  filter_upwards [eventually_all.mpr fun i => (h i).ev,
    eventually_all.mpr fun i => (k i).ev] with z hf hg
  exact bd_l1 (fun i => ((hf i).sub (hx.y1 i)).bd) (fun i => ((hg i).sub (hx.y2 i)).bd)

theorem contOn_iff [TopologicalSpace α] {d : Set α} : (Y ι).ContOn s u d ↔
    (∀ i, (tor 3).ContOn s (fun z => (u z).1 i) d) ∧
    ∀ i, (tor 3).ContOn (s-1) (fun z => (u z).2 i) d :=
  ⟨fun h => ⟨fun i => (op1 s i).contOn h, fun i => (op2 s i).contOn h⟩,
    fun h z hz => lim_iff.mpr ⟨fun i => h.1 i z hz, fun i => h.2 i z hz⟩⟩

theorem mble_iff [MeasurableSpace α] {μ : Measure α} : (Y ι).Mble s u μ ↔
    (∀ i, (tor 3).Mble s (fun z => (u z).1 i) μ) ∧
    ∀ i, (tor 3).Mble (s-1) (fun z => (u z).2 i) μ := by
  refine ⟨fun h => ⟨fun i => (op1 s i).mble h, fun i => (op2 s i).mble h⟩, ?_⟩
  rintro ⟨h, k⟩
  constructor
  · filter_upwards [eventually_all.mpr fun i => (h i).ae,
      eventually_all.mpr fun i => (k i).ae] with z hf hg
    exact has_iff.mpr ⟨hf, hg⟩
  · rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact (h i).meas j
    · exact ((k i).meas j).const_smul ((tor 3).w j ^ (-1 : ℝ))

private def IsPrim (I : Set ℝ) (u f : ℝ → ℂ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I,
    IntervalIntegrable f volume a b ∧ u b = u a + ∫ t in a..b, f t

private theorem IsPrim.smul {I : Set ℝ} {u f : ℝ → ℂ} (h : IsPrim I u f) (c : ℝ) :
    IsPrim I (fun t => c • u t) (fun t => c • f t) := by
  intro a ha b hb
  obtain ⟨hi, e⟩ := h a ha b hb
  exact ⟨hi.smul c, by simp only [intervalIntegral.integral_smul, e, smul_add]⟩

private theorem IsPrim.of_smul {I : Set ℝ} {u f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (h : IsPrim I (fun t => c • u t) (fun t => c • f t)) :
    IsPrim I u f := by
  simpa only [inv_smul_smul₀ hc.ne'] using h.smul c⁻¹

theorem prim_iff {I : Set ℝ} {u f : ℝ → State ι} : (Y ι).Prim u f I ↔
    (∀ i, (tor 3).Prim (fun z => (u z).1 i) (fun z => (f z).1 i) I) ∧
    ∀ i, (tor 3).Prim (fun z => (u z).2 i) (fun z => (f z).2 i) I := by
  have pos (j) : 0 < (tor 3).w j ^ (-1 : ℝ) := Real.rpow_pos_of_pos ((tor 3).w_pos j) _
  constructor
  · intro h
    refine ⟨fun i j => h (.inl (i, j)), fun i j => ?_⟩
    change IsPrim I (fun z => (tor 3).read ((u z).2 i) j)
      (fun z => (tor 3).read ((f z).2 i) j)
    exact IsPrim.of_smul (pos j) (h (.inr (i, j)))
  · rintro ⟨h, k⟩ (⟨i, j⟩ | ⟨i, j⟩)
    · exact h i j
    · have hz : IsPrim I (fun z => (tor 3).read ((u z).2 i) j)
          (fun z => (tor 3).read ((f z).2 i) j) := k i j
      exact hz.smul ((tor 3).w j ^ (-1 : ℝ))

end Wave.Y
end

/-! ## Decomposing the principal part

A small device used in generator estimates and pair estimates. The principal
part written using wave jets, with **unit** cost for every coefficient and jet.

At tag t: coefficient (in raw or para products) given by `pick t` applied
to the principal coefficient field. Operator = derivative in direction
`index t` of `State.jet` slot `some (column t)`.
-/

namespace Wave.PrincipalTerm

/-- Mixed terms occur twice. -/
abbrev Tag := (Fin 3 × Fin 3) ⊕ (Bool × Fin 3)

@[expose] def index : Tag → Fin 3
  | .inl (i, _) | .inr (_, i) => i

@[expose] def column : Tag → Fin 4
  | .inl (_, j) => j.succ
  | .inr _ => 0

open ContinuousLinearMap in
@[expose] def pick : Tag → WP →L[ℝ] ℝ
  | .inl (i, j) => proj j ∘L proj i ∘L fst ..
  | .inr (_, i) => proj i ∘L snd ..

lemma pick_le (tag) (x : WP) : ‖pick tag x‖ ≤ ‖x‖ := by
  rcases tag with ⟨i, j⟩ | ⟨_, i⟩
  · exact (norm_le_pi_norm (x.1 i) j).trans
      ((norm_le_pi_norm x.1 i).trans (le_max_left ..))
  · exact (norm_le_pi_norm x.2 i).trans (le_max_right ..)

end Wave.PrincipalTerm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
