module

public import OAI.NumberTheory.Langlands.PassiveGraph
import OAI.NumberTheory.Langlands.CAT0PairingBounds
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Masked extraction of a positive block bound

Suppose we have a state `x`, and lower bounds for pairing with the
positive flags of a family of columns
`(v i, L * v i)` (in mask block and output block). Each column read in
its own SplitBook. To get the bound against the graph flag, we need:
* agreement between books on that graph;
* agreement on signed output axes;
* a cost upper bound for the family against arbitrary states after
  projection to the mask block (the `v i` part).

Then we can infer a lower bound against the image of `L`, if a split
factoring onto says it is exactly a particular block idempotent.
Requires also lower bounds against both signs of the mask block. This
uses graph projection (see `PassiveGraph`) plus leakage dilution (see
`SplitSum`) through multiple mask copies.

Also lemma for deriving a bound vs one column via tag composition.
-/

public section

namespace OAI.NumberTheory.Langlands

section Metric

variable {A S : Type*} [Fintype A] [MetricSpace S] [Zero S] [CAT0Cone S]

lemma pairing_add_nonneg {x y z : S} (hy : 0 ≤ pairing x y) (hz : 0 ≤ pairing x z) :
    0 ≤ pairing x (coneAdd y z) := by
  rw [pairing_comm] at hy hz ⊢
  exact (add_nonneg hy hz).trans (pairing_coneAdd_ge ..)

-- Jensen from a maximizer of the pairing cost functional.
private lemma jensen
    (y : A → S) (g : S)
    (high : dist g 0 ^ 2 ≤ ∑ i, pairing g (y i))
    (low : ∀ z, 2 * ∑ i, pairing z (y i) ≤ dist z 0 ^ 2 + dist g 0 ^ 2)
    (x : S) : ∑ i, pairing x (y i) ≤ pairing x g := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let t := ε / (dist x 0 ^ 2 + 1)
  have ht : 0 < t := by unfold t; positivity
  have htε : t * dist x 0 ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans
      (div_mul_cancel₀ _ (by positivity : dist x 0 ^ 2 + 1 ≠ 0)).le
  have h := low (coneAdd (dilate t x) g)
  rw [← pairing_self, pairing_coneAdd_self, pairing_self (dilate t x),
    dist_dilate_zero _ ht.le, pairing_dilate _ _ ht.le, pairing_self] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pairing_coneAdd_ge (dilate t x) g (y i))
  simp only [Finset.sum_add_distrib, pairing_dilate _ _ ht.le, ← Finset.mul_sum] at hs
  rw [← mul_le_mul_iff_right₀ ht]
  linear_combination h / 2 + high + hs + t / 2 * htε + t / 2 * hε.le

end Metric

namespace SplitBook

open PageMatrix

variable {R A D I S : Type*}
  [Ring R] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype D]
  [MetricSpace S] [Zero S] [CAT0Cone S]

local notation "ι" => inc (R := R)
local notation "π" => prj (R := R)

/-- Tag composition. `C`: tags to output; `u`: chosen tag coefficients.
Dummy reading has `-u` on tags, `v` on masks. Result turns the tag
coefficients into `C*u` on outputs. -/
theorem compose_bound (P : SplitBook (Matrix I I R) S)
    {T B : Type*} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    {a : A ↪ I} {t : T ↪ I} {d : D ↪ I}
    (hta : Apart t a) (htd : Apart t d) (had : Apart a d)
    {x : S} {L : Matrix D A R} {C : Matrix D T R}
    {u : Matrix T B R} {v : Matrix A B R}
    (hu : C * u = L * v) (hv : CSplit v)
    (graph_lb : 0 ≤ pairing x (P.cpos (graph t d C)))
    (tags_lb : 0 ≤ pairing x (P.neg (zone t)))
    (dummy_lb : 0 ≤ pairing x (P.cpos (ι a * v - ι t * u))) :
    0 ≤ pairing x (P.cpos (graph a d L * v)) := by
  have eq : graph a d L * v =
      (ι a * v - ι t * u) - graph t d C * (π t * (ι a * v - ι t * u)) := by
    rw [Matrix.mul_sub (π t), hta.prj_inc_assoc, prj_inc_assoc, zero_sub, Matrix.mul_neg,
      sub_neg_eq_add, graph, graph, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hu, ← add_assoc, sub_add_cancel]
  have fold := P.cpos_comp (htd.prj_graph C) eq ((had.split_graph L).mul hv)
  rw [← fold.eq, P.cneg_prj]
  exact pairing_add_nonneg (pairing_add_nonneg dummy_lb graph_lb) tags_lb

variable [CompleteSpace S]

/-- Derive a bound against a graph. Here `P` reads the graph itself;
`Q` the individual probes, and the mask cost comparisons. -/
theorem graph_bound (P : SplitBook (Matrix I I R) S) (Q : A → SplitBook (Matrix I I R) S)
    (hp : P.Normalized) (hq : ∀ i, (Q i).Normalized)
    {a : A ↪ I} {d : D ↪ I} (had : Apart a d)
    (dpos : ∀ i, P.pos (zone d) = (Q i).pos (zone d))
    (dneg : ∀ i, P.neg (zone d) = (Q i).neg (zone d))
    {L : Matrix D A R}
    (agree : ∀ i, P.cpos (graph a d L) = (Q i).cpos (graph a d L))
    (v : A → Matrix A Unit R) (hv : ∀ i, CSplit (v i))
    (cost : ∀ z, 2 * ∑ i, pairing z ((Q i).cpos (ι a * v i)) ≤ dist z 0 ^ 2 + Fintype.card A)
    {x : S} (low : ∀ i, 0 ≤ pairing x ((Q i).cpos (graph a d L * v i))) :
    0 ≤ pairing x (P.cpos (graph a d L)) := by
  have splitG := had.split_graph L
  have sqG := P.cpos_size hp a splitG
  let y i := (Q i).cpos (graph a d L * v i)
  refine le_trans (Finset.sum_nonneg fun i _ => low i) (jensen y _ ?_ ?_ _)
  · have step (i) : 1 ≤ pairing (P.cpos (graph a d L)) (y i) := by
      have split := splitG.mul (hv i)
      have size : dist (y i) 0 ^ 2 = 1 := by
        simpa using (Q i).cpos_size (hq i) (cell (a i)) split
      rw [← size, agree i]
      exact (Q i).cpos_le_pair splitG split ⟨_, rfl⟩
    rw [sqG]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  · intro z
    obtain ⟨w, hw⟩ := (P.opposite (zone_idem d)).exists_pairTrip z
    rw [sqG]
    have hwz := pow_le_pow_left₀ dist_nonneg hw.radius 2
    refine le_trans ?_ ((cost w).trans (add_le_add_left hwz _))
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    have eq : ι a * v i =
        graph a d L * v i - zone (R := R) d * (graph a d L * v i) := by
      rw [graph, Matrix.add_mul, Matrix.mul_assoc, zone, Matrix.mul_assoc (ι d) (π d),
        Matrix.mul_add (π d), had.symm.prj_inc_assoc, prj_inc_assoc, zero_add, add_sub_cancel_right]
    have fold := (Q i).cpos_fold (zone_idem d) eq ((split_inc a).mul (hv i))
    rw [dpos i, dneg i] at hw
    exact hw.test fold.eq fold.radius

omit [CompleteSpace S] in
/-- Extraction via many copies. After lower bounds versus each graph
are derived (using `graph_bound`, say). -/
theorem extract [DecidableEq D]
    (P : SplitBook (Matrix I I R) S) (hp : P.Normalized)
    {J : Type*} [Fintype J] (a : J → (A ↪ I)) {d : D ↪ I}
    (haa : Pairwise fun i j => Apart (a i) (a j)) (had : ∀ i, Apart (a i) d)
    {L : Matrix D A R} {b : Matrix D D R} (h : Hits L b)
    {x : S} {cap η : ℝ} (hx : dist x 0 ^ 2 ≤ cap)
    (hpos : ∀ i, 0 ≤ pairing x (P.pos (zone (a i))))
    (hneg : ∀ i, 0 ≤ pairing x (P.neg (zone (a i))))
    (hg : ∀ i, 0 ≤ pairing x (P.cpos (graph (a i) d L)))
    (hη : 0 ≤ η) (hn : 0 < Fintype.card J)
    (hbig : Fintype.card A * cap ≤ Fintype.card J * η ^ 2) :
    -η ≤ pairing x (P.pos (box d b)) := by
  choose k sub eq using fun i => P.graph_project (had i) h
  have hk : OrthogonalIdempotents k := by
    refine ⟨fun i => (sub i).left, fun {i j} hij => ?_⟩
    exact (((haa hij).orth.of_sub (sub i)).symm.of_sub (sub j)).rev
  have hb := box_sub d h.idem
  refine P.dilute hk hb.left ?_ ?_ ?_ hx hη hn hbig
  · intro i
    exact ((((had i).orth.of_sub (sub i)).symm.of_sub hb)).symm
  · intro i
    rw [← eq]
    exact pairing_add_nonneg (pairing_add_nonneg (hg i) (hpos i)) (hneg i)
  · intro i
    exact (P.rk_le_of_sub (sub i)).trans (P.rk_zone hp (a i)).le

end SplitBook

end OAI.NumberTheory.Langlands
