module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SplitBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Prox
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongSlope
import OAI.NumberTheory.Langlands.FullSub.LMSFullSub
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.TestMul
import OAI.NumberTheory.Langlands.LMS.Deterministic
import OAI.NumberTheory.Langlands.ConeContraction

/-!
## Necessity in Q:realize

Apply the split bill in the realized arithmetic. No density required of it;
instead we use agreement of measurements on the requested and old flags,
in particular for the pairing term. The tensor cost identity with zero means
gives exactly the RHS.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith LMS
open _root_.Filter MeasureTheory

namespace RaysProblem

open Langlands

section Internal

variable {S : Arith} [Ambient S] {A B : Row S.Bs}

theorem tensor_cost (f : S.generic A.asB) (hf : rk f = 0)
    (x : S.generic B.asB) (hx : rk x = 0)
    {a b : ℝ} (ha : S.rowCost f ≤ a) (hb : S.rowCost x ≤ b) :
    S.rowCost (S.generic.mul f x) ≤ ↑(a + b) := by
  rw [rowCost, Row.toScore_mul]
  change _ * (A.asB.bdl.tensor B.asB.bdl).degree.cost _ ≤ _
  rw [Bundle.cost_tensor]
  · rw [Row.mean_toScore, Row.mean_toScore, hf, hx, mul_zero, mul_zero, mul_zero, mul_zero,
      add_zero, EReal.coe_zero, sub_zero,
      ← dim_mul_rowCost, ← dim_mul_rowCost, Row.dim_mul]
    have hp := A.asB.dim_pos
    have hq := B.asB.dim_pos
    rw [show A.asB.bdl.rank = A.asB.dim from rfl, show B.asB.bdl.rank = B.asB.dim from rfl]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)))
      (by positivity))
    apply le_of_eq
    norm_cast
    field_simp
  · exact (A.asB.bdl.boundedSlopes_iff_bounded.mp A.boundedSlopes_asB).l2
  · exact (B.asB.bdl.boundedSlopes_iff_bounded.mp B.boundedSlopes_asB).l2

theorem anchor_zero (h : B.asB.bdl.Neutral) : S.hnFlag B = 0 := by
  apply B.asB.toScore.injective
  apply Score2.ext
  rw [toScore_hnFlag, Row.toScore_zero]
  exact congrArg Score.ge (S.neutral_degree h).hn_eq_zero

variable {I : Type} [Fintype I] [CompletionTheory.{0}] [JTheory.{0}]

/-- Internal split bill for f ⊗ x and translated test. -/
theorem pay
    (v : I → S.Place) (wt : ∀ i, (v i).weight = 1)
    (hc : Pairwise fun i j => (v i).Coprime (v j))
    (τ : ∀ i, Specialization (v i)) [∀ i, (τ i).Good]
    (f y : (S.generic.pull S.bs.inclR) A)
    (hf : (S.generic.pull S.bs.inclR).Split f) (hf' : rk f = 0)
    (hy : (S.generic.pull S.bs.inclR).Split y)
    (x : S.generic B.asB) (hx : rk x = 0)
    (hb : B.asB.bdl.Neutral) {c : ℝ} (h : S.rowCost x ≤ c)
    (g : (A.asB * B.asB).Iso (A.asB * B.asB)) :
    let k := fun z => S.generic.act g (S.generic.mul z 0)
    let z := S.generic.mul f x
    (∑ i, (τ i).solar.J z ((τ i).solar (k y))) -
      pairing z (k (coneAdd (S.hnFlag A) (dilate (Fintype.card I) y)))
    ≤ c - pairing f (S.hnFlag A) := by
  intro k z
  let T := S.generic.pull S.bs.inclR
  let d : (A * B).Iso (A * B) := S.bs.liftRowIso g
  have ek (z : T A) : k z = T.act d (T.mul z 0) := by
    simp only [T, pull_mul, FullSub.inclR_mulIso, act_refl]; rfl
  have hsec : k (S.hnFlag A) = S.hnFlag (A * B) := by
    rw [ek, ← anchor_zero hb]
    exact (congrArg _ (S.hnSection.mul A B).symm).trans (S.hnSection.act d)
  have es : T.Split (A := A * B) (k y) := by
    rw [ek]; exact (hy.mul (.zero _)).act d
  have hi : Isometry k :=
    (S.generic.isometry_act g).comp (S.generic.isometry_mul_left _ _)
  have kz : k 0 = 0 := by simp [k]
  rw [hi.coneAdd kz, hi.dilate kz, hsec]
  rw [← EReal.coe_le_coe_iff]
  have b := split_bill (A := A * B) v hc τ z _ es
  simp only [wt, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at b
  refine b.trans ?_
  rw [sub_eq_neg_add]
  exact tensor_cost (A := A) (B := B) f hf' x hx (split_cost hf).le h

end Internal

section Transport

variable {R S : Arith} [Full R] [BsClosed R] [Ambient S] {m : Map R S} (hm : m.Strong)
include hm

def bound : RowFun R.Bs S.Bs := by
  refine S.bs.liftR (R.bs.inclR.seq m.bundleR) ?_
  intro X
  obtain ⟨a, b, h⟩ := bs_boundedSlopes X
  change (m.bundle (bsBundle X)).BoundedSlopes
  exact ⟨a, b, by rwa [Bundle.slopesIn_iff_ae, hm.slope, ← Bundle.slopesIn_iff_ae]⟩

def mapgen : (R.generic.pull R.bs.inclR).Embedding
    (S.generic.pull (R.bs.inclR.seq m.bundleR)) :=
  (m.generic.pull R.bs.inclR).trans (S.generic.pullSeq _ _)

theorem splittings {A} {x : (R.generic.pull R.bs.inclR) A}
    (h : (R.generic.pull R.bs.inclR).Split x) :
    (S.generic.pull S.bs.inclR).Split (A := (bound hm).row A) (mapgen (m := m) x) := by
  induction h with
  | zero => rw [(mapgen (m := m)).map_zero]; exact .zero _
  | shift _ _ ih => rw [(mapgen (m := m)).map_shift]; exact .shift ih _
  | act _ e ih => rw [(mapgen (m := m)).map_act]; exact ih.act ((bound hm).rowIso e)
  | sum _ _ h i j =>
    rw [(mapgen (m := m)).map_sum, pull_sum]
    have a := i.sum j ((bound hm).same h)
    erw [pull_sum, FullSub.inclR_sumIso, act_refl] at a
    exact a.act (S.bs.liftRowIso (B := (bound hm).row h.sum) ((R.bs.inclR.seq m.bundleR).sumIso h))

theorem heights (A : Row R.Bs) :
    S.hnFlag ((bound hm).row A) = m.generic (R.hnFlag A) := by
  apply ((bound hm).row A).asB.toScore.injective
  apply Score2.ext
  rw [toScore_hnFlag]
  change (m.bundle A.asB.bdl).hn.ge =
    ((m.bundleR.row A.asB).toScore (m.generic (R.hnFlag A))).toScore.ge
  rw [m.generic_toScore, toScore_hnFlag]
  funext t
  exact hm.hn_ge _ t

end Transport

namespace Realization

variable [CompletionTheory.{0}] [HaveCanSpec]
  {R S : Arith} [Full R] [BsClosed R] [Ambient S]
  {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
  {I : Type} {v : I → R.Place} {P : RaysProblem L v}
  {m : Map R S} {τ : ∀ i, Specialization (m.place (v i))} [∀ i, (τ i).Good]

variable (p : P.Realization m τ)
open Requests

/-- Canonical identification comparing the realized row with its factors. -/
def task (A : Row R.Bs) (s : G) :
    (m.bundleR.row A.asB * p.F.row (L.sensorRow s)).Iso (p.F.row (L.cell A s)) :=
  (((L.inclR.seq p.F).bridge _ p.over (RowFun.grade_unique_bdl ..) A).symm.mul
    (.refl _)).trans (p.F.mulIso (L.inclR.row A) (L.sensorRow s))

variable {A : Row R.Bs} {s : G}

theorem tar (f : (R.generic.pull R.bs.inclR) A) (i)
    (X : ∀ i, P.M i (L.sensorRow s)) {x} (hx : (p.gen i).has (X i) x) :
    (p.gen i).has (target P.e f X i)
      (S.generic.act (p.task A s) (S.generic.mul (m.generic f) x)) := by
  unfold task
  rw [act_trans, act_mul, act_refl]
  exact (p.gen i).mul (p.gen_old i f) hx

/-- Realizing the test automorphism on old factor × sensor. -/
def testIso (g : (L.cell A s).Iso (L.cell A s)) :=
  ((p.task A s).trans (p.F.rowIso g)).trans (p.task A s).symm

theorem tst (y : (R.generic.pull R.bs.inclR) A)
    (g : (L.cell A s).Iso (L.cell A s)) (i) :
    (p.gen i).has (test P.e i g y)
      (S.generic.act (p.task A s)
        (S.generic.act (p.testIso g) (S.generic.mul (m.generic y) 0))) := by
  rw [testIso, act_trans, act_act_symm, act_trans]
  exact (p.gen i).act (p.tar y i 0 ((p.gen i).zero (L.sensorRow s))) g

theorem charge (i)
    {D : Row L.cat} {x y : P.M i D} {x' y'}
    (hx : (p.gen i).has x x') (hy : (p.gen i).has y y') :
    (P.sun i).J x (P.sun i y) = (τ i).solar.J x' ((τ i).solar y') := by
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hy' : p.loc i (P.sun i y) = (τ i).solar y' := by
    simpa using p.rays i hy 1 zero_le_one
  rw [p.isometric i hx ((p.gen i).zero _), ← (p.loc i).dist_map, p.rays i hx t ht, hy']

variable [JTheory.{0}]

theorem jt (i) (f y : (R.generic.pull R.bs.inclR) A)
    (X : ∀ i, P.M i (L.sensorRow s)) {x} (hx : (p.gen i).has (X i) x)
    (g : (L.cell A s).Iso (L.cell A s)) :
    (P.sun i).J (target P.e f X i) (P.sun i (test P.e i g y)) =
      (τ i).solar.J (S.generic.mul (m.generic f) x)
        ((τ i).solar (S.generic.act (p.testIso g) (S.generic.mul (m.generic y) 0))) := by
  rw [p.charge i (p.tar f i X hx) (p.tst y g i)]
  rw [(τ i).solar.map_act, (τ i).solar.laws.J_act]

theorem valuation (i) {D : Row L.cat} {x : P.M i D} {y} (hx : (p.gen i).has x y) :
    rk y = rk x := by
  have hy : p.loc i (P.sun i x) = (τ i).solar y := by simpa using p.rays i hx 1 zero_le_one
  rw [← (τ i).solar.laws.rank, ← hy, (p.loc i).rk_map, (P.sun i).laws.rank]

include p in
theorem budget [Fintype I] (hm : m.Strong) : P.Budget := by
  intro A f y hf hf' hy s X c hx g i
  obtain ⟨x, hw, hg⟩ := p.request hx
  have xr := (p.valuation i (hg i)).trans (P.mean hx i)
  let z := coneAdd (R.hnFlag A) (dilate (Fintype.card I) y)
  let B := (p.F.row (L.sensorRow s)).asBs (p.neutral s).boundedSlopes
  have hi := m.generic.isometry (A := A.asB)
  have hi' := m.generic.map_zero A.asB
  filter_upwards [(p.isometric i).ae_pairing (P.sam i).d
    (p.tar f i X (hg i)) (p.tst z g i)] with _ eq
  simp_rw [fun j => p.jt j f y X (hg j) g]
  rw [eq, (S.generic.isometry_act _).pairing (S.generic.act_zero _)]
  rw [← hi.pairing hi', hi.coneAdd hi', hi.dilate hi', ← heights hm]
  exact pay (B := B) (fun i => m.place (v i)) (fun i => P.weight i)
    (fun _ _ h => (m.coprime_iff rfl rfl).mpr (P.coprime h)) τ
    _ _ (splittings hm hf) ((m.generic.rk_map _).trans hf')
    (splittings hm hy) x xr (p.neutral s) hw (p.testIso g)

end Realization

public theorem Feasible.budget [CompletionTheory.{0}] [HaveCanSpec] [JTheory.{0}]
    {R : Arith} [Full R] [BsClosed R]
    {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
    {I : Type} [Fintype I] {v : I → R.Place} {P : RaysProblem L v}
    (h : P.Feasible) : P.Budget := by
  obtain ⟨_, _, _, _, _, hm, ⟨p⟩⟩ := h
  exact p.budget hm
