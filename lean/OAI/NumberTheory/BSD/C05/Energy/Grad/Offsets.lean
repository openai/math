module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Mean
import OAI.NumberTheory.BSD.C05.Energy.Grad.Forcing

/-!
# Central offsets

Bookkeeping for charges shifted by a central charge; the latter may only be
implicit (requests needn't be formally equal).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open HeckeWeil.AR ShaFiniteness LatPi

variable {P : Paint} {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
section
variable (D : ∀ i, MatrixDegree P (M i))

/-- Cost of central tilt. -/
def cost (q : Request P (LatPi M)) (s : ι → ℝ) : ℝ :=
  (pi D).eval q (central s) + size (central (M := M) s)^2 / 2

@[simp] lemma cost_zero (q : Request P (LatPi M)) : cost D q 0 = 0 := by
  simp [cost]

lemma cost_smul (q : Request P (LatPi M)) (s : ι → ℝ) (a : ℝ) :
    cost D (a • q) (a • s) = a^2 * cost D q s := by
  rw [cost, cost, eval_smul, eval_central_smul, ← pair_self, pair_central_smul, pair_comm,
    pair_central_smul, pair_self]
  ring

/-- Add a central offset to a request (modulo pay equivalence). -/
structure Offset (q : Request P (LatPi M)) (s : ι → ℝ) (q' : Request P (LatPi M)) : Prop where
  fst : q'.1 = q.1
  pay_left (r : Request P (LatPi M)) :
    (pi D).pay 0 q' r = (pi D).pay 0 q r + (pi D).eval r (central s)

namespace Offset

variable {D} {q q' r r' : Request P (LatPi M)} {s t : ι → ℝ}

lemma add (h : Offset D q s q') (k : Offset D r t r') :
    Offset D (q+r) (s+t) (q'+r') where
  fst := by rw [Prod.fst_add, Prod.fst_add, h.fst, k.fst]
  pay_left u := by
    rw [pay_add_left, h.pay_left, k.pay_left, pay_add_left, eval_central_add, add_add_add_comm]

lemma smul (h : Offset D q s q') (a : ℝ) :
    Offset D (a • q) (a • s) (a • q') where
  fst := by rw [Prod.smul_fst, Prod.smul_fst, h.fst]
  pay_left u := by
    rw [pay_smul_left, h.pay_left, mul_add, pay_smul_left, eval_central_smul]

lemma ok_iff (h : Offset D q s q') (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    (pi D).OK q' ↔ (pi D).OK q := by
  rw [MatrixDegree.ok_iff _ hq', MatrixDegree.ok_iff _ hq, h.fst]

lemma eval (h : Offset D q s q') (x : F (LatPi M)) :
    (pi D).eval q' x = (pi D).eval q x + pair (central s) x := by
  rw [pair_comm]
  simpa using h.pay_left (atom x 1)

lemma pay (h : Offset D q s q') (k : Offset D r t r') (e : P.Euler) :
    (pi D).pay e q' r' + cost D q s + cost D r t =
      (pi D).pay e q r + cost D (q+r) (s+t) := by
  rw [(pi D).pay_euler e q' r', h.fst, k.fst, h.pay_left, k.eval, pay_zeroEuler_comm,
    k.pay_left, pay_zeroEuler_comm, (pi D).pay_euler e q r]
  let z := fun u => (central u : F (LatPi M))
  have sz : size (z (s+t))^2 = size (z s)^2 + size (z t)^2 + 2 * pair (z t) (z s) := by
    unfold z
    rw [← pair_self, pair_central_add, pair_comm (z (s+t)), pair_central_add,
      pair_comm (z (s+t)), pair_central_add, pair_self, pair_self, pair_comm (z s)]
    ring
  rw [cost, cost, cost, eval_add, eval_central_add _ q, eval_central_add _ r]
  unfold z at sz
  rw [sz]
  ring

lemma tax (h : Offset D q s q') :
    (pi D).tax q' = (pi D).tax q + 2 * cost D q s := by
  rw [MatrixDegree.tax, MatrixDegree.tax, h.pay_left, h.eval, pair_self, pay_zeroEuler_comm,
    h.pay_left, cost]
  ring

set_option maxHeartbeats 800000 in
lemma channel (h : Offset D q s q') (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    (pi D).channel q' = ((pi D).channel q).tilt (central s) := by
  refine Degree.ext ((pi D).channel q') (((pi D).channel q).tilt (central s)) (fun _ => Iff.rfl) fun u hu => ?_
  rw [((pi D).channel q).d_tilt hu, d_channel _ hq' hu, d_channel _ hq hu, pair_comm]
  simpa only [MatrixDegree.eval, spread_indic] using h.eval (indic u)

lemma energy (h : Offset D q s q') (hq : (pi D).OK q) (hq' : 0 ≤ q') :
    (pi D).energy q' = (pi D).energy q + cost D q s := by
  rw [MatrixDegree.energy, h.channel hq.nonneg hq', energy_of_channel_tilt D hq, cost]

lemma obj (h : Offset D q s q') (hq : 0 ≤ q) (hq' : 0 ≤ q')
    {x : F (LatPi M)} (hx : (pi D).Simple x) :
    (pi D).obj q' (slide s x) = (pi D).obj q x + cost D q s := by
  rw [← (pi D).obj_channel hq' (simple_slide D hx s).regular,
    h.channel hq hq', obj_of_channel_tilt D hx hq, cost]

end Offset
end

/-! ## Lifting requests up to offset -/

open Filter

variable {L : Type*} [RankLat L]

section Lift
variable {D : MatrixDegree P L} {g : Grading L} {hg : D.GradingRegular g}

structure Lifted (D : MatrixDegree P L) (hg : D.GradingRegular g)
    (q : Request P g.Gr) (s : g.I → ℝ) (q' : Request P L) : Prop where
  offset : Offset (D.cell hg) q s (Request.map g.gradeF q')
  aligned : ∀ x ∈ q'.2.support, g.AlignedF x

variable {q r : Request P g.Gr} {q' r' : Request P L} {s t : g.I → ℝ}

lemma Lifted.pay (h : D.Lifted hg q s q') (k : D.Lifted hg r t r') (e : P.Euler) :
    D.pay e q' r' + cost (D.cell hg) q s + cost (D.cell hg) r t =
      (D.graded hg).pay e q r + cost (D.cell hg) (q+r) (s+t) := by
  rw [← D.pay_grade (hg := hg) h.aligned k.aligned e]
  exact h.offset.pay k.offset e

lemma Lifted.smul (h : D.Lifted hg q s q') (a : ℝ) :
    D.Lifted hg (a • q) (a • s) (a • q') where
  offset := by rw [map_smul]; exact h.offset.smul a
  aligned x hx := h.aligned x (by
    rw [Finsupp.mem_support_iff] at hx ⊢
    exact fun he => hx (show a * q'.2 x = 0 by rw [he, mul_zero]))

lemma Lifted.tax (h : D.Lifted hg q 0 q') :
    D.tax q' = (D.graded hg).tax q := by
  rw [MatrixDegree.tax, ← D.pay_grade (hg := hg) h.aligned h.aligned]
  simpa only [cost_zero, mul_zero, add_zero, graded, MatrixDegree.tax] using h.offset.tax

lemma Lifted.obj_le (h : D.Lifted hg q s q') (hq : 0 ≤ q) (hq' : D.OK q')
    {x : F g.Gr} (hx : (D.graded hg).Simple x) (ho : g.OrderedF (slide s x)) :
    (D.graded hg).obj q x + cost (D.cell hg) q s ≤ D.energy q' := by
  rw [graded, ← h.offset.obj hq (Request.map_nonneg _ hq'.nonneg) hx,
    ← graded, ← D.obj_concat ho]
  exact hq'.obj_le (D.simple_concat (hg := hg) (simple_slide _ hx s) ho).regular

lemma Lifted.energy_add_le (h : D.Lifted hg q s q') (k : D.Lifted hg r t r')
    (hqr : (D.graded hg).OK (q+r)) (hqr' : 0 ≤ q'+r') :
    D.energy (q'+r') ≤ (D.graded hg).energy (q+r) + cost (D.cell hg) (q+r) (s+t) := by
  have o := h.offset.add k.offset
  rw [← map_add] at o
  have hp := Request.map_nonneg g.gradeF hqr'
  rw [graded, ← o.energy hqr hp]
  exact D.energy_le_grade hqr' ((o.ok_iff hqr.nonneg hp).mpr hqr)

/-- Extend a family by one. -/
def padLift {T : Type*} (f : ι → T) (x : T) : Option ι → T
  | none => x
  | some i => f i

omit [Fintype ι] in
lemma padLift_nonneg {a : ι → ℝ} {b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ padLift a b := by
  rintro (_ | i)
  · exact hb
  · exact ha i

/-- Lift a family of charges, using a common steep slide vector;
the lift is aligned and upon grading differs by a central offset. -/
structure Overcast (D : MatrixDegree P L) (hg : D.GradingRegular g)
    (U : ι → F g.Gr) where
  steep : g.I → ℝ
  anti : StrictAnti steep
  V : Option ι → F L
  simple : ∀ j, D.Simple (V j)
  lifted (X) (a : ι → ℝ) (b : ℝ) :
    D.Lifted hg (ask X U a) ((b + ∑ i, a i) • steep) (ask X V (padLift a b))

lemma exists_overcast {U : ι → F g.Gr} (hu : ∀ i, (D.graded hg).Simple (U i)) :
    Nonempty (D.Overcast hg U) := by
  have hs (j) : (D.graded hg).Simple (padLift U 0 j) := by
    cases j with
    | none => exact (D.graded hg).simple_zero
    | some i => exact hu i
  obtain ⟨t,ht,ho⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr fun j =>
    g.eventually_orderedF_slide g.strictAnti_prefixScore (hs j).simple)).exists
  let v := t • g.prefixScore
  let V (j) := g.concatF (slide v (padLift U 0 j))
  have he (j) : g.gradeF (V j) = slide v (padLift U 0 j) := g.gradeF_concatF (ho j)
  refine ⟨⟨v, ?_, V, fun j => D.simple_concat (hg := hg) (simple_slide _ (hs j) v) (ho j), ?_⟩⟩
  · exact fun _ _ h => mul_lt_mul_of_pos_left (g.strictAnti_prefixScore h) ht
  intro X a b
  refine ⟨⟨rfl, fun u => ?_⟩, fun x hx => ?_⟩
  · rw [Request.map_ask]
    simp only [he, ask_eq, pay_add_left, pay_sum_left, pay_atom_left,
      eval_slide _ _ (hs _), eval_central_smul]
    rw [Fintype.sum_option]
    simp only [padLift, eval_at_zero, zero_add, mul_add, Finset.sum_add_distrib,
      add_mul, Finset.sum_mul]
    ring
  · obtain ⟨j,rfl⟩ := Request.exists_eq_of_ask hx
    exact g.alignedF_concatF (ho j)

end Lift
end OAI.NumberTheory.BSD.Paints.MatrixDegree
