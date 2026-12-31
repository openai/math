module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Extrapolate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# From the centered line to seams with both ends

Attaching box requests yields both-ended seams with middle pattern.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

variable {N : Type}

section
variable {B : Samples N}

variable {D : ProbeData} {X : Type} [Finite X]
variable {ι : Type} [Finite ι]

lemma finprod_shift (x : ι → Probe D X) (c : ι → ℝ) :
    (∏ᶠ i, (x i).shift (c i)) = (∏ᶠ i, x i).shift ↑(∑ᶠ i, c i) := by
  classical
  let := Fintype.ofFinite ι
  simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Probe.mul_shift, Probe.shift_mul, Probe.shift_shift,
      Finset.prod_insert hi, Finset.sum_insert hi, EReal.coe_add]

lemma vert_finprod (t : ℝ) (f : ι → B.Pack X) :
    B.vert t (∏ᶠ i, f i) = ∏ᶠ i, B.vert t (f i) := by
  let v : B.Pack X →* B.Pack X := { toFun := B.vert t
                                    map_one' := B.vert_one t
                                    map_mul' := B.vert_mul t }
  exact map_finprod (f := f) v (Set.toFinite _)

lemma pull_finprod {Y : Type} [Finite Y] (g : Y → X) (f : ι → B.Pack X) :
    B.pull g (∏ᶠ i, f i) = ∏ᶠ i, B.pull g (f i) := by
  let v : B.Pack X →* B.Pack Y := { toFun := B.pull g
                                    map_one' := B.pull_one _
                                    map_mul' := B.pull_mul _ }
  exact map_finprod (f := f) v (Set.toFinite _)

lemma ereal_coe_finsum (c : ι → ℝ) : ((∑ᶠ i, c i : ℝ) : EReal) = ∑ᶠ i, (c i : EReal) := by
  let f : ℝ →+ EReal := { toFun := (↑)
                          map_zero' := EReal.coe_zero
                          map_add' := EReal.coe_add }
  exact map_finsum (f := c) f (Set.toFinite _)

end

namespace Line

variable {g : Show} {x : Story} {s : ℕ} {B : Samples N}

section
variable (f f' : ∀ i : x.Slot s, B.Pack (x.lab i))

lemma collect_mul :
    collect x s B (fun i => f i * f' i) = collect x s B f * collect x s B f' := by
  unfold collect
  simp_rw [B.pull_mul]
  exact finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)

lemma vert_collect (t : ℝ) :
    B.vert t (collect x s B f) = collect x s B (fun i => B.vert t (f i)) := by
  simp only [collect, vert_finprod, B.vert_pull]

variable {p : Nat.Primes} {j : B.sample p}

lemma collect_apply :
    collect x s B f p j = ∏ᶠ i, (f i p j).pull (fun (w : x.Word s) => w i) := by
  let := Fintype.ofFinite (x.Slot s)
  simp only [collect, finprod_eq_prod_of_fintype, Finset.prod_apply]
  rfl

lemma collect_congr (h : ∀ i, f i p j = f' i p j) :
    collect x s B f p j = collect x s B f' p j := by
  simp only [collect_apply, h]

lemma collect_price :
    (collect x s B f p j).price = ∑ᶠ i, (f i p j).price := by
  let := Fintype.ofFinite (x.Slot s)
  rw [collect_apply, finprod_eq_prod_of_fintype, Probe.price_pi, finsum_eq_sum_of_fintype]

variable {f f'}

lemma collect_le_shift {c : x.Slot s → ℝ}
    (h : ∀ i, f i p j ≤ (f' i p j).shift (c i)) :
    collect x s B f p j ≤ (collect x s B f' p j).shift ↑(∑ᶠ i, c i) := by
  rw [collect_apply, collect_apply, ← finprod_shift]
  let := Fintype.ofFinite (x.Slot s)
  simp only [finprod_eq_prod_of_fintype]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [← Probe.pull_shift]
  exact Probe.pull_mono _ (h i)

end

variable (g x s B) (a : Apt N)

lemma collect_score (z : Book N) (f : ∀ i : x.Slot s, x.lab i → ℝ) :
    collect x s B (fun i => B.score z id (f i)) =
      B.score z id (fun w => ∑ᶠ i, f i (w i)) := by
  let := Fintype.ofFinite (x.Slot s)
  simp only [collect, finprod_eq_prod_of_fintype, B.pull_score, finsum_eq_sum_of_fintype]
  funext p j
  simp only [Finset.prod_apply]
  exact ((B.loc p j).D.score_pi z (fun i (w : x.Word s) => w i) f).symm

lemma collect_record (z : Book N) :
    collect x s B (fun _ => B.record z id) = B.record z id := by
  simpa only [Samples.record, Pi.zero_def, finsum_zero] using collect_score x s B z (fun _ _ => 0)

variable [Nontrivial N] [VerticalSystem]

def slot (v t u : ℝ) (i : x.Slot s) : B.Pack (x.lab i) :=
  fun p j => (x.slotPly (B.loc p j) a (hopper B p j) s v t u i).val

lemma sheet_eq (v t u : ℝ) :
    sheet B a x s v t u = collect x s B (slot x s B a v t u) := by
  let := Fintype.ofFinite (x.Slot s)
  funext p j
  rw [collect_apply, finprod_eq_prod_of_fintype, sheet, Story.ply, State.val_iSup_prod]
  rfl

def full : (i : x.Slot s) → ℝ → B.Pack (x.lab i)
  | .inr (.inl i) => sharpPack g s B a (x.box i.1) i.2.1
  | .inl i => Photo.pack (x.phys i.1) g s B a
  | .inr (.inr i) => stripped g x s B a (.inr (.inr i))

/-- Bottom in global coordinates. -/
def low (i : x.Slot s) (t : ℝ) :=
  B.vert (-(t * g.h s)) (full g x s B a i t)

def swatch (t : ℝ) :=
  collect x s B (fun i => low g x s B a i t)

def extra : (i : x.Slot s) → ℝ → B.Pack (x.lab i)
  | .inr (.inl i) => sharpPack g s B a (x.box i.1) i.2.1
  | .inl _ => fun _ => 1
  | .inr (.inr _) => fun _ => 1

def boxMap (i : x.BoxSlot s) (w : x.Word s × x.Word s) :
    (x.box i.1).c.letters :=
  w.1 (.inr (.inl i))

set_option backward.isDefEq.respectTransparency.types false in
lemma full_eq (i : x.Slot s) (t : ℝ) :
    full g x s B a i t = stripped g x s B a i t * extra g x s B a i t := by
  rcases i with i | (i | i)
  · rw [extra, mul_one]; rfl
  · rw [full, stripped, extra]
    funext p j
    simp only [Pi.mul_apply, sharpPack, heatPack, ← State.val_sup]
    symm
    congr 1
    refine sup_eq_right.mpr ?_
    exact le_sup_of_le_left le_sup_left
  · rw [extra, mul_one]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma requests_eq (t) :
    requests g x s B a (boxMap x s) t =
      B.pull Prod.fst (collect x s B (fun i => extra g x s B a i t)) := by
  rw [requests, collect, pull_finprod]
  let := Fintype.ofFinite (x.PhysSlot s)
  let := Fintype.ofFinite (x.BoxSlot s)
  let := Fintype.ofFinite x.H
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [extra, B.pull_one, Finset.prod_const_one, mul_one, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  funext p j
  simp only [Samples.pull, ← Probe.pull_comp]
  rfl

variable {B}

lemma keep (wire : ℝ → B.Pack (x.Word s × x.Word s)) (t : ℝ) :
    line g x s a wire t * requests g x s B a (boxMap x s) t =
      B.vert (t * g.h s) (seam (wire t) (swatch g x s B a t) (top x s B a t)) := by
  rw [requests_eq, line, mul_assoc, ← B.pull_mul, seam, mul_right_comm (wire _),
    B.vert_mul _ (_ * _) _, B.vert_pull, swatch, vert_collect]
  simp only [low, B.vert_vert, neg_add_cancel, B.vert_zero, full_eq, collect_mul]
  rfl

lemma take (wire : ℝ → B.Pack (x.Word s × x.Word s)) (f) :
    line g x s a wire 1 * B.score 0 Prod.fst f * requests g x s B a (boxMap x s) 1 =
      B.vert (1 * g.h s) (seam (wire 1) (swatch g x s B a 1) (top x s B a 1) *
        tag B g s f) := by
  rw [B.vert_mul, ← keep, mul_right_comm, tag, B.vert_score]
  rw [show higher (1 * g.h s) ((0,-g.h s) : Book N) = 0 by simp [higher]]

end Line


end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
