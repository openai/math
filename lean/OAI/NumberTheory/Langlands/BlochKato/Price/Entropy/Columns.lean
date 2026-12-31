module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear.Track
public import OAI.NumberTheory.Langlands.BlochKato.Price.Opposite
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Restrict
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear.Frobenius
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Probe
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.MomentCalc

/-!
# Column moments via opposite; rearrangement and optimal exponent

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac
open Set MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y Z : C}

namespace Moment

/-- Column moment root formulas, including enclosure and rate. -/
def ColumnRoots (r : Rank C) (p : ℝ) (f : Mor X Y) : Prop :=
  Roots p (r.val f) ((L r p).val f)
    (fun n => M r.op p (powArr f n).op)
    (fun n => m r.op p (powArr f n).op)

lemma pow_op (f : Mor X Y) (n : ℕ)
    {α : Type} (c : ∀ {X Y : C.op}, Mor X Y → α) :
    c (powArr f.op n) = c (powArr f n).op := by
  induction n generalizing c with
  | zero => rfl
  | succ _ ih => exact ih (fun g => c (f.op ⊗ₐ g))

open Trim

lemma L_op (r : Rank C) (f : Mor X Y) {p : ℝ} (hp : 1 ≤ p) :
    (L r p).val f = (R r.op p).val f.op := by
  have h : 0 < p := zero_lt_one.trans_le hp
  have k : Cut 0 p⁻¹ := ⟨le_rfl, by positivity, inv_le_one_of_one_le₀ hp⟩
  have a : Step p⁻¹ r.op (L r p).op := by simpa [whole, L] using (k.duet r).2
  have b := rightStep r.op hp
  exact NNReal.eq (tendsto_nhds_unique (a.roots f.op).lim_low (b.roots f.op).lim_low)

theorem columnRoots (r : Rank C) (f : Mor X Y)
    {p : ℝ} (hp : 1 ≤ p) : ColumnRoots r p f := by
  have hi n := pow_op f n (fun g => M r.op p g)
  have lo n := pow_op f n (fun g => m r.op p g)
  simp only [ColumnRoots, L_op r f hp, ← hi, ← lo]
  exact roots r.op f.op hp

/-- Well-definedness of the supremum as used. -/
lemma m_lub (r : Rank C) (f : Mor X Y) {p : ℝ} (hp : 1 ≤ p) :
    let s := (fun a => a ^ (p - 1) * tail r f a) '' Ioc (0 : ℝ) 1
    s.Nonempty ∧ IsLUB s (m r p f) := by
  intro s
  have h : s.Nonempty := (nonempty_Ioc.mpr zero_lt_one).image _
  exact ⟨h, isLUB_csSup h ⟨_, fun _ ha =>
    (m_greatest r f hp).2 (image_mono Ioc_subset_Icc_self ha)⟩⟩

end Moment

namespace Rear
open Moment Quantile

/-- Pair row and column quantiles. -/
def W (r : Rank C) (f : Mor X Y) (g : Mor Z X) :=
  pairing (r.dim X) (law r f) (law r.op g.op)

def bounds (r : Rank C) (f : Mor X Y) (g : Mor Z X) :=
  choices (fun p => (R r p).val f) (fun q => (L r q).val g)

def Optimal (r : Rank C) (f : Mor X Y) (g : Mor Z X) : Prop :=
  (bounds r f g).Nonempty ∧ IsGLB (bounds r f g) (sInf (bounds r f g)) ∧
  Tendsto (fun n => root n (W r (powArr f n) (powArr g n))) atTop
    (𝓝 (sInf (bounds r f g)))

private lemma cash (r : Rank C) (f : Mor X Y) (a : unitInterval) (s : Scalars C)
    (e : cost r s = a) :
    tail r f a = cost r (bip.lift (tScalar s X) f) - (a : ℝ) * (r.dim X : ℝ) := by
  rw [tail]
  have h := probe_cash r f s 1
  rw [e, cost_one, one_scalar] at h
  rw [h]

private lemma op_tScalar (s : Scalars C) (X : C) :
    (tScalar s X).op = tScalar s.op X.op :=
  ((Mor.seq_assoc (tLUnit X).inv (s ▷ₐ X) (tLUnit X).hom).symm)

/-- Rearrangement inequality. -/
theorem rearrange (r : Rank C) (f : Mor X Y) (g : Mor Z X) :
    (r.val (g ≫ₐ f) : ℝ) ≤ W r f g := by
  obtain ⟨_, _, q, F, k, ⟨S⟩⟩ := provision r
  have ko : r.op.Keeps q.op F.op := fun _ _ h => k h.unop
  rw [← k, F.map_seq]
  refine cut S (F.map f) (F.map g) (law_pick r f) (law_pick r.op g.op) ?_ ?_
  · intro a
    rw [bill_law, ← tail_natural k]
    exact cash q (F.map f) _ _ (S.value a)
  · intro b
    rw [bill_law, ← tail_natural ko]
    change tail q.op (F.map g).op b = _
    rw [cash q.op _ b (S.coin b).op (S.value b),
      ← op_tScalar (S.coin b) (F X)]
    rfl

theorem optimal (r : Rank C) (f : Mor X Y) (g : Mor Z X) :
    Optimal r f g := by
  have u := row_lane r f _ (fun _ _ => rfl)
  have v := row_lane r.op g.op (fun p => (L r p).val g)
    (fun _ hp => by rw [L_op r g hp.le])
  have e n := pow_op g n (fun h => law r.op h)
  simp only [e] at v
  exact ⟨choices_ne .., isGLB_csInf (choices_ne ..) (u.choices_bdd v),
    u.optimum v (fun n _ => law_pick r (powArr f n))
      (fun n _ => law_pick r.op (powArr g n).op)⟩

lemma W_nonneg (r : Rank C) (f : Mor X Y) (g : Mor Z X) : 0 ≤ W r f g :=
  le_trans (by positivity) (rearrange ..)

lemma quantile_measurable {d μ x} (hx : Quantile d μ x) : Measurable x :=
  hx.anti.measurable

end Rear

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
