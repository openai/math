module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Reading
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear.Quantile
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Bid

/-!
# Rearrangement cut via Frobenius

Potential at scalar levels (a,b): rank of composite of
input stack [b,g] and output stack [a;f], adjusted by crossed
single-stack and scalar terms. Its increase as one level falls
is controlled by Frobenius after projecting to the scalar component
in the other stack.

MS: price:arcs:rearrange.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear

open scoped Ac
open Set MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}

open bip

variable {r : Rank C} (S : Stock r) (f : Mor X Y) (g : Mor Z X)

def output (a : unitInterval) := lift (tScalar (S.coin a) X) f
def input (b : unitInterval) := desc (tScalar (S.coin b) X) g

private def potential (a b : unitInterval) :=
  cost r (input S g b ≫ₐ output S f a) - b * cost r (output S f a)
    - a * cost r (input S g b) + (a : ℝ) * (b : ℝ) * (r.dim X : ℝ)

private lemma factor_o {a c : unitInterval} (h : c ≤ a) :
    ∃ t, output S f a ≫ₐ t = output S f c := by
  obtain ⟨s, e⟩ := S.multiple h
  refine ⟨bip.map (tScalar s X) (aid Y), ?_⟩
  rw [Mor.mul_def] at e
  apply ext_in <;> simp [output, e]

private lemma factor_i {b c : unitInterval} (h : c ≤ b) :
    ∃ t, t ≫ₐ input S g b = input S g c := by
  obtain ⟨s, e⟩ := S.multiple h
  refine ⟨bip.map (tScalar s X) (aid Z), ?_⟩
  rw [mul_comm, Mor.mul_def] at e
  apply ext_out <;> simp [input, e]

private lemma pre_i (b : unitInterval) (u : Mor X W) :
    cost r (inl ≫ₐ input S g b ≫ₐ u) = (b : ℝ) * cost r u := by
  rw [input, inl_desc_seq]
  exact (cost_scalar ..).trans (by rw [S.cost_coin])

private lemma post_o (a : unitInterval) (u : Mor W X) :
    cost r ((u ≫ₐ output S f a) ≫ₐ fst) = (a : ℝ) * cost r u := by
  rw [output, Mor.seq_assoc, lift_fst, ← tScalar_nat]
  exact (cost_scalar ..).trans (by rw [S.cost_coin])

private lemma left (a c b : unitInterval) (h : c ≤ a) :
    potential S f g c b - potential S f g a b ≤
      ((a : ℝ) - c) * (cost r (input S g b) - (b : ℝ) * (r.dim X : ℝ)) := by
  obtain ⟨t, e⟩ := factor_o S f h
  have k := (diamond r).frobenius inl (input S g b ≫ₐ output S f a) t
  rw [pre_i, Mor.seq_assoc, e, pre_i] at k
  unfold potential
  linarith only [k]

private lemma right (a b c : unitInterval) (h : c ≤ b) :
    potential S f g a c - potential S f g a b ≤
      ((b : ℝ) - c) * (cost r (output S f a) - (a : ℝ) * (r.dim X : ℝ)) := by
  obtain ⟨t, e⟩ := factor_i S g h
  have k := (diamond r).frobenius t (input S g b ≫ₐ output S f a) fst
  rw [post_o, ← Mor.seq_assoc t _ fst, ← Mor.seq_assoc t (input ..), e, post_o] at k
  unfold potential
  linarith only [k]

private lemma small :
    cost r (g ≫ₐ f) ≤ potential S f g 0 0 := by
  simp only [potential, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, sub_zero, add_zero]
  let p := input S g 0 ≫ₐ output S f 0
  have e : g ≫ₐ f = inr ≫ₐ p ≫ₐ snd := by simp [p, input, output]
  rw [e]
  exact ((diamond r).pre ..).trans ((diamond r).post p _)

private lemma large : potential S f g 1 1 ≤ 0 := by
  have one : ((1 : unitInterval) : ℝ) = 1 := rfl
  have e := pre_i S g 1 (aid X)
  rw [Mor.seq_aid, one, one_mul] at e
  have d : (r.dim X : ℝ) ≤ cost r (input S g 1) :=
    e.ge.trans ((diamond r).pre ..)
  rw [potential, one]
  linarith only [d, (diamond r).pre (input S g 1) (output S f 1)]

lemma cut {d : ℝ} {μ ν : Measure unitInterval} {x y : ℝ → unitInterval}
    (hx : Quantile d μ x) (hy : Quantile d ν y)
    (ho : ∀ a, Quantile.bill μ a = (r.val (output S f a) : ℝ) - (a : ℝ) * (r.dim X : ℝ))
    (hi : ∀ b, Quantile.bill ν b = (r.val (input S g b) : ℝ) - (b : ℝ) * (r.dim X : ℝ)) :
    (r.val (g ≫ₐ f) : ℝ) ≤ ∫ t, (x t : ℝ) * (y t : ℝ) ∂(base d) := by
  apply le_trans ((small S f g).trans (le_sub_iff_add_le.mpr
    (add_le_of_nonpos_right (large S f g))))
  apply hx.cost hy
  · intro a c b h
    rw [hi]
    exact left S f g a c b h
  · intro a b c h
    rw [ho]
    exact right S f g a b c h

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear
