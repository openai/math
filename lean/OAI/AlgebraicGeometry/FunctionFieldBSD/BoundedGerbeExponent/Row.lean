module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Veil
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MatrixMark
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Master
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Theorem

/-!
# Word transitions act on horizontal bands

A single-letter transition is required to have columns in the horizontal
band up to a twist. Thus the tensor word sends the scalar negative-weight
subspace to the row's horizontal subspace. In case the row admits a
framing by global homomorphisms to a scalar twist, we can also turn
this map into one landing in the scalar high-weight subspace, just by
a change of coordinates preserving verticals.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme Jet Panel Board Coding

variable (P : Panel k d) {h w n : ℕ} {a : ℤ}
variable {M : Type} [Fintype M] [DecidableEq M]

/-- Input horizontal subspace for the word transitions.
`t` here will be the charged twist (or, for plus subspace, plus outer twist). -/
def input (h n : ℕ) (a : ℤ) (w t : ℕ) : Submodule k (Band k (Mark d) h w) :=
  veil P a w (P.HD h ^ t / P.HD h ^ (6*n^2))

/-- Vacuum horizontal subspace in scalar form. -/
abbrev high (h n : ℕ) (a : ℤ) (w t : ℕ) : Submodule k (Band k (Mark d) h w) :=
  veil P a w (P.HD h ^ (t + n^3))

private lemma high_eq (t : ℕ) :
    high P h n a w t =
      veil P a w ((P.HD h ^ t / P.HD h ^ (6*n^2)) * P.HD h ^ (6*n^2+n^3)) := by
  rw [high, pow_add _ (6*n^2), ← mul_assoc, div_mul_cancel, pow_add]

variable [ExpansionLaw]

lemma input_le (t : ℕ) :
    input P h n a w t ≤ high P h n a w t := by
  rw [input, high_eq]
  exact veil_le_twist ..

lemma cost (t : ℕ) :
    Module.finrank k (high P h n a w t) ≤
      Module.finrank k (input P h n a w t) + h*(6*n^2+n^3)*Fintype.card (Mark d) := by
  rw [input,high_eq]
  exact finrank_veil ..

open Matrix

lemma word_horiz {E : ℤ → (P.D h).TB M} {G : ℤ → Matrix M M (Band k (Mark d) h w)}
    (hg : ∀ z j, (G z).col j ∈ horiz P 0 w (P.more 6 (E z)))
    (f : Len n → ℤ) (b) (t : ℕ) {x}
    (hx : x ∈ input P h n a w t) :
    (fun i ↦ word G f i b * x) ∈ horiz P a w (P.more t (row E f)) := by
  have hw := horiz_prod P (fun j ↦ hg (f j) (b j))
  unfold more at hw
  rw [TB.tprod_twist, Finset.prod_const, Finset.card_univ,
    show Fintype.card (Len n) = n^2 from Fintype.card_fin _, ← pow_mul] at hw
  have := veil_smul_horiz P hx hw
  rw [TB.twist_twist, mul_div_cancel] at this
  rw [show (fun i ↦ word G f i b * x) = x • (word G f).col b from
    funext fun i ↦ mul_comm ..]
  exact this

private lemma horiz_action {E F : (P.D h).TB M} {A} (ha : E.Hom F A)
    {v} (hv : v ∈ horiz P a w E) :
    (A.map (P.paintExpn h w)) *ᵥ v ∈ horiz P a w F := by
  obtain ⟨z,mz,hz,ez⟩ := (mem_horiz P).mp hv
  refine (mem_horiz P).mpr ⟨_, P.mer_hom ha mz, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact Bound.sum fun j _ ↦ (hz j).mul_left (P.vert_expn _).toHor
  · simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum,Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, paint_mul _ (P.vert_expn _).toHor (by simpa using hz j), ez]
    rfl

lemma word_correction {q : ℕ} (B : Board k d q) (hh : 0 < h)
    {E : ℤ → (B.D h).TB M} {G : ℤ → Matrix M M (Band k (Mark d) h w)}
    (hg : ∀ z j, (G z).col j ∈ horiz B.toPanel 0 w (B.more 6 (E z)))
    (f : Len n → ℤ) (hc : B.Correctable (n^3) (row E f)) :
    ∃ S : Matrix (Len n → M) (Len n → M) (Band k (Mark d) h w), IsUnit S ∧
      (∀ i j, (S i j).Vert 0) ∧
      ∀ a t i j, ∀ x ∈ input B.toPanel h n a w t,
        (S * word G f) i j * x ∈ high B.toPanel h n a w t := by
  obtain ⟨C,hC,unit⟩ := hc
  refine ⟨C.map (B.paintExpn h w), B.paintExpn_unit hh _ (fun s ↦ unit hh s _ (B.ptD_center ..)),
    fun i j ↦ B.paintExpn_vert .., fun a t i j x hx ↦ ?_⟩
  have := horiz_action B.toPanel (hC.twist _) (word_horiz B.toPanel hg f j t hx)
  rw [more,TB.twist_twist, ← pow_add, add_comm] at this
  have := veil_of_horiz B.toPanel this i
  rw [Matrix.mul_apply,Finset.sum_mul]
  simp only [mul_assoc]
  exact this

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
