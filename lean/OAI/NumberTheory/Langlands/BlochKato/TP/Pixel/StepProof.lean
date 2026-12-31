module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Shine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Allowance

/-!
# Pixel: height step arrays

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Studio Real Set Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] {I : ℕ → Type}

def Glows (δ l r h : ℝ) (p : Seam K) : Prop :=
  Span p (l-δ) (r+δ) h ∧ ∀ z, z.1.toAdd ∈ Icc l r → p z = h

variable (K) in
lemma glow {δ : ℝ} {l r h : RowSeq I ℝ} (d : 0 < δ)
    (u : TimeFit l) (v : TimeFit r) (q : RowQP h)
    (e : ∀ᶠ n in uf.f, ∀ i, l n i ≤ r n i ∧ 0 ≤ h n i) :
    ∃ p : HS I K, 0 ≤ p ∧ p.Short ∧
      ∀ᶠ n in uf.f, ∀ i, Glows δ (l n i) (r n i) (h n i) (reps p n i) := by
  obtain ⟨A,b,c⟩ := ((allow (u.add (.const (-δ))).neg.exponential).and
    (allow (v.add (.const δ)).exponential)).exists
  let P n i := Shines (K := K) δ (A n) (l n i) (r n i) (h n i)
  let f n i := Classical.epsilon (P n i)
  have ok : ∀ᶠ n in uf.f, ∀ i, P n i (f n i) := by
    filter_upwards [b,c,e] with n b c e i
    exact Classical.epsilon_spec (shines d (e i).1 (e i).2 (b i) (c i))

  have fit : SeamFit f := by
    refine ⟨fun j => ?_,_,ok.mono fun _ o i => (o i).level⟩
    have w : RowQP (fun n i => shineCost δ (A n) (h n i) j) :=
      (A.rows.pow 5).mul ((RowQP.const _).mul (q.mul (RowQP.const _)))
    refine w.of_abs_le ?_
    filter_upwards [ok] with n o i
    rw [abs_of_nonneg (Seam.weight_nonneg ..)]
    exact (o i).cost j
  refine ⟨HS.mk f fit,?_,?_,?_⟩
  · ultra [ok] with n o i
    exact (o i).span.nonneg
  · refine (HS.draw_mk f fit).short.mpr
      ⟨_,?_,ok.mono fun _ o i => (o i).box⟩
    simpa [exp_log (A.pos _)] using A.qp
  · filter_upwards [ok, ((draw _).eq (HS.draw_mk _ fit)).mp rfl] with n o e i
    rw [e]
    exact ⟨(o i).span,(o i).one⟩

variable (K) in
theorem stepAPI : StepAPI K where
  step {I l r h _} x y d := by
    refine glow K d l.fit r.fit h.qp ?_
    ultra [x,y] with n x y i
    exact ⟨x i,y i⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
