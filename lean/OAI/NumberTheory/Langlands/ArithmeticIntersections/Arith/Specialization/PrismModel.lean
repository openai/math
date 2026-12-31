module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LossAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowModel
public import OAI.NumberTheory.Langlands.Prism.Loss
import OAI.NumberTheory.Langlands.Prism.LossStep

/-!
# Arithmetic loss in a prism model

`Prismatic` can be used as a low API hypothesis granting all the
prism loss lemmas. Consumers may fix the bundle and choose any model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} [R.Coherent] {v : R.Place}
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] [RankCC Z] {o : Z}

/-- Prism computing through the specialization windows in absolute units. -/
def PrismModel (s : Specialization v) (len : R.C → ℝ) (A : R.Bundle)
    (p : Prism A.Cut o) : Prop :=
  ∀ w : PosReal, s.WindowModel len A 0 w.val (fun u => w * rk u) (fun x => p.rect w x)

/-- Every bundle admits a prism model. -/
def Prismatic (s : Specialization v) (len : R.C → ℝ) : Prop :=
  ∀ A : R.Bundle, ∃ (Z : Type) (_ : Lattice Z) (_ : Ranked Z) (_ : BT Z)
    (_ : RankCC Z) (o : Z) (p : Prism A.Cut o), s.PrismModel len A p

namespace PrismModel

variable {s : Specialization v} {len : R.C → ℝ} {A : R.Bundle} {p : Prism A.Cut o}
    (h : s.PrismModel len A p) {ι : Type*} [Fintype ι]

include h

omit [RankCC Z] in
lemma overlap (w : PosReal) (x y : A.Cut) :
    len (s.sp 0 w A x ⊓ s.sp 0 w A y).obj - w * rk (x ⊓ y) = p.overlap w x y := by
  obtain ⟨f,hf,he⟩ := (h w).2
  rw [← hf, map_inf, ← he, ← he, Prism.overlap, mul_sub]

lemma added (w : PosReal) (x : ι → A.Cut) :
    len (s.added w A x).obj = w * rk (p.added w x) := by
  obtain ⟨f,hf,he⟩ := (h w).2
  rw [← hf, Specialization.added, map_finset_sup, Prism.added]
  simp [Finset.sup_eq_iSup,← he]

lemma deficit (w : PosReal) (x : ι → A.Cut) :
    s.deficitAt len w A x = p.deficit w x := by
  rw [deficitAt, h.added, Prism.deficit, mul_sub]
  simp only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true]
  rfl

lemma loss (x : ι → A.Cut) : s.lossAt len A x = p.loss x :=
  iSup_congr fun w => h.deficit w x

lemma finite (x : ι → A.Cut) : s.FiniteLoss len A x ↔ p.FiniteLoss x := by
  simp only [FiniteLoss, h.deficit, Prism.FiniteLoss]

lemma proper (x : ι → A.Cut) : s.ProperLoss len A x ↔ p.Proper x :=
  ⟨fun hp => ⟨hp.indep, (h.finite x).mp hp.finite⟩,
   fun hp => ⟨hp.indep, (h.finite x).mpr hp.finiteLoss⟩⟩

lemma captured (w : PosReal) (x : ι → A.Cut) :
    s.Captured len w A x ↔ p.FiniteLoss x ∧ p.deficit w x = p.loss x := by
  rw [← h.finite, ← h.deficit, ← h.loss]
  exact ⟨fun hc => ⟨hc.finite, hc.loss.symm⟩,
    fun ⟨hf,he⟩ d => (hf.deficit_le d).trans he.ge⟩

end PrismModel

namespace Prismatic

open Filter Topology

variable {s : Specialization v} {len : R.C → ℝ} (hs : s.Prismatic len)
    {A : R.Bundle} {ι : Type*} [Fintype ι] {x y : ι → A.Cut}

include hs

lemma deficit_nonneg (w : PosReal) (x : ι → A.Cut) : 0 ≤ s.deficitAt len w A x := by
  obtain ⟨_,_,_,_,_,_,p,h⟩ := hs A
  rw [h.deficit]
  exact p.deficit_nonneg ..

lemma deficit_mono (x : ι → A.Cut) : Monotone (fun w => s.deficitAt len w A x) := by
  obtain ⟨_,_,_,_,_,_,p,h⟩ := hs A
  simp only [h.deficit]
  exact p.deficit_mono x

lemma loss_nonneg (hx : s.FiniteLoss len A x) : 0 ≤ s.lossAt len A x :=
  (hs.deficit_nonneg ⟨1, one_pos⟩ x).trans (hx.deficit_le _)

lemma tendsto_loss (hx : s.FiniteLoss len A x) :
    Tendsto (fun w => s.deficitAt len w A x) atTop (𝓝 (s.lossAt len A x)) := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := hs A
  simp only [h.deficit, h.loss]
  exact ((h.finite x).mp hx).tendsto

lemma proper_mono (hy : s.ProperLoss len A y) (hle : x ≤ y) :
    s.ProperLoss len A x := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := hs A
  exact (h.proper x).mpr (((h.proper y).mp hy).mono hle)

lemma loss_le_loss (hy : s.ProperLoss len A y) (hle : x ≤ y) :
    s.lossAt len A x ≤ s.lossAt len A y := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := hs A
  rw [h.loss,h.loss]
  exact ((h.proper y).mp hy).loss_le_loss hle

lemma captured_width {w d : PosReal} (hx : s.Captured len w A x) (hwd : w ≤ d) :
    s.Captured len d A x :=
  fun w' => (hx w').trans (hs.deficit_mono x hwd)

lemma captured_mono {w : PosReal} (hy : s.Captured len w A y)
    (hi : iSupIndep y) (hle : x ≤ y) :
    s.Captured len w A x := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := hs A
  have hp := (h.proper y).mp ⟨hi, hy.finite⟩
  rw [h.captured] at hy ⊢
  exact ⟨(hp.mono hle).finiteLoss, hp.deficit_eq hle hy.2⟩

end Prismatic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
