module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Matching
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor

/-! Horizontal patterns to be matched to a loom -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

section
variable {C : Ac} [Abel C] [Tensor C] [Measured C] [LengthComplete C] [TensorMeasured C]
  {X Y : C} {ι : Sort*}

omit [LengthComplete C] in
lemma pair_rect (x : Sb X) (y : Sb Y) : x.tensor y = (Sb.pair X Y).rect x y :=
  x.tensor_eq_inf y

lemma tensor_iSup (x : Sb X) (y : ι → Sb Y) :
    x.tensor (⨆ i, y i) = ⨆ i, x.tensor (y i) := by
  simp only [pair_rect, IndepPair.rect_iSup]

lemma iSup_tensor (x : ι → Sb X) (y : Sb Y) :
    (⨆ i, x i).tensor y = ⨆ i, (x i).tensor y := by
  simp only [pair_rect, IndepPair.iSup_rect]

end

variable {ι : Type}
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle}

/-- Horizontal lower cuts (total depth). -/
structure Motif (C : B.R.Bundle) (ι : Type) extends Rack C.gen ι where
  span : (ι → Site) → ℝ → C.Cut
  mono_span (P) : Monotone (span P)

variable [Fintype ι] (m : Motif C ι) (v : Loom A.gen ι)

abbrev Loom.tax (v : Loom A.gen ι) (y : ι → ℝ) := ∑ i, v.base.L * y i

namespace Motif

def cut (e : ℝ) : (A.tensor C).Cut :=
  ⨆ u, ⨆ (_ : 0 ≤ u), ⨆ P, ⨆ (_ : ∀ i : ι, P i ≠ Site.infinity),
  ⨆ y, ⨆ t, ⨆ (_ : u + v.tax y + t < e), (v.foot u P y).tensor (m.span P t)

lemma add_cut {u e y t} (n : 0 ≤ u) {P} (o : ∀ i : ι, P i ≠ Site.infinity)
    (q : u + v.tax y + t < e) :
    (v.foot u P y).tensor (m.span P t) ≤ m.cut v e :=
  le_iSup_of_le u (le_iSup_of_le n (le_iSup_of_le P (le_iSup_of_le o
    (le_iSup_of_le y (le_iSup_of_le t (le_iSup_of_le q le_rfl))))))

lemma cut_le {e U} (k : ∀ u, 0 ≤ u → ∀ P, (∀ i : ι, P i ≠ Site.infinity) →
    ∀ y t, u + v.tax y + t < e → (v.foot u P y).tensor (m.span P t) ≤ U) :
    m.cut v e ≤ U := by simpa [cut]

lemma cut_mono : Monotone (m.cut v) :=
  fun _ _ l => m.cut_le v (fun _ n _ o _ _ q => m.add_cut v n o (q.trans_le l))

lemma open_cut (e) : m.cut v e ≤ ⨆ d<e, m.cut v d := by
  refine m.cut_le v (fun _ n _ o _ _ q => ?_)
  obtain ⟨d,a,b⟩ := exists_between q
  exact le_iSup₂_of_le d b (m.add_cut v n o a)

structure Woven : Prop where
  lower {e Q} : m.cut v e ≤ Q → ∀ {P}, (∀ i : ι, P i ≠ Site.infinity) →
    ∀ {u t r}, 0 ≤ u → u + t + r < e → ∀ {y},
    (∀ d ≤ y, r ≤ v.tax (y-d) → (v.foot u P d).tensor ⊤ ≤ Q) →
    (v.foot u P y).tensor (m.span P t) ≤ Q
  upper {α : Type} [Fintype α] {T : α → Site} : Function.Injective T →
    (∀ p, T p ≠ Site.infinity) → ∀ {d : ι → ℝ},
    (∀ i, v.width i + m.width i / v.base.freq.lo < Fintype.card α * d i) →
    ∀ {e U}, (∀ u, 0 ≤ u → ∀ j : ι → α, ∀ t, u + t < e + v.tax d →
      (v.foot u (T ∘ j) d).tensor (m.span (T ∘ j) t) ≤ U) →
    m.cut v e ≤ U
  generate {α : Type} [Infinite α] {T : α → Site} : Function.Injective T →
    (∀ p, T p ≠ Site.infinity) → ∀ {e U},
    (∀ u, 0 ≤ u → ∀ j : ι → α, ∀ y t, u + v.tax y + t < e →
      (v.foot u (T ∘ j) y).tensor (m.span (T ∘ j) t) ≤ U) →
    m.cut v e ≤ U
  stripe (i t e) : (((lace v m.toRack).pair i).weight Station.zero t).Keeps (m.cut v e)

variable (h : Rack C.gen ι)

def plain : Motif C ι where
  toRack := h
  span P t := ⨆ z, ⨆ (_ : ∑ i, z i ≤ t), h.shape P z
  mono_span _ _ _ l := by
    refine iSup_mono fun z => iSup_le fun b => ?_
    exact le_iSup_of_le (b.trans l) le_rfl

lemma shape_plain (P z) : h.shape P z ≤ (plain h).span P (∑ i, z i) :=
  le_iSup₂_of_le z le_rfl le_rfl

lemma plain_le {u P y t U} (w : ∀ z, ∑ i, z i ≤ t → v.rect h u P y z ≤ U) :
    (v.foot u P y).tensor ((plain h).span P t) ≤ U := by
  simpa only [plain,tensor_iSup,iSup_le_iff]

lemma charge (u y z) : v.Charge u y z = u + v.tax y + ∑ i, z i := by
  rw [Loom.Charge,Finset.sum_add_distrib,← add_assoc]

lemma cut_plain (e) : (plain h).cut v e = v.delta h e := by
  apply le_antisymm
  · exact cut_le _ _ fun _ n _ o _ _ q => plain_le _ _ fun _ l =>
      v.rect_in h n o (by rw [charge]; exact (add_le_add le_rfl l).trans_lt q)
  exact v.delta_le h fun _ n _ o _ _ q =>
    (Sb.tensor_mono le_rfl (shape_plain h ..)).trans
      (add_cut _ _ n o (by rwa [charge] at q))

lemma woven_plain (k : Matching v h) : (plain h).Woven v where
  lower g _ o _ _ _ n q _ w := by
    rw [cut_plain] at g
    exact plain_le _ _ fun _ l => k.lower g o n
      ((add_le_add (add_le_add le_rfl l) le_rfl).trans_lt q)
      (fun d a b => (Sb.tensor_mono le_rfl le_top).trans (w d a b))
  upper inj o _ big _ _ w := by
    rw [cut_plain]
    exact k.upper inj o big fun _ n _ _ q =>
      (Sb.tensor_mono le_rfl (shape_plain h ..)).trans (w _ n _ _ q)
  generate inj o _ _ w := by
    rw [cut_plain]
    exact k.generate inj o fun _ n _ _ _ q =>
      (Sb.tensor_mono le_rfl (shape_plain h ..)).trans (w _ n _ _ _ (by rwa [charge] at q))
  stripe i t e := by rw [cut_plain]; exact k.stripe ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif
