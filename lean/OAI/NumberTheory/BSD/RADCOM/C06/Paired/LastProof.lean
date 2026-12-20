module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Last
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core

import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Step
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Pencil.UL
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Linear

/-!
# Final rescaling for paired tests
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Filter SF Sheet
open scoped Topology

variable {T : Tower} {C : Sheet}

/-- Scale matrix for pulling back to stretched widths. -/
def lens (s : Finset ℕ) (n : ℕ) : QMat ℕ ℕ :=
  zoom n • QMat.diagId s

open HMat in
lemma pull_lens {A : HMat ℕ} {s} (h : A.On s) (n : ℕ) :
    A.pull (lens s n) = stretch n • A := by
  -- Quadratic scaling, as in EC/Tower/DiagonalPrime.
  have e (P : QMat ℕ ℕ) (r : ℝ) : A.pull (r • P) = r ^ 2 • A.pull P := by
    apply mat_injective
    rw [mat_pull, QMat.adj_smul, QMat.mul_smul, QMat.smul_mul, QMat.smul_mul,
      mat_smul, mat_pull, sq, mul_smul]
  rw [lens, ← Rat.cast_smul_eq_qsmul ℝ, e, h.pull_diagId, ← Rat.cast_pow,
    Rat.cast_smul_eq_qsmul, stretch]

lemma fits_lens (s n) : Pen.FitsPull s s (lens s n) := by
  refine .of_cols ((QMat.Graded.diagId s).rat_smul _) ?_
  rw [lens, ← Rat.cast_smul_eq_qsmul ℝ]
  exact (QMat.cols_diagId _).smul _

variable [C.Length] [C.Linear KB]

/-- Sequence approaching a raw pencil. -/
structure Approach (P : ℕ → Pen T C) (p : Finset Pos) (δ : ℝ) : Prop where
  ex (n) : (P n).Ex
  linear (n) : (P n).Linear
  mem {A} : A.PD (marks p) → ∀ᶠ n in atTop, A ∈ (P n).dom
  diag {A} : A.PD (marks p) → A.Diagonal →
    ∀ᶠ n in atTop, ((P n).obj A).rk = weight p A
  gaps : ∀ᶠ n in atTop, Gaps (fun W => ((P n).obj (W + base p)).rk) p δ

variable [T.Laws]

/-- Focus the direct sum pens on rescaled widths and normalize
the length. -/
lemma Test.approach [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.ProductLength] [C.FullScale] {F G : Pen T C} {p}
    (h : Test F G p) : ∃ P : ℕ → Pen T C, Approach P p (level / 2) := by
  let c (n : ℕ) := (2 * (stretch n : ℝ)^p.card)⁻¹
  have hc n : 0 ≤ c n := inv_nonneg.mpr
    (mul_nonneg (by norm_num) (pow_nonneg (cast_stretch_pos n).le _))
  let P (n : ℕ) : Pen T C :=
    ((F.plus G).pull (marks p) (lens (marks p) n) 0).push
      (C.scaler (c n)).tensorLeft
  have rank n A (ha : A.On (marks p)) :
      ((P n).obj A).rk =
        c n * ((F.obj (stretch n • A)).rk + (G.obj (stretch n • A)).rk) := by
    unfold P
    rw [Pen.push_obj, Ob.tensorLeft_ob, Ob.rk_mul, C.rk_scaler (hc n),
      Pen.pull_obj, pull_lens ha, add_zero, Pen.plus_obj, Ob.rk_plus]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have he : (F.plus G).Ex := by
      refine h.left.ex.plus h.right.ex (h.left.supp.trans h.right.supp.symm) ?_
      rw [h.left.supp, h.left.dom, h.right.dom, Set.inter_self]
      exact high_domain _
    refine (he.pull ?_ 0).pushT _
    rw [Pen.plus_supp, h.left.supp]
    exact fits_lens ..
  · intro n
    exact ((h.left.linear.plus h.right.linear).pull ..).pushT _
  · intro A ha
    filter_upwards [eventually_stretch_mem ha] with n hn
    refine ⟨ha.width, ?_⟩
    rw [pull_lens ha.on, add_zero, Pen.plus_dom, h.left.dom, h.right.dom, Set.inter_self]
    exact hn
  · intro A ha hd
    filter_upwards [eventually_stretch_mem ha] with n hn
    have hd' : (stretch n • A).Diagonal := by
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      exact hd.smul _
    rw [rank _ _ ha.on, h.left.diag hn hd', h.right.diag hn hd', weight_rat_smul]
    have := cast_stretch_pos n
    unfold c
    field_simp
    ring
  · filter_upwards [h.gaps] with n hn
    have e : level / 2 = c n * (level * (stretch n : ℝ) ^ p.card) := by
      have := cast_stretch_pos n
      unfold c
      field_simp
    rw [e]
    exact (hn.left_mul (hc n)).congr_ok fun W hw => (rank _ _ hw.pdf.on).symm

variable [Pen.Steps] {P : ℕ → Pen T C} {p : Finset Pos} {δ : ℝ}

/-- All positive definite widths eventually in the domain
with bounded rank (compare to a higher diagonal). -/
lemma Approach.fits (h : Approach P p δ) (U : Ultrafilter ℕ) [FreeUl U] :
    Pen.ULFits U P (Pen.pdDom (marks p)) where
  mem ha := (h.mem ha).filter_mono (FreeUl.le_atTop _)
  obj {A} ha := by
    have ha' := Pen.mem_pdDom.mp ha
    have hid := HMat.PD.diagId (marks p)
    obtain ⟨q,hq,hle⟩ := hid.exists_le_rat_smul ha'.on
    have hd : (q • HMat.diagId (marks p)).Diagonal := by
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      exact (HMat.Diagonal.diagId _).smul _
    have hb := hid.rat_smul hq
    refine ⟨weight p (q • HMat.diagId (marks p)), (FreeUl.le_atTop U) ?_⟩
    filter_upwards [h.mem ha', h.mem hb, h.diag hb hd] with n h1 h2 hr
    rw [← hr]
    exact (h.ex n).toSeparated.rank_mono (P n).isLocal_loc h1 h2 hle

/-- Pass to the limit on the positive definite cone, return from the
rank ultraproduct. -/
lemma Approach.limit [UPTheory] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength]
    [C.Compatible KB] [C.Sat]
    (h : Approach P p δ) (U : Ultrafilter ℕ) [FreeUl U] :
    ∃ L : Pen T C, Raw L p δ := by
  obtain ⟨r,hr⟩ := (eventually_returns_linear U C KB).exists
  let L := (Pen.ul U P (marks p) (Pen.pdDom (marks p))).push r.φ
  have hf := h.fits U
  have ht A (ha : A.PD (marks p)) :
      Tendsto (fun n => ((P n).obj A).rk) U (𝓝 (L.obj A).rk) := by
    rw [Pen.push_obj, r.φ.rk_ob (r.φ.dom_all _)]
    exact hf.tendsto_rk ha
  exact ⟨L, {
    ex := (hf.ex (Pen.pd_domain _) (.of_forall h.ex)).pushT _
    linear := (hf.linear (.of_forall h.linear)).pushT _
    supp := rfl
    mem := fun ha => ha
    diag := fun ha hd => tendsto_nhds_unique_of_eventuallyEq (ht _ ha) tendsto_const_nhds
      ((h.diag ha hd).filter_mono (FreeUl.le_atTop U))
    gaps := .of_tendsto (fun _ hw => ht _ hw.pdf) (h.gaps.filter_mono (FreeUl.le_atTop U))
  }⟩

end OAI.NumberTheory.BSD.RADCOM.Paired

namespace OAI.NumberTheory.BSD.RADCOM.Paired

public theorem proveLast [Pen.Steps] : Last where
  raw h := by
    obtain ⟨P,hP⟩ := h.approach
    let U := Ultrafilter.of (Filter.atTop (α := ℕ))
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    exact hP.limit U

end OAI.NumberTheory.BSD.RADCOM.Paired
