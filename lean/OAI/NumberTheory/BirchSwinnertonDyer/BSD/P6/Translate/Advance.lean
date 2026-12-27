module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots.PlotStrict

/-!
# Translation of strict recurrences and potential comparison

Strictness persists on recentering the entire coefficients by +1.
Thus to compare translated potentials by disk cohomology of paired
complexes we can equivalently keep disks fixed and advance the paired
complex by +1 before realizing the disk germs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate

open _root_.CategoryTheory CategoryTheory SharedCat BSD.Bound Depth P3 P4
open Paired Vol Relative Germ Filter MeasureTheory
open scoped ENNReal

variable {P : Probe} [P.Saturated]

/-- Translate a paired complex by +1. -/
abbrev advance (Q : Pair (EntCat (Ban ℂ P)) ℤ) :
    Pair (EntCat (Ban ℂ P)) ℤ :=
  Q.map (EntCat.center (1 : ℂ) 1)

section

private theorem course_le {b : ℝ} (hb : 0 < b) (z : ℂ) :
    Course b (z+1) ≤ Course b z := by
  simp only [Course, Complex.add_re, Complex.one_re]
  split_ifs with h h' h'
  · linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) h).trans (sq_nonneg _)
  · linarith
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im]
    linarith

private theorem advance_east {I : Type} {X Y : I → EntCat (Ban ℂ P)}
    {u : I → ℝ} {f : ∀ i, X i ⟶ Y i} (h : Fold.East u (fun i => (f i).mat)) :
    Fold.East u (fun i => ((EntCat.center (1 : ℂ) 1).map (f i)).mat) := by
  obtain ⟨a,b,ha,hb,l,hl,hw⟩ := h
  let r (p : I × ℂ) := (p.1, p.2 + 1)
  let v (p : I × ℂ) := |u p.1| + ell ‖p.2‖
  have hv : Poly v (fun p => v (r p)) := by
    apply ((Poly.refl v).add (.const _ (ell ‖(1:ℂ)‖))).of_le
    intro p
    dsimp only [v,r]
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (ell_nonneg _)), add_assoc]
    refine (add_le_add le_rfl ?_).trans (le_abs_self _)
    refine (ell_le_iff.mpr ?_).trans (ell_add _ _)
    rw [abs_norm]
    exact (norm_add_le _ _).trans (le_abs_self _)
  refine ⟨a,b,ha,hb,_,⟨fun p => hl.delay (r p), hv.trans (hl.budget.comp r)⟩,?_⟩
  refine DWt.of_le (DWt.congr ((hw.reindex r).mono hv) (fun p => ?_))
    (fun p => course_le hb _)
  have := ((f p.1).entireEntries.eval_center (1:ℂ) 1 p.2).symm
  rw [one_mul, add_comm (1:ℂ)] at this
  exact this

variable {Q : Pair (EntCat (Ban ℂ P)) ℤ}

theorem advance_strict (h : Fold.Strict Ban.rank Q) :
    Fold.Strict Ban.rank (advance Q) where
  nonneg := h.nonneg
  thin := h.thin
  runs := by
    obtain ⟨a,ha,hw⟩ := h.runs
    refine ⟨a,ha,fun t => ?_⟩
    obtain ⟨l,hl,hw⟩ := hw t
    refine ⟨l,hl,DWt.congr (hw.center (1:ℂ) 1) (fun n => ?_)⟩
    change (((EntCat.center _ _).map _).mat) = _
    rw [← Blocks.map_get, Blocks.map_sub, Blocks.map_basic]
    rfl
  east t := by
    have := advance_east (h.east t)
    simp only [← Blocks.map_get, Blocks.map_sub, Blocks.map_basic] at this
    exact this

theorem advance_pivots (h : Fold.Strict Ban.rank Q) (n : ℤ) :
    pivots (advance Q) n = (Entire.center (1:ℂ) 1).map (pivots Q n) := by
  refine ((advance_strict h).acts gauge .p n).unique ?_
  exact (h.acts gauge .p n).emits.center (pivots Q n).isEntire (1:ℂ) 1

theorem advance_potential (h : Fold.Strict Ban.rank Q) (z : ℂ) :
    potential (advance Q) z = potential Q (z + 1) := by
  unfold potential Jensen.pot Jensen.ld
  refine tsum_congr fun n => ?_
  erw [advance_pivots h, Entire.eval_center, one_mul, add_comm (1:ℂ)]

-- As Relative.plots_potential; unprojected case.
private theorem plots_mask (i : Precision.Index) {b : Q ⟶ Q} (hb : b ≫ b = b)
    (h : Fold.Strict Ban.rank (Q.mask b hb)) :
    Plots i b (potential (Q.mask b hb)) := by
  exact Plots.of_strict i hb h gauge

private theorem plots_id (h : Fold.Strict Ban.rank Q) (i : Precision.Index) :
    Plots i (𝟙 Q) (potential Q) := by
  simpa only [Pair.mask_id] using plots_mask i (Category.id_comp (𝟙 Q))
    (by rw [Pair.mask_id]; exact h)

theorem disk_finite (h : Fold.Strict Ban.rank Q) (i : Precision.Index) (D : Disk) (n : ℤ) :
    elen ((diskH i D n).obj Q) ≠ ⊤ := by
  obtain ⟨μ,hμ,hm⟩ := (plots_id h i).mass
  have := (Alternates.lt (hm D) n).ne
  simp at this
  exact this


universe v u

/-- Cohomology lengths in additive realization (when finite on the right). -/
def EqualLengths (Q R : Pair (EntCat (Ban ℂ P)) ℤ) : Prop :=
  ∀ (D : Type u) [Category.{v} D] [Abelian D] [LengthInf D]
    (F : EntCat (Ban ℂ P) ⥤ D) [F.Additive] (j : ℤ),
    elen ((readH F j).obj R) ≠ ∞ →
    elen ((readH F j).obj Q) = elen ((readH F j).obj R)

variable {R T : Pair (EntCat (Ban ℂ P)) ℤ}

theorem EqualLengths.of_iso (e : Q ≅ R) : EqualLengths Q R :=
  fun D _ _ _ F _ j _ => (LengthInf.std D).len_iso ((readH F j).mapIso e)

theorem EqualLengths.trans (h : EqualLengths.{v,u} Q R) (k : EqualLengths.{v,u} R T) :
    EqualLengths.{v,u} Q T :=
  fun D _ _ _ F _ j hj => (h D F j ((k D F j hj).trans_ne hj)).trans (k D F j hj)

theorem EqualLengths.map (h : EqualLengths.{v,u} Q R) :
    EqualLengths.{v,u} (advance Q) (advance R) :=
  fun D _ _ _ F _ j hj => h D (EntCat.center (1:ℂ) 1 ⋙ F) j hj

/-- Comparing potentials using disk lengths. -/
theorem compare_disk (h : Fold.Strict Ban.rank Q)
    (h' : Fold.Strict Ban.rank R) (i : Precision.Index)
    (w : ∀ D n, elen ((diskH i D n).obj Q) = elen ((diskH i D n).obj R)) :
    potential Q =ᵐ[volume] potential R := by
  refine ((plots_id h i).of_rank ?_).unique (plots_id h' i)
  simpa only [CategoryTheory.Functor.map_id, erk_id] using w

end

/-! ## Complexification compatibility -/

private theorem complex_center {A B : Ban ℝ P} (f : Series A B) (hf : IsEntire f) :
    (Formal.map (Ban.complexify P)).map (Formal.center f (1 : ℝ) 1) =
      Formal.center ((Formal.map (Ban.complexify P)).map f) (1 : ℂ) 1 := by
  ext n : 1
  change (Ban.complexify P).map (Formal.center f (1:ℝ) 1 n) =
    ∑' m : ℕ, Formal.bin (1 : ℂ) 1 m n • (Ban.complexify P).map (f m)
  symm
  exact (((hf.hasSum_center (1:ℝ) 1 n).map (Ban.complexify P).mapAddHom
    Ban.continuous_complex).congr_fun (fun m => by
      simp only [Formal.bin, one_pow, mul_one, Nat.cast_smul_eq_nsmul]
      exact (map_nsmul (Ban.complexify P).mapAddHom _ _).symm)).tsum_eq

/-- Translation commutes with complexification. -/
def complexCenter (P : Probe) [P.Saturated] :
    EntCat.center (1:ℝ) 1 ⋙ EntCat.complexify P ≅
      EntCat.complexify P ⋙ EntCat.center (1:ℂ) 1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact MatSystem.hom_ext (Mat.ext (fun y x => complex_center _ (f.entireEntries y x))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
