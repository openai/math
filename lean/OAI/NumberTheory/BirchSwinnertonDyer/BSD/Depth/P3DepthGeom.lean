module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BSDDepthGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MatChain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain

/-!
# Geometric sum estimate for analytic depth

For triangular matrix families with positive step in a low-cost potential
(such as a suitable multiple of the log-depth), we control the geometric
sum in propagation weights. This is the doubling inverse estimate
(analytic version).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
noncomputable section

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
universe w

/-! ### Algebraic preparations -/

section

variable {C : Type*} [Category C] [Preadditive C]
    [∀ A B : C, TopologicalSpace (A ⟶ B)]
    {X : DSeq C}

lemma Mat.chain_const (F : Mat X X) (n : ℕ) :
    Mat.chain (X := fun _ => X) (fun _ : Fin n => F) = F.repeatComp n := by
  induction n with
  | zero => rw [Mat.chain_nil, Mat.repeatComp_zero]
  | succ n ih => rw [Mat.chain_cons, ih, Mat.repeatComp_succ]

lemma Mat.Raises.geom_apply_fin [IsTopCat C] {F : Mat X X}
    {q : X.ι → ℝ} (h : F.Raises q) (y x) :
    F.geom y x = ∑ n : Fin (⌊q y - q x⌋₊ + 1), F.repeatComp n y x := by
  rw [h.geom_apply, Finset.sum_range]

end

/-! ### Cost preparation -/

section

variable {I : Type*} {S : I → Shape}

/-- The positive part of the potential change is at most polynomial
in the cost. -/
def LowRise (v : Entry S S → ℝ) (q : ∀ i, (S i).ι → ℝ) : Prop :=
  Poly v (fun e => max (q e.i e.y - q e.i e.x) 0)

namespace LowRise

variable {v v' : Entry S S → ℝ} {q : ∀ i, (S i).ι → ℝ}

abbrev len (q : ∀ i, (S i).ι → ℝ) (e : Entry S S) : ℕ :=
  ⌊q e.i e.y - q e.i e.x⌋₊ + 1

lemma mono (h : LowRise v q) (hv : Poly v' v) : LowRise v' q :=
  Poly.mono h hv

lemma poly_len (h : LowRise v q) : Poly v (fun e => len q e) := by
  apply (Poly.add h (.const v 1)).of_le'
  intro e
  rw [abs_of_nonneg (by positivity), len, Nat.cast_add, Nat.cast_one]
  exact add_le_add ((Nat.cast_le.mpr (Nat.floor_mono (le_max_left _ 0))).trans
    (Nat.floor_le (le_max_right ..))) le_rfl

lemma poly_index (h : LowRise v q) :
    Poly (fun p : Σ e, Fin (len q e) => v p.1) (fun p => p.2.val) := by
  apply (h.poly_len.comp Sigma.fst).of_le'
  intro p
  rw [abs_of_nonneg (by positivity)]
  exact Nat.cast_le.mpr p.2.isLt.le

lemma scaled_ell (u : I → ℝ) (a : ℝ) :
    LowRise (S := S) (Entry.param u) (fun i x => a * ell ((S i).d x)) := by
  unfold LowRise
  exact (((Poly.const _ a).mul (Entry.moderate_y u).ell).sub
    ((Poly.const _ a).mul (Entry.moderate_x u).ell)).max (.const _ 0)

end LowRise
end

/-! ### Analytic estimates -/

variable {C : Type*} [Category C] [Preadditive C]
    [∀ A B : C, TopologicalSpace (A ⟶ B)]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    {S : WSys.{w} C R} [S.Law] {I : Type w} {u : I → ℝ} {l : I → Label}
    {X Y : I → DSeq C}

lemma DWt.relabel_of_support {r : I → R} {w : I → ℝ}
    {F : ∀ i, Mat (X i) (Y i)} (h : DWt S u l r w F)
    {l' : I → Label} (hl' : Regular u l')
    (hs : ∀ i y x, F i y x ≠ 0 → ((X i).d x : ℝ) ≤ (l' i).s ((Y i).d y)) :
    DWt S u l' r w F := by
  refine ⟨h.source,h.target,hl',?_⟩
  apply WSys.Good.glue (fun e => F e.i e.y e.x = 0)
  · exact WSys.Good.zero.congr fun i => i.property.symm
  · apply (h.entries_weak.reindex Subtype.val).of_le
    intro i
    rw [Label.phi_eq_zero (hs _ _ _ i.property), add_zero]

lemma DWt.basic_of_nondec {r : I → R} {w : I → ℝ}
    {F : ∀ i, Mat (X i) (Y i)} (h : DWt S u l r w F)
    (hs : ∀ i, (F i).Nondec) :
    DWt S u (fun _ => Label.basic) r w F := by
  apply h.relabel_of_support (Regular.const ..)
  intro i y x he
  rw [Label.s_basic]
  exact_mod_cast hs i he

lemma DWt.repeatComp_basic [IsTopCat C] {n : I → ℕ}
    {F : ∀ i, Mat (X i) (X i)}
    (h : DWt S u (fun _ => Label.basic) (fun _ => 0) (fun _ => 0) F)
    (hn : Poly u (fun i => n i)) :
    DWt S u (fun _ => Label.basic) (fun _ => 0) (fun _ => 0)
      (fun i => (F i).repeatComp (n i)) := by
  simpa only [Mat.chain_const, smul_zero, mul_zero] using h.repeat_basic hn

variable [IsTopCat C] {F : ∀ i, Mat (X i) (X i)}

/-- The geometric series of a strictly triangular propagator
family with low-rise potential and neutral weights is bounded:
it is again a propagator, of basic delay label. -/
lemma DWt.geom (h : DWt S u l (fun _ => 0) (fun _ => 0) F)
    {q : ∀ i, (X i).ι → ℝ}
    (hq : ∀ i, (F i).Raises (q i))
    (hp : LowRise (Entry.param u) q) :
    DWt S u (fun _ => Label.basic) (fun _ => 0) (fun _ => 0)
      (fun i => (F i).geom) := by
  refine ⟨h.source,h.target,Regular.const ..,?_⟩
  let J (e : MEntry X X) := Fin (LowRise.len q e)
  have he : ∀ e : MEntry X X,
      (∑ n : J e, (F e.i).repeatComp n.val e.y e.x) = (F e.i).geom e.y e.x :=
    fun e => ((hq e.i).geom_apply_fin ..).symm
  apply WSys.Good.congr _ he
  apply WSys.Good.sum
  · simpa [J] using hp.poly_len.moderate
  let e : (Σ e, J e) → MEntry X X := Sigma.fst
  have h₁ := ((h.basic_of_nondec fun i => (hq i).nondec).reindex
    (fun p => (e p).i)).mono ((Entry.poly u).comp e)
  exact (h₁.repeatComp_basic hp.poly_index).entry (fun p => (e p).y) (fun p => (e p).x)
    ((Entry.moderate_y u).comp e) ((Entry.moderate_x u).comp e)

lemma DWt.geom_double (h : DWt S u l (fun _ => 0) (fun _ => 0) F)
    (hd : ∀ i y x, F i y x ≠ 0 →
      1 ≤ (X i).d x ∧ 2 * (X i).d x ≤ (X i).d y) :
    DWt S u (fun _ => Label.basic) (fun _ => 0) (fun _ => 0)
      (fun i => (F i).geom) :=
  h.geom (fun i => Mat.raises_of_double _ (hd i)) (.scaled_ell ..)

lemma DBound.geom_double {X : DSeq C} {F : Mat X X} {l}
    (h : DBound S l 0 F) (hd : ∀ y x, F y x ≠ 0 → 1 ≤ X.d x ∧ 2 * X.d x ≤ X.d y) :
    DBound S Label.basic 0 F.geom :=
  DWt.geom_double h (fun _ => hd)

lemma IsPropagator.geom_double [Subsingleton R] {X : DSeq C} {F : Mat X X}
    (h : IsPropagator S F) (hd : ∀ y x, F y x ≠ 0 → 1 ≤ X.d x ∧ 2 * X.d x ≤ X.d y) :
    IsPropagator S F.geom := by
  obtain ⟨l,r,h⟩ := h
  obtain rfl : r = 0 := Subsingleton.elim ..
  exact ⟨_,_,DBound.geom_double h hd⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
