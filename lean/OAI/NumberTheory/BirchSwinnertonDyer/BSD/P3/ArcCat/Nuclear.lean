module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.ArcCat
open TopologicalSpace Vol Germ Germ.Impl Det Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {U : Opens ℂ} {A B C : ArcCat U S}

open Classical in
/-- Evaluation, extended by zero outside the domain. -/
def value (f : A ⟶ B) (z : ℂ) : A.base ⟶ B.base :=
  if hz : z ∈ U then (eval z hz).map f else 0

lemma value_mem (f : A ⟶ B) {z : ℂ} (hz : z ∈ U) :
    value f z = (eval z hz).map f := _root_.dite_eq_left hz

@[simp] lemma value_add (f g : A ⟶ B) (z : ℂ) :
    value (f+g) z = value f z + value g z := by
  unfold value; split <;> simp

@[simp] lemma value_sub (f g : A ⟶ B) (z : ℂ) :
    value (f-g) z = value f z - value g z := by
  unfold value; split <;> simp

@[simp] lemma value_comp (f : A ⟶ B) (g : B ⟶ C) (z : ℂ) :
    value (f ≫ g) z = value f z ≫ value g z := by
  unfold value; split <;> simp

lemma value_id (A : ArcCat U S) {z : ℂ} (hz : z ∈ U) :
    value (𝟙 A) z = 𝟙 _ := by rw [value_mem _ hz,CategoryTheory.Functor.map_id]; rfl

structure NColumn (f : A ⟶ B) : Prop where
  column : Column f
  nuclear (D : Disk) (h : D.set ⊆ U) : Nuclear (column.col D h)

variable {f g : A ⟶ B} {z : ℂ}

lemma Column.hasSum_value (hf : Column f) (D : Disk) (h : D.set ⊆ U) (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => z^k • (expands D h).map f k) (value f (D.c + D.r * z)) := by
  rw [value_mem _ (h (mem_disk _ hz))]
  exact hf.hasSum_eval D h hz

private lemma Column.factor_near (hf : Column f) (hz : z ∈ U) :
    ∃ D h, ∃ (a : ℂ → (box B.base ⟶ B.base)), ContinuousAt a z ∧
      (fun w => hf.col D h ≫ a w) =ᶠ[𝓝 z] value f := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hz)
  let D : Disk := ⟨z,r,hr.le⟩
  let a (w : ℂ) := (w-z)/(r:ℂ)
  have ha : Tendsto a (𝓝 z) (𝓝 0) := by
    simpa [a] using (continuous_id.tendsto z |>.sub_const z |>.div_const (r:ℂ))
  refine ⟨D,h,fun w => boxEval _ (a w),?_,?_⟩
  · have az : a z = 0 := by simp [a]
    dsimp only [ContinuousAt]
    rw [az,boxEval_eq _ (by simp : ‖(0:ℂ)‖ < 1),zero_smul,Limits.comp_zero,add_zero]
    exact (boxEval_tendsto B.base).comp ha
  · filter_upwards [ha.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with w hw
    have er : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e : D.c + (D.r : ℂ) * a w = w := by
      dsimp [a,D]; field_simp; ring
    rw [hf.col_boxEval _ _ hw,← value_mem,e]

theorem continuousAt_value (f : A ⟶ B) (hz : z ∈ U) : ContinuousAt (value f) z := by
  induction A, B, f using ArcCat.induction with
  | column _ _ _ hf =>
    obtain ⟨D,h,a,ha,e⟩ := hf.factor_near hz
    exact ContinuousAt.congr (tendsto_cost_comp tendsto_const_nhds ha) e
  | add _ _ _ _ h k =>
    rw [funext (value_add _ _)]
    exact h.add k
  | comp _ _ _ _ _ h k =>
    rw [funext (value_comp _ _)]
    exact tendsto_cost_comp h k

theorem continuousOn_value (f : A ⟶ B) : ContinuousOn (value f) U :=
  fun _ hz => (continuousAt_value _ hz).continuousWithinAt

namespace NColumn

lemma add (hf : NColumn f) (hg : NColumn g) : NColumn (f+g) where
  column := hf.column.add hg.column
  nuclear D h := by
    rw [Column.col_add _ _ hf.column hg.column]
    exact (hf.nuclear D h).add (hg.nuclear D h)

lemma neg (hf : NColumn f) : NColumn (-f) where
  column := hf.column.neg
  nuclear D h := by
    rw [Column.col_neg _ _ hf.column]
    exact (hf.nuclear D h).neg

lemma sub (hf : NColumn f) (hg : NColumn g) : NColumn (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma const {X Y : Ban ℂ S} {c : X ⟶ Y} (h : Nuclear c) :
    NColumn ((const U).map c) where
  column := column_const _
  nuclear _ _ := by
    rw [col_const]
    exact h.comp _

lemma zero : NColumn (0 : A ⟶ B) := by
  simpa using! (const (U := U) (Nuclear.zero (X := A.base) (Y := B.base)))

lemma nuclear_expands (hf : NColumn f) (D : Disk) (h : D.set ⊆ U) (k : ℕ) :
    Nuclear ((expands D h).map f k) := by
  rw [← hf.column.seq_col]
  exact (hf.nuclear _ _).comp _

lemma nuclear_eval (hf : NColumn f) (z : ℂ) (hz : z ∈ U) :
    Nuclear ((eval z hz).map f) := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hz)
  have := hf.nuclear_expands ⟨z,r,hr.le⟩ h 0
  rwa [expands_head] at this

lemma nuclear_value (hf : NColumn f) (z : ℂ) : Nuclear (value f z) := by
  unfold value
  split
  · exact hf.nuclear_eval ..
  · exact Nuclear.zero

/-- Continuity in nuclear mass. -/
theorem tendsto_massCost_value (hf : NColumn f) (hz : z ∈ U) (t : ℝ) :
    Tendsto (fun w => massCost (value f w - value f z) t) (𝓝 z) (𝓝 0) := by
  apply tendsto_massCost_of_zero
  apply tendsto_massCost_zero
  · obtain ⟨D,h,a,ha,e⟩ := hf.column.factor_near hz
    obtain ⟨q,hq⟩ := hf.nuclear D h
    refine ⟨q+1,?_⟩
    filter_upwards [e, (tendsto_iff_ocost.mp ha 0).eventually
      (ge_mem_nhds zero_lt_one)] with w hw hw' s hs
    rw [← e.eq_of_nhds, ← hw, ← Preadditive.comp_sub]
    rw [Growth.add_apply,Growth.one_apply,ENNReal.ofReal_add (q.nonneg _) zero_le_one,
      ENNReal.ofReal_one]
    simpa only [add_zero] using (ocost_comp (hf.column.col D h) (a w - a z) (-s) 0).trans
      (add_le_add (hq s hs) hw')
  · exact tendsto_iff_ocost.mp (continuousAt_value _ hz)

end NColumn

variable {X Y : Ban ℂ S}

lemma nColumn_of (f : A ⟶ B)
    (hcol : ∀ D h, ∃ c, Nuclear c ∧ Impl.seq c = (expands D h).map f)
    (hag : ∀ (D : Disk) (h : D.set ⊆ U) {z : ℂ} (hz : ‖z‖ < 1),
        HasSum (fun k => z^k • (expands D h).map f k)
          ((eval _ (h (mem_disk D hz.le))).map f)) :
    NColumn f := by
  choose c nuc hc using hcol
  have hf : Column f := column_iff.mpr ⟨fun D h => ⟨_,hc D h⟩,hag⟩
  refine ⟨hf,fun D h => ?_⟩
  have : hf.col D h = c D h := seq_inj ((hf.seq_col D h).trans (hc D h).symm)
  rw [this]
  exact nuc D h

lemma NColumn.precomp (hf : NColumn f) (g : X ⟶ A.base) :
    NColumn ((ArcCat.const U).map g ≫ f) := by
  apply nColumn_of
  · intro D h
    refine ⟨_,(hf.nuclear D h).precomp g,?_⟩
    rw [seq_pre, hf.column.seq_col, CategoryTheory.Functor.map_comp, expands_const]
  · intro D h z hz
    simpa using! ((hf.column.hasSum_eval D h hz.le).pre g)


/-- Postcompose with a constant contraction. -/
lemma NColumn.comp (hf : NColumn f) {g : B.base ⟶ Y} (hg : ocost g 0 = 0) :
    NColumn (f ≫ (ArcCat.const U).map g) := by
  have : ∃ b : box B.base ⟶ box Y, ∀ k, b ≫ coeff _ k = coeff _ k ≫ g := by
    refine Impl.extend _ (fun k => ?_) (fun k => g ≫ unit _ k) ?_
    · simpa [hg] using ocost_comp (coeff B.base k) g 0 0
    · intro j k
      rw [← Category.assoc (unit _ _),unit_coeff,Category.assoc,unit_coeff]
      split <;> simp
  obtain ⟨b,hb⟩ := this
  apply nColumn_of
  · intro D h
    refine ⟨_,(hf.nuclear D h).comp b,?_⟩
    rw [CategoryTheory.Functor.map_comp, expands_const, ← hf.column.seq_col]
    exact Formal.ext (by intro; simp [Impl.seq]; erw [hb])
  · intro D h z hz
    simpa using! ((hf.column.hasSum_eval D h hz.le).post g)

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
