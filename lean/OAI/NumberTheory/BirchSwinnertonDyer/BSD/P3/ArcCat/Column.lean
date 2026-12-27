module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.BoxEval
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Arc column calculus

Evaluation, restriction, and inclusion of entire series.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.ArcCat
open TopologicalSpace Vol Germ Germ.Impl

variable {S : Probe} [S.Saturated] {U : Opens ℂ}


theorem enlarge_radius {D : Disk} (h : D.set ⊆ U) :
    ∃ r, D.r < r ∧ Metric.closedBall D.c r ⊆ U := by
  obtain ⟨ε,hε,h'⟩ := D.compact.exists_cthickening_subset_open U.2 h
  rw [Disk.set,cthickening_closedBall hε.le D.nonneg] at h'
  exact ⟨_, by linarith,h'⟩

variable {A B : ArcCat U S} {f g : A ⟶ B}

lemma expands_concentric (f : A ⟶ B) (D : Disk) (h : D.set ⊆ U)
    {r : ℝ} (hr : 0 < r) (h' : Metric.closedBall D.c r ⊆ U) (k : ℕ) :
    (expands D h).map f k =
      ((D.r : ℂ)/r)^k • (expands ⟨D.c,r,hr.le⟩ h').map f k := by
  rw [expands_apply,expands_apply,smul_smul,← mul_pow,
    div_mul_cancel₀ _ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]

theorem Column.hasSum_eval (hf : Column f) (D : Disk) (h : D.set ⊆ U)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => z^k • (expands D h).map f k)
      ((eval _ (h (mem_disk D hz))).map f) := by
  obtain ⟨r,hr,h'⟩ := enlarge_radius h
  have hp := D.nonneg.trans_lt hr
  have hz' : ‖z * ((D.r : ℂ)/r)‖ < 1 := by
    rw [norm_mul,norm_div]
    refine (mul_le_of_le_one_left (by positivity) hz).trans_lt ?_
    simpa [abs_of_nonneg D.nonneg, abs_of_pos hp, div_lt_one hp]
  simp_rw [expands_concentric f D h hp h',smul_smul,← mul_pow]
  have he : (r : ℂ)*(z*((D.r : ℂ)/r)) = D.r * z := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  simpa only [eval_map,expands_map,he] using! hf.fits.agrees ⟨D.c,r,hp.le⟩ h' hz'


@[reassoc] theorem Column.col_boxEval (hf : Column f) (D : Disk) (h : D.set ⊆ U)
    {z : ℂ} (hz : ‖z‖ < 1) :
    hf.col D h ≫ boxEval _ z = (eval _ (h (mem_disk D hz.le))).map f := by
  apply (hasSum_pre_boxEval _ hz).unique
  rw [hf.seq_col]
  exact hf.hasSum_eval _ _ hz.le

theorem Column.ext (hf : Column f) (hg : Column g)
    (he : ∀ z hz, (eval z hz).map f = (eval z hz).map g) : f = g := by
  refine ArcCat.ext (funext fun z => Formal.ext fun k => ?_)
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds z.property)
  let D : Disk := ⟨z,r,hr.le⟩
  have hc : hf.col D h = hg.col D h :=
    boxEval_ext (fun w hw => by rw [hf.col_boxEval _ _ hw,hg.col_boxEval _ _ hw]; exact he ..)
  have hck : (expands D h).map f k = (expands D h).map g k := by
    rw [← hf.seq_col, ← hg.seq_col, hc]
  rw [expands_apply,expands_apply] at hck
  have : ((D.r : ℂ)^k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  exact smul_right_injective _ this hck

variable {P Q : Idx}

@[reassoc] theorem Column.col_move (hf : Column f) (h : Into P Q)
    (hp : P.disk.set ⊆ U) (hq : Q.disk.set ⊆ U) :
    hf.col P.disk hp ≫ move P Q _ = hf.col Q.disk hq := by
  refine boxEval_ext fun z hz => ?_
  rw [Category.assoc, move_boxEval h _ hz, hf.col_boxEval _ _ (h.rel_lt hz),
    hf.col_boxEval _ _ hz]
  simp only [eval_map, mul_add, ← add_assoc, ← mul_assoc, Idx.center_rel, Idx.radius_rel']

lemma Column.recenter_expands (hf : Column f) (h : Into P Q)
    (hp : P.disk.set ⊆ U) (hq : Q.disk.set ⊆ U) :
    recenter P Q ((expands P.disk hp).map f) = (expands Q.disk hq).map f := by
  rw [← hf.seq_col, ← seq_move h, hf.col_move h hp hq, hf.seq_col]

lemma column_iff :
    Column f ↔
      (∀ D h, ∃ c, seq c = (expands D h).map f) ∧
      (∀ (D : Disk) (h : D.set ⊆ U) {z : ℂ} (hz : ‖z‖ < 1),
        HasSum (fun k => z^k • (expands D h).map f k)
          ((eval _ (h (mem_disk D hz.le))).map f)) :=
  ⟨fun hf => ⟨hf.fits.column,hf.fits.agrees⟩, fun ⟨a,v⟩ => ⟨a,v⟩⟩

lemma column_zero : Column (0 : A ⟶ B) := by
  simpa using! (column_const (U := U) (0 : A.base ⟶ B.base))

lemma column_id (A : ArcCat U S) : Column (𝟙 A) :=
  column_const (𝟙 A.base)

lemma Column.add (hf : Column f) (hg : Column g) : Column (f+g) := by
  obtain ⟨cf,ef⟩ := column_iff.mp hf
  obtain ⟨cg,eg⟩ := column_iff.mp hg
  rw [column_iff]
  simp only [Functor.map_add,Formal.add_apply,smul_add]
  refine ⟨fun D h => ?_,fun D h _ hz => (ef D h hz).add (eg D h hz)⟩
  obtain ⟨a,ha⟩ := cf D h
  obtain ⟨b,hb⟩ := cg D h
  rw [← ha,← hb]
  exact ⟨a+b,Formal.ext fun _ => Preadditive.add_comp ..⟩

lemma Column.neg (hf : Column f) : Column (-f) := by
  obtain ⟨cf,ef⟩ := column_iff.mp hf
  rw [column_iff]
  simp only [Functor.map_neg,Formal.neg_apply,smul_neg]
  refine ⟨fun D h => ?_,fun D h _ hz => (ef D h hz).neg⟩
  obtain ⟨a,ha⟩ := cf D h
  rw [← ha]
  exact ⟨-a,Formal.ext fun _ => Preadditive.neg_comp ..⟩

lemma Column.sub (hf : Column f) (hg : Column g) : Column (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

variable (D : Disk) (h : D.set ⊆ U)

lemma Column.col_add (hf : Column f) (hg : Column g) :
    (hf.add hg).col D h = hf.col D h + hg.col D h :=
  boxEval_ext (fun _ hz => by simp [Column.col_boxEval _ _ _ hz])

lemma Column.col_neg (hf : Column f) :
    hf.neg.col D h = -hf.col D h :=
  boxEval_ext (fun _ hz => by simp [Column.col_boxEval _ _ _ hz])

lemma col_const {X Y : Ban ℂ S} (a : X ⟶ Y) :
    (column_const a).col D h = a ≫ unit Y 0 :=
  boxEval_ext (fun _ hz => by
    erw [Column.col_boxEval _ _ _ hz,eval_const,Category.assoc,unit_boxEval _ hz,
      pow_zero,one_smul,Category.comp_id])

section Entire

variable (U)
variable {X Y : Entire (Ban ℂ S)}

private lemma scale_entire (t : X ⟶ Y) :
    scale (fun z : U => Formal.center t.series z.val 1) D h =
      Formal.center t.series D.c D.r := by
  apply Formal.ext; intro k
  rw [scale,← Formal.center_zero_apply,t.isEntire.center_center]
  simp

lemma fits_entire (t : X ⟶ Y) :
    Fits (fun z : U => Formal.center t.series z.val 1) := by
  constructor
  · intro D h
    rw [scale_entire]
    exact ⟨_,seq_pack (t.isEntire.center _ _)⟩
  · intro D h z hz
    rw [scale_entire, Formal.center_apply_zero, ← t.isEntire.eval_center]
    exact (t.isEntire.center _ _).hasSum_eval z

/-- Include an entire series. -/
@[instance_reducible]
def ofEntire : Entire (Ban ℂ S) ⥤ ArcCat U S where
  obj X := of X.base
  map t := (fits_entire U t).hom
  map_id X := ext (funext fun _ => Formal.center_const (𝟙 X.base) ..)
  map_comp t u := ext (funext fun _ => t.isEntire.center_comp u.isEntire ..)

instance : (ofEntire (S := S) U).Additive where
  map_add {_ _ t u} := ext (funext fun _ => t.isEntire.center_add u.isEntire ..)

lemma column_ofEntire (t : X ⟶ Y) : Column ((ofEntire U).map t) := fits_entire U t

lemma ofEntire_raw (t : X ⟶ Y) (z : U) :
    ((ofEntire U).map t).raw z = Formal.center t.series z.val 1 := rfl

lemma expands_ofEntire (t : X ⟶ Y) :
    (expands D h).map ((ofEntire U).map t) = Formal.center t.series D.c D.r :=
  scale_entire U D h t

lemma eval_ofEntire (t : X ⟶ Y) (z : ℂ) (hz : z ∈ U) :
    (eval z hz).map ((ofEntire U).map t) = (Entire.eval z).map t :=
  Formal.center_apply_zero ..

end Entire

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
