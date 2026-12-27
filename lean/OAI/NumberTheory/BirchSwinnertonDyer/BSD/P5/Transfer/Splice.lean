module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Cassette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Spool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain

/-!
# The sheared collection

Given a spool, first squash depth labels. We will take the disk as
depth zero, keeping the positive-depth tail literally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Real Windows
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I : Type}


variable {u : Profile I}

namespace Panel
variable {X Y : Panel C u}

/-- Static arrow does not decrease depth. -/
def Rising (f : X ⟶ Y) :=
  ∀ i y x, f.mat i y x ≠ 0 → (X.seq i).d x ≤ (Y.seq i).d y

lemma Rising.still {f : X ⟶ Y} (h : Rising f) (i) : Still (f.atI i) :=
  PinnedPlus.of_step 0 (by simpa only [add_zero] using h i)

abbrev front (X : Panel C u) := X.mask (fun i x => (X.seq i).d x = 0)
abbrev aft (X : Panel C u) : X.IndexPred := fun i x => (X.seq i).d x ≠ 0
abbrev rest (X : Panel C u) : Panel C u :=
  of u (fun i => (X.seq i).restr (X.aft i)) (X.format.restr _)
abbrev emit (X : Panel C u) : X.rest ⟶ X :=
  enter (fun i => (X.seq i).incl _) (called_level (X := X.rest) (Y := X)
    _ (fun _ => DSeq.incl_level _ _))
abbrev eject (X : Panel C u) : X ⟶ X.rest :=
  enter (fun i => (X.seq i).proj _) (called_level (X := X) (Y := X.rest)
    _ (fun _ => DSeq.proj_level _ _))

theorem eject_emit (X : Panel C u) :
    X.eject ≫ X.emit = 𝟙 X - X.front := by
  rw [front, ← mask_not]
  exact lit_ext fun i => (mask_lit _ i).symm

lemma emit_rising (X : Panel C u) : Rising X.emit :=
  fun i y x e => (((X.seq i).incl_level _ y x).resolve_left e).1.le

lemma Rising.eject {f : X ⟶ X} (h : X.front ≫ f = f)
    (hx : ∀ i, (X.seq i).Nonneg) :
    Rising ((𝟙 X - f) ≫ X.eject) := by
  rw [Preadditive.sub_comp, Category.id_comp, ← h, Category.assoc]
  intro i y x
  rw [Hom.mat, sub_atI, MatSystem.mat_sub, Mat.sub_apply]
  change X.eject.mat i y x - (X.front ≫ f ≫ X.eject).mat i y x ≠ 0 → _
  rw [mask_comp]
  split
  · next h => rw [h]; exact fun _ => hx i y.1
  rw [sub_zero]
  exact fun e => (((X.seq i).proj_level _ y x).resolve_left e).1.le

lemma Rising.read {f : X ⟶ Y} (h : X.front ≫ f = f)
    (hy : ∀ i, (Y.seq i).Nonneg) :
    Rising f := by
  rw [← h]
  intro i y x
  rw [mask_comp]
  split
  · next h => rw [h]; exact fun _ => hy i y
  · simp

variable {r : C → ℝ≥0∞}

lemma rest_caliber (hc : Caliber r u X.seq) : Caliber r u X.rest.seq :=
  let ⟨m,h,b⟩ := hc
  ⟨m,h,fun i d => le_trans (ENNReal.tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := X.aft i))
    (fun x => if (X.seq i).d x = d then 1 + r ((X.seq i).obj x) else 0)) (b i d)⟩

lemma squash_caliber {j : I → ℤ} (hj : ExpLin u (fun i => j i)) (hc : Caliber r u X.seq) :
    Caliber r u (X.squash hj.moderate).seq := by
  refine hc.compress hj _ (fun _ => .refl _) (fun _ _ => rfl) fun i x => ?_
  change Squash.depth (j i) ((X.seq i).d x) = (X.seq i).d x ∨ _
  rw [Squash.depth]
  split
  · right
    exact_mod_cast show |(X.seq i).d x| ≤ |j i| by simp only [abs_eq_max_neg]; omega
  · left; rfl

variable {j : I → ℤ} (hj : Moderate u (fun i => j i))

theorem front_squash (hx : ∀ i, (X.seq i).Nonneg) (hp : ∀ i, 0 < j i) :
    (X.squash hj).front = X.liftOut hj ≫ X.pref j ≫ X.bury hj := by
  refine mat_ext (fun i y x => ?_)
  rw [liftOut_comp, comp_bury, mask_mat, mask_mat]
  obtain rfl|h := eq_or_ne y x
  · rw [Mat.diag_self, Mat.diag_self]
    have e : ((X.squash hj).seq i).d y = 0 ↔ (X.seq i).d y < j i :=
      Squash.eq_zero (hx i y) (hp i)
    by_cases h : (X.seq i).d y < j i <;> simp [e,h]
  · rw [Mat.diag_ne _ h, Mat.diag_ne (S := (X.seq i).toShape) _ h]

lemma rest_gap (hx : ∀ i, (X.seq i).Nonneg)
    (i) (x : ((X.squash hj).rest.seq i).ι) :
    j i ≤ ((X.squash hj).rest.seq i).d x := by
  have h := hx i x.1
  have e : Squash.depth (j i) ((X.seq i).d x.1) ≠ 0 := x.2
  change j i ≤ Squash.depth (j i) ((X.seq i).d x.1)
  rw [Squash.depth] at *
  split <;> grind

end Panel

open Panel

/-- Recording data at positive cut of controlled growth. -/
structure Tape (r : C → ℝ≥0∞) (X : Panel C u) (j : I → ℤ) extends Spool r X j where
  depth : ExpLin u (fun i => j i)
  pos : ∀ i, 0 < j i

namespace Tape

variable {r : C → ℝ≥0∞} {X : Panel C u} {j : I → ℤ}
    (t : Tape r X j)

abbrev base := X.squash t.depth.moderate
def recordDisk := X.liftOut t.depth.moderate ≫ t.s
def playDisk := t.t ≫ X.bury t.depth.moderate

lemma nn (i) : (t.base.seq i).Nonneg :=
  Squash.shape_nonneg _ _ (t.nonneg i)

@[reassoc] lemma record_front :
    t.base.front ≫ t.recordDisk = t.recordDisk := by
  rw [front_squash _ t.nonneg t.pos]
  simp [recordDisk, t.pref_s]

lemma disk_front :
    t.recordDisk ≫ t.playDisk ≫ t.base.front = t.base.front := by
  rw [front_squash _ t.nonneg t.pos]
  simp [recordDisk,playDisk,t.collect_assoc]

abbrev card : Bool → Panel C u
  | false => t.base.rest
  | true => dot u t.disk

abbrev record : ∀ b, t.base ⟶ t.card b
  | false => (𝟙 _ - t.recordDisk ≫ t.playDisk) ≫ t.base.eject
  | true => t.recordDisk

abbrev play : ∀ b, t.card b ⟶ t.base
  | false => t.base.emit
  | true => t.playDisk

lemma record_rising : ∀ b, Rising (t.record b)
  | false => Rising.eject (t.record_front_assoc _) t.nn
  | true => Rising.read t.record_front (fun _ _ => le_refl 0)

lemma play_rising : ∀ b, Rising (t.play b)
  | false => t.base.emit_rising
  | true => fun i y _ _ => t.nn i y

lemma restores :
    ∑ b, t.record b ≫ t.play b = 𝟙 _ := by
  rw [Fintype.sum_bool]
  change t.recordDisk ≫ t.playDisk +
    ((𝟙 _ - t.recordDisk ≫ t.playDisk) ≫ t.base.eject) ≫ t.base.emit = _
  rw [Category.assoc, eject_emit, Preadditive.comp_sub, Category.comp_id,
    Preadditive.sub_comp, Category.assoc, t.disk_front, Category.id_comp]
  abel

lemma restores_raw :
    ∑ b, (X.bury t.depth.moderate ≫ t.record b) ≫
      (t.play b ≫ X.liftOut t.depth.moderate) = 𝟙 _ := by
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc (t.record _), ← Preadditive.sum_comp, t.restores,
    Category.id_comp, bury_liftOut]

abbrev caseAt (i : I) : Cassette (X.atI i) where
  card b := (t.card b).atI i
  cut b := (X.bury t.depth.moderate ≫ t.record b).atI i
  paste b := (t.play b ≫ X.liftOut t.depth.moderate).atI i
  cut_still b := Still.comp (bury_still ..) ((t.record_rising b).still i)
  paste_still b := ((t.play_rising b).still i).comp (liftOut_still ..)
  total := by simpa only [sum_atI, comp_atI, id_atI] using congrArg (fun f : X ⟶ X => f.atI i) t.restores_raw

lemma cut_disk (i) : (t.caseAt i).cut true = t.s.atI i :=
  congrArg (fun f => f.atI i) (X.bury_liftOut_assoc t.depth.moderate t.s)

lemma paste_disk (i) : (t.caseAt i).paste true = t.t.atI i :=
  congrArg (fun f => f.atI i) (show (t.t ≫ X.bury t.depth.moderate) ≫ X.liftOut t.depth.moderate = t.t by simp)

lemma card_caliber :
    Caliber r (fun p : I × Bool => u p.1) (fun p => (t.card p.2).seq p.1) := by
  refine Caliber.cover (fun b i => (i,b)) (fun p => ⟨p.2,p.1,rfl⟩) ?_
  rintro (_|_)
  · exact rest_caliber (squash_caliber t.depth t.caliber)
  · exact t.size

lemma card_nonneg (i) : ∀ b, ((t.card b).seq i).Nonneg
  | false => fun x => t.nn i x.1
  | true => fun _ => le_refl 0

lemma gap (i) : ∀ b x, 0 < ((t.card b).seq i).d x → j i ≤ ((t.card b).seq i).d x
  | false, x, _ => rest_gap _ t.nonneg i x
  | true, _, h => (lt_irrefl (0 : ℤ) h).elim

lemma disk_of_zero (i) : ∀ b x, ((t.card b).seq i).d x = 0 → b = true
  | false, x, e => (x.property e).elim
  | true, _, _ => rfl

lemma record_weight :
    PWt (fun p : I × Bool => u p.1) (fun _ => Label.basic) (fun _ => 0)
      (fun p => (t.record p.2).mat p.1) :=
  DWt.of_cover (fun b i => (i,b)) (fun p => ⟨p.2,p.1,rfl⟩)
    fun b => hom_basic _ (t.record_rising b)

lemma play_weight :
    PWt (fun p : I × Bool => u p.1) (fun _ => Label.basic) (fun _ => 0)
      (fun p => (t.play p.2).mat p.1) :=
  DWt.of_cover (fun b i => (i,b)) (fun p => ⟨p.2,p.1,rfl⟩)
    fun b => hom_basic _ (t.play_rising b)

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
