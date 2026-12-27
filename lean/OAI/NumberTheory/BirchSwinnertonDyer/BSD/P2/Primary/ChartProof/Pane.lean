module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartData

/-!
# Cubical blocks from the layout

Coordinates `Option ι`: band coordinate and positive axes.
Distinguished age coordinate: arithmetic age.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof

open SharedCat
open Set Function
open scoped Classical

section

variable (B : FreqBox)

def atBand (t : ℝ) := B.x + B.len * t

@[simp] lemma atBand_zero : atBand B 0 = B.x := by simp [atBand]
@[simp] lemma atBand_one : atBand B 1 = B.y := by simp [atBand,FreqBox.len]

lemma band_inc : StrictMono (atBand B) :=
  fun _ _ h => by unfold atBand; gcongr; exact B.len_pos

variable {l r : J}

def spanBox (h : l < r) : FreqBox where
  x := atBand B l
  y := atBand B r
  h := B.h
  xy := band_inc B h
  len_le := by
    apply le_trans _ B.len_le
    exact sub_le_sub ((band_inc B |>.monotone r.property.2).trans (atBand_one B).le)
      ((atBand_zero B).ge.trans ((band_inc B).monotone l.property.1))
  pos := B.pos

lemma spanBox_le (h : l < r) : spanBox B h ≤ B := by
  refine ⟨FreqBox.band_subset.mpr ?_,le_rfl⟩
  rw [← atBand_zero B,← atBand_one B]
  exact ⟨(band_inc B).monotone l.property.1,(band_inc B).monotone r.property.2⟩

lemma spanBox_mu (h : l < r) : (spanBox B h).μ = B.μ * (r.val - l.val) := by
  unfold spanBox FreqBox.μ FreqBox.len atBand
  dsimp only [FreqBox.len]
  ring

lemma spanBox_full (h : (0:J) < 1) : spanBox B h = B :=
  FreqBox.ext (atBand_zero B) (atBand_one B) rfl

end

section
variable {ι : Type}

def depths (a : J) (y : ι → J) : Axis ι → ℝ :=
  WithBot.recBotCoe a (fun i => y i)

@[simp] lemma depths_bot (a) (y : ι → J) : depths a y ⊥ = a.val := rfl
@[simp] lemma depths_i (a) (y : ι → J) (i : ι) : depths a y i = (y i).val := rfl

lemma depths_cube (a) (y : ι → J) : Cube (depths a y) := by
  constructor <;> intro i <;> induction i using WithBot.recBotCoe
  · exact a.property.1
  · exact (y _).property.1
  · exact a.property.2
  · exact (y _).property.2

lemma depths_mono {a a'} {y y' : ι → J} (ha : a ≤ a') (hy : y ≤ y') :
    depths a y ≤ depths a' y' := by
  intro i
  induction i using WithBot.recBotCoe
  · exact ha
  · exact hy _

@[simp] lemma depths_one : depths 1 (1 : ι → J) = 1 := by
  ext i; induction i using WithBot.recBotCoe <;> rfl

end

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {ι : Type} [Fintype ι] {I : Ink ι} {g : Layout I X} {W : ℝ}
    {tint : Finset I.Color} {B : FreqBox} (C : Chart g W tint B)

def pane (l r a : J) (y : ι → J) (d : ι → Bool) :=
  if h : l < r then g.jacket tint (spanBox B h) (C.paint d) (depths a y)
  else ⊥

variable {l r : J}

include C in
lemma usable (h : l < r) : (spanBox B h).μ ≤ W :=
  (FreqBox.μ_mono (spanBox_le B h)).trans C.usable

lemma pane_size (h : l ≤ r) (a y d) :
    size (pane C l r a y d) =
      size (g.pad tint B) * a.val * (r.val - l.val) * ∏ i, (y i).val := by
  rcases h.eq_or_lt with rfl|h
  · simp [pane]
  rw [pane,_root_.dite_eq_left h,C.good.jacket_size _ (usable C h) _ (depths_cube ..),
    C.good.pad_size _ (usable C h),C.good.pad_size _ C.usable,spanBox_mu, prod_axis]
  simp only [depths_bot,depths_i]
  ring

lemma pane_mono {l' r' a a' : J} {y y' : ι → J} {d d'}
    (hl : l' ≤ l) (hr : r ≤ r') (ha : a ≤ a') (hy : y ≤ y')
    (hd : ∀ i, y' i ≠ 1 → d i = d' i) :
    pane C l r a y d ≤ pane C l' r' a' y' d' := by
  rw [pane]
  split
  case isFalse => exact bot_le
  rename_i h
  have h' := (hl.trans_lt h).trans_le hr
  rw [pane,_root_.dite_eq_left h']
  refine C.good.jacket_le le_rfl ?_ (usable C h') (depths_cube ..).1
    (depths_mono ha hy) (depths_cube ..).2 ?_
  · exact ⟨FreqBox.band_subset.mpr ⟨(band_inc B).monotone hl,(band_inc B).monotone hr⟩,le_rfl⟩
  · intro c _ i hi
    have : y' i < 1 := hi
    rw [Chart.paint,Chart.paint,hd i this.ne]

lemma pane_full (a y d) :
    pane C 0 1 a y d = g.jacket tint B (C.paint d) (depths a y) := by
  have h : (0:J) < 1 := show (0:ℝ) < 1 from zero_lt_one
  rw [pane,_root_.dite_eq_left h, spanBox_full]

lemma pane_dis (t d e) :
    Disjoint (pane C 0 t 1 1 d) (pane C t 1 1 1 e) := by
  rw [pane,pane]
  split
  case isFalse => exact disjoint_bot_left
  rename_i h
  split
  case isFalse => exact disjoint_bot_right
  rename_i k
  rw [depths_one,C.good.jacket_one _ (usable C h),C.good.jacket_one _ (usable C k)]
  refine C.good.pad_disjoint (usable C h) (usable C k) (FreqBox.band_disjoint.mpr (.inl le_rfl)) ?_
  rw [← add_mul,spanBox_mu,spanBox_mu,← mul_add,add_comm (_ - _),sub_add_sub_cancel]
  simpa using (mul_le_of_le_one_right B.μ_pos.le (I.frac_le_one tint)).trans C.usable


lemma pane_comp (a d) : IsComplemented (pane C 0 1 a 1 d) := by
  rw [pane_full,Layout.jacket]
  split
  case isFalse => exact ⟨_,isCompl_bot_top⟩
  rename_i h
  let A := B.resize (B.h * a.val) (mul_pos B.pos h)
  have hA : A.μ ≤ W := (FreqBox.μ_mono ((B.resize_le_self _).mpr
    (mul_le_of_le_one_right B.pos.le a.property.2))).trans C.usable
  change IsComplemented (g.patch tint A (C.paint d) 1)
  rw [C.good.patch_one _ hA]
  exact C.good.pad_comp _ hA

lemma axis_dis (i : ι) (t) :
    Disjoint (pane C 0 1 1 (strip i t) forward) (pane C 0 1 1 (strip i (rev t)) backward) := by
  rw [pane_full,pane_full]
  let p b := C.paint (bif b then forward else backward)
  let y b := depths 1 (strip i (bif b then t else rev t))
  apply Layout.Good.disjoint_of_bool (fun b => g.jacket tint B (p b) (y b))
  apply C.good.jacket_axis_indep _ C.usable i _ p y (fun _ _ => depths_cube ..)
  · intro c hc
    rintro (_|_) _ (_|_) _ h
    · rfl
    · exact (C.sep c hc i h.symm).elim
    · exact (C.sep c hc i h).elim
    · rfl
  · rw [Fintype.sum_bool]
    change (update (1 : ι → J) i t i).val + (update (1 : ι → J) i (rev t) i).val ≤ 1
    rw [update_self,update_self]
    exact (add_sub_cancel ..).le

def lo (t : J) (d : Bool) : J := bif d then rev t else 0
def hi (t : J) (d : Bool) : J := bif d then 1 else t


@[simp] lemma lo_one (d) : lo 1 d = 0 := by cases d <;> simp [lo,rev]
@[simp] lemma hi_one (d) : hi 1 d = 1 := by cases d <;> rfl

lemma wider {t t' : J} {d d'} (ht : t ≤ t') (hd : t' ≠ 1 → d = d') :
    lo t' d' ≤ lo t d ∧ hi t d ≤ hi t' d' := by
  by_cases h : t' = 1
  · rw [h, lo_one, hi_one]
    exact ⟨(lo t d).property.1,(hi t d).property.2⟩
  rw [hd h]
  cases d'
  · exact ⟨le_rfl,ht⟩
  · exact ⟨sub_le_sub_left (show t.val ≤ t'.val from ht) _,le_rfl⟩

def tile (a : J) (y : Option ι → J) (d : Option ι → Bool) :=
  pane C (lo (y none) (d none)) (hi (y none) (d none)) a (y ∘ some) (d ∘ some)

lemma tile_band (a t d) :
    tile C a (strip none t) d =
      pane C (lo t (d none)) (hi t (d none)) a 1 (d ∘ some) := by
  rw [tile]
  congr 1
  · simp [strip]
  · simp [strip]
  · funext; simp [strip]

lemma tile_axis (a i t d) :
    tile C a (strip (some i) t) d = pane C 0 1 a (strip i t) (d ∘ some) := by
  rw [tile]
  congr 1
  · simp [strip]
  · simp [strip]
  · funext j; by_cases h : j = i <;> simp [strip,h]


def model : Mosaic (Option ι) X where
  root := g.pad tint B
  block := tile C
  mono ha hy hd := by
    obtain ⟨hl,hr⟩ := wider (hy none) (hd none)
    exact pane_mono C hl hr ha (fun _ => hy _) (fun _ => hd _)
  full := by
    change pane C 0 1 1 1 forward = _
    rw [pane_full,depths_one,C.good.jacket_one _ C.usable]
  rank a y d := by
    have hl (t d) : lo t d ≤ hi t d := by
      cases d
      · exact t.property.1
      · exact (rev t).property.2
    have e (t d) : (hi t d).val - (lo t d).val = t.val := by cases d <;> simp [lo,hi,rev]
    rw [tile, pane_size C (hl ..),e, Fintype.prod_option,mul_assoc (_ * _)]
    rfl
  comp a := pane_comp C a forward
  dis i t := by
    cases i with
    | none =>
      rw [tile_band,tile_band]
      change Disjoint _ (pane C (rev (rev t)) _ _ _ _)
      rw [show rev (rev t) = t from unitInterval.symm_symm _]
      exact pane_dis C ..
    | some i =>
      rw [tile_axis,tile_axis]
      exact axis_dis C ..

lemma band_left (t) :
    ((model C).fork none t).l = pane C 0 t 1 1 forward :=
  tile_band C 1 t forward

lemma band_right (t) :
    ((model C).fork none t).r = pane C t 1 1 1 backward := by
  change tile C 1 (strip none (rev t)) backward = _
  rw [tile_band]
  change pane C (rev (rev t)) 1 1 1 backward = _
  rw [show rev (rev t) = t from unitInterval.symm_symm _]

lemma pane_band (h : l ≤ r) (a y d) :
    pane C l r a y d =
      pane C 0 r a y d ⊓ ((model C).fork none l).r := by
  let s := (model C).fork none l
  have hl : pane C 0 l a y d ≤ s.l := by
    rw [show s.l = _ from band_left C l]
    exact pane_mono C le_rfl le_rfl a.property.2 (Mosaic.vec_le _) (by simp)
  have hr : pane C l r a y d ≤ s.r := by
    rw [show s.r = _ from band_right C l]
    exact pane_mono C le_rfl r.property.2 a.property.2 (Mosaic.vec_le _) (by simp)
  have e : pane C 0 l a y d ⊔ pane C l r a y d = pane C 0 r a y d := by
    apply eq_of_le_of_size_eq (sup_le
      (pane_mono C le_rfl h le_rfl le_rfl (by simp))
      (pane_mono C l.property.1 le_rfl le_rfl le_rfl (by simp)))
    rw [s.plus_size hl hr,pane_size C (show 0 ≤ l from l.property.1),pane_size C h,
      pane_size C (show 0 ≤ r from r.property.1)]
    ring
  rw [← e]
  exact (s.proj_right hl hr).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof
