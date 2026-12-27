module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station

/-!
# Delay potentials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat Filter

variable [LinearOrder ι] {A B : Sample p}

/-- Two-parameter weights: negative slope, and a jump at the crossing. -/
structure Weight where
  slope : ℝ
  jump : ℝ

namespace Weight

variable (w : Weight) {J K : Finset ι}

def val (x : Mix J K) :=
  if x.tgt = ∅ then -w.slope * x.src.card else w.jump - w.slope * x.tgt.card

def source (s : FaceIx J) := -w.slope * s.val.card

def target (a : FaceIx K) := w.jump - w.slope * a.val.card

lemma val_source (K) (s : FaceIx J) : w.val (Mix.source J K s) = w.source s := by
  rw [val,_root_.ite_eq_left (by rfl)]
  rfl

lemma val_row (J) (a : FaceIx K) (s) : w.val (Mix.row J a s) = w.target a := by
  rw [val,_root_.ite_eq_right (by exact a.property.2.ne_empty)]
  rfl

lemma val_target (J) (a : FaceIx K) : w.val (Mix.target J K a) = w.target a := by
  rw [← Mix.row_empty,val_row]

def Fits (j : Join A B) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → Thread.Delay (w.val y - w.val x) (j.art x) (j.art y)

def Gap (J K : Finset ι) (d : ℝ) : Prop :=
  ∀ (s : FaceIx J) (a : FaceIx K), d ≤ w.target a - w.source s

def cost (J : Finset ι) := w.jump + w.slope * J.card

lemma fits_of_forward (j : Join A B)
    (s : 0 ≤ w.slope) (a : A.test.val.Bounded w.slope w.slope)
    (b : B.test.val.Bounded w.slope w.slope)
    (h : j.Forward (w.cost A.block)) : w.Fits j := by
  have strict {S T : Finset ι} (l : S ⊆ T) (n : S ≠ T) :
      w.slope * ((S.card:ℝ)+1) ≤ w.slope * T.card :=
    mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_lt_card (ssubset_of_subset_of_ne l n)) s
  intro x y l z hz
  by_cases ey : y.tgt = ∅
  · have ex := Finset.subset_empty.mp (l.2.trans ey.le)
    obtain e|n := eq_or_ne x.src y.src
    · rw [Mix.ext e (ex.trans ey.symm),sub_self,sub_self]
    · refine le_trans ?_ (j.delay_source a l ey z hz)
      rw [val,val,_root_.ite_eq_left ey,_root_.ite_eq_left ex]
      linarith [strict l.1 n]
  by_cases ex : x.tgt = ∅
  · refine le_trans ?_ (h l ex ey z hz)
    rw [val,val,_root_.ite_eq_right ey,_root_.ite_eq_left ex,cost]
    have bnd : w.slope * x.src.card ≤ w.slope * A.block.card :=
      mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_le_card x.src_sub) s
    linarith [show 0 ≤ w.slope * y.tgt.card by positivity]
  rw [val,val,_root_.ite_eq_right ey,_root_.ite_eq_right ex]
  obtain e|n := eq_or_ne x.tgt y.tgt
  · rw [e,j.root_row ex e,sub_self,sub_self]
  · refine le_trans ?_ (j.delay_target b l ex z hz)
    linarith [strict l.2 n]

lemma exists_gap (hp : Habitat b p) (A B : Sample p) (d : ℝ) :
    ∃ (w : Weight) (D : ℝ), w.Gap A.block B.block d ∧
      ∀ j : Join A B, j.Forward D → w.Fits j := by
  obtain ⟨r,pos,a,h⟩ := ((eventually_ge_atTop 0).and
    ((A.relax hp.valid).eventually_bounded.and (B.relax hp.valid).eventually_bounded)).exists
  let w : Weight := ⟨r,d + r * B.block.card⟩
  refine ⟨w,_,?_,fun j => w.fits_of_forward j pos a h⟩
  intro s u
  change d ≤ (d + r * B.block.card - r * u.val.card) - (-r * s.val.card)
  have bnd : r * u.val.card ≤ r * B.block.card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card u.property.1) pos
  linarith [show 0 ≤ r * s.val.card by positivity]

lemma exists_fits (hp : Habitat b p) (j : Join A B) :
    ∃ w : Weight, w.Fits j := by
  have bd : ∀ᶠ r in atTop, ∀ x i, ((j.art x).piece i).val.Bounded r r :=
    eventually_all.mpr fun x => eventually_all.mpr fun i =>
      (hp.valid _ ((j.art x).piece i).property).eventually_bounded
  obtain ⟨r,bnd,pos,a,h⟩ := (bd.and ((eventually_ge_atTop 0).and
    ((A.relax hp.valid).eventually_bounded.and (B.relax hp.valid).eventually_bounded))).exists
  let w : Weight := ⟨r,-r - r * A.block.card⟩
  refine ⟨w,w.fits_of_forward j pos a h ?_⟩
  rw [show w.cost A.block = -r from sub_add_cancel _ _]
  rintro x y l _ _ z ⟨i,hz⟩
  have mem (t : Thread p) : t.weave.root ∈ t.weave.face := by
    rw [← t.weave.piece_root 0, ← t.weave.piece_face 0]
    exact (t.piece 0).val.root_mem
  have t := (bnd y i z hz).1
  rw [(j.art y).weave.piece_face] at t
  exact neg_le_of_abs_le (t _ (Thread.face_mono (j.mono l) (mem _)) _ (mem _))

end Weight

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
