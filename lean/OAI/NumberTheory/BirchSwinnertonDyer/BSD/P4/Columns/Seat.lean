module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Silence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMask

/-!
# Prescription at a focus

At one place v (the focus) we want to extend inputs on a slot [s,t].
Data will be built locally over clopen U at v, restoring the input
on U and zero on other sectors through this duration. We use a
slightly wider slot [s-F,t] to do this, so we can perform operations
which cost a little on U.

* We prescribe a wire at some suitable pole P, from inputs on [s,t].
  On a slot at v of duration t - (s - F), starting at P, this is zero
  off U, and on U it is the pole-increased, extended input.
* Operations then start from P. To [s-F,t] we can restore the prefix
  on U provided the operation acts locally on U as a scalar.
* We sum over the pieces U at the end, not needing them consistent.

Taking F uniformly across sectors is convenient for trimming afterwards.
In the fees, we control **width** and **cost at U** separately. The
width of P must support this duration. We do not require any uniform
fee bound elsewhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.CategoryTheory CategoryTheory Limits P2 P3 SharedCat

/-- One piece of a column. -/
structure Seat (v : Place ℚ) (s t : ℝ) where
  le : s ≤ t
  F : ℝ
  nonneg : 0 ≤ F
  U : Zone v
  P : Pole
  width : P.width = t - (s - F)
  high : ∀ x ∈ U, -s ≤ P x.lab

namespace Seat

variable {v : Place ℚ} {s t : ℝ} (S : Seat v s t)

def early : ℝ := s - S.F

lemma early_le : S.early ≤ s := sub_le_self _ S.nonneg

def duration : ℝ := t - S.early


abbrev wide : Pane v := Pane.band v S.early t

abbrev stretch : Pane v := Pane.band v s (t+S.F)

/-- Source pane for action into [r,z]. -/
def source (w : Place ℚ) (r z : ℝ) : Pane w :=
  translate (Pane.band w r z) (S.P - (Pane.band w r z).hi)

lemma source_depth (w r z) : (S.source w r z).depth = (Pane.band w r z).depth :=
  translate_depth ..

lemma source_hi (w r z) (x : PlaceOver w) : (S.source w r z).hi x.lab = S.P x.lab := by
  simp [source]

lemma source_lo (w r z) (x : PlaceOver w) :
    (S.source w r z).lo x.lab = -max r z + (S.P x.lab + r) := by
  simp [source]

lemma below (w r z) : (S.source w r z).Below S.P :=
  fun _ _ => (S.source_hi ..).ge

lemma source_matches (w r z) : (S.source w r z).Matches S.P :=
  fun _ _ => (S.source_hi ..).symm

abbrev critical := S.source v S.early t

lemma width_eq : S.P.width = S.critical.depth.width := by
  rw [S.source_depth, S.width, Pane.width_band_depth,
    posPart_eq_self.mpr (sub_nonneg.mpr (S.early_le.trans S.le))]
  rfl

lemma critical_depth (x : PlaceOver v) : S.critical.depth x.lab = S.duration := by
  rw [S.source_depth, Pane.band_depth,
    posPart_eq_self.mpr (sub_nonneg.mpr (S.early_le.trans S.le)), Pole.smul_apply,
    x.atBase_lab, mul_one]
  rfl

lemma stretch_trim :
    S.stretch.CanMove 0 (S.critical.trim S.U) where
  sub := fun _ _ => trivial

  hi x hx := by
    rw [Pane.trim_hi, S.source_hi]
    simpa [stretch] using S.high x hx.2
  lo x hx := by
    have hu : x ∈ S.U := hx.2
    rw [Pane.trim_lo_lab, _root_.ite_eq_left hu, S.source_lo, max_eq_right (S.early_le.trans S.le),
      stretch, Pane.band_lo, max_eq_right (S.le.trans (le_add_of_nonneg_right S.nonneg)),
      Pole.smul_apply, x.atBase_lab, mul_one, Pole.zero_apply, add_zero]
    unfold early
    linarith [S.high x hu]

lemma source_shorten (w r) {z z'} (h : z ≤ z') :
    (S.source w r z').CanMove 0 (S.source w r z) where
  sub := fun _ _ => trivial
  hi x _ := by simp [source_hi]
  lo x _ := by rw [source_lo, source_lo, Pole.zero_apply, add_zero]; gcongr

variable {w : Place ℚ} {r : ℝ} {k : Pole}

def Funds (w : Place ℚ) (r : ℝ) (k : Pole) : Prop :=
  ∀ x : PlaceOver w, (S.P + k) x.lab ≤ -r

lemma move (hf : S.Funds w r k) (z) :
    (S.source w r z).CanMove k (Pane.band w r z) where
  sub := fun _ _ => trivial
  hi x _ := by simpa [source_hi] using hf x
  lo x _ := by
    rw [source_lo, Pane.band_lo, Pole.smul_apply, x.atBase_lab, mul_one]
    have := hf x
    rw [Pole.add_apply] at this
    linarith

variable {C : Type*} [Category* C] [Preadditive C] {W : Pole ⥤ C}
  (hW : Rect.Binary 0 W)

lemma allows : S.stretch.Allows S.critical (scalar W (flag S.U)) := by
  rw [scalar_flag]
  exact Pane.Allows.extension _ (fun _ _ => trivial) (.one S.stretch_trim)


include hW in
lemma flag_move :
    S.stretch.transport S.critical (scalar W (flag S.U)) =
      S.stretch.move (S.critical.trim S.U) W ≫ S.critical.incl W S.U := by
  rw [scalar_flag, ← Pane.transport_one hW S.stretch_trim]
  exact (Pane.transport_incl (S := S.stretch) hW _ (fun _ _ => trivial) (.one S.stretch_trim)).symm

/-- Wire with prescribed read at the focus, on a critical slot. -/
def prescribe (hW : Rect.Binary 0 W) : (Pane.band v s t).obj W ⟶ W.obj S.P :=
  Pane.crop v W s t s (t+S.F) ≫
    S.stretch.transport S.critical (scalar W (flag S.U)) ≫
    (Pane.readIso hW (S.source_matches v S.early t) S.width_eq).inv

lemma prescribe_read :
    S.prescribe hW ≫ S.critical.read W S.P =
      Pane.crop v W s t s (t+S.F) ≫
        S.stretch.transport S.critical (scalar W (flag S.U)) := by
  rw [prescribe, Category.assoc, Category.assoc,
    ← Pane.readIso_hom hW (S.source_matches v S.early t) S.width_eq, Iso.inv_hom_id, Category.comp_id]

/-- From input to output by local field. -/
def play (hW : Rect.Binary 0 W) (r z : ℝ) (a : Tone W w) :
    (Pane.band v s t).obj W ⟶ (Pane.band w r z).obj W :=
  S.prescribe hW ≫ (S.source w r z).read W S.P ≫
    (S.source w r z).transport (Pane.band w r z) a


variable (hf : S.Funds w r k)
include hf

lemma play_shorten {a : Tone W w} (ha : Paid k a) {z z' : ℝ} (h : z ≤ z') :
    S.play hW r z' a ≫ (Pane.band w r z').move (Pane.band w r z) W =
      S.play hW r z a := by
  rw [play, Category.assoc, Category.assoc, play,
    Pane.transport_move hW (ha.allows (S.move hf z')) (Pane.canMove_band w le_rfl h),
    ← Pane.move_transport hW (S.source_shorten w r h) (ha.allows (S.move hf z)),
    Pane.read_move_assoc hW (S.source_shorten w r h) (S.below w r z')]

variable (z : ℝ) {a b : Tone W w}

lemma play_sat (f : Sat W W k) {p : Pole} (hle : S.P + k ≤ p)
    (hp : (Pane.band w r z).Fits p) :
    S.play hW r z (fixed w f.motion) =
      S.prescribe hW ≫ f.app S.P p hle ≫ (Pane.band w r z).read W p := by
  unfold play
  change _ ≫ _ ≫ (S.source w r z).transport _ (LocallyConstant.const _ _) = _
  rw [Pane.transport_const hW (S.move hf z),
    f.read_onPane hW hW (S.move hf z) (S.below w r z) hle hp]


lemma play_sub (ha : Paid k a) (hb : Paid k b) :
    S.play hW r z (a-b) = S.play hW r z a - S.play hW r z b := by
  unfold play
  rw [Pane.transport_sub hW (ha.allows (S.move hf z)) (hb.allows (S.move hf z)),
    Preadditive.comp_sub, Preadditive.comp_sub]

lemma play_sum {ι : Type*} [Fintype ι] {f : ι → Tone W w} (h : ∀ i, Paid k (f i)) :
    S.play hW r z (∑ i, f i) = ∑ i, S.play hW r z (f i) := by
  unfold play
  rw [Pane.transport_sum hW (S.move hf z).sub (fun i _ => (h i).allows (S.move hf z)),
    Preadditive.comp_sum, Preadditive.comp_sum]

lemma play_zsmul (ha : Paid k a) (n : ℤ) :
    S.play hW r z (n • a) = n • S.play hW r z a := by
  unfold play
  rw [Pane.transport_zsmul hW (ha.allows (S.move hf z)), Preadditive.comp_zsmul,
    Preadditive.comp_zsmul]

lemma play_nsmul (ha : Paid k a) (n : ℕ) :
    S.play hW r z (n • a) = n • S.play hW r z a := by
  simpa using S.play_zsmul hW hf z ha n

lemma play_mask (ha : Paid k a) (U : Zone w) :
    S.play hW r z a ≫ (Pane.band w r z).mask W U =
      S.play hW r z (scalar W (flag U) * a) := by
  rw [play, ← emit_flag hW, Category.assoc, Category.assoc,
    transport_emit hW (ha.allows (S.move hf z))]
  rfl

omit hf


section Focus

variable (hfoc : S.Funds v S.early k) {x : Tone W v}
include hfoc

-- The prescribed read includes the flag, so we can insert it again.
lemma play_focus_formula (hx : Paid k x) :
    S.play hW S.early t x =
      Pane.crop v W s t s (t+S.F) ≫
        S.stretch.transport S.wide (scalar W (flag S.U) * x) := by
  rw [play, ← Category.assoc, prescribe_read, Category.assoc,
    Pane.transport_transport hW S.allows (hx.allows (S.move hfoc t)),
    scalar_central]

lemma play_focus_weight (hx : Paid k x) :
    S.play hW S.early t (scalar W (flag S.U) * x) = S.play hW S.early t x := by
  rw [S.play_focus_formula hW hfoc (hx.weight _), S.play_focus_formula hW hfoc hx,
    ← mul_assoc, ← map_mul, flag_sq]

lemma play_focus_zero (hx : Paid k x)
    (h : Silent S.duration k (scalar W (flag S.U) * x)) :
    S.play hW S.early t x = 0 := by
  rw [← S.play_focus_weight hW hfoc hx, play,
    h.eq_zero hW (S.move hfoc t) (fun y => (S.critical_depth y).le),
    comp_zero, comp_zero]

omit hfoc in
include hW in
lemma crop_cases :
    Pane.crop v W s t s (t+S.F) ≫ S.stretch.move (Pane.band v s t) W = 𝟙 _ := by
  rw [← Pane.crop_move v hW le_rfl,
    Pane.crop_comp v hW (Set.inter_subset_left.trans
      (Set.Ico_subset_Ico le_rfl (le_add_of_nonneg_right S.nonneg))),
    Pane.crop_id v hW]


/-- Reading at focus is prescribed if the tone acts locally as the
desired integer, through this duration. -/
lemma play_focus (hk : 0 ≤ k) (hx : Paid k x) (f : Local v ℤ)
    (h : Silent S.duration k (scalar W (flag S.U) * (x - scalar W f))) :
    S.play hW S.early t x =
      emit hW (Pane.band v s t) (flag S.U * f) ≫ (Pane.band v s t).move S.wide W := by
  have hy := (Paid.scalar (W := W) f).mono hk
  have h₁ := S.play_focus_zero hW hfoc (hx.sub hy) h
  rw [S.play_sub hW hfoc t hx hy, sub_eq_zero] at h₁
  have h₂ : S.stretch.CanMove 0 (Pane.band v s t) :=
    Pane.canMove_band _ le_rfl (le_add_of_nonneg_right S.nonneg)
  have h₃ : (Pane.band v s t).CanMove 0 S.wide :=
    Pane.canMove_band _ S.early_le le_rfl
  rw [h₁, S.play_focus_formula hW hfoc hy, ← map_mul, emit_move hW h₃,
    ← Pane.move_transport hW h₂ ((Paid.scalar (flag S.U * f)).allows h₃),
    ← Category.assoc, S.crop_cases hW, Category.id_comp]

end Focus

end Seat


namespace Seat

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] {L : Plot R} {ι : Type} {B : Budget ι}
  {v w : ι → Place ℚ} {s t r z : ι → ℝ}
  {rings : ι → Subring R} {W : ∀ i, Pole ⥤ RawOver (rings i)}
  (hW : Tidy L B W)
  (S : ∀ i, Seat (v i) (s i) (t i))
  (hd : ScaledModerate B.v B.T (fun i => (S i).duration))

include hd

lemma ok_P : WidthOK B (fun i => (S i).P) :=
  WidthOK.of_bound hd (fun i => (S i).width.le)

lemma good_prescribe :
    L.GoodOver B (fun i => (S i).prescribe (hW.binary i)) := by
  have hp := ok_P S hd
  have hc : WidthOK B (fun i => (S i).critical.τ) := by
    refine hp.of_mass_le (fun i => ?_)
    simp only [Pole.mass_eq_width, Pane.width_τ]
    exact (S i).width_eq.ge
  have hs : WidthOK B (fun i => (Pane.band (v i) (s i) (t i + (S i).F)).τ) := by
    refine WidthOK.of_bound hd (fun i => ?_)
    rw [Pole.mass_eq_width, Pane.width_τ, Pane.width_band_depth,
      posPart_eq_self.mpr (sub_nonneg.mpr ((S i).le.trans (le_add_of_nonneg_right (S i).nonneg)))]
    unfold duration early
    exact le_of_eq (by abel)
  have hb := hs.band_shorter (fun i =>
    Set.Ico_subset_Ico le_rfl (le_add_of_nonneg_right (S i).nonneg))

  have hflag : L.GoodOver B (fun i => (S i).stretch.transport (S i).critical
      (scalar (W i) (flag (S i).U))) := by
    refine ((hW.pane_move hs (hc.trim (fun i => (S i).U))
        (fun i => (S i).stretch_trim)).comp (hW.pane_incl hc)).congr ?_
    exact fun i => ((S i).flag_move (hW.binary i)).symm
  exact (hW.crop hb hs).comp (hflag.comp (hW.pane_readIso_inv hp
    (fun i => (S i).source_matches _ _ _) (fun i => (S i).width_eq)))

lemma good_play
    (hout : WidthOK B (fun i => (Pane.band (w i) (r i) (z i)).τ))
    {x : ∀ i, Tone (W i) (w i)}
    (h : L.GoodOver B (fun i => ((S i).source (w i) (r i) (z i)).transport
      (Pane.band (w i) (r i) (z i)) (x i))) :
    L.GoodOver B (fun i => (S i).play (hW.binary i) (r i) (z i) (x i)) := by
  have hin : WidthOK B (fun i => ((S i).source (w i) (r i) (z i)).τ) :=
    hout.of_mass_le (fun i => by simp only
      [Pole.mass_eq_width, Pane.width_τ, source_depth, le_refl])
  exact (good_prescribe hW S hd).comp
    ((hW.pane_read (ok_P S hd) hin (fun i => ((S i).below _ _ _).fits)).comp h)

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
