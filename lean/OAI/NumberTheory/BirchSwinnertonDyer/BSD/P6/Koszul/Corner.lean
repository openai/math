module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spot

/-!
# Scaled corners of floor operators

We construct the finite-coordinate part of a draft comparison,
using the spot scale (a per-coordinate cost of order square-root of
depth, thus negligible versus precision). We identify the entries
of the resulting compression.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open _root_.CategoryTheory CategoryTheory Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol P3.Precision
open Limits Preadditive

variable {P : Probe} (W : Ban ℂ P) {X : RList}

structure Survey (full : Bool) (X : RList) extends Spot X where
  low : ∃ C > 0, ∀ n (j : sh (height full n)), |lvl (ι _ j)| ≤ C * (cutoff n).sqrt

variable {full : Bool}

@[instance_reducible] def Survey.unit : Survey full 1 where
  toSpot := Spot.unit
  low := ⟨1,one_pos,fun n _ => by
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]; positivity⟩

variable (s : Survey full X) (n : ℕ)

abbrev tiles (s : Survey full X) (n : ℕ) : Type := s.sh (height full n)
abbrev labels : tiles s n → Ban ℂ P := fun _ => W
abbrev corner := Ban.pi (labels W s n)

def pin : corner W s n ⟶ loft W X :=
  Ban.descPi fun j =>
    Real.exp (s.lvl (s.ι _ j)) • (X.seq W).tι (s.ι _ j)

def crop : loft W X ⟶ corner W s n :=
  Ban.liftPi fun j =>
    Real.exp (-s.lvl (s.ι _ j)) • (X.seq W).tπ (s.ι _ j)

theorem ι_pin (j : tiles s n) :
    Ban.ι (labels W s n) j ≫ pin W s n =
      Real.exp (s.lvl (s.ι _ j)) • (X.seq W).tι (s.ι _ j) :=
  Ban.ι_descPi ..

theorem crop_π (j : tiles s n) :
    crop W s n ≫ Ban.π _ j =
      Real.exp (-s.lvl (s.ι _ j)) • (X.seq W).tπ (s.ι _ j) :=
  Ban.liftPi_π ..

theorem pin_π (j : tiles s n) :
    pin W s n ≫ (X.seq W).tπ (s.ι _ j) =
      Real.exp (s.lvl (s.ι _ j)) • Ban.π (labels W s n) j := by
  apply Ban.pi_ext'
  intro k
  rw [← Category.assoc, ι_pin, Linear.smul_comp, Linear.comp_smul]
  by_cases h : k = j
  · subst k; rw [DSeq.tι_tπ, Ban.ι_π_self]
  · rw [DSeq.tι_tπ_ne _ ((s.inj _).ne h), Ban.ι_π_ne _ h, smul_zero, smul_zero]

theorem pin_π_far (x : X) (hx : height full n < X.d x) :
    pin W s n ≫ (X.seq W).tπ x = 0 := by
  apply Ban.pi_ext'
  intro j
  have h : s.ι _ j ≠ x := by
    rintro rfl
    exact hx.not_ge (s.d_le _ _)
  rw [← Category.assoc, ι_pin, Linear.smul_comp, DSeq.tι_tπ_ne _ h, smul_zero, comp_zero]

theorem pin_crop : pin W s n ≫ crop W s n = 𝟙 _ := by
  apply Ban.pi_ext
  intro j
  rw [Category.assoc, crop_π, Linear.comp_smul, pin_π, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, Category.id_comp]

variable [P.Saturated]

theorem lvl_bound :
    ∃ C > 0, ∀ n (j : tiles s n), |s.lvl (s.ι _ j)| ≤ C * (cutoff n).sqrt := by
  exact s.low

theorem crop_cost : ∃ C : ℝ, ∀ n, ocost (crop W s n) (C * (cutoff n).sqrt) = 0 := by
  obtain ⟨C, _, h⟩ := lvl_bound s
  refine ⟨C, fun n => Ban.ocost_liftPi_eq_zero.mpr fun j =>
    nonpos_iff_eq_zero.mp ((ocost_smul _ _ ?_).trans ((X.seq W).ocost_tπ _).le)⟩
  rw [Real.exp_zero, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (h n j))

theorem pin_cost : ∃ C : ℝ, ∀ n, ocost (pin W s n) (C * (cutoff n).sqrt) = 0 := by
  obtain ⟨C, _, h⟩ := lvl_bound s
  refine ⟨C, fun n => (Ban.ocost_bpi_eq_zero_iff ..).mpr ?_⟩
  intro x
  change ocost (pin W s n ≫ (X.seq W).tπ x) _ = 0
  rcases le_or_gt (X.d x) (height full n) with hx|hx
  · obtain ⟨j, rfl⟩ := (s.mem_range x).mpr hx
    rw [pin_π]
    exact nonpos_iff_eq_zero.mp ((ocost_smul _ _ (by simpa using (abs_le.mp (h n j)).2))
      |>.trans (Ban.ocost_π ..).le)
  · simp [pin_π_far _ _ _ _ hx]

theorem pin_screen (p : X → Bool) (hp : ∀ x, p x → height full n < X.d x) :
    pin W s n ≫ screen W p = 0 := by
  apply DSeq.tower_ext
  intro x
  rw [Category.assoc, screen_π, zero_comp]
  split
  · exact pin_π_far _ _ _ _ (hp x ‹_›)
  · rw [comp_zero]

theorem screen_crop (p : X → Bool) (hp : ∀ x, p x → height full n < X.d x) :
    screen W p ≫ crop W s n = 0 := by
  apply Ban.pi_ext
  intro j
  rw [Category.assoc, crop_π, zero_comp, Linear.comp_smul, screen_π, _root_.ite_eq_right, smul_zero]
  exact fun h => (hp _ h).not_ge (s.d_le _ _)

theorem total (G : Grid X) :
    (crop W s n ≫ pin W s n) + screen W (mid G (height full n)) + screen W (tail G (height full n)) = 𝟙 _ := by
  apply DSeq.tower_ext
  intro x
  rw [add_comp, add_comp, Category.assoc, screen_π, screen_π, Category.id_comp]
  rcases le_or_gt (X.d x) (height full n) with hx|hx
  · rw [_root_.ite_eq_right (fun h => (mid_deep G h).not_ge hx),
      _root_.ite_eq_right (fun h => (tail_deep G h).not_ge hx), add_zero, add_zero]
    obtain ⟨j, rfl⟩ := (s.mem_range x).mpr hx
    rw [pin_π, Linear.comp_smul, crop_π, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
  · rw [pin_π_far _ _ _ _ hx, comp_zero, zero_add]
    simp only [mid, tail, decide_eq_true_eq]
    rw [← G.max_eq] at hx
    split_ifs <;> first | omega | rw [add_zero] | rw [zero_add]

abbrev inkCorner := Entire.of (corner W s n)

def inCorner : inkCorner W s n ⟶ X.floor W :=
  Entire.const (Tame.of_ocost_zero ((pin_cost W s).choose_spec n))

def outCorner : X.floor W ⟶ inkCorner W s n :=
  Entire.const (Tame.of_ocost_zero ((crop_cost W s).choose_spec n))

theorem soft_inCorner : Soft (fun n => inCorner W s n) :=
  soft_cutoff (EWeight.const (ScaledWeight.of_ocost_zero (pin_cost W s).choose_spec))

theorem soft_outCorner : Soft (fun n => outCorner W s n) :=
  soft_cutoff (EWeight.const (ScaledWeight.of_ocost_zero (crop_cost W s).choose_spec))

private theorem const_zero {A B : Ban ℂ P} {f : A ⟶ B} (hf : Tame f) (h : f = 0) :
    Entire.const hf = 0 := by
  subst f; rw [Entire.const_zero]

private theorem const_id {A : Ban ℂ P} {f : A ⟶ A} (hf : Tame f) (h : f = 𝟙 _) :
    Entire.const hf = 𝟙 _ := by
  subst f; rfl

theorem in_out : inCorner W s n ≫ outCorner W s n = 𝟙 _ := by
  rw [inCorner, outCorner, ← Entire.const_comp]
  exact const_id _ (pin_crop ..)

theorem in_mid (G : Grid X) : inCorner W s n ≫ screenE W (mid G (height full n)) = 0 := by
  rw [inCorner, screenE, ← Entire.const_comp]
  exact const_zero _ (pin_screen _ _ _ _ (fun _ => mid_deep G))

theorem tail_out (G : Grid X) : screenE W (tail G (height full n)) ≫ outCorner W s n = 0 := by
  rw [screenE, outCorner, ← Entire.const_comp]
  exact const_zero _ (screen_crop _ _ _ _ (fun _ => tail_deep G))

theorem totalCorner (G : Grid X) :
    (outCorner W s n ≫ inCorner W s n) +
      screenE W (mid G (height full n)) + screenE W (tail G (height full n)) = 𝟙 _ := by
  rw [outCorner, inCorner, screenE, screenE,
    ← Entire.const_comp, ← Entire.const_add, ← Entire.const_add]
  exact const_id _ (total ..)

variable {W} {G : Grid X} {T : RM W X X} {h : RM W 1 X}

/-- Survey full corner compression for a grid-controlled detector. -/
def spotDraft (ht : G.Step T) (hh : G.Col h) (hr : h.Rapid) :
    Draft (X.floor W) (Entire.of W) (fun n => inkCorner W s n)
      T.operator (RList.column h) where
  i n := inCorner W s n
  p n := outCorner W s n
  m n := screenE W (mid G (height full n))
  l n := screenE W (tail G (height full n))
  soft_i := soft_inCorner W s
  soft_p := soft_outCorner W s
  soft_m := soft_screen ..
  soft_l := soft_screen ..
  ip := fun _ => in_out ..
  im := fun _ => in_mid ..
  lp := fun _ => tail_out ..
  total := fun _ => totalCorner ..
  shape := triangle full ht hh hr

def cornerT (T : RM W X X) : inkCorner W s n ⟶ inkCorner W s n :=
  inCorner W s n ≫ T.operator ≫ outCorner W s n

def cornerH (h : RM W 1 X) : Entire.of W ⟶ inkCorner W s n :=
  RList.column h ≫ outCorner W s n

/-- Entry rescaling from tower to corner coordinates. -/
def restore (sy : Survey full X) {Z : RList} (sx : Survey full Z) (n : ℕ)
    (i : tiles sy n) (j : tiles sx n) : ℝ :=
  Real.exp (sx.lvl (sx.ι _ j) - sy.lvl (sy.ι _ i))

private theorem get {Y : RList} {f : RM W Y X} (hf : f.Rapid)
    (i : X) (j : Y) :
    Formal.const ((Y.seq W).tι j) ≫ f.operator.series ≫ Formal.const ((X.seq W).tπ i)
      = f i j := by
  have e := hf.emits.get i j
  simp only [DSeq.rIn, DSeq.rProj, Pi.zero_apply, neg_zero, Real.exp_zero, one_smul] at e
  exact e

theorem cornerT_entry (ht : T.Rapid) (i j : tiles s n) :
    Formal.const (Ban.ι (labels W s n) j) ≫
      (cornerT s n T).series ≫ Formal.const (Ban.π (labels W s n) i) =
      restore s s n i j • (T (s.ι _ i) (s.ι _ j) : Series W W) := by
  change _ ≫ (Formal.const _ ≫ T.operator.series ≫ Formal.const _) ≫ _ = _
  rw [Category.assoc (Formal.const (pin ..)), Category.assoc T.operator.series,
    ← Formal.const_comp, crop_π,
    ← Category.assoc, ← Formal.const_comp, ι_pin]
  rw [Formal.const_smul, Formal.const_smul, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, get ht, smul_smul, ← Real.exp_add]
  rfl

theorem cornerH_entry (hh : h.Rapid) (i : tiles s n) :
    (cornerH s n h).series ≫ Formal.const (Ban.π (labels W s n) i) =
      restore s Survey.unit n i () • (h (s.ι _ i) () : Series W W) := by
  change ((Formal.const _ ≫ h.operator.series) ≫ Formal.const _) ≫ _ = _
  rw [Category.assoc, ← Formal.const_comp, crop_π, Category.assoc,
    Formal.const_smul, Linear.comp_smul, Linear.comp_smul, get hh]
  rw [restore, show Survey.unit.lvl _ = 0 from rfl, zero_sub]

/-! ### Building corrections by entries -/

section
variable {I : Type} {J : I → Type} [∀ n, Finite (J n)]
    {A : I → Ban ℂ P} {B : ∀ n, J n → Ban ℂ P} {u w : I → ℝ}

private theorem stack
    (hJ : Moderate u (fun n => Nat.card (J n)))
    (f : ∀ n j, Series (A n) (B n j))
    (hf : EWeight (fun x : Sigma J => u x.1) (fun x => w x.1)
      (fun x => f x.1 x.2)) :
    ∃ g : ∀ n, Series (A n) (Ban.pi (B n)), EWeight u w g ∧
      ∀ n j, g n ≫ Formal.const (Ban.π _ j) = f n j := by
  refine ⟨fun n k => Ban.liftPi (fun j => f n j k), fun c => ?_, fun n j => ?_⟩
  · refine Weight.of_pi (Y := fun x : I × ℕ => B x.1) ?_ ?_
    · exact (hJ.comp Prod.fst).mono ((Poly.refl _).of_le' fun x =>
        le_add_of_nonneg_right (ell_nonneg _))
    · exact ((hf c).reindex (fun x : Σ x : I × ℕ, J x.1 =>
        (⟨x.1.1,x.2⟩,x.1.2))).congr fun x =>
          (Ban.liftPi_π (fun j => f x.1.1 j x.1.2) x.2).symm
  · ext k : 1
    rw [Formal.comp_const_apply]
    exact Ban.liftPi_π ..

private theorem unstack
    (hJ : Moderate u (fun n => Nat.card (J n)))
    (f : ∀ n j, Series (B n j) (A n))
    (hf : EWeight (fun x : Sigma J => u x.1) (fun x => w x.1)
      (fun x => f x.1 x.2)) :
    ∃ g : ∀ n, Series (Ban.pi (B n)) (A n), EWeight u w g ∧
      ∀ n j, Formal.const (Ban.ι _ j) ≫ g n = f n j := by
  refine ⟨fun n k => Ban.descPi (fun j => f n j k), fun c => ?_, fun n j => ?_⟩
  · refine Weight.of_pi_source (Y := fun x : I × ℕ => B x.1) ?_ ?_
    · exact (hJ.comp Prod.fst).mono ((Poly.refl _).of_le' fun x =>
        le_add_of_nonneg_right (ell_nonneg _))
    · exact ((hf c).reindex (fun x : Σ x : I × ℕ, J x.1 =>
        (⟨x.1.1,x.2⟩,x.1.2))).congr fun x =>
          (Ban.ι_descPi (fun j => f x.1.1 j x.1.2) x.2).symm
  · ext k : 1
    rw [Formal.const_comp_apply]
    exact Ban.ι_descPi ..
end

theorem moderate_tiles :
    Moderate size (fun n => Nat.card (tiles s n)) := by
  simp only [tiles, Nat.card_eq_fintype_card]
  exact (s.moderate_card.comp (height full)).mono (moderate_height full).ell

open Filter

def flake {Y : RList} (sx : Survey full X) (sy : Survey full Y)
    (f : RM W X Y) (M : ∀ n, tiles sy n → tiles sx n → Series W W)
    (n : ℕ) (i : tiles sy n) (j : tiles sx n) : Series W W :=
  M n i j - restore sy sx n i j • (f (sy.ι _ i) (sx.ι _ j)).asHom

/-- Agreement with a corner entrywise, up to flecks. -/
def Fits {Y : RList} (sx : Survey full X) (sy : Survey full Y)
    (f : RM W X Y) (M : ∀ n, tiles sy n → tiles sx n → Series W W) : Prop :=
  ∃ w : ℕ → ℝ, (∀ᶠ n in atTop, w n ≤ -(n : ℝ)) ∧
    EWeight (fun x : Σ n, tiles sy n × tiles sx n => size x.1)
      (fun x => w x.1)
      (fun x => flake sx sy f M x.1 x.2.1 x.2.2)

/-- T entries. -/
def showsSquare (a : inkCorner W s n ⟶ inkCorner W s n)
    (M : tiles s n → tiles s n → Series W W) : Prop :=
  ∀ i j, Formal.const (Ban.ι (labels W s n) j) ≫
    a.series ≫ Formal.const (Ban.π (labels W s n) i) = M i j

/-- Column entries. -/
def showsColumn (a : Entire.of W ⟶ inkCorner W s n)
    (M : tiles s n → Unit → Series W W) : Prop :=
  ∀ i, a.series ≫ Formal.const (Ban.π (labels W s n) i) = M i ()

private theorem fleck_add {Y Z : ℕ → Entire (Ban ℂ P)}
    (a b : ∀ n, Y n ⟶ Z n) (ha : Fleck a) :
    Fleck (fun n => (a n + b n) - b n) := by
  simpa

private theorem adjust_column (hh : h.Rapid) {M} (hm : Fits Survey.unit s h M) :
    ∃ a : ∀ n, Entire.of W ⟶ inkCorner W s n,
      (∀ n, showsColumn s n (a n) (M n)) ∧ Fleck (fun n => a n - cornerH s n h) := by
  obtain ⟨w, hw, hw'⟩ := hm
  obtain ⟨g, hg, e⟩ := stack (B := labels W s) (A := fun _ => W)
    (w := w) (moderate_tiles s) (fun n i => flake Survey.unit s h M n i ())
    (hw'.reindex (fun x : Sigma (tiles s) => ⟨x.1,x.2,()⟩))
  let d (n : ℕ) : Entire.of W ⟶ inkCorner W s n := ⟨g n, hg.isEntire n⟩
  refine ⟨_, ?_, fleck_add d _ ⟨_, hg, hw⟩⟩
  intro n i
  change (g n + (cornerH s n h).series) ≫ _ = _
  rw [add_comp, cornerH_entry _ _ hh, e]
  exact sub_add_cancel ..

private theorem adjust_square (ht : T.Rapid) {M} (hm : Fits s s T M) :
    ∃ a : ∀ n, inkCorner W s n ⟶ inkCorner W s n,
      (∀ n, showsSquare s n (a n) (M n)) ∧ Fleck (fun n => a n - cornerT s n T) := by
  obtain ⟨w, hw, hw'⟩ := hm
  obtain ⟨row, hr, er⟩ := unstack (B := fun x : Sigma (tiles s) => labels W s x.1)
    (A := fun _ => W) (w := fun x => w x.1)
    ((moderate_tiles s).comp (fun x : Sigma (tiles s) => x.1))
    (fun x j => flake s s T M x.1 x.2 j)
    (hw'.reindex (fun x : Σ x : Sigma (tiles s), tiles s x.1 => ⟨x.1.1,x.1.2,x.2⟩))
  obtain ⟨g, hg, e⟩ := stack (B := labels W s) (A := corner W s)
    (w := w) (moderate_tiles s) (fun n i => row ⟨n,i⟩) hr
  let d (n : ℕ) : inkCorner W s n ⟶ inkCorner W s n := ⟨g n, hg.isEntire n⟩
  refine ⟨_, ?_, fleck_add d _ ⟨_, hg, hw⟩⟩
  intro n i j
  change _ ≫ (g n + (cornerT s n T).series) ≫ _ = _
  rw [add_comp, comp_add, cornerT_entry _ _ ht, e, er ⟨n,i⟩ j]
  exact sub_add_cancel ..

open P3.Germ

/-- Precision-compressed equations use just the fitted matrices. -/
theorem spot_solution (ht : G.Step T) (hh : G.Col h) (hr : h.Rapid)
    {m b} (hm : Fits s s T m) (hb : Fits Survey.unit s h b)
    (i : Index) (Q : Idx) :
    ∃ (c : ∀ n, inkCorner W s n ⟶ inkCorner W s n)
      (d : ∀ n, Entire.of W ⟶ inkCorner W s n),
    (∀ n, showsSquare s n (c n) (m n)) ∧ (∀ n, showsColumn s n (d n) (b n)) ∧
    ∃ C D, Ink i Q c C ∧ Ink i Q d D ∧
      solutions ((asJet i Q).map (𝟙 _ - T.operator))
        ((asJet i Q).map (RList.column h)) =
      solutions (𝟙 _ - C) D := by
  obtain ⟨c, ec, fc⟩ := adjust_square s ht.flat.rapid hm
  obtain ⟨d, ed, fd⟩ := adjust_column s hr hb
  exact ⟨c, d, ec, ed, Draft.solutions_eq i Q (spotDraft s ht hh hr) c d fc fd⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
