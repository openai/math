module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch
public import OAI.NumberTheory.BirchSwinnertonDyer.NonemptyInterval.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Unit


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type} {b : Budget I}
  {A : Type*} [Ring A] {L : Plot A}

/-- Retracting X through n copies of Y. -/
structure Factor (X Y : C) (n : ℕ) where
  out : Fin n → (X ⟶ Y)
  inn : Fin n → (Y ⟶ X)
  total : ∑ i, out i ≫ inn i = 𝟙 X

namespace Factor

variable {X Y X' Y' : C} {n : ℕ}

private def src (F : Factor X Y n) (e : X' ≅ X) : Factor X' Y n where
  out i := e.hom ≫ F.out i
  inn i := F.inn i ≫ e.inv
  total := by
    simp_rw [Category.assoc, ← Category.assoc (F.out _),
      ← Preadditive.comp_sum, ← Preadditive.sum_comp]
    rw [F.total, Category.id_comp, Iso.hom_inv_id]

private def tgt (F : Factor X Y n) (e : Y' ≅ Y) : Factor X Y' n where
  out i := F.out i ≫ e.inv
  inn i := e.hom ≫ F.inn i
  total := by simp_rw [Category.assoc, Iso.inv_hom_id_assoc]; exact F.total

end Factor

/-! ## Crop systems on nonempty intervals -/

abbrev Time := NonemptyInterval ℝ

abbrev ban (X : CropSystem C) (T : Time) :=
  X.piece T.fst T.snd

abbrev cut (X : CropSystem C) (T U : Time) : ban X T ⟶ ban X U :=
  X.crop T.fst T.snd U.fst U.snd

@[reassoc]
lemma cut_id (X : CropSystem C) {T U : Time} (h : T ≤ U) :
    cut X T U ≫ cut X U T = 𝟙 _ :=
  X.crop_comp_id (Set.Ico_subset_Ico h.1 h.2)

lemma cut_cells (X : CropSystem C) (T : Time) {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, cut X T (T.cell i) ≫ cut X (T.cell i) T = 𝟙 _ := by
  refine (T.sum_cells hn (fun t => cut X T t ≫ cut X t T) ?_).trans (cut_id X le_rfl)
  rintro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,k⟩ ⟨⟨e,f⟩,_⟩ - - (rfl : b = c)
    (rfl : a = e) (rfl : d = f)
  exact X.crop_comp_cut h k

lemma good_label {S : I → Subring A} {X Y : ∀ i, RawOver (S i)}
    (l : ∀ i, Proj.Relabel (X i) (Y i)) (hy : L.GoodOver b (fun i => 𝟙 (Y i))) :
    L.GoodOver b (fun i => (l i).iso.hom) ∧ L.GoodOver b (fun i => (l i).iso.inv) := by
  have hx : b.Fits (fun i => (X i).raw.shape) :=
    hy.src.of_le fun i => le_of_eq (Fintype.card_congr ((l i).e ()))
  constructor
  · apply Plot.Good.test hy.src hx
    intro J k u v
    exact Plot.Good.entry_reindex hy k .rfl u (fun j => (l (k j)).e () (v j))
  · apply Plot.Good.test hx hy.src
    intro J k u v
    refine (Plot.Good.entry_reindex hy k .rfl (fun j => (l (k j)).e () (u j)) v).congr ?_
    intro j
    let i := k j
    change (Y i).e () ((l i).e () (u j)) (v j) =
      (X i).e () (u j) (((l i).e ()).symm (v j))
    rw [← (l i).natural, Equiv.apply_symm_apply]

variable (R : Realization) [R.World]

abbrev clockX (x : ℝ) : CropSystem (RawOver (R.palette {realAxis x})) :=
  { Pane.bands (.infinite ()) (R.binary_sWire (realAxis x)) with
    piece := R.arch x
    crop := Pane.crop _ _ }

abbrev one (x : ℝ) : RawOver (R.palette {realAxis x}) := Proj.one _

abbrev Speed (b : Budget I) (T : I → Time) :=
  ScaledModerate b.v b.T (fun i => (T i).length)

lemma Speed.cell {T : I → Time} {n : I → ℕ} (h : Speed b T)
    (k : ∀ i, Fin (n i)) : Speed b (fun i => (T i).cell (k i)) :=
  ScaledModerate.of_le' h fun i => by
    rw [abs_of_nonneg (NonemptyInterval.length_nonneg _)]
    exact sub_le_sub ((T i).cell_le (k i)).2 ((T i).cell_le (k i)).1

private abbrev τ (T : Time) := (Pane.band (.infinite ()) T.fst T.snd).τ

private lemma width_τ (T : Time) : (τ T).width = T.length := by
  simp [τ, NonemptyInterval.length, posPart_eq_self.mpr (sub_nonneg.mpr T.fst_le_snd)]

private lemma Speed.ok {T : I → Time} (h : Speed b T) :
    WidthOK b (fun i => τ (T i)) :=
  WidthOK.band_iff.mpr (ScaledModerate.congr h fun i =>
    (posPart_eq_self.mpr (T i).length_nonneg).symm)

lemma good_ban (x : I → ℝ) {T : I → Time} (h : Speed b T) :
    R.plot.GoodOver b (fun i => 𝟙 (ban (clockX R (x i)) (T i))) :=
  (R.tidy_sWire b _).id h.ok

lemma good_cut (x : I → ℝ) {T U : I → Time} (h : Speed b T) (k : Speed b U) :
    R.plot.GoodOver b (fun i => cut (clockX R (x i)) (T i) (U i)) :=
  (R.tidy_sWire b _).crop h.ok k.ok

/-! ## Unit -/

private abbrev ref : Time := ⟨(-R.b,0), neg_nonpos.mpr R.b_pos.le⟩

omit [R.World] in
private lemma length_ref : (ref R).length = R.b := by simp [NonemptyInterval.length]

omit [R.World] in
private lemma speed_ref : Speed b (fun _ => ref R) := ScaledModerate.const ..

private def label (x : ℝ) :
    Proj.Relabel (one R x) (ban (clockX R x) (ref R)) := by
  have href : τ (ref R) = R.ref := by
    rw [τ, Pane.band_τ, max_eq_right (ref R).fst_le_snd]
    simp
    rfl
  let l : Proj.Relabel (one R x).raw (ban (clockX R x) (ref R)).raw := by
    change Proj.Relabel (Raw.unit R.A) (R.rectW.obj (Box.single (realAxis x) (τ (ref R))))
    rw [href, Box.single_ref]
    exact R.rep.unitLabel
  exact ⟨l.e, l.natural⟩

private lemma good_ref (x : I → ℝ) :
    R.plot.GoodOver b (fun i => (label R (x i)).iso.hom) ∧
    R.plot.GoodOver b (fun i => (label R (x i)).iso.inv) :=
  good_label _ (good_ban R x (speed_ref R))

/-! ## Shifting intervals of equal length -/

private lemma depth_exists (T U : Time) :
    ∃ d : Pole, 0 ≤ d ∧ d.width = U.length ∧
      (τ T - τ U)⁺ ⊓ d = 0 ∧ (τ U - τ T)⁺ ⊓ d = 0 := by
  obtain ⟨d,h,w⟩ := Box.Fresh.get
    (f := (τ T - τ U)⁺ ⊔ (τ U - τ T)⁺)
    ((posPart_nonneg _).trans le_sup_left) U.length_nonneg
  have hd : 0 ≤ d := h.ge.trans inf_le_right
  refine ⟨d, hd, w, le_antisymm ?_ (le_inf (posPart_nonneg _) hd),
    le_antisymm ?_ (le_inf (posPart_nonneg _) hd)⟩
  · exact (inf_le_inf le_sup_left le_rfl).trans h.le
  · exact (inf_le_inf le_sup_right le_rfl).trans h.le

private def lens (T U : Time) : Lens Pole where
  top := τ U
  depth := (depth_exists T U).choose
  nonneg := (depth_exists T U).choose_spec.1
  mass_top := (width_τ U).trans (depth_exists T U).choose_spec.2.1.symm

private lemma lens_matches (T U : Time) : (lens T U).Matches (τ T) :=
  ⟨(depth_exists T U).choose_spec.2.2.1, (depth_exists T U).choose_spec.2.2.2⟩

private lemma lens_width {T U : Time} (h : T.length = U.length) :
    (τ T).width = (lens T U).depth.width := by
  rw [width_τ,h]
  exact (depth_exists T U).choose_spec.2.1.symm

private def slide (x : ℝ) {T U : Time} (h : T.length = U.length) :
    ban (clockX R x) T ≅ ban (clockX R x) U :=
  Lens.readIso (R.binary_sWire (realAxis x)) (lens_matches T U) (lens_width h)

private lemma good_slide (x : I → ℝ) {T U : I → Time} (ht : Speed b T) (hu : Speed b U)
    (h : ∀ i, (T i).length = (U i).length) :
    R.plot.GoodOver b (fun i => (slide R (x i) (h i)).hom) ∧
    R.plot.GoodOver b (fun i => (slide R (x i) (h i)).inv) :=
  let tidy := R.tidy_sWire b (fun i => realAxis (x i))
  ⟨tidy.read (A := fun i => lens (T i) (U i)) ht.ok hu.ok (fun _ => (lens_matches ..).fits),
    tidy.readIso_inv ht.ok (fun _ => lens_matches ..) (fun i => lens_width (h i))⟩

/-! ## Arbitrary intervals -/

private def padded (T U : Time) : Time :=
  ⟨(T.fst,T.fst + U.length), le_add_of_nonneg_right U.length_nonneg⟩

private lemma length_padded (T U : Time) : (padded T U).length = U.length :=
  add_sub_cancel_left ..

private lemma le_padded {T U : Time} (h : T.length ≤ U.length) : T ≤ padded T U :=
  ⟨le_rfl, sub_le_iff_le_add'.mp h⟩

private structure Enough (T U : Time) (n : ℕ) : Prop where
  pos : 0 < n
  short (i : Fin n) : (T.cell i).length ≤ U.length

private lemma enough_ceil {T U : Time} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (ht : T.length = a) (hu : U.length = c) : Enough T U ⌈a/c⌉₊ := by
  have hn := Nat.ceil_pos.mpr (div_pos ha hc)
  refine ⟨hn, fun i => ?_⟩
  rw [NonemptyInterval.length_cell, ht, hu, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact (div_le_iff₀ hc).mp (Nat.le_ceil _)

private def factorTime (x : ℝ) {T U : Time} {n} (h : Enough T U n) :
    Factor (ban (clockX R x) T) (ban (clockX R x) U) n :=
  let C := cut (clockX R x)
  let e S := slide R x (length_padded S U)
  { out i := C T (T.cell i) ≫ C _ _ ≫ (e (T.cell i)).hom
    inn i := (e (T.cell i)).inv ≫ C _ (T.cell i) ≫ C _ T
    total := by
      refine Eq.trans ?_ (cut_cells _ T h.pos)
      apply Finset.sum_congr rfl
      intro i _
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [cut_id_assoc _ (le_padded (h.short i))] }

private lemma good_factorTime (x : I → ℝ) {T U : I → Time} (ht : Speed b T)
    (hu : Speed b U) {n : I → ℕ} (h : ∀ i, Enough (T i) (U i) (n i)) (k : ∀ i, Fin (n i)) :
    R.plot.GoodOver b (fun i => (factorTime R (x i) (h i)).out (k i)) ∧
    R.plot.GoodOver b (fun i => (factorTime R (x i) (h i)).inn (k i)) := by
  have hc := ht.cell k
  have hp : Speed b (fun i => padded ((T i).cell (k i)) (U i)) :=
    ScaledModerate.congr hu fun _ => (length_padded ..).symm
  have hg := good_slide R x hp hu (fun _ => length_padded ..)
  exact ⟨(good_cut R x ht hc).comp ((good_cut R x hc hp).comp hg.1),
    hg.2.comp ((good_cut R x hp hc).comp (good_cut R x hc ht))⟩

/-! ## Two retracts -/

private def xTime (p : ℝ) {h : ℝ} (hh : 0 < h) : Time :=
  ⟨(p,p+h), le_add_of_nonneg_right hh.le⟩

private def yTime {a : ℝ} (ha : 0 < a) : Time :=
  ⟨(0,a),ha.le⟩

private lemma length_xTime (p : ℝ) {h : ℝ} (hh : 0 < h) : (xTime p hh).length = h :=
  add_sub_cancel_left ..

private lemma length_yTime {a : ℝ} (ha : 0 < a) : (yTime ha).length = a := sub_zero _

omit [R.World] in
private lemma enough_x (p : ℝ) {h : ℝ} (hh : 0 < h) :
    Enough (xTime p hh) (ref R) ⌈h/R.b⌉₊ :=
  enough_ceil hh R.b_pos (length_xTime ..) (length_ref ..)

omit [R.World] in
private lemma enough_y {a : ℝ} (ha : 0 < a) :
    Enough (ref R) (yTime ha) ⌈R.b/a⌉₊ :=
  enough_ceil R.b_pos ha (length_ref ..) (length_yTime ..)

/-- Arch interval splits through copies of the unit. -/
def factorArch (x p : ℝ) {h : ℝ} (hh : 0 < h) :
    Factor (R.arch x p (p+h)) (one R x) ⌈h/R.b⌉₊ :=
  (factorTime R x (enough_x R p hh)).tgt (label R x).iso

/-- Unit splits through copies of the arch interval. -/
def factorOne (y : ℝ) {a : ℝ} (ha : 0 < a) :
    Factor (one R y) (R.arch y 0 a) ⌈R.b/a⌉₊ :=
  (factorTime R y (enough_y R ha)).src (label R y).iso

lemma good_factorArch (x p : I → ℝ) {h : I → ℝ} (hh : ∀ i, 0 < h i)
    (hm : ScaledModerate b.v b.T h) (k : ∀ i, Fin ⌈h i/R.b⌉₊) :
    R.plot.GoodOver b (fun i => (factorArch R (x i) (p i) (hh i)).out (k i)) ∧
    R.plot.GoodOver b (fun i => (factorArch R (x i) (p i) (hh i)).inn (k i)) := by
  have ht : Speed b (fun i => xTime (p i) (hh i)) :=
    hm.congr fun _ => (length_xTime ..).symm
  have g := good_factorTime R x ht (speed_ref R) (fun i => enough_x R _ (hh i)) k
  exact ⟨g.1.comp (good_ref R x).2, (good_ref R x).1.comp g.2⟩

lemma good_factorOne (y : I → ℝ) {a : I → ℝ} (ha : ∀ i, 0 < a i)
    (hm : ScaledModerate b.v b.T a) (k : ∀ i, Fin ⌈R.b/a i⌉₊) :
    R.plot.GoodOver b (fun i => (factorOne R (y i) (ha i)).out (k i)) ∧
    R.plot.GoodOver b (fun i => (factorOne R (y i) (ha i)).inn (k i)) := by
  have ht : Speed b (fun i => yTime (ha i)) :=
    hm.congr fun _ => (length_yTime ..).symm
  have g := good_factorTime R y (speed_ref R) ht (fun i => enough_y R (ha i)) k
  exact ⟨(good_ref R y).1.comp g.1, g.2.comp (good_ref R y).2⟩

end BSD.P3.Odd.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
