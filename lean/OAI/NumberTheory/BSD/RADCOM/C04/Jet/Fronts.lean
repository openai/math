module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Thumb
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Visual
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint

/-!
# Generic unary independence
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First Set Tape OAI.NumberTheory.HeckeWeil.AR Filter Topology

section

variable {L : Type*} [RankLat L] {κ : Type} [Fintype κ]

/-- Passing unary independence to the endpoint by linearity of lengths. -/
lemma independent_endpoint {a : ℝ} (ha : 0 < a) (f : κ → ℝ → L) (c : ℝ)
    (mono : ∀ j, Monotone (f j))
    (length : ∀ j t, t ∈ Icc 0 a → len (f j t) = c * t)
    (ind : ∀ d : κ → ℝ, 0 ≤ d → ∑ j, d j < a → iSupIndep (fun j => f j (d j)))
    (d : κ → ℝ) (hd : 0 ≤ d) (hs : ∑ j, d j ≤ a) :
    iSupIndep (fun j => f j (d j)) := by
  apply iSupIndep_of_len_le
  have hd' (j) := (Page.entry_le_sum hd j).trans hs
  let F := fun r => ∑ j, c * (r * d j)
  have he : ∑ j, len (f j (d j)) = F 1 := by simp [length _ _ ⟨hd _, hd' _⟩, F]
  rw [he]
  have ht : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
    (show Continuous F by unfold F; fun_prop).continuousWithinAt
  apply le_of_tendsto ht

  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have nn (j) : 0 ≤ r * d j := mul_nonneg hr.1.le (hd _)
  have lt : ∑ j, r * d j < a := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs hr.1.le).trans_lt (mul_lt_of_lt_one_left ha hr.2)
  have le (j) : r * d j ≤ d j := mul_le_of_le_one_left (hd _) hr.2.le
  apply le_trans _ (len_mono (iSup_mono fun j => mono j (le j)))
  rw [(ind (fun j => r * d j) nn lt).len_iSup]
  exact le_of_eq (Finset.sum_congr rfl fun j _ =>
    (length _ _ ⟨nn _, (le _).trans (hd' _)⟩).symm)

/-- Independent pieces, independent within each piece. -/
lemma independent_assemble {ι : Type*} [Fintype ι] {u : ι → L}
    (hu : iSupIndep u) (x : κ → ι → L)
    (hx : ∀ k i, x k i ≤ u i)
    (ind : ∀ i, iSupIndep (fun k => x k i)) :
    iSupIndep (fun k => ⨆ i, x k i) := by
  rw [iSupIndep_iff_len, iSup_comm, hu.len_iSup_of_le (fun i => iSup_le fun k => hx k i)]
  simp_rw [(ind _).len_iSup, hu.len_iSup_of_le (hx _)]
  rw [Finset.sum_comm]

end

variable {T : First} [T.Valid] {w : ℝ} {B : Box}
variable {κ : Type} [Fintype κ]

lemma cyl_mono {d : Dim T.M} (hw : B.mass ≤ w) (g) {x y : Row d}
    (hx : x.Good T.K) (hy : y.Good T.K) (h : x ≤ y) :
    T.cyl w B g x ≤ T.cyl w B g y := by
  rw [← T.paint_const hw g hx, ← T.paint_const hw g hy]
  exact T.paint_mono le_rfl hw g hx.portrait hy.portrait (fun _ _ => .of_forall h)

lemma independent_cyl {d : Dim T.M} (hw : B.mass ≤ w) (g) (x : κ → Row d)
    (hx : ∀ j, (x j).Good T.K)
    (hr : Row.ratio (⨆ j, x j) = ∑ j, (x j).ratio) :
    iSupIndep (fun j => T.cyl w B g (x j)) := by
  have he : (⨆ j, T.cyl w B g (x j)) = T.cyl w B g (⨆ j, x j) := by
    simp_rw [← T.paint_const hw g (Row.good_iSup hx), ← T.paint_const hw g (hx _)]
    rw [← T.paint_iSup hw g (fun j => (hx j).portrait)]
    congr 1
    funext u; rw [iSup_apply]
  rw [iSupIndep_iff_len, he, T.len_cyl hw g (Row.good_iSup hx), hr, Finset.sum_mul]
  simp_rw [T.len_cyl hw g (hx _)]

namespace Page.Valid

open MeasureTheory
variable [JetRowThm] {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Page T E ι} (hp : p.Valid)

include hp

omit [T.Valid] [JetRowThm] in
lemma finger_mono (i P) : Monotone (p.finger i P) :=
  fun _ _ h => hp.rows_le _ fun _ _ hx => monotone_axisTest _ h hx

omit [T.Valid] [JetRowThm] in
lemma finger_ratio (i P) {d} (hd : d ∈ Icc 0 (p.span i)) :
    (p.finger i P d).ratio = p.dim.ratio * (d / p.span i) := by
  have hm := (axes_refresh (hp.pos i)).measure_preimage
    (nullMeasurable_axes (lower_fiber (lower_axisTest i d) 0) _)
  rw [finger, hp.rows_ratio _ (lower_axisTest i d), Measure.real, ← hm]
  rw [show (fun z => Function.update z.1 i z.2) ⁻¹' (Prod.mk 0 ⁻¹' axisTest i d)
    = univ ×ˢ Iic d by ext; simp [mem_axisTest]]
  rw [Measure.prod_prod, axes_univ hp.pos, one_mul, ← uniform_real_Iic (hp.pos i) hd]
  rfl

omit [T.Valid] in
lemma finger_good (i) {P} (hP : P ∈ E.rational T.K) (d) :
    (p.finger i P d).Good T.K :=
  hp.rows_good (fun _ => hP) _ _

lemma finger_cyl_mono (hw : B.mass ≤ w) (g i) {P} (hP : P ∈ E.rational T.K) :
    Monotone (fun d => T.cyl w B g (p.finger i P d)) :=
  fun _ _ hd => cyl_mono hw g (hp.finger_good i hP _) (hp.finger_good i hP _)
    (hp.finger_mono i P hd)

lemma finger_cyl_len (hw : B.mass ≤ w) (g i) {P} (hP : P ∈ E.rational T.K)
    {d} (hd : d ∈ Icc 0 (p.span i)) :
    len (T.cyl w B g (p.finger i P d)) = (p.dim.ratio / p.span i * B.mass) * d := by
  rw [T.len_cyl hw g (hp.finger_good i hP d), hp.finger_ratio i P hd]; ring

lemma front_eq (hw : B.mass ≤ w) (C i)
    {P : T.Color → E.Point KB} (hP : ∀ g, P g ∈ E.rational T.K) (d) :
    p.front w B C i P d = ⨆ g : C, T.cyl w B g (p.finger i (P g) d) := by
  unfold front event
  simp_rw [p.rows_axisTest]
  rw [iSup_subtype]
  exact iSup_congr fun g => iSup_congr fun _ =>
    T.paint_const hw g (hp.finger_good i (hP g) d)

variable [RowStackThm.{0}]

lemma independent_finger_cyl (hw : B.mass ≤ w) (g i)
    (P : κ → E.Point KB) (hP : ∀ j, P j ∈ E.rational T.K)
    (inj : Function.Injective P)
    (d : κ → ℝ) (hd : 0 ≤ d) (hs : ∑ j, d j ≤ p.span i) :
    iSupIndep (fun j => T.cyl w B g (p.finger i (P j) (d j))) :=
  independent_endpoint (hp.pos i) (fun j t => T.cyl w B g (p.finger i (P j) t)) _
    (fun j => hp.finger_cyl_mono hw g i (hP j))
    (fun j _ => hp.finger_cyl_len hw g i (hP j))
    (fun _ hd hs => independent_cyl hw g _
      (fun j => hp.finger_good i (hP j) _) (hp.ratio_fingers i P _ hd hs inj))
    d hd hs

lemma independent_front (hw : B.mass ≤ w) (C i)
    (P : κ → T.Color → E.Point KB) (hP : ∀ j g, P j g ∈ E.rational T.K)
    (inj : ∀ g ∈ C, Function.Injective (fun j => P j g))
    (d : κ → ℝ) (hd : 0 ≤ d) (hs : ∑ j, d j ≤ p.span i) :
    iSupIndep (fun j => p.front w B C i (P j) (d j)) := by
  classical
  simp_rw [hp.front_eq hw C i (hP _)]
  apply independent_assemble ((p.slot_indep hw).comp Subtype.val_injective)
  · exact fun j g => T.cyl_le hw g (hp.finger_good i (hP j g) _)
  · exact fun g => hp.independent_finger_cyl hw g i _ (fun j => hP j g)
      (inj g g.property) d hd hs

end Page.Valid

end OAI.NumberTheory.BSD.RADCOM.Jet
