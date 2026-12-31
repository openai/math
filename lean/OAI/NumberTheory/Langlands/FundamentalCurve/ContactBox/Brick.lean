module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Grid
public import OAI.NumberTheory.Langlands.IndepPair

/-!
# Bricks (ordinary boxes of ages)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open MeasureTheory Set

@[ext] structure Shape (I : Type) where
  size : I → ℝ
  pos : ∀ i, 0 < size i

variable {I J K : Type}

namespace Shape

instance : CoeFun (Shape I) (fun _ => I → ℝ) := ⟨size⟩

def restrict (w : Shape I) (f : J → I) : Shape J := ⟨w ∘ f, fun _ => w.pos _⟩

@[simp] lemma restrict_apply (w : Shape I) (f : J → I) (j) : w.restrict f j = w (f j) := rfl

open Classical in
def set (w : Shape I) (i : I) (t : ℝ) (ht : 0 < t) : Shape I :=
  ⟨Function.update w.size i t, by intro j; rw [Function.update_apply]; split; exact ht; exact w.pos _⟩

@[simp] lemma set_self (w : Shape I) (i : I) (t ht) : w.set i t ht i = t := by
  classical simp [set]

lemma set_other (w : Shape I) (t ht) {i j : I} (h : j ≠ i) : w.set i t ht j = w j := by
  classical exact Function.update_of_ne h ..

/-- Split the axes into two groups. -/
structure Split (u : Shape I) (v : Shape J) (w : Shape K) (e : I ↪ K) (f : J ↪ K) : Prop where
  bij : Function.Bijective (Sum.elim e f)
  left (i) : w (e i) = u i
  right (j) : w (f j) = v j

/-- Slice of w of shape u. -/
structure Slice (u w : Shape I) where
  i : I
  a : ℝ
  b : ℝ
  nonneg : 0 ≤ a
  le : b ≤ w i
  width : b - a = u i
  other (j) : j ≠ i → u j = w j

namespace Slice
variable {u w : Shape I} (S : u.Slice w)

lemma lt : S.a < S.b := sub_pos.mp (S.width.symm ▸ u.pos S.i)

open Classical in
def shift : I → ℝ := Pi.single S.i S.a

@[simp] lemma shift_self : S.shift S.i = S.a := by simp [shift]
lemma shift_other {j} (h : j ≠ S.i) : S.shift j = 0 := by simp [shift, h]

def ofInterval (w : Shape I) (i : I) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ w i) (hab : a < b) :
    (w.set i (b-a) (by simpa)).Slice w :=
  ⟨i,a,b,ha,hb,(set_self ..).symm,fun _ h => set_other _ _ _ h⟩

end Slice

variable [Fintype I] (w : Shape I)

def vol := ∏ i, w i
def law := volume.restrict (Icc (-w.size) 0)

lemma vol_pos : 0 < w.vol := Finset.prod_pos fun _ _ => w.pos _

instance : IsFiniteMeasure w.law := by exact ⟨by rw [law,Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

lemma total : w.law.real univ = w.vol := by
  rw [Measure.real, law, Measure.restrict_apply_univ, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal (w.pos _).le, vol]

end Shape

/-- A brick before filling in the grid. -/
structure Frame {I : Type} [Fintype I] (w : Shape I) where
  L : Type
  [lattice : CompleteLattice L]
  [ranked : Ranked L]
  [ok : CutOK L]
  rk_top : rk (⊤ : L) = w.vol
  axis : I → ℝ → L
  mono (i : I) : Monotone (axis i)
  rk_axis (i : I) (t : ℝ) : rk (axis i t) = w.vol / w i * min (max t 0) (w i)

attribute [instance] Frame.lattice Frame.ranked Frame.ok

structure Brick {I : Type} [Fintype I] (w : Shape I) extends Frame w where
  cube : Grid (I → ℝ) L
  law : cube.law = w.law
  cut (i t) : cube.cut (ray i t) = axis i t

variable [Fintype I] [Fintype J] {w u : Shape I} {v : Shape J}

namespace Frame

variable (B : Frame w)

lemma axis_bot (i) {t} (ht : t ≤ 0) : B.axis i t = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_axis, max_eq_right ht, min_eq_left (w.pos i).le, mul_zero, rk_bot]

lemma axis_top (i) {t} (ht : w i ≤ t) : B.axis i t = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [rk_top, rk_axis, min_eq_right (ht.trans (le_max_left ..)),
    div_mul_cancel₀ _ (w.pos _).ne']

@[simp] lemma axis_zero (i) : B.axis i 0 = ⊥ := B.axis_bot _ le_rfl
@[simp] lemma axis_width (i) : B.axis i (w i) = ⊤ := B.axis_top _ le_rfl

/-- Compatibility on axes of a slice embedding. -/
structure Fits (C : Frame u) (S : u.Slice w) (f : LatticeHom C.L B.L) : Prop where
  gap_lift (x y) : gap (f x) (f y) = gap x y
  bot : f ⊥ = B.axis S.i S.a
  top : f ⊤ = B.axis S.i S.b
  axis (i t) : f (C.axis i t) = f ⊥ ⊔ (B.axis i (t + S.shift i) ⊓ f ⊤)

end Frame

attribute [local instance 10] Ranked.metricSpace

lemma continuous_gap_map {L M : Type*} [CompleteLattice L] [Ranked L] [CompleteLattice M]
    [Ranked M] {f : L → M} (c : ℝ) (h : ∀ x y, gap (f x) (f y) = c * gap x y) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have e (y) : dist (f y) (f x) = c * dist y x := by
    rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, h, h, mul_add]
  simp_rw [e]
  exact (mul_zero c) ▸ (tendsto_iff_dist_tendsto_zero.mp Filter.tendsto_id).const_mul c

namespace Brick

variable {B : Brick w} {C : Brick u} {S : u.Slice w} {f : LatticeHom C.L B.L}

lemma fits_cube (h : B.Fits C.toFrame S f) {s} (hs : UpperEvent s) :
    f (C.cube.cut {x | x - S.shift ∈ s}) =
      f ⊥ ⊔ (B.cube.cut s ⊓ f ⊤) := by
  let g (x) := x - S.shift
  have gm : Measurable g := (continuous_id.sub continuous_const).measurable
  have go : Monotone g := fun _ _ le => sub_le_sub_right le _
  have hb : f ⊥ = B.cube.cut (ray S.i S.a) := by rw [h.bot, cut]
  have ht : f ⊤ = B.cube.cut (ray S.i S.b) := by rw [h.top, cut]
  change f (C.cube.cut (g ⁻¹' s)) = _
  rw [← Grid.cut_map C.cube g gm go hs]
  refine lift_cut _ _ _ (continuous_gap_map 1 (by simpa using h.gap_lift)) (ray_upper ..)
    (ray_upper ..) hb ht ?_ hs
  intro i r
  have e : g ⁻¹' ray i r = ray i (r - S.shift i) := by
    ext x; simp [g,ray,sub_eq_add_neg,add_comm]
  rw [Grid.cut_map _ _ _ _ (ray_upper ..), e, cut, h.axis, sub_add_cancel, cut]

lemma map_cube (B : Brick w) (C : Brick v) (f : BoundedLatticeHom B.L C.L)
    (hc : Continuous f) (g : (J → ℝ) → I → ℝ) (gm : Measurable g) (go : Monotone g)
    (h : ∀ i t, f (B.axis i t) = C.cube.cut (g ⁻¹' ray i t)) {s} (hs : UpperEvent s) :
    f (B.cube.cut s) = C.cube.cut (g ⁻¹' s) := by
  rw [← Grid.cut_map C.cube g gm go hs]
  exact pad_cut _ _ _ hc (fun i r => by rw [cut,h,Grid.cut_map _ _ _ _ (ray_upper ..)]) hs

end Brick
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
