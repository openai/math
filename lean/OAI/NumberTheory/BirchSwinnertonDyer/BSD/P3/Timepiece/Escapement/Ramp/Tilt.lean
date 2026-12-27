module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Split

/-!
# Oblique flags and their areas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

namespace Quad

def bowl (u : ℝ) : ℝ := (max u 0) ^ 2 / 2

lemma bowl_nonpos {u : ℝ} (h : u ≤ 0) : bowl u = 0 := by simp [bowl, max_eq_right h]
lemma bowl_nonneg {u : ℝ} (h : 0 ≤ u) : bowl u = u ^ 2 / 2 := by rw [bowl, max_eq_left h]

/-- Area in R below the oblique line kx+y=t. -/
def area (R : Quad) (k t : ℝ) : ℝ :=
  (bowl (t - k * R.x.lo - R.y.lo) - bowl (t - k * R.x.lo - R.y.hi)
    - bowl (t - k * R.x.hi - R.y.lo) + bowl (t - k * R.x.hi - R.y.hi)) / k

lemma area_add {X A B : Seg} (Y : Seg) (c : X.Chop A B) (k t : ℝ) :
    (mk X Y).area k t = (mk A Y).area k t + (mk B Y).area k t := by
  simp only [area, c.pre.1, c.mid, c.suf.2, ← add_div]
  congr 1
  ring

/-- Height in Y below z. -/
def height (Y : Seg) (z : ℝ) : ℝ := max (z - Y.lo) 0 - max (z - Y.hi) 0

lemma continuous_height (Y : Seg) : Continuous (height Y) := by unfold height; fun_prop

lemma height_low {Y : Seg} {z : ℝ} (h : z ≤ Y.lo) : height Y z = 0 := by
  rw [height, max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr (h.trans Y.le)),
    sub_self]

lemma height_high {Y : Seg} {z : ℝ} (h : Y.hi ≤ z) : height Y z = Y.w := by
  rw [height, max_eq_left (sub_nonneg.mpr (Y.le.trans h)), max_eq_left (sub_nonneg.mpr h), Seg.w]
  ring

lemma height_mid {Y A : Seg} (p : A.Pre Y) : height Y A.hi = A.w := by
  rw [height, max_eq_right (sub_nonpos.mpr p.2), ← p.1, max_eq_left (sub_nonneg.mpr A.le), sub_zero]
  rfl

private lemma bowl_sec (x y : ℝ) :
    0 ≤ bowl y - bowl x - (max x 0) * (y - x) ∧
    bowl y - bowl x - (max x 0) * (y - x) ≤ (y - x) ^ 2 / 2 := by
  unfold bowl
  rcases le_total x 0 with a | a
  · rw [max_eq_right a]
    rcases le_total y 0 with b | b
    · rw [max_eq_right b]
      constructor <;> nlinarith
    · rw [max_eq_left b]
      constructor <;> nlinarith
  · rw [max_eq_left a]
    rcases le_total y 0 with b | b
    · rw [max_eq_right b]
      constructor <;> nlinarith
    · rw [max_eq_left b]
      constructor <;> nlinarith [sq_nonneg (y - x)]

private lemma upper (Y : Seg) (x y : ℝ) :
    (bowl (y - Y.lo) - bowl (y - Y.hi)) - (bowl (x - Y.lo) - bowl (x - Y.hi)) -
    height Y x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  unfold height
  linarith [(bowl_sec (x - Y.lo) (y - Y.lo)).2, (bowl_sec (x - Y.hi) (y - Y.hi)).1]

lemma lo_bound (R : Quad) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    R.x.w * height R.y (t - k * R.x.lo) - R.area k t ≤ (k / 2) * R.x.w ^ 2 := by
  have h := upper R.y (t - k * R.x.lo) (t - k * R.x.hi)
  rw [show t - k * R.x.hi - (t - k * R.x.lo) = -k * R.x.w by unfold Seg.w; ring] at h
  rw [area, sub_le_comm, le_div_iff₀ hk]
  linarith only [h]

lemma hi_bound (R : Quad) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    R.area k t - R.x.w * height R.y (t - k * R.x.hi) ≤ (k / 2) * R.x.w ^ 2 := by
  have h := upper R.y (t - k * R.x.hi) (t - k * R.x.lo)
  rw [show t - k * R.x.lo - (t - k * R.x.hi) = k * R.x.w by unfold Seg.w; ring] at h
  rw [area, sub_le_iff_le_add, div_le_iff₀ hk]
  linarith only [h]

lemma Pre.extend_suf {R S T : Quad} (h : S.Pre R) (k : T.Suf S) :
    ∃ U, U.Suf R ∧ T.Pre U := by
  have i := k.inside.trans h.inside
  exact ⟨⟨⟨T.x.lo, R.x.hi, T.x.le.trans i.1.2⟩, ⟨T.y.lo, R.y.hi, T.y.le.trans i.2.2⟩⟩,
    ⟨⟨i.1.1, rfl⟩, ⟨i.2.1, rfl⟩⟩, ⟨rfl, i.1.2⟩, ⟨rfl, i.2.2⟩⟩

lemma Suf.extend_pre {R S T : Quad} (h : S.Suf R) (k : T.Pre S) :
    ∃ U, U.Pre R ∧ T.Suf U := by
  have i := k.inside.trans h.inside
  exact ⟨⟨⟨R.x.lo, T.x.hi, i.1.1.trans T.x.le⟩, ⟨R.y.lo, T.y.hi, i.2.1.trans T.y.le⟩⟩,
    ⟨⟨rfl, i.1.2⟩, ⟨rfl, i.2.2⟩⟩, ⟨i.1.1, rfl⟩, ⟨i.2.1, rfl⟩⟩

end Quad

namespace WSys

open Subobject Quad
variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable [Length.Complete C]

/-- Tilted flag by strict upper corners. -/
def tilt (W : WSys C) (R : Quad) (k t : ℝ) : Subobject (W.obj R) :=
  ⨆ S, ⨆ h : Quad.Suf S R, ⨆ _ : t < k * S.x.lo + S.y.lo, imageSubobject (W.arr h.le)

/-- Opposite description by weak lower corners. -/
def wall (W : WSys C) (R : Quad) (k t : ℝ) : Subobject (W.obj R) :=
  ⨅ S, ⨅ h : Quad.Pre S R, ⨅ _ : k * S.x.hi + S.y.hi ≤ t, kernelSubobject (W.arr h.le)

lemma tilt_one (W : WSys C) (R : Quad) (t : ℝ) : W.tilt R 1 t = W.F R t := by
  simp only [tilt, one_mul, F]

variable {W : WSys C} {R S : Quad} {k t d : ℝ} {U : Subobject (W.obj R)}

lemma tilt_le (h : ∀ S, ∀ i : Quad.Suf S R,
    t < k * S.x.lo + S.y.lo → imageSubobject (W.arr i.le) ≤ U) :
    W.tilt R k t ≤ U := iSup_le fun S => iSup_le fun i => iSup_le (h S i)

lemma le_wall (h : ∀ S, ∀ i : Quad.Pre S R,
    k * S.x.hi + S.y.hi ≤ t → U ≤ kernelSubobject (W.arr i.le)) :
    U ≤ W.wall R k t := le_iInf fun S => le_iInf fun i => le_iInf (h S i)

lemma image_le_tilt (W : WSys C) (i : Quad.Suf S R) (h : t < k * S.x.lo + S.y.lo) :
    imageSubobject (W.arr i.le) ≤ W.tilt R k t :=
  le_iSup_of_le S (le_iSup_of_le i (le_iSup_of_le h le_rfl))

lemma wall_le_kernel (W : WSys C) (i : Quad.Pre S R) (h : k * S.x.hi + S.y.hi ≤ t) :
    W.wall R k t ≤ kernelSubobject (W.arr i.le) :=
  iInf_le_of_le S (iInf_le_of_le i (iInf_le_of_le h le_rfl))

lemma push_tilt_suf (W : WSys C) (i : Quad.Suf S R) (k t : ℝ) :
    (W.tilt S k t).push (W.arr i.le) ≤ W.tilt R k t := by
  rw [push_le_iff_le_pull]
  refine tilt_le fun T j h => ?_
  rw [← push_le_iff_le_pull, ← image_comp, W.arr_comp]
  exact W.image_le_tilt (j.trans i) h

lemma push_wall_pre (W : WSys C) (i : Quad.Pre S R) (k t : ℝ) :
    (W.wall R k t).push (W.arr i.le) ≤ W.wall S k t := by
  refine le_wall fun T j h => ?_
  rw [push_le_iff_le_pull, ← kernel_comp, W.arr_comp]
  exact W.wall_le_kernel (j.trans i) h

namespace Normal

lemma push_tilt_pre (e : W.Normal d R) (i : Quad.Pre S R) (k t : ℝ) :
    W.tilt S k t ≤ (W.tilt R k t).push (W.arr i.le) := by
  refine tilt_le fun T j h => ?_
  obtain ⟨A, p, q⟩ := i.extend_suf j
  rw [q.1.1, q.2.1] at h
  refine le_trans ?_ (push_mono _ (W.image_le_tilt p h))
  rw [← image_comp, W.arr_comp, ← W.arr_comp q.le j.le,
    image_comp, image_eq_top_iff.mpr (e.pre' p.inside q), push_top]

lemma pull_wall_suf (e : W.Normal d R) (i : Quad.Suf S R) (k t : ℝ) :
    (W.wall R k t).pull (W.arr i.le) ≤ W.wall S k t := by
  refine le_wall fun T j h => ?_
  obtain ⟨A, p, q⟩ := i.extend_pre j
  rw [q.1.2, q.2.2] at h
  refine (pull_mono _ (W.wall_le_kernel p h)).trans ?_
  rw [← kernel_comp, W.arr_comp, ← W.arr_comp j.le q.le, kernel_comp,
    kernel_eq_bot_iff.mpr (e.suf' p.inside q), pull_bot]

lemma corner_wall (e : W.Normal d R) (i : S.Suf R) (hk : 0 < k) (h : t ≤ k * S.x.lo + S.y.lo) :
    imageSubobject (W.arr i.le) ≤ W.wall R k t := by
  refine le_wall fun T j u => ?_
  rw [image_le_kernel_iff, W.arr_comp]
  rcases le_total T.x.hi S.x.lo with a | a
  · exact e.zero i.inside _ a
  · have b : T.y.hi ≤ S.y.lo := by linarith [mul_le_mul_of_nonneg_left a hk.le]
    exact e.swap.zero i.inside.swap (swap_le_swap (j.le.trans i.le)) b

lemma tilt_le_wall (e : W.Normal d R) (hk : 0 < k) (t : ℝ) :
    W.tilt R k t ≤ W.wall R k t :=
  tilt_le fun _ i h => e.corner_wall i hk h.le

/-- Crude lower estimate, by a bottom prefix. -/
lemma cost_wall_ge (e : W.Normal d R) (k t : ℝ) :
    d * (R.x.w * height R.y (t - k * R.x.hi)) ≤ cost (W.wall R k t) := by
  rcases le_total (t - k * R.x.hi) R.y.lo with a | a
  · rw [height_low a, mul_zero, mul_zero]
    exact cost_nonneg _
  rcases le_total R.y.hi (t - k * R.x.hi) with b | b
  · have i := Pre.refl R
    refine le_trans ?_ (cost_anti (W.wall_le_kernel i (by linarith)))
    have := e.pre i
    rw [height_high b, cost_kernel, e.length, mul_assoc]
  obtain ⟨A, _, c, v⟩ := Seg.chop_at a b
  have i : (Quad.mk R.x A).Pre R := preY _ c.pre
  have low : k * R.x.hi + A.hi ≤ t := by linarith
  refine le_trans ?_ (cost_anti (W.wall_le_kernel i low))
  have := e.pre i
  rw [← v, height_mid c.pre, cost_kernel, e.length' i.inside, mul_assoc]

private lemma cost_tilt_approx (e : W.Normal d R) {z : ℝ} (hz : t - k * R.x.lo < z) :
    cost (W.tilt R k t) ≤ d * (R.x.w * height R.y z) := by
  rcases le_total R.y.hi z with b | b
  · refine (cost_anti bot_le).trans ?_
    rw [cost_bot, e.length, height_high b, mul_assoc]
  rcases le_total z R.y.lo with a | a
  · refine (cost_anti (W.image_le_tilt (.refl R) (by linarith))).trans ?_
    rw [image_eq_top_iff.mpr (e.pre (.refl R)), cost_top, height_low a, mul_zero, mul_zero]
  obtain ⟨A, B, c, v⟩ := Seg.chop_at a b
  have i : (Quad.mk R.x B).Suf R := sufY _ c.suf
  have j : (Quad.mk R.x A).Pre R := preY _ c.pre
  have high : t < k * R.x.lo + B.lo := by rw [← c.mid, v]; linarith
  refine (cost_anti (W.image_le_tilt i high)).trans ?_
  have := e.pre j
  rw [e.chopY c, cost_kernel, e.length' j.inside, ← v, height_mid c.pre, mul_assoc]

open scoped Topology in
/-- Crude upper estimate, by a top suffix. -/
lemma cost_tilt_le (e : W.Normal d R) (k t : ℝ) :
    cost (W.tilt R k t) ≤ d * (R.x.w * height R.y (t - k * R.x.lo)) := by
  have lim := (continuous_height R.y).continuousAt (x := t - k * R.x.lo)
    |>.tendsto |>.const_mul R.x.w |>.const_mul d
  refine ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (t - k * R.x.lo)))) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact e.cost_tilt_approx hz

/-- Remove the second-order errors by subdivision. -/
lemma cost_wall_lower (e : W.Normal d R) (hk : 0 < k) (t : ℝ) :
    d * R.area k t ≤ cost (W.wall R k t) := by
  rw [← sub_nonpos]
  obtain ⟨X, Y⟩ := R
  refine Seg.nonpos_of_sq (X := X) (fun A =>
    d * (Quad.mk A Y).area k t - cost (W.wall ⟨A, Y⟩ k t)) (d * (k / 2)) ?_ ?_
  · intro A _ _ i c
    have E := e.mono (inX Y i)
    rw [area_add Y c, E.costX c]
    have p := cost_anti (W.push_wall_pre (preX Y c.pre) k t)
    have s := cost_anti (E.pull_wall_suf (sufX Y c.suf) k t)
    linarith only [p, s]
  · intro A i
    refine (sub_le_sub le_rfl ((e.mono (inX Y i)).cost_wall_ge k t)).trans ?_
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi_bound _ hk t) e.nonneg

lemma cost_tilt_upper (e : W.Normal d R) (hk : 0 < k) (t : ℝ) :
    cost (W.tilt R k t) ≤ d * R.area k t := by
  rw [← sub_nonpos]
  obtain ⟨X, Y⟩ := R
  refine Seg.nonpos_of_sq (X := X) (fun A =>
    cost (W.tilt ⟨A, Y⟩ k t) - d * (Quad.mk A Y).area k t) (d * (k / 2)) ?_ ?_
  · intro A _ _ i c
    have E := e.mono (inX Y i)
    rw [area_add Y c, E.costX c]
    have p := cost_anti (E.push_tilt_pre (preX Y c.pre) k t)
    have s := cost_anti (push_le_iff_le_pull.mp (W.push_tilt_suf (sufX Y c.suf) k t))
    linarith only [p, s]
  · intro A i
    refine (sub_le_sub ((e.mono (inX Y i)).cost_tilt_le k t) le_rfl).trans ?_
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lo_bound _ hk t) e.nonneg

lemma tilt_eq_wall (e : W.Normal d R) (hk : 0 < k) (t : ℝ) :
    W.tilt R k t = W.wall R k t :=
  eq_of_cost_le (e.tilt_le_wall hk t) ((e.cost_tilt_upper hk t).trans (e.cost_wall_lower hk t))

lemma cost_tilt (e : W.Normal d R) (hk : 0 < k) (t : ℝ) :
    cost (W.tilt R k t) = d * R.area k t :=
  (e.cost_tilt_upper hk t).antisymm (by rw [e.tilt_eq_wall hk]; exact e.cost_wall_lower hk t)

lemma pre_tilt (e : W.Normal d R) (i : S.Pre R) (hk : 0 < k) (t : ℝ) :
    (W.tilt R k t).push (W.arr i.le) = W.tilt S k t := by
  refine le_antisymm ?_ (e.push_tilt_pre i _ _)
  rw [e.tilt_eq_wall hk, (e.mono i.inside).tilt_eq_wall hk]
  exact W.push_wall_pre i _ _

lemma suf_tilt (e : W.Normal d R) (i : S.Suf R) (hk : 0 < k) (t : ℝ) :
    (W.tilt R k t).pull (W.arr i.le) = W.tilt S k t := by
  refine le_antisymm ?_ (push_le_iff_le_pull.mp (W.push_tilt_suf i _ _))
  rw [e.tilt_eq_wall hk, (e.mono i.inside).tilt_eq_wall hk]
  exact e.pull_wall_suf i _ _

lemma cost_F (e : W.Normal d R) (t : ℝ) : cost (W.F R t) = d * R.area 1 t := by
  rw [← tilt_one, e.cost_tilt zero_lt_one]

lemma pre_F (e : W.Normal d R) (i : S.Pre R) (t : ℝ) :
    (W.F R t).push (W.arr i.le) = W.F S t := by
  rw [← tilt_one, ← tilt_one, e.pre_tilt i zero_lt_one]

lemma suf_F (e : W.Normal d R) (i : S.Suf R) (t : ℝ) :
    (W.F R t).pull (W.arr i.le) = W.F S t := by
  rw [← tilt_one, ← tilt_one, e.suf_tilt i zero_lt_one]

lemma F_eq (e : W.Normal d R) (t : ℝ) :
    W.F R t = ⨅ S, ⨅ h : Quad.Pre S R, ⨅ _ : S.x.hi + S.y.hi ≤ t,
      kernelSubobject (W.arr h.le) := by
  rw [← tilt_one, e.tilt_eq_wall zero_lt_one]
  simp only [wall, one_mul]

/-- Standard corner criterion including equality at line, using the lower tests. -/
lemma corner (e : W.Normal d R) (i : S.Suf R) (hk : 0 < k) (h : t ≤ k * S.x.lo + S.y.lo) :
    imageSubobject (W.arr i.le) ≤ W.tilt R k t := by
  rw [e.tilt_eq_wall hk]
  exact e.corner_wall i hk h

lemma tilt_top (e : W.Normal d R) (hk : 0 < k) (h : t ≤ k * R.x.lo + R.y.lo) :
    W.tilt R k t = ⊤ := by
  have z := e.corner (.refl R) hk h
  rwa [image_eq_top_iff.mpr (e.pre (.refl R)), top_le_iff] at z

end Normal
end WSys

/-! ## Filtered shelves and strip area formulas -/

namespace WSys

open Subobject Quad

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable [Length.Complete C] {W : WSys C} {d t r : ℝ}
variable {X Y Z : Seg} {B : ∀ X, Subobject (W.obj ⟨X, Y⟩)} {I : W.Ink}

/-- The tail above a high horizontal line. -/
lemma Normal.kernel_le_F (e : W.Normal d ⟨X, Y⟩) (p : Z.Pre Y) (h : t ≤ X.lo + Z.hi) :
    kernelSubobject (W.arr (preY X p).le) ≤ W.F ⟨X, Y⟩ t := by
  obtain ⟨A, c⟩ := p.chop
  rw [← e.chopY c, ← tilt_one]
  apply e.corner (sufY X c.suf) zero_lt_one
  rw [one_mul]
  exact c.mid ▸ h

lemma Shelf.push_inf_F (s : W.Shelf Y Z B) (e : W.Exact d) (X : Seg) (t : ℝ) :
    (B X ⊓ W.F ⟨X, Y⟩ t).push (W.arr (preY X s.pre).le) = W.F ⟨X, Z⟩ t := by
  let L (A : Seg) := B A ⊓ W.F ⟨A, Y⟩ t
  let M (A : Seg) := (L A).push (W.arr (preY A s.pre).le)
  change M X = _
  refine le_antisymm ?_ (F_le ?_)
  · rw [← (e.normal _).pre_F (preY X s.pre)]
    exact push_mono _ inf_le_right
  rintro ⟨A, D⟩ ⟨a : A.Suf X, b : D.Suf Z⟩ (high : t < A.lo + D.lo)
  have full : M A = W.F ⟨A, Z⟩ t := by
    have h : t ≤ A.lo + Z.hi := high.le.trans (by gcongr; exact D.le.trans b.2.le)
    have := e.pre (preY A s.pre)
    unfold M L
    rw [push_inf_of_le _ ((e.normal _).kernel_le_F s.pre h), s.push_full,
      (e.normal _).pre_F (preY A s.pre), top_inf_eq]
  have up : (L A).push (W.arr (sufX Y a).le) ≤ L X := by
    rw [push_le_iff_le_pull]
    unfold L
    rw [pull_inf, (e.normal _).suf_F (sufX Y a)]
    exact inf_le_inf (push_le_iff_le_pull.mp (s.push_le a.le)) le_rfl
  have move : (M A).push (W.arr (sufX Z a).le) ≤ M X := by
    unfold M
    rw [← push_comp, W.arr_comp, ← W.arr_comp (sufX Y a).le (preY X s.pre).le, push_comp]
    exact push_mono _ up
  rw [← W.arr_comp (sufY A b).le (sufX Z a).le, image_comp]
  refine le_trans (push_mono _ ?_) move
  rw [full]
  exact W.image_le_F (sufY A b) high

lemma Deep.shelf_inf_aux (h : W.Deep d I r) (e : W.Exact d)
    (s : W.Shelf Y Z B) (w : Z.w = r) (tall : (Quad.mk X Y).Tall r) (t : ℝ) :
    B X ⊓ (I ⟨X, Y⟩ ⊔ W.F ⟨X, Y⟩ t) = B X ⊓ W.F ⟨X, Y⟩ t := by
  symm
  refine eq_of_cost_le (inf_le_inf le_rfl le_sup_right) ?_
  let F := W.F ⟨X, Y⟩ t
  let F' := W.F ⟨X, Z⟩ t
  let g := W.arr (preY X s.pre).le
  let K := kernelSubobject g
  have : Epi g := e.pre (preY X s.pre)
  have a := cost_inf_add_cost_sup (B X) (I ⟨X, Y⟩ ⊔ F)
  rw [← sup_assoc, (h.toBilled.shelf_aux e s w tall).sup_eq_top, top_sup_eq, cost_top,
      add_zero, h.cost_radial tall s.pre w t] at a
  rw [a]
  have b : cost (K ⊔ (B X ⊓ F)) = cost F' := by
    rw [← cost_push g, s.push_inf_F e]
  have bot : (B X ⊓ F) ⊓ K = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_left le_rfl).trans (s.compl X).inf_eq_bot.le)
  have c := cost_inf_add_cost_sup (B X ⊓ F) K
  have z := cost_inf_add_cost_sup (B X) K
  rw [bot, sup_comm, b] at c
  rw [(s.compl X).inf_eq_bot, (s.compl X).sup_eq_top, cost_top] at z
  change cost (B X ⊓ F) ≤ cost (B X) + cost F'
  linarith only [c, z]

/-- The radial cost also on a box of only moderate height, provided t is not too high. -/
lemma Deep.cost_radial_short (h : W.Deep d I r) (e : W.Exact d)
    (p : Z.Pre Y) (w : Z.w = r) (low : t ≤ X.lo + Y.hi) :
    cost (I ⟨X, Y⟩ ⊔ W.F ⟨X, Y⟩ t) = d * (Quad.mk X Z).area 1 t := by
  obtain ⟨A, q : Y.Pre A, tall⟩ := (Quad.mk X Y).exists_tall r
  have i := preY X q
  have := e.pre i
  rw [← h.pre i, ← (e.normal _).pre_F i t, ← push_sup]
  rw [(cost_push_eq_iff _ _).mpr (le_sup_of_le_right ((e.normal _).kernel_le_F q low)),
      h.cost_radial tall (p.trans q) w, (e.normal _).cost_F]

lemma Deep.cost_center (h : W.Deep d I r) (e : W.Exact d) {R : Quad} (c : R.Focus r 0 t) :
    cost (I R ⊔ W.F R t) = d * (r * (t - R.x.lo - R.y.lo) - r ^ 2 / 2) := by
  obtain ⟨X, Y⟩ := R
  simp only [Focus, add_zero] at c
  obtain ⟨a, b, u⟩ := c
  have hr := h.nonneg
  obtain ⟨A, _, p, v⟩ := Seg.chop_at (X := Y) (z := Y.lo + r) (by linarith) (by linarith)
  have w : A.w = r := by rw [Seg.w, v, p.pre.1]; ring
  rw [h.cost_radial_short e p.pre w u.le]
  simp only [area, one_mul, v, p.pre.1]
  rw [bowl_nonneg (by linarith), bowl_nonneg (by linarith), bowl_nonpos (by linarith),
    bowl_nonpos (by linarith)]
  ring

lemma Deep.cost_huge_aux (h : W.Deep d I r) (e : W.Exact d) (t : ℝ) : ∀ᶠ R in Quad.huge,
    cost (I R ⊔ W.F R t) = d * (r * (t - R.x.lo - R.y.lo) - r ^ 2 / 2) :=
  (eventually_focus r 0 t).mono fun _ => h.cost_center e

end WSys

namespace Quad

variable {R : Quad} {k t : ℝ}

/-- As long as the line stays below the upper edge, no upper terms. -/
lemma area_short (hk : 0 < k) (h : t ≤ k * R.x.lo + R.y.hi) :
    R.area k t =
    (bowl (t - k * R.x.lo - R.y.lo) - bowl (t - k * R.x.hi - R.y.lo)) / k := by
  have a : t - k * R.x.lo - R.y.hi ≤ 0 := by linarith
  have b : t - k * R.x.hi - R.y.hi ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left R.x.le hk.le]
  rw [area, bowl_nonpos a, bowl_nonpos b, add_zero, sub_zero]

/-- In the central range area has slope horizontal width. -/
lemma area_center (hk : 0 < k) (lo : k * R.x.hi + R.y.lo ≤ t) (hi : t ≤ k * R.x.lo + R.y.hi) :
    R.area k t = R.x.w * (t - R.y.lo - k * (R.x.lo + R.x.hi) / 2) := by
  have := mul_le_mul_of_nonneg_left R.x.le hk.le
  rw [area_short hk hi, bowl_nonneg (by linarith), bowl_nonneg (by linarith), Seg.w,
    div_eq_iff hk.ne']
  ring

lemma area_high (hk : 0 < k) (h : k * R.x.hi + R.y.hi ≤ t) :
    R.area k t = R.x.w * R.y.w := by
  have := mul_le_mul_of_nonneg_left R.x.le hk.le
  have := R.y.le
  rw [area, bowl_nonneg (by linarith), bowl_nonneg (by linarith), bowl_nonneg (by linarith),
    bowl_nonneg (by linarith), Seg.w, Seg.w, div_eq_iff hk.ne']
  ring

lemma area_shift (hk : 0 < k) {Z : Seg} (p : Z.Pre R.y) (h : t ≤ k * R.x.lo + R.y.hi) :
    R.area k t - R.area k (t - Z.w) = (mk R.x Z).area k t := by
  rw [area_short hk h, area_short hk ((sub_le_self _ Z.w_nonneg).trans h)]
  have shift (u : ℝ) : t - Z.w - u - R.y.lo = t - u - Z.hi := by
    rw [Seg.w, p.1]
    ring
  simp only [shift, area, p.1]
  ring

lemma area_swap (R : Quad) (t : ℝ) : R.swap.area 1 t = R.area 1 t := by
  simp only [area, one_mul, swap_x, swap_y]
  rw [sub_right_comm t R.y.lo R.x.lo, sub_right_comm t R.y.lo R.x.hi,
    sub_right_comm t R.y.hi R.x.lo, sub_right_comm t R.y.hi R.x.hi]
  ring

lemma area_transfer {X Y Z : Seg} {δ : ℝ} (lo : Z.lo = Y.lo + δ) (w : Z.w = Y.w) :
    (mk Y X).area 1 (t - δ) = (mk X Z).area 1 t := by
  have hi : Z.hi = Y.hi + δ := by unfold Seg.w at w; linarith
  rw [← area_swap]
  simp only [area, swap_x, swap_y, one_mul, lo, hi, ← sub_sub]
  ring_nf

end Quad

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
