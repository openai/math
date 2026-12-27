module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Depth

/-!
# Layers: tilted flags modulo a profile, in elementary terms

Multiplication, angular transport, and the gain calculus. Semantics on
tall windows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

namespace Room
open WSys Subobject Quad

variable {C : Type*} [Category* C] [Abelian C]
variable {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P]
variable {U : Room P C} {m : Market P} {d : ℝ}
variable {R S : Quad} {p q v : P} {t : P} {a b u k l : ℝ}

lemma ink_push (U : Room P C) (t : P) (hp : 0 ≤ p) (i : R ≤ S) :
    (U.ink t p S).push ((U.atTwist t).arr i) ≤ U.ink t p R := by
  rw [U.ink_eq _ hp, U.ink_eq _ hp, ← image_comp, ← U.natural, image_comp]
  exact push_le_image _ _

lemma grow_ink_le (U : Room P C) {s : P} (i : s ≤ t) (hp : 0 ≤ p) (R : Quad) :
    (U.ink s p R).push (U.grow i R) ≤ U.ink t p R := by
  rw [U.grow_ink i hp]
  exact U.ink_anti t hp (le_add_of_nonneg_right (sub_nonneg.mpr i)) R

variable [Length C] [Length.Complete C] [Module ℝ P]

/-- The layer for positive p at absolute score a and angle k. Generated modulo
the ink of p by u-depth pieces with enough score. Allow arbitrary window transport,
redundantly, to keep the elementary operations purely algebraic. -/
def layer (U : Room P C) (m : Market P) (t p : P) (k a : ℝ) :
    (U.atTwist t).Ink :=
  fun R => U.ink t p R ⊔
    ⨆ u ∈ Set.Icc (0 : ℝ) 1, ⨆ S, ⨆ i : R ≤ S, ⨆ _ : a ≤ S.x.lo + k * (u * m.mass p),
      (U.ink t (u • p) S).push ((U.atTwist t).arr i)

lemma layer_le {A : Subobject ((U.atTwist t).obj R)} (h : U.ink t p R ≤ A)
    (g : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ S, ∀ i : R ≤ S, a ≤ S.x.lo + k * (u * m.mass p) →
      (U.ink t (u • p) S).push ((U.atTwist t).arr i) ≤ A) :
    U.layer m t p k a R ≤ A :=
  sup_le h (iSup_le fun u => iSup_le fun hu => iSup_le fun S =>
    iSup_le fun i => iSup_le (g u hu S i))

lemma ink_le_layer : U.ink t p R ≤ U.layer m t p k a R := le_sup_left

lemma piece_le (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : R ≤ S)
    (high : a ≤ S.x.lo + k * (u * m.mass p)) :
    (U.ink t (u • p) S).push ((U.atTwist t).arr i) ≤ U.layer m t p k a R :=
  le_sup_of_le_right <| le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le S <|
    le_iSup_of_le i <| le_iSup_of_le high le_rfl

lemma layer_push (hp : 0 ≤ p) (i : R ≤ S) :
    (U.layer m t p k a S).push ((U.atTwist t).arr i) ≤ U.layer m t p k a R := by
  rw [push_le_iff_le_pull]
  refine layer_le ?_ fun u hu T j high => ?_
  · rw [← push_le_iff_le_pull]
    exact (U.ink_push t hp i).trans ink_le_layer
  rw [← push_le_iff_le_pull, ← push_comp, arr_comp]
  exact piece_le hu (i.trans j) high

lemma layer_angle
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x, R.x.lo ≤ x →
      a ≤ x + k * (u * m.mass p) → b ≤ x + l * (u * m.mass p)) :
    U.layer m t p k a R ≤ U.layer m t p l b R :=
  layer_le ink_le_layer fun u hu _ i high => piece_le hu i (h u hu _ i.1.1 high)

lemma layer_anti (h : a ≤ b) :
    U.layer m t p k b R ≤ U.layer m t p k a R :=
  layer_angle fun _ _ _ _ high => h.trans high

/-- q reaches score b on p in all twists and windows (relative to horizontal start). -/
def Reaches (U : Room P C) (m : Market P) (p q : P) (k b : ℝ) : Prop :=
  ∀ t R, U.ink t q R ≤ U.layer m t p k (R.x.lo + b) R

lemma Reaches.anti (g : U.Reaches m p q k b) (h : a ≤ b) : U.Reaches m p q k a :=
  fun _ _ => (g _ _).trans (layer_anti (by gcongr))

lemma Reaches.down (g : U.Reaches m p q k (k * b)) (hl : 0 ≤ l) (le : l ≤ k) :
    U.Reaches m p q l (l * b) := by
  intro t R
  refine (g t R).trans (layer_angle fun u _ x lo high => ?_)
  rcases le_total b (u * m.mass p) with h|h
  · exact add_le_add lo (by gcongr)
  · linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h), high]

section
variable [PosSMulMono ℝ P]

lemma reaches_smul (U : Room P C) (m : Market P) (hp : 0 ≤ p) (k : ℝ) (hu : 0 ≤ u) :
    U.Reaches m p (u • p) k (k * (u * m.mass p)) := by
  intro t R
  rcases le_total u 1 with h|h
  · rw [← push_id (U.ink t (u • p) R), ← arr_id]
    exact piece_le ⟨hu, h⟩ le_rfl le_rfl
  · refine (U.ink_anti t hp ?_ R).trans ink_le_layer
    simpa only [one_smul] using smul_le_smul_of_nonneg_right h hp

lemma reaches_zero (U : Room P C) (m : Market P) (hp : 0 ≤ p) (k : ℝ) :
    U.Reaches m p 0 k 0 := by
  simpa only [zero_smul, zero_mul, mul_zero] using U.reaches_smul m hp k le_rfl

private lemma grow_layer_of (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      U.Reaches m p (u • p + q) k (k * (u * m.mass p) + b)) :
    (U.layer m (t - q) p k a R).push (U.grow (sub_le_self t hq) R) ≤
      U.layer m t p k (a + b) R := by
  rw [push_le_iff_le_pull]
  refine layer_le ?_ fun u hu S i high => ?_
  · rw [← push_le_iff_le_pull]
    exact (U.grow_ink_le _ hp _).trans ink_le_layer
  rw [← push_le_iff_le_pull, ← push_comp, U.natural, push_comp,
      U.grow_ink_add t hq (smul_nonneg hu.1 hp)]
  refine (push_mono _ (h u hu t S)).trans ((layer_push hp i).trans (layer_anti ?_))
  rw [← add_assoc]
  gcongr

private lemma Reaches.up (g : U.Reaches m p q k b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    U.Reaches m p (u • p + q) k (k * (u * m.mass p) + b) := by
  intro t R
  rw [add_comm _ q, ← U.grow_ink_add t (smul_nonneg hu hp) hq,
    add_comm _ b, ← add_assoc]
  refine (push_mono _ (g _ R)).trans (grow_layer_of hp (smul_nonneg hu hp) ?_)
  intro v hv
  rw [← add_smul, ← mul_add, ← add_mul]
  exact U.reaches_smul m hp k (add_nonneg hv.1 hu)

/-- Reach computed on bare ink yields the full shift on score layers. -/
lemma Reaches.grow (g : U.Reaches m p q k b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (U.layer m (t - q) p k a R).push (U.grow (sub_le_self t hq) R) ≤
      U.layer m t p k (a + b) R :=
  grow_layer_of hp hq fun _ hu => g.up hp hq hu.1

lemma Reaches.add (g : U.Reaches m p q k a) (h : U.Reaches m p v k b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    U.Reaches m p (q + v) k (a + b) := by
  intro t R
  rw [← U.grow_ink_add t hv hq, ← add_assoc]
  exact (push_mono _ (g _ R)).trans (h.grow hp hv)

/-- Formal half of balanced saturation: all u-pieces of the combined
profile have full gain in the first profile. -/
lemma layer_restrict (hp : 0 ≤ p) (hq : 0 ≤ q)
    (mass : m.mass (p + q) = m.mass p + m.mass q)
    (g : ∀ u ∈ Set.Icc (0 : ℝ) 1, U.Reaches m p (u • q) k (k * (u * m.mass q))) :
    U.layer m t (p + q) k a R ≤ U.layer m t p k a R := by
  refine layer_le ?_ fun u hu S i high => ?_
  · exact (U.ink_anti t hp (le_add_of_nonneg_right hq) R).trans ink_le_layer
  rw [mass, mul_add, mul_add] at high
  rw [smul_add]
  exact (push_mono _ ((g u hu).up hp (smul_nonneg hu.1 hq) hu.1 t S)).trans
    ((layer_push hp i).trans (layer_anti high))

end

variable (h : U.Fair d m)
include h

lemma Fair.clears (hp : 0 ≤ p) (hk : 0 ≤ k) (high : R.x.hi + k * m.mass p ≤ a) :
    U.layer m t p k a R ≤ U.ink t p R := by
  refine layer_le le_rfl fun u hu S i score => ?_
  have le : u * m.mass p ≤ m.mass p := mul_le_of_le_one_left (h.mass_nonneg hp) hu.2
  have gap : R.x.hi ≤ S.x.lo :=
    le_of_add_le_add_right (high.trans (score.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left le hk))))
  rw [((h.exact t).normal S).zero (.refl _) i gap, push_zero]
  exact bot_le

lemma Fair.ink_top (hp : 0 ≤ p) (hr : m.mass p = 0) (t : P) (R : Quad) :
    U.ink t p R = ⊤ :=
  (h.deep t hp).zero (h.exact t) hr R

lemma Fair.layer_top (hp : 0 ≤ p) (hr : m.mass p = 0) :
    U.layer m t p k a R = ⊤ :=
  top_le_iff.mp ((h.ink_top hp hr t R).ge.trans ink_le_layer)

lemma Fair.reaches_free (hp : 0 ≤ p) (hr : m.mass p = 0) : U.Reaches m p q k b :=
  fun _ _ => le_top.trans (h.layer_top hp hr).ge

end Room

/-! ### Layers on tall windows via depth tilt -/

namespace Room
open WSys Subobject Quad

variable {C : Type*} [Category* C] [Abelian C]
variable {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P]
variable {U : Room P C} {m : Market P} {d : ℝ}
variable {R S : Quad} {p : P} {t : P} {a k r : ℝ}
variable {c : Track P} {X Y Z : Seg}

variable [Module ℝ P]

lemma long_span (hr : 0 < r) (L : (Quad.mk X Y).Tall r) : Long Y ⟨span hr, X⟩ := by
  change X.w + (span hr).w < _
  rw [span_w]
  exact L

/-- Image of a depth corner is exactly a projected u-piece. -/
lemma Straight.corner (path : Straight c p r) (U : Room P C) (hr : 0 < r) (Y : Seg)
    (i : S.Suf ⟨span hr, X⟩) {u : ℝ} (depth : u * r = S.x.lo) :
    imageSubobject ((U.depth c Y).arr i.le) =
      ((U.ink (c 0) (u • p) ⟨S.y, Y⟩).push
        ((U.atTwist (c 0)).arr (sufX Y i.2).le)).push (U.window c Y ⟨span hr, X⟩) := by
  have diff : c (Quad.mk (span hr) X).x.lo - c S.x.lo = u • p := by
    change c 0 - _ = _
    rw [path, sub_zero, ← depth, mul_div_cancel_right₀ _ hr.ne']
  rw [U.image_arr, wire, image_comp, U.image_grow _ _ diff]

variable [Length C] [Length.Complete C]

namespace Fair
variable (h : U.Fair d m)
include h

variable [PosSMulMono ℝ P]

/-- Can test on horizontal suffixes. -/
lemma layer_le_suf (hp : 0 ≤ p) {A : Subobject ((U.atTwist t).obj ⟨X, Y⟩)}
    (ink : U.ink t p ⟨X, Y⟩ ≤ A)
    (gen : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ Z : Seg, ∀ i : Z.Suf X, k * (u * m.mass p) + Z.lo ≥ a →
      (U.ink t (u • p) ⟨Z, Y⟩).push ((U.atTwist t).arr (sufX Y i).le) ≤ A) :
    U.layer m t p k a ⟨X, Y⟩ ≤ A := by
  refine layer_le ink fun u hu S i high => ?_
  rcases le_total X.hi S.x.lo with gap|ov
  · rw [((h.exact t).normal S).zero (.refl _) i gap, push_zero]
    exact bot_le
  let Z : Seg := ⟨_, _, ov⟩
  have j : Z.Suf X := ⟨i.1.1, rfl⟩
  have e : Quad.mk Z Y ≤ S := ⟨⟨le_rfl, i.1.2⟩, i.2⟩
  rw [← arr_comp _ e (sufX Y j).le, push_comp]
  exact (push_mono _ (U.ink_push t (smul_nonneg hu.1 hp) e)).trans
    (gen u hu Z j (by rwa [add_comm]))

lemma layer_tilt (hp : 0 ≤ p) (hk : 0 < k) (hr : 0 < m.mass p)
    (path : Straight c p (m.mass p)) (L : (Quad.mk X Y).Tall (m.mass p)) :
    U.layer m (c 0) p k a ⟨X, Y⟩ =
      ((U.depth c Y).tilt ⟨span hr, X⟩ k a).pull (U.window c Y ⟨span hr, X⟩) := by
  have n := h.depth_normal (h.speed hr path) (long_span hr L)
  have ker := path.kernel U hr X Y
  apply le_antisymm
  · refine h.layer_le_suf hp ?_ fun u hu Z i high => ?_
    · rw [← ker, ← pull_bot]
      exact pull_mono _ bot_le
    let A : Seg := ⟨u * m.mass p, m.mass p, mul_le_of_le_one_left hr.le hu.2⟩
    have j : (Quad.mk A Z).Suf ⟨span hr, X⟩ := ⟨⟨mul_nonneg hu.1 hr.le, rfl⟩, i⟩
    rw [← push_le_iff_le_pull, ← path.corner U hr Y j (u := u) rfl]
    exact n.corner j hk high
  · have kl := ker.le.trans (ink_le_layer (m := m) (k := k) (a := a))
    rw [← pull_push_of_le kl]
    refine pull_mono _ (tilt_le fun S i high => ?_)
    have lo : 0 ≤ S.x.lo := i.1.1
    have hi : S.x.lo ≤ m.mass p := S.x.le.trans i.1.2.le
    rw [path.corner U hr Y i (div_mul_cancel₀ _ hr.ne')]
    refine push_mono _ (piece_le ⟨div_nonneg lo hr.le, (div_le_one hr).mpr hi⟩ _ ?_)
    rw [div_mul_cancel₀ _ hr.ne', add_comm]
    exact high.le

lemma layer_radial (hp : 0 ≤ p) (L : R.Tall (m.mass p)) (t : P) (a : ℝ) :
    U.layer m t p 1 (a - R.y.lo) R =
      U.ink t p R ⊔ (U.atTwist t).F R a := by
  rcases (h.mass_nonneg hp).eq_or_lt with hr|hr
  · rw [h.layer_top hp hr.symm, h.ink_top hp hr.symm, top_sup_eq]
  obtain ⟨X, Y⟩ := R
  obtain ⟨c, path, rfl⟩ := exists_straight hp hr t
  have f := h.depth_radial (h.speed hr path) (long_span hr L) a
  rw [show Y.lo - (Quad.mk (span hr) X).x.lo = Y.lo from sub_zero _] at f
  rw [h.layer_tilt hp zero_lt_one hr path L, tilt_one, f, pull_push, path.kernel U hr X Y]

lemma layer_suf (hp : 0 ≤ p) (hk : 0 < k) (L : (Quad.mk X Y).Tall (m.mass p))
    (i : Z.Suf X) (t : P) (a : ℝ) :
    (U.layer m t p k a ⟨X, Y⟩).pull ((U.atTwist t).arr (sufX Y i).le) =
      U.layer m t p k a ⟨Z, Y⟩ := by
  rcases (h.mass_nonneg hp).eq_or_lt with hr|hr
  · rw [h.layer_top hp hr.symm, h.layer_top hp hr.symm, pull_top]
  obtain ⟨c, path, rfl⟩ := exists_straight hp hr t
  have n := h.depth_normal (h.speed hr path) (long_span hr L)
  have l : (Quad.mk Z Y).Tall (m.mass p) :=
    (add_le_add i.inside.w_le (le_refl (m.mass p))).trans_lt L
  have j := sufY (span hr) i
  rw [h.layer_tilt hp hk hr path L, h.layer_tilt hp hk hr path l, ← n.suf_tilt j hk,
      ← pull_comp _ ((U.depth c Y).arr j.le), U.window_arr, wire,
      U.grow_id, Category.id_comp, pull_comp]

lemma layer_cost (hp : 0 ≤ p) (hk : 0 < k) (L : R.Tall (m.mass p)) (t : P)
    (lo : R.x.lo + k * m.mass p ≤ a) (hi : a ≤ R.x.hi) :
    cost (U.layer m t p k a R) = d * (m.mass p * (a - R.x.lo - k * m.mass p / 2)) := by
  rcases (h.mass_nonneg hp).eq_or_lt with hr|hr
  · rw [h.layer_top hp hr.symm, cost_top, ← hr, zero_mul, mul_zero]
  obtain ⟨X, Y⟩ := R
  obtain ⟨c, path, rfl⟩ := exists_straight hp hr t
  have n := h.depth_normal (h.speed hr path) (long_span hr L)
  rw [h.layer_tilt hp hk hr path L, cost_pull, n.cost_tilt hk, area_center hk]
  · simp only [Seg.w, sub_zero, zero_add]
  · rwa [add_comm]
  · simpa only [span, mul_zero, zero_add] using hi

end Fair
end Room
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
