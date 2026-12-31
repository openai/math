module

public import Mathlib.Analysis.Real.Sqrt
public import OAI.NumberTheory.Langlands.EN.Canvas
public import OAI.NumberTheory.Langlands.EN.HeatSplitAPI
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.GradeEntropy
import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Elementary observation lemmas

* "Struck": the catalyst Busemann vanishes.
* "Heard": exact release. Obvious consequences on putative observations.
* Activation by a uniform signal via swapping a fresh catalyst slot.
* Exact release from struck via the heat splitting API. Norm preservation
  along an activated chord via flatness.
* `Rest.Borrow`: bookkeeping with a further independent shift ("pad").
  Heating both slots jointly removes the shift. `Heard.indebted` estimates
  catalyst release of the original observation using the entropy on
  the paid-out slot in release for the shifted observation.
  If the original is also struck this works with **equality**;
  then `Heard.after` characterizes the observation by heating the paid-out
  slot.

See Paper 5 `pulse:pad`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {A B : Lab finiteKit} {D : ALab finiteKit} {G : Geo finiteKit} {t : ℝ}

abbrev tap (r : State G (A.prod B)) (t : ℝ) := heat (.snd ..) r t

abbrev miss (D : ALab finiteKit) (z : A → D) (t : ℝ) (x : State G D.lab) (y : State G A) :=
  dist (tap (listen D z x) t) (y ⊗ₑ anchor G D.lab t)

lemma tap_push (e : Gate A B) {C : Lab finiteKit} (r : State G (A.prod C)) (t : ℝ) :
    tap (push (e.prod (.refl _)) r) t = push (e.prod (.refl _)) (tap r t) :=
  (push_heat _ _ _ (fun _ _ => Iff.rfl) ..).symm

variable {z : A → D} {x : State G D.lab} {y : State G A}

lemma heard_iff : Heard D z t x y ↔ miss D z t x y = 0 :=
  dist_eq_zero.symm

lemma tile_listen {I : Type*} (f : I → A × D) (z : A → D) (x : State G D.lab) :
    tile f (listen D z x) = tile (fun i => (f i).1) (0 : State G A) *
      tile (fun i => (f i).2 + z (f i).1) x := by
  simp only [listen, tile_push, Gate.symm_symm]
  rfl

lemma listen_push (e : Gate A B) {w : B → D} (h : ∀ a, w (e a) = z a) (x : State G D.lab) :
    listen D w x = push (e.prod (.refl _)) (listen D z x) := by
  symm
  rw [← tile_iff_push, tile_listen, tile_listen, tile_gen _ e, push_zero]
  simp_rw [Gate.prod_apply, h]
  rfl

lemma miss_push (e : Gate A B) {w : B → D} (h : ∀ a, w (e a) = z a)
    (t : ℝ) (x : State G D.lab) (y : State G A) :
    miss D w t x (push e y) = miss D z t x y := by
  rw [miss, listen_push e h, tap_push, miss, ← dist_push (e.prod (.refl _)) (tap _ _) (_ ⊗ₑ _)]
  rw [push_prod, push_refl]

lemma Heard.push (h : Heard D z t x y) (e : Gate A B) {w : B → D}
    (he : ∀ a, w (e a) = z a) : Heard D w t x (push e y) := by
  rw [heard_iff, miss_push e he]
  exact heard_iff.mp h

lemma low_listen [Control G] (z : A → D) (h : LowAll x 0) :
    LowAll (listen D z x) 0 :=
  ((lowAll_zero _ _).tens h).push _

lemma Heard.low [Control G] (h : Heard D z t x y) (hx : LowAll x 0) : LowAll y 0 := by
  have : LowAll (tap (listen D z x) t) 0 :=
    fun _ _ => (low_listen z hx _ _).heat_keep ..
  unfold tap at this
  rw [h] at this
  exact this.left

lemma Heard.struck (h : Heard D z t x y) (ht : 0 ≤ t) : Struck (listen D z x) := by
  have H := entropy_heat (.snd ..) (listen D z x) ht
  rw [h, entropy_snd, lon_anchor] at H
  unfold Struck
  linarith

lemma Heard.lon (h : Heard D z t x y) (ht : 0 ≤ t) : lon y = lon x := by
  have H := lon_heat (.snd ..) (listen D z x) ht
  rw [h, lon_tens, lon_anchor, listen, lon_push, lon_tens, lon_zero, zero_add] at H
  exact add_right_cancel H

lemma Heard.dist_zero_le (h : Heard D z t x y) (ht : 0 ≤ t) : dist y 0 ≤ dist x 0 := by
  have H := dist_heat_le (.snd ..) (listen D z x) (0 ⊗ₑ 0) t
  rwa [h, heat_snd _ _ ht, zero_warm, dist_tens_tens_right, zero_tens_zero, listen,
    dist_push_zero, ← zero_tens_zero G A D.lab, dist_tens_tens_left] at H

lemma dist_listen (z : A → D) (x x' : State G D.lab) :
    dist (listen D z x) (listen D z x') = dist x x' := by
  rw [listen, listen, dist_push, dist_tens_tens_left]

lemma Heard.dist_le {z' : A → D} {x' : State G D.lab} {y' : State G A}
    (h : Heard D z t x y) (h' : Heard D z' t x' y') :
    dist y y' ≤ dist (listen D z x) (listen D z' x') := by
  have H := dist_heat_le (.snd ..) (listen D z x) (listen D z' x') t
  rwa [h, h', dist_tens_tens_right] at H

lemma Heard.unique (h : Heard D z t x y) {y' : State G A} (h' : Heard D z t x y') :
    y = y' :=
  dist_le_zero.mp ((h.dist_le h').trans_eq (dist_self _))

lemma entropy_nonpos [Split G] (p : Piece A B) {x : State G A} (h : LowAll x 0) :
    entropy p x ≤ 0 := by
  obtain ⟨L,rfl⟩ := LabelKit.Addable.exists_add B
  exact (h L p.toMap).entropy_nonpos

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Activation tests
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {G : Geo finiteKit} {A : Lab finiteKit} {D : ALab finiteKit}
    {x : State G D.lab} {z : A → D} {t : ℝ}

lemma split_cat [HeatSplitAPI] [Split G] (ht : 0 ≤ t) {s : State G (A.prod D.lab)}
    (low : LowAll s 0) (high : High ((Shift.reg D).onSnd _) s t)
    (hu : Struck s) :
    ∃ y, tap s t = y ⊗ₑ anchor G D.lab t := by
  let e := Gate.swap A D.lab
  have h := HeatSplitAPI.heat_split D ((low.push e) D _)
    (high.push e ((Shift.reg D).onFst _) (fun _ _ => rfl)) ht (by simp)
  dsimp only at h
  rw [entropy_push_of _ (.snd ..) _ (fun _ _ => Iff.rfl), hu, neg_zero, zero_mul, sub_self,
    mul_zero, sq_nonpos_iff, dist_eq_zero, zero_add,
    ← push_heat _ (.snd ..) _ (fun _ _ => Iff.rfl), push_eq_iff] at h
  change _ = push (.swap ..) _ at h
  rw [push_swap] at h
  exact ⟨_,h⟩

lemma high_listen (z : A → D) (h : High (.reg D) x t) :
    High ((Shift.reg D).onSnd _) (listen D z x) t := by
  apply (h.onSnd 0).push
  intro a b
  exact Prod.ext rfl (add_right_comm (a.2 : D) b (-z a.1))

lemma struck_heard [HeatSplitAPI] [Split G] [Control G] (cap : Caps D x 0 t)
    (h : Struck (listen D z x)) : ∃ y, Heard D z t x y :=
  split_cat cap.le (low_listen _ cap.lowAll) (high_listen _ cap.high) h

open Canvas

lemma struck_uniform [Control G] (h : LowAll x 0)
    (even : ∀ d, ∃ f : Equiv.Perm A, ∀ a, z (f a) = z a + d) :
    Struck (listen D z x) := by
  choose f hf using even
  let L := (A.prod D.lab).prod D.lab
  let e : Gate L L :=
    ⟨⟨fun i => ((f (i.1.2 - i.2) i.1.1,i.2),i.1.2),
      fun i => (((f (i.2 - i.1.2)).symm i.1.1,i.2),i.1.2),
      fun i => Prod.ext (Prod.ext ((f _).symm_apply_apply _) rfl) rfl,
      fun i => Prod.ext (Prod.ext ((f _).apply_symm_apply _) rfl) rfl⟩,True.intro⟩
  let r : L → D := fun i => i.1.2 + z i.1.1
  have eq : (fun i => (e i).1.2 + z (e i).1.1) = r := by
    funext i
    change i.2 + z (f _ _) = i.1.2 + z i.1.1
    rw [hf, add_comm (z _), ← add_assoc, add_sub_cancel]
  let u := listen D z x ⊗ₑ (0 : State G D.lab)
  have k : push e u = u := by
    rw [push_eq_iff]
    refine Fills.ext (c := tile r x) ?_ ?_ ((low_listen z h).tens (lowAll_zero _ _))
    · rw [tile_tens, tile_listen]
      exact ((fills_refl _).plus_left (fills_zero ..)).plus_right (fills_zero ..)
    · rw [tile_gate, tile_tens, tile_listen, eq]
      exact ((fills_refl _).plus_left (fills_zero ..)).plus_right (fills_zero ..)
  have a := entropy_push_of e ((Piece.snd ..).comp (.fst ..)) (.snd ..) (fun _ _ => Iff.rfl) u
  rw [k, entropy_snd, lon_zero, neg_zero, entropy_comp_fst] at a
  exact a.symm

lemma struck_end [Split G] {A B : Lab finiteKit}
    {u : State G (A.prod B)} {s : ℝ} (hs : 0 < s) (hle : s ≤ 1)
    (low : LowAll u 0) (h : Struck (interp 0 u s)) : Struck u := by
  apply le_antisymm (entropy_nonpos _ low)
  have a := entropy_interp_le (.snd ..) 0 u hs.le hle
  rw [h, entropy_zero, mul_zero, zero_add] at a
  exact nonneg_of_mul_nonneg_right a hs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Releasing the whole chord
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

open _root_.Filter Set
open scoped Topology

variable {G : Geo finiteKit} {A B : Lab finiteKit} {t : ℝ}

lemma dist_flat_heat_sq (p : Piece A B) (x y : State G A) (ht : 0 ≤ t)
    (flat : ∀ a ∈ Icc (0:ℝ) 1, entropy p (interp x y a) = entropy p y)
    (ends : entropy p x = entropy p y) :
    dist x (heat p y t) ^ 2 = dist x y ^ 2 + t ^ 2 * rate G B := by
  apply le_antisymm
  · have h := dist_heat_sq_le p y x ht
    rwa [ends, sub_self, mul_zero, add_zero, dist_comm y, dist_comm _ x] at h
  suffices ∀ᶠ a in 𝓝[<] (1:ℝ), a * dist x y ^ 2 + t ^ 2 * rate G B ≤ dist x (heat p y t) ^ 2 by
    simpa using le_of_tendsto
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _).add_const _) this
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with a ha
  have h := (sq_nonneg _).trans (dist_heat_sq_le p (interp x y a) (heat p y t) ht)
  rw [entropy_heat _ _ ht, flat a (Ioo_subset_Icc_self ha)] at h
  have k := dist_interp_sq_le x y (heat p y t) ha.1.le ha.2.le
  rw [dist_comm y, dist_heat_self_sq _ _ ht] at k
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha.2)
  linarith

lemma norm_tap (s : State G (A.prod B)) (y : State G A) (ht : 0 ≤ t)
    (hu : Struck s) (h : tap s t = y ⊗ₑ anchor G B t)
    (flat : ∀ a ∈ Icc (0:ℝ) 1, Struck (interp 0 s a)) :
    dist y 0 ^ 2 = dist s 0 ^ 2 := by
  have d := dist_flat_heat_sq (.snd ..) 0 s ht
    (fun a ha => (flat a ha).trans hu.symm) ((entropy_zero _).trans hu.symm)
  unfold tap at h
  rw [dist_comm 0, h, dist_tens_zero_sq, dist_anchor_zero_sq, dist_comm 0 s] at d
  exact add_right_cancel d

variable {D : ALab finiteKit} {z : A → D} {x x' : State G D.lab} {y y' : State G A}

lemma Heard.dist_times_sq (h : Heard D z t x y)
    {t' : ℝ} (h' : Heard D z t' x' y') (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    dist y y' ^ 2 ≤ dist x x' ^ 2 := by
  have k := dist_heat_heat_sq_le (.snd ..) (listen D z x) (listen D z x') ht ht'
  rw [h, h', dist_tens_sq, dist_anchor_sq, dist_anchor_zero_sq, lon_anchor,
    dist_listen, h.struck ht, h'.struck ht'] at k
  linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Borrowing a shift
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

namespace Rest

variable (A B C : Lab finiteKit)

/-- Add a shift slot `B` whose value permutes the catalyst `C`. -/
def Borrow {A B C : Lab finiteKit} {G : Geo finiteKit} (u : State G (A.prod C))
    (v : State G ((A.prod B).prod C)) : Prop :=
  ∃ (e : Gate (B.prod C) (C.prod B)),
    push (((Gate.assoc A B C).trans ((Gate.refl A).prod e)).trans (Gate.assoc A C B).symm) v =
      u ⊗ₑ 0

abbrev slot : Piece ((A.prod B).prod C) B :=
  (Piece.snd ..).comp (.fst ..)

abbrev pair : Piece ((A.prod B).prod C) (B.prod C) :=
  (Piece.snd ..).pull (.assoc A B C)

lemma duet : Duet (.snd ..) (slot A B C) (pair A B C) :=
  (Duet.pair (fun _ => rfl) : Duet (slot A B C) (.snd ..) (pair A B C)).symm

variable {A B C} {G : Geo finiteKit}
    {u : State G (A.prod C)} {v : State G ((A.prod B).prod C)}
    {t : ℝ}

lemma Borrow.joint (h : Borrow u v) :
    entropy (pair A B C) v = entropy (.snd ..) u := by
  obtain ⟨e,h⟩ := h
  have d := congrArg (entropy ((Piece.snd A C).prod (.all B))) h
  rwa [entropy_push_of _ (pair A B C) _ (fun a b => (e.injective.eq_iff).symm),
    entropy_prod, entropy_zero, add_zero] at d

lemma Borrow.low [Control G] (h : Borrow u v) (low : LowAll u 0) : LowAll v 0 := by
  obtain ⟨e,h⟩ := h
  exact (lowAll_push_iff _).mp (h.symm ▸ (low.tens (lowAll_zero _ _)))

lemma Borrow.dist_joint (h : Borrow u v) (ht : 0 ≤ t) (y : State G A) :
    dist (tap u t) (y ⊗ₑ anchor G C t) =
      dist (heat (pair A B C) v t) ((y ⊗ₑ anchor G B t) ⊗ₑ anchor G C t) := by
  obtain ⟨e,h⟩ := h
  set g := ((Gate.assoc A B C).trans ((Gate.refl A).prod e)).trans (Gate.assoc A C B).symm
  rw [← dist_push g (heat _ _ _), push_heat _ _ ((Piece.snd ..).prod (.all _))
      (fun _ _ => e.injective.eq_iff.symm), h, heat_prod, heat_all _ ht, zero_warm]
  unfold g
  rw [push_trans, push_trans, push_assoc, push_prod, push_refl, ← anchor_prod, push_anchor,
    anchor_prod, push_assoc_symm, dist_tens_tens_right]

variable [Control G] [Split G] [Duets]

lemma Borrow.struck (h : Borrow u v) (low : LowAll u 0) (hu : Struck u) :
    Struck v :=
  (((duet A B C).on v).both (entropy_nonpos _ (h.low low)) (entropy_nonpos _ (h.low low))
    (h.joint.trans hu)).1

lemma Borrow.still (h : Borrow u v) (low : LowAll u 0) (hu : Struck u) (ht : 0 ≤ t) :
    entropy (slot A B C) (tap v t) = 0 ∧
      heat (slot A B C) (tap v t) t = heat (pair A B C) v t :=
  ((duet A B C).on v).still ht (entropy_nonpos _ (h.low low)) (entropy_nonpos _ (h.low low))
    (h.joint.trans hu)

lemma Borrow.dist_still (h : Borrow u v) (low : LowAll u 0) (hu : Struck u) (ht : 0 ≤ t)
    (y : State G A) :
    dist (tap u t) (y ⊗ₑ anchor G C t) =
      dist (heat (slot A B C) (tap v t) t) ((y ⊗ₑ anchor G B t) ⊗ₑ anchor G C t) := by
  rw [(h.still low hu ht).2, h.dist_joint ht]

end Rest

variable {A B : Lab finiteKit} {D : ALab finiteKit} {G : Geo finiteKit}
    {x : State G D.lab} {y : State G (A.prod B)} {t : ℝ} {z : A → D} {w : (A.prod B) → D}

def Plus (D : ALab finiteKit) (z : A → D) (w : (A.prod B) → D) : Prop :=
  ∃ r : B → D, ∀ a b, w (a,b) = z a + r b

lemma Plus.borrow (h : Plus D z w) (x : State G D.lab) :
    Rest.Borrow (listen D z x) (listen D w x) := by
  obtain ⟨r,h⟩ := h
  refine ⟨(shear D ⟨r,True.intro⟩).trans (.swap ..), ?_⟩
  rw [← tile_iff_push, tile_tens, tile_listen, tile_listen]
  rw [show (0 : State G (A.prod B)) = 0 ⊗ₑ 0 from (zero_tens_zero ..).symm, tile_tens,
    mul_right_comm]
  have H : (fun i : (A × B) × D => i.2 + w i.1) =
      fun i => (i.2 + r i.1.2) + z i.1.1 := by
    funext ⟨⟨a,b⟩,d⟩
    dsimp only
    rw [h, add_assoc, add_comm (z a)]
  congr 3

variable [Control G] [Split G] [Duets]

lemma Heard.after (hy : Heard D w t x y) (h : Plus D z w)
    (low : LowAll x 0) (ht : 0 ≤ t) (hu : Struck (listen D z x)) :
    Struck y ∧ ∀ a : State G A, Heard D z t x a ↔ tap y t = a ⊗ₑ anchor G B t := by
  have hy' : tap _ _ = _ := hy
  constructor
  · have d := ((h.borrow x).still (low_listen z low) hu ht).1
    rwa [hy', Rest.slot, entropy_comp_fst] at d
  intro a
  rw [heard_iff, miss, (h.borrow x).dist_still (low_listen z low) hu ht, hy', Rest.slot,
    heat_comp_fst, dist_tens_tens_right, dist_eq_zero]

lemma Heard.indebted (hy : Heard D w t x y) (h : Plus D z w)
    (low : LowAll x 0) (ht : 0 ≤ t) (a : State G A) :
    miss D z t x a ≤ Real.sqrt (2 * t * (-entropy (.snd ..) y)) +
      dist (tap y t) (a ⊗ₑ anchor G B t) := by
  have hy' : tap _ _ = _ := hy
  let s := Rest.slot A B D.lab
  have c := ((Rest.duet A B D.lab).on (listen D w x)).gap ht
  rw [miss, (h.borrow x).dist_joint ht]
  apply (dist_triangle _ (heat s (tap (listen D w x) t) t) _).trans
  apply add_le_add
  · rw [dist_comm]
    apply Real.le_sqrt_of_sq_le
    apply c.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hy, Rest.slot, entropy_comp_fst]
    simpa using entropy_nonpos s (low_listen w low)
  · unfold s
    rw [hy', Rest.slot, heat_comp_fst, dist_tens_tens_right]

/-- If both experiments succeed, heating the added slot recovers the original. -/
lemma Heard.cash (hy : Heard D w t x y) (h : Plus D z w)
    (low : LowAll x 0) (ht : 0 ≤ t) {a : State G A} (ha : Heard D z t x a) :
    Struck y ∧ tap y t = a ⊗ₑ anchor G B t :=
  let ⟨d,f⟩ := hy.after h low ht (ha.struck ht)
  ⟨d,(f a).mp ha⟩

omit [Control G] [Split G] in
lemma entropy_le_after {a : State G A} (h : tap y t = a ⊗ₑ anchor G B t)
    {C : Lab finiteKit} (p : Piece A C) :
    entropy p a ≤ entropy (p.comp (.fst ..)) y := by
  have d : Duet (.snd A B) (p.comp (.fst ..)) (p.prod (.all B)) :=
    (Duet.pair (fun _ => rfl) : Duet (p.comp (.fst ..)) (.snd A B) (p.prod (.all B))).symm
  have e := (d.on y).mono t
  unfold tap at h
  rwa [h, entropy_comp_fst] at e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
