module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Page.Post
import OAI.NumberTheory.Langlands.BlochKato.Joint.Visibility

/-!
# A sheet with one nonpositive axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint.Page

open Section Filter Topology

variable {D : DivSys} {F : Fam D} [F.Sound] {x y : F.Generic}
variable {i : Bool} {P : Page x y}

/-- All bills nonpositive on the axis. -/
def Low (P : Page x y) (i : Bool) : Prop :=
  ∀ z, P.house.good z → (P.lot i).bill z ≤ 0

namespace Low
variable (h : P.Low i)
include h

lemma vanish {a} (n : a < 0) (b) : P.hilb (wp i a b) = 0 :=
  P.dispatch.vanishes ⊥ i a b (fun z v => by
    have p : 0 ≤ (P.lot i).bill z + a * rk z := v.1.nonneg
    by_contra k
    have r := rk_strictMono (lt_of_le_not_ge bot_le k)
    rw [rk_bot] at r
    linarith [h z v.1.good, mul_neg_of_neg_of_pos n r])

lemma bound (a b) :
    P.hilb (wp i a b) ≤ ENNReal.ofReal (max a 0 * (P.lot (!i)).call.A b) := by
  have t : Continuous (fun e => ENNReal.ofReal (e * (P.lot (!i)).call.A b)) :=
    ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const)
  apply ge_of_tendsto (t.continuousWithinAt (s := Set.Ioi (max a 0)) (x := max a 0))
  filter_upwards [self_mem_nhdsWithin] with e (k : max a 0 < e)
  obtain ⟨ae,pos⟩ := max_lt_iff.mp k
  simpa only [h.vanish (sub_neg.mpr ae),zero_add,← (P.echo _).call]
    using P.dispatch.hilb_step i a b pos.le

lemma finite (w) : P.hilb w < ⊤ :=
  wp_eta i w ▸ (h.bound _ _).trans_lt ENNReal.ofReal_lt_top

lemma ratio (a b) :
    (P.hilb (wp i a b)).toReal ≤ max a 0 * (P.lot (!i)).call.A b :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.bound a b)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (le_max_right ..) (Call.nonneg _ _)))

lemma ask_le (t) {z} (g : P.house.good z) :
    (P.lot i).ask t z ≤ max t 0 * rk z :=
  add_le_of_nonpos_left (h z g) |>.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (rk_nonneg _))

lemma call_le (t) : (P.lot i).call.A t ≤ max t 0 * (rk y - rk x) := by
  apply Lot.call_le
  intro z g
  refine (h.ask_le _ g).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right ..))
  rw [RankIcc.rk_eq]
  exact sub_le_sub (rk_mono z.upper) le_rfl

lemma vol_bound (k : P.Low (!i)) (w) :
    (P.hilb w).toReal ≤ vol w * (rk y - rk x) := by
  conv_lhs => rw [← wp_eta i w]
  rw [vol_eq i, mul_assoc]
  exact (h.ratio ..).trans (mul_le_mul_of_nonneg_left (k.call_le _) (le_max_right ..))

lemma monotone (a) :
    Monotone (fun b => max a 0 * (P.lot (!i)).call.A b - (P.hilb (wp i a b)).toReal) := by
  intro b c bc
  dsimp only
  suffices (P.hilb (wp i a c)).toReal - (P.hilb (wp i a b)).toReal ≤
      max a 0 * (P.lot (!i)).call.A c - max a 0 * (P.lot (!i)).call.A b by linarith
  let H t := (P.hilb (wp i a t)).toReal
  let C := (P.lot (!i)).call
  have pos : 0 ≤ max a 0 := le_max_right ..
  have v (t d) (p : 0 < d) : H t - H (t-d) ≤ max a 0 * (C.A (t+d) - C.A t) := by
    have q : P.hilb (wp i a t) ≤ P.hilb (wp i a (t-d)) +
        ENNReal.ofReal (max a 0 * (C.A (t+d) - C.A t)) := by
      nth_rw 2 [← sub_zero a]
      apply P.dispatch.step ⊥ _ _ _ le_rfl p.le
      intro z g
      rw [zero_mul,add_zero]
      calc
        _ ≤ d * (max a 0 * rk z) := mul_le_mul_of_nonneg_left (h.ask_le _ g.1.good) p.le
        _ ≤ _ := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (g.2.secant p.le) pos
    have q' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(h.finite _).ne,ENNReal.ofReal_ne_top⟩) q
    rw [ENNReal.toReal_add (h.finite _).ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal
      (mul_nonneg pos <| sub_nonneg.mpr <| C.mono <| le_add_of_nonneg_right p.le)] at q'
    exact sub_le_iff_le_add'.mpr q'
  have k := mesh_parts (H := H) (F := fun _ => 0) bc continuous_const C.continuous
    0 (max a 0) 0 (fun t d hd _ _ => by simpa using v t d hd)
  simpa using k

end Low

end OAI.NumberTheory.Langlands.BlochKato.Joint.Page
