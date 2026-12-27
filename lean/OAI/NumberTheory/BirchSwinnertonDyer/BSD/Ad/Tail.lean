module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.DCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# Excess displacement and tails

Directed excess `spill s x y` is the L² norm of the amount by which
x exceeds y+s. Here we take the maximum of the forward and reverse
excesses as our tail observable. We do not need full convolution for
tensor lower bounds: one-sided clipping and the Pythagorean identities
give a short proof.

We also relate these quantities to gates which carry a strictly
negative-cost error. Clipping works in interval about any point
where the residual gate forces a downward shift; thus it will apply
without change in the presence of spectators.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row H2 _root_.Filter Filter Topology

namespace Cloud

variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {s t : ℝ}

@[expose] def spill (s : ℝ) (x y : Cloud e A) :=
  dist (shift s y) (shift s y ⊔ x)

lemma spill_inf (s : ℝ) (x y : Cloud e A) :
    spill s x y = dist x (x ⊓ shift s y) :=
  (near _ _).dist_eq

lemma spill_nonneg (s : ℝ) (x y : Cloud e A) : 0 ≤ spill s x y :=
  dist_nonneg

lemma spill_le (hs : 0 ≤ s) (x y : Cloud e A) : spill s x y ≤ dist x y := by
  rw [spill_inf]
  exact dist_inf_nearest _ (le_shift_self hs _)

lemma spill_triangle (s t : ℝ) (x y z : Cloud e A) :
    spill (s+t) x z ≤ spill s x y + spill t y z := by
  rw [spill_inf]
  let v := x ⊓ shift s y
  apply (dist_inf_nearest _ (inf_le_right (a:=v))).trans
  refine (dist_triangle _ v _).trans (add_le_add (spill_inf ..).ge ?_)
  rw [← spill_inf]
  refine (dist_sup_nearest _ (inf_le_right.trans (le_sup_right (a:=shift (s+t) z)))).trans ?_
  rw [←shift_shift, ←shift_sup, dist_shift_shift]
  exact le_rfl

lemma dist_sq_spill (x y : Cloud e A) :
    dist x y ^ 2 = spill 0 x y ^ 2 + spill 0 y x ^ 2 := by
  rw [spill_inf,spill,shift_zero,shift_zero,(near x y).pyth]

lemma spill_fall (hs : 0 ≤ s) (x y : Cloud e A) :
    spill 0 x y ^ 2 ≤ spill s x y ^ 2 + 2 * s * gap x y := by
  rcases eq_or_lt_of_le hs with h|h
  · simp [←h]
  obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope (fun s => spill s x y ^ 2)
    (fun s => -2 * gap x (shift s y)) h
    (fun s _ => (deriv_dist_sq_sup _ _ _).continuousAt.continuousWithinAt)
    (fun s _ => deriv_dist_sq_sup ..)
  simp only [sub_zero] at H
  replace H := (eq_div_iff h.ne').mp H
  linarith only [H, mul_le_mul_of_nonneg_left
    (gap_mono (le_refl x) (le_shift_self ht.1.le y)) hs]

lemma spill_act (g : Gate e A B) (s : ℝ) (x y : Cloud e A) :
    spill s (x.act g.change) (y.act g.change) = spill s x y := by
  unfold spill
  rw [←act_shift g.ready, ←act_sup g.ready, dist_act g.ready]

lemma spill_ten (s : ℝ) (x y : Cloud e A) (u : Cloud e B) :
    spill s (x ⊗ₛ u) (y ⊗ₛ u) = spill s x y := by
  unfold spill
  rw [← shift_ten, ← sup_ten, dist_ten_right]

lemma spill_shift (s t : ℝ) (x y : Cloud e A) :
    spill s (shift t x) (shift t y) = spill s x y := by
  unfold spill
  rw [shift_shift,add_comm s t,←shift_shift, ← shift_sup,dist_shift_shift]

lemma spill_le_ten_aux [HasConv e] (x y : Cloud e A) (u v : Core e B) :
    spill 0 x y ≤ spill 0 (x ⊗ₛ u.val) (y ⊗ₛ v.val) := by
  have h := dist_sq_spill (x ⊗ₛ u.val) (y ⊗ₛ v.val)
  rw [dist_sq_ten, dist_sq_spill x y] at h
  have k : spill 0 (y ⊗ₛ v.val) (x ⊗ₛ u.val) ^ 2 ≤
      dist (y ⊗ₛ v.val) ((y ⊓ x) ⊗ₛ u.val) ^ 2 := by
    rw [spill_inf,shift_zero]
    exact pow_le_pow_left₀ dist_nonneg (dist_inf_nearest _ (ten_mono inf_le_right le_rfl)) _
  rw [dist_sq_ten, dist_comm v.val] at k
  have : spill 0 y x = dist y (y ⊓ x) := by rw [spill_inf, shift_zero]
  rw [this] at h
  simp only [Core.vol_val, sub_self, mul_zero, add_zero] at h k
  exact le_of_sq_le_sq (by linarith only [h,k]) (spill_nonneg ..)

theorem spill_le_ten [HasConv e] (s : ℝ) (x y : Cloud e A) (u v : Core e B) :
    spill s x y ≤ spill s (x ⊗ₛ u.val) (y ⊗ₛ v.val) := by
  simpa [spill] using spill_le_ten_aux x (shift s y) u v

/-! ## Carrying a negative residual -/

variable {x y : Cloud e A} {g : Gate e A A}

private lemma repulse (hs : 0 < s) (h : x ≤ y ⊔ shift (-s) x) : x ≤ y := by
  have t : Tendsto (fun n : ℕ => (n:ℝ) * s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hs
  refine ge_of_tendsto' ((near x y).tendsto_sup.comp t) fun n => ?_
  change x ≤ y ⊔ shift (-(↑n*s)) x
  induction n with
  | zero => simp
  | succ n ih =>
    refine h.trans (sup_le le_sup_left ?_)
    refine (shift_mono le_rfl ih).trans ?_
    rw [shift_sup,shift_shift]
    refine sup_le_sup (shift_le_self (by linarith) _) ?_
    apply shift_mono _ le_rfl
    push_cast; exact (by ring : _ = _).le

private lemma residual_upper (h : x.Carry (g.mat - 1) x) : x.act g.change ≤ x := by
  apply (carry_act_iff g.ready).mp
  simpa [Gate.mat] using h.add .one

/-- At any point where the residual gate has strictly negative
carrying cost, the gate acts as identity. -/
lemma residual_fix (hs : 0 < s) (h : x.Carry (g.mat - 1) (shift (-s) x)) :
    x.act g.change = x := by
  refine le_antisymm (residual_upper (h.mono le_rfl ?_)) (repulse hs ?_)
  · exact shift_le_self (by linarith) _
  · have hy : x.Carry g.mat (x.act g.change) := (Matches.act g.ready x).fwd
    rw [←carry_one]
    convert (hy.mono le_rfl (le_sup_left (b:=shift (-s) x))).add
      (h.neg.mono le_rfl le_sup_right) using 1
    abel

lemma residual_box (hs : 0 < s) (h : x.Carry (g.mat - 1) (shift (-(2*s)) x))
    (hl : shift (-s) x ≤ y) (hu : y ≤ shift s x) : y.act g.change = y := by
  have hc := vol_act g.ready x
  rw [residual_fix (by positivity) h] at hc
  have f : y.act g.change ≤ y := residual_upper ((h.shift s).mono hu (by
    rwa [shift_shift, show s + -(2*s) = -s by ring]))
  by_contra ne
  have v := vol_strictMono (lt_of_le_of_ne f ne)
  rw [vol_act g.ready] at v
  linarith only [hc,v]

lemma residual_displacement (hs : 0 < s) (h : x.Carry (g.mat - 1) (shift (-(2*s)) x))
    (y : Cloud e A) :
    dist (y.act g.change) y ≤ 2 * (spill s x y + spill s y x) := by
  let v := y ⊔ shift (-s) x
  let w := v ⊓ shift s x
  have f : w.act g.change = w :=
    residual_box hs h (le_inf le_sup_right (shift_mono (by linarith) le_rfl)) inf_le_right
  have d : dist y w ≤ spill s x y + spill s y x := by
    rw [add_comm, spill_inf]
    refine (dist_triangle _ (y ⊓ shift s x) _).trans (add_le_add le_rfl ?_)
    refine (dist_inf_right_le y v _).trans ?_
    rw [← dist_shift_shift s]
    simp [v,spill]
  rw [two_mul]
  refine (dist_triangle _ w _).trans (add_le_add ?_ (by rwa [dist_comm]))
  rwa [← f,dist_act g.ready]

end Cloud

/-! ## Symmetric tails (volume zero) -/

namespace Core

open Cloud

variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {s t : ℝ} {g : Gate e A A}

@[expose] def tail (s : ℝ) (x y : Core e A) :=
  max (spill s x.val y.val) (spill s y.val x.val)

lemma spill_le_tail (s : ℝ) (x y : Core e A) :
    spill s x.val y.val ≤ tail s x y := le_max_left ..

lemma tail_nonneg (s : ℝ) (x y : Core e A) : 0 ≤ tail s x y :=
  (spill_nonneg ..).trans (spill_le_tail ..)

lemma tail_comm (s : ℝ) (x y : Core e A) : tail s x y = tail s y x := max_comm ..

lemma tail_triangle (s t : ℝ) (x y z : Core e A) :
    tail (s+t) x z ≤ tail s x y + tail t y z := by
  refine max_le ((spill_triangle ..).trans (add_le_add (spill_le_tail ..)
    (spill_le_tail ..))) ?_
  rw [add_comm s, add_comm (tail ..)]
  exact (spill_triangle ..).trans (add_le_add (le_max_right ..) (le_max_right ..))

lemma tail_le (hs : 0 ≤ s) (x y : Core e A) : tail s x y ≤ dist x y :=
  max_le (spill_le hs ..) (by rw [dist_comm]; exact spill_le hs ..)

lemma gap_swap (x y : Core e A) : gap x.val y.val = gap y.val x.val := by
  simpa [sub_eq_zero] using gap_sub_gap x.val y.val

lemma dist_sq_tail_le (hs : 0 ≤ s) (x y : Core e A) :
    dist x y ^ 2 ≤ 2 * tail s x y ^ 2 + 4 * s * gap x.val y.val := by
  rw [← dist_val, dist_sq_spill]
  have h := spill_fall hs x.val y.val
  have h' := spill_fall hs y.val x.val
  rw [gap_swap] at h'
  have k := pow_le_pow_left₀ (spill_nonneg ..) (spill_le_tail s x y) 2
  have k' := pow_le_pow_left₀ (spill_nonneg ..) (spill_le_tail s y x) 2
  rw [tail_comm] at k'
  linarith only [h,h',k,k']

private lemma tail_sub (s : ℝ) (x y x' y' : Core e A) :
    tail s x y - tail s x' y' ≤ dist x x' + dist y y' := by
  have h := tail_triangle s 0 x y' y
  have k := tail_triangle 0 s x x' y'
  rw [add_zero] at h
  rw [zero_add] at k
  rw [dist_comm y]
  linarith only [h,k,tail_le le_rfl x x',tail_le le_rfl y' y]

lemma tail_lip (s : ℝ) (x y x' y' : Core e A) :
    |tail s x y - tail s x' y'| ≤ dist x x' + dist y y' := by
  refine abs_sub_le_iff.mpr ⟨tail_sub .., ?_⟩
  rw [dist_comm x,dist_comm y]
  exact tail_sub ..

lemma tail_act (g : Gate e A B) (s : ℝ) (x y : Core e A) :
    tail s (x.act g) (y.act g) = tail s x y := by
  simp [tail,val_act,spill_shift, spill_act]

lemma tail_perm (r : Reindex A B) (s : ℝ) (x y : Core e A) :
    tail s (r ◂ₛ x) (r ◂ₛ y) = tail s x y := tail_act ..

lemma tail_ten_right (s : ℝ) (x y : Core e A) (u : Core e B) :
    tail s (x ⊗ₛ u) (y ⊗ₛ u) = tail s x y := by simp [tail,spill_ten]

lemma tail_le_ten [HasConv e] (s : ℝ) (x y : Core e A) (u v : Core e B) :
    tail s x y ≤ tail s (x ⊗ₛ u) (y ⊗ₛ v) :=
  max_le_max (spill_le_ten ..) (spill_le_ten ..)

theorem residual_displacement {x : Core e A} (hs : 0 < s)
    (h : x.val.Carry (g.mat - 1) (shift (-(2*s)) x.val))
    (y : Core e A) :
    dist (y.act g) y ≤ 4 * tail s x y := by
  have t := core_lipschitz.dist_le_mul (y.val.act g.change) y.val
  rw [core_val, NNReal.coe_one, one_mul] at t
  refine t.trans ((Cloud.residual_displacement hs h ..).trans ?_)
  have u := spill_le_tail s y x
  rw [tail_comm] at u
  linarith only [spill_le_tail s x y,u]

theorem residual_tensor (hs : 0 < s)
    (h : e.Cost (g.mat - 1) (-(2*s)))
    (u : Core e B) (x : Core e (A*B)) :
    dist (x.act (g.kron (.refl B))) x ≤ 4 * tail s ((0 : Core e A) ⊗ₛ u) x := by
  refine residual_displacement hs ?_ _
  rw [val_ten,val_zero,Gate.mat_kron,Gate.mat_refl,← shift_ten]
  convert (Carry.cost .refl h).kron (Carry.one (X:=u.val)) using 1
  simp [sub_eq_add_neg,Mat.add_kron]

end Core
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
