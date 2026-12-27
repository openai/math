module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad




open CAT Info
namespace World.Sky
variable {S : World} {X Y Z : Type}
  [Finite X] [Finite Y] [Finite Z] {l u t : ℝ}

section
variable [Nonempty X] {x : S.Sky X} {i : Equiv.Perm X} {A : Type} (f : X → A)

/-- Nearby partitions give inexpensive control moved along the ray. -/
theorem Quiet.wobble_flow_le (h : x.Quiet i) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).wobble i ≤
      t * dist (S.lamp (fun a => f (i a))) (S.lamp f) := by
  rw [wobble]
  conv_lhs => lhs; rw [← h]
  rw [← perm_flow_pre,dist_perm]
  exact Direction.dist_flow_le _ _ _ ht

/-- Squared-cost "shear test" in abstract form. -/
theorem Quiet.wobble_flow_sq (h : x.Quiet i) (ht : 0 ≤ t) :
    let y := (S.lamp f).flow x t
    y.wobble i ^ 2 ≤ 2*t*(y.h (fun a => f (i a)) - y.h f) := by
  have k := (i ◂ₛ (S.lamp f).flow x t).prox_h x f ht
  have d : dist (i ◂ₛ (S.lamp f).flow x t) x = t * (S.lamp f).speed := by
    rw [dist_comm]
    conv_lhs => lhs; rw [← h]
    rw [dist_perm,(S.lamp f).dist_flow x ht]
  dsimp only
  rw [wobble,dist_comm,h_flow _ _ ht]
  rw [d,mul_pow,speed_lamp_sq,h_perm] at k
  linear_combination k

/-- Control plane: flow from lower to upper temperature. -/
theorem Supplies.rare [Nonempty Y] {f : X → A}
    (h : x.Supplies f l) (g : A → Equiv.Perm Y) (e : l ≤ u) :
    (x ⊗ₛ S.beacon Y u).wobble (control fun a => g (f a)) ≤
      2*(u-l) * √(shannon f) := by
  have r : (x ⊗ₛ S.beacon Y l).Quiet (control fun a => g (f a)) := h g
  have k := r.wobble_flow_le Prod.snd (sub_nonneg.mpr e)
  rw [flow_snd _ _ (sub_nonneg.mpr e), shift_beacon,sub_add_cancel] at k
  refine k.trans ((mul_le_mul_of_nonneg_left (S.dist_lamp_control f g) (sub_nonneg.mpr e)).trans ?_)
  exact le_of_eq (by ring)

end
section
variable [Nonempty X] [AddCommGroup Y]
variable {x : S.Sky X} {y : S.Sky Y} {f : X → Y}

theorem Supplies.shear (h : x.Supplies f l) (k : y.Upper u) (e : l ≤ u) :
    x.disp f y ^ 2 ≤ 2*(u-l) * x.defect f y := by
  have k' := (upper_shift (-(u-l))).mpr k
  rw [show u + -(u-l) = l by ring] at k'
  have r := Quiet.wobble_flow_sq Prod.snd (h.push k') (sub_nonneg.mpr e)
  dsimp only at r
  rw [flow_snd _ _ (sub_nonneg.mpr e), shift_shift_neg,h_snd,sub_neg_eq_add] at r
  exact r

theorem Lower.shear (h : x.Lower l) (k : y.Upper u) (f : X → Y) (e : l ≤ u) :
    x.disp f y ^ 2 ≤ 2*(u-l) * x.defect f y :=
  (h.supplies f).shear k e

theorem Supplies.push_iff (h : x.Supplies f l) (k : y.Upper u) :
    x.Push f y ↔ x.defect f y = 0 := by
  refine ⟨fun p => p.defect, fun p => ?_⟩
  rcases le_total l u with e|e
  · have a := h.shear k e
    rw [p,mul_zero] at a
    exact push_of_nonpos ((sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _))).le)
  · exact h.push (k.weaken e)

end

section
variable [AddCommGroup X] [AddCommGroup Y]
variable {x : S.Sky X} {y : S.Sky Y}

theorem Caps.shear (h : x.Caps l u) (k : y.Caps l u) (f : X → Y) :
    x.disp f y ^ 2 ≤ 2*(u-l) * x.defect f y :=
  h.lower.shear k.upper f h.le

theorem Capped.push_iff (h : x.Capped) (k : y.Capped) (f : X → Y) :
    x.Push f y ↔ x.defect f y = 0 := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact (h.lower.supplies f).push_iff k.upper

theorem Lower.gap_zero (h : x.Lower l) : (S.beacon X l).gap x = 0 :=
  (lower_iff_push.mp h).defect

theorem Upper.gap_zero (h : x.Upper u) : x.gap (S.beacon X u) = 0 :=
  (upper_iff_push.mp h).defect

theorem Lower.gap_eq (h : x.Lower l) : x.gap (S.beacon X l) = x.len - l * bits X := by
  simpa [h.gap_zero] using x.gap_sub (S.beacon X l)

theorem Upper.gap_eq (h : x.Upper u) : (S.beacon X u).gap x = u * bits X - x.len := by
  simpa [h.gap_zero] using (S.beacon X u).gap_sub x

theorem Lower.le_len (h : x.Lower l) : l * bits X ≤ x.len := by
  rw [← sub_nonneg, ← h.gap_eq]
  exact gap_nonneg ..

theorem Upper.len_le (h : x.Upper u) : x.len ≤ u * bits X := by
  rw [← sub_nonneg, ← h.gap_eq]
  exact gap_nonneg ..

theorem gap_beacon (a b : ℝ) :
    (S.beacon X a).gap (S.beacon X b) = max (a-b) 0 * bits X := by
  rcases le_total a b with h | h
  · rw [(lower_beacon h).gap_zero,max_eq_right (by linarith),zero_mul]
  · rw [(lower_beacon h).gap_eq,max_eq_left (by linarith),len_beacon]
    ring

theorem Capped.lower_iff (h : x.Capped) :
    x.Lower l ↔ (S.beacon X l).gap x = 0 := by
  rw [lower_iff_push]
  exact h.push_iff (capped_beacon _) id


theorem Capped.upper_iff (h : x.Capped) :
    x.Upper u ↔ x.gap (S.beacon X u) = 0 := by
  rw [upper_iff_push]
  exact (capped_beacon _).push_iff h id

end


section
variable [AddCommGroup X]

private theorem ray_step {A V : Type} [Finite V] [Nonempty V]
    (i : Equiv.Perm V) (p q : S.Sky V) (f : V → A) (hi : q.Quiet i) (ht : 0 ≤ t) :
    let r := (S.lamp f).flow q t
    dist (i ◂ₛ p) r ^ 2 ≤
      dist p q ^ 2 + 2*t*(p.h (fun a => f (i a)) - r.h f) - t^2 * shannon f := by
  dsimp only
  have e : dist (i ◂ₛ p) q = dist p q := by
    conv_lhs => rhs; rw [← hi]
    rw [dist_perm]
  have h := (i ◂ₛ p).prox_h q f ht
  rw [e,h_perm] at h
  rw [h_flow _ _ ht]
  linear_combination h

theorem two_ray (x y : S.Sky X) {z w : S.Sky X}
    (h : z.Push id w) (k : w.Push id (z.shift (-t))) (ht : 0 ≤ t) :
    dist y z ^ 2 + dist (Equiv.neg X ◂ₛ x) w ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2 + 2*t*x.gap y := by
  let i := shear (@id X)
  let j := (shearL (@id X)).symm
  let p := x ⊗ₛ y
  have hf : (z.shift (-t) ⊗ₛ w).Quiet j :=
    Quiet.symm ((quiet_controlL ..).mpr k)
  have e₁ : dist (j ◂ₛ i ◂ₛ p) (z ⊗ₛ w) ^ 2 =
      dist y z ^ 2 + dist (Equiv.neg X ◂ₛ x) w ^ 2 := by
    have eq : i ◂ₛ j ◂ₛ i ◂ₛ p = y ⊗ₛ (Equiv.neg X ◂ₛ x) := by
      unfold p
      dance
      simp [i,j]
    rw [← dist_perm i,show i ◂ₛ (z ⊗ₛ w) = z ⊗ₛ w from h,eq,dist_sq_ten]
  have e₂ : (i ◂ₛ p).h (fun a => (j a).1) = -y.len := by
    rw [h_perm,← h_snd x]
    simp [i,j,p]
  have e₃ : p.h (fun a => (i a).2) = x.gap y - x.len := by
    rw [← h_diff_eq]
    apply h_congr
    intro a b
    rw [← neg_inj]
    simp [i]
  have a := ray_step i p _ Prod.snd ((push_shift z w id (-t)).mpr h) ht
  have b := ray_step j (i ◂ₛ p) _ Prod.fst hf ht
  dsimp only at a b
  rw [flow_snd _ _ ht,shift_shift_neg,e₃,h_snd,shannon_proj_snd,
    ← shift_ten, dist_shift_sq,len_ten,bits_prod] at a
  rw [flow_fst _ _ ht,shift_shift_neg,e₂,h_fst,shannon_proj_fst,e₁] at b
  unfold p at a b
  rw [dist_sq_ten,len_ten] at a
  linear_combination a + b

variable {x y z : S.Sky X}

theorem Caps.two_ray (h : z.Caps l u) (x y : S.Sky X) :
    dist y z ^ 2 + dist x (S.beacon X l) ^ 2 ≤
      dist x z ^ 2 + dist y (S.beacon X l) ^ 2 + 2*(u-l)*x.gap y := by
  have hu := (upper_shift (-(u-l))).mpr h.upper
  rw [show u + -(u-l) = l by ring] at hu
  have e := Sky.two_ray x y (lower_iff_push.mp h.lower) (upper_iff_push.mp hu)
    (sub_nonneg.mpr h.le)
  rw [show dist (Equiv.neg X ◂ₛ x) (S.beacon X l) =
    dist x (S.beacon X l) by
      conv_lhs => rhs; rw [← S.perm_beacon (Equiv.neg X)]
      rw [dist_perm]] at e
  exact e

theorem Caps.dist_sq (hx : x.Caps l u) (hy : y.Caps l u) :
    dist x y ^ 2 ≤ (u-l) * (x.gap y + y.gap x) := by
  have a := hx.two_ray x y
  have b := hy.two_ray y x
  rw [dist_self, dist_comm y x] at a
  rw [dist_self] at b
  linear_combination a/2+b/2

theorem Caps.change_sq (hx : x.Caps l u) (hy : y.Caps l u) (hz : z.Caps l u) :
    |dist x z ^ 2 - dist y z ^ 2| ≤ 2*(u-l) * (x.gap y + y.gap x) := by
  have a := hx.two_ray x y
  have b := hy.two_ray y x
  rw [dist_self, dist_comm y x] at a
  rw [dist_self] at b
  exact abs_le.mpr (by constructor <;> linarith only [a,b,hz.two_ray x y,hz.two_ray y x,sq_nonneg (dist x y)])


theorem Caps.dist_cold_sq (hx : x.Caps l u) :
    dist x (S.beacon X l) ^ 2 ≤ (u-l) * (x.len - l*bits X) := by
  have e := hx.dist_sq (caps_beacon le_rfl hx.le)
  rwa [hx.lower.gap_zero,hx.lower.gap_eq,add_zero] at e

theorem Caps.dist_hot_sq (hx : x.Caps l u) :
    dist x (S.beacon X u) ^ 2 ≤ (u-l) * (u*bits X - x.len) := by
  have e := hx.dist_sq (caps_beacon hx.le le_rfl)
  rwa [hx.upper.gap_zero,hx.upper.gap_eq,zero_add] at e

/-- The squared radius to midpoint temperature never exceeds
that of either endpoint. -/
theorem Caps.radius (hx : x.Caps l u) :
    dist x (S.beacon X ((l+u)/2)) ^ 2 ≤ ((u-l)/2)^2 * bits X := by
  rw [show (l+u)/2 = (u-l)/2 + l by ring,← shift_beacon,dist_shift_sq,len_beacon]
  linear_combination hx.dist_cold_sq

theorem Caps.diam (hx : x.Caps l u) (hy : y.Caps l u) :
    dist x y ≤ (u-l) * √(bits X) := by
  have h {w : S.Sky X} (hw : w.Caps l u) :
      dist w (S.beacon X ((l+u)/2)) ≤ ((u-l)/2)*√(bits X) := by
    have k := sub_nonneg.mpr hw.le
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (bits_nonneg _)]
    exact hw.radius
  linear_combination dist_triangle_right x y (S.beacon X ((l+u)/2)) + h hx + h hy

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
