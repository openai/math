module
public import Mathlib.Algebra.QuadraticDiscriminant
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Ray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

theorem cs_of_quad {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c : K} (h : ∀ t, 2*t*a ≤ (t*t)*b + c) :
    a^2 ≤ b*c := by
  have q : discrim b (-(2*a)) c ≤ 0 := discrim_le_zero (fun t => by linarith only [h t])
  unfold discrim at q; linarith

namespace Ray

variable (X Y Z W : E.Ray)

theorem pair_comm : X.pair Y = Y.pair X := by pilot E; intro; exact Flag.pair_comm ..

@[simp] theorem pair_zero : X.pair 0 = 0 := by pilot E; intro; exact Flag.pair_zero ..
@[simp] theorem zero_pair : (0:E.Ray).pair X = 0 := by rw [pair_comm,pair_zero]

theorem pair_super : X.pair Z + Y.pair Z ≤ (X + Y).pair Z := by
  pilot E; intro; exact Flag.pair_superadd ..

theorem sum_pair : (X + Y).pair Y = X.pair Y + Y.energy := by
  pilot E; intro w; stage (X w) (Y w); intros; ring

theorem d2_formula : X.d2 Y = X.energy + Y.energy - 2 * X.pair Y := by
  pilot E; intro; exact Flag.d_sq_pair ..

theorem energy_add : (X + Y).energy = X.energy + Y.energy + 2 * X.pair Y := by
  pilot E; intro w; stage (X w) (Y w); intros; ring

theorem d2_comm : X.d2 Y = Y.d2 X := by rw [d2_formula,d2_formula,pair_comm]; ring
@[simp] theorem energy_zero : (0:E.Ray).energy = 0 := pair_zero _
@[simp] theorem d2_zero : X.d2 0 = X.energy := by simp [d2_formula]
@[simp] theorem zero_d2 : (0:E.Ray).d2 X = X.energy := by rw [d2_comm,d2_zero]
@[simp] theorem d2_self : X.d2 X = 0 := by rw [d2_formula,energy]; ring

@[trop_trigger d2] theorem d2_nonneg : 0 ≤ X.d2 Y := by pilot E; intro; exact sq_nonneg _
@[trop_trigger energy] theorem energy_nonneg : 0 ≤ X.energy := X.d2_zero ▸ (X.d2_nonneg 0)

theorem quad_cs :
    (X.pair Z + Y.pair W - X.pair W - Y.pair Z)^2 ≤ X.d2 Y * Z.d2 W := by
  apply cs_of_quad
  intro t
  pilot E
  intro w
  have h := (X w).pair_diff_cs (Y w) (Z w) (W w)
  have k := (Y w).pair_diff_cs (X w) (Z w) (W w)
  rw [Flag.d_comm (Y w)] at k
  rcases le_total 0 t with hp|hp
  · nlinarith only [mul_le_mul_of_nonneg_left h hp,
      sq_nonneg (t*(X w).d (Y w) - (Z w).d (W w))]
  · nlinarith only [mul_le_mul_of_nonneg_left k (neg_nonneg.mpr hp),
      sq_nonneg (t*(X w).d (Y w) + (Z w).d (W w))]

theorem pair_diff : (X.pair Z - Y.pair Z)^2 ≤ X.d2 Y * Z.energy := by
  simpa using X.quad_cs Y Z 0

theorem pair_diff' : (X.pair Y - X.pair Z)^2 ≤ X.energy * Y.d2 Z := by
  rw [X.pair_comm,X.pair_comm,mul_comm]; exact Y.pair_diff Z X

theorem cs : X.pair Y ^ 2 ≤ X.energy * Y.energy := by simpa using X.pair_diff 0 Y

theorem plus_comm : X + Y = Y + X := by pilot E; intro; exact Flag.plus_comm ..
@[simp] theorem plus_zero : X + 0 = X := by pilot E; intro w; stage (X w) (X w); simp
@[simp] theorem zero_plus : 0 + X = X := by rw [plus_comm,plus_zero]

theorem triangle : X.d2 Z ≤ 2*(X.d2 Y + Y.d2 Z) := by
  pilot E; intro w
  refine le_trans (pow_le_pow_left₀ ((X w).d_nonneg (Z w)) ((X w).d_triangle (Y w) (Z w)) _) ?_
  linarith only [sq_nonneg ((X w).d (Y w) - (Y w).d (Z w))]

theorem d2_bound : X.d2 Y ≤ 2*(X.energy + Y.energy) := by simpa using X.triangle 0 Y

theorem add_d2 : (X + Z).d2 (Y + W) ≤ 2*(X.d2 Y + Z.d2 W) := by
  pilot E; intro w
  refine le_trans (pow_le_pow_left₀ (Flag.d_nonneg ..) ((X w).d_add (Y w) (Z w) (W w)) _) ?_
  linarith only [sq_nonneg ((X w).d (Y w) - (Z w).d (W w))]

theorem ep_add : (X + Y).energy ≤ 2*(X.energy + Y.energy) := by
  simpa using X.add_d2 0 Y 0

theorem tr_sq : X.tr^2 ≤ X.energy := by
  rw [← mul_one X.energy]
  apply cs_of_quad
  intro t; pilot E; intro w; stage (X w) (X w)
  intro x y _ _
  linarith only [sq_nonneg (t.val*x-1)]

theorem tr_diff : (X.tr - Y.tr)^2 ≤ X.d2 Y := by
  rw [← mul_one (X.d2 Y)]
  apply cs_of_quad
  intro t; pilot E; intro w; stage (X w) (Y w)
  intro x y _ _
  linarith only [sq_nonneg (t.val*(x-y)-1)]

@[simp] theorem tr_add : (X + Y).tr = X.tr + Y.tr := by pilot E; intro; exact Flag.tr_add ..

@[simp] theorem tr_zero : (0:E.Ray).tr = 0 := by
  have := tr_add (0:E.Ray) 0; simpa using this

theorem sharp :
    (X + Y).d2 Z ≤
      X.energy + Y.energy + Z.energy + 2 * X.pair Y - 2 * X.pair Z - 2 * Y.pair Z := by
  rw [d2_formula,energy_add]
  trop only [X.pair_super Y Z]

theorem sharp_self :
    (X + Y).d2 Z ≤
      Z.d2 X + Y.energy + 2*(X.pair Y - Z.pair Y) := by
  rw [Z.d2_formula,Z.pair_comm X,Z.pair_comm Y]
  linarith only [X.sharp Y Z]

@[trop_unfold] def Near (p : G.R) (X Y : E.Ray) := X.d2 Y ≺ₐ[p] 1
@[trop_unfold] def Mild (p : G.R) (X : E.Ray) := X.energy ≼ₐ[p] 1

end Ray
scoped notation:50 a " ≈ᵣ[" p "] " b:50 => Ray.Near p a b
namespace Ray

variable {X Y Z W : E.Ray} {p q : G.R}

@[refl] theorem Near.refl (X : E.Ray) : X ≈ᵣ[p] X := by trop only [X.d2_self]

@[symm] theorem Near.symm (h : X ≈ᵣ[p] Y) : Y ≈ᵣ[p] X := by trop only [X.d2_comm Y,h]

theorem Near.trans (h : X ≈ᵣ[p] Y) (k : Y ≈ᵣ[p] Z) : X ≈ᵣ[p] Z := by
  trop only [X.triangle Y Z,h,k]

instance : Trans (Near (E := E) p) (Near p) (Near p) := ⟨Near.trans⟩

theorem Near.mono (h : X ≈ᵣ[p] Y) (g : q ≼ₐ[p] 1) : X ≈ᵣ[q] Y := by trop

theorem Near.add (h : X ≈ᵣ[p] Y) (k : Z ≈ᵣ[p] W) : X + Z ≈ᵣ[p] Y + W := by
  trop only [X.add_d2 Y Z W,h,k]

theorem near_zero : X ≈ᵣ[p] 0 ↔ X.energy ≺ₐ[p] 1 := by rw [Near,d2_zero]
theorem Mild.zero : (0:E.Ray).Mild p := by trop only [energy_zero (E := E)]

theorem Mild.add (h : X.Mild p) (k : Y.Mild p) : (X + Y).Mild p := by
  trop only [h,k,X.ep_add Y]

theorem Mild.pair (h : X.Mild p) (k : Y.Mild p) : X.pair Y ≼ₐ[p] 1 := by
  trop only [h,k,X.cs Y]

theorem Mild.near (h : X.Mild p) (k : X ≈ᵣ[p] Y) : Y.Mild p := by
  trop only [h,k.symm,Y.triangle X 0,X.d2_zero,Y.d2_zero]

theorem Near.pair_l (h : X ≈ᵣ[p] Y) (k : Z.Mild p) : X.pair Z =ₐ[p] Y.pair Z := by
  trop only [h,k,X.pair_diff Y Z]

theorem Near.pair_r (h : X ≈ᵣ[p] Y) (k : Z.Mild p) : Z.pair X =ₐ[p] Z.pair Y := by
  trop only [h,k,Z.pair_diff' X Y]

theorem Near.pair (h : X ≈ᵣ[p] Y) (k : Z ≈ᵣ[p] W) (a : X.Mild p) (b : Z.Mild p) :
    X.pair Z =ₐ[p] Y.pair W :=
  (h.pair_l b).trans (k.pair_r (a.near h))

theorem Near.energy (h : X ≈ᵣ[p] Y) (a : X.Mild p) : X.energy =ₐ[p] Y.energy :=
  h.pair h a a

theorem Near.tr (h : X ≈ᵣ[p] Y) : X.tr =ₐ[p] Y.tr := by trop only [h,X.tr_diff Y]

theorem Near.d2 (h : X ≈ᵣ[p] Y) (k : Z ≈ᵣ[p] W) (a : X.Mild p) (b : Z.Mild p) :
    X.d2 Z =ₐ[p] Y.d2 W := by
  rw [d2_formula,d2_formula]
  trop only [h.energy a,k.energy b,h.pair k a b]

variable (X Y) (a : ℝˢ) (m : G.Mod a)

@[simp] theorem scale_add : (X + Y).scale a m = X.scale a m + Y.scale a m := by
  pilot E; intro; exact Flag.scale_add ..

@[simp] theorem zero_scale : (0:E.Ray).scale a m = 0 := by
  pilot E; intro w
  exact Flag.zero_scale

theorem scale_pair : (X.scale a m).pair Y = max (G.res a) 0 * X.pair Y := by
  pilot E; intro; exact Flag.scale_pair ..

theorem scale_d2 :
    (X.scale a m).d2 (Y.scale a m) = max (G.res a) 0 ^ 2 * X.d2 Y := by
  pilot E; intro; rw [Flag.d_scale,mul_pow]

theorem scale_energy : (X.scale a m).energy = max (G.res a) 0 ^ 2 * X.energy := by
  simpa using X.scale_d2 0 a m

variable {X Y}

theorem Near.scale (h : X ≈ᵣ[p] Y) (b : G.res a ≼ₐ[p] 1) :
    X.scale a m ≈ᵣ[p] Y.scale a m := by trop only [h,b,X.scale_d2 Y a m]

theorem Mild.scale (h : X.Mild p) (b : G.res a ≼ₐ[p] 1) : (X.scale a m).Mild p := by
  trop only [h,b,X.scale_energy a m]

end Ray
