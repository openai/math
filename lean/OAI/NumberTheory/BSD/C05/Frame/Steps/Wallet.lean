module
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI
public import OAI.NumberTheory.BSD.C05.Frame.Opening
import Mathlib.Algebra.Order.BigOperators.Expect
import OAI.NumberTheory.RankCircuits.Cash

open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.GFrame
open Paints

namespace Studio
variable (T : Studio)

def charge (xs : List T.F) (y : T.F) : ℝ :=
  (xs.map fun x => pair x y).sum

def cost (X : T.P.Swatch) (xs : List T.F) (y : T.F) : ℝ :=
  T.D y X + T.charge xs y

def obj (X : T.P.Swatch) (xs : List T.F) (y : T.F) : ℝ :=
  2 * T.cost X xs y - size y ^ 2

def okList (xs : List T.F) : Prop := ∀ x ∈ xs, T.ok x

def guaranty (X Y : T.P.Swatch) (xs : List T.F) : ℝ :=
  T.e X Y + (xs.map fun x => T.D x Y).sum

/-- Support, attainment and Euler bound in ungraded studios. -/
class Wallet : Prop where
  zero_ok (T : Studio) : T.ok 0
  q_nil (T : Studio) (X : T.P.Swatch) : T.q X [] = T.G X
  q_ok (T : Studio) {X : T.P.Swatch} {xs : List T.F} :
    0 ≤ X → T.okList xs → T.ok (T.q X xs)
  q_hit (T : Studio) {X : T.P.Swatch} {xs : List T.F} :
    0 ≤ X → T.okList xs → T.cost X xs (T.q X xs) = size (T.q X xs)^2
  q_support (T : Studio) {X : T.P.Swatch} {xs : List T.F} {y : T.F} :
    0 ≤ X → T.okList xs → T.ok y → T.cost X xs y ≤ pair (T.q X xs) y
  q_guaranty (T : Studio) {X Y : T.P.Swatch} {xs : List T.F} :
    0 ≤ X → T.okList xs → 0 ≤ Y → T.guaranty X Y xs ≤ T.D (T.q X xs) Y

export Wallet (zero_ok q_nil q_ok q_hit q_support q_guaranty)

/-- One root refinement. -/
def Play (X : T.P.Swatch) (xs : List T.F) (ε : ℝ) : Prop :=
  ∃ (t : T.State) (H : T.F) (z : t.Z),
    T.ok H ∧ t.push H = t.mark z ∧
    (∀ y, pair (t.push H) (t.push y) = pair H y) ∧
    size (t.q X (xs.map t.push))^2 ≤ T.obj X xs H + ε

namespace State

/-- One refinement from a state. -/
def Play {T : Studio} (s : T.State) (X : T.P.Swatch) (xs : List s.F) (ε : ℝ) : Prop :=
  ∃ (t : T.State) (r : Travel s t) (H : s.F) (z : t.Z),
    s.ok H ∧ r.move H = t.mark z ∧
    (∀ y, pair (r.move H) (r.move y) = pair H y) ∧
    size (t.q X (xs.map r.move))^2 ≤ s.here.obj X xs H + ε

end State

/-- Window refinement for the positive definite perturbation.
One can take `Y = I`. -/
class Dial : Prop where
  root (T : Studio) {X : T.P.Swatch} {xs : List T.F} :
    0 ≤ X → T.okList xs →
      ∃ Y : T.P.Swatch, 0 ≤ Y ∧ ∀ h : ℝ, 0 < h → T.Play (X + h • Y) xs h
  step {T : Studio} (s : T.State) {X : T.P.Swatch} {xs : List s.F} :
    0 ≤ X → s.here.okList xs →
      ∃ Y : T.P.Swatch, 0 ≤ Y ∧ ∀ h : ℝ, 0 < h → s.Play (X + h • Y) xs h

variable {X Y : T.P.Swatch} {xs : List T.F} {x y : T.F}

/-! ## Cost API -/

lemma cost_nil (X : T.P.Swatch) (y : T.F) : T.cost X [] y = T.D y X := by
  simp [cost, charge]

lemma cost_cons (X : T.P.Swatch) (x : T.F) (xs : List T.F) (y : T.F) :
    T.cost X (x :: xs) y = T.cost X xs y + pair x y := by
  simp only [cost, charge, List.map_cons, List.sum_cons]
  ring

lemma cost_one (X : T.P.Swatch) (x y : T.F) :
    T.cost X [x] y = T.D y X + pair x y := by rw [cost_cons, cost_nil]

lemma cost_pert (X Y : T.P.Swatch) (h : ℝ) (xs : List T.F) (y : T.F) :
    T.cost (X + h • Y) xs y = T.cost X xs y + h * T.D y Y := by
  rw [cost, map_add, map_smul, cost, smul_eq_mul, add_right_comm]

lemma obj_pert (X Y : T.P.Swatch) (h : ℝ) (xs : List T.F) (y : T.F) :
    T.obj (X + h • Y) xs y = T.obj X xs y + 2 * h * T.D y Y := by
  rw [obj, cost_pert, obj]
  ring

lemma obj_cons (X : T.P.Swatch) (x : T.F) (xs : List T.F) (y : T.F) :
    T.obj X (x :: xs) y = T.obj X xs y + 2 * pair x y := by
  rw [obj, cost_cons, obj]
  ring

lemma nil_ok : T.okList [] := by simp [okList]

lemma cons_ok (hx : T.ok x) (hxs : T.okList xs) : T.okList (x :: xs) := by
  simpa [okList, hx] using hxs

lemma one_ok (hx : T.ok x) : T.okList [x] := T.cons_ok hx T.nil_ok

variable [Wallet]

lemma q_obj (hX : 0 ≤ X) (hxs : T.okList xs) :
    T.obj X xs (T.q X xs) = size (T.q X xs) ^ 2 := by
  rw [obj, T.q_hit hX hxs]; ring

lemma q_gap (hX : 0 ≤ X) (hxs : T.okList xs) (hy : T.ok y) :
    T.obj X xs y + dist (T.q X xs) y ^ 2 ≤ size (T.q X xs) ^ 2 := by
  rw [obj, dist_sq_eq]
  linarith only [T.q_support hX hxs hy]

lemma obj_le (hX : 0 ≤ X) (hxs : T.okList xs) (hy : T.ok y) :
    T.obj X xs y ≤ size (T.q X xs) ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (T.q_gap hX hxs hy)

lemma cost_le (hX : 0 ≤ X) (hxs : T.okList xs) (hy : T.ok y) :
    T.cost X xs y ≤ size (T.q X xs) * size y :=
  (T.q_support hX hxs hy).trans (pair_le ..)

lemma q_slope_le (hX : 0 ≤ X) (hxs : T.okList xs)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, T.ok y → T.cost X xs y ≤ C * size y) :
    size (T.q X xs) ≤ C := by
  cash only [T.q_hit hX hxs, h _ (T.q_ok hX hxs), hC]

lemma D_upper (hX : 0 ≤ X) (hy : T.ok y) : T.D y X ≤ size (T.G X) * size y := by
  simpa only [cost_nil, T.q_nil] using T.cost_le hX T.nil_ok hy

lemma q_pert_lower (hX : 0 ≤ X) (hxs : T.okList xs) (hY : 0 ≤ Y)
    {h : ℝ} (hh : 0 ≤ h) :
    size (T.q X xs)^2 + 2 * h * T.guaranty X Y xs ≤
      size (T.q (X + h • Y) xs)^2 := by
  refine le_trans ?_ (T.obj_le (add_nonneg hX (T.P.smul_nonneg hh hY)) hxs (T.q_ok hX hxs))
  rw [obj_pert, T.q_obj hX hxs]
  gcongr
  exact T.q_guaranty hX hxs hY

lemma q_dist_change_aux (hX : 0 ≤ X) (hxs : T.okList xs) (hx : T.ok x) (hy : T.ok y) :
    let p := T.q X (x :: xs)
    let q := T.q X (y :: xs)
    dist p q ≤ dist x y ∧
      size p ^ 2 ≤ T.obj X (x :: xs) q + 2 * dist x y ^ 2 := by
  intro p q
  have op : T.obj X (x :: xs) p = size p ^ 2 := T.q_obj hX (T.cons_ok hx hxs)
  have oq : T.obj X (y :: xs) q = size q ^ 2 := T.q_obj hX (T.cons_ok hy hxs)
  have c : (size p ^ 2 - T.obj X (x :: xs) q) +
      (size q ^ 2 - T.obj X (y :: xs) p) ≤ 2 * (dist x y * dist p q) := by
    rw [← op, ← oq, obj_cons, obj_cons, obj_cons, obj_cons]
    cash only [four_point x y p q]
  have g₁ : T.obj X (x :: xs) q + dist p q ^ 2 ≤ size p ^ 2 :=
    T.q_gap hX (T.cons_ok hx hxs) (T.q_ok hX (T.cons_ok hy hxs))
  have g₂ : T.obj X (y :: xs) p + dist p q ^ 2 ≤ size q ^ 2 := by
    rw [dist_comm]
    exact T.q_gap hX (T.cons_ok hy hxs) (T.q_ok hX (T.cons_ok hx hxs))
  have h : dist p q ^ 2 ≤ dist x y * dist p q := by linarith only [g₁, g₂, c]
  have hd : dist p q ≤ dist x y := by cash only [h, dist_nonneg (x := x) (y := y)]
  refine ⟨hd, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hd (dist_nonneg (x := x) (y := y)), sq_nonneg (dist p q), g₂, c]

lemma prox_dist (hX : 0 ≤ X) (hx : T.ok x) (hy : T.ok y) :
    dist (T.prox X x) (T.prox X y) ≤ dist x y :=
  (T.q_dist_change_aux hX T.nil_ok hx hy).1

lemma cons_dist_sq_le (hX : 0 ≤ X) (hxs : T.okList xs) (hx : T.ok x) :
    dist (T.q X (x :: xs)) x ^ 2 ≤
      size (T.q X xs) * (size (T.q X xs) + size x) - T.cost X xs x := by
  have cl := T.cost_le hX hxs (T.q_ok hX (T.cons_ok hx hxs))
  have ht := T.q_hit hX (T.cons_ok hx hxs)
  rw [cost_cons] at ht
  have hs : size (T.q X (x :: xs)) ≤ size (T.q X xs) + size x := by
    cash only [cl, ht, pair_le x (T.q X (x :: xs)), size_nonneg x, size_nonneg (T.q X xs)]
  have lo := T.q_support hX (T.cons_ok hx hxs) hx
  rw [cost_cons, pair_self] at lo
  rw [pair_comm] at ht
  rw [dist_sq_eq]
  linarith only [lo, cl, ht, mul_le_mul_of_nonneg_left hs (size_nonneg (T.q X xs))]

lemma drop_cost_slope (hX : 0 ≤ X) (hxs : T.okList xs) (hx : T.ok x) :
    size (T.q X xs) ≤ dist (T.q X (x :: xs)) x := by
  refine T.q_slope_le hX hxs dist_nonneg fun y hy => ?_
  have h := T.q_support hX (T.cons_ok hx hxs) hy
  rw [cost_cons] at h
  cash only [h, abs_pair_sub_left (T.q X (x :: xs)) x y]

end Studio

namespace Studio

/-- Objective bridge between Studios. In applications n is identity. -/
structure Lift (T U : Studio) (m : T.F → U.F) (n : T.P.Swatch → U.P.Swatch) : Prop where
  test_ok {X} : 0 ≤ X → 0 ≤ n X
  flag_ok {x} : T.ok x → U.ok (m x)
  size_eq (x) : size (m x) = size x
  pair_le (x y) : pair x y ≤ pair (m x) (m y)
  D_le {X x} : 0 ≤ X → T.ok x → T.D x X ≤ U.D (m x) (n X)
  e_eq (X Y) : T.e X Y = U.e (n X) (n Y)

namespace Lift

variable {T U : Studio} {m : T.F → U.F} {n : T.P.Swatch → U.P.Swatch}
    (L : Lift T U m n)
    {X Y : T.P.Swatch} {xs : List T.F} {x : T.F}

include L

lemma ok_list (hxs : T.okList xs) : U.okList (xs.map m) := by
  rintro _ hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact L.flag_ok (hxs x hx)

lemma cost_le (hX : 0 ≤ X) (hx : T.ok x) (xs : List T.F) :
    T.cost X xs x ≤ U.cost (n X) (xs.map m) (m x) := by
  induction xs with
  | nil =>
    rw [List.map_nil, cost_nil, cost_nil]
    exact L.D_le hX hx
  | cons y xs ih =>
    rw [List.map_cons, cost_cons, cost_cons]
    exact add_le_add ih (L.pair_le y x)

lemma obj_le (hX : 0 ≤ X) (hx : T.ok x) (xs : List T.F) :
    T.obj X xs x ≤ U.obj (n X) (xs.map m) (m x) := by
  rw [obj, obj, L.size_eq]
  gcongr
  exact L.cost_le hX hx xs

lemma guaranty_le (X : T.P.Swatch) (hY : 0 ≤ Y) (hxs : T.okList xs) :
    T.guaranty X Y xs ≤ U.guaranty (n X) (n Y) (xs.map m) := by
  simp only [guaranty, List.map_map]
  refine add_le_add (L.e_eq X Y).le ?_
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons, Function.comp_apply] using
      add_le_add (L.D_le hY (hxs x List.mem_cons_self))
        (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))

variable [Wallet]

lemma sq_le (hX : 0 ≤ X) (hxs : T.okList xs) :
    size (T.q X xs)^2 ≤ size (U.q (n X) (xs.map m))^2 := by
  rw [← T.q_obj hX hxs]
  refine (L.obj_le hX (T.q_ok hX hxs) xs).trans ?_
  exact U.obj_le (L.test_ok hX) (L.ok_list hxs) (L.flag_ok (T.q_ok hX hxs))

lemma near_q (hX : 0 ≤ X) (hxs : T.okList xs) (hx : T.ok x)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hub : size (U.q (n X) (xs.map m))^2 ≤ T.obj X xs x + ε^2) :
    dist x (T.q X xs) ≤ ε ∧ dist (m x) (U.q (n X) (xs.map m)) ≤ ε := by
  constructor
  · rw [dist_comm]
    apply le_of_sq_le_sq _ hε
    cash only [hub, L.sq_le hX hxs, T.q_gap hX hxs hx]
  · rw [dist_comm]
    apply le_of_sq_le_sq _ hε
    cash only [hub, L.obj_le hX hx xs, U.q_gap (L.test_ok hX) (L.ok_list hxs) (L.flag_ok hx)]

end Lift

lemma State.lift [Palette] {T : Studio} (t : T.State) : Lift T t.here t.push id where
  test_ok h := h
  flag_ok := t.ok_push
  size_eq := t.size_push
  pair_le := t.le_pair_push
  D_le := t.le_D_push
  e_eq _ _ := rfl

end Studio

lemma Travel.lift {T : Studio} {s t : T.State} (r : Travel s t) :
    Studio.Lift s.here t.here r.move id where
  test_ok h := h
  flag_ok := r.ok_move
  size_eq := r.size_move
  pair_le := r.le_pair_move
  D_le := r.le_D_move
  e_eq _ _ := rfl

namespace Studio
variable [Wallet]

/-- Perturbation for playing at a singular test. The choice does not
depend on where we'll refine to. -/
lemma choose_h (T : Studio) {X Y : T.P.Swatch} {xs : List T.F}
    (hX : 0 ≤ X) (hxs : T.okList xs) (hY : 0 ≤ Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h > (0 : ℝ), ∀ (U : Studio) (m : T.F → U.F) (n : T.P.Swatch → U.P.Swatch),
      Lift T U m n → ∀ x, T.ok x →
      size (U.q (n X + h • n Y) (xs.map m))^2 ≤ T.obj (X + h • Y) xs x + h →
      size (U.q (n X) (xs.map m))^2 ≤ T.obj X xs x + ε := by
  let A := size (T.q X xs)
  let B := size (T.G Y)
  let G := T.guaranty X Y xs
  have hA : 0 ≤ A := size_nonneg _
  have hB : 0 ≤ B := size_nonneg _
  obtain ⟨h, hpos, hsmall, hbound⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      2 * h * (B * (1 + 2*(A+B))) + h - 2 * h * G ≤ ε := by
    let f := fun h => 2 * h * (B * (1 + 2*(A+B))) + h - 2 * h * G
    have cf : Continuous f := by fun_prop
    have ev : ∀ᶠ h in 𝓝[>] (0:ℝ), f h < ε :=
      (cf.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds (by simpa [f] using hε))
    obtain ⟨h, ⟨hp,hsmall⟩, hb⟩ := ((eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))).and ev).exists
    exact ⟨h, hp, hsmall.le, hb.le⟩
  refine ⟨h, hpos, ?_⟩
  intro U m n L x hx hi
  have ht : h * T.D x Y ≤ B * size x := by
    cash -zeta only [hB, size_nonneg x, hpos, hsmall, show T.D x Y ≤ B * size x from T.D_upper hY hx]
  have hxsize : size x ≤ 1 + 2*(A+B) := by
    rw [obj, cost_pert] at hi
    cash -zeta only [hi, ht, hA, hB, hsmall,
      show T.cost X xs x ≤ A * size x from T.cost_le hX hxs hx]
  rw [obj_pert] at hi
  have yy := (T.D_upper hY hx).trans (mul_le_mul_of_nonneg_left hxsize hB)
  have g := L.guaranty_le X hY hxs
  have bb : 2 * h * T.D x Y + h - 2 * h * U.guaranty (n X) (n Y) (xs.map m) ≤ ε := by
    refine le_trans ?_ hbound
    gcongr
  cash only [hi, bb, U.q_pert_lower (L.test_ok hX) (L.ok_list hxs) (L.test_ok hY) hpos.le]

lemma play [Palette] [Dial] (T : Studio) {X : T.P.Swatch} {xs : List T.F}
    (hX : 0 ≤ X) (hxs : T.okList xs)
    {ε : ℝ} (hε : 0 < ε) : T.Play X xs ε := by
  obtain ⟨Y, hY, pd⟩ := Dial.root T hX hxs
  obtain ⟨h, hpos, tune⟩ := T.choose_h hX hxs hY hε
  obtain ⟨t, H, z, ok, mark, pair, hi⟩ := pd h hpos
  exact ⟨t, H, z, ok, mark, pair, tune _ _ _ t.lift H ok hi⟩

namespace State

variable {T : Studio} (s : T.State) {X : T.P.Swatch} {xs : List s.F}
variable [Dial]

lemma play (hX : 0 ≤ X) (hxs : s.here.okList xs)
    {ε : ℝ} (hε : 0 < ε) : s.Play X xs ε := by
  obtain ⟨Y, hY, pd⟩ := Dial.step s hX hxs
  obtain ⟨h, hpos, tune⟩ := s.here.choose_h hX hxs hY hε
  obtain ⟨t, r, H, z, ok, mark, pair, hi⟩ := pd h hpos
  exact ⟨t, r, H, z, ok, mark, pair, tune _ _ _ r.lift H ok hi⟩

lemma play_prox [Palette] {y : s.F} (hX : 0 ≤ X) (hy : s.ok y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : T.State) (r : Travel s t) (H : s.F),
      s.ok H ∧ dist H (s.prox X y) ≤ ε ∧
      t.res (r.move H) = 0 ∧
      dist (r.move H) (t.prox X (r.move y)) ≤ ε ∧
      (∀ z, pair (r.move H) (r.move z) = pair H z) := by
  obtain ⟨t, r, H, z, ok, mark, pair, hi⟩ := s.play hX (s.here.one_ok hy) (pow_pos hε 2)
  obtain ⟨d₁,d₂⟩ := r.lift.near_q hX (s.here.one_ok hy) ok hε.le hi
  exact ⟨t, r, H, ok, d₁, by rw [mark, t.res_mark], d₂, pair⟩

end State

end Studio
end OAI.NumberTheory.BSD.GFrame

end
end

public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.GFrame.Studio.State

variable [Wallet] [Palette] [Dial]

lemma play_single (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {T : Studio} (s : T.State) {X : T.P.Swatch} {xs : List s.F},
      0 ≤ X → s.here.okList xs → size (s.q X xs) ≤ δ →
      ∀ y : s.F, s.ok y → size y ≤ C → -δ ≤ s.here.cost X xs y →
      ∃ (t : T.State) (r : Travel s t),
        size (t.q X (xs.map r.move)) ≤ ε ∧ t.res (r.move y) ≤ ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ, hδ, hb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (δ + C) - -δ ≤ (ε/3)^2 := by
    have h : Continuous (fun δ => δ * (δ + C) - -δ) := by fun_prop
    have ev := ((h.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (gt_mem_nhds (a := (ε/3)^2) (by simpa using pow_pos hp 2))
    obtain ⟨δ, hd, hb⟩ := (eventually_mem_nhdsWithin.and ev).exists
    exact ⟨δ, hd, hb.le⟩
  refine ⟨δ, hδ, ?_⟩
  intro T s X xs hX hxs hsl y hy hC hlo
  have close : dist (s.q X (y :: xs)) y ≤ ε/3 := by
    apply le_of_sq_le_sq _ hp.le
    refine (s.here.cons_dist_sq_le hX hxs hy).trans (le_trans ?_ hb)
    have : 0 ≤ size (s.here.q X xs) + size y := add_nonneg (size_nonneg _) (size_nonneg _)
    change size (s.here.q X xs) ≤ δ at hsl
    gcongr
  have ok := s.here.cons_ok hy hxs
  obtain ⟨t, r, H, z, hH, mark, _, hi⟩ := s.play hX ok (pow_pos hp 2)
  obtain ⟨h₁, h₂⟩ := r.lift.near_q hX ok hH hp.le hi
  have hy' : dist (r.move H) (r.move y) ≤ ε/3 + ε/3 :=
    (r.dist_move H y).trans ((dist_triangle H _ y).trans (add_le_add h₁ close))
  refine ⟨t, r, ?_, ?_⟩
  · refine (t.here.drop_cost_slope hX (r.lift.ok_list hxs) (r.ok_move hy)).trans ?_
    refine (dist_triangle _ (r.move H) _).trans ((add_le_add (b := ε/3) ?_ hy').trans ?_)
    · rw [dist_comm]; exact h₂
    · linarith only
  · refine (t.res_le _ z).trans ?_
    rw [← mark, dist_comm]
    exact hy'.trans (by linarith only [hp])

private lemma play_many_finset (N : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {T : Studio} (s : T.State) {X : T.P.Swatch} {xs : List s.F},
      0 ≤ X → s.here.okList xs → size (s.q X xs) ≤ δ →
      ∀ {ι : Type} (f : Finset ι), f.card ≤ N →
      ∀ y : ι → s.F, (∀ i, s.ok (y i)) → (∀ i, size (y i) ≤ C) →
      (∀ i, -δ ≤ s.here.cost X xs (y i)) →
      ∃ (t : T.State) (r : Travel s t),
        size (t.q X (xs.map r.move)) ≤ ε ∧ ∀ i ∈ f, t.res (r.move (y i)) ≤ ε := by
  classical
  induction N generalizing ε with
  | zero =>
    refine ⟨ε, hε, ?_⟩
    intro T s X xs _ _ hsl ι f hf y _ _ _
    refine ⟨s, Travel.refl s, by simpa [Travel.refl], ?_⟩
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)]
  | succ N ih =>
    obtain ⟨η, hη, single⟩ := play_single C hε
    obtain ⟨δ, hδ, many⟩ := ih (lt_min hε hη)
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro T s X xs hX hxs hsl ι f hf y hy hC hlo
    have useMany := many s hX hxs (hsl.trans (min_le_left ..)) (ι := ι)
    have loδ i := (neg_le_neg (min_le_left δ η)).trans (hlo i)
    rcases f.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · obtain ⟨t, r, sl, _⟩ := useMany ∅ (by simp) y hy hC loδ
      exact ⟨t, r, (le_min_iff.mp sl).1, by simp⟩
    obtain ⟨t, r, sl, res⟩ := useMany (f.erase i)
      (by rw [Finset.card_erase_of_mem hi]; omega) y hy hC loδ
    obtain ⟨u, p, sl', res'⟩ :=
      single t hX (r.lift.ok_list hxs) (le_min_iff.mp sl).2
        (r.move (y i)) (r.ok_move (hy i)) (by rw [r.size_move]; exact hC i)
        (((neg_le_neg (min_le_right δ η)).trans (hlo i)).trans (r.lift.cost_le hX (hy i) xs))
    rw [List.map_map] at sl'
    refine ⟨u, r.trans p, sl', ?_⟩
    intro j hj
    by_cases h : j = i
    · exact h ▸ res'
    exact (p.res_move _).trans (le_min_iff.mp (res j (Finset.mem_erase.mpr ⟨h,hj⟩))).1

lemma play_many (N : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {T : Studio} (s : T.State) {X : T.P.Swatch} {xs : List s.F},
      0 ≤ X → s.here.okList xs → size (s.q X xs) ≤ δ →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ N →
      ∀ y : ι → s.F, (∀ i, s.ok (y i)) → (∀ i, size (y i) ≤ C) →
      (∀ i, -δ ≤ s.here.cost X xs (y i)) →
      ∃ (t : T.State) (r : Travel s t),
        size (t.q X (xs.map r.move)) ≤ ε ∧ ∀ i, t.res (r.move (y i)) ≤ ε := by
  obtain ⟨δ, hδ, many⟩ := play_many_finset N C hε
  refine ⟨δ, hδ, ?_⟩
  intro T s X xs hX hxs hsl ι _ hf y hy hC hlo
  obtain ⟨t, r, sl, res⟩ := many s hX hxs hsl Finset.univ (by simpa) y hy hC hlo
  exact ⟨t, r, sl, fun i => res i (Finset.mem_univ _)⟩

lemma play_finite {C ε : ℝ} (N : ℕ) (_hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {T : Studio} (s : T.State) {X : T.P.Swatch}, 0 ≤ X →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ N →
      ∀ y : ι → s.F, (∀ i, s.ok (y i)) → (∀ i, size (y i) ≤ C) →
      (∀ i, -δ ≤ s.D (y i) X) → size (s.G X) ≤ δ →
      ∃ (t : T.State) (r : Travel s t),
        size (t.G X) ≤ ε ∧ ∀ i, t.res (r.move (y i)) ≤ ε := by
  obtain ⟨δ, hδ, many⟩ := play_many N C hε
  refine ⟨δ, hδ, ?_⟩
  intro T s X hX ι _ hf y hy hC hlo hsl
  have hq : size (s.here.q X []) ≤ δ := by rw [s.here.q_nil, ← s.G_here hX]; exact hsl
  obtain ⟨t, r, sl, res⟩ := many s hX s.here.nil_ok hq hf y hy hC
    (fun i => by rw [cost_nil]; exact hlo i)
  have sl' : size (t.here.q X []) ≤ ε := sl
  rw [t.here.q_nil, ← t.G_here hX] at sl'
  exact ⟨t, r, sl', res⟩

section Translation
omit [Dial]
variable {T : Studio} (s : T.State) {X : T.P.Swatch} {u x : s.F}

omit [Wallet] in
lemma slide_obj (X : T.P.Swatch) (u : s.F) (hx : s.ok x) (z : s.Z) :
    s.here.obj X [s.slide u (-z)] (s.slide x (-z)) =
      s.here.obj X [u] x - s.here.obj X [u] (s.mark z) := by
  simp only [obj, cost_one]
  have eq := s.D_slide hx (-z) X
  change s.here.D _ _ = s.here.D x X + _ at eq
  have eq' : s.here.D (s.mark z) X = _ := s.D_mark z X
  rw [eq, eq', s.size_slide_neg, s.pair_slide, s.pair_slide', s.cen_slide, dist_sq_eq,
      s.size_mark, s.pair_mark, s.pair_mark, inner_add_right]
  simp only [inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (s.cen x) z]
  ring

omit [Wallet] in
private lemma cost_dil (X : T.P.Swatch) (u : s.F) (hx : s.ok x) {a : ℝ} (ha : 0 ≤ a) :
    s.here.cost X [u] (dil a x) = a * s.here.cost X [u] x := by
  rw [cost_one, cost_one, mul_add, pair_dil_right ha]
  congr 1
  exact s.D_dil ha hx X

lemma slide_slope (hX : 0 ≤ X) (hu : s.ok u) (z : s.Z) :
    size (s.q X [s.slide u (-z)]) ≤ dist (s.mark z) (s.prox X u) := by
  refine s.here.q_slope_le hX (s.here.one_ok (s.ok_slide hu (-z))) dist_nonneg fun y hy => ?_
  rw [cost_one]
  change s.D y X + pair (s.slide u (-z)) y ≤ _
  rw [s.pair_slide, inner_neg_left, ← s.pair_mark']
  cash only [s.prox_support hX hu hy, abs_pair_sub_left (s.mark z) (s.prox X u) y]

omit [Wallet] in
private lemma slope_restore (hX : 0 ≤ X) (hu : s.ok u) :
    size (s.G X) ≤ size (s.q X [u]) + size u :=
  (s.size_G_le_prox hX hu).trans (dist_le_size_add ..)

private lemma slice_cost (hX : 0 ≤ X) (hu : s.ok u) (z : s.Z)
    {h C : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hx : s.ok x)
    (hi : size (s.prox X u)^2 ≤ s.here.obj X [u] x + ((h^2)^2 + 2*(h*C)^2)) :
    -((1+2*C^2)*h) ≤ s.here.cost X [s.slide u (-z)] (dil h⁻¹ (s.slide x (-z))) := by
  rw [s.cost_dil X _ (s.ok_slide hx _) (by positivity)]
  have hz : s.here.obj X [u] (s.mark z) ≤ size (s.prox X u)^2 :=
    s.here.obj_le hX (s.here.one_ok hu) (s.ok_mark z)
  have e := s.slide_obj X u hx z
  rw [obj] at e
  rw [le_inv_mul_iff₀ hh]
  have hb : (h^2)^2 ≤ h^2 := pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ hh.le h₁) (by decide)
  linarith only [hi, hz, e, hb, sq_nonneg (h*C), sq_nonneg h, sq_nonneg (size (s.slide x (-z)))]

end Translation

/-- One-chain refinement makes tangent finite differences into flags with low
baseline cost. -/
private lemma slice {T : Studio} (s : T.State) {X : T.P.Swatch} {u : s.F}
    (hX : 0 ≤ X) (hu : s.ok u)
    (C : ℝ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    ∃ (t : T.State) (r : Travel s t) (b : t.F),
      t.ok b ∧ size b ≤ dist (s.prox X u) u + h^2 ∧ size (t.q X [b]) ≤ h^2 ∧
      ∀ v y, s.ok v → size y ≤ C → dist v u ≤ h * size y →
        ∃ w, t.ok w ∧ size w ≤ size y + h ∧
          -((1+2*C^2)*h) ≤ t.here.cost X [b] w ∧
          (pair (s.prox X v) y - pair (s.prox X u) y) / h - h*C ≤ pair w (r.move y) := by
  obtain ⟨t, r, H, z, ok, mark, pr, hi⟩ :=
    s.play hX (s.here.one_ok hu) (pow_pos (pow_pos hh 2) 2)
  have near : dist H (s.prox X u) ≤ h^2 ∧ dist (t.mark z) (t.prox X (r.move u)) ≤ h^2 := by
    rw [← mark]
    exact r.lift.near_q hX (s.here.one_ok hu) ok (sq_nonneg h) hi
  refine ⟨t, r, t.slide (r.move u) (-z), t.ok_slide (r.ok_move hu) _, ?_,
    (t.slide_slope hX (r.ok_move hu) z).trans near.2, ?_⟩
  · rw [t.size_slide_neg, ← mark, dist_comm, add_comm]
    exact (r.dist_move H u).trans ((dist_triangle ..).trans (add_le_add_left near.1 _))
  intro v y hv hy hd
  have hv' := s.ok_prox hX hv
  have hok := r.ok_move hv'
  refine ⟨dil h⁻¹ (t.slide (r.move (s.prox X v)) (-z)), t.ok_dil _ (t.ok_slide hok _), ?_, ?_, ?_⟩
  · rw [size_dil (by positivity), t.size_slide_neg, ← mark]
    have ub : dist (s.prox X v) H ≤ h * size y + h^2 := by
      have hi' := (s.dist_prox hX hv hu).trans hd
      exact (dist_triangle ..).trans (add_le_add hi' (by rw [dist_comm]; exact near.1))
    cash only [hh, (r.dist_move ..).trans ub]
  · refine t.slice_cost hX (r.ok_move hu) z hh h₁ hok ?_
    refine hi.trans ?_
    have hH := s.here.obj_le hX (s.here.one_ok hu) ok
    have low : size (s.here.q X [u])^2 ≤ s.here.obj X [u] (s.prox X v) + 2 * dist u v ^ 2 :=
      (s.here.q_dist_change_aux hX s.here.nil_ok hu hv).2
    have move : s.here.obj X [u] (s.prox X v) ≤ t.here.obj X [r.move u] (r.move (s.prox X v)) :=
      r.lift.obj_le hX hv' [u]
    have d : dist u v ^ 2 ≤ (h*C)^2 := by
      rw [dist_comm]
      gcongr
      exact hd.trans (by gcongr)
    cash only [hH, low, move, d]
  · rw [pair_dil_left (by positivity), t.pair_slide, inner_neg_left, ← t.pair_mark', ← mark, pr]
    have p : pair H y - pair (s.prox X u) y ≤ h^2*C :=
      (abs_le.mp (abs_pair_sub_left ..)).2.trans (mul_le_mul near.1 hy (size_nonneg _) (sq_nonneg _))
    cash only [hh, p, r.le_pair_move (s.prox X v) y]

omit [Palette] [Wallet] [Dial] in
private lemma small {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hf : Continuous f) (hz : f 0 = 0) :
    ∀ᶠ h in 𝓝[>] 0, f h ≤ ε :=
  (((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (hz.trans_lt hε))).mono (fun _ a => a.le)

omit [Wallet] [Dial] in
private lemma finish_slice {T : Studio} (s : T.State) {C h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    {y w : s.F} {a : ℝ} (hy : size y ≤ C) (hw : size w ≤ size y + h)
    (hp : a - h*C ≤ pair w y) (he : s.res w ≤ η) :
    s.res y ^ 2 ≤ 2 * (size y ^ 2 - a) + (2*C*η + (4*C*h + h^2)) := by
  have d : s.res y ≤ dist y w + η := (s.res_triangle y w).trans (add_le_add le_rfl he)
  have b : s.res y ≤ C := (s.res_le_size y).trans hy
  have d' : s.res y ^ 2 ≤ dist w y ^ 2 + 2*C*η := by
    rw [dist_comm]
    nlinarith only [b, d, hη, s.res_nonneg y, sq_nonneg (dist y w - s.res y)]
  rw [dist_sq_eq] at d'
  linarith only [d', hp, mul_le_mul_of_nonneg_right hy hh.le,
    pow_le_pow_left₀ (size_nonneg _) hw 2]

lemma play_tangent {C ε : ℝ} (N : ℕ) (_hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {T : Studio} (s : T.State) {X : T.P.Swatch}, 0 ≤ X →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ N →
      ∀ (u : s.F) (v y : ι → s.F), s.ok u → (∀ i, s.ok (v i)) →
      (∀ i, size (y i) ≤ C) → (∀ i, dist (v i) u ≤ h * size (y i)) →
      ∃ (t : T.State) (r : Travel s t),
        size (t.G X) ≤ dist (s.prox X u) u + ε ∧
        ∀ i, (t.res (r.move (y i))) ^ 2 ≤
          2 * ((size (y i)) ^ 2 -
            (pair (s.prox X (v i)) (y i) - pair (s.prox X u) (y i)) / h) + ε := by
  obtain ⟨η, hη, hη₁, hη₂⟩ : ∃ η > (0 : ℝ), η ≤ ε/2 ∧ 2*C*η ≤ ε/2 :=
    (eventually_mem_nhdsWithin.and ((small (half_pos hε) continuous_id' rfl).and
      (small (f := fun η => 2*C*η) (half_pos hε) (by fun_prop) (by simp)))).exists
  obtain ⟨δ, hδ, many⟩ := play_many N (C+1) hη
  filter_upwards [
    eventually_mem_nhdsWithin,
    small zero_lt_one continuous_id' rfl,
    small (f := fun h => h^2) (lt_min hδ (half_pos hε)) (by fun_prop) (by simp),
    small (f := fun h => (1+2*C^2)*h) hδ (by fun_prop) (by simp),
    small (f := fun h => 4*C*h + h^2) (half_pos hε) (by fun_prop) (by simp)]
    with h hh h₁ h₂ h₃ h₄
  intro T s X hX ι _ hN u v y hu hv hy hd
  obtain ⟨t, r, b, ob, szb, sl, slice⟩ := s.slice hX hu C hh h₁
  choose w ow szw pay pairw using fun i => slice (v i) (y i) (hv i) (hy i) (hd i)
  obtain ⟨t', p, sl', res'⟩ := many t hX (t.here.one_ok ob)
    (sl.trans (le_min_iff.mp h₂).1) hN w ow
    (fun i => (szw i).trans (add_le_add (hy i) h₁)) (fun i => (neg_le_neg h₃).trans (pay i))
  refine ⟨t', r.trans p, ?_, ?_⟩
  · refine (t'.slope_restore hX (p.ok_move ob)).trans ?_
    rw [p.size_move]
    refine (add_le_add sl' szb).trans ?_
    linarith only [hη₁, (le_min_iff.mp h₂).2]
  intro i
  have f := t'.finish_slice hh hη (y := p.move (r.move (y i)))
    (C := C) (by simpa only [p.size_move, r.size_move] using hy i)
    (by simpa only [p.size_move, r.size_move] using szw i)
    ((pairw i).trans (p.le_pair_move ..)) (res' i)
  rw [p.size_move, r.size_move] at f
  exact f.trans (add_le_add le_rfl (by linarith only [hη₂, h₄]))

end OAI.NumberTheory.BSD.GFrame.Studio.State

end
end

public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace BigOperators Classical

namespace OAI.NumberTheory.BSD.GFrame.Studio

variable [Wallet]

private lemma scaled_near (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ (T : Studio) {K : T.P.Swatch} {X : T.F} {R : ℝ},
      0 ≤ K → T.ok X → 0 < R →
      size (T.G K) ≤ ε → size X ≤ C*R → -ε*R ≤ T.D X K →
      dist X (T.prox (R • K) X) ≤ η * R := by
  obtain ⟨ε,hε,hs⟩ : ∃ ε > (0 : ℝ), ε * (ε + C) + ε ≤ η^2 := by
    have h : Continuous (fun ε => ε * (ε + C) + ε) := by fun_prop
    have ev := ((h.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (gt_mem_nhds (a := η^2) (by simpa using pow_pos hη 2))
    obtain ⟨ε,hε,hs⟩ := (eventually_mem_nhdsWithin.and ev).exists
    exact ⟨ε,hε,hs.le⟩
  refine ⟨ε,hε,?_⟩
  intro T K X R hK hX hR hsl hC hlo
  have sl : size (T.q (R • K) []) ≤ ε * R := by
    refine T.q_slope_le (T.P.smul_nonneg hR.le hK) T.nil_ok (by positivity) fun y hy => ?_
    rw [cost_nil, map_smul, smul_eq_mul]
    cash only [hR, hsl, T.D_upper hK hy, size_nonneg y]
  rw [dist_comm]
  apply le_of_sq_le_sq _ (by positivity)
  refine (T.cons_dist_sq_le (T.P.smul_nonneg hR.le hK) T.nil_ok hX).trans ?_
  rw [cost_nil, map_smul, smul_eq_mul]
  calc
    _ ≤ ε * R * (ε * R + C * R) - R * (-ε * R) := by
      have := add_nonneg (size_nonneg (T.q (R • K) [])) (size_nonneg X)
      gcongr
    _ = (ε * (ε + C) + ε) * R^2 := by ring
    _ ≤ _ := by rw [mul_pow η]; gcongr

variable [Palette]

private lemma sign_bound {T : Studio} (s : T.State) {A : T.P.Swatch} (hA : 0 ≤ A)
    {X H : T.F} (hX : T.ok X) (near : dist H (T.prox A X) ≤ 1)
    {z : s.Z} (mark : s.push H = s.mark z)
    (pr : ∀ p, pair (s.push H) (s.push p) = pair H p)
    {u v : T.F} (hu : T.ok u) (hv : T.ok v)
    (pay : 0 ≤ T.D u A + T.D v A)
    {C : ℝ} (kill : ∃ Y, T.ok Y ∧ dist X Y ≤ C ∧ 0 ≤ pair u Y + pair v Y) :
    -(pair u H + pair v H) ≤ size (cadd (s.push u) (s.push v)) * (C+1) := by
  obtain ⟨Y,hY,hC,hk⟩ := kill
  let W := s.slide (s.push (T.prox A Y)) (-z)
  have bd : size W ≤ C+1 := by
    rw [s.size_slide_neg, ← mark]
    refine (s.dist_push ..).trans ((dist_triangle _ (T.prox A X) _).trans ?_)
    rw [dist_comm (T.prox A Y), dist_comm _ H]
    exact add_le_add ((T.prox_dist hA hX hY).trans hC) near
  have charge {p : T.F} (hp : T.ok p) :
      T.D p A + pair p Y - pair p H ≤ pair (s.push p) W := by
    rw [pair_comm (s.push p), s.pair_slide, inner_neg_left, ← s.pair_mark', ← mark, pr,
      pair_comm p H, sub_eq_add_neg, pair_comm p Y]
    refine add_le_add (le_trans ?_ (s.le_pair_push ..)) le_rfl
    rw [← cost_one]
    exact T.q_support hA (T.one_ok hY) hp
  calc
    _ ≤ pair (s.push u) W + pair (s.push v) W := by cash only [charge hu, charge hv, pay, hk]
    _ ≤ pair (cadd (s.push u) (s.push v)) W := pair_cadd ..
    _ ≤ _ := (pair_le ..).trans (mul_le_mul_of_nonneg_left bd (size_nonneg _))

omit [Wallet] [Palette] in
private lemma expect_meets {α : Type*} [Fintype α] [Nonempty α] {f g : α → ℝ}
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hf : 𝔼 i, f i ≤ -δ) (hfg : ∀ i, -f i ≤ g i * c) :
    (δ/c)^2 ≤ 𝔼 i, (g i)^2 := by
  have lb : δ/c ≤ 𝔼 i, g i := by
    rw [div_le_iff₀ hc, Finset.expect_mul]
    refine le_trans ?_ (Finset.expect_le_expect fun i _ => hfg i)
    rw [Finset.expect_neg_distrib]
    exact le_neg.mpr hf
  refine (pow_le_pow_left₀ (by positivity) lb 2).trans ?_
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ g (fun _ => 1)

lemma initial_refinement [Dial] {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ (T : Studio) {K : T.P.Swatch} {X : T.F} {R : ℝ},
      0 ≤ K → T.ok X → 0 < R →
      size (T.G K) ≤ ε → size X ≤ C*R → -ε*R ≤ T.D X K →
      ∀ {ι U : Type} [Fintype ι] [Neg U] (p : U → T.F) (c : Pair ι → U),
        (∀ u, T.ok (p u)) → (∀ u, 0 ≤ T.D (p u) K + T.D (p (-u)) K) →
        Opening T.ok p c X R δ C →
        ∃ s : T.State, size (s.G K) ≤ η ∧
          (δ / (C+1))^2 ≤ 𝔼 b,
            size (cadd (s.push (p (c (signPair b)))) (s.push (p (-c (signPair b)))))^2 := by
  let a := min δ η / 3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ε, hε, near⟩ := scaled_near C ha
  refine ⟨ε, hε, ?_⟩
  intro T K X R hK hX hR hsl hsz hlo ι U _ _ p c ok pay opening
  have hA := T.P.smul_nonneg hR.le hK
  have pos : 0 < min 1 (a * R) := by positivity
  obtain ⟨s,H,z,hH,mark,pr,hi⟩ := T.play hA (T.one_ok hX) (pow_pos pos 2)
  have d : dist H (T.prox (R • K) X) ≤ min 1 (a * R) ∧
      dist (s.push H) (s.prox (R • K) (s.push X)) ≤ min 1 (a * R) :=
    s.lift.near_q hA (T.one_ok hX) hH pos.le hi
  have dX : dist X H ≤ a*R + a*R :=
    (dist_triangle ..).trans (add_le_add (near T hK hX hR hsl hsz hlo)
      (by rw [dist_comm]; exact (le_min_iff.mp d.1).2))
  refine ⟨s, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hR
    rw [mul_comm, ← size_dil hR.le, ← s.G_smul hR.le hK]
    refine (s.size_G_le_prox hA (s.ok_push hX)).trans ?_
    rw [dist_comm]
    refine (dist_triangle _ (s.push H) _).trans ?_
    refine (add_le_add ((s.dist_push ..).trans dX) (le_min_iff.mp d.2).2).trans ?_
    cash only [hδ,hη,hR]
  · refine expect_meets hδ (by positivity) (opening.width H hH (dX.trans ?_)) ?_
    · cash only [hδ,hη,hR]
    intro b
    refine sign_bound s hA hX (le_min_iff.mp d.1).1 mark pr (ok _) (ok _) ?_ (opening.kill b)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
    exact mul_nonneg hR.le (pay _)

end OAI.NumberTheory.BSD.GFrame.Studio

namespace OAI.NumberTheory.BSD.GFrame
open Studio

theorem refinery [Palette] [Wallet] [Dial] : Refinery where
  finite N hC hε := State.play_finite N hC hε
  prox_refine s := s.play_prox
  tangent N hC hε := State.play_tangent N hC hε

end OAI.NumberTheory.BSD.GFrame
