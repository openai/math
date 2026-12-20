module

public import OAI.NumberTheory.BSD.C02.Backup.Web
public import OAI.NumberTheory.HeckeWeil.AR.Busemann

/-!
# Row web operations and pairings
Including additivity (up to length corrections) under tensor with orthogonality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.RowWeb

open HeckeWeil.AR Filter

variable {I : Type*} {Site : Type} {C : Catalog Site} (W : RowWeb I C)
variable {R S : Rack C} {A B : Row I}

lemma pair_move (e : R.Iso S) (a : A.Iso B) (x y : W R A) :
    pair (W.move e a x) (W.move e a y) = pair x y := by
  simp only [pair, size_move, dist_move]

lemma pair_pad (R : Rack C) (x y : W 1 A) :
    pair (W.pad R x) (W.pad R y) = pair x y := by
  simp only [pair, size_pad, dist_pad]

lemma rayPair_move (e : R.Iso S) (a : A.Iso B) (p : ℝ → W R A) (x : W R A) :
    rayPair (fun t => W.move e a (p t)) (W.move e a x) = rayPair p x := by
  simp only [rayPair, size_move, dist_move]

lemma rayPair_pad (R : Rack C) (p : ℝ → W 1 A) (x : W 1 A) :
    rayPair (fun t => W.pad R (p t)) (W.pad R x) = rayPair p x := by
  simp only [rayPair, size_pad, dist_pad]

lemma isRay_move (e : R.Iso S) (a : A.Iso B) {p : ℝ → W R A} (h : IsRay p) :
    IsRay (fun t => W.move e a (p t)) := by
  intro s t hs ht
  rw [dist_move, dist_move]
  exact h hs ht

lemma isRay_pad (R : Rack C) {p : ℝ → W 1 A} (h : IsRay p) :
    IsRay (fun t => W.pad R (p t)) := by
  intro s t hs ht
  rw [dist_pad, dist_pad]
  exact h hs ht

variable [W.Orthogonal]

lemma size_sq_ten (x : W R A) (y : W S B) :
    size (W.ten x y) ^ 2 = size x ^ 2 + size y ^ 2 + 2 * len x * len y := by
  rw [size, ← W.ten_zero, Orthogonal.sq, len_zero, len_zero, sub_zero, sub_zero]; rfl

lemma pair_ten (x : W R A) (y : W S B) (x' : W R A) (y' : W S B) :
    pair (W.ten x y) (W.ten x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair, size_sq_ten, size_sq_ten, Orthogonal.sq, pair, pair]
  ring

def tenTits (F : Tits (W R A)) (G : Tits (W S B)) : Tits (W (R*S) (A*B)) where
  path t := W.ten (F t) (G t)
  nonpos _ h := by rw [F.nonpos h, G.nonpos h, ten_zero]
  isRay := by
    intro s t hs ht
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [mul_pow, sq_abs, Orthogonal.sq, Orthogonal.sq,
      F.isRay hs ht, G.isRay hs ht, mul_pow, sq_abs, mul_pow, sq_abs,
      F.len_apply hs, F.len_apply ht, G.len_apply hs, G.len_apply ht,
      F.len_apply le_rfl, G.len_apply le_rfl]
    ring

lemma rayPair_ten (F : Tits (W R A)) (G : Tits (W S B)) (x : W R A) (y : W S B) :
    rayPair (fun t => W.ten (F t) (G t)) (W.ten x y) =
      rayPair F x + rayPair G y + len (F 1) * len y + len (G 1) * len x := by
  refine tendsto_nhds_unique (tendsto_pair_apply (W.tenTits F G) _) ?_
  refine ((((tendsto_pair_apply F x).add
    (tendsto_pair_apply G y)).add_const _).add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change _ = pair (W.ten (F t) (G t)) _ / t
  rw [pair_ten, F.len_apply ht.le, G.len_apply ht.le]
  field_simp

lemma rayPair_ten_zero (F : Tits (W R A)) (x : W R A) (y : W S B) :
    rayPair (fun t => W.ten (F t) (0 : W S B)) (W.ten x y) =
      rayPair F x + len (F 1) * len y := by
  let G : Tits (W S B) :=
    ⟨fun _ => 0, by intro _ _ _ _; simp, by intro _ _; rfl⟩
  have z : rayPair G y = 0 := by
    have h := abs_rayPair G y
    rw [show G.path 1 = 0 from rfl] at h
    simpa using h
  change rayPair (fun t => W.ten (F t) (G t)) _ = _
  rw [rayPair_ten, z, show G.path 1 = 0 from rfl, len_zero, zero_mul, add_zero, add_zero]

end OAI.NumberTheory.BSD.C02.RowWeb
