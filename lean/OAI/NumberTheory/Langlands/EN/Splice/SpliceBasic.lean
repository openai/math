module

public import OAI.NumberTheory.Langlands.EN.Splice
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.Geometry.Langlands.CAT0Products
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Splicing entropy geometries

Joining preserves temperature bounds, adds longitude etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Splice

open Geometry.Langlands Langlands

open Langlands.Lab WithLp _root_.Filter
open scoped Topology

variable {K : LabelKit} {G H J : Geo K} (p : Splice G H J) {A : Lab K}

/-! ### The metric product -/

lemma dist_zero (x : State G A) (y : State H A) :
    dist (p.join x y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 := by
  simpa only [p.join_zero] using p.dist_join x 0 y 0

def bundled (A : Lab K) : WithLp 2 (State G A × State H A) → State J A :=
  fun x => p.join x.fst x.snd

lemma bundled_isometry (A : Lab K) : Isometry (p.bundled A) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_prodLp]
  exact p.dist_join _ _ _ _

lemma join_inj {x x' : State G A} {y y' : State H A} :
    p.join x y = p.join x' y' ↔ x = x' ∧ y = y' := by
  change p.bundled _ (toLp 2 (x, y)) = p.bundled _ (toLp 2 (x', y')) ↔ _
  rw [(p.bundled_isometry A).injective.eq_iff]
  simp

lemma tendsto_join {ι : Type*} {l : Filter ι} {x : ι → State G A} {y : ι → State H A}
    {x₀ y₀} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i => p.join (x i) (y i)) l (𝓝 (p.join x₀ y₀)) :=
  ((p.bundled_isometry A).continuous.tendsto _).comp
    (((prod_continuous_toLp 2 _ _).tendsto _).comp (hx.prodMk_nhds hy))

lemma join_interp (x x' : State G A) (y y' : State H A) (t : ℝ) :
    p.join (interp x x' t) (interp y y' t) = interp (p.join x y) (p.join x' y') t := by
  have h := (p.bundled_isometry A).interp (toLp 2 (x, y)) (toLp 2 (x', y')) t
  rw [interp_toLp] at h
  exact h

lemma pairing_join (x x' : State G A) (y y' : State H A) :
    pairing (p.join x y) (p.join x' y') = pairing x x' + pairing y y' := by
  unfold pairing
  rw [dist_zero, dist_zero, dist_join]
  ring

/-! ### Temperature -/

lemma join_anchor (A : Lab K) (t : ℝ) :
    p.join (anchor G A t) (anchor H A t) = anchor J A t := by
  unfold anchor; rw [join_warm, join_zero]

include p in
lemma rate_sum (A : Lab K) : rate J A = rate G A + rate H A := by
  rw [rate_eq, rate_eq G, rate_eq H, ← p.join_anchor, dist_zero]

lemma lon_join (x : State G A) (y : State H A) :
    lon (p.join x y) = lon x + lon y := by
  rw [lon_eq, ← p.join_anchor, pairing_join, lon_eq, lon_eq]

lemma emit_join (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State H A) (u v) :
    Emit B f (p.join x y) (p.join u v) ↔ Emit B f x u ∧ Emit B f y v := by
  unfold Emit
  rw [← join_tens, ← join_push, join_inj]

lemma low_join (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State H A) (t : ℝ) :
    Low B f (p.join x y) t ↔ Low B f x t ∧ Low B f y t := by
  unfold Low
  rw [← p.join_anchor, emit_join]

lemma high_join {B : ALab K} (s : Shift A B) (x : State G A) (y : State H A) (t : ℝ) :
    High s (p.join x y) t ↔ High s x t ∧ High s y t := by
  unfold High
  rw [← p.join_anchor, ← join_tens, ← join_push, join_inj]

lemma caps_join (B : ALab K) (x y) (s t : ℝ) :
    Caps B (p.join x y) s t ↔ Caps B x s t ∧ Caps B y s t := by
  constructor
  · rintro ⟨h, l, u⟩
    rw [low_join] at l
    rw [high_join] at u
    exact ⟨⟨h, l.1, u.1⟩, ⟨h, l.2, u.2⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨h.le, (low_join ..).mpr ⟨h.low, h'.low⟩, (high_join ..).mpr ⟨h.high, h'.high⟩⟩

lemma join_tensPi {ι : Type*} [Fintype ι] {B : ι → Lab K} (b : Parts A B)
    (x : ∀ i, State G (B i)) (y : ∀ i, State H (B i)) :
    p.join (tensPi b x) (tensPi b y) = tensPi b (fun i => p.join (x i) (y i)) := by
  classical
  refine tensPi_induct b (fun _ _ g =>
    p.join (g G x) (g H y) = g J (fun i => p.join (x i) (y i))) (p.join_zero _) ?_ ?_
  · intro i s hi L g hg
    rw [join_tens, hg]
  · intro L e g hg
    rw [join_push, hg]

/-! ### Rays -/

/-- Rays joined (test only at zero). -/
def Rays (a : Tits (State G A)) (b : Tits (State H A)) (c : Tits (State J A)) : Prop :=
  ∀ ⦃t⦄, 0 ≤ t → p.join (a.ray 0 t) (b.ray 0 t) = c.ray 0 t

variable {p} {a : Tits (State G A)} {b : Tits (State H A)} {c : Tits (State J A)}

private lemma travel (a : Tits (State G A)) (x) {t : ℝ} (ht : 0 ≤ t) :
    dist x (a.ray x t) = t * dist a 0 := by
  simpa [abs_of_nonneg ht] using a.dist_ray x le_rfl ht

lemma Rays.norm_sq (h : p.Rays a b c) :
    dist c 0 ^ 2 = dist a 0 ^ 2 + dist b 0 ^ 2 := by
  have h' := p.dist_join 0 (a.ray 0 1) 0 (b.ray 0 1)
  rwa [join_zero, h zero_le_one, travel, travel, travel, one_mul, one_mul, one_mul]
    at h' <;> exact zero_le_one

lemma Rays.busemann (h : p.Rays a b c) (x y) :
    c.busemann 0 (p.join x y) = a.busemann 0 x + b.busemann 0 y := by
  refine tendsto_nhds_unique (c.tendsto_Q ..)
    (((a.tendsto_Q ..).add (b.tendsto_Q ..)).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  dsimp [Tits.Q]
  rw [← h ht, dist_join, h.norm_sq]
  ring

lemma Rays.join (h : p.Rays a b c) (x y) {t : ℝ} (ht : 0 ≤ t) :
    p.join (a.ray x t) (b.ray y t) = c.ray (p.join x y) t := by
  apply c.eq_ray _ _ ht
  · apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
    rw [dist_join, travel _ _ ht, travel _ _ ht, mul_pow t (dist c 0), h.norm_sq]
    exact le_of_eq (by ring)
  · rw [← c.busemann_sub 0, h.busemann, h.busemann, a.busemann_ray' _ _ ht,
      b.busemann_ray' _ _ ht, h.norm_sq]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.EN.Splice
