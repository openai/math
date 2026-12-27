module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Saturation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Calculus of planes, cubes and saturation (independent of tensor geometry). -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace Plane

open CAT

variable {k : ℕ}

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

def emb : Plane k ≃ₗ[ℝ] E k := (WithLp.linearEquiv 2 ℝ (Plane k)).symm

theorem nonneg {x y : Plane k} : 0 ≤ euclid x y := Real.sqrt_nonneg _

theorem sq (x y : Plane k) : euclid x y ^ 2 = ∑ i, (x i - y i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem dist_emb (x y : Plane k) : dist (emb x) (emb y) = euclid x y := by
  rw [← sq_eq_sq₀ dist_nonneg nonneg, EuclideanSpace.dist_sq_eq,sq]
  simp only [Real.dist_eq,sq_abs]
  rfl

@[simp] theorem symm_dist (x y : E k) : euclid (emb.symm x) (emb.symm y) = dist x y := by
  rw [← dist_emb]
  simp

theorem pos {x y : Plane k} (h : x ≠ y) : 0 < euclid x y := by
  rw [← dist_emb]
  exact dist_pos.mpr (emb.injective.ne h)

theorem comm (x y : Plane k) : euclid x y = euclid y x := by
  rw [← dist_emb, ← dist_emb]
  exact dist_comm ..

theorem triangle (x y z : Plane k) : euclid x z ≤ euclid x y + euclid y z := by
  simpa using dist_triangle (emb x) (emb y) (emb z)

theorem scale (r : ℝ) (x y : Plane k) :
    euclid (r • x) (r • y) = |r| * euclid x y := by
  rw [← dist_emb, ← dist_emb,map_smul,map_smul,dist_smul₀,Real.norm_eq_abs]

@[simp] theorem add_left (x y z : Plane k) : euclid (x+y) (x+z) = euclid y z := by
  rw [← dist_emb, ← dist_emb,map_add,map_add,dist_add_left]

theorem ray_opposite (r : ℝ) (i : Fin k) (b : Bool) : ray r i (!b) = -ray r i b := by
  ext j
  by_cases h : i = j <;> cases b <;> simp [h]

theorem ray_dist (r : ℝ) (i : Fin k) :
    euclid (ray r i false) (ray r i true) = 2 * |r| := by
  rw [show ray r i true = -ray r i false from ray_opposite r i false]
  conv_rhs => rw [← euclid_ray_zero r i false]
  rw [← dist_emb, ← dist_emb,map_neg,map_zero,dist_zero_right,dist_eq_norm,
      sub_neg_eq_add, ← two_smul ℝ, norm_smul]
  norm_num

def corner (r : ℝ) (b : Fin k → Bool) : Plane k :=
  fun i => if b i then r else -r

theorem corner_opposite (r : ℝ) (b : Fin k → Bool) :
    corner r (fun i => !(b i)) = -corner r b := by
  ext i
  cases h : b i <;> simp [corner,h]

theorem corner_dist (r : ℝ) (a b : Fin k → Bool) :
    euclid (corner r a) (corner r b)^2 = ∑ i, if a i = b i then 0 else (2*r)^2 := by
  rw [sq]
  apply Finset.sum_congr rfl
  intro i _
  cases h : a i <;> cases h' : b i <;> simp [corner,h,h'] <;> ring


theorem convex_corner {s : Set (Plane k)} (h : Convex ℝ s) {r : ℝ}
    (hc : ∀ b, corner r b ∈ s) (i b) : ray r i b ∈ s := by
  convert h (hc (fun _ => b)) (hc (fun j => if i = j then b else !b))
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num) using 1
  ext j
  cases b <;> by_cases hi : i = j <;> simp [corner,hi] <;> ring

/-- The inner box with axis frame of radius R. -/
def Inside (R : ℝ) (x : Plane k) : Prop := ∀ i, |k*x i| ≤ R

theorem convex_inside (hk : 0 < k) {s : Set (Plane k)} (h : Convex ℝ s)
    {R : ℝ} (hR : 0 < R) (hc : ∀ i b, ray R i b ∈ s)
    {x} (hx : Inside R x) : x ∈ s := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hr (i) : ray (k*x i) i true ∈ s := by
    obtain ⟨hn,hp⟩ := abs_le.mp (hx i)
    convert h (hc i true) (hc i false)
      (a := (R+k*x i)/(2*R)) (b := (R-k*x i)/(2*R))
      (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) (by positivity))
      (by field_simp; ring) using 1
    ext j
    by_cases hi : i = j <;> simp [hi]
    field_simp
    ring
  convert h.sum_mem (w:=fun _ : Fin k => (k:ℝ)⁻¹) (t:=Finset.univ)
    (fun _ _ => by positivity) (by simp [hk'.ne']) (fun i _ => hr i) using 1
  ext i
  simp [inv_mul_cancel_left₀ hk'.ne']

open _root_.Filter Filter

theorem eventually_inside (x : Plane k) : ∀ᶠ r in atTop, Inside r x :=
  eventually_all.mpr fun _ => eventually_ge_atTop _

variable {Y : Type} [MetricSpace Y] [CAT0 Y]

theorem extend [CompleteSpace Y] [Nonempty Y] {ι : Type} (x : ι → Plane k) (y : ι → Y)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i j, dist (y i) (y j) ≤ L * euclid (x i) (x j)) :
    ∃ f : Plane k → Y, (∀ a b, dist (f a) (f b) ≤ L * euclid a b) ∧ ∀ i, f (x i) = y i := by
  obtain ⟨f,hf,he⟩ := kirszbraun (fun i => emb (x i)) y hL (by simpa)
  exact ⟨fun p => f (emb p), fun a b => by simpa using hf (emb a) (emb b), he⟩

/-- Antipodally saturated points of a contraction. -/
def sat (f : Plane k → Y) := {x | dist (f x) (f (-x)) = euclid x (-x)}

variable {f g : Plane k → Y} (hf : ∀ x y, dist (f x) (f y) ≤ euclid x y)

omit [CAT0 Y] in
private theorem mem_sat (x) : x ∈ sat f ↔ emb x ∈ saturated (f ∘ emb.symm) 1 := by
  simp [sat,saturated]
  rw [← dist_emb,map_neg]

include hf

omit [CAT0 Y] in
private theorem lipE (x y) :
    dist ((f ∘ emb.symm) x) ((f ∘ emb.symm) y) ≤ 1*dist x y := by
  simpa [Function.comp] using hf (emb.symm x) (emb.symm y)

theorem convex_sat : Convex ℝ (sat f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sat] at hx hy ⊢
  rw [map_add,map_smul,map_smul]
  exact convex_saturated (lipE hf) hx hy ha hb hab

theorem dist_of_sat {x y} (hx : x ∈ sat f) (hy : y ∈ sat f) :
    dist (f x) (f y) = euclid x y := by
  rw [mem_sat] at hx hy
  simpa using dist_of_saturated (lipE hf) hx hy

theorem mix_of_dist {x y} (hd : dist (f x) (f y) = euclid x y)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f ((1-t) • x + t • y) = mix t (f x) (f y) := by
  apply IsMix.eq_mix _ ht
  have h := isMix_mix ht (emb x) (emb y)
  rw [mix_eq_smul ht,← map_smul,← map_smul,← map_add] at h
  simp only [IsMix,dist_emb] at h
  unfold IsMix
  rw [hd]
  exact ⟨(hf ..).trans h.1, (hf ..).trans h.2⟩

theorem convex_near (hg : ∀ x y, dist (g x) (g y) ≤ euclid x y) (C : ℝ) :
    Convex ℝ {x | x ∈ sat f ∧ x ∈ sat g ∧ dist (f x) (g x) ≤ C} := by
  rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb hab
  refine ⟨convex_sat hf hx hy ha hb hab, convex_sat hg hx' hy' ha hb hab, ?_⟩
  obtain rfl : a = 1-b := by linarith
  have ht : b ∈ Set.Icc (0:ℝ) 1 := ⟨hb, by linarith⟩
  rw [mix_of_dist hf (dist_of_sat hf hx hy) ht, mix_of_dist hg (dist_of_sat hg hx' hy') ht]
  refine (dist_mix_mix_le ht ..).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hx'' ha, mul_le_mul_of_nonneg_left hy'' hb]

omit hf

/-- Extend a cube realization up to scaling on any prescribed inner box. -/
theorem inside_cube [CompleteSpace Y] (hk : 0 < k)
    (c : (Fin k → Bool) → Y) {r : ℝ} (hr : 0 < r)
    (h : ∀ x y, dist (c x) (c y) ^ 2 = ∑ i, if x i = y i then 0 else r)
    {R : ℝ} (hR : 0 < R) :
    ∃ s : ℝ, 0 < s ∧ ∃ f : Plane k → Y,
        ∀ x y, Inside R x → Inside R y → s * dist (f x) (f y) = euclid x y := by
  have : Nonempty Y := ⟨c (fun _ => false)⟩
  let r' := Real.sqrt r / 2
  have hr' : 0 < r' := by unfold r'; positivity
  have he x y : dist (c x) (c y) = euclid (corner r' x) (corner r' y) := by
    rw [← sq_eq_sq₀ dist_nonneg nonneg,h,corner_dist,
        show (2*r')^2 = r from by
          rw [show 2*r' = Real.sqrt r from by unfold r'; ring,Real.sq_sqrt hr.le]]
  obtain ⟨f,hf,hc⟩ := extend (corner r') c zero_le_one (by simp [he])
  simp only [one_mul] at hf
  have hs : ∀ i b, ray r' i b ∈ sat f := convex_corner (convex_sat hf) (by
    intro b
    change dist _ _ = _
    rw [← corner_opposite,hc,hc,he])
  let a := r'/R
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a⁻¹, by positivity, fun x => f (a • x), ?_⟩
  have hm x (hx : Inside R x) : a • x ∈ sat f := by
    apply convex_inside hk (convex_sat hf) hr' hs
    intro i
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm,abs_mul,abs_of_pos ha]
    calc
      _ ≤ a*R := mul_le_mul_of_nonneg_left (hx i) ha.le
      _ = r' := div_mul_cancel₀ _ hR.ne'
  intro x y hx hy
  rw [dist_of_sat hf (hm _ hx) (hm _ hy),scale,abs_of_pos ha,inv_mul_cancel_left₀ ha.ne']

end Plane
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
