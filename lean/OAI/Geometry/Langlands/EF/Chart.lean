module

public import OAI.Geometry.Langlands.EF.World
import OAI.NumberTheory.Langlands.CAT0Flat
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Extending symmetric Euclidean charts

Given a piece of Euclidean space, centrally symmetric, realized in a
CAT(0) space with antipodal distances correct and all other distances
contracted or correct, we can realize its whole convex hull isometrically.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Chart

open NumberTheory.Langlands

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

def mix (a b : E) (t : ℝ) := (1 - t) • a + t • b

structure Good (s : Set (E × X)) : Prop where
  le : ∀ {p}, p ∈ s → ∀ {q}, q ∈ s → dist p.2 q.2 ^ 2 ≤ dist p.1 q.1 ^ 2
  antipode : ∀ {p}, p ∈ s → ∃ y, (-p.1, y) ∈ s ∧ dist p.1 (-p.1) ^ 2 ≤ dist p.2 y ^ 2

private theorem dist_neg_sq (a : E) :
    dist a (-a) ^ 2 = 4 * ‖a‖ ^ 2 := by
  rw [dist_eq_norm_sub, sub_neg_eq_add, ← two_smul ℝ a, norm_smul]
  norm_num
  ring

private theorem dist_mix_sq (a b c : E) (t : ℝ) :
    dist (mix a b t) c ^ 2 =
      (1 - t) * dist a c ^ 2 + t * dist b c ^ 2 - t * (1-t) * dist a b ^ 2 := by
  simp only [mix, dist_eq_norm_sub, norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm a b]
  ring

private theorem dist_mix_neg_sq (a b : E) (t : ℝ) :
    dist (mix a b t) (-mix a b t) ^ 2 =
      (1-t) * dist a (-a) ^ 2 + t * dist b (-b) ^ 2 - 4*t*(1-t)*dist a b^2 := by
  simp only [dist_neg_sq]
  have h := dist_mix_sq a b 0 t
  simp only [dist_zero_right] at h
  linear_combination 4*h

private theorem mix_neg (a b : E) (t : ℝ) :
    mix (-a) (-b) t = -mix a b t := by
  simp only [mix, smul_neg, neg_add]

private theorem parallelogram (a b : E) :
    dist a (-a) ^ 2 + dist b (-b) ^ 2 =
      dist a b ^ 2 + dist b (-a) ^ 2 + dist (-a) (-b) ^ 2 + dist (-b) a ^ 2 := by
  rw [dist_neg_sq, dist_neg_sq]
  simp only [dist_eq_norm_sub, norm_sub_sq_real, norm_neg,
    inner_neg_left, inner_neg_right]
  rw [real_inner_comm a b]
  ring

variable [CAT0 X] {s : Set (E × X)}

private theorem quad_exact {a b : E} {x x' y y' : X}
    (xx : dist a (-a)^2 ≤ dist x x'^2) (yy : dist b (-b)^2 ≤ dist y y'^2)
    (xy : dist x y^2 ≤ dist a b^2) (yx' : dist y x'^2 ≤ dist b (-a)^2)
    (x'y' : dist x' y'^2 ≤ dist (-a) (-b)^2) (y'x : dist y' x^2 ≤ dist (-b) a^2) :
    dist x y^2 = dist a b^2 := by
  refine xy.antisymm ?_
  linear_combination xx + yy + yx' + x'y' + y'x + CAT0.squared_diagonals x y x' y'
    - parallelogram a b

theorem Good.sq (hs : Good s) {p q} (hp : p ∈ s) (hq : q ∈ s) :
    dist p.2 q.2 ^ 2 = dist p.1 q.1 ^ 2 := by
  obtain ⟨_, hp', ep⟩ := hs.antipode hp
  obtain ⟨_, hq', eq⟩ := hs.antipode hq
  exact quad_exact ep eq (hs.le hp hq) (hs.le hq hp') (hs.le hp' hq') (hs.le hq' hp)

theorem Good.eq (hs : Good s) {p q} (hp : p ∈ s) (hq : q ∈ s) :
    dist p.2 q.2 = dist p.1 q.1 :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hs.sq hp hq)

variable {a b : E} {x x' y y' : X} {t : ℝ}

private theorem Good.mix_bound (hs : Good s) (hx : (a, x) ∈ s) (hy : (b, y) ∈ s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {p} (hp : p ∈ s) :
    dist (interp x y t) p.2 ^ 2 ≤ dist (mix a b t) p.1 ^ 2 := by
  rw [dist_mix_sq, ← hs.sq hx hp, ← hs.sq hy hp, ← hs.sq hx hy]
  exact dist_interp_sq_le _ _ _ ht ht'

-- Diagonal is flat with each other vertex: insert symmetric parameters
-- on that diagonal and observe again a contracted parallelogram.
private theorem Good.flat (hs : Good s)
    (hx : (a, x) ∈ s) (hx' : (-a, x') ∈ s) (hy : (b, y) ∈ s) :
    FlatTriangle x x' y := by
  obtain ⟨y', hy', ey⟩ := hs.antipode hy
  intro t ht ht'
  have hx'' : (- -a, x) ∈ s := by rwa [neg_neg]
  have ex : dist (mix a (-a) t) (-mix a (-a) t)^2 ≤
      dist (interp x x' t) (interp x' x t)^2 := by
    rw [← interp_one_sub x x', dist_interp_interp _ _ ht ht'
      (sub_nonneg.mpr ht') (sub_le_self _ ht), mul_pow, sq_abs, hs.sq hx hx',
      dist_mix_neg_sq]
    simp only [neg_neg, dist_comm (-a) a]
    exact le_of_eq (by ring)
  rw [hs.sq hx hy, hs.sq hx' hy, hs.sq hx hx', ← dist_mix_sq]
  apply quad_exact ex ey (hs.mix_bound hx hx' ht ht' hy)

  · rw [dist_comm, dist_comm _ (-mix ..), ← mix_neg]
    exact hs.mix_bound hx' hx'' ht ht' hy
  · rw [← mix_neg]
    exact hs.mix_bound hx' hx'' ht ht' hy'
  · rw [dist_comm, dist_comm _ (mix ..)]
    exact hs.mix_bound hx hx' ht ht' hy'

private theorem Good.mix_antipode (hs : Good s)
    (hx : (a, x) ∈ s) (hx' : (-a, x') ∈ s)
    (hy : (b, y) ∈ s) (hy' : (-b, y') ∈ s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (mix a b t) (-mix a b t)^2 ≤
      dist (interp x y t) (interp x' y' t)^2 := by
  have hx'' : (- -a, x) ∈ s := by rwa [neg_neg]
  have h₁ := (hs.flat hx' hx'' hy').swap_right t ht ht'
  have h₂ := (hs.flat hy hy' hx).swap_right.swap_left t ht ht'
  have eq : dist x' y' = dist x y := by
    rw [hs.eq hx' hy', hs.eq hx hy]
    exact dist_neg_neg ..
  have q := CAT0.quadrilateral x (interp x y t) y' (interp x' y' t)
  rw [dist_comm x (interp x' ..), dist_comm x (interp x ..),
      dist_interp_left _ _ ht ht', dist_comm y' (interp ..), dist_interp_right _ _ ht ht',
      h₁, h₂, dist_comm x' x, dist_comm y' x, eq] at q
  rw [dist_mix_neg_sq, ← hs.sq hx hx', ← hs.sq hy hy', ← hs.sq hx hy]
  linear_combination q

private def grow (s : Set (E × X)) : Set (E × X) :=
  {r | ∃ p ∈ s, ∃ q ∈ s, ∃ t ∈ Set.Icc (0:ℝ) 1,
    (mix p.1 q.1 t, interp p.2 q.2 t) = r}

private theorem Good.grow_good (hs : Good s) : Good (grow s) := by
  constructor
  · rintro _ ⟨p, hp, q, hq, t, ht, rfl⟩ _ ⟨p', hp', q', hq', t', ht', rfl⟩
    dsimp only
    rw [dist_mix_sq, ← hs.sq hp hq]
    apply (dist_interp_sq_le _ _ _ ht.1 ht.2).trans
    apply sub_le_sub _ le_rfl
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
      rw [dist_comm, dist_comm _ (mix ..)]
      exact hs.mix_bound hp' hq' ht'.1 ht'.2 hp
    · apply mul_le_mul_of_nonneg_left _ ht.1
      rw [dist_comm, dist_comm _ (mix ..)]
      exact hs.mix_bound hp' hq' ht'.1 ht'.2 hq
  · rintro _ ⟨p, hp, q, hq, t, ht, rfl⟩
    obtain ⟨_, hp', -⟩ := hs.antipode hp
    obtain ⟨_, hq', -⟩ := hs.antipode hq
    refine ⟨_, ⟨_, hp', _, hq', t, ht, ?_⟩, hs.mix_antipode hp hp' hq hq' ht.1 ht.2⟩
    simp only [mix_neg]

theorem Good.enlarge (hs : Good s) :
    ∃ m, s ⊆ m ∧ Good m ∧
      ∀ {a b} (_ : a ∈ Prod.fst '' m) (_ : b ∈ Prod.fst '' m) {t : ℝ},
        0 ≤ t → t ≤ 1 → mix a b t ∈ Prod.fst '' m := by
  refine Exists.elim (zorn_subset_nonempty {u | Good u} ?chain s hs) ?_
  · intro c hg h _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · rintro p ⟨u, hu, hp⟩ q ⟨v, hv, hq⟩
      rcases h.total hu hv with huv|hvu
      · exact Good.le (hg hv) (huv hp) hq
      · exact Good.le (hg hu) hp (hvu hq)
    · rintro p ⟨u, hu, hp⟩
      obtain ⟨_, hm, he⟩ := Good.antipode (hg hu) hp
      exact ⟨_, ⟨_, hu, hm⟩, he⟩
  · rintro m ⟨hsub, hgood, hmax⟩
    refine ⟨m, hsub, hgood, ?_⟩
    have hi : m ⊆ grow m := by
      rintro p hp
      exact ⟨p, hp, p, hp, 0, ⟨le_rfl, zero_le_one⟩, by simp [mix]⟩
    have hi' : grow m ⊆ m := hmax (Good.grow_good hgood) hi
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ t ht ht'
    exact ⟨_, hi' ⟨p, hp, q, hq, t, ⟨ht, ht'⟩, rfl⟩, rfl⟩

end OAI.Geometry.Langlands.EF.Chart
