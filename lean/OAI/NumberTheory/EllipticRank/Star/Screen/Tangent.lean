module

public import OAI.NumberTheory.EllipticRank.Star.Screen.Chart
public import OAI.NumberTheory.RankCircuits.GWidth
import OAI.NumberTheory.RankCircuits.Bose.Assembly

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Screen
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor WireGeometry Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.RankCircuits
variable {S I E : Type} {W : Finset S → ℝ}

private lemma shrink [Fintype I] [Nonempty I] (p : Rate W)
    (x : S) (f g : I → S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, Between p.d x (f i) (g i) t) :
    W (Finset.univ.image g) ≤ t * W (Finset.univ.image f) := by
  let L := Layout.shared (id : I → I) (Fin 2)
  let T := shared I (Fin 2) ℚ
  have val (f : I → S) :
      p.real (L.map f) T = W (Finset.univ.image f) * Real.log 2 := by
    rw [show L.map f = Layout.shared f (Fin 2) by
        simp [L, Layout.shared, Layout.map_pi, Layout.map_atom]]
    simpa [FlexPrice.real, T] using congrArg (WithBot.unbotD 0) (p.val_shared f (Fin 2))
  have hi := p.real_between L T (fun _ => x) f g ht (fun i _ => h i)
  rw [val, val, val, Finset.image_const Finset.univ_nonempty, p.width_singleton,
    zero_mul, mul_zero, zero_add, ← mul_assoc] at hi
  exact le_of_mul_le_mul_right hi (Real.log_pos (by norm_num))

abbrev Box (ι : Type) := EuclideanSpace ℝ ι
abbrev Loft (ι : Type) := Box (Option ι)

variable {ι : Type}

def base (x : Loft ι) : Box ι := .toLp 2 (fun i => x (some i))
def pair (a : ℝ) (x : Box ι) : Loft ι := .toLp 2 (fun i => i.elim a x.ofLp)

@[simp] lemma base_pair (a : ℝ) (x : Box ι) : base (pair a x) = x := rfl

@[simp] lemma height_pair (a : ℝ) (x : Box ι) : pair a x none = a := rfl
@[simp] lemma pair_some (a : ℝ) (x : Box ι) (i : ι) : pair a x (some i) = x i := rfl

variable [Fintype ι]

lemma loft_dist (x y : Loft ι) :
    dist x y ^ 2 = dist (base x) (base y) ^ 2 + (x none - y none) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_option, EuclideanSpace.dist_sq_eq,
    add_comm, Real.dist_eq, sq_abs]
  rfl

local instance loftDec : DecidableEq (Loft ι) := Classical.typeDecidableEq _

private lemma halfspace {W : Finset (Loft ι) → ℝ} (p : Rate W)
    (hd : ∀ x y : Loft ι, 0 ≤ x none → 0 ≤ y none → p.d x y = dist x y)
    (s : Finset (Loft ι)) (hs : s.Nonempty) (h0 : ∀ x ∈ s, 0 ≤ x none) :
    gwidth s ≤ W s := by
  let u := Ultrafilter.of (atTop (α := ℝ))
  let A (t : ℝ) : Loft ι := pair t 0
  let f (t : ℝ) (x : Loft ι) := (1/2 : ℝ) • (A t + x)
  have height (x : Loft ι) (t : ℝ) (h : -x none ≤ t) : 0 ≤ (f t x) none := by
    simp [f, A]
    linarith
  have eventually (x : Loft ι) : ∀ᶠ t in u, 0 ≤ (f t x) none :=
    Ultrafilter.of_le _ ((eventually_ge_atTop _).mono (height x))
  have dist_f (t : ℝ) (x y : Loft ι) : dist (f t x) (f t y) = 1/2 * dist x y := by
    dsimp [f]
    rw [dist_smul₀, dist_add_left, Real.norm_of_nonneg (by norm_num)]
  let air : Bose.Air ℝ (Loft ι) ℚ (Loft ι) := {
    u := u
    site := f
    av := fun _ => trivAV ℚ
    width := fun _ => (2:ℝ) • W
    price := fun _ => p.scale_triv zero_lt_two
    metric := fun x y => tendsto_const_nhds.congr' (by
      filter_upwards [eventually x, eventually y] with t hx hy
      rw [Price.scale_triv_d, hd _ _ hx hy, dist_f]
      ring)
  }
  apply le_of_tendsto (air.width_limit s hs)
  filter_upwards [show ∀ᶠ t in air.u, (0:ℝ) ≤ t from
    Ultrafilter.of_le _ (eventually_ge_atTop _)] with t ht
  have := hs.to_subtype
  have hm (x : s) : Between p.d (A t) x (f t x) (1/2) := by
    have ha : 0 ≤ A t none := ht
    have hx := h0 x.1 x.2
    have hf := height x t ((neg_nonpos.mpr hx).trans ht)
    rw [Between, hd _ _ ha hf, hd _ _ ha hx, hd _ _ hf hx]
    simp only [dist_eq_norm,
      show A t - f t x = (1/2 : ℝ) • (A t - x.val) by dsimp [f]; module,
      show f t x - x.val = (1/2 : ℝ) • (A t - x.val) by dsimp [f]; module,
      norm_smul]
    norm_num
  have h := shrink p (A t) (Subtype.val : s → Loft ι) (f t ∘ Subtype.val)
    ⟨by norm_num, by norm_num⟩ hm
  change W (Finset.univ.image (f t ∘ (Subtype.val : s → Loft ι))) ≤ 1/2 * W (Finset.univ.image (Subtype.val : s → Loft ι)) at h
  rw [←Finset.image_image,
    show Finset.univ.image (Subtype.val : s → Loft ι) = s by ext; simp] at h
  change 2 * W (s.image (f t)) ≤ W s
  linarith

def floor (s : Finset (Box ι)) := s.image (pair 0)
def tent (s : Finset (Box ι)) (a : ℝ) := insert (pair a 0) (floor s)

variable [Price.Geometry] {p : Rate W} {f : Box ι → S} {z : S}

private lemma tangent (h : Stationary p f z) {D : ℝ} (hD : 0 < D) (eD : p.d (f 0) z = D)
    (g : Box ι → ℝ → S) (g0 : ∀ x, g x 0 = f x)
    (hg : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → Between p.d (f x) z (g x t) t)
    (s : Finset (Box ι)) :
    gwidth (tent s D) ≤ W (insert z (s.image f)) := by
  let a (x : Loft ι) := max (x none) 0 / D
  have ha (x : Loft ι) : 0 ≤ a x := by dsimp [a]; positivity
  let σ (t : ℝ) (x : Loft ι) := g (t • base x) (t * a x)
  have ray (x : Loft ι) : Ray p f z (base x) (a x) (σ · x) := by
    filter_upwards [ev_unit (ha x)] with t ht using hg _ _ ht
  let r (t : ℝ) := if 0 < t then t⁻¹ else 1
  have pos (t : ℝ) : 0 < r t := by dsimp [r]; split <;> positivity

  let u := Ultrafilter.of sliver
  let P (t : ℝ) := (p.pull (σ t)).scale_triv (pos t)
  let d (x y : Loft ι) := Real.sqrt
    (dist (base x) (base y) ^ 2 + (a x - a y) ^ 2 * D ^ 2)
  have tend (x y : Loft ι) :
      Tendsto (fun t => (P t).d x y) u (𝓝 (d x y)) := by
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
    have lim := (h.dists (ha x) (ha y) (ray x) (ray y)).sqrt
    rw [eD] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [←div_pow, Real.sqrt_sq (div_nonneg (p.d_nonneg ..) ht.le)]
    simp [P, r, ht, div_eq_inv_mul]
  obtain ⟨W', q, -, qd, qw⟩ := Price.compact u P fun x y =>
    ⟨_, (tend x y).eventually (ge_mem_nhds (lt_add_one (d x y)))⟩
  have hs : (tent s D).Nonempty := Finset.insert_nonempty _ _
  have dim (x y : Loft ι) (hx : 0 ≤ x none) (hy : 0 ≤ y none) : q.d x y = dist x y := by
    rw [tendsto_nhds_unique (qd x y) (tend x y)]
    have e : (a x - a y)^2 * D^2 = (x none - y none)^2 := by
      dsimp [a]; rw [max_eq_left hx, max_eq_left hy]; field_simp
    dsimp [d]; rw [e, ← loft_dist, Real.sqrt_sq dist_nonneg]
  refine (halfspace q dim _ hs ?_).trans ?_
  · simp [tent, floor, hD.le]
  apply le_of_tendsto (qw _ hs)
  apply Ultrafilter.of_le
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with t ht
  change r t * W ((tent s D).image (σ t)) ≤ _
  rw [show r t = t⁻¹ by simp [r, ht.1], inv_mul_le_iff₀ ht.1]
  let v (i : Option s) : Loft ι := i.elim (pair D 0) (pair 0 ∘ Subtype.val)
  let b (i : Option s) : S := i.elim z (f ∘ Subtype.val)
  rw [show tent s D = Finset.univ.image v by
        ext; simp [tent, floor, Option.exists, v]; grind,
    Finset.image_image,
    show insert z (s.image f) = Finset.univ.image b by
        ext; simp [Option.exists, b]; grind]
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  apply shrink p (f 0) b (σ t ∘ v) ⟨ht.1.le, ht.2⟩
  rintro (_|i)
  · simpa [v,b,σ,a,max_eq_left hD.le,hD.ne'] using hg 0 t ⟨ht.1.le, ht.2⟩
  · simp [v,b,σ,a,g0, Between, h.flat, norm_smul, Real.norm_of_nonneg ht.1.le]
    rw [dist_comm, dist_eq_norm, show i.val - t • i.val = (1-t) • i.val by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg h1]

theorem Stationary.width (h : Stationary p f z) {D : ℝ}
    (hD : 0 < D) (eD : p.d (f 0) z = D) (s : Finset (Box ι)) :
    gwidth (tent s D) ≤ W (insert z (s.image f)) := by
  let I := Box ι × Set.Icc (0:ℝ) 1
  let j : S → S ⊕ I := Sum.inl
  obtain ⟨_, q, qext, m⟩ := Price.Geometry.insert_many p
    (fun i : I => f i.1) (fun _ => z) (fun i => i.2.1) (fun i => i.2.2)
  have h' : Stationary q (j ∘ f) (j z) := by
    constructor
    · intro x y; simpa only [j, Function.comp_apply, qext.d] using h.flat x y
    · intro x; simpa only [j, Function.comp_apply, qext.d] using h.still x
  -- Keep the Finset instances of the abstract lemmas above.
  let : DecidableEq (S ⊕ I) := fun _ _ => Classical.propDecidable _
  rw [← qext.width (Finset.insert_nonempty ..), Finset.image_insert, Finset.image_image]
  let g (x : Box ι) (t : ℝ) := if ht : t ≠ 0 ∧ t ∈ Set.Icc (0:ℝ) 1
    then Sum.inr ((x,⟨t,ht.2⟩) : I) else j (f x)
  refine tangent h' hD ((qext.d _ _).trans eD) g (by simp [g]) ?_ s
  intro x t ht
  by_cases e : t = 0
  · subst t
    simp [Between, g]
  · rw [show g x t = .inr (x,⟨t,ht⟩) by simp [g,e,ht.1,ht.2]]
    exact m (x,⟨t,ht⟩)
