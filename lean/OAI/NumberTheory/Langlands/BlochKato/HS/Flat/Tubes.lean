module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Scale
import Mathlib.Tactic.Module

/-!
# Parallel tubes

In the Euclidean limiting-flat experiment from X8, the proximal outputs
above the flat form a parallel flat. Its displacement length is constant;
so is the rescaled horizontal-degree change.

Proof in outline: subtract the squared flat metric from the squared
distance to a proximal output, and add a linear term from the flat's
degree. The resulting function is convex by CAT(0), and bounded above
by optimality. Hence it is constant. This gives all cross-distances in
terms of the displacement length at the output. The quadrilateral
inequality and nonexpansiveness now imply that out-to-out distances
are again Euclidean. The remaining constancy claims follow by convexity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Flat
open Filter
open scoped Topology RealInnerProductSpace

variable {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
  {U : UFrame I} {S : I → Slice lam c Lip}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


private lemma const_of_convex (f : E → ℝ) (hb : ∃ c, ∀ x, f x ≤ c)
    (hm : ∀ x y, f (mix x y (1/2)) ≤ (f x + f y)/2) (x y : E) : f x = f y := by
  let b := ⨆ x, f x
  have he (x) : f x = b := by
    have hu (x) : f x ≤ b :=
      le_ciSup (by obtain ⟨c,h⟩ := hb; exact ⟨c,Set.forall_mem_range.mpr h⟩) x
    have : b ≤ (f x + b)/2 := by
      refine ciSup_le fun z => ?_
      let w := z+z-x
      have hw : mix x w (1/2) = z := by unfold mix w; module
      have := hm x w
      rw [hw] at this
      linarith [hu w]
    linarith [hu x]
  rw [he, he]

variable (v : Flat U S E)

lemma cross_exists (x y : E) : ∃ d, v.Sep (v.pt y) (v.out x) d := by
  have hb := (v.sep_pt y x).eventually (gt_mem_nhds (lt_add_one _))
  refine bounded_ultra (r := dist y x+1+v.k) ?_
  filter_upwards [v.good_pt x,hb] with i hg hi
  rw [abs_of_nonneg ((S i).sep_nonneg ..)]
  exact ((S i).sep_triangle _ _ _).trans
    (add_le_add (le_of_lt hi) ((S i).sep_move hg))

def cross (x y : E) := (v.cross_exists x y).choose

lemma sep_cross (x y : E) : v.Sep (v.pt y) (v.out x) (v.cross x y) :=
  (v.cross_exists x y).choose_spec

lemma diag_le (x) : v.cross x x ≤ v.k := le_of_tendsto (v.sep_cross x x) <|
  (v.good_pt x).mono fun i => (S i).sep_move

private def contrast (x y : E) : ℝ := v.cross x y ^ 2 - dist y x ^ 2 + 2 * ⟪v.a,y⟫

private lemma contrast_mid (x y z) :
    v.contrast x (mix y z (1/2)) ≤ (v.contrast x y + v.contrast x z) / 2 := by
  let r : ℝ := 1/2
  let p := mix y z r
  have h := (v.sep_cross x p).of_left (geo_mid v.sep_pt y z).symm
  have hb := le_of_tendsto_of_tendsto' (h.pow 2)
      (((((v.sep_cross x y).pow 2).const_mul (1-r)).add
        (((v.sep_cross x z).pow 2).const_mul r)).sub
        (((v.sep_pt y z).pow 2).const_mul (r*(1-r))))
      (fun i => (S i).sep_comp _ _ _ (by norm_num [r]) (by norm_num [r]))

  have hl : ⟪v.a,p⟫ = (1-r) * ⟪v.a,y⟫ + r * ⟪v.a,z⟫ := by
    simp only [p, mix, inner_add_right, real_inner_smul_right]
  change v.contrast x p ≤ _
  unfold contrast
  rw [hl]
  dsimp [p,r] at *
  rw [dist_mix]
  linarith only [hb]

lemma degree_diff (x y) :
    Tendsto (fun i => (S i).δ (S i).D (v.pt x i) (v.pt y i)) U.f
      (𝓝 (⟪v.a,x⟫ - ⟪v.a,y⟫)) :=
  ((v.degree x).sub (v.degree y)).congr fun i => by
    simp only [pt, Slice.δ, ← sub_div, sub_sub_sub_cancel_right]

lemma horiz_diff (x y) :
    Tendsto (fun i => (S i).δ (S i).h (v.pt x i) (v.pt y i)) U.f
      (𝓝 ⟪v.g,x-y⟫) := by
  rw [inner_sub_right]
  exact ((v.horizontal x).sub (v.horizontal y)).congr fun i => by
    simp only [pt, Slice.δ, ← sub_div, sub_sub_sub_cancel_right]

private lemma contrast_bound (x) : ∃ b, ∀ y, v.contrast x y ≤ b := by
  refine ⟨2 * (|Lip v.k| * v.k + ⟪v.a,x⟫), fun y => ?_⟩
  have hb : v.cross x y ^ 2 - dist y x ^ 2 ≤
      2 * (|Lip v.k| * v.k + (⟪v.a,x⟫ - ⟪v.a,y⟫)) := by
    refine le_of_tendsto_of_tendsto
      (((v.sep_cross x y).pow 2).sub ((v.sep_pt y x).pow 2))
      (((v.degree_diff x y).const_add _).const_mul _) ?_

    filter_upwards [v.good_pt x,v.good_pt y] with i hx hy
    rw [(S i).sep_comm (v.pt y i) (v.out x i), (S i).sep_comm (v.pt y i) (v.pt x i)]
    have h₁ := ((S i).D_bound hx ((S i).mem ((S i).good_out hx))).trans
      (mul_le_mul_of_nonneg_left ((S i).sep_move hx) (abs_nonneg _))
    have h₂ := (S i).gap' (v.pt x i) ((S i).mem hy)
    unfold out
    simp only [Slice.δ,sub_div] at *
    linarith only [h₁,h₂,sq_nonneg ((S i).sep ((S i).P (v.pt x i)) (v.pt x i))]
  unfold contrast
  linarith only [hb]

private lemma cross_eq_diag (x y) :
    v.cross x y ^ 2 = v.cross x x ^ 2 + dist x y ^ 2 - 2 * ⟪v.a,y-x⟫ := by
  have h := const_of_convex (v.contrast x) (v.contrast_bound x) (v.contrast_mid x) y x
  unfold contrast at h
  rw [dist_comm y x, dist_self] at h
  rw [inner_sub_right]
  linarith

lemma sep_out (x y) : v.Sep (v.out x) (v.out y) (dist x y) := by
  obtain ⟨d,hd⟩ : ∃ d, v.Sep (v.out x) (v.out y) d := by
    refine bounded_ultra (r := dist x y + 1) ?_
    filter_upwards [(v.sep_pt x y).eventually (gt_mem_nhds (lt_add_one _))] with i hi
    rw [abs_of_nonneg ((S i).sep_nonneg ..)]
    exact ((S i).sep_P ..).trans (le_of_lt hi)
  have he : d = dist x y := by
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto' hd (v.sep_pt x y) fun i => (S i).sep_P ..
    -- diagonals: pt x -- out y, pt y -- out x
    have h := le_of_tendsto_of_tendsto'
      (((v.sep_cross y x).pow 2).add ((v.sep_cross x y).pow 2))
      (((((v.sep_pt x y).pow 2).add ((v.sep_cross y y).pow 2)).add
        (hd.symm.pow 2)).add ((v.sep_cross x x).symm.pow 2))
      (fun i => (S i).sep_diags ..)
    rw [v.cross_eq_diag y x, v.cross_eq_diag x y, inner_sub_right, inner_sub_right,
      dist_comm y x] at h
    exact le_of_sq_le_sq (by linarith only [h]) hd.nonneg
  rwa [← he]

def r := v.cross 0 0

private lemma cross_diag (x) : v.cross x x = v.r := by
  refine const_of_convex (fun x => v.cross x x) ⟨v.k,v.diag_le⟩ ?_ x 0
  intro x y
  let p := mix x y (1/2)

  refine (le_of_tendsto_of_tendsto'
    (((v.sep_cross p p).of_left (geo_mid v.sep_pt x y).symm).of_right
      (geo_mid v.sep_out x y).symm)
    (((v.sep_cross x x).const_mul (1-1/2)).add ((v.sep_cross y y).const_mul (1/2)))
    (fun i => (S i).sep_interp _ _ _ _ (by norm_num) (by norm_num))).trans ?_
  exact le_of_eq (by ring)

lemma cross_eq (x y) :
    v.cross x y ^ 2 = v.r ^ 2 + dist x y ^ 2 - 2 * ⟪v.a,y-x⟫ := by
  rw [v.cross_eq_diag, v.cross_diag]

abbrev costAt (x : E) (i) := (S i).δ (S i).h (v.out x i) (v.pt x i)

private lemma cost_bound (x) :
    ∀ᶠ i in U.f, |v.costAt x i| ≤ |Lip v.k| * v.k := by
  filter_upwards [v.good_pt x,v.good_out x] with i hp ho
  exact ((S i).h_abs hp ho).trans (mul_le_mul_of_nonneg_left ((S i).sep_move hp) (abs_nonneg _))

lemma cost_exists (x) : ∃ b, Tendsto (v.costAt x) U.f (𝓝 b) :=
  bounded_ultra (v.cost_bound x)

def cost (x) := (v.cost_exists x).choose

lemma tendsto_cost (x) : Tendsto (v.costAt x) U.f (𝓝 (v.cost x)) :=
  (v.cost_exists x).choose_spec

def h := v.cost 0

private lemma cost_mid (x y) :
    (v.cost x + v.cost y)/2 ≤ v.cost (mix x y (1/2)) := by
  let p := mix x y (1/2)
  have hi := geo_mid v.sep_out x y

  have H (z) : Tendsto (fun i => (S i).δ (S i).h (v.out z i) (v.pt 0 i)) U.f
      (𝓝 (v.cost z + ⟪v.g,z⟫)) :=
    ((v.tendsto_cost z).add (v.horizontal z)).congr fun i => by
      simp only [costAt, Slice.δ, pt, ← add_div, sub_add_sub_cancel]
  have hb : ((v.cost x + ⟪v.g,x⟫) + (v.cost y + ⟪v.g,y⟫))/2 ≤
      v.cost p + ⟪v.g,p⟫ + |Lip v.k| * 0 := by
    refine le_of_tendsto_of_tendsto (((H x).add (H y)).div_const _)
      ((H p).add (hi.symm.const_mul _)) ?_
    filter_upwards [v.good_out x,v.good_out y,v.good_out p] with i hx hy hp
    have h0 : 0 ≤ (1/2:ℝ) := by norm_num
    have h1 : (1/2:ℝ) ≤ 1 := by norm_num
    have hum := (S i).concave.1 ((S i).mem hx) ((S i).mem hy) h0 h1
    refine LE.le.trans ?_ (add_le_add (le_refl _) ((S i).h_bound hp hum))
    have hc := (S i).concave.2 ((S i).mem hx) ((S i).mem hy) h0 h1
    unfold Slice.δ
    have ht := (S i).t_pos
    field_simp
    linarith only [hc]
  have hp : ⟪v.g,p⟫ = (⟪v.g,x⟫ + ⟪v.g,y⟫)/2 := by
    simp only [p, mix, inner_add_right, real_inner_smul_right]; ring
  change _ ≤ v.cost p
  linarith only [hb,hp]

private lemma cost_const (x) : v.cost x = v.h := by
  refine neg_injective (const_of_convex (fun x => -v.cost x) ⟨|Lip v.k| * v.k,fun z => ?_⟩ ?_ x 0)
  · exact (neg_le_abs _).trans (le_of_tendsto (v.tendsto_cost z).abs (v.cost_bound z))
  · intro x y; linarith only [v.cost_mid x y]

lemma cost_tendsto (x) : Tendsto (v.costAt x) U.f (𝓝 v.h) := by
  rw [← v.cost_const x]
  exact v.tendsto_cost x

lemma tubes : v.Tubes v.r v.h where
  motion := v.sep_cross 0 0
  cost := v.cost_tendsto 0
  tubes x y := by
    rw [← v.cross_eq x y]
    exact (v.sep_cross x y).symm.pow 2

end OAI.NumberTheory.Langlands.BlochKato.HS.Flat
