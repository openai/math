module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotentialStation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.LayerPotentialPotential
import OAI.Analysis.AsymptoticField.CIWidth


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerPotential
open Analysis.AsymptoticField Set Filter
open Gap (label coord)
open scoped Matrix Topology FastCol

variable [Scale]

/-!
## Continuation

In collar coordinates `coord z h`, with a reference height δ in the
narrow strip, define the continuation by Taylor expansion in h
(see Station). We can compare it term-by-term (`tr_affine`) with
the Gap continuation in the *joint* space with all parameters;
thus we know it is regular and has the desired jets.
Uniqueness in that class yields propagation of harmonicity.
-/

section
open Gap.Translation (Brings Ready tr_congr tr_affine)

variable {E Y : Type}
variable {E₀ Y₀ : ℕ → Type} [Model E E₀] [Model Y Y₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {δ q : 𝓡} {S U : Set (E × AsymptoticVector3)} {cap : E × Coord → Set (E × AsymptoticVector3)}
variable {f : E × AsymptoticVector3 → Y} {x : E × AsymptoticVector3}

omit [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] in
@[simp] lemma key_level (x : E × AsymptoticVector3) : key (level δ x) = key x := rfl

section

omit [Model E E₀]

private def vertical : 𝓡 →L[𝓡] E × AsymptoticVector3 :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.single 𝓡 (fun _ : Fin 3 => 𝓡) 2)

private lemma vert (x : E × AsymptoticVector3) (a b : 𝓡) :
    level a x + vertical b = level (a + b) x := by
  change level a x + (0, Pi.single 2 b) = _
  refine Prod.ext (add_zero x.1) (funext fun i => ?_)
  fin_cases i
  · exact add_zero (x.2 0)
  · exact add_zero (x.2 1)
  · rfl

private lemma diff (x : E × AsymptoticVector3) : vertical (x.2 2 - δ) = x - level δ x := by
  rw [eq_sub_iff_add_eq', vert, add_sub_cancel]
  simp [level]

end

private lemma spread_eq (hf : RegularAt f (level δ x)) :
    spread δ f x = Gap.Translation.extend (level δ) f x := by
  have s (t) : level 0 x + vertical t = level t x := by rw [vert, zero_add]
  rw [← s] at hf
  simpa only [s, diff] using! tr_affine _ _ hf.cdr (x.2 2 - δ)

namespace Zone
variable (z : Zone δ q S U cap)
include z

private lemma agrees_aux (hf : RegularOn f S) :
    EqOn (spread δ f) (Gap.Translation.extend (level δ) f) U :=
  fun _ hx => spread_eq (hf.regAt (z.source.mem_nhds (z.base hx)))

private lemma ready (hf : Fits cap S f) :
    ∃ r A, Ready (level δ) f U S q r A := by
  obtain ⟨hr, A, hA⟩ := hf
  obtain ⟨r, hp, hb⟩ := z.ball
  refine ⟨r, A, z.small, hp, z.source, z.target, z.base, ?_, hr, ?_, ?_⟩
  · exact NearlyInternalOn.id.fst.prod (Gap.regular_coord.ni.after
      ((Gap.regular_label.ni.after NearlyInternalOn.id.snd).prod (NearlyInternalOn.const _)))
  · exact fun x hx => (hA x hx).mono_set (hb x (z.sub hx))
  · intro x hx
    refine (hA _ (z.base hx)).mono_set ?_
    rw [key_level]
    exact insert_subset (z.far x hx) (hb x hx)

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] [ModelVectorSpace Y Y₀]

/-- Besides the uniform estimates we retain pointwise jet estimates,
in possibly different caps. -/
lemma cjet (hf : Fits cap S f) (hx : x ∈ U) {P : Set (E × AsymptoticVector3)} {A : ℝ}
    (hp : q⁻¹ • (x - level δ x) ∈ P) (hj : JetBound P f (level δ x) A) :
    JetBound P (spread δ f) x A := by
  obtain ⟨_, _, t⟩ := z.ready hf
  exact (t.cap hx hp hj).congr
    ((z.agrees_aux hf.1).eventuallyEq_of_mem (z.target.mem_nhds hx))

lemma fits (hf : Fits cap S f) : Fits cap U (spread δ f) := by
  obtain ⟨_, _, t⟩ := z.ready hf
  refine ⟨t.regular.congr (z.agrees_aux hf.1), ?_⟩
  obtain ⟨A, hA⟩ := hf.2
  refine ⟨A, fun x hx => z.cjet hf hx (z.far x hx) ?_⟩
  simpa using hA _ (z.base hx)

omit [FiniteDimensional 𝓡 E]

lemma agree (hf : Fits cap S f) (hx : x ∈ S) : spread δ f x = f x := by
  rw [z.agrees_aux hf.1 (z.sub hx)]
  obtain ⟨hr, A, hA⟩ := hf
  refine (Gap.Translation.along z.small (z.far x (z.sub hx)) z.source hr (A := A) ?_).trans ?_
  · intro t ht
    rw [← diff, ← map_smul, smul_eq_mul, vert]
    have hseg : δ + t * (x.2 2 - δ) ∈ uIcc δ (x.2 2) := by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨t, ht, rfl⟩
    have hy := z.thick x hx _ hseg
    exact ⟨hy, hA _ hy⟩
  · simp

lemma unique (hf : Fits cap U f) {g} (hg : Fits cap U g) (h : EqOn f g S) :
    EqOn f g U := by
  have z' : Zone δ q U U cap :=
    { z with
      source := z.target
      sub := subset_rfl
      base := fun _ hx => z.sub (z.base hx)
      thick := z.wide }
  intro x hx
  rw [← z'.agree hf hx, ← z'.agree hg hx, z'.agrees_aux hf.1 hx, z'.agrees_aux hg.1 hx]
  have he := h.eventuallyEq_of_mem (z.source.mem_nhds (z.base hx))
  exact tr_congr he _

end Zone

namespace Fits

lemma add [ModelVectorSpace Y Y₀] (hf : Fits cap S f) {g} (hg : Fits cap S g) :
    Fits cap S (fun x => f x + g x) := by
  rcases hf with ⟨hr, A, h⟩; rcases hg with ⟨hs, B, h'⟩
  exact ⟨hr.add hs, _, fun x hx => (h x hx).add (h' x hx)⟩

lemma const (c : Y) : Fits cap S (fun _ => c) :=
  ⟨.const c, _, fun _ _ => .const c⟩

section
variable {f g : E × AsymptoticVector3 → AsymptoticVector3}

lemma dot (hf : Fits cap S f) (hg : Fits cap S g) :
    Fits cap S (fun x => f x ⬝ᵥ g x) := by
  rcases hf with ⟨hr, A, h⟩; rcases hg with ⟨hs, B, h'⟩
  exact ⟨hr.dot hs, _, fun x hx => (h x hx).dot (h' x hx)⟩

lemma cross (hf : Fits cap S f) (hg : Fits cap S g) :
    Fits cap S (fun x => f x ⨯₃ g x) := by
  rcases hf with ⟨hr, A, h⟩; rcases hg with ⟨hs, B, h'⟩
  exact ⟨hr.cross hs, _, fun x hx => (h x hx).cross (h' x hx)⟩
end

/-- Spatial directional derivative of a field in a family. -/
def part (f : E × AsymptoticVector3 → Y) (a : AsymptoticVector3) (x : E × AsymptoticVector3) : Y :=
  dirDerivWithin univ a (fun y => f (x.1, y)) x.2

lemma partials [ModelVectorSpace E E₀] [ModelVectorSpace Y Y₀]
    (hf : Fits cap U f) (z : Zone δ q S U cap)
    (a : AsymptoticVector3) : Fits cap U (part f a) := by
  obtain ⟨r, hr, hb⟩ := z.ball
  let v : E × AsymptoticVector3 := (0, a)
  obtain ⟨hf, A, hA⟩ := hf
  have he : EqOn (part f a) (dirDerivWithin univ v f) U := fun _ hx =>
    (hf.regAt (z.target.mem_nhds hx)).dirDerivWithin_right a
  exact ⟨(hf.cds_univ z.target [v]).congr he, _, fun x hx =>
    ((hA x hx).dirDerivWithin_of_ball_subset hr (hb x hx) v).congr
      (he.eventuallyEq_of_mem (z.target.mem_nhds hx))⟩

end Fits

section
variable {P : E × AsymptoticVector3 → AsymptoticVector3}
  {φ : E × AsymptoticVector3 → 𝓡} {v : E × AsymptoticVector3 → AsymptoticVector3}
variable [ModelVectorSpace E E₀]

lemma Zone.harm (z : Zone δ q S U cap) (hp : Fits cap U P)
    (hf : Fits cap U φ) (hv : Fits cap U v) (h : HarmonicOn P φ v S) :
    HarmonicOn P φ v U := by
  have d := hp.partials z
  have w := hv.partials z
  intro x hx
  constructor
  · intro a
    exact z.unique (hf.partials z a) (hv.dot (d a)) (fun _ hy => (h _ hy).grad _) hx
  · intro a b
    exact z.unique ((w a).dot (d b)) ((w b).dot (d a)) (fun _ hy => (h _ hy).symm ..) hx
  · intro a b c
    have t := fun a b c => (w a).dot ((d b).cross (d c))
    exact z.unique (((t a b c).add (t b c a)).add (t c a b)) (.const 0)
      (fun _ hy => (h _ hy).cyclic ..) hx

lemma Zone.harm_spread [FiniteDimensional 𝓡 E]
    (z : Zone δ q S U cap) (hp : Fits cap U P)
    (hf : Fits cap S φ) (hv : Fits cap S v) (h : HarmonicOn P φ v S) :
    HarmonicOn P (spread δ φ) (spread δ v) U :=
  z.harm hp (z.fits hf) (z.fits hv) (h.congr z.source
    (fun _ hx => z.agree hf hx) (fun _ hx => z.agree hv hx))

end

omit [Model Y Y₀] in
lemma extend_congr {g f : AsymptoticVector3 → Y} {x y : AsymptoticVector3} (h : x 2 = y 2)
    (he : (fun t => f (coord (label x) t)) =ᶠ[𝓝 δ] (fun t => g (coord (label y) t))) :
    extend δ f x = extend δ g y := by
  rw [extend, extend, h]
  exact tr_congr he _

lemma regular_level (x : E × AsymptoticVector3) : Regular (fun h => level h x) := by
  exact (RegularOn.const _).prod (Gap.regular_coord.after ((RegularOn.const _).prod .id))

private lemma Zone.brings [ModelVectorSpace Y Y₀]
    (z : Zone δ q S U cap) (hf : Fits cap S f) (hx : x ∈ U) :
    Brings (level δ x) (x - level δ x) f (spread δ f x) := by
  obtain ⟨_, _, t⟩ := z.ready hf
  rw [z.agrees_aux hf.1 hx]
  exact t.brings hx

/-- Read a linear relation through continuation, matching on two vertical lines. -/
private lemma extend_eq {a} (hf : Brings (level δ x) (x - level δ x) f a)
    (g : AsymptoticVector3 → Y) (y : AsymptoticVector3) (h : y 2 = x.2 2)
    (he : (fun t => g (coord (label y) t)) =ᶠ[𝓝 δ] (fun t => f (level t x))) :
    extend δ g y = a :=
  calc
    _ = spread δ f x := extend_congr h he
    _ = a := (spread_eq hf.reg).trans hf.total

/-- Continue on two vertical lines with data matching via a CLM. -/
lemma Zone.extend_map [ModelVectorSpace Y Y₀]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    [FiniteDimensional 𝓡 Y] {Z₀ : ℕ → Type} [Model Z Z₀] [ModelVectorSpace Z Z₀]
    (z : Zone δ q S U cap) (hf : Fits cap S f) (hx : x ∈ U)
    {g : AsymptoticVector3 → Z} {y : AsymptoticVector3} (h : y 2 = x.2 2) (L : Y →L[𝓡] Z)
    (he : (fun t => g (coord (label y) t)) =ᶠ[𝓝 δ] (fun t => L (f (level t x)))) :
    extend δ g y = L (spread δ f x) :=
  extend_eq ((z.brings hf hx).clm L) g y h he

/-- Linear combination, followed by a map. -/
lemma Zone.extend_combo [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
    (z : Zone δ q S U cap) {f'} (hf : Fits cap S f) (hf' : Fits cap S f')
    (hx : x ∈ U) (c d : 𝓡) (L : Y →L[𝓡] Y)
    {g : E × AsymptoticVector3 → Y} {y : E × AsymptoticVector3} (h : y.2 2 = x.2 2)
    (he : (fun t => g (level t y)) =ᶠ[𝓝 δ]
      (fun t => L (c • f (level t x) + d • f' (level t x)))) :
    spread δ g y = L (c • spread δ f x + d • spread δ f' x) :=
  have a := (z.brings hf hx).clm (c • ContinuousLinearMap.id 𝓡 Y)
  have b := (z.brings hf' hx).clm (d • ContinuousLinearMap.id 𝓡 Y)
  extend_eq ((a.add b).clm L) (fun p => g (y.1, p)) y.2 h he

end

/-!
## Jump formula

Suppose at a point the surface is embedded with orthogonal coordinate
tangents. Take a curve passing through in the normal direction, and subtract
values from opposite sides. Then in the limit one recovers both jumps: not
just that of potential but also that of normal velocity.

We use exactly the same scalar calculation for both jumps. Subtract the
flat model from the singular integrand. Close to the point, the difference
is uniformly small after multiplication by both parameter offsets
(the "center weight"). Farther away, we use the subtraction between values
from opposite sides. Thus there's no need to integrate on special domains
or use cutoffs.

### Flat jump calculation

Normalization by the convergent plane integral for the difference of the two
sides of colForce. We need it has norm one; no explicit evaluation required.
-/

attribute [local trop_rule] norm_clen

lemma csq_pos (x y : 𝓡) : 0 < csqrt (x ^ 2 + y ^ 2 + 1) :=
  csqrt_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) one_pos)

lemma massFn_pos (x y : 𝓡) : 0 < massFn x y :=
  div_pos zero_lt_two (pow_pos (csq_pos x y) _)

lemma massFn_ni : NearlyInternal (fun z : Coord => massFn z.1 z.2) := by
  unfold massFn
  exact (NearlyInternalOn.const _).div
    (((((NearlyInternalOn.id.fst.pow _).add (NearlyInternalOn.id.snd.pow _)).add
      (.const _)).csqrt).pow _)
    (fun _ _ => (pow_pos (csq_pos _ _) _).ne')

@[trop_rule] lemma norm_massFn (x y : 𝓡) :
    ‖massFn x y‖ = (max (max ‖x‖ ‖y‖) 1 ^ 3)⁻¹ := by
  rw [massFn, norm_div, norm_pow, norm_csqrt ((csqrt_pos.mp (csq_pos x y)).le),
    norm_add_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one,
    norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  trop

/-! To prove convergence over expanding rectangles, the single-variable
tail estimate suffices by symmetry. At `(x,y)`, `massFn` times center weight
is controlled by `1/max(1, ‖x‖)`. The unit square gives a lower bound. -/

lemma massBox_swap (x y : 𝓡) : massBox (x, y) = massBox (y, x) := by
  refine (intervalIntegral_swap (F := massFn) (massFn_ni.mono (subset_univ _))).trans ?_
  exact intervalIntegral_congr fun u _ => intervalIntegral_congr fun v _ => by
    show massFn v u = massFn u v
    unfold massFn
    rw [add_comm (v ^ 2)]

lemma massBox_bound (w : Coord) : ‖massBox w‖ ≤ 1 :=
  box_center (f := fun z => massFn z.1 z.2) (a := -w) (b := w) massFn_ni fun z _ => by trop

private def strip (a b y : 𝓡) : 𝓡 :=
  box (a, -y) (b, y) (fun z => massFn z.1 z.2)

private lemma strip_add (a b c y : 𝓡) :
    strip a b y + strip b c y = strip a c y :=
  intervalIntegral_add_adjacent (inner_ni massFn_ni) (inner_ni massFn_ni)

private lemma strip_bound {a b : 𝓡} (y : 𝓡) {A : ℝ} (hA : 0 < A)
    (h : ∀ x ∈ uIcc a b, A ≤ ‖x‖) : ‖strip a b y‖ ≤ A⁻¹ :=
  box_center massFn_ni fun z hz => by trop [hA, h z.1 hz.1]

private lemma massBox_diff (a b y : 𝓡) :
    massBox (b, y) - massBox (a, y) = strip (-b) (-a) y + strip a b y := by
  show strip (-b) b y - strip (-a) a y = _
  rw [← strip_add _ (-a) b, ← strip_add _ a b]
  abel

lemma massBox_bound_diff {r a b : 𝓡} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) (y : 𝓡) :
    ‖massBox (a, y) - massBox (b, y)‖ ≤ ‖r‖⁻¹ := by
  have hn := norm_pos_iff.mpr hr.ne'
  have h1 : ‖strip b a y‖ ≤ ‖r‖⁻¹ := strip_bound y hn fun _ hx =>
    norm_mono hr.le ((le_min hb ha).trans hx.1)
  have h2 : ‖strip (-a) (-b) y‖ ≤ ‖r‖⁻¹ := strip_bound y hn fun x hx => by
    rw [← norm_neg x]
    exact norm_mono hr.le (le_neg.mpr (hx.2.trans (max_le (neg_le_neg ha) (neg_le_neg hb))))
  rw [massBox_diff]
  trop [h1, h2]

lemma massBox_limit : Tendsto massBox atTop (𝓝 mass) := by
  suffices Cauchy (map massBox atTop) from this.le_nhds_lim
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩
  obtain ⟨A, hA⟩ := exists_gt ε⁻¹
  obtain ⟨r, hp, hr⟩ := exists_col_pos ((inv_pos.mpr hε).trans hA)
  refine ⟨massBox '' Ici (r, r), image_mem_map (mem_atTop _), ?_⟩
  rintro _ ⟨⟨x, y⟩, h, rfl⟩ _ ⟨⟨z, w⟩, k, rfl⟩
  rw [dist_eq_norm_sub, ← sub_add_sub_cancel _ (massBox (z, y))]
  have h2 := massBox_bound_diff hp h.2 k.2 z
  rw [massBox_swap y, massBox_swap w] at h2
  trop [hε, hA, hr, h2, massBox_bound_diff hp h.1 k.1 y]

private lemma unit_plateau {f : 𝓡 → 𝓡} (hf : NearlyInternal f) (hn : ∀ x, 0 ≤ f x)
    (h : ∀ x, ‖x‖ ≤ 1 → 1 ≤ ‖f x‖) {r : 𝓡} (hr : 1 ≤ r) :
    1 ≤ ‖intervalIntegral (-r) r f‖ := by
  simpa using (hf.mono (subset_univ _)).norm_intervalIntegral_rect (fun x _ => hn x)
    (neg_nonpos.mpr (zero_le_one.trans hr)) zero_le_one hr
    (fun x hx => h x (by simpa using norm_mono hx.1 hx.2))

@[trop_rule] lemma norm_mass : ‖mass‖ = 1 := by
  refine le_antisymm (le_of_tendsto massBox_limit.norm
    (Eventually.of_forall massBox_bound)) (ge_of_tendsto massBox_limit.norm ?_)
  filter_upwards [eventually_ge_atTop ((1, 1) : Coord)] with w h
  refine unit_plateau (inner_ni massFn_ni) ?_ ?_ h.1
  · exact fun x => intervalIntegral_nonneg (neg_le_self (zero_le_one.trans h.2))
      (slice_ni massFn_ni x) (fun _ _ => (massFn_pos ..).le)
  · exact fun x hx => unit_plateau (slice_ni massFn_ni x)
      (fun _ => (massFn_pos ..).le) (fun y hy => by trop [hx, hy]) h.2

lemma mass_ne : mass ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_mass]; exact one_pos)

section

/-- With tangents a and b, model offset of target from source. -/
def flat (a b : AsymptoticVector3) (t : 𝓡) (z : Coord) : AsymptoticVector3 :=
  t • (b ⨯₃ a) - (z.1 • a + z.2 • b)

structure Flat (a b : AsymptoticVector3) : Prop where
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  orth : a ⬝ᵥ b = 0

namespace Flat
variable {a b : AsymptoticVector3} (h : Flat a b)
include h

lemma epos : 0 < clen a ∧ 0 < clen b := ⟨clen_pos.mpr h.a_ne, clen_pos.mpr h.b_ne⟩

lemma cross_clen : clen (b ⨯₃ a) = clen a * clen b := by
  rw [clen_cross _ _ ((dotProduct_comm b a).trans h.orth), mul_comm]

lemma cross_ne : b ⨯₃ a ≠ 0 := by
  rw [← clen_pos, h.cross_clen]; exact mul_pos h.epos.1 h.epos.2

omit h in
private lemma pyth {x y : AsymptoticVector3} (k : x ⬝ᵥ y = 0) :
    clen (x + y) ^ 2 = clen x ^ 2 + clen y ^ 2 := by
  simp [sq_clen, add_dotProduct, dotProduct_add, dotProduct_comm y x, k]

lemma sq_flat (t : 𝓡) (z : Coord) :
    clen (flat a b t z) ^ 2 =
      (t * clen (b ⨯₃ a)) ^ 2 + ((z.1 * clen a) ^ 2 + (z.2 * clen b) ^ 2) := by
  rw [flat, sub_eq_add_neg, pyth, clen_neg, pyth]
  · simp only [clen_smul, mul_pow, sq_abs]
  · rw [smul_dotProduct, dotProduct_smul, h.orth, smul_zero, smul_zero]
  · rw [dotProduct_neg, smul_dotProduct, dotProduct_comm]
    simp [add_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self]

lemma norm_flat (t : 𝓡) (z : Coord) :
    ‖flat a b t z‖ =
      max (‖t‖ * ‖b ⨯₃ a‖) (max (‖z.1‖ * ‖a‖) (‖z.2‖ * ‖b‖)) := by
  have k := congrArg norm (h.sq_flat t z)
  rw [norm_add_of_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _)] at k
  trop [k]

lemma flat_ne {t : 𝓡} (ht : t ≠ 0) (z : Coord) : flat a b t z ≠ 0 := by
  rw [← norm_pos_iff, h.norm_flat]
  trop [norm_pos_iff.mpr ht, norm_pos_iff.mpr h.cross_ne]

lemma ni_colForce_flat {t : 𝓡} (ht : t ≠ 0) : NearlyInternal (fun z => colForce (flat a b t z)) :=
  (reg_colForce (by unfold flat; fun_prop) (fun z _ => h.flat_ne ht z)).ni

/-- Difference of kernels reduces to a common scalar density. -/
lemma diff_flat {t : 𝓡} (ht : 0 < t) (z : Coord) (q : AsymptoticVector3) :
    colForce (flat a b t z) ⬝ᵥ q - colForce (flat a b (-t) z) ⬝ᵥ q =
      ((b ⨯₃ a ⬝ᵥ q) / clen (b ⨯₃ a) ^ 2 * ((t * clen b)⁻¹ * (t * clen a)⁻¹)) *
        massFn (z.1 * (t * clen b)⁻¹) (z.2 * (t * clen a)⁻¹) := by
  have ha := h.epos.1
  have hb := h.epos.2
  have e (s) (hs : s ^ 2 = t ^ 2) : clen (flat a b s z) = t * clen (b ⨯₃ a) *
      csqrt ((z.1 * (t * clen b)⁻¹) ^ 2 + (z.2 * (t * clen a)⁻¹) ^ 2 + 1) := by
    apply (sq_eq_sq₀ (clen_nonneg _) (mul_nonneg (mul_nonneg ht.le (clen_nonneg _))
      (csqrt_nonneg _))).mp
    rw [h.sq_flat, mul_pow, hs, ← mul_pow, h.cross_clen, mul_pow (t * _),
      sq_csqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one)]
    rw [add_comm, mul_add, mul_add, mul_one, ← mul_pow, ← mul_pow]
    congr 3 <;> field_simp
  rw [← sub_dotProduct, colForce, colForce, e t rfl, e _ (neg_sq _), ← smul_sub,
    show flat a b t z - flat a b (-t) z = (2 * t) • (b ⨯₃ a) by
      rw [flat, flat, sub_sub_sub_cancel_right, neg_smul, sub_neg_eq_add, two_mul, add_smul],
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, h.cross_clen, massFn]
  generalize csqrt _ = s
  field_simp

end Flat

private lemma scale_intervalIntegral {f : 𝓡 → 𝓡} (hf : NearlyInternal f) (a t : 𝓡) :
    t * intervalIntegral (-a) a (fun x => f (x * t)) = intervalIntegral (-(a * t)) (a * t) f := by
  simpa only [zero_add, neg_mul, smul_eq_mul] using
    intervalIntegral_affine (a := -a) (b := a) (c := 0) (d := t) (hf.mono (subset_univ _))

lemma ni_mass_scale (u v : 𝓡) : NearlyInternal (fun z : Coord => massFn (z.1 * u) (z.2 * v)) := by
  have h := massFn_ni.after (show NearlyInternal (fun z : Coord => (z.1 * u, z.2 * v)) by fun_prop)
  exact h

lemma massBox_scale (L : Coord) (u v : 𝓡) :
    u * v * tor L (fun z => massFn (z.1 * u) (z.2 * v)) =
      massBox (L.1 / 2 * u, L.2 / 2 * v) := by
  unfold tor box massBox
  rw [mul_assoc, ← smul_eq_mul v, ← intervalIntegral_smul (inner_ni (ni_mass_scale u v)),
    ← scale_intervalIntegral (inner_ni massFn_ni)]
  refine congrArg (u * ·) (intervalIntegral_congr fun x _ => ?_)
  exact scale_intervalIntegral (slice_ni massFn_ni (x * u)) (L.2 / 2) v

private lemma stretch {c d : 𝓡} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun t => c / 2 * (t * d)⁻¹) (𝓝[>] 0) atTop := by
  simp only [mul_inv]
  exact (tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hd)).const_mul_atTop
    (half_pos hc)

lemma flat_limit {a b : AsymptoticVector3} (h : Flat a b)
    {L : Coord} (hp : 0 < L.1 ∧ 0 < L.2) (q : AsymptoticVector3) :
    Tendsto (fun t => tor L (fun z =>
      colForce (flat a b t z) ⬝ᵥ q - colForce (flat a b (-t) z) ⬝ᵥ q))
      (𝓝[>] 0) (𝓝 (((b ⨯₃ a ⬝ᵥ q) / clen (b ⨯₃ a) ^ 2) * mass)) := by
  have hs : Tendsto (fun t => (L.1 / 2 * (t * clen b)⁻¹, L.2 / 2 * (t * clen a)⁻¹))
      (𝓝[>] 0) atTop := by
    rw [← prod_atTop_atTop_eq]
    exact (stretch hp.1 h.epos.2).prodMk (stretch hp.2 h.epos.1)
  refine ((massBox_limit.comp hs).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, ← massBox_scale, h.diff_flat ht]
  rw [← mul_assoc]
  exact ((IntEq.self L (ni_mass_scale _ _)).smul _).eq.symm

end

/-! ### Comparison with the flat model -/

/-- Embedded-point conditions, including orthogonal coordinate tangents. -/
structure EmbeddedAt (L : Coord) (X : Coord → AsymptoticVector3) (z : Coord) : Prop where
  flat : Flat (dirDerivWithin univ Xdir X z) (dirDerivWithin univ Adir X z)
  inj : ∀ w ∈ cell L, X z = X (z + w) → w = 0

namespace Trace

attribute [local trop_rule] norm_dotProduct_le

def val (s : AsymptoticVector3) (d : 𝓡) (q : AsymptoticVector3) : 𝓡 :=
  d * P s + colForce s ⬝ᵥ q

/-- Point-local estimate at scale R, for perturbations of size κ⁵. -/
private lemma cost {κ R : ℝ} (hk : 0 < κ) (hk' : κ < 1) (hR : 0 ≤ R) (hr : R ≤ κ ^ 5)
    {d : 𝓡} {q q' s s' : AsymptoticVector3}
    (hs : κ * R ≤ ‖s'‖) (hm : ‖s - s'‖ ≤ κ ^ 5 * R) (hq : ‖q - q'‖ ≤ κ ^ 5)
    (hd : ‖d‖ ≤ κ⁻¹) (hb : ‖q'‖ ≤ κ⁻¹) :
    R ^ 2 * ‖val s d q - colForce s' ⬝ᵥ q'‖ ≤ κ := by
  rcases hR.eq_or_lt with rfl | hR
  · trop [hk]
  have hn : s ≠ 0 := norm_pos_iff.mp (by trop)
  have hn' : s' ≠ 0 := norm_pos_iff.mp (by trop)
  rw [val, add_sub_assoc, ← sub_add_sub_cancel _ (colForce s ⬝ᵥ q'),
    ← dotProduct_sub, ← sub_dotProduct]
  trop [*, colForce_sub hn hn']

variable {L z : Coord} {X : Coord → AsymptoticVector3} {p : 𝓡 → AsymptoticVector3}
variable {d : Coord → 𝓡} {q : Coord → AsymptoticVector3}

def tangent (X : Coord → AsymptoticVector3) (z : Coord) : 𝓡 → Coord → AsymptoticVector3 :=
  flat (dirDerivWithin univ Xdir X z) (dirDerivWithin univ Adir X z)

private lemma tends (z : Coord) :
    Tendsto (fun a : 𝓡 × Coord => z + a.2) (𝓝 0) (𝓝 z) := by
  simpa using (tendsto_const_nhds (x := z)).add (continuous_snd.tendsto (0 : 𝓡 × Coord))

private lemma approximation (hx : Regular X) (hp : HasDerivAt p (normal X z) 0)
    (h0 : p 0 = X z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : 𝓡 × Coord in 𝓝 0,
      ‖p a.1 - X (z + a.2) - tangent X z a.1 a.2‖ ≤ η * ‖a‖ := by
  have hp' := HasFDerivAt.comp (f := Prod.fst) (0 : 𝓡 × Coord) hp.hasFDerivAt hasFDerivAt_fst
  have hx' := HasFDerivAt.comp (f := fun a => z + a.2) (0 : 𝓡 × Coord)
    ((hx.regAt univ_mem).diff.hasFDerivAt) (HasFDerivAt.const_add (f := Prod.snd) z hasFDerivAt_snd)
  filter_upwards [(hp'.sub hx').isLittleO.bound hη] with a h
  unfold tangent flat
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir]
  simpa [Xdir, Adir, dirDerivWithin_univ, h0, normal] using h

/-- Near-uniformity criterion on a KSet with one exceptional center.
Along the path and near center: ordinary smallness. Away from center:
NI gives uniform continuity. -/
private lemma split
    {S : Set Coord} (hk : KSet S)
    {u : 𝓡 → 𝓡 × AsymptoticVector3} (hu : ContinuousAt u 0)
    {f : (𝓡 × AsymptoticVector3) × Coord → 𝓡} {D} (hf : NearlyInternalOn f D)
    (hb : ∀ w ∈ S, w ≠ 0 → (u 0, w) ∈ D)
    (ha : ∀ᶠ t in 𝓝[≠] 0, ∀ w, (u t, w) ∈ D)
    {ε : ℝ} (hε : 0 < ε)
    (hn : ∀ᶠ a : 𝓡 × Coord in 𝓝 0, ‖f (u a.1, a.2)‖ ≤ ε) :
    ∀ᶠ t in 𝓝[≠] 0, ∀ w ∈ S, ‖f (u t, w) - f (u 0, w)‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hn
  simp only [mem_closedBall_zero_iff] at h
  obtain ⟨r, hr, e⟩ := exists_col_pos hδ
  obtain ⟨N, hN, hp, he⟩ := exists_norm_form (Y := Coord)
  obtain ⟨K, hk', inc, sub⟩ := hk.superlevel (hN.mono (subset_univ _)) r
  have i : {u 0} ×ˢ K ⊆ D := by
    rintro ⟨_, w⟩ ⟨rfl, hw⟩
    obtain ⟨hs, hl⟩ := sub hw
    exact hb w hs (norm_pos_iff.mp ((norm_pos_iff.mpr hr.ne').trans_le
      ((norm_mono hr.le hl).trans_eq (he w))))
  obtain ⟨ρ, hρ, hc⟩ := hf.kuniform (kSet_singleton.prod hk') i hε
  filter_upwards [ha, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 hδ),
    mem_nhdsWithin_of_mem_nhds (hu (Metric.ball_mem_nhds _ hρ))] with t ha ht hut w hw
  rcases le_or_gt ‖w‖ δ with hw' | hw'
  · have b (v) (hv : ‖v‖ ≤ δ) : ‖f (u v, w)‖ ≤ ε := @h (v, w) (max_le hv hw')
    trop [b t (mem_closedBall_zero_iff.mp ht), b 0 (by simpa using hδ.le)]
  rw [← dist_eq_norm_sub]
  have wk : w ∈ K := inc ⟨hw, col_lt (hp w) ((e.trans_lt hw').trans_eq (he w).symm)⟩
  exact (hc (u 0, w) ⟨rfl, wk⟩ _ (ha w) (max_lt hut (by simpa))).le

variable (hp : HasDerivAt p (normal X z) 0) (h0 : p 0 = X z)
variable (hx : Regular X) (he : EmbeddedAt L X z)
variable (hd : NearlyInternal d) (hq : NearlyInternal q)

/-- Weighted residual. -/
private def err (X : Coord → AsymptoticVector3) (z : Coord)
    (d : Coord → 𝓡) (q : Coord → AsymptoticVector3)
    (a : (𝓡 × AsymptoticVector3) × Coord) : 𝓡 :=
  let w := a.2
  w.1 * w.2 * (val (a.1.2 - X (z + w)) (d (z + w)) (q (z + w)) -
    colForce (tangent X z a.1.1 w) ⬝ᵥ q z)

include hp h0 hx he hd hq

/-- Tangent comparison, point-local. -/
private lemma near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : 𝓡 × Coord in 𝓝 0, ‖err X z d q ((a.1, p a.1), a.2)‖ ≤ ε := by
  set x := dirDerivWithin univ Xdir X z
  set y := dirDerivWithin univ Adir X z
  have x₀ := norm_pos_iff.mpr he.flat.a_ne
  have y₀ := norm_pos_iff.mpr he.flat.b_ne
  have n₀ := norm_pos_iff.mpr he.flat.cross_ne
  -- Choose κ to upper-bound costs by κ⁻¹ and lower-bound flat offsets.
  obtain ⟨κ, hk, hu⟩ := exists_between (show 0 <
    min (min ε (max 1 (max ‖d z‖ ‖q z‖))⁻¹) (min ‖y ⨯₃ x‖ (min ‖x‖ ‖y‖)) by trop)
  have η := pow_pos hk 5
  have ct := (((hd.prod hq).continuousOn.continuousAt univ_mem).tendsto.comp (tends z))
  filter_upwards [approximation hx hp h0 η, ct.eventually (Metric.closedBall_mem_nhds _ η),
    Metric.closedBall_mem_nhds 0 η] with a e h ha
  rw [Function.comp_apply, Prod.dist_eq,
    dist_eq_norm_sub, dist_eq_norm_sub, max_le_iff] at h
  have lo : κ * ‖a‖ ≤ ‖tangent X z a.1 a.2‖ := by
    rw [tangent, he.flat.norm_flat, Prod.norm_def a, Prod.norm_def a.2]
    trop [hu, hk]
  dsimp only [err]
  rw [norm_mul, norm_mul]
  have w : ‖a.2.1‖ * ‖a.2.2‖ ≤ ‖a‖ ^ 2 := by trop [Prod.norm_def a, Prod.norm_def a.2]
  refine (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans ?_
  refine (cost hk ?_ (norm_nonneg _) (mem_closedBall_zero_iff.mp ha) lo e h.2 ?_ ?_).trans ?_ <;>
    trop [hk, hu, h.1]

variable (hv : ∀ᶠ t in 𝓝[≠] (0 : 𝓡), p t ∈ vacuum X)
include hv

private lemma drift {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0 : 𝓡), ∀ w ∈ cell L,
      ‖err X z d q ((t, p t), w) - err X z d q ((0, p 0), w)‖ ≤ ε := by
  let D : Set ((𝓡 × AsymptoticVector3) × Coord) := {a |
    a.1.2 - X (z + a.2) ≠ 0 ∧ tangent X z a.1.1 a.2 ≠ 0}
  refine split (D := D) (kset_box ..) (continuousAt_id.prodMk hp.continuousAt)
    ?_ ?_ ?_ hε (near hp h0 hx he hd hq hε)
  · have g : RegularOn (fun a => z + a.2) D := (RegularOn.const _).add RegularOn.id.snd
    have s := RegularOn.id.fst.snd.sub (hx.after g)
    have s' : RegularOn (fun a => tangent X z a.1.1 a.2) D := by unfold tangent flat; fun_prop
    exact (NearlyInternalOn.id.snd.fst.mul NearlyInternalOn.id.snd.snd).mul
      ((((hd.after g.ni).mul (reg_P s (fun _ h => h.1)).ni).add
        ((reg_colForce s (fun _ h => h.1)).ni.dot (hq.after g.ni))).sub
          ((reg_colForce s' (fun _ h => h.2)).ni.dot (.const _)))
  · intro w hw hn
    rw [h0]
    refine ⟨sub_ne_zero.mpr (fun e => hn (he.inj w hw e)), norm_pos_iff.mp ?_⟩
    rw [tangent, he.flat.norm_flat]
    trop [norm_pos_iff.mpr hn, Prod.norm_def w,
      norm_pos_iff.mpr he.flat.a_ne, norm_pos_iff.mpr he.flat.b_ne]
  · filter_upwards [self_mem_nhdsWithin, hv] with t ht hv w
    exact ⟨sep hv _, he.flat.flat_ne ht w⟩

variable (hL : 0 < L.1 ∧ 0 < L.2) {f : 𝓡 → 𝓡}
include hL

/-- Raw jump along any path in the normal direction, using centered integrals. -/
lemma limit
    (hf : ∀ t, p t ∈ vacuum X →
      IntEq L (fun w => val (p t - X (z + w)) (d (z + w)) (q (z + w))) (f t)) :
    Tendsto (fun t => f t - f (-t)) (𝓝[>] 0)
      (𝓝 ((normal X z ⬝ᵥ q z / clen (normal X z) ^ 2) * mass)) := by
  -- Subtract the flat model. After taking the difference t vs -t,
  -- the remainder tends to zero by box_center and drift.
  let F (t : 𝓡) (w : Coord) := colForce (tangent X z t w) ⬝ᵥ q z
  have fn {t : 𝓡} (ht : t ≠ 0) : NearlyInternal (F t) := (he.flat.ni_colForce_flat ht).dot (.const _)
  suffices Tendsto (fun t => f t - f (-t) - tor L (fun w => F t w - F (-t) w))
      (𝓝[>] 0) (𝓝 0) by
    simpa only [F, tangent, normal, sub_add_cancel, zero_add] using
      this.add (flat_limit he.flat hL (q z))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨κ, hk, hκε⟩ := exists_between hε
  have hs := drift hp h0 hx he hd hq hv hk
  have hn : Tendsto (fun t : 𝓡 => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : 𝓡)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact show -t < 0 from neg_neg_of_pos ht
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono (nhdsGT_le_nhdsNE _),
    (hn.mono_right (nhdsLT_le_nhdsNE _)).eventually hs, hv.filter_mono (nhdsGT_le_nhdsNE _),
    (hn.mono_right (nhdsLT_le_nhdsNE _)).eventually hv] with t ht hp hm hip him
  rw [dist_zero_right]
  have nt := (show 0 < t from ht).ne'
  have hi := ((hf _ hip).sub (hf _ him)).sub (IntEq.self L ((fn nt).sub (fn (neg_ne_zero.mpr nt))))
  rw [← hi.eq]
  refine lt_of_le_of_lt (box_center hi.ni ?_) hκε
  intro w hw
  rw [sub_sub_sub_comm]
  rw [← norm_mul, ← norm_mul, mul_sub]
  change ‖err X z d q ((t, p t), w) - err X z d q ((-t, p (-t)), w)‖ ≤ κ
  rw [← sub_sub_sub_cancel_right _ _ (err X z d q ((0, p 0), w))]
  trop [hp w hw, hm w hw]

lemma normalized
    (hf : ∀ t, p t ∈ vacuum X →
      IntEq L (fun w => val (p t - X (z + w)) (d (z + w)) (q (z + w))) (mass * f t))
    {u : 𝓡} (hu : normal X z ⬝ᵥ q z = u * (normal X z ⬝ᵥ normal X z)) :
    Tendsto (fun t => f t - f (-t)) (𝓝[>] 0) (𝓝 u) := by
  have h := limit hp h0 hx he hd hq hv hL (f := fun t => mass * f t) hf
  have hn : normal X z ≠ 0 := he.flat.cross_ne
  rw [sq_clen, hu, mul_div_cancel_right₀ _ (asymptoticVector_dot_self_pos hn).ne', mul_comm u] at h
  simpa only [← mul_sub, inv_mul_cancel_left₀ mass_ne] using h.const_mul mass⁻¹

end Trace

namespace Good
variable {L z : Coord} {X : Coord → AsymptoticVector3} {j d : Coord → 𝓡} {p : 𝓡 → AsymptoticVector3}
variable (g : Good L X j d)
include g

variable (he : EmbeddedAt L X z) (hp : HasDerivAt p (normal X z) 0)
variable (h0 : p 0 = X z) (hv : ∀ᶠ t in 𝓝[≠] (0 : 𝓡), p t ∈ vacuum X)
include he hp h0 hv

lemma potential_limit :
    Tendsto (fun t => potential L X j d (p t) - potential L X j d (p (-t))) (𝓝[>] 0) (𝓝 (j z)) := by
  refine Trace.normalized hp h0 g.rx he g.rd.ni (g.rj.ni.smul (regular_normal g.rx).ni) hv g.pos
    (f := fun t => potential L X j d (p t)) ?_ (dotProduct_smul ..)
  intro t ht
  have hr := (g.pf_regular ht).ni
  rw [potential, smul_eq_mul, mul_inv_cancel_left₀ mass_ne]
  exact IntEq.shifted hr g.per_pf z

lemma velocity_limit :
    Tendsto (fun t =>
      velocity L X j d (p t) ⬝ᵥ normal X z - velocity L X j d (p (-t)) ⬝ᵥ normal X z)
      (𝓝[>] 0) (𝓝 (d z)) := by
  set n := normal X z
  refine Trace.normalized hp h0 g.rx he (.const 0)
    ((g.rd.ni.smul (.const n)).add (g.regular_current.ni.cross (.const n))) hv g.pos
    (f := fun t => velocity L X j d (p t) ⬝ᵥ n) ?_ ?_
  · intro t ht
    have hr := (g.vf_regular ht).ni
    rw [velocity, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ mass_ne]
    have hj := (IntEq.shifted hr g.per_vf z).dot n
    refine Eq.mpr (congrArg (fun f => IntEq L f _) (funext fun w => ?_)) hj
    rw [Trace.val, zero_mul, zero_add, dotProduct_add, dotProduct_smul,
      vf, add_dotProduct, smul_dotProduct, dotProduct_comm (_ ⨯₃ _) n,
      triple_product_permutation n]
  · rw [dotProduct_add, dotProduct_smul, dot_cross_self, add_zero, smul_eq_mul]

end Good

/-! ## Crossing -/

namespace Trace

variable {X : Coord → AsymptoticVector3} {j d : Coord → 𝓡}
  {χ : AsymptoticVector3 → AsymptoticVector3} {z L : Coord}

lemma coord_tangent (hb : ∀ z, χ (coord z 0) = X z) (hr : RegularAt χ (coord z 0))
    (v : Coord) : dirDerivWithin univ (coord v 0) χ (coord z 0) = dirDerivWithin univ v X z := by
  rw [← funext hb]
  exact ((Gap.cd_coord HasRegularDerivAlongAt.id
    (HasRegularDerivAlongAt.const 0)).after χ hr).eqn.symm

lemma dirDerivWithin_dot_normal (hb : ∀ z, χ (coord z 0) = X z) (hr : RegularAt χ (coord z 0))
    (w : AsymptoticVector3) :
    dirDerivWithin univ w χ (coord z 0) ⬝ᵥ normal X z =
      w 2 * (dirDerivWithin univ (coord 0 1) χ (coord z 0) ⬝ᵥ normal X z) := by
  have e : w = w 0 • coord Xdir 0 + w 1 • coord Adir 0 + w 2 • coord 0 1 := by
    ext i; fin_cases i <;> simp [coord, Xdir, Adir]
  nth_rw 1 [e]
  simp only [dirDerivWithin_add_dir, dirDerivWithin_smul_dir, coord_tangent hb hr, normal,
    add_dotProduct, smul_dotProduct, dot_cross_self]
  rw [← cross_anticomm, dotProduct_neg, dot_cross_self]
  simp

/-- If continuous traces have been obtained, they actually have
the prescribed jumps. The chart must point in the positively oriented
direction. -/
lemma crossing (g : Good L X j d) (he : EmbeddedAt L X z)
    (hb : ∀ z, χ (coord z 0) = X z) (hr : RegularAt χ (coord z 0))
    (hs : Function.Surjective (fderiv 𝓡 χ (coord z 0)))
    (hor : 0 < dirDerivWithin univ (coord 0 1) χ (coord z 0) ⬝ᵥ normal X z)
    {b : Side → AsymptoticVector3 → 𝓡 × AsymptoticVector3}
    (hc : ∀ i, ContinuousAt (b i) (coord z 0))
    (ha : ∀ᶠ p in 𝓝 (coord z 0), ∀ i, Gap.onSide i 0 (p 2) →
      χ p ∈ vacuum X ∧ b i p = (potential L X j d (χ p), velocity L X j d (χ p))) :
    (b .outer (coord z 0)).1 - (b .inner (coord z 0)).1 = j z ∧
      (b .outer (coord z 0)).2 ⬝ᵥ normal X z -
        (b .inner (coord z 0)).2 ⬝ᵥ normal X z = d z := by
  set z₀ := coord z 0
  obtain ⟨w, hw⟩ := hs (normal X z)
  have hw' : 0 < w 2 := by
    apply pos_of_mul_pos_left _ hor.le
    rw [← dirDerivWithin_dot_normal hb hr, dirDerivWithin_univ, hw]
    exact asymptoticVector_dot_self_pos he.flat.cross_ne
  let u (t : 𝓡) := z₀ + t • w
  have hu : u 0 = z₀ := by simp [u]
  have hu' : HasDerivAt u w 0 := dc_affine ..
  have ut : Tendsto u (𝓝 0) (𝓝 z₀) := hu ▸ hu'.continuousAt
  have uv (t : 𝓡) : u t 2 = t * w 2 := by simp [u, z₀]
  let p := χ ∘ u
  have hp₀ : p 0 = X z := by simp [p, hu, z₀, hb]
  have hp : HasDerivAt p (normal X z) 0 := by
    rw [← hw]
    exact (show HasFDerivAt χ (fderiv 𝓡 χ z₀) (u 0) by
      rw [hu]; exact hr.diff.hasFDerivAt).comp_hasDerivAt 0 hu'
  let F (t : 𝓡) := (potential L X j d (p t), velocity L X j d (p t))
  have side (i) :
      let l := 𝓝[{t | Gap.onSide i 0 t}] (0 : 𝓡)
      (∀ᶠ t in l, p t ∈ vacuum X) ∧ Tendsto F l (𝓝 (b i z₀)) := by
    intro l
    have ul : Tendsto u l (𝓝 z₀) := ut.mono_left nhdsWithin_le_nhds
    have e : ∀ᶠ t in l, p t ∈ vacuum X ∧ b i (u t) = F t := by
      filter_upwards [self_mem_nhdsWithin, ul.eventually ha] with t ht h
      refine h i ?_
      rw [uv]
      cases i
      · exact mul_neg_of_neg_of_pos ht hw'
      · exact mul_pos ht hw'
    exact ⟨e.mono fun _ h => h.1, ((hc i).tendsto.comp ul).congr' (e.mono fun _ h => h.2)⟩
  have hv : ∀ᶠ t in 𝓝[≠] (0 : 𝓡), p t ∈ vacuum X := by
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨(side .inner).1, (side .outer).1⟩
  have ho : Tendsto F (𝓝[>] 0) (𝓝 (b .outer z₀)) := (side .outer).2
  have hi := (side .inner).2.comp (show Tendsto Neg.neg (𝓝[>] 0) (𝓝[<] 0) by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : 𝓡)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact show -t < 0 from neg_neg_of_pos ht)
  have c := (dotBiLinear.flip (normal X z)).continuous
  exact ⟨tendsto_nhds_unique (ho.fst_nhds.sub hi.fst_nhds) (g.potential_limit he hp hp₀ hv),
    tendsto_nhds_unique (((c.tendsto _).comp ho.snd_nhds).sub ((c.tendsto _).comp hi.snd_nhds))
      (g.velocity_limit he hp hp₀ hv)⟩

end Trace
end HarmonicTransfer.LayerPotential

end

end OAI.MathematicalPhysics.NavierStokes
