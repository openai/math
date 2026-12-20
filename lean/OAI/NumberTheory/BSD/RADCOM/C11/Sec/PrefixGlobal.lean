module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Prefix
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.CellLocal
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.PrefixTail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! Convolution law after independent endpoint penalties. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.PrefixCompat
open Sheet OAI.NumberTheory.HeckeWeil.AR

private lemma hi_shift {L : Type*} [Len L] [Nonempty L] (D : Deg L ℝ) (r s : ℝ) :
    (D.shift r).hi s = D.hi (s-r) := by
  unfold Deg.hi Deg.Opt Deg.H
  rw [show (D.shift r).score s = D.score (s-r) by ext; rw [Deg.score_shift]]
  rfl

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
variable {V₁ V₂ V : C.Ob} {d₁ d₂ d : Deg C.Cut ℝ} {f : C.Arr}
variable (h : PrefixCompat V₁ V₂ V f d₁ d₂ d)

include h

def cyl₁ (_h : PrefixCompat V₁ V₂ V f d₁ d₂ d) (x : C.Cut) := f.map (x * V₂.full)
def cyl₂ (_h : PrefixCompat V₁ V₂ V f d₁ d₂ d) (x : C.Cut) := f.map (V₁.full * x)

lemma mono₁ : Monotone h.cyl₁ := fun _ _ le => f.map_mono (mul_le_mul' le le_rfl)
lemma mono₂ : Monotone h.cyl₂ := fun _ _ le => f.map_mono (mul_le_mul' le_rfl le)

lemma cyl₁_full : h.cyl₁ V₁.full = V.full := by
  rw [cyl₁, ← Ob.full_mul, Arr.map_full h.on.src, h.iso.epi.im, h.on.tgt]

lemma cyl₂_full : h.cyl₂ V₂.full = V.full := h.cyl₁_full

variable {a b x y : C.Cut}

lemma le₁ (ha : a ≤ V₁.full) : h.cyl₁ a ≤ V.full :=
  (h.mono₁ ha).trans_eq h.cyl₁_full

lemma le₂ (hx : x ≤ V₂.full) : h.cyl₂ x ≤ V.full :=
  (h.mono₂ hx).trans_eq h.cyl₂_full

variable (ha : a ≤ V₁.full) (hb : b ≤ V₁.full) (hx : x ≤ V₂.full) (hy : y ≤ V₂.full)
variable {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)

include ha hb hx hy hi hj in
lemma inclusion_pen (s t : ℝ) :
    f.map ((d₁.penalizeSeg a b i).hi s * (d₂.penalizeSeg x y j).hi t) ≤
      ((d.penalizeSeg (h.cyl₂ x) (h.cyl₂ y) j).penalizeSeg (h.cyl₁ a) (h.cyl₁ b) i).hi (s+t) := by
  let F (k : Bool) := if k then b else a
  let G (k : Bool) := if k then y else x
  let I (_ : Bool) := i
  let J (_ : Bool) := j
  have eq : (d.penalizeSeg (h.cyl₂ x) (h.cyl₂ y) j).penalizeSeg (h.cyl₁ a) (h.cyl₁ b) i =
      (d.addCuts (Sum.elim (h.cyl₁ ∘ F) (h.cyl₂ ∘ G)) (Sum.elim I J)).shift (-i-j) := by
    ext z
    · rfl
    simp [Deg.penalizeSeg, Deg.shift, F, G, I, J, Deg.addCuts_deg, Fintype.sum_sum_type]
    ring
  rw [eq]
  rw [Deg.penalizeSeg, Deg.penalizeSeg, hi_shift, hi_shift, hi_shift,
    show s+t-(-i-j) = s - -i + (t - -j) by ring]
  exact h.inclusion F G
    (by rintro (_|_); exact ha; exact hb)
    (by rintro (_|_); exact hx; exact hy)
    I J (fun _ => hi) (fun _ => hj) _ _

variable [C.ProductLength]

lemma len₁ (ha : a ≤ V₁.full) : len (h.cyl₁ a) = len a * len V₂.full := by
  rw [cyl₁, h.iso.mono.len_map, Cut.len_mul ha le_rfl]
  rw [h.on.src, Ob.full_mul]
  exact mul_le_mul' ha le_rfl

lemma len₂ (hx : x ≤ V₂.full) : len (h.cyl₂ x) = len V₁.full * len x := by
  rw [cyl₂, h.iso.mono.len_map, Cut.len_mul le_rfl hx]
  rw [h.on.src, Ob.full_mul]
  exact mul_le_mul' le_rfl hx

lemma len_full : len V.full = len V₁.full * len V₂.full := by
  rw [← h.cyl₁_full, h.len₁ le_rfl]

include ha hb hx hy

lemma deg_pen :
    ((d.penalizeSeg (h.cyl₂ x) (h.cyl₂ y) j).penalizeSeg (h.cyl₁ a) (h.cyl₁ b) i).deg V.full =
      (d₁.penalizeSeg a b i).deg V₁.full * len V₂.full +
      len V₁.full * (d₂.penalizeSeg x y j).deg V₂.full := by
  simp only [Deg.penalizeSeg_deg']
  rw [h.deg_full, h.len_full,
    inf_of_le_right ha, inf_of_le_right hb, inf_of_le_right hx, inf_of_le_right hy,
    inf_of_le_right (h.le₁ ha), inf_of_le_right (h.le₁ hb),
    inf_of_le_right (h.le₂ hx), inf_of_le_right (h.le₂ hy),
    h.len₁ ha, h.len₁ hb, h.len₂ hx, h.len₂ hy]
  ring

variable [C.PureRects] [C.Complete] [Clamp]
include hi hj

lemma slope_pen :
    ((d.penalizeSeg (h.cyl₂ x) (h.cyl₂ y) j).penalizeSeg (h.cyl₁ a) (h.cyl₁ b) i).slope =
      (d₁.penalizeSeg a b i).slope * (d₂.penalizeSeg x y j).slope := by
  have g₁ := Clamp.penalizeSeg h.full₁ a b hi
  have g₂ := Clamp.penalizeSeg h.full₂ x y hj
  have g := Clamp.penalizeSeg (Clamp.penalizeSeg h.full (h.cyl₂ x) (h.cyl₂ y) hj)
    (h.cyl₁ a) (h.cyl₁ b) hi
  have tail := Deg.tailLE_of_prefix g₁ g₂ g h.on.src h.iso.mono
    (h.inclusion_pen ha hb hx hy hi hj)
  symm
  apply tail.eq
  · rw [SLaw.mass_mul, g₁.mass, g₂.mass, g.mass, h.len_full]
  · rw [SLaw.moment_mul, g₁.mass, g₂.mass, g₁.moment, g₂.moment, g.moment,
      h.deg_pen ha hb hx hy]

end OAI.NumberTheory.BSD.RADCOM.C11.PrefixCompat

namespace OAI.NumberTheory.BSD.RADCOM.C11.PrefixCompat
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete] [Clamp]
variable {d : Deg C.Cut ℝ} {V : C.Cut}

section
variable (hd : d.FullOn V)

include hd

/-- Closedness after a uniform point-penalty lower bound. -/
lemma reg_of_point {x : C.Cut} (k : ℝ)
    (p : ∀ i : ℝ, 0 ≤ i → k + i * len x ≤ (d.penalizeSeg x x i).H 0) :
    d.Reg x := by
  by_contra hn
  obtain ⟨ε, e, l⟩ := Metric.eventually_nhds_iff.mp
    (hd.usc.eventually (x := x) (t := k) (fun h ↦ (hn h).elim))
  obtain ⟨i,hi,b⟩ : ∃ i : ℝ, 0 ≤ i ∧ d.H 0 - k < i * ε :=
    ⟨max 0 ((d.H 0 - k) / ε + 1), le_max_left ..,
      (div_lt_iff₀ e).mp ((lt_add_one _).trans_le (le_max_right ..))⟩
  let y := (d.penalizeSeg x x i).hi 0
  have opt : (d.penalizeSeg x x i).Opt 0 y := (Clamp.penalizeSeg hd x x hi).hi_opt 0
  have hy : d.Reg y := opt.1
  have lb : k + i * dist x y ≤ d.deg y := by
    have := (p i hi).trans_eq opt.2.symm
    rw [Deg.score_zero, Deg.penalizeSeg_deg, ← d1_eq, ← Cut.dist_eq] at this
    linarith only [this]
  have ub : d.deg y ≤ d.H 0 := by simpa only [Deg.score_zero] using hd.score_le_H 0 hy
  have lt : dist x y < ε := lt_of_mul_lt_mul_left (by linarith only [lb,ub,b]) hi
  exact (l (by rwa [dist_comm]) hy).not_ge ((le_add_of_nonneg_right
    (mul_nonneg hi dist_nonneg)).trans lb)

lemma reg_of_factor {x y : C.Cut} {d₁ : Deg C.Cut ℝ} {V₁}
    (hd₁ : d₁.FullOn V₁) (hx : d₁.Reg x) (a : SLaw)
    (ly : len y = len x * a.mass)
    (p : ∀ i : ℝ, 0 ≤ i →
      (d.penalizeSeg y y i).slope = (d₁.penalizeSeg x x i).slope * a) :
    d.Reg y := by
  apply reg_of_point hd (d₁.deg x * a.mass - len V₁ * a.put 0)
  intro i hi
  have g := Clamp.penalizeSeg hd₁ x x hi
  rw [ly, ← (Clamp.penalizeSeg hd y y hi).call, p i hi]
  have h := (d₁.penalizeSeg x x i).slope.call_mul_ge a 0 0
  rw [add_zero, g.mass, g.call] at h
  refine le_trans ?_ h
  have lb := g.score_le_H 0 (show (d₁.penalizeSeg x x i).Reg x from hx)
  rw [Deg.score_zero, Deg.penalizeSeg_deg, gap_self, add_zero, mul_zero, sub_zero] at lb
  linear_combination mul_le_mul_of_nonneg_right lb a.mass_nonneg

end

omit [C.Complete] [Clamp] in
private lemma pen_zero (d : Deg C.Cut ℝ) (x y : C.Cut) : d.penalizeSeg x y 0 = d := by
  ext
  · rfl
  · simp [Deg.penalizeSeg_deg]

variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.PureRects]
variable {V₁ V₂ V : C.Ob} {d₁ d₂ d : Deg C.Cut ℝ} {f : C.Arr}
variable (h : PrefixCompat V₁ V₂ V f d₁ d₂ d)

include h

lemma left {x} (hx : d₁.Reg x) : d.Reg (h.cyl₁ x) := by
  have le := h.full₁.le hx
  apply reg_of_factor h.full h.full₁ hx d₂.slope (by rw [h.len₁ le, h.full₂.mass])
  intro i hi
  simpa only [pen_zero] using h.slope_pen le le le_rfl le_rfl hi le_rfl

lemma right {x} (hx : d₂.Reg x) : d.Reg (h.cyl₂ x) := by
  have le := h.full₂.le hx
  apply reg_of_factor h.full h.full₂ hx d₁.slope (by rw [h.len₂ le, h.full₁.mass, mul_comm])
  intro i hi
  rw [mul_comm]
  simpa only [pen_zero] using h.slope_pen le_rfl le_rfl le le le_rfl hi

end OAI.NumberTheory.BSD.RADCOM.C11.PrefixCompat
