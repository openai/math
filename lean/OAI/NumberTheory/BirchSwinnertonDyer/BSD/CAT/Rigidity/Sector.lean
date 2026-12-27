module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Rigidity.Flux
public import OAI.NumberTheory.BirchSwinnertonDyer.Ray
public import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


namespace Rigidity

open Set _root_.Filter Filter Topology

variable {X : Type*} [MetricSpace X] [Busemann X]

abbrev Plane := ℝ × ℝ

def QAffine (f : Plane → X) : Prop :=
  ∀ {t : ℝ}, t ∈ Icc 0 1 → ∀ {a b}, 0 ≤ a → 0 ≤ b →
    f ((1-t) • a + t • b) = mix t (f a) (f b)

private theorem convex {t : ℝ} (ht : t ∈ Icc 0 1) {a b : Plane}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1-t) • a + t • b :=
  add_nonneg (smul_nonneg (in_flip ht).1 ha) (smul_nonneg ht.1 hb)

namespace QAffine

variable {f : Plane → X} (hf : QAffine f)
include hf

private theorem transfer {a b c d : Plane}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a-b=c-d) :
    dist (f a) (f b) ≤ dist (f c) (f d) := by
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lim (x y : X) : Tendsto (fun t => mix t x y) (𝓝[>] 0) (𝓝 x) := by
    nth_rw 2 [← mix_zero x y]
    exact ht0.catMix tendsto_const_nhds tendsto_const_nhds
  apply le_of_tendsto ((lim (f a) (f c)).dist (lim (f b) (f d)))
  filter_upwards [self_mem_nhdsWithin, ht0.eventually (ge_mem_nhds zero_lt_one)] with t ht ht1
  have ht' : t ∈ Icc 0 1 := ⟨(show 0<t from ht).le,ht1⟩
  apply (mul_le_mul_iff_right₀ (show 0<t from ht)).mp
  rw [← dist_mix_left ht', ← hf ht' ha hc, ← hf ht' hb hd,
    ← hf ht' (convex ht' ha hc) (convex ht' hb hd)]
  rw [show _ • _ + t • ((1-t) • b + t • d) = (1-t) • a + t • d by
    rw [sub_eq_iff_eq_add.mp h]; module, hf ht' ha hc, hf ht' ha hd]
  exact dist_mix_right_le ht' ..

def p (f : Plane → X) (x : Plane) : ℝ :=
  dist (f (x+(-x⊔0))) (f (-x⊔0))

theorem dist_eq {a b : Plane} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (f a) (f b) = p f (a-b) := by
  let z := (-(a-b)⊔0)
  have hz : 0 ≤ (a-b)+z := neg_le_iff_add_nonneg'.mp le_sup_left
  exact le_antisymm (hf.transfer ha hb hz le_sup_right (by abel))
    (hf.transfer hz le_sup_right ha hb (by abel))

theorem neg (x : Plane) : p f (-x) = p f x := by
  let z := (-x⊔0)
  have hz : 0 ≤ x+z := neg_le_iff_add_nonneg'.mp le_sup_left
  rw [show -x=z-(x+z) by abel, ← hf.dist_eq le_sup_right hz, dist_comm]
  rfl

private theorem hom_small {t : ℝ} (ht : t ∈ Icc 0 1) (x : Plane) :
    p f (t • x) = t * p f x := by
  let z := (-x⊔0)
  have hz : 0 ≤ x+z := neg_le_iff_add_nonneg'.mp le_sup_left
  have hz0 : 0 ≤ z := le_sup_right
  rw [show t • x = (1-t) • z + t • (x+z) - z by module,
    ← hf.dist_eq (convex ht hz0 hz) hz0, hf ht hz0 hz,
    dist_comm, dist_mix_left ht, dist_comm]
  rfl

theorem hom {t : ℝ} (ht : 0 ≤ t) (x : Plane) :
    p f (t • x) = t * p f x := by
  rcases le_total t 1 with h|h
  · exact hf.hom_small ⟨ht,h⟩ x
  have ht' : 0<t := zero_lt_one.trans_le h
  have h' := hf.hom_small (show t⁻¹ ∈ Icc 0 1 from
    ⟨by positivity, inv_le_one_of_one_le₀ h⟩) (t • x)
  rw [smul_smul, inv_mul_cancel₀ ht'.ne', one_smul] at h'
  rw [h',mul_inv_cancel_left₀ ht'.ne']

theorem hom_abs (t : ℝ) (x : Plane) : p f (t • x) = |t| * p f x := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,hf.hom h]
  rw [abs_of_nonpos h, ← hf.hom (neg_nonneg.mpr h), neg_smul,hf.neg]

theorem double (x : Plane) : p f (x - -x) = 2*p f x := by
  rw [show x - -x = (2:ℝ) • x by module, hf.hom (by norm_num)]

private theorem lift_bracket (u v : Plane) {t M : ℝ}
    (h : ∀ x, t * (2*p f x - p f (x-u) - p f (x-v)) ≤ M) :
    t * p f (u+v) ≤ M := by
  -- iterate along x = n/2 (u+v) + r/2 (u-v)
  by_contra! hbad
  let e := (t * p f (u+v) - M)/4
  have he : 0 < e := by unfold e; linarith
  let P := t * p f (u-v)
  let C := P^2/(16*e)
  let w (n r : ℝ) := (n/2) • (u+v) + (r/2) • (u-v)
  have bound (n : ℕ) (r : ℝ) :
      t * p f (w n r) ≤ n*M/2 + C + (n+r^2)*e := by
    induction n generalizing r with
    | zero =>
      simp only [Nat.cast_zero,w,zero_div,zero_smul,zero_add,zero_mul,hf.hom_abs,
        abs_div,show |(2:ℝ)|=2 by norm_num]
      have hC : C*(16*e) = P^2 := div_mul_cancel₀ _ (by positivity)
      apply (mul_le_mul_iff_left₀ (show 0 < 16*e by positivity)).mp
      have hs := sq_nonneg (P-4*e*|r|)
      rw [sub_sq,mul_pow (4*e),sq_abs] at hs
      unfold P at hC hs; linarith only [hC,hs]
    | succ n ih =>
      rw [Nat.cast_succ]
      have g := h (w (n+1) r)
      rw [show w (n+1) r - u = w n (r-1) by unfold w; module,
        show w (n+1) r - v = w n (r+1) by unfold w; module] at g
      linarith only [g,ih (r-1),ih (r+1)]
  obtain ⟨n,hn⟩ := exists_nat_gt (C / e)
  have g := bound n 0
  simp only [w,zero_div,zero_smul,add_zero,hf.hom (show 0 ≤ (n:ℝ)/2 by positivity)] at g
  have hlt := (div_lt_iff₀ he).mp hn
  unfold e at g hlt
  linarith only [g,hlt]

private theorem dist_shift (x y : Plane) :
    ∀ᶠ z in atTop, dist (f (x+z)) (f (y+z)) = p f (x-y) := by
  filter_upwards [eventually_ge_atTop (-x), eventually_ge_atTop (-y)] with z hx hy
  rw [hf.dist_eq (neg_le_iff_add_nonneg'.mp hx) (neg_le_iff_add_nonneg'.mp hy),
    add_sub_add_right_eq_sub]

private theorem wire_shift (u v x : Plane) :
    ∀ᶠ z in atTop,
      wire (f (u+z)) (f (-u+z)) (f (v+z)) (f (-v+z)) (f (x+z)) (f (-x+z)) =
        2 * (2*p f x - p f (x-u) - p f (x-v)) := by
  filter_upwards [hf.dist_shift x (-x), hf.dist_shift x u, hf.dist_shift x v,
    hf.dist_shift (-x) (-u), hf.dist_shift (-x) (-v)]
    with z h hu hv hu' hv'
  rw [wire,h,hu,hv,hu',hv',hf.double,
    show -x - -u = -(x-u) by abel, show -x - -v = -(x-v) by abel,
    hf.neg,hf.neg]
  ring

/-- Parallelogram bound for any pair of chords in a quadrant-affine map. -/
theorem parallelogram (g : Flux X) (u v : Plane) :
    p f (u+v)^2 + p f (u-v)^2 ≤ 2*p f u ^ 2 + 2*p f v ^ 2 := by
  let t := p f (u+v)
  let s := p f (u-v)
  let B := (t^2+s^2)/2 + p f u ^ 2 + p f v ^ 2
  have aux : t * p f (u+v) ≤ B - s * p f (u + -v) := by
    apply hf.lift_bracket
    intro x
    rw [le_sub_comm]
    apply hf.lift_bracket
    intro y
    obtain ⟨z,hx,hy,hu,hv⟩ := ((hf.wire_shift u v x).and ((hf.wire_shift u (-v) y).and
      ((hf.dist_shift u (-u)).and (hf.dist_shift v (-v))))).exists
    have h := g (f (u+z)) (f (-u+z)) (f (v+z)) (f (-v+z))
      (f (x+z)) (f (-x+z)) (f (y+z)) (f (-y+z))
      t dist_nonneg s dist_nonneg
    rw [neg_neg] at hy
    rw [hx,hy,hu,hv,hf.double,hf.double] at h
    unfold B
    linarith only [h]
  rw [← sub_eq_add_neg] at aux
  unfold B t s at aux
  linarith only [aux]

theorem cn (g : Flux X) {a b c : Plane} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    dist (f a) (mid (f b) (f c)) ^ 2 ≤ (dist (f a) (f b) ^ 2 + dist (f a) (f c)^2)/2
      - dist (f b) (f c)^2/4 := by
  have h := hf.parallelogram g (a-c) (a-b)
  let z := (1 - 1/2:ℝ) • b + (1/2:ℝ) • c
  rw [show (a-c)+(a-b) = (a-z) - -(a-z) by unfold z; module,
    show (a-c)-(a-b) = b-c by abel,hf.double] at h
  rw [mid,← hf in_half hb hc,hf.dist_eq ha (convex in_half hb hc),
    hf.dist_eq ha hb,hf.dist_eq ha hc,hf.dist_eq hb hc]
  unfold z at h
  linarith only [h]

end QAffine

structure Sector (α β : ℝ → X) (r s k : ℝ) : Prop where
  left : Ray α r
  right : Ray β s
  linear : ∀ t ≥ 0, dist (α t) (β t) = t*k

namespace Sector

variable {α β : ℝ → X} {r s k : ℝ} (h : Sector α β r s k)

def len (a : Plane) : ℝ := a.1+a.2

theorem len_nonneg {a : Plane} (ha : 0 ≤ a) : 0 ≤ len a :=
  add_nonneg ha.1 ha.2

def f (α β : ℝ → X) (a : Plane) : X :=
  mix (a.2/len a) (α (len a)) (β (len a))

include h

omit [Busemann X] in
theorem base : α 0 = β 0 := by simpa using h.linear 0 le_rfl

private theorem char {a : Plane} (ha : 0 ≤ a) (x : X) :
    x = f α β a ↔
      dist (α (len a)) x ≤ a.2*k ∧ dist x (β (len a)) ≤ a.1*k := by
  have ha1 : 0 ≤ a.1 := ha.1
  have ha2 : 0 ≤ a.2 := ha.2
  have ha' : a.2 ≤ len a := le_add_of_nonneg_left ha1
  have ht := in_div ha2 ha'
  have iff : x = f α β a ↔ IsMix (a.2/len a) (α (len a)) (β (len a)) x :=
    ⟨by rintro rfl; exact isMix_mix ht .., fun g => g.eq_mix ht⟩
  have e : a.2/len a * len a = a.2 := by
    by_cases g : len a = 0
    · rw [g,mul_zero]; linarith
    · exact div_mul_cancel₀ _ g
  rw [iff, IsMix, h.linear _ (len_nonneg ha), ← mul_assoc, ← mul_assoc, sub_mul, e,
    show 1*len a - a.2 = a.1 by unfold len; ring]

omit h in
private theorem affine_ray {v : ℝ → X} {p t u w : ℝ} (hv : Ray v p)
    (ht : t ∈ Icc 0 1) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    v ((1-t)*u+t*w) = mix t (v u) (v w) := by
  have h0 : 0 ≤ (1-t)*u+t*w :=
    add_nonneg (mul_nonneg (in_flip ht).1 hu) (mul_nonneg ht.1 hw)
  apply IsMix.eq_mix _ ht
  rw [IsMix,hv hu h0,hv h0 hw,hv hu hw,
    show u-_ = t*(u-w) by ring, show ((1-t)*u+t*w)-w = (1-t)*(u-w) by ring,
    abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (in_flip ht).1,
    mul_assoc,mul_assoc]
  exact ⟨le_rfl,le_rfl⟩

theorem affine : QAffine (f α β) := by
  intro t ht a b ha hb
  symm
  rw [h.char (convex ht ha hb),
    show len ((1-t) • a + t • b) = (1-t)*len a+t*len b by
      simp [len];ring,
    affine_ray h.left ht (len_nonneg ha) (len_nonneg hb),
    affine_ray h.right ht (len_nonneg ha) (len_nonneg hb)]
  obtain ⟨al,ar⟩ := (h.char ha _).mp rfl
  obtain ⟨bl,br⟩ := (h.char hb _).mp rfl
  constructor
  · apply (dist_mix_mix_le ht ..).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left al (in_flip ht).1)
      (mul_le_mul_of_nonneg_left bl ht.1)).trans
    exact le_of_eq (by simp; ring)
  · apply (dist_mix_mix_le ht ..).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left ar (in_flip ht).1)
      (mul_le_mul_of_nonneg_left br ht.1)).trans
    exact le_of_eq (by simp; ring)

theorem axisL {t : ℝ} (ht : 0 ≤ t) : α t = f α β (t,0) := by
  rw [h.char (a:=(t,0)) ⟨ht,le_rfl⟩]
  simp [len,h.linear _ ht]

theorem axisR {t : ℝ} (ht : 0 ≤ t) : β t = f α β (0,t) := by
  rw [h.char (a:=(0,t)) ⟨le_rfl,ht⟩]
  simp [len,h.linear _ ht]

theorem step (g : Flux X) {t : ℝ} (ht : 0 ≤ t) :
    dist (α 1) (β ((1/2)*t)) ^ 2 ≤ (r^2 + dist (α 1) (β t)^2)/2 - (t*s)^2/4 := by
  have he : dist (α 1) (β 0) = r := by
    rw [← h.base, dist_comm,h.left.dist_one]
  rw [(h.right.radial in_half ht).eq_mix in_half,← h.right.dist_zero ht,← he,
    h.axisL zero_le_one,h.axisR le_rfl,h.axisR ht]
  exact QAffine.cn h.affine g ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,le_rfl⟩ ⟨le_rfl,ht⟩

theorem steps (g : Flux X) (n : ℕ) :
    dist (α 1) (β ((1/2)^n)) ^ 2 ≤
      r^2 + ((1/2)^n*s)^2 + (1/2)^n*(k^2-r^2-s^2) := by
  induction n with
  | zero =>
    rw [pow_zero,h.linear 1 zero_le_one]
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [pow_succ' _ n]
    apply (h.step g (by positivity)).trans
    linarith only [ih]

theorem opposite (g : Flux X)
    {γ : ℝ → X} {m : ℝ} (j : Sector γ β r s m)
    (hopp : dist (α 1) (γ 1) = 2*r) :
    2*r^2 + 2*s^2 ≤ k^2 + m^2 := by
  have bound (t : ℝ) : 2*r^2 ≤ dist (α 1) (β t)^2 + dist (γ 1) (β t)^2 := by
    have hle := pow_le_pow_left₀ dist_nonneg (dist_triangle (α 1) (β t) (γ 1)) 2
    rw [hopp,dist_comm (β t)] at hle
    linarith only [hle,sq_nonneg (dist (α 1) (β t)-dist (γ 1) (β t))]
  have hl : Tendsto (fun n : ℕ => k^2+m^2+2*(1/2)^n*s^2) atTop (𝓝 (k^2+m^2)) := by
    have h0 : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((h0.const_mul 2).mul_const (s^2)).const_add (k^2+m^2)
  apply ge_of_tendsto' hl
  intro n
  apply (mul_le_mul_iff_right₀ (show 0 < ((1:ℝ)/2)^n by positivity)).mp
  linarith only [h.steps g n, j.steps g n,bound ((1/2)^n)]

end Sector

end Rigidity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
