module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.NumberTheory.Langlands.BlochKato.HS.Stage

import OAI.NumberTheory.Langlands.BlochKato.HS.TraceLip
import OAI.NumberTheory.Langlands.Surplus

/-!
# Building X8 slices from trace bounds

`Slice.split` here via strong gap inequalities
(the midpoint test also works).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS

variable {X H : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : DegreePair X} {w : X → H}
  {a b c s : ℝ} {x y : X}

open DegreePair

private lemma simple (f : Concave X) (ha : 0 < a) (x) {p} (hp : p ∈ f.dom) :
    a * (f p - f.M a x) ≤ dist x p ^ 2 / 2 :=
  (weighted_gap f ha x hp).trans (by linarith [sq_nonneg (dist (f.prox a x) p)])

private lemma double (f : Concave X) (ha : 0 < a) (x) {p q} (hp : p ∈ f.dom) (hq : q ∈ f.dom) :
    a * (f p + f q - 2 * f.M a x) ≤
      (dist x p ^ 2 + dist x q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  linarith only [weighted_gap f ha x hp, weighted_gap f ha x hq,
    sq_nonneg (dist (f.prox a x) p - dist (f.prox a x) q),
    pow_le_pow_left₀ dist_nonneg (dist_triangle_left p q (f.prox a x)) 2]

/-- Fixed modulus across all the slices testing one intercept. -/
def modulus (a c s : ℝ) :=
  max (Real.sqrt (s^2 - 2 * (a*1*c)) / a)
    (max s (2 * Real.sqrt (8 * (3 * (s^2 / (a*1)) - c))))

variable {t : ℝ}

private lemma direct (ha : 0 < a) (ht : 0 < t) (x) {y} (hy : y ∈ D.dom) :
    D.surplus (t*a) (t*1) x / ((t*a)*(t*1)) ≤
      (D.h ((D.mix a 1).prox t x) - D.h y)/t + (dist x y/t)^2/(2*a) := by
  let p := (D.mix a 1).prox t x
  have hm : p ∈ D.dom := (D.mix a 1).prox_mem ht x
  have h : D.surplus (t*a) (t*1) x ≤
      t*a*(D.h p-D.h y) + dist x y^2/2 := by
    rw [D.surplus_scale ht ha zero_lt_one, mul_one, one_mul]
    linear_combination simple D.h (mul_pos ht ha) x hy.1 +
      simple D.v ht x hm.2 + weighted_M (D.mix a 1) ht x +
      t * (D.mix_apply ha zero_lt_one p)
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (t*a)*(t*1))).trans_eq
    (by dsimp only [p]; field_simp)

private lemma split (ha : 0 < a) (ht : 0 < t) (x) {y z} (hy : y ∈ D.dom) (hz : z ∈ D.dom) :
    let f := D.mix a 1; let p := f.prox t x
    2*a*(D.surplus (t*a) (t*1) x / ((t*a)*(t*1))) ≤
      (f p-f z)/t + a*((D.h z-D.h y)/t) + ((dist x y/t)^2+(dist x z/t)^2)/2 -
        ((dist p y/t)^2+(dist p z/t)^2)/4 := by
  intro f p
  have hm : p ∈ D.dom := f.prox_mem ht x
  rw [show ∀ b : ℝ, 2*a*(b / ((t*a)*(t*1))) = (2*b)/t^2 by intro; field_simp]
  have h : 2*D.surplus (t*a) (t*1) x ≤ t*(f p-f z) + t*a*(D.h z-D.h y) +
      (dist x y^2+dist x z^2)/2 - (dist p y^2+dist p z^2)/4 := by
    rw [D.surplus_scale ht ha zero_lt_one, mul_one, one_mul]
    linear_combination double D.h (mul_pos ht ha) x hm.1 hy.1 +
      double D.v ht x hm.2 hz.2 + 2 * weighted_M f ht x +
      t * (D.mix_apply ha zero_lt_one p) + t * (D.mix_apply ha zero_lt_one z)
  exact (div_le_div_of_nonneg_right h (sq_nonneg t)).trans_eq (by field_simp)

@[instance_reducible] def Trace.slice (ha : 0 < a) (ht : 0 < t) (h : Trace D w c) :
    Slice a c (modulus a c) where
  X := X
  H := H
  D := D.mix a 1
  h := D.h
  d := w
  P := (D.mix a 1).prox t
  t := t
  t_pos := ht
  simple := Set.univ
  dense := dense_univ
  domain := D.dom
  concave := ⟨(D.mix a 1).concave.1, by intro _ hx _ hy _ ht ht'; exact D.h.concave.2 hx.1 hy.1 ht ht'⟩
  good := (D.mix a 1).SlopeLe
  upward := Concave.SlopeLe.mono
  mem hx := hx.mem
  h_lip hx hy :=
    ((slopeLe_of_mix ha zero_lt_one (h.reserve.ray ha zero_lt_one) hx).1.le hy.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  D_lip hx hy := (hx.le hy).trans
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) dist_nonneg)
  d_lip hx hy := (h.lip ha zero_lt_one hx hy).trans
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) dist_nonneg)
  good_P := (D.mix a 1).slopeLe_prox ht
  move_P hx := (div_le_iff₀' ht).mp (hx.speed_le ht)
  dist_P := (D.mix a 1).dist_prox ht
  gap x _ hy := by
    rw [dist_comm _ x]
    linarith only [(D.mix a 1).gap' ht x hy]
  toll x := D.surplus (t*a) (t*1) x / ((t*a)*(t*1))
  energy := by
    rw [← funext (D.prox_mix_scale ht ha zero_lt_one)]
    exact h.pays (mul_pos ht ha) (mul_pos ht zero_lt_one)
  direct x _ hy := direct ha ht x hy
  split x _ _ hy hz := split ha ht x hy hz

end OAI.NumberTheory.Langlands.BlochKato.HS

namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Filter
open scoped Topology RealInnerProductSpace

variable {I V J : Type} {U : UFrame I} {X : I → Type} [∀ i, MetricSpace (X i)]
  [∀ i, CAT0 (X i)] [∀ i, CompleteSpace (X i)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {D : ∀ i, DegreePair (X i)} {f : ∀ i, V → X i}
  {a rate c : ℝ} {t : I → ℝ} {v g : V}
  {out : ∀ i, J → X i → ℝ} {fee : I → J → ℝ}
  {response : J → V} {q : J → ℝ} [Fintype J]

private lemma repair {p : I → Prop} (h : ∀ᶠ i in U.f, p i) :
    ∃ r : I → I, U.f.map r = U.f ∧ ∀ i, p (r i) := by
  classical
  obtain ⟨j,hj⟩ := h.exists
  refine ⟨fun i => if p i then i else j, ?_, ?_⟩
  · exact (map_congr (show (fun i => if p i then i else j) =ᶠ[U.f] id from
      h.mono fun i hi => ite_eq_left hi)).trans map_id
  · intro; dsimp only; split <;> assumption

/-- A campaign consists of a family of traces with a fixed list of
sensors. The conclusion of X8, with measured tube costs and
responses of those sensors (depending on an ONB choice).
All limit hypotheses may be restricted to events. -/
public theorem campaign [X8] (ha : 0 < a) (ht : ∀ᶠ i in U.f, 0 < t i)
    (hs : ∃ s, ∀ x, ∀ᶠ i in U.f, ((D i).mix a 1).SlopeLe (f i x) s)
    (hb : ∃ b : I → ℝ, Tendsto b U.f (𝓝 rate) ∧
      ∀ᶠ i in U.f, ((D i).mix a 1).SlopeLe (f i 0) (b i))
    (metric : ∀ x y, Tendsto (fun i => dist (f i x) (f i y) / t i) U.f (𝓝 (dist x y)))
    (mix : ∀ x, Tendsto (fun i => ((D i).mix a 1 (f i x) - (D i).mix a 1 (f i 0)) / t i)
      U.f (𝓝 ⟪v,x⟫))
    (hor : ∀ x, Tendsto (fun i => ((D i).h (f i x) - (D i).h (f i 0)) / t i)
      U.f (𝓝 ⟪g,x⟫))
    (read : ∀ j x, Tendsto (fun i => (out i j (f i x) - out i j (f i 0)) / t i)
      U.f (𝓝 ⟪response j,x⟫))
    (upper : ∀ j r, q j < r → ∀ᶠ i in U.f, fee i j ≤ r)
    (test : ∀ᶠ i in U.f, ∃ (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (w : X i → H), Trace (D i) w c ∧
        ∀ j, ∃ u : H, ‖u‖ ^ 2 ≤ fee i j ∧ ∀ x ∈ (D i).dom, ⟪w x,u⟫ = out i j x) :
    ∃ r h : ℝ,
      Tendsto (fun i => ((D i).h (((D i).mix a 1).prox (t i) (f i 0)) -
        (D i).h (f i 0)) / t i) U.f (𝓝 h) ∧
      (∀ x y, Tendsto (fun i =>
        (dist (((D i).mix a 1).prox (t i) (f i x)) (f i y) / t i) ^ 2)
        U.f (𝓝 (r^2 + dist x y ^ 2 - 2 * ⟪v,y-x⟫))) ∧
      ∀ e : OrthonormalBasis J ℝ V,
        ∑ j, (⟪response j, e j⟫ - q j / 2) ≤
          min h ((rate ^ 2 - ‖v - (2*a) • g‖ ^ 2) / (4*a)) - c := by
  obtain ⟨r,he,h⟩ := repair (ht.and test)
  have hr : Tendsto r U.f U.f := he.le
  choose H nH inH w hfield using (fun i => (h i).2)
  let S := fun i => (hfield i).1.slice ha (h i).1
  obtain ⟨s,hs⟩ := hs
  obtain ⟨b,hb,h0⟩ := hb
  have hdom (x) : ∀ᶠ i in U.f, f (r i) x ∈ (D (r i)).dom :=
    (hr.eventually (hs x)).mono fun _ hi => hi.mem
  let F : Flat U S V := {
    f i := f (r i)
    a := v
    g := g
    rate := rate
    metric x y := (metric x y).comp hr
    degree x := (mix x).comp hr
    horizontal x := (hor x).comp hr
    bound := ⟨s,fun x => hr.eventually (hs x)⟩
    sharp := ⟨_, hb.comp hr, (hr.eventually h0).mono fun i hi =>
      hi.le ((D _).mix a 1 |>.prox_mem (h i).1 _)⟩ }
  obtain ⟨m,k,htube,ineq⟩ := X8.flat ha F
  refine ⟨m,k,?_,?_,fun e => ?_⟩
  · rw [← he]
    exact tendsto_map'_iff.mpr htube.cost
  · intro x y
    rw [← he]
    exact tendsto_map'_iff.mpr (htube.tubes x y)
  have detect (j) : ∃ d : Sensor F, d.normSq ≤ q j ∧
      ∀ x, d.response x = ⟪response j, x⟫ := by
    choose u hu hread using (fun i => (hfield i).2 j)
    have bound z (hz : q j < z) : ∀ᶠ i in U.f, ‖u i‖ ^ 2 ≤ z :=
      (hr.eventually (upper j z hz)).mono fun i hi => (hu i).trans hi
    obtain ⟨l,_,hl⟩ := (isCompact_Icc (a := 0) (b := q j + 1)).ultrafilter_le_nhds'
      (U.ultra.map fun i => ‖u i‖ ^ 2)
      ((bound _ (lt_add_one _)).mono fun _ hi => ⟨sq_nonneg _,hi⟩)
    change Tendsto _ _ _ at hl
    refine ⟨⟨u,l,(innerSL ℝ (response j)).toLinearMap,hl,?_⟩,
      le_of_forall_gt_imp_ge_of_dense fun z hz => le_of_tendsto hl (bound z hz), fun _ => rfl⟩
    intro x
    refine ((read j x).comp hr).congr' ?_
    filter_upwards [hdom x, hdom 0] with i hi hj
    simp only [Function.comp_apply, ← hread i _ hi, ← hread i _ hj]
    rw [← inner_sub_left, real_inner_comm]
    rfl
  choose d hn hd using detect
  exact le_trans (Finset.sum_le_sum fun j _ => sub_le_sub (hd j _).ge
    (div_le_div_of_nonneg_right (hn j) (by norm_num))) (ineq e d)

end OAI.NumberTheory.Langlands.BlochKato.HS
