module
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Analysis

open Set Filter
open scoped Topology

/-- Monotone midpoint-convex implies chord inequality. -/
theorem chord_of_mid {f : ℝ → ℝ} (hm : Monotone f)
    (mid : ∀ x t, 0 < t → f (x+t)+f (x+t) ≤ f x+f (x+t+t))
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    (z-x) * (f y - f x) ≤ (y-x) * (f z - f x) := by
  let g r := (z-x) * (f r - f x) - (r-x) * (f z - f x)
  have hxz : 0 ≤ z-x := sub_nonneg.mpr (hxy.trans hyz)
  have gx : g x = 0 := by simp [g]
  have gz : g z = 0 := by simp [g]
  have gg (r t : ℝ) (ht : 0 ≤ t) :
      g (r+t)+g (r+t) ≤ g r+g (r+t+t) := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · dsimp only [g]
      linear_combination (z-x) * mid r t ht
  have bdd : BddAbove (g '' Icc x z) := by
    refine ⟨(z-x) * (f z - f x), ?_⟩
    rintro _ ⟨r, ⟨hxr, hrz⟩, rfl⟩
    exact sub_le_iff_le_add.mpr
      (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (sub_le_sub (hm hrz) le_rfl) hxz)
        (mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr (hm (hxr.trans hrz)))))
  let M := sSup (g '' Icc x z)
  have bd {r} (hxr : x ≤ r) (hrz : r ≤ z) : g r ≤ M :=
    le_csSup bdd (mem_image_of_mem _ ⟨hxr,hrz⟩)
  have hM : M ≤ M / 2 := by
    refine csSup_le ((nonempty_Icc.mpr (hxy.trans hyz)).image g) ?_
    rintro _ ⟨r, ⟨hxr, hrz⟩, rfl⟩
    rcases le_total (r-x) (z-r) with h | h
    · have e := gg x (r-x) (by linarith)
      rw [add_sub_cancel] at e
      linarith [bd (r := r+(r-x)) (by linarith) (by linarith)]
    · have e := gg (r-(z-r)) (z-r) (by linarith)
      rw [sub_add_cancel, add_sub_cancel] at e
      linarith [bd (r := r-(z-r)) (by linarith) (by linarith)]
  exact sub_nonpos.mp ((bd hxy hyz).trans (by linarith))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive first and mixed second differences. -/
structure Steps (D : Submodule ℝ E) (P : E → Prop) (f : E → ℝ) : Prop where
  mono {x p} : x ∈ D → p ∈ D → P p → f x ≤ f (x+p)
  mixed {x p q} : x ∈ D → p ∈ D → q ∈ D → P p → P q →
    f (x+p) + f (x+q) ≤ f x + f (x+p+q)

/-- Decreasing directional quotient. -/
def dq (f : E → ℝ) (x p : E) (h : ℝ) : ℝ :=
  (f (x - h • p) - f x) / h

/-- Decreasing directional derivative. -/
def var (f : E → ℝ) (x p : E) : ℝ :=
  limUnder (𝓝[>] 0) (dq f x p)

/-- Lipschitz on D locally. -/
abbrev Lip (D : Submodule ℝ E) (f : E → ℝ) :=
  LocallyLipschitzOn (D : Set E) f

/-- First variation, additive. -/
structure Jet (D : Submodule ℝ E) (P : E → Prop) (f : E → ℝ) : Prop where
  lip : Lip D f
  limit {x p} : x ∈ D → p ∈ D → P p → Tendsto (dq f x p) (𝓝[>] 0) (𝓝 (var f x p))
  add {x p q} : x ∈ D → p ∈ D → q ∈ D → P p → P q →
    var f x (p+q) = var f x p + var f x q

def Scalable (P : E → Prop) : Prop := ∀ ⦃p⦄, P p → ∀ ⦃t : ℝ⦄, 0 < t → P (t • p)

variable {D : Submodule ℝ E} {P : E → Prop} {f : E → ℝ} {x y p q : E}

namespace Steps

theorem mono' (s : Steps D P f) (hx : x ∈ D) (hy : y ∈ D) (h : P (y-x)) :
    f x ≤ f y := by
  simpa only [add_sub_cancel] using s.mono hx (D.sub_mem hy hx) h

theorem chord (s : Steps D P f) (sc : Scalable P)
    (hx : x ∈ D) (hp : p ∈ D) (gp : P p)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (c-a) * (f (x + b • p) - f (x + a • p)) ≤
      (b-a) * (f (x + c • p) - f (x + a • p)) := by
  have mem (t : ℝ) := D.add_mem hx (D.smul_mem t hp)
  refine chord_of_mid (f := fun t => f (x + t • p)) ?_ ?_ hab hbc
  · intro a b hab
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    apply s.mono' (mem a) (mem b)
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact sc gp (sub_pos.mpr h)
  · intro a t ht
    simp only [add_smul, ← add_assoc]
    exact s.mixed (mem a) (D.smul_mem t hp) (D.smul_mem t hp) (sc gp ht) (sc gp ht)

theorem lip (s : Steps D P f) (sc : Scalable P) {e : E} (he : e ∈ D)
    (dom : ∀ v ∈ D, ∀ t : ℝ, ‖v‖ < t → P (t • e - v)) : Lip D f := by
  have ge : P e := by simpa using dom 0 D.zero_mem 1 (by simp)
  intro x hx
  let z := x + e
  have hz : z ∈ D := D.add_mem hx he
  let K := f (z + e) - f z
  have hK : 0 ≤ K := sub_nonneg.mpr (s.mono hz he ge)
  let u := Metric.ball x (1/4) ∩ (D : Set E)
  have bd (a b : E) (ha : a ∈ u) (hb : b ∈ u) :
      f a - f b ≤ 2 * K * dist a b := by
    by_cases heq : a = b
    · simp [heq]
    have dax := Metric.mem_ball.mp ha.1
    have dbx := Metric.mem_ball.mp hb.1
    let t := 2 * dist a b
    have hd : 0 < dist a b := dist_pos.mpr heq
    have t0 : 0 < t := mul_pos (by norm_num) hd
    have t1 : t ≤ 1 := by
      have h := dist_triangle a x b
      rw [dist_comm x b] at h
      unfold t
      linarith
    have ht := D.smul_mem t he
    have h₁ : f a ≤ f (b + t • e) := by
      apply s.mono' ha.2 (D.add_mem hb.2 ht)
      rw [show b + t • e - a = t • e - (a-b) by abel]
      apply dom _ (D.sub_mem ha.2 hb.2)
      rw [← dist_eq_norm_sub]
      dsimp [t]; linarith
    have g : P (z-b) := by
      rw [show z-b = (1:ℝ) • e - (b-x) by simp [z]; abel]
      apply dom _ (D.sub_mem hb.2 hx)
      rw [← dist_eq_norm_sub]
      linarith
    have h₂ := s.mixed hb.2 (D.sub_mem hz hb.2) ht g (sc ge t0)
    rw [add_sub_cancel] at h₂
    have h₃ := s.chord sc hz he ge t0.le t1
    simp only [sub_zero, zero_smul, add_zero, one_smul, one_mul] at h₃
    rw [mul_right_comm]
    change _ ≤ t * K
    unfold K
    linear_combination h₁ + h₂ + h₃
  refine ⟨⟨2 * K, by positivity⟩, u, inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num)))
    self_mem_nhdsWithin, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨bd a b ha hb, dist_comm b a ▸ bd b a hb ha⟩

theorem broaden {Q : E → Prop} (s : Steps D P f) (lip : Lip D f)
    {e : E} (he : e ∈ D)
    (approx : ∀ p ∈ D, Q p → ∀ t : ℝ, 0 < t → P (p + t • e)) :
    Steps D Q f := by
  let l := 𝓝[>] (0:ℝ)
  have mem {p} (h : p ∈ D) (t : ℝ) := D.add_mem h (D.smul_mem t he)
  have path (p : E) : Tendsto (fun t => p + t • e) l (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add
      ((show Tendsto id l (𝓝 0) from tendsto_id'.mpr nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := e)))
  have post {u : ℝ → E} {a} (t : Tendsto u l (𝓝 a)) (ha : a ∈ D) (hu : ∀ t, u t ∈ D) :
      Tendsto (fun t => f (u t)) l (𝓝 (f a)) :=
    (lip.continuousOn a ha).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨t, Eventually.of_forall hu⟩)
  have single {x p} (hx : x ∈ D) (hp : p ∈ D) :=
    post ((tendsto_const_nhds (x := x)).add (path p)) (D.add_mem hx hp)
      (fun t => D.add_mem hx (mem hp t))
  have pos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  constructor
  · intro x p hx hp gp
    exact ge_of_tendsto (single hx hp)
      (pos.mono fun t ht => s.mono hx (mem hp t) (approx p hp gp t ht))
  · intro x p q hx hp hq gp gq
    have big := post (((tendsto_const_nhds (x := x)).add (path p)).add (path q))
      (D.add_mem (D.add_mem hx hp) hq)
      (fun t => D.add_mem (D.add_mem hx (mem hp t)) (mem hq t))
    refine le_of_tendsto_of_tendsto
      ((single hx hp).add (single hx hq))
      ((tendsto_const_nhds (x := f x)).add big)
      (pos.mono fun t ht => s.mixed hx (mem hp t) (mem hq t)
        (approx p hp gp t ht) (approx q hq gq t ht))

theorem limit (s : Steps D P f) (sc : Scalable P) (hx : x ∈ D) (hp : p ∈ D) (gp : P p) :
    Tendsto (dq f x p) (𝓝[>] 0) (𝓝 (var f x p)) := by
  have mono : MonotoneOn (dq f x p) (Ioi 0) := by
    intro a ha b hb hab
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    apply (div_le_div_iff₀ ha hb).mpr
    have h := s.chord sc hx hp gp (neg_le_neg hab) (neg_nonpos.mpr ha.le)
    simp only [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at h
    linear_combination h
  have bd : BddBelow (dq f x p '' Ioi 0) := by
    refine ⟨f x - f (x+p), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have ha : 0 < a := ha
    apply (le_div_iff₀ ha).mpr
    have h := s.chord sc hx hp gp (neg_nonpos.mpr ha.le) zero_le_one
    simp only [zero_smul, add_zero, one_smul, neg_smul, ← sub_eq_add_neg] at h
    linear_combination h
  unfold var
  rw [(mono.tendsto_nhdsGT bd).limUnder_eq]
  exact mono.tendsto_nhdsGT bd

/-- The cross difference at 0 is bounded by the second difference on the
diagonal. -/
private theorem sandwich (s : Steps D P f) (hx : x ∈ D)
    (hp : p ∈ D) (hq : q ∈ D) (gp : P p) (gq : P q) (gr : P (p+q)) :
    f (x-p) + f (x-q) ≤ f (x-(p+q)) + f x ∧
    3 * f (x-(p+q)) ≤ f (x-(p+q)-(p+q)) + (f (x-p) + f (x-q)) := by
  let r := p+q
  have hr : r ∈ D := D.add_mem hp hq
  have ra : x-r+p = x-q := by unfold r; abel
  have rb : x-r+q = x-p := by unfold r; abel
  constructor
  · have h := s.mixed (D.sub_mem hx hr) hq hp gq gp
    rw [rb, ra, sub_add_cancel] at h
    exact h
  change 3 * f (x-r) ≤ _
  have h := s.mixed (D.sub_mem (D.sub_mem hx hr) hr) hr hq gr gq
  rw [sub_add_cancel, rb,
    show x-r-r+q = x-r-p by unfold r; abel] at h
  have k := s.mixed (D.sub_mem (D.sub_mem hx hr) hp) hp hp gp gp
  rw [sub_add_cancel, ra] at k
  change _ ≤ f (x-r-r) + _
  linear_combination h + k

end Steps

theorem tendsto_pos_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using h.const_mul c
  · have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    exact pos.mono fun t ht => mul_pos hc ht

def Addable (P : E → Prop) : Prop := ∀ ⦃p q⦄, P p → P q → P (p+q)

theorem Steps.jet (s : Steps D P f) (sc : Scalable P) (add : Addable P) (lip : Lip D f) :
    Jet D P f := by
  refine ⟨lip, s.limit sc, ?_⟩
  intro x p q hx hp hq gp gq
  have a := (s.limit sc hx hp gp).add (s.limit sc hx hq gq)
  have b := s.limit sc hx (D.add_mem hp hq) (add gp gq)
  have c := b.comp (tendsto_pos_mul (c := 2) (by norm_num))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have sw (t : ℝ) (ht : 0 < t) :=
    s.sandwich hx (D.smul_mem t hp) (D.smul_mem t hq)
      (sc gp ht) (sc gq ht) (add (sc gp ht) (sc gq ht))
  apply le_antisymm
  · suffices 3 * var f x (p+q) ≤ 2 * var f x (p+q) + (var f x p + var f x q) by
      linear_combination this
    apply le_of_tendsto_of_tendsto (b.const_mul 3) ((c.const_mul 2).add a)
    apply pos.mono
    intro t ht
    simp only [Function.comp_apply, dq]
    rw [mul_smul, two_smul, ← sub_sub x _ (t • (p+q)), smul_add]
    linear_combination (sw t ht).2 / t
  · apply le_of_tendsto_of_tendsto a b
    apply pos.mono
    intro t ht
    simp only [dq, smul_add]
    linear_combination (sw t ht).1 / t

theorem Jet.of_sub {a b : E → ℝ} (add : Addable P)
    (A : Jet D P a) (B : Jet D P b) (eqn : ∀ x ∈ D, f x = a x - b x) :
    Jet D P f := by
  have lim {x p} (hx : x ∈ D) (hp : p ∈ D) (gp : P p) :
      Tendsto (dq f x p) (𝓝[>] 0) (𝓝 (var a x p - var b x p)) := by
    refine ((A.limit hx hp gp).sub (B.limit hx hp gp)).congr (fun t => ?_)
    rw [dq, dq, dq, eqn x hx, eqn _ (D.sub_mem hx (D.smul_mem t hp))]
    ring
  have v {x p} (hx : x ∈ D) (hp : p ∈ D) (gp : P p) :
      var f x p = var a x p - var b x p :=
    (lim hx hp gp).limUnder_eq
  constructor
  · intro x hx
    obtain ⟨K, t, ht, h⟩ := (A.lip.sub B.lip) hx
    refine ⟨K, t ∩ D, inter_mem ht self_mem_nhdsWithin, ?_⟩
    rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩
    rw [eqn y hy', eqn z hz']
    exact h hy hz
  · intro x p hx hp gp
    rw [v hx hp gp]
    exact lim hx hp gp
  · intro x p q hx hp hq gp gq
    rw [v hx hp gp, v hx hq gq, v hx (D.add_mem hp hq) (add gp gq),
      A.add hx hp hq gp gq, B.add hx hp hq gp gq]
    abel

@[simp] theorem var_zero (f : E → ℝ) (x : E) : var f x 0 = 0 := by
  have : Tendsto (dq f x 0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr (fun _ => by simp [dq])
  exact this.limUnder_eq

theorem Jet.smul (j : Jet D P f)
    (hx : x ∈ D) (hp : p ∈ D) (gp : P p) {c : ℝ} (hc : 0 ≤ c) :
    var f x (c • p) = c * var f x p := by
  rcases hc.eq_or_lt with e | e
  · simp [← e]
  apply Tendsto.limUnder_eq
  refine (((j.limit hx hp gp).comp (tendsto_pos_mul e)).const_mul c).congr (fun t => ?_)
  simp only [Function.comp_apply, dq]
  rw [← mul_smul, mul_comm t, mul_div_assoc', mul_div_mul_left _ _ e.ne']

/-- Joint directional derivative, in filter form. -/
theorem Jet.joint (j : Jet D P f) {ι : Type*} {l : Filter ι} {t : ι → ℝ} {w : ι → E}
    (hx : x ∈ D) (hp : p ∈ D) (gp : P p)
    (ht : Tendsto t l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 p))
    (mem : ∀ᶠ i in l, w i ∈ D) :
    Tendsto (fun i => dq f x (w i) (t i)) l (𝓝 (var f x p)) := by
  obtain ⟨K, u, hu, h⟩ := j.lip hx
  have path {W : ι → E} (cp : Tendsto W l (𝓝 p)) (m : ∀ᶠ i in l, W i ∈ D) :
      ∀ᶠ i in l, x - t i • W i ∈ u := by
    have hm : Tendsto (fun i => x - t i • W i) l (𝓝[(D : Set E)] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, m.mono fun i hi => D.sub_mem hx (D.smul_mem _ hi)⟩
      simpa using (tendsto_const_nhds (x := x)).sub
        ((tendsto_nhdsWithin_iff.mp ht).1.smul cp)
    exact hm hu
  apply ((j.limit hx hp gp).comp ht).congr_dist
  have dst : Tendsto (fun i => K * dist p (w i)) l (𝓝 (0:ℝ)) := by
    simpa using ((tendsto_const_nhds (x := p)).dist hw).const_mul (K:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ dst
  have pos : ∀ᶠ i in l, 0 < t i := (tendsto_nhdsWithin_iff.mp ht).2
  filter_upwards [pos, path tendsto_const_nhds (Eventually.of_forall fun _ => hp),
    path hw mem] with i ti pi wi
  have e := h.dist_le_mul _ pi _ wi
  rw [dist_sub_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos ti, mul_comm (t i),
    ← mul_assoc] at e
  rw [Function.comp_apply, dq, dq, Real.dist_eq, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos ti]
  exact (div_le_iff₀ ti).mpr e

end OAI.NumberTheory.BSD.RADCOM.C05.Post.Analysis
