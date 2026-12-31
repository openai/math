module

public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Tropical.DiffRules.Diff

/-!
# The ribbon model and its stability
-/

open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField Set
open scoped FastCol DiffRules

section Definitions

/-!
## Three-kick line profile recurrence

This is a normalized version of eq. ROshear in Paper III.
We will use it both

* on the compactified ideal line (columns divided by √(1+u²),
  reparametrize to a closed interval; see Profile.lean),
* along a flow through the actual slope turns (Program.lean).

The latter will conform up to small errors (in fact it will
obey this very recurrence with slightly perturbed parameters).

-/

variable [Scale]

/-- Plane coordinates. -/
abbrev Pt := 𝓡 × 𝓡

def inner2 (x y : Pt) := x.1 * y.1 + x.2 * y.2

def wedge (x y : Pt) := x.1 * y.2 - x.2 * y.1

def sqr (x : Pt) := inner2 x x

/-- Two columns of plane coordinates (scaled H, Y). -/
abbrev Duo := Pt × Pt

/-- Direction Z, invariant through the shear with slope parameter a. -/
def tangent (a : 𝓡) (z : Duo) := z.2 + a • z.1

/-- Observable for axial response; scale-free Re(H/Y). -/
def phi (z : Duo) := inner2 z.1 z.2 / sqr z.2

def jump (a μ : 𝓡) (z : Duo) : Duo :=
  let v := μ • tangent a z
  (z.1 + v, z.2 - a • v)

/-- Integration against j(u) du. For instance if we scaled both columns
by a nonzero h after pullback via k, we'd take j(u) = k'(u) h(u)²
(starting from j ≡ 1), for invariance of J under this change. -/
structure Beat where
  start : 𝓡
  j : 𝓡 → 𝓡

/-- The two normalized columns evolving through the resonance. -/
abbrev Ribbon := 𝓡 → Duo

def Beat.J (b : Beat) (w : Ribbon) (a t : 𝓡) :=
  intervalIntegral b.start t fun u => b.j u * (sqr (tangent a (w u)))⁻¹

/-- One shear of slope parameter a and strength c. -/
def Beat.kick (b : Beat) (w : Ribbon) (a c : 𝓡) : Ribbon :=
  fun t => jump a (c * b.J w a t) (w t)

/-- Three kicks: (0,c), (a,d), (0,e). -/
structure Line where
  beat : Beat
  seed : Ribbon
  a : 𝓡
  c : 𝓡
  d : 𝓡
  e : 𝓡

namespace Line
variable (m : Line)

def one := m.beat.kick m.seed 0 m.c
def two := m.beat.kick m.one m.a m.d
def out := m.beat.kick m.two 0 m.e

/-- Primitive for mixed response. -/
def step (t : 𝓡) :=
  intervalIntegral m.beat.start t fun u => m.beat.j u * (phi (m.out u) / sqr (m.out u).2)

end Line

@[simp] theorem tangent_zero (z : Duo) : tangent 0 z = z.2 := by simp [tangent]

theorem tangent_jump (a μ) (z : Duo) :
    tangent a (jump a μ z) = tangent a z := by simp only [jump, tangent, smul_add]; abel

@[simp] theorem jump_zero (a) (z : Duo) : jump a 0 z = z := by simp [jump]

theorem out_snd (m : Line) (t) : (m.out t).2 = (m.two t).2 := by
  simp only [Line.out, Beat.kick, jump, zero_smul, sub_zero]

theorem out_snd_quiet {m : Line} (h : m.d = 0) (t) : (m.out t).2 = (m.seed t).2 := by
  rw [out_snd, Line.two, h, Beat.kick, zero_mul, jump_zero, Line.one, Beat.kick, jump]
  simp

namespace Rates

scoped instance : IsUltrametricDist Pt := ModelVectorSpace.ultraDist
scoped instance : IsUltrametricDist Duo := ModelVectorSpace.ultraDist

@[scoped trop_rule]
theorem dot_norm (x y : Pt) : ‖inner2 x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold inner2; trop []

@[scoped trop_rule]
theorem wedge_norm (x y : Pt) : ‖wedge x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold wedge; trop []

@[scoped trop_rule]
theorem sqr_norm (x : Pt) : ‖sqr x‖ = ‖x‖ ^ 2 := by
  unfold sqr inner2
  rw [norm_add_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _), Prod.norm_def x]
  trop []

@[scoped trop_rule]
theorem dot_err (x y u v : Pt) :
    ‖inner2 x y - inner2 u v‖ ≤ max (‖x‖ * ‖y - v‖) (‖x - u‖ * ‖v‖) := by
  unfold inner2; trop []

@[scoped trop_rule]
theorem sqr_err (x y : Pt) :
    ‖sqr x - sqr y‖ ≤ max (‖x‖ * ‖x - y‖) (‖x - y‖ * ‖y‖) :=
  dot_err x x y y

end Rates

open scoped Rates

theorem dot_add_left (x y z : Pt) : inner2 (x + y) z = inner2 x z + inner2 y z := by
  simp only [inner2, Prod.fst_add, Prod.snd_add]; ring

theorem dot_smul_left (x y : Pt) (a : 𝓡) : inner2 (a • x) y = a * inner2 x y := by
  simp only [inner2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem sqr_pos {x : Pt} (h : x ≠ 0) : 0 < sqr x := by
  have h2 : 0 < ‖sqr x‖ := by trop [norm_pos_iff.mpr h]
  refine lt_of_le_of_ne ?_ (Ne.symm (norm_pos_iff.mp h2))
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem wedge_jump (a μ) (z : Duo) :
    wedge (jump a μ z).1 (jump a μ z).2 = wedge z.1 z.2 := by
  simp only [jump, wedge, tangent, Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
    Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
  ring

section
variable {x y : Duo} {a b : 𝓡}

theorem tangent_bound (hx : ‖x‖ ≤ 1) (ha : ‖a‖ ≤ 1) : ‖tangent a x‖ ≤ 1 := by
  unfold tangent; trop [hx, ha]

theorem jump_bound {μ} (hx : ‖x‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hm : ‖μ‖ ≤ 1) :
    ‖jump a μ x‖ ≤ 1 := by
  simp only [jump, tangent]
  trop [hx, ha, hm]

variable {δ : ℝ} (hδ : δ < 1)
include hδ

theorem tangent_close (hx : ‖x‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    (hxy : ‖y - x‖ ≤ δ) (hab : ‖b - a‖ ≤ δ) :
    ‖tangent b y - tangent a x‖ ≤ δ := by
  unfold tangent; trop [hx, ha, hxy, hab, hδ]

theorem jump_close {μ ν} (hx : ‖x‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hm : ‖μ‖ ≤ 1)
    (hxy : ‖y - x‖ ≤ δ) (hab : ‖b - a‖ ≤ δ) (hn : ‖ν - μ‖ ≤ δ) :
    ‖jump b ν y - jump a μ x‖ ≤ δ := by
  simp only [jump]
  trop [hx, ha, hm, hxy, hab, hn, hδ, tangent_bound hx ha, tangent_close hδ hx ha hxy hab]

theorem phi_close (hx : ‖x‖ ≤ 1) (h2 : ‖x.2‖ = 1) (hxy : ‖y - x‖ ≤ δ) :
    ‖phi y - phi x‖ ≤ δ := by
  unfold phi; trop [hx, h2, hxy, hδ]

omit hδ in
theorem phi_bound (hx : ‖x‖ ≤ 1) (h2 : ‖x.2‖ = 1) :
    ‖phi x‖ ≤ 1 := by unfold phi; trop [hx, h2]

end

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
  {x y : X → Pt} {w : X → Duo} {a μ : X → 𝓡}

theorem ni_inner2 (hx : NearlyInternalOn x U) (hy : NearlyInternalOn y U) :
    NearlyInternalOn (fun t => inner2 (x t) (y t)) U :=
  (hx.fst.mul hy.fst).add (hx.snd.mul hy.snd)

theorem ni_sqr (hx : NearlyInternalOn x U) :
    NearlyInternalOn (fun t => sqr (x t)) U := ni_inner2 hx hx

theorem ni_tangent (ha : NearlyInternalOn a U) (hw : NearlyInternalOn w U) :
    NearlyInternalOn (fun t => tangent (a t) (w t)) U :=
  hw.snd.add (ha.smul hw.fst)

theorem ni_phi (hw : NearlyInternalOn w U) (hne : ∀ t ∈ U, (w t).2 ≠ 0) :
    NearlyInternalOn (fun t => phi (w t)) U :=
  (ni_inner2 hw.fst hw.snd).div (ni_sqr hw.snd) (fun t ht => (sqr_pos (hne t ht)).ne')

theorem ni_jump (ha : NearlyInternalOn a U) (hm : NearlyInternalOn μ U) (hw : NearlyInternalOn w U) :
    NearlyInternalOn (fun t => jump (a t) (μ t) (w t)) U :=
  let v := hm.smul (ni_tangent ha hw)
  (hw.fst.add v).prod (hw.snd.sub (ha.smul v))

end

end Definitions

section Shadowing

/-!
## Ribbon shadowing

Suppose each jump of an ideal line occurs with stable denominator
throughout the compact interval. A line can have slightly different
parameters and a different seed and initial time. Upon reparametrizing
the beat, we compare the two recurrences kick by kick. No loss: a sup
bound propagates also to the two useful observables phi and step.

-/

variable [Scale]

open scoped Rates

variable {U : Set 𝓡} {t u : 𝓡}

structure Beat.Good (b : Beat) (U : Set 𝓡) : Prop where
  ord : U.OrdConnected
  start : b.start ∈ U
  ni : NearlyInternalOn b.j U
  nonneg : ∀ t ∈ U, 0 ≤ b.j t
  bound {x y} : x ∈ U → y ∈ U → ‖intervalIntegral x y b.j‖ ≤ 1

namespace Beat.Good
variable {b : Beat} (h : b.Good U)
include h

theorem norm {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f U)
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ t ∈ U, ‖f t‖ ≤ δ * ‖b.j t‖)
    (ht : t ∈ U) (hu : u ∈ U) :
    ‖intervalIntegral t u f‖ ≤ δ * ‖intervalIntegral t u b.j‖ :=
  let sub := h.ord.uIcc_subset ht hu
  norm_intervalIntegral_le_norm_intervalIntegral (hf.mono sub)
    (h.ni.mono sub) (fun _ hx => h.nonneg _ (sub hx))
    hδ (fun _ hx => hb _ (sub hx))

end Beat.Good

/-- Denominator condition. -/
def Taut (U : Set 𝓡) (w : Ribbon) (a : 𝓡) : Prop :=
  ∀ t ∈ U, ‖tangent a (w t)‖ = 1

structure Calm (U : Set 𝓡) (w : Ribbon) : Prop where
  ni : NearlyInternalOn w U
  bound : ∀ t ∈ U, ‖w t‖ ≤ 1

theorem Taut.invSq {w : Ribbon} {a} (h : Taut U w a)
    (hw : NearlyInternalOn w U) :
    NearlyInternalOn (fun t => (sqr (tangent a (w t)))⁻¹) U :=
  (ni_sqr (ni_tangent (.const a) hw)).inv
    (fun t ht => norm_pos_iff.mp (by trop [h t ht]))

namespace Calm
variable {b : Beat} {w : Ribbon} (h : Calm U w) (hb : b.Good U)
  {a : 𝓡} (ha : Taut U w a)
include h hb ha

theorem ni_J : NearlyInternalOn (b.J w a) U :=
  (hb.ni.mul (ha.invSq h.ni)).intervalIntegral_right hb.ord hb.start

theorem J_early (ht : t ∈ U) :
    ‖b.J w a t‖ ≤ ‖intervalIntegral b.start t b.j‖ := by
  rw [← one_mul ‖intervalIntegral b.start t b.j‖]
  exact hb.norm (hb.ni.mul (ha.invSq h.ni)) zero_le_one
    (fun x hx => by trop [ha x hx]) hb.start ht

theorem J (ht : t ∈ U) : ‖b.J w a t‖ ≤ 1 :=
  (h.J_early hb ha ht).trans (hb.bound hb.start ht)

theorem kick (ha' : ‖a‖ ≤ 1) {c} (hc : ‖c‖ ≤ 1) :
    Calm U (b.kick w a c) where
  ni := ni_jump (.const _) ((NearlyInternalOn.const _).mul (h.ni_J hb ha)) h.ni
  bound _ ht := jump_bound (h.bound _ ht) ha' (by trop [hc, h.J hb ha ht])

theorem kick_fst {c} (hc : ‖c‖ ≤ 1) (ht : t ∈ U) :
    ‖(b.kick w a c t).1‖ ≤ max ‖(w t).1‖ ‖intervalIntegral b.start t b.j‖ := by
  simp only [Beat.kick, jump]
  trop [hc, ha t ht, h.J_early hb ha ht]

end Calm

/-- Hypotheses for stable propagation of errors along a line. -/
structure Line.Good (m : Line) (U : Set 𝓡) : Prop where
  beat : m.beat.Good U
  seed : Calm U m.seed
  a : ‖m.a‖ ≤ 1
  c : ‖m.c‖ ≤ 1
  d : ‖m.d‖ ≤ 1
  e : ‖m.e‖ ≤ 1
  first : Taut U m.seed 0
  second : Taut U m.one m.a
  third : Taut U m.two 0

namespace Line.Good
variable {m : Line} (h : m.Good U)
include h

theorem one : Calm U m.one :=
  h.seed.kick h.beat h.first (by simp) h.c

theorem two : Calm U m.two :=
  h.one.kick h.beat h.second h.a h.d

theorem out : Calm U m.out :=
  h.two.kick h.beat h.third (by simp) h.e

theorem snd (ht : t ∈ U) : ‖(m.out t).2‖ = 1 := by
  rw [out_snd, ← tangent_zero]
  exact h.third t ht

theorem phi_bound (ht : t ∈ U) : ‖phi (m.out t)‖ ≤ 1 :=
  Pulse.phi_bound (h.out.bound _ ht) (h.snd ht)

theorem phi_early (ht : t ∈ U) :
    ‖phi (m.out t)‖ ≤ max ‖(m.seed t).1‖ ‖intervalIntegral m.beat.start t m.beat.j‖ := by
  have u : ‖(m.out t).1‖ ≤ max ‖(m.two t).1‖ ‖intervalIntegral m.beat.start t m.beat.j‖ :=
    h.two.kick_fst h.beat h.third h.e ht
  have v : ‖(m.two t).1‖ ≤ max ‖(m.one t).1‖ ‖intervalIntegral m.beat.start t m.beat.j‖ :=
    h.one.kick_fst h.beat h.second h.d ht
  have w : ‖(m.one t).1‖ ≤ max ‖(m.seed t).1‖ ‖intervalIntegral m.beat.start t m.beat.j‖ :=
    h.seed.kick_fst h.beat h.first h.c ht
  unfold phi
  trop [u, v, w, h.snd ht]

theorem ni_phi : NearlyInternalOn (fun t => phi (m.out t)) U :=
  Pulse.ni_phi h.out.ni (fun _ ht => norm_pos_iff.mp (by trop [h.snd ht]))

theorem ni_dose : NearlyInternalOn (fun t => phi (m.out t) / sqr (m.out t).2) U :=
  h.ni_phi.div (ni_sqr h.out.ni.snd) (fun _ ht => norm_pos_iff.mp (by trop [h.snd ht]))

theorem step_diff (ht : t ∈ U) (hu : u ∈ U) :
    ‖m.step u - m.step t‖ ≤ ‖intervalIntegral t u m.beat.j‖ := by
  have n := h.beat.ni.mul h.ni_dose
  rw [step, step, ← intervalIntegral_add_adjacent (n.mono (h.beat.ord.uIcc_subset h.beat.start ht))
    (n.mono (h.beat.ord.uIcc_subset ht hu)),
      add_sub_cancel_left, ← one_mul ‖intervalIntegral t u m.beat.j‖]
  exact h.beat.norm n zero_le_one (fun _ hx => by trop [h.phi_bound hx, h.snd hx]) ht hu

end Line.Good

/-- Actual beat b compared to the ideal beat a. Ideal data
are on U and actual data on V. -/
structure Transport (a b : Beat) (U V : Set 𝓡) (k : 𝓡 → 𝓡) (δ : ℝ) : Prop where
  good : a.Good U
  ord : V.OrdConnected
  start : b.start ∈ V
  ni_j : NearlyInternalOn b.j V
  nonneg : ∀ t ∈ V, 0 ≤ b.j t
  ni : NearlyInternalOn k V
  maps : MapsTo k V U
  stretch : ∃ d : 𝓡 → 𝓡, (∀ t ∈ V, HasDerivWithinAt k (d t) V t) ∧
    ∀ t ∈ V, b.j t = d t * a.j (k t)
  early : ‖intervalIntegral a.start (k b.start) a.j‖ ≤ δ
  tiny : δ < 1

variable {b b' : Beat} {V : Set 𝓡} {k : 𝓡 → 𝓡} {δ : ℝ}

namespace Transport
variable (h : Transport b b' U V k δ)
include h

theorem cost : 0 ≤ δ := (norm_nonneg _).trans h.early

theorem pull {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f U) (ht : t ∈ V) (hu : u ∈ V) :
    intervalIntegral t u (fun x => b'.j x * f (k x)) =
      intervalIntegral (k t) (k u) (fun x => b.j x * f x) := by
  obtain ⟨d, hd, e⟩ := h.stretch
  have sub := h.ord.uIcc_subset ht hu
  rw [← intervalIntegral_substitution h.good.ord (h.good.ni.mul hf) (h.ni.mono sub)
    (fun _ hx => h.maps (sub hx)) (fun x hx => (hd x (sub hx)).mono sub)]
  exact intervalIntegral_congr (fun x hx => by rw [e x (sub hx), _root_.mul_assoc, smul_eq_mul])

theorem pull_j (ht : t ∈ V) (hu : u ∈ V) :
    intervalIntegral t u b'.j = intervalIntegral (k t) (k u) b.j := by
  simpa using h.pull (NearlyInternalOn.const 1) ht hu

theorem beat : b'.Good V where
  ord := h.ord
  start := h.start
  ni := h.ni_j
  nonneg := h.nonneg
  bound ht hu := by
    rw [h.pull_j ht hu]
    exact h.good.bound (h.maps ht) (h.maps hu)

theorem tracks {f g} (hf : NearlyInternalOn f U) (hg : NearlyInternalOn g V)
    (hb : ∀ t ∈ U, ‖f t‖ ≤ 1) (he : ∀ t ∈ V, ‖g t - f (k t)‖ ≤ δ)
    (ht : t ∈ V) :
    ‖intervalIntegral b'.start t (fun x => b'.j x * g x) -
      intervalIntegral b.start (k t) (fun x => b.j x * f x)‖ ≤ δ := by
  have a := h.maps h.start
  have n := h.good.ni.mul hf
  have early : ‖intervalIntegral b.start (k b'.start) (fun x => b.j x * f x)‖ ≤ δ := by
    have e := h.good.norm n zero_le_one (fun x hx => by trop [hb x hx]) h.good.start a
    trop [e, h.early]
  have x := h.ni_j.mul hg
  have y := h.ni_j.mul (hf.comp h.ni h.maps)
  have sub := h.ord.uIcc_subset h.start ht
  rw [← intervalIntegral_add_adjacent (n.mono (h.good.ord.uIcc_subset h.good.start a))
      (n.mono (h.good.ord.uIcc_subset a (h.maps ht))), ← h.pull hf h.start ht,
    sub_add_eq_sub_sub_swap, ← intervalIntegral_sub (x.mono sub) (y.mono sub)]
  have e := h.beat.norm (x.sub y) h.cost
    (fun t ht => by rw [← mul_sub]; trop [he t ht]) h.start ht
  trop [early, e, h.cost, h.beat.bound h.start ht]

end Transport

/-- Incident or intermediate ribbons stay close (ideal x, actual y). -/
structure NextTo (U V : Set 𝓡) (k : 𝓡 → 𝓡) (δ : ℝ) (x y : Ribbon) : Prop where
  calm : Calm U x
  ni : NearlyInternalOn y V
  err : ∀ t ∈ V, ‖y t - x (k t)‖ ≤ δ

namespace NextTo
variable {x y : Ribbon} (h : NextTo U V k δ x y)
    (hk : Transport b b' U V k δ)
include h hk

theorem calm' : Calm V y :=
  ⟨h.ni, fun t ht => by trop [h.calm.bound _ (hk.maps ht), h.err t ht, hk.tiny]⟩

variable {a a' : 𝓡} (ht : Taut U x a) (ha : ‖a‖ ≤ 1) (ha' : ‖a' - a‖ ≤ δ)
include ht ha ha'

theorem taut : Taut V y a' := by
  intro t hv
  have s := hk.maps hv
  have e := tangent_close hk.tiny (h.calm.bound _ s) ha (h.err t hv) ha'
  trop [e, hk.tiny, ht _ s]

theorem J (t) (hv : t ∈ V) :
    ‖b'.J y a' t - b.J x a (k t)‖ ≤ δ := by
  apply hk.tracks (ht.invSq h.calm.ni) ((h.taut hk ht ha ha').invSq h.ni)
    (fun t hs => by trop [ht t hs]) _ hv
  intro t hv
  have s := hk.maps hv
  trop [hk.tiny, ht _ s, tangent_close hk.tiny (h.calm.bound _ s) ha (h.err t hv) ha']

theorem kick {c c'} (hc : ‖c‖ ≤ 1) (hc' : ‖c' - c‖ ≤ δ) :
    NextTo U V k δ (b.kick x a c) (b'.kick y a' c') where
  calm := h.calm.kick hk.good ht ha hc
  ni := ((h.calm' hk).kick hk.beat (h.taut hk ht ha ha')
    (by trop [ha, ha', hk.tiny]) (by trop [hc, hc', hk.tiny])).ni
  err t hv := by
    have u := h.calm.J hk.good ht (hk.maps hv)
    apply jump_close hk.tiny (h.calm.bound _ (hk.maps hv)) ha (by trop [hc, u]) (h.err t hv) ha'
    trop [hc, hc', hk.tiny, h.J hk ht ha ha' t hv, u]

end NextTo

/-- Comparison data. If this holds, the phi of n tracks that of m (via k)
to accuracy δ; likewise the step. See `Shadow.tracks` and `Shadow.step`. -/
structure Shadow (m n : Line) (U V : Set 𝓡) (k : 𝓡 → 𝓡) (δ : ℝ) : Prop where
  line : m.Good U
  map : Transport m.beat n.beat U V k δ
  seed : NearlyInternalOn n.seed V
  err : ∀ t ∈ V, ‖n.seed t - m.seed (k t)‖ ≤ δ
  a : ‖n.a - m.a‖ ≤ δ
  c : ‖n.c - m.c‖ ≤ δ
  d : ‖n.d - m.d‖ ≤ δ
  e : ‖n.e - m.e‖ ≤ δ

namespace Shadow
variable {m n : Line} (h : Shadow m n U V k δ)
include h

theorem zero : NextTo U V k δ m.seed n.seed :=
  ⟨h.line.seed, h.seed, h.err⟩

private theorem identity : ‖(0 : 𝓡) - 0‖ ≤ δ := by simpa using h.map.cost

theorem one : NextTo U V k δ m.one n.one :=
  h.zero.kick h.map h.line.first (by simp) h.identity h.line.c h.c

theorem two : NextTo U V k δ m.two n.two :=
  h.one.kick h.map h.line.second h.line.a h.a h.line.d h.d

theorem out : NextTo U V k δ m.out n.out :=
  h.two.kick h.map h.line.third (by simp) h.identity h.line.e h.e

theorem good : n.Good V where
  beat := h.map.beat
  seed := h.zero.calm' h.map
  a := by trop [h.line.a, h.a, h.map.tiny]
  c := by trop [h.line.c, h.c, h.map.tiny]
  d := by trop [h.line.d, h.d, h.map.tiny]
  e := by trop [h.line.e, h.e, h.map.tiny]
  first := h.zero.taut h.map h.line.first (by simp) h.identity
  second := h.one.taut h.map h.line.second h.line.a h.a
  third := h.two.taut h.map h.line.third (by simp) h.identity

theorem tracks (ht : t ∈ V) :
    ‖phi (n.out t) - phi (m.out (k t))‖ ≤ δ :=
  let e := h.map.maps ht
  phi_close h.map.tiny (h.line.out.bound _ e) (h.line.snd e) (h.out.err t ht)

theorem step (ht : t ∈ V) :
    ‖n.step t - m.step (k t)‖ ≤ δ := by
  apply h.map.tracks h.line.ni_dose h.good.ni_dose
    (fun _ hs => by trop [h.line.phi_bound hs, h.line.snd hs]) _ ht
  intro t ht
  have e := h.map.maps ht
  trop [h.tracks ht, h.good.snd ht, h.line.phi_bound e, h.line.snd e, h.out.err t ht]

end Shadow

end Shadowing

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
