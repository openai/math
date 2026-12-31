module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A calculus of moment estimates

A family, or array, is a function on a
discrete set `Ω`. A `Palette` has

* a fixed moment test, a signed average functional on arrays;
* a set of primitive arrays such that all pair products pass
  the moment test;
* a budget (`Ultra`).

This gives a hierarchy of estimates, or hues. Besides a bound, the
array is

* tiny: infinitesimal
* steady: constant up to infinitesimals
* linear: "generated linearly" by primitives
* weak: passes the moment test
* rough: no constraint.

This is normalized by a weight; the bound allows budget factors;
infinitesimal means infinitesimal at the same budget; passing means
giving an infinitesimal result.

`Color` packages this and supports calculus operations. To get the
right meaning of "generated linearly", we use duality against
`Tap`, an arbitrary finitely supported functional in budget. We
define all hues this way. In particular we get `linear * linear →
weak`. We give closure under integration and differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Ultra Filter MeasureTheory
open scoped Topology FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Ω := Bool × ℕ

/-- Tap an array at finitely many locations with coefficients. -/
structure Tap where
  idx : Finset Ω
  loc : Ω → Ω
  coeff : Ω → ℝ

namespace Tap

variable (t : Tap)

def act (f : Ω → E) : E :=
  ∑ i ∈ t.idx, t.coeff i • f (t.loc i)

def mass : ℝ :=
  ∑ i ∈ t.idx, |t.coeff i|

lemma norm_act_le (f : Ω → E) (a : ℝ) (h : ∀ i, ‖f i‖ ≤ a) :
    ‖t.act f‖ ≤ t.mass * a := by
  unfold act mass
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma act_add (f g : Ω → E) :
    t.act (fun i => f i + g i) = t.act f + t.act g := by
  simp only [act, smul_add, Finset.sum_add_distrib]

lemma act_map (C : E →L[ℝ] F) (f : Ω → E) :
    t.act (fun i => C (f i)) = C (t.act f) := by
  simp only [act, map_sum, map_smul]

lemma act_const (x : E) :
    t.act (fun _ => x) = t.act (fun _ => (1 : ℝ)) • x := by
  simp only [act, smul_eq_mul, mul_one, Finset.sum_smul]

def point (i : Ω) : Tap := ⟨{i}, id, fun _ => 1⟩

lemma point_act (i : Ω) (f : Ω → E) : (point i).act f = f i := by
  simp [act, point]

lemma point_mass (i : Ω) : (point i).mass = 1 := by
  simp [mass, point]

def diff (i j : Ω) : Tap where
  idx := {(true, 0), (false, 0)}
  loc k := if k.1 then i else j
  coeff k := if k.1 then 1 else -1

lemma diff_act (i j : Ω) (f : Ω → E) :
    (diff i j).act f = f i - f j := by
  simp [act, diff, sub_eq_add_neg]

lemma diff_mass (i j : Ω) : (diff i j).mass = 2 := by
  norm_num [mass, diff]

/-- Tap against an array multiplier. -/
def modulate (y : Ω → ℝ) : Tap :=
  ⟨t.idx, t.loc, fun i => t.coeff i * y (t.loc i)⟩

lemma modulate_act (y : Ω → ℝ) (f : Ω → E) :
    (t.modulate y).act f = t.act (fun i => y i • f i) := by
  simp only [act, modulate, mul_smul]

lemma modulate_mass (y : Ω → ℝ) (a : ℝ) (h : ∀ i, ‖y i‖ ≤ a) :
    (t.modulate y).mass ≤ t.mass * a := by
  simp only [mass, modulate, abs_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma mass_nonneg : 0 ≤ t.mass :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

end Tap

/-! ## Two tools for uniform bounds -/

section
variable {ι : Type} [Nonempty ι] {B : Budget} {a : Hy ℝ}

lemma ceiling (p : Hy (ι → Prop)) (f : Hy (ι → ℝ))
    (h : ∀ x : Hy ι, Ev (p x) → f x ≲[B] a) :
    ∃ C : Hy ℝ, C ≲[B] a ∧ Ev (0 ≤ C) ∧ Ev (∀ x, p x → f x ≤ C) := by
  obtain ⟨c, hc, hp, he⟩ := B.uniform p f (fun _ => a) h
  exact ⟨c * |a|, by ugrow [hc], hp.mono (fun h => mul_nonneg h.le (abs_nonneg _)),
    he.mono fun h x hx => (le_abs_self _).trans (h x hx)⟩

lemma ceiling_little (p : Hy (ι → Prop)) (f : Hy (ι → ℝ))
    (h : ∀ x : Hy ι, Ev (p x) → f x ≺₀[B] a) :
    ∃ C : Hy ℝ, C ≺₀[B] a ∧ Ev (0 ≤ C) ∧ Ev (∀ x, p x → f x ≤ C) := by
  obtain ⟨c, hc, hp, he⟩ := B.uniform_little p f (fun _ => a) h
  exact ⟨c * |a|, by ugrow [hc], hp.mono (fun h => mul_nonneg h.le (abs_nonneg _)),
    he.mono fun h x hx => (le_abs_self _).trans (h x hx)⟩

end

/-! ## Definition of color -/

structure Palette where
  B : Budget
  moment : Hy Tap
  mass : moment.mass ≲[B] 1
  prim : Hy ℝ → Hy (Ω → ℝ) → Prop
  one : prim 1 (fun _ => 1)
  bound : ∀ {a : Hy ℝ} {x : Hy (Ω → ℝ)}, prim a x →
    ∀ i : Hy Ω, ‖x i‖ ≲[B] a
  isotropic : ∀ {a b : Hy ℝ} {x y : Hy (Ω → ℝ)}, prim a x → prim b y →
    ‖moment.act (fun i => x i * y i)‖ ≺₀[B] (a * b)

inductive Hue where
  | tiny
  | steady
  | linear
  | weak
  | rough
deriving DecidableEq

open Hue

def Hue.rank : Hue → ℕ
  | tiny => 0
  | steady => 1
  | linear => 2
  | weak => 3
  | rough => 4

instance : Preorder Hue := .lift rank

instance (c d : Hue) : Decidable (c ≤ d) :=
  inferInstanceAs (Decidable (c.rank ≤ d.rank))

def Hue.product (c d : Hue) : Hue :=
  if c = steady then d else if d = steady then c
  else if c = tiny ∨ d = tiny then tiny
  else if c = linear ∧ d = linear then weak
  else rough

/-- Tests at a hue. We impose cumulative conditions to make
monotonicity definitional. -/
structure TestTap (P : Palette) (c : Hue) (w : Hy ℝ) (t : Hy Tap) : Prop where
  mass : t.mass ≲[P.B] w
  steady : Hue.steady ≤ c → ‖t.act (fun _ => (1 : ℝ))‖ ≺₀[P.B] w
  linear : Hue.linear ≤ c → ∀ {a : Hy ℝ} {x : Hy (Ω → ℝ)}, P.prim a x →
    ‖t.act x‖ ≺₀[P.B] (a * w)
  weak : Hue.weak ≤ c → @t = @P.moment ∧ @w = (fun [UIdx] => 1)
  rough : ¬ Hue.rough ≤ c

structure Color (P : Palette) (c : Hue) (a : Hy ℝ) (f : Hy (Ω → E)) : Prop where
  bound : ∀ i : Hy Ω, ‖f i‖ ≲[P.B] a
  test : ∀ {w : Hy ℝ} {t : Hy Tap}, TestTap P c w t →
    ‖t.act f‖ ≺₀[P.B] (a * w)

variable {P : Palette} {c d : Hue} {a b w : Hy ℝ} {t : Hy Tap}

lemma TestTap.mono (h : TestTap P c w t) (hd : d ≤ c) : TestTap P d w t where
  mass := h.mass
  steady h' := h.steady (h'.trans hd)
  linear h' := h.linear (h'.trans hd)
  weak h' := h.weak (h'.trans hd)
  rough h' := h.rough (h'.trans hd)

lemma TestTap.of_linear (hm : t.mass ≲[P.B] w)
    (h : ∀ {a : Hy ℝ} {x : Hy (Ω → ℝ)}, P.prim a x →
      ‖t.act x‖ ≺₀[P.B] (a * w)) :
    TestTap P Hue.linear w t where
  mass := hm
  steady _ := by simpa only [one_mul] using h P.one
  linear _ := h
  weak := by intro h; exact absurd h (by decide)
  rough := by decide

lemma moment_test (P : Palette) : TestTap P weak 1 P.moment := by
  have h {a : Hy ℝ} {x : Hy (Ω → ℝ)} (hx : P.prim a x) :
      ‖P.moment.act x‖ ≺₀[P.B] (a * 1) := by
    simpa only [mul_one] using P.isotropic hx P.one
  exact ⟨P.mass, fun _ => by simpa only [mul_one] using h P.one,
    fun _ => h, fun _ => ⟨rfl, rfl⟩, by decide⟩

/-! ## Elementary operations -/

lemma tiny_le (c : Hue) : tiny ≤ c := by cases c <;> decide
lemma le_rough (c : Hue) : c ≤ rough := by cases c <;> decide

namespace Color

variable {f g : Hy (Ω → E)}

lemma relax (h : Color P c a f) (hd : c ≤ d) : Color P d a f :=
  ⟨h.bound, fun ht => h.test (ht.mono hd)⟩

lemma mono (h : Color P c a f) (hb : a ≲[P.B] b) : Color P c b f where
  bound i := (h.bound i).trans hb
  test ht := by ugrow [h.test ht, hb]

lemma of_rough (h : ∀ i : Hy Ω, ‖f i‖ ≲[P.B] a) : Color P rough a f :=
  ⟨h, fun ht => (ht.rough le_rfl).elim⟩

lemma congr (h : Color P c a f) (e : ∀ i : Hy Ω, Ev (f i = g i)) : Color P c a g := by
  have he : Ev (f = g) := (ev_forall.mpr e).mono fun h => funext h
  constructor
  · intro i; vgrow [e i, h.bound i]
  · intro w t ht
    have he' : Ev (t.act f = t.act g) := he.mono fun h => congrArg _ h
    vgrow [he', h.test ht]

lemma add (hf : Color P c a f) (hg : Color P c a g) :
    Color P c a (fun i => f i + g i) where
  bound i := by vgrow [hf.bound i, hg.bound i]
  test ht := by
    simp only [Tap.act_add]
    vgrow [hf.test ht, hg.test ht]

lemma map_bound (C : Hy (E →L[ℝ] F)) (hf : Color P c a f)
    (hb : ‖C‖ * a ≲[P.B] b) :
    Color P c b (fun i => C (f i)) where
  bound i := by vgrow [hb, hf.bound i]
  test ht := by
    simp only [Tap.act_map]
    vgrow [hb, hf.test ht]

lemma map (C : E →L[ℝ] F) (hf : Color P c a f) :
    Color P c a (fun i => C (f i)) :=
  map_bound C hf (by ugrow [])

lemma neg (hf : Color P c a f) : Color P c a (fun i => -f i) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

lemma sub (hf : Color P c a f) (hg : Color P c a g) :
    Color P c a (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma little (h : Color P tiny a f) (i : Hy Ω) : ‖f i‖ ≺₀[P.B] a := by
  have ht : TestTap P tiny 1 (Tap.point i) :=
    ⟨by simp only [Tap.point_mass]; exact .refl _,
     fun h => absurd h (by decide), fun h => absurd h (by decide),
     fun h => absurd h (by decide), by decide⟩
  simpa only [Tap.point_act, mul_one] using h.test ht

lemma of_little (h : ∀ i : Hy Ω, ‖f i‖ ≺₀[P.B] a) : Color P c a f := by
  constructor
  · intro i
    ugrow [h i]
  · intro w t ht
    obtain ⟨C, hC, -, he⟩ := ceiling_little (fun _ => True) (fun i => ‖f i‖)
      fun i _ => h i
    have hle : Ev (‖t.act f‖ ≤ t.mass * C) :=
      he.mono fun he => t.norm_act_le _ _ fun i => he i .intro
    ugrow [hle, hC, ht.mass]

lemma of_small (h : ∀ i : Hy Ω, ‖f i‖ ≲[P.B] b) (hb : b ≺₀[P.B] a) :
    Color P c a f :=
  of_little fun i => by ugrow [h i, hb]

lemma zero : Color P c a (fun _ => (0 : E)) :=
  of_little fun _ => by simp only [norm_zero]; ugrow []

lemma const {x : Hy E} (hx : ‖x‖ ≲[P.B] a) :
    Color P steady a (fun _ => x) where
  bound _ := hx
  test := by
    intro w t ht
    have he : Ev (t.act (fun _ => x) = t.act (fun _ => (1 : ℝ)) • x) :=
      .of_forall (Tap.act_const ..)
    vgrow [he, hx, ht.steady le_rfl]

lemma near (hf : Color P c a f) (h : ∀ i : Hy Ω, ‖g i - f i‖ ≺₀[P.B] a) :
    Color P c a g := by
  simpa only [sub_add_cancel] using
    (of_little (f := fun i => g i - f i) h).add hf

lemma diff (h : Color P steady a f) (i j : Hy Ω) :
    ‖f i - f j‖ ≺₀[P.B] a := by
  have ht : TestTap P steady 1 (Tap.diff i j) :=
    ⟨by simp only [Tap.diff_mass]; ugrow [],
     fun _ => by simp only [Tap.diff_act, sub_self, norm_zero]; ugrow [],
     fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
  simpa only [Tap.diff_act, mul_one] using h.test ht

lemma of_steady (hb : ∀ i : Hy Ω, ‖f i‖ ≲[P.B] a)
    (hd : ∀ i j : Hy Ω, ‖f i - f j‖ ≺₀[P.B] a) :
    Color P steady a f :=
  (const (hb default)).near (fun i => hd i default)

lemma of_prim {x : Hy (Ω → ℝ)} (hx : P.prim a x) :
    Color P linear a x :=
  ⟨P.bound hx, fun ht => ht.linear le_rfl hx⟩

lemma moment (h : Color P weak a f) : ‖P.moment.act f‖ ≺₀[P.B] a := by
  simpa only [mul_one] using h.test (moment_test _)

lemma of_weak (hb : ∀ i : Hy Ω, ‖f i‖ ≲[P.B] a)
    (hm : ‖P.moment.act f‖ ≺₀[P.B] a) :
    Color P weak a f where
  bound := hb
  test := by
    intro w t ht
    have et : @t = @P.moment := (ht.weak le_rfl).1
    have ew : @w = (fun [UIdx] => 1) := (ht.weak le_rfl).2
    subst t w
    simpa only [mul_one]

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → Ω → E))
    (h : ∀ j ∈ s, Color P c a (f j)) :
    Color P c a (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h _ (Finset.mem_insert_of_mem hk)))

/-! ## Bilinear operations -/

private lemma modulate_test (x : Hy (Ω → ℝ))
    (hb : ∀ i : Hy Ω, ‖x i‖ ≲[P.B] a)
    (h : ∀ {b : Hy ℝ} {y : Hy (Ω → ℝ)}, P.prim b y →
      ‖P.moment.act (fun i => x i * y i)‖ ≺₀[P.B] (a * b)) :
    TestTap P linear a (P.moment.modulate x) := by
  apply TestTap.of_linear
  · obtain ⟨C, hC, -, he⟩ := ceiling (fun _ => True) (fun i => ‖x i‖)
      fun i _ => hb i
    have hle : Ev (0 ≤ (P.moment.modulate x).mass ∧
        (P.moment.modulate x).mass ≤ P.moment.mass * C) :=
      he.mono fun he => ⟨Tap.mass_nonneg _, Tap.modulate_mass _ _ _ fun i => he i .intro⟩
    ugrow [hle.left, hle.right, P.mass, hC]
  · intro b y hy
    simpa only [Tap.modulate_act, smul_eq_mul, mul_comm] using h hy

/-- Linear times linear is weak. Two passes: modulate by primitives
first, then modulate by arbitrary linear arrays. -/
lemma pair {x : Hy (Ω → ℝ)} (hx : Color P linear a x)
    (hf : Color P linear b f) :
    Color P weak (a * b) (fun i => x i • f i) := by
  apply of_weak
  · intro i
    vgrow [hx.bound i, hf.bound i]
  · have ht : TestTap P linear a (P.moment.modulate x) := by
      apply modulate_test _ hx.bound
      intro w y hy
      have h := hx.test (modulate_test _ (P.bound hy) (P.isotropic hy))
      simpa only [Tap.modulate_act, smul_eq_mul, mul_comm] using h
    simpa only [Tap.modulate_act, mul_comm] using hf.test ht

variable {r : Hy (Ω → F)}

lemma bilin_linear [FiniteDimensional ℝ E]
    (C : E →L[ℝ] F →L[ℝ] G)
    (hf : Color P linear a f) (hr : Color P linear b r) :
    Color P weak (a * b) (fun i => C (f i) (r i)) := by
  let e := Module.finBasis ℝ E
  let L j := (e.coord j).toContinuousLinearMap
  have iden (x : E) (y : F) :
      ∑ j, C (e j) ((L j x) • y) = C x y := by
    have hx : ∑ j, (L j x) • e j = x := e.sum_repr x
    have h := congrArg (C.flip y) hx
    simp only [map_sum, map_smul] at h
    simp only [map_smul]
    exact h
  have h : Color P weak (a * b) (fun i => ∑ j, C (e j) ((L j (f i)) • r i)) :=
    sum Finset.univ (fun j i => C (e j) ((L j (f i)) • r i))
      fun j _ => ((hf.map (L j)).pair hr).map (C (e j))
  simpa only [iden] using h

lemma bilin_steady (C : E →L[ℝ] F →L[ℝ] G)
    (hf : Color P steady a f) (hr : Color P c b r) :
    Color P c (a * b) (fun i => C (f i) (r i)) := by
  refine (hr.map_bound (C (f default)) ?_).near ?_
  · vgrow [hf.bound default]
  · intro i
    simp only [← sub_apply, ← map_sub]
    vgrow [hf.diff i default, hr.bound i]

lemma bilin_tiny (C : E →L[ℝ] F →L[ℝ] G)
    (hf : Color P tiny a f) (hr : Color P c b r) :
    Color P tiny (a * b) (fun i => C (f i) (r i)) :=
  of_little fun i => by vgrow [hf.little i, hr.bound i]

lemma bilin [FiniteDimensional ℝ E] (C : E →L[ℝ] F →L[ℝ] G)
    (hf : Color P c a f) (hr : Color P d b r) :
    Color P (c.product d) (a * b) (fun i => C (f i) (r i)) := by
  unfold Hue.product
  split
  · subst c
    exact hf.bilin_steady C hr
  split
  · subst d
    exact (hr.bilin_steady C.flip hf).mono (by ugrow [])
  split
  · next h =>
      rcases h with rfl | rfl
      · exact hf.bilin_tiny C hr
      · exact (hr.bilin_tiny C.flip hf).mono (by ugrow [])
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact hf.bilin_linear C hr
  · exact of_rough fun i => by vgrow [hf.bound i, hr.bound i]

lemma smul {x : Hy (Ω → ℝ)} (hx : Color P c a x) (hf : Color P d b f) :
    Color P (c.product d) (a * b) (fun i => x i • f i) :=
  hx.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

end Color

/-! ## Integration -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {s : Set X}

lemma Tap.act_integral (t : Tap) (f : Ω → X → E) (h : ∀ i, Integrable (f i) μ) :
    t.act (fun i => ∫ x, f i x ∂μ) =
    ∫ x, t.act (fun i => f i x) ∂μ := by
  unfold Tap.act
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · intro i _
    exact (h (t.loc i)).smul (t.coeff i)

variable [Nonempty X] {B : Budget}

lemma integral_bound (hs : μ s < ⊤) (f : Hy (X → E))
    (h : ∀ x : Hy X, Ev (x ∈ s) → ‖f x‖ ≲[B] a) :
    ‖∫ x in s, f x ∂μ‖ ≲[B] a := by
  obtain ⟨C, hC, -, he⟩ := ceiling (· ∈ s) (fun x => ‖f x‖) h
  have hle : Ev (‖∫ x in s, f x ∂μ‖ ≤ C * μ.real s) :=
    he.mono fun he => norm_setIntegral_le_of_norm_le_const hs he
  ugrow [hle, hC]

lemma integral_little (hs : μ s < ⊤) (f : Hy (X → E))
    (h : ∀ x : Hy X, Ev (x ∈ s) → ‖f x‖ ≺₀[B] a) :
    ‖∫ x in s, f x ∂μ‖ ≺₀[B] a := by
  obtain ⟨C, hC, -, he⟩ := ceiling_little (· ∈ s) (fun x => ‖f x‖) h
  have hle : Ev (‖∫ x in s, f x ∂μ‖ ≤ C * μ.real s) :=
    he.mono fun he => norm_setIntegral_le_of_norm_le_const hs he
  ugrow [hle, hC]

lemma Color.integral (hs : μ s < ⊤) (f : Hy (Ω → X → E))
    (hi : ∀ i : Hy Ω, Ev (IntegrableOn (f i) s μ))
    (h : ∀ x : Hy X, Ev (x ∈ s) → Color P c a (fun i => f i x)) :
    Color P c a (fun i => ∫ x in s, f i x ∂μ) where
  bound i := integral_bound hs (f i) fun x hx => (h x hx).bound i
  test := by
    intro w t ht
    have he : Ev (t.act (fun i => ∫ x in s, f i x ∂μ) =
        ∫ x in s, t.act (fun i => f i x) ∂μ) :=
      (ev_forall.mpr hi).mono fun hi => t.act_integral _ hi
    have h' := integral_little hs (fun x => t.act (fun i => f i x))
      fun x hx => (h x hx).test ht
    vgrow [he, h']

end

/-! ## Interpolation

We use the familiar observation that a function small in value with
two bounded derivatives has small derivative.
-/

open Metric

section
variable {f : E → F} {x y : E} {r M U : ℝ}

lemma quadratic
    (hf : ∀ z ∈ closedBall x r, ContDiffAt ℝ (2 : ℕ) f z ∧ jnorm 2 f z ≤ M)
    (hy : y ∈ closedBall x r) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * r * ‖y - x‖ := by
  have hx := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hy))
    (x := x)
  have hM : 0 ≤ M := (jnorm_nonneg ..).trans (hf x hx).2
  have hc := convex_closedBall x r
  refine hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z hz).1.differentiableAt (by decide)) ?_ hx hy
  intro z hz
  have hd (w : E) (hw : w ∈ closedBall x r) :
      DifferentiableAt ℝ (fderiv ℝ f) w :=
    ((hf w hw).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hb (w : E) (hw : w ∈ closedBall x r) :
      ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ M :=
    ((norm_le_jnorm 0 _ _).trans (jnorm_fderiv_le.trans jnorm_fderiv_le)).trans (hf w hw).2
  have hzx : ‖z - x‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
  exact (hc.norm_image_sub_le_of_norm_fderiv_le hd hb hx hz).trans
    (mul_le_mul_of_nonneg_left hzx hM)

lemma interpolate (hr : 0 < r)
    (hf : ∀ z ∈ closedBall x r, ContDiffAt ℝ (2 : ℕ) f z ∧ jnorm 2 f z ≤ M)
    (hu : ∀ z ∈ closedBall x r, ‖f z‖ ≤ U) :
    ‖fderiv ℝ f x‖ ≤ (U + U + M * r * r) / r := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hM : 0 ≤ M := (jnorm_nonneg ..).trans (hf x hx).2
  have hU : 0 ≤ U := (norm_nonneg ..).trans (hu x hx)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  let y := x + r • v
  have eq : y - x = r • v := add_sub_cancel_left _ _
  have en : ‖y - x‖ = r := by
    rw [eq, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hy : y ∈ closedBall x r := by rw [mem_closedBall, dist_eq_norm]; exact en.le
  have h := quadratic hf hy
  rw [en, eq, map_smul] at h
  apply (le_div_iff₀' hr).mpr
  calc
    r * _ = ‖r • fderiv ℝ f x v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ ‖f y - f x‖ + ‖f y - f x - r • fderiv ℝ f x v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (f y - f x) (f y - f x - r • fderiv ℝ f x v)
    _ ≤ _ := add_le_add ((norm_sub_le ..).trans (add_le_add (hu y hy) (hu x hx))) h

end

lemma interpolation {B : Budget} {f : Hy (E → F)} {x : Hy E}
    (hf : ∀ y : Hy E, Ev (y ∈ closedBall x 1) → JetAt B 2 a f y)
    (hu : ∀ y : Hy E, Ev (y ∈ closedBall x 1) → ‖f y‖ ≺₀[B] a) :
    ‖fderiv ℝ f x‖ ≺₀[B] a := by
  obtain ⟨C, hC, -, hf'⟩ := jetAt_uniform B (· ∈ closedBall x 1)
    (fun _ => 2) (fun _ => a) (fun _ => f) id hf
  obtain ⟨δ, hδ, hp, hu'⟩ := B.uniform_little (· ∈ closedBall x 1)
    (fun y => ‖f y‖) (fun _ => a) hu
  let r : Hy ℝ := Real.sqrt δ
  have hr : Ev (0 < r) := hp.mono fun h => Real.sqrt_pos.2 h
  have he : Ev (r * r = δ) := hp.mono fun h => Real.mul_self_sqrt h.le
  have h1 : Ev (r ≤ 1) := by ugrow [he, hδ]
  have h : Ev (‖fderiv ℝ f x‖ ≤
      (δ * |a| + δ * |a| + C * |a| * r * r) / r) := by
    filter_upwards [hf', hu', hr, h1] with i hf' hu' hr h1
    have sub : closedBall x r ⊆ closedBall x 1 := closedBall_subset_closedBall h1
    exact interpolate hr (fun y hy => hf' y (sub hy))
      fun y hy => (le_abs_self _).trans (hu' y (sub hy))
  ugrow [h, he, hδ, hC]

lemma Tap.regular (t : Tap) {f : Ω → E → F} {k : ℕ} {x : E} {M : ℝ}
    (h : ∀ i, ContDiffAt ℝ k (f i) x ∧ jnorm k (f i) x ≤ M) :
    ContDiffAt ℝ k (fun y => t.act (fun i => f i y)) x ∧
      jnorm k (fun y => t.act (fun i => f i y)) x ≤ t.mass * M := by
  have hd (i) (_ : i ∈ t.idx) :
      ContDiffAt ℝ k (fun y => t.coeff i • f (t.loc i) y) x :=
    contDiffAt_const.smul (h _).1
  refine ⟨ContDiffAt.sum hd, (jnorm_fun_sum hd).trans ?_⟩
  rw [mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [jnorm_fun_const_smul _ (h _).1, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _).2 (abs_nonneg _)

lemma Tap.act_fderiv (t : Tap) {f : Ω → E → F} {x : E}
    (h : ∀ i, DifferentiableAt ℝ (f i) x) :
    t.act (fun i => fderiv ℝ (f i) x) =
      fderiv ℝ (fun y => t.act (fun i => f i y)) x := by
  have hd (i) (_ : i ∈ t.idx) :
      HasFDerivAt (fun y => t.coeff i • f (t.loc i) y)
        (t.coeff i • fderiv ℝ (f (t.loc i)) x) x :=
    (h _).hasFDerivAt.const_smul _
  exact (HasFDerivAt.fun_sum hd).fderiv.symm

lemma tap_jet {B : Budget} {k : Hy ℕ} {f : Hy (Ω → E → F)} {x : Hy E}
    (ht : t.mass ≲[B] w) (h : ∀ i : Hy Ω, JetAt B k a (f i) x) :
    JetAt B k (a * w) (fun y => t.act (fun i => f i y)) x := by
  obtain ⟨C, hC, -, he⟩ := jetAt_uniform B (fun _ => True) (fun _ => k)
    (fun _ => a) f (fun _ => x) fun i _ => h i
  apply JetAt.of_bound (B := t.mass * (C * |a|)) (by ugrow [ht, hC])
  exact he.mono fun he => t.regular fun i => he i .intro

lemma Color.derivative (f : Hy (Ω → E → F)) (x : Hy E)
    (hj : ∀ y : Hy E, Ev (y ∈ closedBall x 1) → ∀ i : Hy Ω, JetAt P.B 2 a (f i) y)
    (hc : ∀ y : Hy E, Ev (y ∈ closedBall x 1) → Color P c a (fun i => f i y)) :
    Color P c a (fun i => fderiv ℝ (f i) x) := by
  have hx := hj x (.of_forall (mem_closedBall_self zero_le_one))
  constructor
  · exact fun i => ((hx i).fderiv (k := 1)).val
  · intro w t ht
    have hd : Ev (∀ i, ContDiffAt ℝ (2 : ℕ) (f i) x) := ev_forall.mpr fun i => (hx i).cd
    have he : Ev (t.act (fun i => fderiv ℝ (f i) x) =
        fderiv ℝ (fun y => t.act (fun i => f i y)) x) :=
      hd.mono fun h =>
        t.act_fderiv (fun i => (h i).differentiableAt (by decide))
    have h := interpolation (f := fun y => t.act (fun i => f i y)) (x := x)
      (fun y hy => tap_jet ht.mass (hj y hy))
      (fun y hy => (hc y hy).test ht)
    vgrow [he, h]

/-! ## Mean value and Taylor estimates -/

section
variable {B : Budget} {f : Hy (E → F)} {x y : Hy E}

lemma taylor_bound
    (h : ∀ z : Hy E, ‖z - x‖ ≲[B] ‖y - x‖ → JetAt B 2 a f z) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≲[B] (a * ‖y - x‖ ^ 2) := by
  obtain ⟨C, hC, -, he⟩ := jetAt_uniform B (fun z => ‖z - x‖ ≤ ‖y - x‖)
    (fun _ => 2) (fun _ => a) (fun _ => f) id
    fun z hz => h z (by ugrow [hz])
  have hle : Ev (‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * |a| * ‖y - x‖ * ‖y - x‖) := by
    filter_upwards [he] with i he
    exact quadratic (fun z hz => he z (by simpa only [mem_closedBall, dist_eq_norm] using hz))
      (by rw [mem_closedBall, dist_eq_norm])
  ugrow [hle, hC]

lemma mean_bound
    (h : ∀ z : Hy E, ‖z - x‖ ≲[B] ‖y - x‖ →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[B] a) :
    ‖f y - f x‖ ≲[B] (a * ‖y - x‖) := by
  have hd : Ev (∀ z, ‖z - x‖ ≤ ‖y - x‖ → DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z (by ugrow [hz])).1
  obtain ⟨C, hC, -, he⟩ := ceiling (fun z => ‖z - x‖ ≤ ‖y - x‖)
    (fun z => ‖fderiv ℝ f z‖) fun z hz => (h z (by ugrow [hz])).2
  have hle : Ev (‖f y - f x‖ ≤ C * ‖y - x‖) := by
    filter_upwards [hd, he] with i hd he
    have hz (z : E) (hz : z ∈ closedBall x ‖y - x‖) : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa only [mem_closedBall, dist_eq_norm] using hz
    exact (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z h => hd z (hz z h)) (fun z h => he z (hz z h))
      (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  ugrow [hle, hC]

lemma mean_jet
    (h : ∀ z : Hy E, ‖z - x‖ ≲[B] ‖y - x‖ → JetAt B 1 a f z) :
    ‖f y - f x‖ ≲[B] (a * ‖y - x‖) := by
  apply mean_bound
  intro z hz
  exact ⟨(h z hz).cd.mono fun h => h.differentiableAt (by decide),
    ((h z hz).fderiv (k := 0)).val⟩

omit [NormedSpace ℝ E]

lemma closedBall_bound (hx : ‖x‖ ≲[B] 1) (hy : Ev (y ∈ closedBall x 1)) :
    ‖y‖ ≲[B] 1 := by
  simp only [mem_closedBall, dist_eq_norm] at hy
  vgrow! [hx, hy]

lemma nhds_bound (p : Hy (E → Prop)) (h : ∀ y : Hy E, ‖y‖ ≲[B] 1 → Ev (p y))
    (hx : ‖x‖ ≲[B] 1) : Ev (∀ᶠ y in 𝓝 x, p y) := by
  have he : Ev (∀ y ∈ closedBall x 1, p y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => h y (closedBall_bound hx hy)
  exact he.mono fun he => mem_of_superset (closedBall_mem_nhds _ zero_lt_one) he

end

/-! ## Colored regularity

`Reg P n c a f` is an estimate on an array of functions.

* Parameter domain: at all points bounded at budget `P.B`.
* Jet through `n` bounded at weight `a`.
* Value estimated at hue `c` and weight `a`.

By interpolation, this controls derivatives at the same hue.
-/

structure Reg (P : Palette) (n : ℕ) (c : Hue) (a : Hy ℝ) (f : Hy (Ω → E → F)) : Prop where
  jet : ∀ {x : Hy E} (i : Hy Ω), ‖x‖ ≲[P.B] 1 → JetAt P.B n a (f i) x
  color : ∀ {x : Hy E}, ‖x‖ ≲[P.B] 1 → Color P c a (fun i => f i x)

variable {n m : ℕ}

namespace Reg

variable {f g : Hy (Ω → E → F)} {x y : Hy E}

lemma val (h : Reg P n c a f) (i : Hy Ω) (hx : ‖x‖ ≲[P.B] 1) :
    ‖f i x‖ ≲[P.B] a :=
  (h.jet i hx).val

lemma cd (h : Reg P n c a f) (i : Hy Ω) (hx : ‖x‖ ≲[P.B] 1) :
    Ev (ContDiffAt ℝ n (f i) x) :=
  (h.jet i hx).cd

lemma diff (h : Reg P n c a f) (i : Hy Ω) (hx : ‖x‖ ≲[P.B] 1) (hn : 1 ≤ n) :
    Ev (DifferentiableAt ℝ (f i) x) :=
  (h.cd i hx).mono fun h =>
    h.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn)

lemma cut (h : Reg P n c a f) (hm : m ≤ n) : Reg P m c a f where
  jet i hx := (h.jet i hx).of_le (.of_forall hm)
  color hx := h.color hx

lemma relax (h : Reg P n c a f) (hd : c ≤ d) : Reg P n d a f where
  jet := h.jet
  color hx := (h.color hx).relax hd

lemma mono (h : Reg P n c a f) (hb : a ≲[P.B] b) : Reg P n c b f where
  jet i hx := (h.jet i hx).mono hb
  color hx := (h.color hx).mono hb

lemma small (h : Reg P n c a f) (hb : a ≺₀[P.B] b) : Reg P n d b f where
  jet i hx := (h.jet i hx).mono (by ugrow [hb])
  color hx := .of_small (fun i => h.val i hx) hb

lemma congr (hf : Reg P n c a f)
    (he : ∀ (i : Hy Ω) (x : Hy E), ‖x‖ ≲[P.B] 1 → Ev (f i x = g i x)) :
    Reg P n c a g where
  jet i hx := (hf.jet i hx).congr
    ((nhds_bound (fun x => f i x = g i x) (he i) hx).mono fun h => EventuallyEq.symm h)
  color hx := (hf.color hx).congr (fun i => he i _ hx)

lemma of_rough (h : ∀ {x : Hy E} (i : Hy Ω), ‖x‖ ≲[P.B] 1 → JetAt P.B n a (f i) x) :
    Reg P n rough a f where
  jet := h
  color hx := .of_rough fun i => (h i hx).val

lemma recolor (h : Reg P n c a f)
    (hc : ∀ x : Hy E, ‖x‖ ≲[P.B] 1 → Color P d a (fun i => f i x)) :
    Reg P n d a f :=
  ⟨h.jet, fun hx => hc _ hx⟩

lemma of_color {r : Hy (Ω → F)} (h : Color P c a r) :
    Reg P n c a (fun i (_ : E) => r i) :=
  ⟨fun i _ => .const (h.bound i), fun _ => h⟩

lemma const {x : Hy F} (h : ‖x‖ ≲[P.B] a) :
    Reg P n steady a (fun _ (_ : E) => x) :=
  of_color (.const h)

lemma zero : Reg P n c a (fun _ (_ : E) => (0 : F)) :=
  of_color Color.zero

lemma fixed {f : Hy (E → F)}
    (h : ∀ x : Hy E, ‖x‖ ≲[P.B] 1 → JetAt P.B n a f x) :
    Reg P n steady a (fun _ => f) :=
  ⟨fun _ hx => h _ hx, fun hx => .const (h _ hx).val⟩

lemma add (hf : Reg P n c a f) (hg : Reg P n c a g) :
    Reg P n c a (fun i x => f i x + g i x) where
  jet i hx := (hf.jet i hx).add (hg.jet i hx)
  color hx := (hf.color hx).add (hg.color hx)

lemma neg (hf : Reg P n c a f) :
    Reg P n c a (fun i x => -f i x) where
  jet i hx := (hf.jet i hx).neg
  color hx := (hf.color hx).neg

lemma sub (hf : Reg P n c a f) (hg : Reg P n c a g) :
    Reg P n c a (fun i x => f i x - g i x) where
  jet i hx := (hf.jet i hx).sub (hg.jet i hx)
  color hx := (hf.color hx).sub (hg.color hx)

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → Ω → E → F))
    (h : ∀ j ∈ s, Reg P n c a (f j)) :
    Reg P n c a (fun i x => ∑ j ∈ s, f j i x) where
  jet i hx := .sum (f := fun j => f j i) (fun j hj => (h j hj).jet i hx)
  color {x} hx := .sum s (fun j i => f j i x) (fun j hj => (h j hj).color hx)

lemma map (C : F →L[ℝ] G) (hf : Reg P n c a f) :
    Reg P n c a (fun i x => C (f i x)) where
  jet i hx := (hf.jet i hx).map C
  color hx := (hf.color hx).map C

lemma map_bound (C : Hy (F →L[ℝ] G)) (hf : Reg P n c a f) (hb : ‖C‖ * a ≲[P.B] b) :
    Reg P n c b (fun i x => C (f i x)) where
  jet i hx := ((hf.jet i hx).clm_comp (L := C) (.refl _)).mono hb
  color hx := (hf.color hx).map_bound C hb

lemma fst {f : Hy (Ω → E → F × G)} (h : Reg P n c a f) :
    Reg P n c a (fun i x => (f i x).1) :=
  h.map (ContinuousLinearMap.fst ..)

lemma snd {f : Hy (Ω → E → F × G)} (h : Reg P n c a f) :
    Reg P n c a (fun i x => (f i x).2) :=
  h.map (ContinuousLinearMap.snd ..)

lemma prod {g : Hy (Ω → E → G)} (hf : Reg P n c a f) (hg : Reg P n c a g) :
    Reg P n c a (fun i x => (f i x, g i x)) := by
  refine ((hf.map (ContinuousLinearMap.inl ℝ F G)).add
    (hg.map (ContinuousLinearMap.inr ℝ F G))).congr ?_
  exact fun _ _ _ => .of_forall (Prod.ext (add_zero _) (zero_add _))

lemma self : Reg P n steady 1 (fun _ (x : E) => x) := by
  apply fixed (f := id)
  intro x hx
  exact JetAt.of_clm (L := ContinuousLinearMap.id ℝ E) (by ugrow []) hx

section

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma bilin [FiniteDimensional ℝ F] {g : Hy (Ω → E → G)}
    (C : F →L[ℝ] G →L[ℝ] H) (hf : Reg P n c a f) (hg : Reg P n d b g) :
    Reg P n (c.product d) (a * b) (fun i x => C (f i x) (g i x)) where
  jet i hx := (hf.jet i hx).bilinear C (hg.jet i hx) (.const _)
  color hx := (hf.color hx).bilin C (hg.color hx)

/-- Bilinear with a steady left factor. -/
lemma bilin_steady {g : Hy (Ω → E → G)}
    (C : F →L[ℝ] G →L[ℝ] H) (hf : Reg P n steady a f) (hg : Reg P n c b g) :
    Reg P n c (a * b) (fun i x => C (f i x) (g i x)) where
  jet i hx := (hf.jet i hx).bilinear C (hg.jet i hx) (.const _)
  color hx := (hf.color hx).bilin_steady C (hg.color hx)

lemma smul {g : Hy (Ω → E → ℝ)} (hg : Reg P n d b g) (hf : Reg P n c a f) :
    Reg P n (d.product c) (b * a) (fun i x => g i x • f i x) :=
  hg.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

lemma mul {f g : Hy (Ω → E → ℝ)} (hf : Reg P n c a f) (hg : Reg P n d b g) :
    Reg P n (c.product d) (a * b) (fun i x => f i x * g i x) :=
  hf.smul hg

lemma scale (hf : Reg P n c a f) (r : Hy ℝ) (hb : r * a ≲[P.B] b) :
    Reg P n c b (fun i x => r • f i x) :=
  ((const (x := r) (a := r) (by vgrow [])).smul hf).mono hb

lemma apply_const {f : Hy (Ω → E → F →L[ℝ] G)}
    (hf : Reg P n c a f) (v : F) :
    Reg P n c a (fun i x => f i x v) :=
  hf.map (ContinuousLinearMap.apply ℝ G v)

end

/-! ### Derivatives -/

lemma deriv_rough (h : Reg P (n + 1) c a f) :
    Reg P n rough a (fun i => fderiv ℝ (f i)) :=
  of_rough fun i hx => (h.jet i hx).fderiv

lemma deriv (h : Reg P (n + 1) c a f) (hn : 1 ≤ n) :
    Reg P n c a (fun i => fderiv ℝ (f i)) where
  jet i hx := (h.jet i hx).fderiv
  color {x} hx := .derivative f x
    (fun _ hy i => (h.cut (Nat.succ_le_succ hn)).jet i (closedBall_bound hx hy))
    (fun _ hy => h.color (closedBall_bound hx hy))

lemma derivative (h : Reg P m c a f) (hn : 1 ≤ n) (hle : n + 1 ≤ m) :
    Reg P n c a (fun i => fderiv ℝ (f i)) :=
  (h.cut hle).deriv hn

lemma of_hasFDerivAt {r : Hy (Ω → E → E →L[ℝ] F)}
    (hr : Reg P n d a r)
    (hc : ∀ x : Hy E, ‖x‖ ≲[P.B] 1 → Color P c a (fun i => f i x))
    (hd : ∀ (i : Hy Ω) (x : Hy E), ‖x‖ ≲[P.B] 1 → Ev (HasFDerivAt (f i) (r i x) x)) :
    Reg P (n + 1) c a f where
  jet i hx := (hr.jet i hx).of_hasFDerivAt ((hc _ hx).bound i)
    (nhds_bound (fun x => HasFDerivAt (f i) (r i x) x) (hd i) hx)
  color hx := hc _ hx

lemma tiny_jet (h : Reg P (n + 1) tiny a f) (i : Hy Ω) (hx : ‖x‖ ≲[P.B] 1) :
    jnorm n (f i) x ≺₀[P.B] a := by
  induction n generalizing F with
  | zero => simpa only [jnorm_zero] using (h.color hx).little i
  | succ n ih =>
    have he : Ev (jnorm (n + 1) (f i) x = ‖f i x‖ ∨
        jnorm (n + 1) (f i) x = jnorm n (fderiv ℝ (f i)) x) :=
      .of_forall (by intro; rw [jnorm_succ']; exact max_choice _ _)
    have hd := ih (f := fun i => fderiv ℝ (f i)) (h.deriv (Nat.succ_pos n))
    rcases ev_or.mp he with he | he
    · ugrow [he, (h.color hx).little i]
    · ugrow [he, hd]

lemma lip (h : Reg P n c a f) (hn : 1 ≤ n) (i : Hy Ω)
    (hx : ‖x‖ ≲[P.B] 1) (hy : ‖y‖ ≲[P.B] 1) :
    ‖f i y - f i x‖ ≲[P.B] (a * ‖y - x‖) :=
  mean_jet fun _ hz => (h.cut hn).jet i (by vgrow! [hx, hy, hz])

/-! ### Change of variables -/

lemma pre {g : Hy (G → E)} (hf : Reg P n c a f)
    (hg : Reg P n d 1 (fun _ => g)) :
    Reg P n c a (fun i x => f i (g x)) where
  jet i hx := (hg.jet i hx).comp_left (hf.jet i (hg.val i hx)) (.const _)
  color hx := hf.color (hg.val default hx)

lemma comp_rough {g : Hy (Ω → G → E)} (hf : Reg P n c a f)
    (hg : Reg P n d 1 g) :
    Reg P n rough a (fun i x => f i (g i x)) :=
  of_rough fun i hx =>
    (hg.jet i hx).comp_left (hf.jet i (hg.val i hx)) (.const _)

lemma comp {g : Hy (Ω → G → E)} (hf : Reg P n c a f)
    (hg : Reg P n steady 1 g) (hn : 1 ≤ n) :
    Reg P n c a (fun i x => f i (g i x)) := by
  apply (hf.comp_rough hg).recolor
  intro x hx
  apply (hf.color (hg.val default hx)).near
  intro i
  ugrow [hf.lip hn i (hg.val default hx) (hg.val i hx), (hg.color hx).diff i default]

lemma pre_map (C : G →L[ℝ] E) (hf : Reg P n c a f) :
    Reg P n c a (fun i x => f i (C x)) :=
  hf.pre (g := fun x => C x) (self.map C)

lemma fst_pre (hf : Reg P n c a f) :
    Reg P n c a (fun i (x : E × G) => f i x.1) :=
  hf.pre_map (ContinuousLinearMap.fst ℝ E G)

lemma snd_pre (hf : Reg P n c a f) :
    Reg P n c a (fun i (x : G × E) => f i x.2) :=
  hf.pre_map (ContinuousLinearMap.snd ℝ G E)

lemma fix_left {f : Hy (Ω → E × G → F)} (hf : Reg P n c a f)
    (hx : ‖x‖ ≲[P.B] 1) :
    Reg P n c a (fun i y => f i (x, y)) :=
  hf.pre (g := fun y => (x, y)) ((const hx).prod self)

lemma fix_right {f : Hy (Ω → G × E → F)} (hf : Reg P n c a f)
    (hx : ‖x‖ ≲[P.B] 1) :
    Reg P n c a (fun i y => f i (y, x)) :=
  hf.pre (g := fun y => (y, x)) (self.prod (const hx))

end Reg

/-! ### Integration -/

omit [NormedSpace ℝ G] in
lemma compact_bound {B : Budget} {K : Set G} (hK : IsCompact K) {x : Hy G}
    (hx : Ev (x ∈ K)) : ‖x‖ ≲[B] 1 := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hle : Ev (‖x‖ ≤ C) := hx.mono fun hx => hC _ hx
  ugrow [hle]

section

variable [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  {K : Set G}

lemma jet_integral_bound {k : ℕ} {x : E} {C : ℝ}
    (hK : IsCompact K) (f : E → G → F)
    (hc : ∀ y ∈ K, ContDiffAt ℝ k (fun z : E × G => f z.1 z.2) (x, y))
    (h : ∀ y ∈ K, jnorm k (fun z => f z y) x ≤ C) :
    ContDiffAt ℝ k (fun z => ∫ y in K, f z y ∂μ) x ∧
      jnorm k (fun z => ∫ y in K, f z y ∂μ) x ≤ C * μ.real K := by
  constructor
  · exact contDiffAt_setIntegral_compact hK hc (by simp)
  · apply jnorm_le_iff.mpr
    intro i hi
    rw [iteratedFDeriv_setIntegral_compact hK (fun y hy =>
      (hc y hy).of_le (by exact_mod_cast hi))]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      fun y hy => jnorm_le_iff.mp (h y hy) i hi

lemma integral_cd {k : Hy ℕ} (hK : IsCompact K) (f : Hy (E → G → F)) (x : Hy E)
    (hc : ∀ y : Hy G, Ev (y ∈ K) →
      Ev (ContDiffAt ℝ k (fun z : E × G => f z.1 z.2) (x, y))) :
    Ev (ContDiffAt ℝ k (fun z => ∫ y in K, f z y ∂μ) x) := by
  have he : Ev (∀ y ∈ K, ContDiffAt ℝ k (fun z : E × G => f z.1 z.2) (x, y)) :=
    ev_forall.mpr fun y => ev_imp.mpr (hc y)
  exact he.mono fun h => contDiffAt_setIntegral_compact hK h (by simp)

lemma jet_integral {B : Budget} {k : Hy ℕ} (hK : IsCompact K)
    (f : Hy (E → G → F)) (x : Hy E)
    (hc : ∀ y : Hy G, Ev (y ∈ K) →
      Ev (ContDiffAt ℝ k (fun z : E × G => f z.1 z.2) (x, y)))
    (h : ∀ y : Hy G, Ev (y ∈ K) → JetAt B k a (fun z => f z y) x) :
    JetAt B k a (fun z => ∫ y in K, f z y ∂μ) x := by
  have he : Ev (∀ y ∈ K, ContDiffAt ℝ k (fun z : E × G => f z.1 z.2) (x, y)) :=
    ev_forall.mpr fun y => ev_imp.mpr (hc y)
  obtain ⟨C, hC, -, hj⟩ := ceiling (· ∈ K) (fun y => jnorm k (fun z => f z y) x)
    fun y hy => (h y hy).bound
  apply JetAt.of_bound (B := C * μ.real K) (by ugrow [hC])
  filter_upwards [he, hj] with i hc hj using jet_integral_bound μ hK f hc hj

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
lemma integrable_ev (hK : IsCompact K) (f : Hy (G → F))
    (h : ∀ y : Hy G, Ev (y ∈ K) → Ev (ContinuousAt f y)) :
    Ev (IntegrableOn f K μ) := by
  have he : Ev (∀ y ∈ K, ContinuousAt f y) :=
    ev_forall.mpr fun y => ev_imp.mpr (h y)
  exact he.mono fun h => ContinuousOn.integrableOn_compact hK
    fun y hy => (h y hy).continuousWithinAt

lemma Reg.integral (hK : IsCompact K) (f : Hy (Ω → E → G → F))
    (hc : ∀ (i : Hy Ω) (x : Hy E), ‖x‖ ≲[P.B] 1 → ∀ y : Hy G, Ev (y ∈ K) →
      Ev (ContDiffAt ℝ n (fun z : E × G => f i z.1 z.2) (x, y)))
    (h : ∀ y : Hy G, Ev (y ∈ K) → Reg P n c a (fun i x => f i x y)) :
    Reg P n c a (fun i x => ∫ y in K, f i x y ∂μ) where
  jet i hx := jet_integral μ hK (f i) _ (hc i _ hx)
    fun y hy => (h y hy).jet i hx
  color {x} hx := .integral hK.measure_lt_top (fun i => f i x)
    (fun i => integrable_ev μ hK _ fun y hy =>
      (hc i x hx y hy).mono fun h =>
        h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    (fun y hy => (h y hy).color hx)

lemma Reg.integrate (hK : IsCompact K) {f : Hy (Ω → E × G → F)}
    (h : Reg P n c a f) :
    Reg P n c a (fun i x => ∫ y in K, f i (x, y) ∂μ) :=
  Reg.integral μ hK (fun i x y => f i (x, y))
    (fun i x hx y hy =>
      h.cd i (x := (x, y)) (by vgrow [hx, compact_bound (B := P.B) hK hy]))
    (fun _ hy => h.fix_right (compact_bound hK hy))

end

/-! ## Reconstruction from components -/

section
variable {ι : Type} [Fintype ι]

lemma Reg.reconstruct (L : ι → F →L[ℝ] G) (R : ι → G →L[ℝ] F)
    (he : ∀ y : F, ∑ j, R j (L j y) = y) {f : Hy (Ω → E → F)}
    (h : ∀ j, Reg P n c a (fun i x => L j (f i x))) :
    Reg P n c a f :=
  (Reg.sum Finset.univ (fun j i x => R j (L j (f i x)))
    (fun j _ => (h j).map (R j))).congr
    (fun _ _ _ => .of_forall (he _))

lemma Color.reconstruct (L : ι → F →L[ℝ] G) (R : ι → G →L[ℝ] F)
    (he : ∀ y : F, ∑ j, R j (L j y) = y) {f : Hy (Ω → F)}
    (h : ∀ j, Color P c a (fun i => L j (f i))) :
    Color P c a f :=
  (Color.sum Finset.univ (fun j i => R j (L j (f i)))
    (fun j _ => (h j).map (R j))).congr
    (fun _ => .of_forall (he _))

open ContinuousLinearMap

lemma Reg.pi {f : Hy (Ω → E → ι → F)}
    (h : ∀ j, Reg P n c a (fun i x => f i x j)) :
    Reg P n c a f := by
  classical
  exact .reconstruct proj (single ℝ (fun _ => F)) Finset.univ_sum_single h

lemma Reg.proj (j : ι) {f : Hy (Ω → E → ι → F)} (h : Reg P n c a f) :
    Reg P n c a (fun i x => f i x j) :=
  h.map (ContinuousLinearMap.proj j)

variable [FiniteDimensional ℝ F] (e : Module.Basis ι ℝ F)

def coordL (e : Module.Basis ι ℝ F) (j : ι) : F →L[ℝ] ℝ :=
  (e.coord j).toContinuousLinearMap

lemma sum_coordL (x : F) : ∑ j, coordL e j x • e j = x :=
  e.sum_repr x

def columnL (e : Module.Basis ι ℝ F) (j : ι) : G →L[ℝ] F →L[ℝ] G :=
  smulRightL ℝ F G (coordL e j)

lemma sum_columnL (A : F →L[ℝ] G) : ∑ j, columnL e j (A (e j)) = A := by
  ext x
  rw [sum_apply]
  have h := congrArg A (sum_coordL e x)
  simp only [map_sum, map_smul] at h
  exact h

lemma Reg.of_columns {f : Hy (Ω → E → F →L[ℝ] G)}
    (h : ∀ j, Reg P n c a (fun i x => f i x (e j))) :
    Reg P n c a f :=
  .reconstruct (fun j => apply ℝ G (e j)) (columnL e) (sum_columnL e) h

lemma Reg.of_apply {f : Hy (Ω → E → F →L[ℝ] G)}
    (h : ∀ v : F, Reg P n c a (fun i x => f i x v)) :
    Reg P n c a f :=
  .of_columns (Module.finBasis ℝ F) (fun _ => h _)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
