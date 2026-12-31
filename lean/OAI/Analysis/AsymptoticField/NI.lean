module

public import OAI.Analysis.AsymptoticField.Scalar
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Combinatorics.Fin.SmallCardinal
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.Convex.Topology

/-!
# Nearly-internal maps

We develop:

* basic precomposition rules including products/currying;
* discrete parameters and branching;
* continuity (uniform on suitable sets), uniform limits,
  continuous representatives;
* linear maps, including a cost-free induction principle;
* algebra rules and bilinear maps.

Throughout, `NearlyInternalOn f s` means that `f` acts on representatives of
elements of `s`, by a sequence of raw maps. The domain restriction
is useful: sometimes a map (e.g. a solution operator) only makes
sense on a certain set; no promises are then needed on junk values.

-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

attribute [fun_prop] NearlyInternalOn

section

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀]
variable [Model Z Z₀]

namespace NearlyInternalOn

variable {S : Set X} {T : Set Y} {f : X → Y}

theorem mono (hf : NearlyInternalOn f S) {s : Set X} (hs : s ⊆ S) : NearlyInternalOn f s := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨F, fun _ _ hx => hF (hs hx)⟩

theorem onSet (h : NearlyInternalOn f univ) {S} : NearlyInternalOn f S := h.mono (subset_univ _)

theorem congr (hf : NearlyInternalOn f S) {g : X → Y} (h : EqOn g f S) : NearlyInternalOn g S := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨F, fun _ _ hx e => ?_⟩
  rw [h hx]
  exact hF hx e

@[fun_prop] theorem const (c : Y) : NearlyInternalOn (fun _ => c) S :=
  ⟨fun i _ => reprSeq c i, fun _ _ _ _ => represents_reprSeq c⟩

@[fun_prop] theorem id : NearlyInternalOn (fun x => x) S :=
  ⟨fun _ x => x, fun _ _ _ h => h⟩

theorem comp {g : Y → Z} (hg : NearlyInternalOn g T) (hf : NearlyInternalOn f S) (hm : MapsTo f S T) :
    NearlyInternalOn (fun x => g (f x)) S := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun i x => G i (F i x), fun _ _ hx h => hG (hm hx) (hF hx h)⟩

attribute [fun_prop] comp

@[fun_prop] theorem after {g : Y → Z} (hg : NearlyInternalOn g univ) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => g (f x)) S :=
  hg.comp hf (mapsTo_univ ..)

@[fun_prop] theorem prod {g : X → Z} (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => (f x, g x)) S := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun i x => (F i x, G i x), fun _ _ hx h => (hF hx h).prod (hG hx h)⟩

@[fun_prop] theorem fst {f : X → Y × Z} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x).1) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => (F i x).1, fun _ _ hx h => (hF hx h).fst⟩

@[fun_prop] theorem snd {f : X → Y × Z} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x).2) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => (F i x).2, fun _ _ hx h => (hF hx h).snd⟩

section

variable {ι : Type} {A : ι → Type} {A₀ : ι → ℕ → Type} [∀ j, Model (A j) (A₀ j)]

@[fun_prop] theorem pi {f : X → ∀ j, A j}
    (hf : ∀ j, NearlyInternalOn (fun x => f x j) S) : NearlyInternalOn (fun x j => f x j) S := by
  choose F hF using hf
  exact ⟨fun i x j => F j i x, fun _ _ hx h j => hF j hx h⟩

theorem apply {f : X → ∀ j, A j} (hf : NearlyInternalOn f S) (j : ι) :
    NearlyInternalOn (fun x => f x j) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => F i x j, fun _ _ hx h => hF hx h j⟩

@[fun_prop] theorem eval (j : ι) {s : Set (∀ j, A j)} :
    NearlyInternalOn (fun x => x j) s := id.apply j
end

theorem vec2 {f g : X → Y} (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => ![f x, g x]) S :=
  pi (Combinatorics.Fin.cases_fin_two hf hg)

theorem vec3 {f g h : X → Y} (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S)
    (hh : NearlyInternalOn h S) : NearlyInternalOn (fun x => ![f x, g x, h x]) S :=
  pi (Combinatorics.Fin.cases_fin_three hf hg hh)

end NearlyInternalOn

namespace NearlyInternalOn

variable {s : Set X} {t : Set Y} {f : X × Y → Z}

theorem holdLeft (hf : NearlyInternalOn f (s ×ˢ t)) {x}
    (hx : x ∈ s) : NearlyInternalOn (fun y => f (x, y)) t :=
  hf.comp ((const x).prod id) (fun _ hy => ⟨hx, hy⟩)

theorem holdRight (hf : NearlyInternalOn f (s ×ˢ t)) {y}
    (hy : y ∈ t) : NearlyInternalOn (fun x => f (x, y)) s :=
  hf.comp (id.prod (const y)) (fun _ hx => ⟨hx, hy⟩)

theorem swapPair (hf : NearlyInternalOn f (s ×ˢ t)) :
    NearlyInternalOn (fun p => f (p.2, p.1)) (t ×ˢ s) :=
  hf.comp (id.snd.prod id.fst) (fun _ h => ⟨h.2, h.1⟩)

theorem liftLeft {g : X → Z} (hg : NearlyInternalOn g s) :
    NearlyInternalOn (fun p => g p.1) (s ×ˢ t) :=
  hg.comp id.fst (fun _ h => h.1)

theorem liftRight {g : Y → Z} (hg : NearlyInternalOn g t) :
    NearlyInternalOn (fun p => g p.2) (s ×ˢ t) :=
  hg.comp id.snd (fun _ h => h.2)

end NearlyInternalOn

namespace NearlyInternalOn

variable {S : Set X} {T : Set Y} {f : X × Y → Z}

variable {W : Type} {W₀ : ℕ → Type} [Model W W₀] {U : Set W}

theorem compLeft (hf : NearlyInternalOn f (S ×ˢ T)) {g : W → X}
    (hg : NearlyInternalOn g U) (hm : MapsTo g U S) :
    NearlyInternalOn (fun p => f (g p.1, p.2)) (U ×ˢ T) :=
  hf.comp (hg.liftLeft.prod id.snd) (fun _ h => ⟨hm h.1, h.2⟩)

theorem compRight (hf : NearlyInternalOn f (S ×ˢ T)) {g : W → Y}
    (hg : NearlyInternalOn g U) (hm : MapsTo g U T) :
    NearlyInternalOn (fun p => f (p.1, g p.2)) (S ×ˢ U) :=
  (hf.swapPair.compLeft hg hm).swapPair

end NearlyInternalOn

end

namespace NearlyInternalOn

variable {W X Y Z : Type} {W₀ X₀ Y₀ Z₀ : ℕ → Type}
  [Model W W₀] [Model X X₀] [Model Y Y₀] [Model Z Z₀]
  {r : Set W} {s : Set X} {t : Set Y}

theorem assocLeft {f : W × X × Y → Z} (hf : NearlyInternalOn f (r ×ˢ s ×ˢ t)) :
    NearlyInternalOn (fun p => f (p.1.1, p.1.2, p.2)) ((r ×ˢ s) ×ˢ t) :=
  hf.comp (id.fst.fst.prod (id.fst.snd.prod id.snd)) (fun _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩)

theorem assocRight {f : (W × X) × Y → Z} (hf : NearlyInternalOn f ((r ×ˢ s) ×ˢ t)) :
    NearlyInternalOn (fun p => f ((p.1, p.2.1), p.2.2)) (r ×ˢ s ×ˢ t) :=
  hf.comp ((id.fst.prod id.snd.fst).prod id.snd.snd) (fun _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)

end NearlyInternalOn

/-! ## Discrete parameters and branching

An NI predicate means its truth value can be tested internally. This is
precisely near-internality to `Prop`, equipped with the discrete model.

With germ-invariance of representatives in the codomain (`Model.Germ`,
in particular whenever we have `ModelVectorSpace` there), we can branch NI functions
on NI tests or, more generally, on discrete parameters.
-/

section

/-- The discrete model: `x : A` represented by sequences constant eventually.
Use for finite sets or the **standard** elements inside a discrete ultrapower. -/
@[implicit_reducible] def Model.discrete (A : Type) : Model A (fun _ => A) where
  rel x a := Ev i, x i = a
  sound' hx hy := by
    obtain ⟨i, h, g⟩ := (hx.and hy).exists
    exact h.symm.trans g
  exists' a := ⟨fun _ => a, Eventually.of_forall fun _ => rfl⟩

instance : Model Prop (fun _ => Prop) := .discrete _
instance : Model Bool (fun _ => Bool) := .discrete _
instance : Model Unit (fun _ => Unit) := .discrete _

@[simp] theorem represents_bool_iff {x : RepresentativeSequence Bool}
    {b : Bool} : Represents x b ↔ Ev i, x i = b := Iff.rfl

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

theorem represents_prop_iff {P : RepresentativeSequence Prop} {p : Prop} :
    Represents P p ↔ (p ↔ Holds P) := by
  conv_rhs => rw [← holds_const (a := p), ← holds_iff]
  exact Filter.eventually_congr (holds_of_all fun _ => eq_iff_iff.trans iff_comm)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]

/-- Stability under changing representatives on a null set. -/
def Model.Germ (X : Type) {X₀ : ℕ → Type} [Model X X₀] : Prop :=
  ∀ ⦃x y : ∀ i, X₀ i⦄ ⦃a : X⦄, Represents x a → (Ev i, x i = y i) → Represents y a

include X₀ in
theorem Model.Germ.mv [Scale] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] :
    Model.Germ X := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  exact fun _ _ _ => Represents.congr

theorem Model.Germ.discrete (A : Type) : letI := Model.discrete A; Model.Germ A :=
  fun x _ a hx h =>
    ((show (Ev i, x i = a) from hx).and h).mono fun _ he => he.2.symm.trans he.1

theorem Model.Germ.bool : Model.Germ Bool := .discrete _

theorem Model.Germ.prod (hx : Model.Germ X) (hy : Model.Germ Y) : Model.Germ (X × Y) :=
  fun _ _ _ h e => ⟨hx h.1 (e.mono fun _ => congrArg Prod.fst),
    hy h.2 (e.mono fun _ => congrArg Prod.snd)⟩

theorem NearlyInternalOn.discrete_cases (hg : Model.Germ Y) {A : Type} {d : X → A} {f : X → Y}
    (hd : letI := Model.discrete A; NearlyInternalOn d S)
    (hf : ∀ a, NearlyInternalOn f {x ∈ S | d x = a}) :
    NearlyInternalOn f S := by
  let := Model.discrete A
  obtain ⟨D, hD⟩ := hd
  choose F hF using hf
  refine ⟨fun i x => F (D i x) i x, fun x z hz hx => ?_⟩
  have he : Ev i, D i (x i) = d z := hD hz hx
  exact hg (hF (d z) ⟨hz, rfl⟩ hx) (he.mono fun i hi =>
    congrArg (fun a => F a i (x i)) hi.symm)

theorem NearlyInternalOn.bool_cases {p : X → Bool} {f : X → Y}
    (hp : NearlyInternalOn p S) (hg : Model.Germ Y)
    (hf : ∀ b, NearlyInternalOn f {x ∈ S | p x = b}) : NearlyInternalOn f S :=
  NearlyInternalOn.discrete_cases hg hp hf

theorem ni_discrete (hg : Model.Germ Y) {A : Type} (f : A → Y) :
    letI := Model.discrete A; NearlyInternal f := by
  let := Model.discrete A
  exact NearlyInternalOn.discrete_cases hg (d := id) NearlyInternalOn.id fun a =>
    (NearlyInternalOn.const (f a)).congr fun _ hx => congrArg f hx.2

theorem ni_discrete₂ (hg : Model.Germ Y) {A B : Type} (f : A → B → Y) :
    letI := Model.discrete A
    letI := Model.discrete B
    NearlyInternal (fun z : A × B => f z.1 z.2) := by
  let := Model.discrete A
  let := Model.discrete B
  exact NearlyInternalOn.discrete_cases hg NearlyInternalOn.id.fst fun a =>
    ((ni_discrete hg (f a)).after NearlyInternalOn.id.snd).congr fun _ hx =>
      congrArg₂ f hx.2 rfl

namespace NearlyInternalOn

@[fun_prop] theorem xor {f g : X → Bool} (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => Bool.xor (f x) (g x)) S :=
  (ni_discrete₂ .bool Bool.xor).after (hf.prod hg)

variable {p q : X → Prop}

theorem and (hp : NearlyInternalOn p S) (hq : NearlyInternalOn q S) :
    NearlyInternalOn (fun x => p x ∧ q x) S :=
  (ni_discrete₂ (.discrete _) And).after (hp.prod hq)

theorem or (hp : NearlyInternalOn p S) (hq : NearlyInternalOn q S) :
    NearlyInternalOn (fun x => p x ∨ q x) S :=
  (ni_discrete₂ (.discrete _) Or).after (hp.prod hq)

theorem not (hp : NearlyInternalOn p S) : NearlyInternalOn (fun x => ¬ p x) S :=
  (ni_discrete (.discrete _) Not).after hp

theorem split (hp : NearlyInternalOn p S) (hg : Model.Germ Y) {f : X → Y}
    (h : NearlyInternalOn f {x ∈ S | p x}) (g : NearlyInternalOn f {x ∈ S | ¬ p x}) :
    NearlyInternalOn f S := by
  refine discrete_cases hg hp fun b => ?_
  by_cases hb : b
  · exact h.mono fun _ hx => ⟨hx.1, hx.2.symm ▸ hb⟩
  · exact g.mono fun _ hx => ⟨hx.1, hx.2.symm ▸ hb⟩

theorem ni_ite [DecidablePred p] (hp : NearlyInternalOn p S) (hgerm : Model.Germ Y)
    {f g : X → Y}
    (hf : NearlyInternalOn f {x ∈ S | p x}) (hg : NearlyInternalOn g {x ∈ S | ¬ p x}) :
    NearlyInternalOn (fun x => if p x then f x else g x) S :=
  hp.split hgerm (hf.congr fun _ hx => ite_eq_left hx.2) (hg.congr fun _ hx => ite_eq_right hx.2)

theorem ni_decide [DecidablePred p] (hp : NearlyInternalOn p S) :
    NearlyInternalOn (fun x => decide (p x)) S :=
  hp.split .bool ((const true).congr fun _ hx => decide_eq_true hx.2)
    ((const false).congr fun _ hx => decide_eq_false hx.2)

end NearlyInternalOn

end

/-! ## Topology
-/

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀]

variable [Scale]

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
include Y₀

theorem ModelVectorSpace.complete : CompleteSpace Y := by
  obtain ⟨_, _, ⟨e, -⟩⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  exact e.toIsometryEquiv.completeSpace_iff.mpr inferInstance

theorem ModelVectorSpace.ultraDist : IsUltrametricDist Y := by
  obtain ⟨_, _, ⟨e, -⟩⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  refine ⟨fun x y z => ?_⟩
  simpa using IsUltrametricDist.dist_triangle_max (e x) (e y) (e z)

theorem niOn_of_tendstoUniformlyOn {s : Set X} {f : X → Y} {F : ℕ → X → Y}
    (h : ∀ n, NearlyInternalOn (F n) s)
      (ht : TendstoUniformlyOn F f atTop s) : NearlyInternalOn f s := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  choose n hn using fun k : ℕ =>
    (Metric.tendstoUniformlyOn_iff.mp ht _ (Real.exp_pos (-k))).exists
  choose G hG using fun k => h (n k)
  -- The raw relation "sufficiently close to every approximant" is closed, so has
  -- an internal selector, whose value is unique modulo rapid error whenever defined.
  let R (u : ∀ i, X₀ i) (v : ∀ i, Y₀ i) :=
    ∀ k, Ev i, ‖v i - G k i (u i)‖ < scalePower (-k) i
  obtain ⟨g, hg⟩ := NClosed.selection (R := R)
    ⟨fun k i p => ‖p.2 - G k i p.1‖ < scalePower (-k) i, fun _ => Iff.rfl⟩
  refine ⟨g, fun u x hx hu => ?_⟩
  obtain ⟨v, hv⟩ := exists_represents (f x)
  have hR : R u v := fun k => (hv.sub (hG k hx hu)).eventually_lt
    (by rw [← dist_eq_norm]; exact hn k _ hx)
  apply hv.congr_rapid
  intro a
  obtain ⟨k, hk⟩ := exists_nat_gt (-a)
  have aux {w} (h : R u w) : w - (fun i => G k i (u i)) ≼ scalePower a :=
    (Growth.of_le_scalePower ((h k).mono fun _ hi => hi.le)).mono_scalePower (by linarith)
  simpa using (aux (hg _ _ hR)).sub (aux hR)

/-- Uniformity near any internal test set consisting entirely of representatives
of points in the domain. -/
theorem NearlyInternalOn.dc_uniform [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {f : X → Y} {s : Set X} (hf : NearlyInternalOn f s) (K : ∀ i, Set (X₀ i))
    (hK : ∀ u : ∀ i, X₀ i, (Ev i, u i ∈ K i) → ∃ x ∈ s, Represents u x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ u : ∀ i, X₀ i, (Ev i, u i ∈ K i) → ∀ x, Represents u x →
      ∀ y ∈ s, dist y x < δ → dist (f y) (f x) < ε := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨F, hF⟩ := hf
  obtain ⟨r, hr⟩ : ∃ r, Real.exp r < ε :=
    ⟨_, (Real.exp_log (half_pos he)).trans_lt (half_lt_self he)⟩
  by_contra! h
  -- A failure at every δ gives raw-scale failures at all negative powers.
  let bad (k : ℕ) i (p : X₀ i × X₀ i) := p.1 ∈ K i ∧
    ‖p.2 - p.1‖ ≤ scalePower (-k) i ∧ scalePower r i ≤ ‖F i p.2 - F i p.1‖
  have bad_mono : Antitone bad := by
    intro k l hkl i p hp
    exact ⟨hp.1, hp.2.1.trans (scalePower_mono (by gcongr) i), hp.2.2⟩
  have failures (k) : Ev i, ∃ p, bad k i p := by
    obtain ⟨u, huK, x, hu, y, hy, hd, hf⟩ := h _ (Real.exp_pos (-k))
    obtain ⟨_, hx, hx'⟩ := hK u huK
    cases hx'.eq hu
    obtain ⟨v, hv⟩ := exists_represents y
    rw [dist_eq_norm] at hd hf
    have h₁ := (hv.sub hu).eventually_lt hd
    have h₂ : Ev i, ¬ ‖F i (v i) - F i (u i)‖ ≤ scalePower r i :=
      holds_not.mpr fun e => (hr.trans_le hf).not_ge
        (((hF hy hv).sub (hF hx hu)).norm_le_exp_iff.mpr (Growth.of_le_scalePower e))
    exact ((huK.and h₁).and h₂).mono fun i e =>
      ⟨(u i, v i), e.1.1, e.1.2.le, le_of_not_ge e.2⟩
  -- Saturation now violates functionality: two inputs differing by a rapid
  -- error whose outputs are macroscopically different.
  obtain ⟨p, hp⟩ := saturation_decreasing bad bad_mono failures
  obtain ⟨x, hx, hu⟩ := hK (fun i => (p i).1) ((hp 0).mono fun _ e => e.1)
  have hv : Represents (fun i => (p i).2) x := by
    apply hu.congr_rapid
    intro a
    obtain ⟨k, hk⟩ := exists_nat_gt (-a)
    exact (Growth.of_le_scalePower ((hp k).mono fun _ e => e.2.1)).mono_scalePower (by linarith)
  have hh := ((hF hx hv).sub (hF hx hu)).eventually_lt
    (by simpa using Real.exp_pos r)
  obtain ⟨i, hi, hi'⟩ := (hh.and (hp 0)).exists
  exact hi.not_ge hi'.2.2

theorem NearlyInternalOn.continuousOn [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {f : X → Y} {s : Set X} (hf : NearlyInternalOn f s) : ContinuousOn f s := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun ε he => ?_
  obtain ⟨u, hu⟩ := exists_represents x
  obtain ⟨δ, hd, h⟩ := hf.dc_uniform (fun i => {u i}) (fun v hv =>
    ⟨x, hx, hu.congr (hv.mono fun _ e => Eq.symm e)⟩) he
  exact ⟨δ, hd, h u (holds_of_all fun _ => rfl) x hu⟩

end

/-! ### Continuous representatives -/

section

variable [Scale]
variable {X Y : Type} {E F : ℕ → Type}
variable [Model X E] [Model Y F]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [ModelNorm X E] [ModelNorm Y F]

theorem NearlyInternalOn.exists_rep_continuous {f : X → Y} {s} (h : NearlyInternalOn f s) :
    ∃ g : ∀ i, E i → F i, RepOn g f s ∧ ∀ i, Continuous (g i) := by
  obtain ⟨g, hg⟩ := h
  -- Continuous selection in the convex hull over each rapid ball.
  obtain ⟨r, pos, hr⟩ := exists_pos_rapid
  choose u hu using fun i => exists_continuous_forall_mem_convex_of_local_const
    (fun x => convex_convexHull ℝ (g i '' Metric.ball x (r i)))
    (fun x => ⟨g i x, by
      filter_upwards [Metric.ball_mem_nhds x (pos i)] with y hy
      exact subset_convexHull _ _ ⟨x, Metric.mem_ball'.mpr hy, rfl⟩⟩)
  refine ⟨fun i => u i, ?_, fun i => (u i).continuous⟩
  intro x z hz hx
  apply (hg hz hx).congr_rapid
  -- Only compare to a single sequence in this ball.
  have h (i) : ∃ y ∈ Metric.ball (x i) (r i),
      dist (u i (x i)) (g i (x i)) ≤ dist (g i y) (g i (x i)) := by
    by_contra! hf
    refine lt_irrefl _ (Metric.mem_ball.mp (convexHull_min ?_
      (convex_ball (g i (x i)) _) (hu i (x i))))
    rintro _ ⟨y, hy, rfl⟩
    exact hf y hy
  choose y hy hy' using h
  have hyrep : Represents y z := hx.congr_rapid (hr.mono (.of_forall fun i => by
    rw [Pi.sub_apply, ← dist_eq_norm]
    exact (Metric.mem_ball.mp (hy i)).le.trans (le_abs_self _)))
  apply Rapid.mono (((hg hz hyrep).eq_iff (hg hz hx)).mp rfl)
  exact .of_forall fun i => by simpa [dist_eq_norm] using hy' i

theorem NearlyInternal.exists_rep_continuous {f : X → Y} (h : NearlyInternal f) :
    ∃ g : ∀ i, E i → F i, RepOn g f univ ∧ ∀ i, Continuous (g i) :=
  NearlyInternalOn.exists_rep_continuous h

end

/-!
## Internal linear maps

A linear map with a representative family of bounded linear maps.
This is more structure than being a nearly-internal linear function.
On a finite-dimensional source, every linear map is internal linear.
-/

section

variable {X Y Z : Type} {E F G : ℕ → Type}
variable [Model X E] [Model Y F] [Model Z G]
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

/-- Induced by a family of bounded linear maps. -/
def ILinear (f : X → Y) : Prop :=
  ∃ L : ∀ i, E i →L[ℝ] F i, RepOn (fun i => L i) f univ

namespace ILinear

variable {f g : X → Y}

theorem ni (hf : ILinear f) : NearlyInternal f := ⟨_, hf.choose_spec⟩

theorem id : ILinear (fun x : X => x) :=
  ⟨fun _ => .id _ _, fun _ _ _ hx => hx⟩

theorem comp {l : Y → Z} (hl : ILinear l) (hf : ILinear f) :
    ILinear (fun x => l (f x)) := by
  obtain ⟨L, hL⟩ := hl
  obtain ⟨M, hM⟩ := hf
  exact ⟨fun i => (L i).comp (M i), fun _ _ _ hx => hL trivial (hM trivial hx)⟩

variable [Scale]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

theorem zero : ILinear (fun _ : X => (0 : Y)) :=
  ⟨fun _ => 0, fun _ _ _ _ => Represents.zero⟩

theorem add (hf : ILinear f) (hg : ILinear g) :
    ILinear (fun x => f x + g x) := by
  obtain ⟨F', hF⟩ := hf
  obtain ⟨G', hG⟩ := hg
  exact ⟨fun i => F' i + G' i, fun _ _ _ hx => (hF trivial hx).add (hG trivial hx)⟩

theorem smul (hf : ILinear f) (r : 𝓡) : ILinear (fun x => r • f x) := by
  obtain ⟨F', hF⟩ := hf
  obtain ⟨r', hr⟩ := exists_represents r
  exact ⟨fun i => r' i • F' i, fun _ _ _ hx => hr.smul (hF trivial hx)⟩

theorem smul_const {l : X → 𝓡} (hl : ILinear l) (y : Y) :
    ILinear (fun x => l x • y) := by
  obtain ⟨L, hL⟩ := hl
  obtain ⟨y', hy⟩ := exists_represents y
  exact ⟨fun i => (L i).smulRight (y' i), fun _ _ _ hx => (hL trivial hx).smul hy⟩

theorem sub (hf : ILinear f) (hg : ILinear g) :
    ILinear (fun x => f x - g x) := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

/-- A norming internal functional in ordinary magnitude. -/
theorem norming (x : X) :
    ∃ L : X →L[𝓡] 𝓡, ILinear L ∧ ‖L‖ ≤ 1 ∧ L x = cmag x ∧ ∀ y, |L y| ≤ cmag y := by
  obtain ⟨u, hu⟩ := exists_represents x
  choose f hf hf' using fun i => exists_dual_vector'' ℝ (u i)
  have d := cLin_desc_one X 𝓡 f hf
  refine ⟨_, ⟨f, fun _ _ _ => d.rep⟩, d.norm, (d.rep hu).eq_pt hu.cmag hf', ?_⟩
  intro y
  obtain ⟨v, hv⟩ := exists_represents y
  exact (d.rep hv).abs.le hv.cmag (.of_forall fun i =>
    ((f i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hf i)))

private theorem norming' (x : X) :
    ∃ L : X →L[𝓡] 𝓡, ILinear L ∧ ‖L‖ ≤ 1 ∧ ‖L x‖ = ‖x‖ := by
  obtain ⟨L, lin, n, e, -⟩ := norming x
  exact ⟨L, lin, n, by rw [e, norm_cmag]⟩

/-!
### Testing on elementary contractions

Finite-dimensional valued spaces admit cost-free orthogonal expansions.
Here is a useful induction principle: to test an additive-stable
property at the identity operator, it suffices to test at elementary
rank-one operators (unit factors). This lets us handle abstract
linear and bilinear operations without a chosen basis.
-/
variable [FiniteDimensional 𝓡 X]

private lemma factors (P : (X →L[𝓡] X) → Prop)
    (unit : ∀ x : X, ‖x‖ ≤ 1 → ∀ l : X →L[𝓡] 𝓡, ILinear l → ‖l‖ ≤ 1 → P (l.smulRight x))
    (add : ∀ A B, P A → P B → P (A + B)) :
    P (.id ..) := by
  have zero : P 0 := by simpa using unit 0 (by simp) 0 zero (by simp)
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  suffices ∀ s : Submodule 𝓡 X, ∀ A : X →L[𝓡] X, (∀ y, A y ∈ s) →
      ILinear A → (∀ y, ‖A y‖ ≤ ‖y‖) → P A from this ⊤ _ (fun _ => trivial) id (fun _ => le_rfl)
  intro s
  induction s using (measure (fun s : Submodule 𝓡 X => Module.finrank 𝓡 s)).wf.induction with
  | h s ih =>
    intro A mem lin cost
    by_cases h : ∃ x ∈ s, x ≠ 0
    · obtain ⟨x, hx, ne⟩ := h
      -- An internal rank-one projection onto x.
      obtain ⟨l, int, hl, e⟩ := norming' x
      have hn : l x ≠ 0 := norm_ne_zero_iff.mp (e ▸ norm_ne_zero_iff.mpr ne)
      let b := (l x)⁻¹ • x
      have eb : l b = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
      have nb : ‖b‖ ≤ 1 := by rw [norm_smul, norm_inv, ← e, inv_mul_cancel₀ (by simpa)]
      let t := s ⊓ l.ker
      have ts : t < s := lt_of_le_not_ge inf_le_left (fun k => hn (k hx).2)
      let r := l.comp A
      let B := r.smulRight b
      have rn (y) : ‖r y‖ ≤ ‖y‖ := calc
        ‖r y‖ ≤ ‖l‖ * ‖A y‖ := l.le_opNorm _
        _ ≤ ‖A y‖ := mul_le_of_le_one_left (norm_nonneg _) hl
        _ ≤ ‖y‖ := cost _
      have PB : P B := unit b nb r (int.comp lin)
        (r.opNorm_le_bound (by simp) (fun y => by simpa using rn y))
      -- Remaining image in the kernel.
      rw [← sub_add_cancel A B]
      refine add _ _ (ih t (Submodule.finrank_lt_finrank_of_lt ts) _ ?_ ?_ ?_) PB
      · intro y
        refine ⟨s.sub_mem (mem y) (s.smul_mem _ (s.smul_mem _ hx)), ?_⟩
        change l (A y - r y • b) = 0
        rw [map_sub, map_smul, eb, smul_eq_mul, mul_one]
        exact sub_self _
      · exact lin.sub ((int.comp lin).smul_const _)
      · intro y
        have bn : ‖B y‖ ≤ ‖y‖ :=
          (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) nb).trans (rn y))
        exact um_sub (cost y) bn
    · have eq : A = 0 := by
        ext y; exact not_not.mp (fun ne => h ⟨_, mem y, ne⟩)
      exact eq ▸ zero

theorem linear (L : X →ₗ[𝓡] Y) : ILinear L := by
  refine factors (fun A => ILinear (fun y => L (A y))) ?_ ?_
  · intro x _ l lin _
    simp only [ContinuousLinearMap.smulRight_apply, map_smul]
    exact lin.smul_const _
  · intro A B a b
    simp only [add_apply, map_add]
    exact a.add b

theorem clm (L : X →L[𝓡] Y) : ILinear L := linear L.toLinearMap

end ILinear

end

section

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀]
variable [Model Z Z₀]
variable [Scale]

section
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
include X₀

/-- A nearly-internal norming linear functional. -/
theorem ModelVectorSpace.dc_norming (x : X) : ∃ L :
    X →L[𝓡] 𝓡, NearlyInternal L ∧ ‖L‖ ≤ 1 ∧ ‖L x‖ = ‖x‖ := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  obtain ⟨L, h, n, e⟩ := ILinear.norming' x
  exact ⟨L, h.ni, n, e⟩

end

/-! ## Algebra -/

section
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]

theorem continuous_cmag : Continuous (cmag : Y → 𝓡) :=
  continuousOn_univ.mp ni_cmag.continuousOn

theorem NearlyInternalOn.cmag {f : X → Y} {s : Set X} (hf : NearlyInternalOn f s) :
    NearlyInternalOn (fun x => cmag (f x)) s :=
  ni_cmag.after hf

end

section

variable {ι : Type} {A : ι → Type} {A₀ : ι → ℕ → Type} [∀ j, Model (A j) (A₀ j)]
variable [Fintype ι] [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝓡 (A j)]

instance [∀ j i, SeminormedAddCommGroup (A₀ j i)] [∀ j i, NormedSpace ℝ (A₀ j i)]
    [∀ j, ModelNorm (A j) (A₀ j)] :
    ModelNorm (∀ j, A j) (fun i => ∀ j, A₀ j i) := by
  apply ModelNorm.of_calculus
  · exact fun hx hy j => (hx j).add (hy j)
  · exact fun hx hy j => (hx j).sub (hy j)
  · exact fun hs hx j => hs.smul (hx j)
  · intro x a hx r
    rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    constructor
    · intro h ε hε
      have hh : Ev i, ∀ j, ‖x i j‖ ≤ scalePower ε i * |scalePower r i| :=
        eventually_all.mpr fun j => (hx j).norm_le_exp_iff.mp (h j) ε hε
      exact hh.mono fun _ => (pi_norm_le_iff_of_nonneg
        (mul_nonneg (scalePower_pos ..).le (abs_nonneg _))).mpr
    · exact fun h j => (hx j).norm_le_exp_iff.mpr
        (h.mono (holds_of_all fun _ => norm_le_pi_norm ..))
  · intro x hx
    choose a ha using fun j => (poly_iff_represents (X := A j) (x := fun i => x i j)).mp
      (hx.mono (holds_of_all fun _ => norm_le_pi_norm ..))
    exact ⟨a, ha⟩

instance [∀ j, ModelVectorSpace (A j) (A₀ j)] :
    ModelVectorSpace (∀ j, A j) (fun i => ∀ j, A₀ j i) := by
  choose G N h using fun j => ModelVectorSpace.exists_norm (Z := A j) (Z₀ := A₀ j)
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩⟩

variable [∀ j i, SeminormedAddCommGroup (A₀ j i)] [∀ j i, NormedSpace ℝ (A₀ j i)]
  [∀ j, ModelNorm (A j) (A₀ j)]

theorem cmag_apply_le (x : ∀ i, A i) (i : ι) : cmag (x i) ≤ cmag x :=
  (represents_reprSeq x i).cmag.le (represents_reprSeq x).cmag
    (Eventually.of_forall fun n => norm_le_pi_norm (reprSeq x n) i)

theorem cmag_pi_cases (x : ∀ i, A i) : x = 0 ∨ ∃ i, cmag x = cmag (x i) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  by_contra! k
  have hh : Ev n, ∀ i, ‖reprSeq x n i‖ < ‖reprSeq x n‖ :=
    eventually_all.mpr fun i =>
      (represents_reprSeq x i).cmag.lt (represents_reprSeq x).cmag
        ((cmag_apply_le _ _).lt_of_ne (Ne.symm (k i)))
  obtain ⟨n, hp, hn⟩ :=
    ((Represents.zero.lt (represents_reprSeq x).cmag (cmag_pos.mpr h)).and hh).exists
  exact lt_irrefl _ ((pi_norm_lt_iff hp).mpr hn)

theorem cmag_pi_max [Nonempty ι] (x : ∀ i, A i) : ∃ i, cmag x = cmag (x i) := by
  rcases cmag_pi_cases x with rfl | h
  · exact ⟨Classical.ofNonempty, by simp⟩
  · exact h

end

namespace NearlyInternalOn
variable {S : Set X}
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

section
variable {f g : X → Y}

@[fun_prop] theorem add (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) : NearlyInternalOn (fun x => f x + g x) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun i x => F i x + G i x, fun _ _ hx h => (hF hx h).add (hG hx h)⟩

@[fun_prop] theorem neg (hf : NearlyInternalOn f S) : NearlyInternalOn (fun x => -f x) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => -F i x, fun _ _ hx h => (hF hx h).neg⟩

@[fun_prop] theorem sub (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) : NearlyInternalOn (fun x => f x - g x) S := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop] theorem smul {a : X → 𝓡} (ha : NearlyInternalOn a S) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => a x • f x) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨A, hA⟩ := ha
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => A i x • F i x, fun _ _ hx h => (hA hx h).smul (hF hx h)⟩

@[fun_prop] theorem sum {ι : Type} {F : ι → X → Y} {s : Finset ι}
    (h : ∀ i ∈ s, NearlyInternalOn (F i) S) : NearlyInternalOn (fun x => ∑ i ∈ s, F i x) S := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ (NearlyInternalOn · S) (fun _ _ => add) (const _) h

theorem linear [FiniteDimensional 𝓡 Y] (hf : NearlyInternalOn f S) (L : Y →ₗ[𝓡] Z) :
    NearlyInternalOn (fun x => L (f x)) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Z) (Z₀ := Z₀)
  exact (ILinear.linear L).ni.after hf

theorem clm [FiniteDimensional 𝓡 Y] (hf : NearlyInternalOn f S) (L : Y →L[𝓡] Z) :
    NearlyInternalOn (fun x => L (f x)) S := hf.linear L.toLinearMap

end

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}

@[fun_prop] theorem mul (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) : NearlyInternalOn (fun x => f x * g x) S := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun i x => F i x * G i x, fun _ _ hx h => (hF hx h).mul (hG hx h)⟩

@[fun_prop] theorem inv (hf : NearlyInternalOn f S) (hn : ∀ x ∈ S, f x ≠ 0) :
    NearlyInternalOn (fun x => (f x)⁻¹) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => (F i x)⁻¹, fun _ _ hx h => (hF hx h).inv (hn _ hx)⟩

@[fun_prop] theorem div (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) (hn : ∀ x ∈ S, g x ≠ 0) :
    NearlyInternalOn (fun x => f x / g x) S := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem div_const (hf : NearlyInternalOn f S) (c : Col 𝕜) :
    NearlyInternalOn (fun x => f x / c) S := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (.const _)

@[fun_prop] theorem pow (hf : NearlyInternalOn f S)
    (n : ℕ) : NearlyInternalOn (fun x => f x ^ n) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => F i x ^ n, fun _ _ hx h => (hF hx h).pow n⟩

end

@[fun_prop] theorem star {f : X → 𝓒} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => star (f x)) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => Star.star (F i x), fun _ _ hx h => (hF hx h).star⟩

@[fun_prop] theorem ofReal {f : X → 𝓡} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x : 𝓒)) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => F i x, fun _ _ hx h => (hF hx h).ofReal⟩

theorem cre {f : X → 𝓒} (hf : NearlyInternalOn f S) : NearlyInternalOn (fun x => cre (f x)) S :=
  hf.clm _

theorem cim {f : X → 𝓒} (hf : NearlyInternalOn f S) : NearlyInternalOn (fun x => cim (f x)) S :=
  hf.clm _

attribute [fun_prop] linear clm

@[fun_prop] theorem wave {f : X → 𝓡} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => wave (f x)) S := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun i x => Complex.exp (F i x * Complex.I), fun _ _ hx h => (hF hx h).wave⟩

end NearlyInternalOn

end

variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {f g : X → 𝓡} {S : Set X}

lemma ni_abs : NearlyInternal (fun x : 𝓡 => |x|) :=
  ⟨fun _ x => |x|, fun _ _ _ hx => hx.abs⟩

lemma NearlyInternalOn.abs (hf : NearlyInternalOn f S) : NearlyInternalOn (fun x => |f x|) S :=
  ni_abs.after hf

lemma ni_min : NearlyInternal (fun x : 𝓡 × 𝓡 => min x.1 x.2) :=
  ⟨fun _ x => min x.1 x.2, fun _ _ _ hx => hx.fst.min hx.snd⟩

lemma ni_max : NearlyInternal (fun x : 𝓡 × 𝓡 => max x.1 x.2) :=
  ⟨fun _ x => max x.1 x.2, fun _ _ _ hx => hx.fst.max hx.snd⟩

lemma NearlyInternalOn.min (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) : NearlyInternalOn (fun x => min (f x) (g x)) S :=
  ni_min.after (hf.prod hg)

lemma NearlyInternalOn.max (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) : NearlyInternalOn (fun x => max (f x) (g x)) S :=
  ni_max.after (hf.prod hg)

end

/-! ### Secant limits -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Near-internal derivatives in families with uniform quadratic remainder. -/
theorem ni_limit_secant {U : Set X} {f : X → 𝓡 → Y} {g : X → Y} {A : ℝ}
    (hni : ∀ t : 𝓡, ‖t‖ < 1 → NearlyInternalOn (fun x => f x t) U)
    (h : ∀ x ∈ U, ∀ t : 𝓡, ‖t‖ < 1 → ‖f x t - f x 0 - t • g x‖ ≤ ‖t‖ ^ 2 * A) :
    NearlyInternalOn g U := by
  have he : ∀ᶠ r : 𝓡 in 𝓝[≠] 0, ‖r‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (by simp))
  obtain ⟨t, ht, he⟩ := exists_seq_forall_of_frequently he.frequently
  have lim : Tendsto (fun n => ‖t n‖ * A) atTop (𝓝 0) := by
    simpa using (ht.mono_right nhdsWithin_le_nhds).norm.mul_const A
  refine niOn_of_tendstoUniformlyOn
    (F := fun n x => (t n)⁻¹ • (f x (t n) - f x 0)) ?_ ?_
  · exact fun n => (NearlyInternalOn.const _).smul ((hni _ (he n)).sub (hni _ (by simp)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually self_mem_nhdsWithin, lim.eventually (eventually_lt_nhds hε)]
    with n (hne : t n ≠ 0) hn x hx
  refine lt_of_le_of_lt ?_ hn
  rw [dist_comm, dist_eq_norm, ← mul_le_mul_iff_right₀ (norm_pos_iff.mpr hne), ← norm_smul,
    smul_sub, smul_inv_smul₀ hne, ← mul_assoc, ← sq]
  exact h x hx _ (he n)
end

/-! ### Abstract NI functionals -/

section
variable {I Y Z : Type} {I₀ Y₀ Z₀ : ℕ → Type}
variable [Model I I₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- An abstract integration operation on NI functions, linear there
and preserving NI dependence on parameters. Automatically commutes
with interval integration, hyperfinite interval sums, and differentiation:
no norm bound or raw-level representation *of L* is needed. -/
structure IsNIFunctional (T : Set I) (L : (I → Y) → Z) : Prop where
  congr {f g} : EqOn f g T → L f = L g
  add {f g} : NearlyInternalOn f T → NearlyInternalOn g T → L (fun i => f i + g i) = L f + L g
  smul {f} : NearlyInternalOn f T → ∀ c : 𝓡, L (fun i => c • f i) = c • L f
  ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X} {f : X → I → Y} :
    NearlyInternalOn (fun p => f p.1 p.2) (S ×ˢ T) → NearlyInternalOn (fun x => L (f x)) S

namespace IsNIFunctional

variable {T : Set I} {L : (I → Y) → Z} {f g : I → Y}

theorem zero (h : IsNIFunctional T L) : L (fun _ => 0) = 0 := by
  simpa only [zero_smul] using h.smul (NearlyInternalOn.const 0) 0

theorem sub [ModelVectorSpace Y Y₀] (h : IsNIFunctional T L)
    (hf : NearlyInternalOn f T) (hg : NearlyInternalOn g T) :
    L (fun i => f i - g i) = L f - L g := by
  rw [eq_sub_iff_add_eq, ← h.add (hf.sub hg) hg]
  simp only [sub_add_cancel]

theorem sum [ModelVectorSpace Y Y₀] (h : IsNIFunctional T L)
    {ι : Type} {F : ι → I → Y} {s : Finset ι}
    (hf : ∀ i ∈ s, NearlyInternalOn (F i) T) :
    L (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, NearlyInternalOn (F j) T := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [h.add (hf i (Finset.mem_insert_self ..)) (.sum hf'), ih hf']

end IsNIFunctional

variable {T : Set I} {L : (I → 𝓡) → 𝓡}

/-- If L preserves order comparisons, it preserves relative norm comparisons
(against nonnegative inputs). -/
theorem IsNIFunctional.norm_le (k : IsNIFunctional T L)
    (mono : ∀ {f g}, NearlyInternalOn f T → NearlyInternalOn g T → (∀ i ∈ T, f i ≤ g i) → L f ≤ L g)
    {A : ℝ} {f g} (hf : NearlyInternalOn f T) (hg : NearlyInternalOn g T)
    (hn : ∀ i ∈ T, 0 ≤ g i) (ha : 0 ≤ A)
    (h : ∀ i ∈ T, ‖f i‖ ≤ A * ‖g i‖) :
    ‖L f‖ ≤ A * ‖L g‖ := by
  apply ge_of_tendsto ((show Tendsto id (𝓝[>] A) (𝓝 A) from nhdsWithin_le_nhds).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with b (hb : A < b)
  obtain ⟨z, hz, rfl⟩ := exists_col_pos (ha.trans_lt hb)
  have u i (hi : i ∈ T) : |f i| ≤ z * g i := by
    rcases eq_or_ne (g i) 0 with hg' | ne
    · simpa [hg'] using h i hi
    by_contra! bad
    have low := norm_mono (mul_nonneg hz.le (hn i hi)) bad.le
    rw [norm_mul, norm_abs_eq_norm] at low
    exact (mul_lt_mul_of_pos_right hb (norm_pos_iff.mpr ne)).not_ge (low.trans (h i hi))
  rw [id_eq, ← norm_mul]
  apply norm_le_of_abs_le
  rw [abs_le, ← neg_mul, ← smul_eq_mul, ← k.smul hg, ← smul_eq_mul, ← k.smul hg]
  exact ⟨mono ((NearlyInternalOn.const _).smul hg) hf (fun i hi => by
    rw [smul_eq_mul, neg_mul]; exact (abs_le.mp (u i hi)).1),
    mono hf ((NearlyInternalOn.const _).smul hg) (fun i hi => (abs_le.mp (u i hi)).2)⟩
end

/-! ### Resolving the identity; bilinear maps -/

section

variable {X : Type} {E : ℕ → Type} [Model X E]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E] [FiniteDimensional 𝓡 X]

include E

/-- Test an additive-stable property of the identity operator on
rank-one contractions; here forgetting internal linearity. -/
lemma resolve_id (P : (X →L[𝓡] X) → Prop)
    (unit : ∀ x : X, ‖x‖ ≤ 1 → ∀ l : X →L[𝓡] 𝓡, ‖l‖ ≤ 1 → P (l.smulRight x))
    (add : ∀ A B, P A → P B → P (A + B)) :
    P (.id ..) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  exact ILinear.factors P (fun x hx l _ => unit x hx l) add

end

section Moving
variable {X Y E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {f : X → E} {F : X → E → Y}

include E₀

/-- Resolve the identity of E by elementary operations, to evaluate a moving
linear operator on a moving input at no additional cost. -/
theorem resolve_moving (P : (X → Y) → Prop) (h : ∀ x, IsLinearMap 𝓡 (F x))
    (add : ∀ a b, P a → P b → P (a + b))
    (unit : ∀ y, ‖y‖ ≤ 1 → ∀ l : E →L[𝓡] 𝓡, ‖l‖ ≤ 1 → P (fun x => l (f x) • F x y)) :
    P (fun x => F x (f x)) := by
  refine resolve_id (fun u : E →L[𝓡] E => P (fun x => F x (u (f x)))) ?_ ?_
  · intro y hy l hl
    simpa only [ContinuousLinearMap.smulRight_apply, fun x => (h x).map_smul] using unit y hy l hl
  · intro a b pa pb
    simp only [add_apply, fun x => (h x).map_add]
    exact add _ _ pa pb

end Moving

variable {X : Type} {E : ℕ → Type} [Model X E]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E] [FiniteDimensional 𝓡 X]

variable {Y Z W : Type} {F G H : ℕ → Type} [Model Y F] [Model Z G] [Model W H]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F] [FiniteDimensional 𝓡 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z G]

lemma NearlyInternalOn.bilinear {s : Set W} {f : W → X} {g : W → Y}
    (hf : NearlyInternalOn f s) (hg : NearlyInternalOn g s) (B : X →L[𝓡] Y →L[𝓡] Z) :
    NearlyInternalOn (fun t => B (f t) (g t)) s := by
  exact resolve_moving (f := f) (fun h => NearlyInternalOn h s) (fun t => (B.flip (g t)).isLinear)
    (fun _ _ u v => u.add v) (fun x _ l _ => (hf.clm l).smul (hg.clm (B x)))

end AsymptoticField

end

end OAI.Analysis
