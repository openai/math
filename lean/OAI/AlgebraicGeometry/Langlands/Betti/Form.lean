module

public import OAI.AlgebraicGeometry.Langlands.Betti.Hilbert

/-!
Raw and actual differential forms. A raw form assigns to each plot
a blade; regularity means smooth on plots, compatible with pullbacks
along holomorphic precomposition. Actual forms are globally regular.

This formulation has a few benefits:
* Forms immediately defined also for non-manifold probe/profunctor data.
* Evaluation of a form in a local patch just means evaluation on the plot.
  Conversely on manifolds, compatible coefficient functions in patches
  recover a form, via precomposition (all plots locally factor).
* No need transport through restrictions/open sets to work locally.

All complex-valued. Inhomogeneous.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
open scoped ContDiff

/-- Formula for a form (maybe valid locally). Only values for plots
matter. -/
abbrev Raw (X : Type) := (n : ℕ) → (V n → X) → V n → Blade n

namespace Raw
variable {X : Type} [TopologicalSpace X] [PlotSpace X]

def Agree (a b : Raw X) (x : X) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, p z = x → Plot p z →
    a n p z = b n p z

structure Regular (a : Raw X) (x : X) : Prop where
  cd : ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, p z = x → Plot p z →
    ContDiffAt ℝ ∞ (a n p) z
  rule : ∀ ⦃m n : ℕ⦄ ⦃p : V n → X⦄ ⦃q : V m → X⦄ ⦃h : V m → V n⦄ ⦃z⦄,
    p (h z) = x → Plot p (h z) → AnalyticAt ℂ h z →
    q =ᶠ[𝓝 z] p ∘ h →
    a m q z = Blade.pull (fderiv ℝ h z) (a n p (h z))

variable {a b : Raw X} {x : X}

lemma Regular.congr (ha : a.Regular x) (he : ∀ᶠ y in 𝓝 x, a.Agree b y) :
    b.Regular x where
  cd := by
    rintro _ p z rfl hp
    apply (ha.cd rfl hp).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually he, hp.eventually]
      with _ hy hp' using (hy rfl hp').symm
  rule _ _ _ _ _ _ hp hph hh hq := by
    have hc := mem_of_mem_nhds he
    rw [← hc hp hph, ← hc (hq.self_of_nhds.trans hp) ((hph.comp hh).congr hq.symm)]
    exact ha.rule hp hph hh hq

lemma Regular.add (ha : a.Regular x) (hb : b.Regular x) : (a+b).Regular x where
  cd _ _ _ e h := (ha.cd e h).add (hb.cd e h)
  rule _ _ _ _ _ _ e h hh g := by
    simp only [Pi.add_apply, ha.rule e h hh g, hb.rule e h hh g, map_add]

lemma Regular.mul (ha : a.Regular x) (hb : b.Regular x) : (a*b).Regular x where
  cd _ _ _ e h := Blade.cdMul (ha.cd e h) (hb.cd e h)
  rule _ _ _ _ _ _ e h hh g := by
    simp only [Pi.mul_apply, ha.rule e h hh g, hb.rule e h hh g, map_mul]

lemma regular_algebraMap (r : ℂ) : (algebraMap ℂ (Raw X) r).Regular x where
  cd _ _ _ _ _ := contDiffAt_const
  rule _ _ _ _ h z _ _ _ _ := ((Blade.pull (fderiv ℝ h z)).commutes r).symm

/-- Raw non-plot values normalized by the value on the constant plot.
This incidental convention lets even multiplication and the unit be
literally pointwise everywhere. -/
def Normed (a : Raw X) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, ¬Plot p z → a n p z = a n (fun _ => p z) z

def forms (X : Type) [TopologicalSpace X] [PlotSpace X] : Subalgebra ℂ (Raw X) where
  carrier := {a | (∀ x, a.Regular x) ∧ a.Normed}
  add_mem' ha hb :=
    ⟨fun x => (ha.1 x).add (hb.1 x), fun _ _ _ h => congrArg₂ (· + ·) (ha.2 h) (hb.2 h)⟩
  mul_mem' ha hb :=
    ⟨fun x => (ha.1 x).mul (hb.1 x), fun _ _ _ h => congrArg₂ (· * ·) (ha.2 h) (hb.2 h)⟩
  algebraMap_mem' r :=
    ⟨fun _ => regular_algebraMap r, fun _ _ _ _ => rfl⟩

end Raw

/-- Smooth complex-valued differential forms (inhomogeneous). -/
def Form (X : Type) [TopologicalSpace X] [PlotSpace X] :=
  ↥(Raw.forms X)

variable {X : Type} [TopologicalSpace X] [PlotSpace X]
  {m n : ℕ} {p : V n → X} {z : V n}

namespace Form

instance : Ring (Form X) := inferInstanceAs (Ring ↥(Raw.forms X))
instance : Algebra ℂ (Form X) := inferInstanceAs (Algebra ℂ ↥(Raw.forms X))

def raw (a : Form X) : Raw X := a.1

def ev (a : Form X) (p : V n → X) (z : V n) : Blade n :=
  a.raw n p z

def eval (p : V n → X) (z : V n) : Form X →ₐ[ℂ] Blade n where
  toFun a := a.ev p z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma eval_eq (a : Form X) (p : V n → X) (z) :
    eval p z a = a.ev p z := rfl

lemma regular (a : Form X) (x : X) : a.raw.Regular x := a.2.1 x

lemma cd (a : Form X) (hp : Plot p z) :
    ContDiffAt ℝ ∞ (a.ev p) z :=
  (a.regular _).cd rfl hp

lemma rule (a : Form X) {q : V m → X} {h : V m → V n} {w}
    (hp : Plot p (h w)) (hh : AnalyticAt ℂ h w)
    (hq : q =ᶠ[𝓝 w] p ∘ h) :
    a.ev q w = Blade.pull (fderiv ℝ h w) (a.ev p (h w)) :=
  (a.regular _).rule rfl hp hh hq

lemma ev_congr (a : Form X) {q : V n → X}
    (hp : Plot p z) (hq : p =ᶠ[𝓝 z] q) :
    a.ev p z = a.ev q z := by
  rw [a.rule (h := id) hp analyticAt_id hq.symm,
    fderiv_id, Blade.pull_id, id_eq]

lemma ext {a b : Form X}
    (h : ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, Plot p z → a.ev p z = b.ev p z) :
    a = b := by
  apply Subtype.ext
  funext n p z
  by_cases hp : Plot p z
  · exact h hp
  · rw [a.2.2 hp, b.2.2 hp]
    exact h (plot_const ..)

end Form

namespace Raw

variable (a : Raw X)

lemma exists_form (ha : ∀ x, a.Regular x) :
    ∃ b : Form X, ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, Plot p z →
      b.ev p z = a n p z := by
  classical
  let b : Raw X :=
    fun n p z => if Plot p z then a n p z else a n (fun _ => p z) z
  have hb : b ∈ forms X := by
    constructor
    · intro x
      apply (ha x).congr
      exact Eventually.of_forall fun _ _ _ _ _ h => (ite_eq_left h).symm
    · intro n p z h
      exact (ite_eq_right h).trans (ite_eq_left (plot_const _ _)).symm
  exact ⟨⟨b, hb⟩, fun _ _ _ h => ite_eq_left h⟩

def form (ha : ∀ x, a.Regular x) : Form X := (a.exists_form ha).choose

lemma form_ev (ha : ∀ x, a.Regular x) (hp : Plot p z) :
    (a.form ha).ev p z = a n p z :=
  (a.exists_form ha).choose_spec hp

end Raw

namespace Form

/-! Compatibility of evaluation with operations (also see `eval`). -/

variable (p : V n → X) (z : V n)

@[simp] lemma ev_zero : (0 : Form X).ev p z = 0 := rfl
@[simp] lemma ev_one : (1 : Form X).ev p z = 1 := rfl

@[simp] lemma ev_add (a b : Form X) :
    (a+b).ev p z = a.ev p z + b.ev p z := rfl

@[simp] lemma ev_neg (a : Form X) :
    (-a).ev p z = -a.ev p z := rfl

@[simp] lemma ev_sub (a b : Form X) :
    (a-b).ev p z = a.ev p z - b.ev p z := rfl

@[simp] lemma ev_mul (a b : Form X) :
    (a*b).ev p z = a.ev p z * b.ev p z := rfl

@[simp] lemma ev_smul (r : ℂ) (a : Form X) :
    (r • a).ev p z = r • a.ev p z := rfl

@[simp] lemma ev_pow (a : Form X) (k : ℕ) :
    (a^k).ev p z = (a.ev p z)^k := map_pow (eval p z) a k

@[simp] lemma ev_algebraMap (r : ℂ) :
    (algebraMap ℂ (Form X) r).ev p z = algebraMap ℂ (Blade n) r := rfl

@[simp] lemma ev_sum {ι : Type*} (s : Finset ι) (a : ι → Form X) :
    (∑ i ∈ s, a i).ev p z = ∑ i ∈ s, (a i).ev p z :=
  map_sum (eval p z) a s

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
