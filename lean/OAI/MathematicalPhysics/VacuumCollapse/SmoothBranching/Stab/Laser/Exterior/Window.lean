module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Testing by weighted zooms

The exterior constructions work with genuine smooth *families* in finite-dimensional
parameters (rather than formal nilpotent inputs), uniformly through every
fixed number of parameter and rescaled spatial derivatives.

This file packages jet estimates on collections of weighted charts. We use two simultaneous
kinds of estimates:

* external, at each standard differentiation order, with specified asymptotic bounds;
* internally, all differentiation orders have *some* finite bound in that world.

The second is not subsumed by the first, but can often be obtained from a general external
lemma by applying that lemma also to constant families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

/-- A marked weighted chart. -/
structure Zoom (X Y : Type) where
  see : Y → X
  atPt : Y
  wt : ℝ

/-- A collection of tests of rescaled jets. -/
abbrev Window (X Y : Type) := Set (Zoom X Y)

variable {X Y P Q E F : Type}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def Tests (W : Hy (Window X Y)) (b : Budget) (A : Hy ℝ) (f : Hy (X → E)) : Prop :=
  ∀ r : Hy (Zoom X Y), Ev (r ∈ W) →
    AllJetAt b (A * r.wt) (fun y => f (r.see y)) r.atPt

abbrev Tests.Std (W : Window X Y) (f : X → E) := Tests W .base 1 f

structure Twin (W : Hy (Window X Y)) (b : Budget) (A : Hy ℝ) (f : Hy (X → E)) : Prop where
  hi : Tests W b A f
  lo : Ev (Tests.Std W f)

def Family (W : Hy (Window X Y)) (b : Budget) (A : Hy ℝ) (U : Hy (Set P))
    (f : Hy (P → X → E)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ r : Hy (Zoom X Y), Ev (r ∈ W) →
    AllJetAt b (A * r.wt) (fun z : P × Y => f z.1 (r.see z.2)) (p, r.atPt)

abbrev Family.Std (W : Window X Y) (U : Set P) (f : P → X → E) := Family W .base 1 U f

structure TwinFamily (W : Hy (Window X Y)) (b : Budget) (A : Hy ℝ) (U : Hy (Set P))
    (f : Hy (P → X → E)) : Prop where
  hi : Family W b A U f
  lo : Ev (Family.Std W U f)

variable {W W' : Hy (Window X Y)} {b c : Budget} {A B C : Hy ℝ} {U : Hy (Set P)}

section Image
variable {I : Type} {s : Hy (Set I)} {Z : Hy (I → Zoom X Y)}

theorem tests_image {f : Hy (X → E)} :
    Tests (Z '' s) b A f ↔ ∀ i : Hy I, Ev (i ∈ s) →
      AllJetAt b (A * (Z i).wt) (fun y => f ((Z i).see y)) (Z i).atPt := by
  refine ⟨fun h i hi => h (Z i) (hi.mono fun hi => ⟨i, hi, rfl⟩), ?_⟩
  intro h r hr
  obtain ⟨i, hi⟩ := ev_exists.mp hr
  refine ((h i hi.left).mono (.of_abs_le ?_) |>.congr ?_).congr_point ?_ <;>
    filter_upwards [hi.right] with _ he <;> rw [he]

theorem family_image {f : Hy (P → X → E)} :
    Family (Z '' s) b A U f ↔ ∀ p : Hy P, Ev (p ∈ U) → ∀ i : Hy I, Ev (i ∈ s) →
      AllJetAt b (A * (Z i).wt)
        (fun z : P × Y => f z.1 ((Z i).see z.2)) (p, (Z i).atPt) := by
  refine ⟨fun h p hp i hi => h p hp (Z i) (hi.mono fun hi => ⟨i, hi, rfl⟩), ?_⟩
  intro h p hp r hr
  obtain ⟨i, hi⟩ := ev_exists.mp hr
  refine ((h p hp i hi.left).mono (.of_abs_le ?_) |>.congr ?_).congr_point ?_ <;>
    filter_upwards [hi.right] with _ he <;> rw [he]
end Image

/-- Testing families as single functions. -/
def Window.joint (V : Window X Y) (s : Set P) : Window (P × X) (P × Y) :=
  (fun z : P × Zoom X Y =>
    ⟨fun y => (y.1, z.2.see y.2), (z.1, z.2.atPt), z.2.wt⟩) '' (s ×ˢ V)

theorem tests_joint {f : Hy (P → X → E)} :
    Tests (W.joint U) b A (fun z => f z.1 z.2) ↔ Family W b A U f := by
  unfold Window.joint
  rw [tests_image]
  exact ⟨fun h p hp r hr => h (p, r) (hp.and hr),
    fun h z hz => h z.1 hz.left z.2 hz.right⟩

theorem twin_joint {f : Hy (P → X → E)} :
    Twin (W.joint U) b A (fun z => f z.1 z.2) ↔ TwinFamily W b A U f :=
  ⟨fun h => ⟨tests_joint.mp h.hi, h.lo.mono tests_joint.mp⟩,
   fun h => ⟨tests_joint.mpr h.hi, h.lo.mono tests_joint.mpr⟩⟩

/-! ### Uniform bounds -/

def Pass (V : Window X Y) (k : ℕ) (a : ℝ) (f : X → E) : Prop :=
  ∀ r ∈ V, ContDiffAt ℝ k (fun y => f (r.see y)) r.atPt ∧
    jnorm k (fun y => f (r.see y)) r.atPt ≤ a * |r.wt|

theorem Pass.mono {V : Window X Y} {k : ℕ} {a a' : ℝ} {f : X → E}
    (h : Pass V k a f) (ha : a ≤ a') : Pass V k a' f :=
  fun r hr => ⟨(h r hr).1, (h r hr).2.trans
    (mul_le_mul_of_nonneg_right ha (abs_nonneg _))⟩

variable {f g : Hy (X → E)}

theorem Tests.pass (h : Tests W b A f) (k : ℕ) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (Pass W k (C * |A|) f) := by
  cases isEmpty_or_nonempty (Zoom X Y)
  · exact ⟨1, .refl _, .of_forall one_pos, .of_forall (fun r => isEmptyElim r)⟩
  obtain ⟨C, hc, hcp, hC⟩ := jetAt_uniform b (· ∈ W) (fun _ => k) (fun r => A * r.wt)
    (fun r y => f (r.see y)) (·.atPt) (fun r hr => h r hr k)
  refine ⟨C, hc, hcp, hC.mono fun hi r hr => ?_⟩
  rw [mul_assoc, ← abs_mul]
  exact hi r hr

theorem Tests.of_pass
    (h : ∀ k : ℕ, ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (Pass W k C f)) :
    Tests W b A f := by
  intro r hr k
  obtain ⟨C, hc, hC⟩ := h k
  apply JetAt.of_bound (hc.mul (z := |r.wt|)
    (.of_abs_le (.of_forall (abs_abs _).le)))
  exact (hC.and hr).mono (fun hi => hi.1 r hi.2)

theorem tests_std_iff {V : Window X Y} {f : X → E} :
    Tests.Std V f ↔ ∀ k : ℕ, ∃ C, Pass V k C f := by
  constructor
  · intro h k
    obtain ⟨_, -, -, hC⟩ := h.pass k
    exact ev_const.mp (hC.mono fun hi => ⟨_, hi⟩)
  · intro h
    apply Tests.of_pass
    intro k
    obtain ⟨C, hc⟩ := h k
    exact ⟨C, Budget.base.bound_one.mpr (Budget.base.const C), ev_const.mpr hc⟩

theorem Tests.Std.cd {V : Window X Y} {f : X → E} (h : Tests.Std V f)
    (r : Zoom X Y) (hr : r ∈ V) :
    ContDiffAt ℝ ∞ (fun y => f (r.see y)) r.atPt :=
  contDiffAt_infty.mpr fun k => ev_const.mp ((h r (ev_const.mpr hr) k).cd)

theorem Family.Std.cd {V : Window X Y} {s : Set P} {f : P → X → E}
    (h : Family.Std V s f) (p : P) (hp : p ∈ s) (r : Zoom X Y) (hr : r ∈ V) :
    ContDiffAt ℝ ∞ (fun z : P × Y => f z.1 (r.see z.2)) (p, r.atPt) :=
  contDiffAt_infty.mpr fun k =>
    ev_const.mp ((h p (ev_const.mpr hp) r (ev_const.mpr hr) k).cd)

/-! ### Basic operations -/

namespace Tests

theorem mono (hf : Tests W b A f) (ha : A ≲[b] B) : Tests W b B f :=
  fun r hr => (hf r hr).mono (ha.mul (.refl _))

theorem mono_budget (hf : Tests W b A f) (hb : b ≤ c) : Tests W c A f :=
  fun r hr => (hf r hr).mono_budget hb

theorem restrict (hf : Tests W b A f) (h : Ev (W' ⊆ W)) : Tests W' b A f :=
  fun r hr => hf r ((h.and hr).mono fun hi => hi.1 hi.2)

theorem congr (hf : Tests W b A f) (h : Ev (g = f)) : Tests W b A g :=
  fun r hr => (hf r hr).congr (h.mono fun he => by beta_reduce; rw [he])

theorem zero : Tests W b A (fun _ => (0 : E)) :=
  fun _ _ => AllJetAt.zero

theorem add (hf : Tests W b A f) (hg : Tests W b A g) :
    Tests W b A (fun x => f x + g x) :=
  fun r hr => (hf r hr).add (hg r hr)

theorem neg (hf : Tests W b A f) : Tests W b A (fun x => -f x) :=
  fun r hr => (hf r hr).neg

theorem sub (hf : Tests W b A f) (hg : Tests W b A g) :
    Tests W b A (fun x => f x - g x) :=
  fun r hr => (hf r hr).sub (hg r hr)

theorem map (L : E →L[ℝ] F) (hf : Tests W b A f) :
    Tests W b A (fun x => L (f x)) :=
  fun r hr => (hf r hr).map L

theorem prodMk {g : Hy (X → F)} (hf : Tests W b A f) (hg : Tests W b A g) :
    Tests W b A (fun x => (f x, g x)) :=
  fun r hr => (hf r hr).prodMk (hg r hr)

theorem const_smul (hf : Tests W b A f) (hc : C ≲[b] B) :
    Tests W b (B * A) (fun x => C • f x) :=
  fun r hr => by simpa only [mul_assoc] using (hf r hr).const_smul hc

theorem const_smul_one (hf : Tests W b A f) (hc : C ≲[b] 1) :
    Tests W b A (fun x => C • f x) := by
  simpa only [one_mul] using hf.const_smul hc

theorem fst {f : Hy (X → E × F)} (hf : Tests W b A f) :
    Tests W b A (fun x => (f x).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (X → E × F)} (hf : Tests W b A f) :
    Tests W b A (fun x => (f x).2) :=
  hf.map (.snd ℝ E F)

end Tests

namespace Twin

theorem mono (hf : Twin W b A f) (ha : A ≲[b] B) : Twin W b B f :=
  ⟨hf.hi.mono ha, hf.lo⟩

theorem mono_budget (hf : Twin W b A f) (hb : b ≤ c) : Twin W c A f :=
  ⟨hf.hi.mono_budget hb, hf.lo⟩

theorem restrict (hf : Twin W b A f) (h : Ev (W' ⊆ W)) : Twin W' b A f :=
  ⟨hf.hi.restrict h, (hf.lo.and h).mono fun hi => hi.1.restrict (ev_const.mpr hi.2)⟩

theorem congr (hf : Twin W b A f) (h : Ev (g = f)) : Twin W b A g :=
  ⟨hf.hi.congr h, (hf.lo.and h).mono fun hi => hi.2 ▸ hi.1⟩

theorem zero : Twin W b A (fun _ => (0 : E)) :=
  ⟨.zero, .of_forall .zero⟩

theorem add (hf : Twin W b A f) (hg : Twin W b A g) :
    Twin W b A (fun x => f x + g x) :=
  ⟨hf.hi.add hg.hi, (hf.lo.and hg.lo).mono fun hi => hi.1.add hi.2⟩

theorem neg (hf : Twin W b A f) : Twin W b A (fun x => -f x) :=
  ⟨hf.hi.neg, hf.lo.mono fun hi => hi.neg⟩

theorem sub (hf : Twin W b A f) (hg : Twin W b A g) :
    Twin W b A (fun x => f x - g x) :=
  ⟨hf.hi.sub hg.hi, (hf.lo.and hg.lo).mono fun hi => hi.1.sub hi.2⟩

theorem map (L : E →L[ℝ] F) (hf : Twin W b A f) :
    Twin W b A (fun x => L (f x)) :=
  ⟨hf.hi.map L, hf.lo.mono fun hi => hi.map L⟩

theorem prodMk {g : Hy (X → F)} (hf : Twin W b A f) (hg : Twin W b A g) :
    Twin W b A (fun x => (f x, g x)) :=
  ⟨hf.hi.prodMk hg.hi, (hf.lo.and hg.lo).mono fun hi => hi.1.prodMk hi.2⟩

theorem const_smul (hf : Twin W b A f) (hc : C ≲[b] B) :
    Twin W b (B * A) (fun x => C • f x) :=
  ⟨hf.hi.const_smul hc, hf.lo.mono fun hi => hi.const_smul_one (.const _)⟩

theorem const_smul_one (hf : Twin W b A f) (hc : C ≲[b] 1) :
    Twin W b A (fun x => C • f x) := by
  simpa only [one_mul] using hf.const_smul hc

theorem fst {f : Hy (X → E × F)} (hf : Twin W b A f) :
    Twin W b A (fun x => (f x).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (X → E × F)} (hf : Twin W b A f) :
    Twin W b A (fun x => (f x).2) :=
  hf.map (.snd ℝ E F)

end Twin

namespace Family

variable {f g : Hy (P → X → E)}

theorem mono (hf : Family W b A U f) (ha : A ≲[b] B) : Family W b B U f :=
  fun p hp r hr => (hf p hp r hr).mono (ha.mul (.refl _))

theorem mono_budget (hf : Family W b A U f) (hb : b ≤ c) : Family W c A U f :=
  fun p hp r hr => (hf p hp r hr).mono_budget hb

theorem restrict (hf : Family W b A U f) (h : Ev (W' ⊆ W)) : Family W' b A U f :=
  fun p hp r hr => hf p hp r ((h.and hr).mono fun hi => hi.1 hi.2)

theorem congr (hf : Family W b A U f) (h : Ev (g = f)) : Family W b A U g :=
  fun p hp r hr => (hf p hp r hr).congr (h.mono fun he => by beta_reduce; rw [he])

theorem zero : Family W b A U (fun _ _ => (0 : E)) :=
  fun _ _ _ _ => AllJetAt.zero

theorem add (hf : Family W b A U f) (hg : Family W b A U g) :
    Family W b A U (fun p x => f p x + g p x) :=
  fun p hp r hr => (hf p hp r hr).add (hg p hp r hr)

theorem neg (hf : Family W b A U f) : Family W b A U (fun p x => -f p x) :=
  fun p hp r hr => (hf p hp r hr).neg

theorem sub (hf : Family W b A U f) (hg : Family W b A U g) :
    Family W b A U (fun p x => f p x - g p x) :=
  fun p hp r hr => (hf p hp r hr).sub (hg p hp r hr)

theorem map (L : E →L[ℝ] F) (hf : Family W b A U f) :
    Family W b A U (fun p x => L (f p x)) :=
  fun p hp r hr => (hf p hp r hr).map L

theorem prodMk {g : Hy (P → X → F)} (hf : Family W b A U f) (hg : Family W b A U g) :
    Family W b A U (fun p x => (f p x, g p x)) :=
  fun p hp r hr => (hf p hp r hr).prodMk (hg p hp r hr)

theorem const_smul (hf : Family W b A U f) (hc : C ≲[b] B) :
    Family W b (B * A) U (fun p x => C • f p x) :=
  fun p hp r hr => by simpa only [mul_assoc] using (hf p hp r hr).const_smul hc

theorem const_smul_one (hf : Family W b A U f) (hc : C ≲[b] 1) :
    Family W b A U (fun p x => C • f p x) := by
  simpa only [one_mul] using hf.const_smul hc

theorem fst {f : Hy (P → X → E × F)} (hf : Family W b A U f) :
    Family W b A U (fun p x => (f p x).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (P → X → E × F)} (hf : Family W b A U f) :
    Family W b A U (fun p x => (f p x).2) :=
  hf.map (.snd ℝ E F)

end Family

namespace TwinFamily

variable {f g : Hy (P → X → E)}

theorem mono (hf : TwinFamily W b A U f) (ha : A ≲[b] B) : TwinFamily W b B U f :=
  ⟨hf.hi.mono ha, hf.lo⟩

theorem mono_budget (hf : TwinFamily W b A U f) (hb : b ≤ c) : TwinFamily W c A U f :=
  ⟨hf.hi.mono_budget hb, hf.lo⟩

theorem restrict (hf : TwinFamily W b A U f) (h : Ev (W' ⊆ W)) : TwinFamily W' b A U f :=
  ⟨hf.hi.restrict h, (hf.lo.and h).mono fun hi => hi.1.restrict (ev_const.mpr hi.2)⟩

theorem congr (hf : TwinFamily W b A U f) (h : Ev (g = f)) : TwinFamily W b A U g :=
  ⟨hf.hi.congr h, (hf.lo.and h).mono fun hi => hi.2 ▸ hi.1⟩

theorem zero : TwinFamily W b A U (fun _ _ => (0 : E)) :=
  ⟨.zero, .of_forall .zero⟩

theorem add (hf : TwinFamily W b A U f) (hg : TwinFamily W b A U g) :
    TwinFamily W b A U (fun p x => f p x + g p x) :=
  ⟨hf.hi.add hg.hi, (hf.lo.and hg.lo).mono fun hi => hi.1.add hi.2⟩

theorem neg (hf : TwinFamily W b A U f) : TwinFamily W b A U (fun p x => -f p x) :=
  ⟨hf.hi.neg, hf.lo.mono fun hi => hi.neg⟩

theorem sub (hf : TwinFamily W b A U f) (hg : TwinFamily W b A U g) :
    TwinFamily W b A U (fun p x => f p x - g p x) :=
  ⟨hf.hi.sub hg.hi, (hf.lo.and hg.lo).mono fun hi => hi.1.sub hi.2⟩

theorem map (L : E →L[ℝ] F) (hf : TwinFamily W b A U f) :
    TwinFamily W b A U (fun p x => L (f p x)) :=
  ⟨hf.hi.map L, hf.lo.mono fun hi => hi.map L⟩

theorem prodMk {g : Hy (P → X → F)} (hf : TwinFamily W b A U f) (hg : TwinFamily W b A U g) :
    TwinFamily W b A U (fun p x => (f p x, g p x)) :=
  ⟨hf.hi.prodMk hg.hi, (hf.lo.and hg.lo).mono fun hi => hi.1.prodMk hi.2⟩

theorem const_smul (hf : TwinFamily W b A U f) (hc : C ≲[b] B) :
    TwinFamily W b (B * A) U (fun p x => C • f p x) :=
  ⟨hf.hi.const_smul hc, hf.lo.mono fun hi => hi.const_smul_one (.const _)⟩

theorem const_smul_one (hf : TwinFamily W b A U f) (hc : C ≲[b] 1) :
    TwinFamily W b A U (fun p x => C • f p x) := by
  simpa only [one_mul] using hf.const_smul hc

theorem fst {f : Hy (P → X → E × F)} (hf : TwinFamily W b A U f) :
    TwinFamily W b A U (fun p x => (f p x).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (P → X → E × F)} (hf : TwinFamily W b A U f) :
    TwinFamily W b A U (fun p x => (f p x).2) :=
  hf.map (.snd ℝ E F)

end TwinFamily

/-! ### Windows without rescaling -/

def Window.flat (s : Set Y) (w : Y → ℝ) : Window Y Y :=
  (fun y => ⟨id, y, w y⟩) '' s

def Window.unit (s : Set Y) : Window Y Y := Window.flat s (fun _ => 1)

section Plain
variable {s : Hy (Set Y)} {w : Hy (Y → ℝ)} {f : Hy (Y → E)}

theorem tests_flat :
    Tests (.flat s w) b A f ↔ ∀ y : Hy Y, Ev (y ∈ s) → AllJetAt b (A * w y) f y :=
  tests_image

theorem tests_unit :
    Tests (.unit s) b A f ↔ ∀ y : Hy Y, Ev (y ∈ s) → AllJetAt b A f y := by
  simp only [Window.unit, tests_flat, mul_one]

variable {f : Hy (P → Y → E)}

theorem family_flat :
    Family (.flat s w) b A U f ↔ ∀ p : Hy P, Ev (p ∈ U) → ∀ y : Hy Y, Ev (y ∈ s) →
      AllJetAt b (A * w y) (fun z : P × Y => f z.1 z.2) (p, y) :=
  family_image

theorem family_unit :
    Family (.unit s) b A U f ↔ ∀ p : Hy P, Ev (p ∈ U) → ∀ y : Hy Y, Ev (y ∈ s) →
      AllJetAt b A (fun z : P × Y => f z.1 z.2) (p, y) := by
  simp only [Window.unit, family_flat, mul_one]
end Plain

/-! ### Changing parameters -/

theorem jet_center {p : Hy P} : AllJetAt b 1 (fun z => z - p) p := by
  simp only [sub_eq_neg_add]
  apply AllJetAt.comp_add_left (f := fun z => z) (-p)
  simp only [neg_add_cancel]
  exact .id (.const _)

theorem jet_fst {f : Hy (P → E)} {p : Hy P} (h : AllJetAt b A f p) (q : Hy Q) :
    AllJetAt b A (fun z : P × Q => f z.1) (p, q) :=
  AllJetAt.comp_centered h jet_center.fst

theorem jet_snd {f : Hy (Q → E)} {q : Hy Q} (h : AllJetAt b A f q) (p : Hy P) :
    AllJetAt b A (fun z : P × Q => f z.2) (p, q) :=
  AllJetAt.comp_centered h jet_center.snd

theorem jet_left {f : Hy (P × Q → E)} {p : Hy P} {q : Hy Q} (h : AllJetAt b A f (p, q)) :
    AllJetAt b A (fun z => f (z, q)) p :=
  AllJetAt.comp_centered h (jet_center.prodMk (by simpa using AllJetAt.zero))

theorem jet_right {f : Hy (P × Q → E)} {p : Hy P} {q : Hy Q} (h : AllJetAt b A f (p, q)) :
    AllJetAt b A (fun z => f (p, z)) q :=
  AllJetAt.comp_centered h (.prodMk (by simpa using AllJetAt.zero) jet_center)

theorem Tests.family (h : Tests W b A f) : Family W b A U (fun _ => f) :=
  fun p _ r hr => jet_snd (h r hr) p

theorem Twin.family (h : Twin W b A f) : TwinFamily W b A U (fun _ => f) :=
  ⟨h.hi.family, h.lo.mono fun hi => hi.family⟩

variable {f : Hy (P → X → E)} {p : Hy P} {V : Hy (Set Q)}

theorem Family.slice (h : Family W b A U f) (hp : Ev (p ∈ U)) :
    Tests W b A (f p) :=
  fun r hr => jet_right (h p hp r hr)

theorem TwinFamily.slice (h : TwinFamily W b A U f) (hp : Ev (p ∈ U)) :
    Twin W b A (f p) :=
  ⟨h.hi.slice hp, (h.lo.and hp).mono fun hi => hi.1.slice (ev_const.mpr hi.2)⟩

theorem Family.reparam {g : Hy (Q → P)} (h : Family W b A U f)
    (hm : Ev (Set.MapsTo g V U)) (hg : Tests (.unit V) b 1 g) :
    Family W b A V (fun q => f (g q)) := by
  intro q hq r hr
  have hx := jet_fst (tests_unit.mp hg q hq) r.atPt
  have out := h (g q) ((hm.and hq).mono fun hi => hi.1 hi.2) r hr
  exact out.comp_centered (f := fun z : Q × Y => (g z.1, z.2))
    (.prodMk (hx.sub (.const hx.val)) (jet_center (p := (q, r.atPt))).snd)

theorem TwinFamily.reparam {g : Hy (Q → P)} (h : TwinFamily W b A U f)
    (hm : Ev (Set.MapsTo g V U)) (hg : Twin (.unit V) b 1 g) :
    TwinFamily W b A V (fun q => f (g q)) := by
  refine ⟨h.hi.reparam hm hg.hi, ?_⟩
  filter_upwards [h.lo, hm, hg.lo] with _ hi hm hg using hi.reparam (ev_const.mpr hm) hg

theorem Family.smul {g : Hy (P → ℝ)} (h : Family W b A U f)
    (hg : Tests (.unit U) b B g) :
    Family W b (B * A) U (fun p x => g p • f p x) := by
  intro p hp r hr
  simpa only [mul_assoc] using
    (jet_fst (tests_unit.mp hg p hp) r.atPt).smul (h p hp r hr)

theorem TwinFamily.smul {g : Hy (P → ℝ)} (h : TwinFamily W b A U f)
    (hg : Twin (.unit U) b B g) :
    TwinFamily W b (B * A) U (fun p x => g p • f p x) :=
  ⟨h.hi.smul hg.hi, (h.lo.and hg.lo).mono fun hi => by
    simpa only [one_mul] using hi.1.smul hi.2⟩

/-! ### Parameter derivatives -/

theorem jet_paramD {g : Hy (P × Q → E)} {z : Hy (P × Q)} (h : AllJetAt b A g z) :
    AllJetAt b A (fun x => fderiv ℝ (fun p => g (p, x.2)) x.1) z := by
  let L := (ContinuousLinearMap.compL ℝ P (P × Q) E).flip (.inl ℝ P Q)
  apply (h.fderiv.map L).congr
  filter_upwards [(h 1).cd] with _ hi
  filter_upwards [hi.eventually (by simp)] with x hx
  exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp x.1
    ((hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1))).fderiv

theorem Family.paramD (h : Family W b A U f) :
    Family W b A U (fun p x => fderiv ℝ (fun q => f q x) p) :=
  fun p hp r hr => jet_paramD (h p hp r hr)

theorem TwinFamily.paramD (h : TwinFamily W b A U f) :
    TwinFamily W b A U (fun p x => fderiv ℝ (fun q => f q x) p) :=
  ⟨h.hi.paramD, h.lo.mono fun hi => hi.paramD⟩

theorem Family.paramIter (h : Family W b A U f) (n : ℕ) :
    Family W b A U (fun p x => iteratedFDeriv ℝ n (fun q => f q x) p) := by
  induction n with
  | zero =>
    exact h.map (continuousMultilinearCurryFin0 ℝ P E).symm.toLinearIsometry.toContinuousLinearMap
  | succ n ih =>
    exact ih.paramD.map (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => P) E).symm.toLinearIsometry.toContinuousLinearMap

theorem TwinFamily.paramIter (h : TwinFamily W b A U f) (n : ℕ) :
    TwinFamily W b A U (fun p x => iteratedFDeriv ℝ n (fun q => f q x) p) :=
  ⟨h.hi.paramIter n, h.lo.mono fun hi => hi.paramIter n⟩

/-! ### Organizing finite collections of estimates

For example, a pair of fields of different types can be tested componentwise, each in its
own windows. `Screen` is a convenient packaging for this, keeping together:

* tests on single objects and tests on families;
* the external estimates and the corresponding "standard" versions (the
  internal family of all-finite-orders tests).

Only a few simple screen-building operations are needed.
-/

structure Screen (R : Type) where
  test : Budget → Hy ℝ → Hy R → Prop
  family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Budget → Hy ℝ → Hy (Set P) → Hy (P → R) → Prop
  std : Hy (R → Prop)
  stdFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Hy (Set P → (P → R) → Prop)

namespace Screen

variable {R S I : Type}

/-- Both kinds of estimates. -/
structure Ok (G : Screen R) (b : Budget) (A : Hy ℝ) (r : Hy R) : Prop where
  hi : G.test b A r
  lo : Ev (G.std r)

/-- Both kinds of estimates on a family. -/
structure FamilyOk (G : Screen R) (b : Budget) (A : Hy ℝ) (U : Hy (Set P)) (f : Hy (P → R)) :
    Prop where
  hi : G.family b A U f
  lo : Ev (G.stdFamily U f)

def window (W : Hy (Window X Y)) : Screen (X → E) where
  test b A f := Tests W b A f
  family b A U f := Family W b A U f
  std := Tests.Std W
  stdFamily := Family.Std W

def pull (G : Screen S) (L : Hy (R → S)) : Screen R where
  test b A r := G.test b A (L r)
  family b A U f := G.family b A U (fun p => L (f p))
  std := fun r => G.std (L r)
  stdFamily := fun U f => G.stdFamily U (fun p => L (f p))

def and (G H : Screen R) : Screen R where
  test b A r := G.test b A r ∧ H.test b A r
  family b A U f := G.family b A U f ∧ H.family b A U f
  std := fun r => G.std r ∧ H.std r
  stdFamily := fun U f => G.stdFamily U f ∧ H.stdFamily U f

def all (G : I → Screen R) : Screen R where
  test b A r := ∀ i, (G i).test b A r
  family b A U f := ∀ i, (G i).family b A U f
  std := fun r => ∀ i, (G i).std r
  stdFamily := fun U f => ∀ i, (G i).stdFamily U f

def prod (G : Screen R) (H : Screen S) : Screen (R × S) :=
  (G.pull Prod.fst).and (H.pull Prod.snd)

theorem ok_window {f : Hy (X → E)} : (window W).Ok b A f ↔ Twin W b A f :=
  ⟨fun h => ⟨h.hi, h.lo⟩, fun h => ⟨h.hi, h.lo⟩⟩

variable {r : Hy R}

theorem ok_pull {G : Screen S} {L : Hy (R → S)} :
    (G.pull L).Ok b A r ↔ G.Ok b A (L r) :=
  ⟨fun h => ⟨h.hi, h.lo⟩, fun h => ⟨h.hi, h.lo⟩⟩

theorem ok_and {G H : Screen R} :
    (G.and H).Ok b A r ↔ G.Ok b A r ∧ H.Ok b A r :=
  ⟨fun h => ⟨⟨h.hi.1, h.lo.left⟩, ⟨h.hi.2, h.lo.right⟩⟩,
   fun h => ⟨⟨h.1.hi, h.2.hi⟩, h.1.lo.and h.2.lo⟩⟩

theorem ok_all [Finite I] {G : I → Screen R} :
    (all G).Ok b A r ↔ ∀ i, (G i).Ok b A r :=
  ⟨fun h i => ⟨h.hi i, h.lo.mono fun hi => hi i⟩,
   fun h => ⟨fun i => (h i).hi, eventually_all.mpr fun i => (h i).lo⟩⟩

theorem familyOk_window {f : Hy (P → X → E)} : (window W).FamilyOk b A U f ↔ TwinFamily W b A U f :=
  ⟨fun h => ⟨h.hi, h.lo⟩, fun h => ⟨h.hi, h.lo⟩⟩

variable {r : Hy (P → R)}

theorem familyOk_pull {G : Screen S} {L : Hy (R → S)} :
    (G.pull L).FamilyOk b A U r ↔ G.FamilyOk b A U (fun p => L (r p)) :=
  ⟨fun h => ⟨h.hi, h.lo⟩, fun h => ⟨h.hi, h.lo⟩⟩

theorem familyOk_and {G H : Screen R} :
    (G.and H).FamilyOk b A U r ↔ G.FamilyOk b A U r ∧ H.FamilyOk b A U r :=
  ⟨fun h => ⟨⟨h.hi.1, h.lo.left⟩, ⟨h.hi.2, h.lo.right⟩⟩,
   fun h => ⟨⟨h.1.hi, h.2.hi⟩, h.1.lo.and h.2.lo⟩⟩

theorem familyOk_all [Finite I] {G : I → Screen R} :
    (all G).FamilyOk b A U r ↔ ∀ i, (G i).FamilyOk b A U r :=
  ⟨fun h i => ⟨h.hi i, h.lo.mono fun hi => hi i⟩,
   fun h => ⟨fun i => (h i).hi, eventually_all.mpr fun i => (h i).lo⟩⟩

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior
