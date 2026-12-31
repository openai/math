module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet

/-!
# Jet control

We speak of a family *controlling* k-jets (or pairs thereof) if it realizes
every such jet (or pair) exactly. The families of interest generally consist
of first variations of graphs, in particular edges on the sphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open Filter Topology
open scoped ContDiff

variable {E F P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The family `a` controls k-jets at x. -/
def Single (k : ℕ) (a : P → E → ℝ) (x : E) : Prop :=
  ∀ f, ContDiffAt ℝ k f x → ∃ p, EqJet k (a p) f x

/-- Control of pairs (allow different charts/representations). -/
def Paired (k : ℕ) (a : P → E → ℝ) (x : E) (b : P → F → ℝ) (y : F) : Prop :=
  ∀ f, ContDiffAt ℝ k f x → ∀ g, ContDiffAt ℝ k g y → ∃ p, EqJet k (a p) f x ∧ EqJet k (b p) g y

/-- Chart view of a spherical family. Ambient representation `a`;
this definition never reads its values off the unit sphere. -/
noncomputable def view (a : P → V 3 → ℝ) (i : Bool) (p : P) (x : V 2) : ℝ :=
  a p (sph.param i x)

/-- Single and paired control on the sphere, tested in standard charts. -/
structure OnSphere (k l : ℕ) (a : P → V 3 → ℝ) : Prop where
  single (i x) : Single k (view a i) x
  paired (i x j y) : sph.param i x ≠ sph.param j y → Paired l (view a i) x (view a j) y

/-- A reduction lets us *transport* control through presentations of
the families; see `Single.transfer`, `Paired.transfer`. E.g.,
take a known family `a`, pull back along a smooth immersion and
multiply by a nonzero factor to get the new family `b`;
`transform` constructs a reduction. -/
def Reduction (k : ℕ) (r : P → Q) (a : P → E → ℝ) (x : E)
    (b : Q → F → ℝ) (y : F) : Prop :=
  ∀ g, ContDiffAt ℝ k g y → ∃ f, ContDiffAt ℝ k f x ∧ ∀ p, EqJet k (a p) f x →
    EqJet k (b (r p)) g y

variable {k : ℕ} {r : P → Q} {a : P → E → ℝ} {b : Q → F → ℝ} {x : E} {y : F}

theorem Single.transfer (h : Single k a x) (h₁ : Reduction k r a x b y) :
    Single k b y := by
  intro g hg
  obtain ⟨f, hf, H⟩ := h₁ g hg
  obtain ⟨p, hp⟩ := h f hf
  exact ⟨_, H p hp⟩

theorem Paired.transfer {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {a' : P → E' → ℝ} {b' : Q → F' → ℝ} {x' : E'} {y' : F'}
    (h : Paired k a x a' x')
    (h₁ : Reduction k r a x b y) (h₂ : Reduction k r a' x' b' y') :
    Paired k b y b' y' := by
  intro g hg g' hg'
  obtain ⟨f, hf, H⟩ := h₁ g hg
  obtain ⟨f', hf', H'⟩ := h₂ g' hg'
  obtain ⟨p, hp, hp'⟩ := h f hf f' hf'
  exact ⟨_, H p hp, H' p hp'⟩

theorem transform {u : F → ℝ} {s : F → E} {t : E → F}
    (hu : ContDiffAt ℝ k u y) (hn : u y ≠ 0) (hs : ContDiffAt ℝ k s y)
    (h0 : s y = x) (ht : ContDiffAt ℝ k t x) (hleft : ∀ᶠ z in 𝓝 y, t (s z) = z)
    (he : ∀ p, b (r p) =ᶠ[𝓝 y] fun z => u z * a p (s z)) :
    Reduction k r a x b y := by
  subst x
  intro g hg
  have hdiv : ContDiffAt ℝ k (fun z => g z / u z) (t (s y)) := by
    rw [hleft.self_of_nhds]
    exact hg.div hu hn
  refine ⟨_, hdiv.comp _ ht, fun p hp => ?_⟩
  refine ((EqJet.refl hu).mul (hp.comp (EqJet.refl hs))).congr (he p) ?_
  filter_upwards [hleft, hu.continuousAt.eventually_ne hn] with z hz hnz
  dsimp only [Function.comp_apply]
  rw [hz, mul_div_cancel₀ _ hnz]

section lower

open SmoothBranching.Taylor
variable {d e k' : ℕ} {u : V d} {u' : V e}

theorem lift {f : V d → ℝ} (l : ℕ∞ω) (hf : ContDiffAt ℝ k f u) :
    ∃ g, ContDiffAt ℝ l g u ∧ EqJet k g f u := by
  have h : ContDiffAt ℝ k (fun z => f (u + z)) 0 := by
    exact (show ContDiffAt ℝ k f (u + 0) by simpa using hf).comp _
      (contDiffAt_const.add contDiffAt_id)
  refine ⟨fun z => cut k (fun y => f (u + y)) (z - u),
    isPoly_cut.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const), EqJet.of_center ?_⟩
  simpa only [add_sub_cancel_left] using (EqJet.cut h).symm

theorem Single.lower {c : P → V d → ℝ} (h : Single k c u) (hk : k' ≤ k) :
    Single k' c u := by
  intro f hf
  obtain ⟨_, hg, he⟩ := lift k hf
  obtain ⟨p, hp⟩ := h _ hg
  exact ⟨p, (hp.of_le hk).trans he⟩

theorem Paired.lower {c : P → V d → ℝ} {c' : P → V e → ℝ}
    (h : Paired k c u c' u') (hk : k' ≤ k) : Paired k' c u c' u' := by
  intro f hf f' hf'
  obtain ⟨_, hg, he⟩ := lift k hf
  obtain ⟨_, hg', he'⟩ := lift k hf'
  obtain ⟨p, hp, hp'⟩ := h _ hg _ hg'
  exact ⟨p, (hp.of_le hk).trans he, (hp'.of_le hk).trans he'⟩

end lower

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl
