module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Outer
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith

/-!
# Safe application of a joint formula

`NCGuard` is a single condition to check, via fiberwise limits,
that a joint formula (possibly indexed by a discrete branch)
can be used:

* for estimates, via `.tame`, and
* for prediction, via `.cheap`.

A special case for a fixed formula, with no branches, is `NCFixed`.

The point is compactness **per design** in the region of applicability
(analytic, NC germs), including keeping the discrete index in a finite
set per design. In particular, this does not require a single algorithm
uniform across infinitely many branches. Still, for prediction, of
course we have to compute which branch to use!
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter Set Topology NC

variable {α κ B E F : Type} {l : Filter α} {S : Late κ α}
variable {o : α → κ} {a : α → ℝ} {b : α → B}

private theorem fixed_design (ho : S.proj =ᶠ[S.l] o) :
    ∀ᶠ k in S.outer, ∀ᶠ i in S.fiber k, o i = k :=
  (S.eventually_l.mp ho).mono fun k hk => ((S.proj_ok k).and hk).mono fun _ h =>
    h.2.symm.trans h.1

private theorem finite_choices (ho : S.proj =ᶠ[S.l] o)
    (h : ∀ᶠ u in fibers S.l o, ∃ c, ∀ᶠ i in u.2, b i = c) :
    S.FiniteChoices b := by
  let T := {s : Set B // s.Finite}
  have : Nonempty T := ⟨∅, finite_empty⟩
  obtain ⟨f, hf⟩ := (transfer_directed (fun _ (s : T) i => b i ∈ s.1)
    (fun _ s t => ⟨⟨_, s.2.union t.2⟩, fun _ => Or.inl, fun _ => Or.inr⟩)).mp
     (h.mono fun _ ⟨c, hc⟩ => ⟨⟨_, finite_singleton c⟩, hc⟩)
  filter_upwards [fixed_design ho, S.eventually_l.mp hf] with k hok hk
  exact ⟨_, (f k).2, (hok.and hk).mono fun _ hi => hi.1 ▸ hi.2⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable {x : α → E}

private theorem cheap_fiber (ho : S.proj =ᶠ[S.l] o) (hx : Cheap S x) (f : κ → E → F)
    (h : ∀ᶠ u in fibers S.l o, ∃ y, Tendsto x u.2 (𝓝 y) ∧ NCAt (f u.1) y) :
    Cheap S (fun i => f (S.proj i) (x i)) := by
  have := Coord.finiteDimensional E
  have hc : OuterCompact S.l o x (fun k => {y | NCAt (f k) y}) :=
    .of_lim (h.mono fun _ ⟨y, hy, hf⟩ => ⟨y, hy, hf.eventually⟩)
  obtain ⟨K, hK, h⟩ := hc
  apply hx.post_fiber_compact
  filter_upwards [fixed_design ho, S.eventually_l.mp h] with k hok hk
  refine (Three.Lands.of_mem (hK k).1 ?_).mono (hK k).2
  exact (hok.and hk).mono fun _ hi => hi.1 ▸ hi.2

@[expose] def NCGuard (l : Filter α) (o : α → κ) (b : α → B) (x : α → E)
    (f : B → E → F) : Prop :=
  ∀ᶠ u in fibers l o, ∃ c y, (∀ᶠ i in u.2, b i = c) ∧ Tendsto x u.2 (𝓝 y) ∧ NCAt (f c) y

@[expose] def NCFixed (l : Filter α) (o : α → κ) (x : α → E) (f : E → F) : Prop :=
  ∀ᶠ u in fibers l o, ∃ y, Tendsto x u.2 (𝓝 y) ∧ NCAt f y

variable {n : ℕ}

namespace NCGuard
variable {f : B → E → F}

@[elab_without_expected_type]
theorem tame (h : NCGuard l o b x f) (ha : Above l o a) :
    Tame n l a x (fun i => f (b i)) :=
  have := Coord.finiteDimensional F
  .of_lim ha (h.mono fun _ ⟨c, y, hc, hy, hf⟩ =>
    ⟨y, f c, hy, hf.analyticAt.contDiffAt, hc.mono fun _ => congrArg f⟩)

private theorem filter_mono (h : NCGuard l o b x f) {l'} (hle : l' ≤ l) :
    NCGuard l' o b x f := by
  obtain ⟨g, hF, h⟩ := eventually_fibers.mp h
  exact eventually_fibers.mpr ⟨g, fun _ hp => (hF _ hp).filter_mono hle, h⟩

@[elab_without_expected_type]
theorem cheap [Nonempty B] [Encode B] (h : NCGuard S.l o b x f)
    (ho : S.proj =ᶠ[S.l] o) (hb : Free S b) (hx : Cheap S x) :
    Cheap S (fun i => f (b i) (x i)) := by
  apply Cheap.freeze hb (finite_choices ho (h.mono fun _ ⟨c, _, hc, _⟩ => ⟨c, hc⟩))
  intro j
  let T := S.on {i | b i = j (S.proj i)}
  have ht : T.l ≤ S.l := by unfold T; rw [Late.l_on]; exact inf_le_left
  have hto : T.proj =ᶠ[T.l] o := ho.filter_mono ht
  have hj : ∀ᶠ i in T.l, b i = j (T.proj i) := by
    unfold T
    rw [Late.l_on]
    exact mem_inf_of_right (mem_principal_self _)
  refine (cheap_fiber hto (hx.on _) (f ∘ j) ?_).congr
    (hj.mono fun i hi => congrArg (fun z => f z (x i)) hi.symm)
  filter_upwards [h.filter_mono ht, fibers_self T.l o, fibers_eventually o (hj.and hto)]
    with u hu ho hj
  obtain ⟨c, y, hc, hy, hf⟩ := hu
  obtain ⟨i, hc, ho, hj, he⟩ := (hc.and (ho.and hj)).exists
  rw [← hc, hj, he, ho] at hf
  exact ⟨y, hy, hf⟩

end NCGuard

namespace NCFixed
variable {f : E → F}

@[elab_without_expected_type]
theorem tame (h : NCFixed l o x f) (ha : Above l o a) :
    Tame n l a x (fun _ => f) :=
  have := Coord.finiteDimensional F
  .of_lim ha (h.mono fun _ ⟨y, hy, hf⟩ =>
    ⟨y, f, hy, hf.analyticAt.contDiffAt, Eventually.of_forall fun _ => rfl⟩)

@[elab_without_expected_type]
theorem cheap (h : NCFixed S.l o x f) (ho : S.proj =ᶠ[S.l] o) (hx : Cheap S x) :
    Cheap S (fun i => f (x i)) :=
  cheap_fiber ho hx (fun _ => f) h

end NCFixed

end OAI.MathematicalPhysics.NewtonianGravity.One
