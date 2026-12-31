module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Pace

/-!
# After an angle choice

In each Era year, choose a vertical stage angle; then sample
with pace. Ask for a literal branch over the angles (on an
arbitrary index layout), to use the vertical specialization
laws and still leave room for further width sampling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj

open Cyc Filter

variable {p : ℕ} [Fact p.Prime] {J I I' K : Type} [Finite J]

def AfterAngle (U : UFrame I) (x : J) (k : I → J → ℤ) (t : I → ℝ) (z : I → Pt p)
    (A : UFrame K) (ζ : I → K) : Prop :=
  ∃ f : A.Branch U, f.base = ζ ∧ ∀ᶠ a in A.f, Pace (f.over a) x k t z

namespace AfterAngle

section
variable {U : UFrame I} {x : J} {k : I → J → ℤ} {t : I → ℝ} {z : I → Pt p}
  {V : UFrame I'} {A : UFrame K} {ζ : I → K}

lemma pace (h : AfterAngle U x k t z A ζ) : Pace U x k t z := by
  obtain ⟨b,_,hp⟩ := h
  exact .of_branch b hp

lemma tendsto (h : AfterAngle U x k t z A ζ) : Tendsto ζ U.f A.f := by
  obtain ⟨b,rfl,_⟩ := h
  exact b.tendsto

lemma post (h : AfterAngle U x k t z A ζ) (b : U.Branch V) :
    AfterAngle V x (k ∘ b.base) (t ∘ b.base) (z ∘ b.base) A (ζ ∘ b.base) := by
  obtain ⟨f,rfl,hp⟩ := h
  exact ⟨f.trans b, rfl, hp.mono fun _ ha => ha.reindex (b.tendsto_after _)⟩

lemma of_trans (a : A.Branch V) (b : V.Branch U)
    (hp : ∀ᶠ i in V.f, Pace (b.over i) x k t z) :
    AfterAngle U x k t z A (a.base ∘ b.base) := by
  refine ⟨a.trans b,rfl,?_⟩
  filter_upwards [a.eventually_iff.mp hp] with i hi
  intro P hP
  exact (a.eventually_trans_iff b).mpr (hi.mono fun _ hj => hj _ hP)

/-- Replay the angle at a prefix, before a branch supplying pace.
Typical use: `c` sends the year to its angle; then `b` issues a
whole new vertical timing after that. -/
lemma over {I'' : Type} {W : UFrame I''}
    (c : W.Branch V) (b : V.Branch U) (i : I'') (η : I' → K)
    (he : ∃ f : A.Branch (c.over i), f.base = η)
    (hp : ∀ᶠ j in (c.over i).f, Pace (b.over j) x k t z) :
    AfterAngle ((c.trans b).over i) x k t z A (η ∘ b.base) := by
  obtain ⟨f,rfl⟩ := he
  let b' : (c.over i).Branch ((c.trans b).over i) :=
    ⟨b.base,b.over,b.back,.rfl⟩
  exact .of_trans f b' hp
end

end AfterAngle

namespace AddAngle

abbrev Index (I K : Type) := Sigma fun _ : I => K
abbrev frame (U : UFrame I) (A : UFrame K) : UFrame (Index I K) :=
  U.bind (fun _ => A)
abbrev branch (U : UFrame I) (A : UFrame K) : U.Branch (frame U A) :=
  .left _ _

lemma projects (U : UFrame I) (A : UFrame K) (i : I) :
    ∃ f : A.Branch ((branch U A).over i), f.base = Sigma.snd :=
  ⟨⟨Sigma.snd, fun a => ⟨pure ⟨i,a⟩⟩, fun _ => rfl, .rfl⟩, rfl⟩

abbrev remap (f : I' → I) (x : Index I' K) : Index I K := ⟨f x.1,x.2⟩

lemma bridges (U : UFrame I) (V : UFrame I') (A : UFrame K) (f : I' → I) :
    (branch U A).Bridges (branch V A) f (remap f) :=
  .left (fun _ => A) (fun _ => A) f (g := fun _ => id) (fun _ => tendsto_id)

lemma bridges_to {U : UFrame I} {V : UFrame I'} {A : UFrame K}
    (b : U.Branch V) (ζ : I' → K) (h : ∀ i, Tendsto ζ (b.over i).f A.f) :
    (branch U A).Bridges b id (fun j => ⟨b.base j, ζ j⟩) where
  base _ := rfl
  traces i := by
    intro s hs
    change ∀ᶠ θ in A.f, Sigma.mk i θ ∈ s at hs
    show ∀ᶠ j in _, Sigma.mk (b.base j) (ζ j) ∈ s
    filter_upwards [(h i).eventually hs,b.back i] with j hj e
    rw [e]; exact hj

variable (p) (x : J) (U : UFrame I) (A : UFrame K)
  (ν : Index I K → Multiplier)

abbrev path : U.Branch (VTraj.frame p x (frame U A) ν) :=
  (branch U A).trans (after _ _ _ _)

lemma path_angle (i : I) :
    AfterAngle ((path p x U A ν).over i) x lag (Q ν) z A (Sigma.snd ∘ root) :=
  .over _ _ _ _ (projects U A i) (.of_forall (pace p x _ ν))

lemma bridges_path (V : UFrame I') (f : I' → I) :
    (path p x U A ν).Bridges (path p x V A (ν ∘ remap f)) f (map (remap f)) :=
  (bridges U V A f).seq (VTraj.bridges ..)

end AddAngle

variable (p) {U : UFrame I} {V : UFrame I'}

/-- Insert an arbitrary branch between angle and lag timing.
Comparison map drops this extra part. -/
lemma bridges_insert (x : J) (b : U.Branch V) (ν : I → Multiplier) :
    (after p x U ν).Bridges (b.trans (after p x V (ν ∘ b.base))) id (map b.base) := by
  have h : (UFrame.Branch.id U).Bridges b id b.base := by
    refine ⟨fun _ => rfl, ?_⟩
    intro i s hi
    change i ∈ s at hi
    show ∀ᶠ j in _, b.base j ∈ s
    filter_upwards [b.back i] with j hj using hj.symm ▸ hi
  simpa only [UFrame.Branch.id_trans] using h.seq (bridges p x U V b.base ν)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj
