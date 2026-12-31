module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPrint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Look

/-!
# Aimed currencies on the main palette
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open AbsPlan _root_.CategoryTheory

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {X : Col → g.clock.Color}


abbrev ray (d : Donor K) (l r : Fold g.d.Leg) (X : Col → g.clock.Color) : Ray g d :=
  ⟨l,r,X⟩

/-- Licensed salaried aims. -/
structure Aim (d : Donor K) (l r : Fold g.d.Leg) (X : Col → g.clock.Color)
    (p : AbsPlan g K) (R : RGov g K L) (n : ℕ) (x : Palette g.clock mainU)
    (i : R.Pad mainU) : Prop extends R.Salaried p n x i where
  here : (ray d l r X).Here p mainU x.toRamp

lemma stand (h : R.Salaried p n x i) : p.Stand R x.toRamp i :=
  ⟨⟨h.pal.eligible,h.ok⟩,h.apt⟩

variable {l r : Fold g.d.Leg}

lemma Aim.look (h : Aim d l r X p R n x i) :
    Look (ray d l r X) p R n x.toRamp i :=
  ⟨stand h.toSalaried,h.here,h.pal.slots⟩

lemma aim (h : R.Salaried p n x i)
    (mem : (⟨d,l,r⟩ : Visit g K) ∈ p.visits) (s : Still x.toRamp mainU X) :
    Aim d l r X p R n x i :=
  ⟨h,mem,s⟩

lemma aim_wall {v : Vista g K} (h : R.Salaried (v.wall d l r) n x i)
    (s : Still x.toRamp mainU X) : Aim d l r X (v.wall d l r) R n x i :=
  aim h (visits_mem List.mem_cons_self) s

lemma canon (h : R.Salaried p n x i) : Still x.toRamp mainU (colors x.toRamp mainU) :=
  still (stand h).eligible

def slot (x : Palette g.clock mainU) :=
  Classical.epsilon (fun n => x.shape.slots = {n})

lemma slot_eq (h : R.Salaried p n x i) : slot x = n := by
  have e : x.shape.slots = {slot x} :=
    Classical.epsilon_spec (show ∃ n, x.shape.slots = {n} from ⟨_, h.pal.slots⟩)
  simpa using e.symm.trans h.pal.slots

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
