module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step.StepStalk
public import OAI.NumberTheory.Langlands.AG.InvSystem.System

/-! # Coefficients over an inverse system -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory NumberTheory.Langlands.AG

variable {ι : Type} [Preorder ι] {S : Site}

structure Stage (s : InvSystem ℤ ι) where
  A (i : ι) : Coeff (s.obj i)
  τ {i j} (a : i ≤ j) : ((A i).pull (s.map a)).Hom (A j)
  refl (i : ι) : Step.mk _ (τ (le_refl i)) = Step.unit (A i)
  comp {i j k} (a : i ≤ j) (b : j ≤ k) :
    (Step.mk (A := A i) _ (τ a)).next ⟨_, τ b⟩ = ⟨_, τ (a.trans b)⟩

namespace Stage

variable {s : InvSystem ℤ ι} (d : Stage s) {i j k : ι}

abbrev step (a : i ≤ j) : (d.A i).Step (d.A j) := ⟨_, d.τ a⟩

structure Hom (d' : Stage s) where
  f (i : ι) : (d.A i).Hom (d'.A i)
  sq {i j : ι} (a : i ≤ j) : (f j).comp (d.τ a) = (d'.τ a).comp ((f i).pull _)

variable {L : Spc}

structure CoCone (π : ∀ i, L ⟶ s.obj i) (D : Coeff L) where
  leg (i : ι) : ((d.A i).pull (π i)).Hom D
  comm {i j : ι} (a : i ≤ j) : (d.step a).next ⟨_,leg j⟩ = ⟨_, leg i⟩

variable {π : ∀ i, L ⟶ s.obj i} {D : Coeff L}
  (h : s.IsLimit π) (p : S.Pt L) (n : ℕ)

abbrev germs (π : ∀ i, L ⟶ s.obj i) (p : S.Pt L) (n : ℕ) (i : ι) : Ab :=
  ((d.A i).H n).stalk S (p.x ≫ π i)

include h in
def jump (a : i ≤ j) : d.germs π p n i →+ d.germs π p n j :=
  (d.step a).germMap S (congrArg (p.x ≫ ·) (h.comm a)) n

lemma jump_jump (a : i ≤ j) (b : j ≤ k) (x) :
    d.jump h p n b (d.jump h p n a x) = d.jump h p n (a.trans b) x := by
  simp only [jump]
  rw [Step.germMap_germMap, Step.germMap_congr _ (d.comp a b)]

variable {d} (c : d.CoCone π D)

namespace CoCone

abbrev endStep (i : ι) : (d.A i).Step D := ⟨_, c.leg i⟩

def endJump (i : ι) : d.germs π p n i →+ (D.H n).stalk S p.x :=
  (c.endStep i).germMap S rfl n

lemma endJump_jump (a : i ≤ j) (x) :
    c.endJump p n j (d.jump h p n a x) = c.endJump p n i x := by
  simp only [endJump, jump]
  rw [Step.germMap_germMap, Step.germMap_congr _ (c.comm a)]

def detects : Prop :=
  ∀ i x, c.endJump p n i x = 0 → ∃ j, ∃ a : i ≤ j, d.jump h p n a x = 0

def reaches : Prop :=
  ∀ z, ∃ i x, c.endJump p n i x = z

def global : Prop :=
  Colim (fun a => (d.step (leOfHom a)).run.H n) (fun i => (c.endStep i).run.H n)

end CoCone

namespace Hom

variable {d' : Stage s} (t : d.Hom d')

lemma sq_step (a : i ≤ j) :
    (d.step a).next (.ofHom (t.f j)) = (Step.ofHom (t.f i)).next (d'.step a) :=
  congrArg (Step.mk _) (t.sq a)

end Hom

end Stage
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
