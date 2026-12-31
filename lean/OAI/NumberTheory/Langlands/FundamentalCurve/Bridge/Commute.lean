module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bridge.Leg.Over

/-! Motions on global forms through both legs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bridge
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] {C D E : Display k}
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]

variable {L : DisplayMap D C} {R : DisplayMap E C}
  {U : Setup D P} {V : Setup E Q} {W : Setup C Q} {φ : P ≃ₗ[ℝ] Q}
variable {s : DisplayMap D D} {t : DisplayMap E E}

def SquareWith (L : DisplayMap D C) (s : DisplayMap D D) (m : DisplayMap C C) : Prop :=
  ∀ X, L.data (s.obj X) = m.data (L.obj X)

theorem Leg.motion (h : Leg L U W φ) {m} (e : SquareWith L s m) (a : U.family.Mapping U.family s)
    (X) : (W.dec (m.obj (L.obj X))).Hom (W.dec (L.obj X)) (𝟙 _) := by
  change (W.family.dec ⟨_, m.data (L.obj X)⟩).Hom _ _
  rw [← e X]
  change ((W.family.restrict L).dec (s.obj X)).Hom ((W.family.restrict L).dec X) _
  rw [h.family]
  exact a X

theorem Joint.motion (h : Joint L R U V W φ) {m} (e : SquareWith L s m) (f : SquareWith R t m)
    (a : U.family.Mapping U.family s) (b : V.family.Mapping V.family t) :
    W.family.Mapping W.family m := by
  intro X
  rcases h.surj X with ⟨Y,rfl⟩ | ⟨Y,rfl⟩
  · exact h.left.motion e a _
  · exact h.right.motion f b _

variable [Points k]

private theorem sameAt {F : Deco.Family C} {G : Deco.Family D}
    {A B : DisplayMap D C} (a : F.Mapping G A) (b : F.Mapping G B)
    (e : ∀ X, A.data X = B.data X)
    (x) : a.gpull x = b.gpull x := by
  ext X
  rw [Deco.Family.Mapping.gpull_app, Deco.Family.Mapping.gpull_app]
  suffices ∀ {y z : C.Obj X.base} (p : (F.dec ⟨_,y⟩).Hom (G.dec X) (𝟙 _))
      (q : (F.dec ⟨_,z⟩).Hom (G.dec X) (𝟙 _)), y = z →
      p.omap (x.app ⟨_,y⟩) = q.omap (x.app ⟨_,z⟩) from
    this (a X) (b X) (e X)
  rintro _ _ _ _ rfl
  rfl

theorem Leg.comm (h : Leg L U W φ) {m} (e : SquareWith L s m)
    (a : U.family.Mapping U.family s) (b : W.family.Mapping W.family m) (x) :
    a.gpull (h.pull.gpull x) = h.pull.gpull (b.gpull x) := by
  rw [Deco.Family.Mapping.gpull_comp, Deco.Family.Mapping.gpull_comp]
  exact sameAt (h.pull.thenMap a) (b.thenMap h.pull) e _


namespace Joint

variable [IsSite C] [IsSite D] [IsSite E] [HaveOmega k]
variable (h : Joint L R U V W φ)

/-- Canonical pairing of global form spaces across the comparison. -/
def cross : Γₘ U.family.O ≃ₗ[ℂ] Γₘ V.family.O :=
  have := h.good
  (LinearEquiv.ofBijective h.left.pull.gpull h.left.bijective).symm.trans
    (LinearEquiv.ofBijective h.right.pull.gpull h.right.bijective)

theorem cross_pull (x) : h.cross (h.left.pull.gpull x) = h.right.pull.gpull x := by
  have := h.good
  exact congrArg h.right.pull.gpull ((LinearEquiv.ofBijective _ h.left.bijective).symm_apply_apply x)

theorem cross_motion (e : Moves L R s t)
    (a : U.family.Mapping U.family s) (b : V.family.Mapping V.family t) (x) :
    h.cross (a.gpull x) = b.gpull (h.cross x) := by
  have := h.good
  obtain ⟨m,l,r⟩ := e
  obtain ⟨y,rfl⟩ := h.left.bijective.2 x
  have c := h.motion (s := s) (t := t) (m := m) l r a b
  rw [h.left.comm (m := m) l a c, cross_pull, cross_pull, h.right.comm (m := m) r b c]


variable [U.Good] [V.Good]

theorem square (x p) :
    U.SquareLifts x p ↔ V.SquareLifts (h.cross x) (φ p) := by
  have := h.good
  obtain ⟨y,rfl⟩ := h.left.bijective.2 x
  rw [cross_pull]
  have := h.left.square (x := y) (p := φ p)
  rw [φ.symm_apply_apply] at this
  exact this.symm.trans h.right.square

