module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Flexible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

/-!
# Death of relative classes

For a sheaf complex and basepoint, we use relative cochains:
kernel of the evaluation map from derived global sections to stalk,
a surjective cochain map. Thus relative classes are invariant under
quasi-isomorphism, and SESs give long exact sequences. We use
these principles elementally (Helpers).

Say the class dies if zero after pullback along some pointed finite
cover. We may check death after a stalk-QI. Then any compatible sheaf
map kills the class.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C : Sheaf X} {G : Sheaf Y} {p : CMap Y X}
  {a : A.RΓ} {x : X} {y : Y}

-- Godement inputs
lemma derives {i : ℤ} (u : A.Hom B i) (h : ∀ x, (u x).QI) : u.RΓ.QI :=
  Sheaf.Map.QI.RΓ h

lemma flab (h : A.Flabby) : A.η.Γ.QI := h.η

lemma RelCycle.derive (ha : RelCycle (A.evR (p y)) a) (u : A.Map p G) :
    RelCycle (G.evR y) (u.RΓ a) :=
  ha.map _ _ (u.evR_RΓ y)

lemma RelBoundary.derive (ha : RelBoundary (A.evR (p y)) a) (u : A.Map p G) :
    RelBoundary (G.evR y) (u.RΓ a) :=
  ha.map _ _ (u.evR_RΓ y)

lemma derived_pull (u : A.Hom B) (p : CMap Y X) (a) :
    (u.pull p).RΓ ((A.toPull p).RΓ a) = (B.toPull p).RΓ (u.RΓ a) := by
  apply Sheaf.Map.RΓ_square
  exact fun _ _ => rfl

lemma derived_adjoint (u : A.Map p G) (a) :
    u.adjoint.RΓ ((A.toPull p).RΓ a) = u.RΓ a := by
  rw [← DG.Hom.comp_apply,← Sheaf.Map.RΓ_comp]
  rfl

/-- Death after some pointed finite cover. -/
def Dies (x : X) (a : A.RΓ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (p : CMap Y X) (y : Y),
    IsFiniteCover p ∧ p y = x ∧
    RelBoundary ((A.pull p).evR y) ((A.toPull p).RΓ a)

lemma Dies.witness (h : Dies x a) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : CMap Y X) (y : Y),
      IsFiniteCover p ∧ p y = x ∧
      ∀ {G : Sheaf Y} (u : A.Map p G), RelBoundary (G.evR y) (u.RΓ a) := by
  obtain ⟨Y,_,p,y,hp,e,h⟩ := h
  exact ⟨Y,_,p,y,hp,e,fun u => derived_adjoint u a ▸ h.derive u.adjoint⟩

lemma Dies.map (h : Dies x a) (u : A.Hom B) : Dies x (u.RΓ a) := by
  obtain ⟨Y,_,p,y,hp,e,h⟩ := h
  exact ⟨Y,_,p,y,hp,e,derived_pull u p a ▸ h.derive (u.pull p)⟩

lemma Dies.via (ha : RelCycle (A.evR (p y)) a) (hp : IsFiniteCover p)
    (u : A.Map p G) (hu : ∀ y, (u y).QI) (h : RelBoundary (G.evR y) (u.RΓ a)) :
    Dies (p y) a := by
  refine ⟨Y,_,p,y,hp,rfl,
    RelBoundary.reflect (ha.derive _) (Sheaf.evR_surjective _ _)
      _ _ (u.adjoint.evR_RΓ y) (derives u.adjoint hu) (hu y) ?_⟩
  rwa [derived_adjoint]

lemma Dies.of_error {b : A.RΓ} (hb : Dies x b) (h : RelBoundary (A.evR x) (a-b)) :
    Dies x a := by
  obtain ⟨Y,_,p,y,hp,rfl,hb⟩ := hb
  exact ⟨Y,_,p,y,hp,rfl,hb.of_error (by rw [← map_sub]; exact h.derive _)⟩

lemma RelBoundary.dies (ha : RelBoundary (A.evR x) a) : Dies x a :=
  ⟨X,_,.id X,x,idCover X,rfl,ha.derive _⟩

lemma Dies.of_pull [OpenLC X] (hp : IsFiniteCover p) (y : Y)
    (h : Dies y ((A.toPull p).RΓ a)) : Dies (p y) a := by
  obtain ⟨Z,_,q,z,hq,rfl,g⟩ := h.witness
  refine ⟨Z,_,p.comp q,z,hp.comp hq,rfl,?_⟩
  have h := g ((A.toPull (p.comp q)).factor p q)
  rw [← DG.Hom.comp_apply,← Sheaf.Map.RΓ_comp] at h
  exact h

/-- All relative classes die. -/
def DiesOut (A : Sheaf X) : Prop :=
  ∀ x a, RelCycle (A.evR x) a → Dies x a

lemma DiesOut.qi (u : A.Hom B) (hu : ∀ x, (u x).QI) (h : DiesOut A) :
    DiesOut B := by
  intro x b hb
  obtain ⟨a,ha,e⟩ := hb.lift (A.evR_surjective x) (B.evR_surjective x)
    _ _ (u.evR_RΓ x) (derives _ hu) (hu x)
  exact ((h x a ha).map u).of_error e
lemma DiesOut.acyclic (h : A.Acyclic) : DiesOut A := by
  intro x a ha
  let u : A.Hom A := 0
  refine Dies.via (p := .id X) (y := x) ha (idCover X) u
    (fun x => DG.Hom.qi_of_acyclic _ (h x) (h x)) ?_
  exact ⟨0,by simp [u],map_zero _⟩

private lemma of_exact {u : A.Hom B} {v : B.Hom C} (s : Sheaf.SES u v)
    (h : DiesOut A) {b} (hb : RelCycle (B.evR x) b)
    (e : RelBoundary (C.evR x) (v.RΓ b)) : Dies x b := by
  obtain ⟨a,ha,e⟩ := hb.exact (A.evR_surjective x) _ _ _ _
    (u.evR_RΓ x) (v.evR_RΓ x)
    s.injective.RΓ (s.injective x) s.surjective.RΓ s.exact.RΓ (s.exact x) e
  exact ((h x a ha).map u).of_error e

lemma DiesOut.ses [OpenLC X] {u : A.Hom B} {v : B.Hom C} (s : Sheaf.SES u v)
    (h : DiesOut C)
    (g : ∀ {Y : Type} [TopologicalSpace Y] (p : CMap Y X),
      IsFiniteCover p → DiesOut (A.pull p)) :
    DiesOut B := by
  intro x b hb
  obtain ⟨Y,_,p,y,hp,rfl,e⟩ := h x _ (hb.derive v)
  exact .of_pull hp y (of_exact (s.pull p) (g p hp) (hb.derive _)
    (by rwa [derived_pull]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
