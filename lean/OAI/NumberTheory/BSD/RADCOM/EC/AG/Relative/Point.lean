module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Around

/-!
# Ring-valued points in relative geometry

From a grid of LR-valued points we get a point over the product ring.
It specializes under grid maps as expected.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}

/-- Like `LR.induction_self`, for a family of LR. -/
@[elab_as_elim]
theorem LR.induction_familySelf {motive : (ι → LR A) → Prop}
    (step : ∀ (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]
      (φ : ∀ i, A →+* R i), motive (fun i => (LR.self (R i)).restrict (φ i)))
    (R : ι → LR A) : motive R := by
  have h := step (fun i => R i) (fun i => algebraMap A (R i))
  simp_rw [LR.self_restrict_eq] at h
  exact h

namespace Grid

/-- Canonical grid map into a test ring over the product. -/
def up (R : ι → LR A) (S : LR (∀ i, R i)) :
    Grid R (S.restrict (algebraMap A (∀ i, R i))) :=
  ⟨algebraMap _ S, fun _ => rfl⟩

/-- Grid map with induced structure on the target. -/
abbrev ofRingHom (R : ι → LR A) [IsLocalRing S] (f : (∀ i, R i) →+* S) :=
  up R ((LR.self S).restrict f)

/-- Reduce to target `self`, restricted along the underlying ring map. -/
@[elab_as_elim]
theorem induction_ringHom {R : ι → LR A} {motive : ∀ S, Grid R S → Prop}
    (step : ∀ (S : Type) [CommRing S] [IsLocalRing S] (f : (∀ i, R i) →+* S),
      motive _ (ofRingHom R f))
    (S : LR A) (f : Grid R S) : motive S f := by
  induction S using LR.induction_self with
  | step S φ =>
    suffices aux : ∀ (g : (∀ i, R i) →+* S) (h : ∀ a, g (algebraMap A _ a) = φ a),
        motive _ (show Grid R ((LR.self S).restrict φ) from ⟨g, h⟩) from
      aux f.toRingHom f.commutes
    clear f
    intro g h
    have e : φ = g.comp (algebraMap A _) := RingHom.ext fun a => (h a).symm
    subst φ
    exact step S g

/-- Functoriality of the canonical grid map. -/
lemma thenMap_up (R : ι → LR A) {S : κ → LR (∀ i, R i)} {T : LR (∀ i, R i)}
    (g : Grid S T) :
    thenMap (fun j => up R (S j)) (g.restrict (algebraMap A _)) = up R T :=
  AlgHom.ext fun a => g.commutes a

end Grid

namespace FiberPt

/-- Test at a local algebra. -/
def test (q : FiberPt Y R) (S : LR R) : Y (S.restrict q.φ) :=
  q.y.app (R := S) ()

lemma map_test (q : FiberPt Y R) {S : ι → LR R} {T} (g : Grid S T) :
    Y.map (g.restrict q.φ) (fun i => q.test (S i)) = q.test T :=
  (q.y.natural g (fun _ => ())).symm

/-- A single LR-point spread out. -/
def of {R} (x : Y R) : FiberPt Y R :=
  ⟨algebraMap A R, around x⟩

lemma of_post (g : Y ⟶ X) {R} (x : Y R) :
    (of x).post g = of (g x) :=
  congrArg (FiberPt.mk (algebraMap A R)) (around_map g x).symm

lemma of_value [IsLocalRing R] (q : FiberPt Y R) :
    of (q.test (LR.self R)) = q :=
  congrArg (FiberPt.mk q.φ) (ofValue_value q.y)

lemma of_test (q : FiberPt Y R) (S : LR R) :
    q.map (algebraMap R S) = of (q.test S) := by
  induction S using LR.induction_self with
  | step S f =>
    exact (of_value (q.map f)).symm

/-- A grid spread out. -/
def grid {R : ι → LR A} (x : ∀ i, Y (R i)) : FiberPt Y (∀ i, R i) where
  φ := algebraMap A _
  y := {
    app {S} _ := Y.map (.up R S) x
    natural := by
      intro κ S T g _
      change Y.map (.up R T) x = _
      rw [← Grid.thenMap_up R g, map_thenMap]
      rfl
  }

lemma grid_test (q : FiberPt Y R) (S : ι → LR R) :
    q.map (algebraMap R (∀ i, S i)) = grid (fun i => q.test (S i)) := by
  refine congrArg (FiberPt.mk _) (Hom.ext _ _ ?_)
  intro P _
  exact (q.map_test (.up S P)).symm

section

variable {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]

def pi (q : ∀ i, FiberPt Y (R i)) : FiberPt Y (∀ i, R i) :=
  grid fun i => (q i).test (LR.self _)

lemma pi_proj (q : FiberPt Y (∀ i, R i)) :
    pi (fun i => q.map (Pi.evalRingHom R i)) = q :=
  (q.grid_test (fun i => (LR.self (R i)).restrict (Pi.evalRingHom R i))).symm

lemma pi_ext {q p : FiberPt Y (∀ i, R i)}
    (h : ∀ i, q.map (Pi.evalRingHom R i) = p.map (Pi.evalRingHom R i)) :
    q = p := by
  rw [← q.pi_proj, ← p.pi_proj]
  exact congrArg pi (funext h)

end

section

variable {R : ι → LR A} (x : ∀ i, Y (R i))

lemma grid_post (g : Y ⟶ X) :
    (grid x).post g = grid (fun i => g (x i)) :=
  congrArg (FiberPt.mk _) (Hom.ext _ _ fun {S} _ => g.natural (.up R S) x)

lemma grid_map {S} (f : Grid R S) :
    (grid x).map f.toRingHom = of (Y.map f x) := by
  induction S, f using Grid.induction_ringHom with
  | step S f =>
    exact (of_value ((grid x).map f)).symm

lemma grid_proj (i : ι) :
    (grid x).map (Grid.proj R i).toRingHom = of (x i) := by
  rw [grid_map, map_proj]

lemma grid_map_pi {S : κ → LR A} (f : ∀ j, Grid R (S j)) :
    (grid x).map (AlgHom.pi f).toRingHom = grid (fun j => Y.map (f j) x) :=
  pi_ext fun j =>
    (grid_map x (f j)).trans (grid_proj (fun j => Y.map (f j) x) j).symm

end

end FiberPt

end OAI.NumberTheory.BSD.RADCOM.AG
