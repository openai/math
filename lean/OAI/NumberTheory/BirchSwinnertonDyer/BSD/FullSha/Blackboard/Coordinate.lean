module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Series

/-!
# Coordinates cutting out the identity
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open BSD.Common

namespace Sketch.Pins

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {n g : ℕ} {M : Sketch O n} (P : M.Pins g)
variable {i : O →+* R} {i' : O →+* S}
variable [IsLocalRing R] [IsLocalRing S]

def first : Fin P.r := ⟨0,P.pos⟩

/-- The projection coordinates are defined on an open neighborhood of 0,
translating by the first pin. -/
def Here (x : M.G.pt i) : Prop :=
  M.Frame (i ∘ P.f none) (x + P.atPt i P.first)

def coord (x : M.G.pt i) (j : Fin g) : R :=
  M.ratio (i ∘ P.f (some j)) (i ∘ P.f none) (x + P.atPt i P.first)

variable {P} {x : M.G.pt i}

omit [IsLocalRing R] [IsLocalRing S] in
lemma Here.map (hx : P.Here x) (f : R →+* S) (h : f.comp i = i') :
    P.Here (M.G.map f h x) := by
  subst i'
  have := Frame.map hx f rfl
  rw [map_add,map_atPt] at this
  exact this

lemma map_coord (hx : P.Here x) (f : R →+* S) (h : f.comp i = i') (j : Fin g) :
    f (P.coord x j) = P.coord (M.G.map f h x) j := by
  subst i'
  rw [coord,map_ratio hx f rfl,map_add,map_atPt]
  rfl


lemma here_coord_zero_iff :
    (P.Here x ∧ P.coord x = 0) ↔
    ∃ j, x + P.atPt i P.first = P.atPt i j := by
  obtain ⟨a, ha⟩ := M.exists_coords (x + P.atPt i P.first)
  change _ ↔ ∃ j, _ = M.G.map i rfl (P.W j)
  rw [← P.cut _ _ a ha]
  constructor
  · rintro ⟨hx,hx'⟩
    refine ⟨ha.frame_iff.mp hx, fun j => ?_⟩
    rw [← ratio_mul hx ha]
    change P.coord x j * _ = _
    rw [hx',Pi.zero_apply,zero_mul]
  · rintro ⟨u,hu⟩
    have hx := ha.frame_iff.mpr u
    refine ⟨hx, funext fun j => ?_⟩
    apply u.mul_right_cancel
    rw [coord,ratio_mul hx ha,hu,Pi.zero_apply,zero_mul]

variable (P) (i)

lemma here_zero : P.Here (0 : M.G.pt i) :=
  (here_coord_zero_iff.mpr ⟨_, zero_add _⟩).1

lemma coord_zero : P.coord (0 : M.G.pt i) = 0 :=
  (here_coord_zero_iff.mpr ⟨_, zero_add _⟩).2

open MvPowerSeries

structure IsDelta (y : M.G.pt ((C (σ := Fin g)).comp i)) : Prop where
  here : P.Here y
  eqn : P.coord y = X
  center : M.G.map constantCoeff (show constantCoeff.comp (C.comp i) = i by ext; simp) y = 0


lemma here_of_zero {i : O →+* R} (x : M.G.pt i) (f : R →+* S) [IsLocalHom f]
    (hx : M.G.map (g := f.comp i) f rfl x = 0) : P.Here x := by
  apply (frame_map_iff f rfl).mp
  rw [map_add,hx,map_atPt]
  exact P.here_zero _

end Sketch.Pins

scoped instance {σ R : Type} [CommRing R] :
    IsLocalHom (MvPowerSeries.constantCoeff (R := R) (σ := σ)) :=
  ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.mpr⟩

scoped instance {R : Type} [CommRing R] :
    IsLocalHom (PowerSeries.constantCoeff (R := R)) :=
  ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.mpr⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
