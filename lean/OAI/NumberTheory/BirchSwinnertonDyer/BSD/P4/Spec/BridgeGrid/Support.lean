module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Volumes.Haar

/-!
# Adapter for finite supports
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid

open _root_.CategoryTheory CategoryTheory Probe.RAb Filter
open scoped ENNReal

open P3 Vol Paired
open BSDSpec.Ports Appendix
open P3.Volumes

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
variable (q : B.Privacy) (𝕜 : Type) [RCLike 𝕜]

abbrev torsion : Torsion (gBoard q 𝕜) where
  τ G := Dyad.τ (back q G)
  L := Dyad.L

variable {𝕜}

lemma torsion_τ (X : Pair (Ban 𝕜 P) (ZMod 2)) :
    (torsion q 𝕜).τ (gGrid q X) = Dyad.τ X := rfl

variable {W : Type} {X Y : W → Ban 𝕜 P}

lemma tight_spec (f : ∀ i, X i ⟶ Y i) :
    Tight (B := gBoard q 𝕜) f ↔ Dyad.Tight f :=
  Dyad.tight_iff.symm

variable {q} in
abbrev fromFence (A : Fence (B := gBoard q 𝕜) Y) : Dyad.Fence Y where
  obj := A.obj
  arrow := A.inc
  bound := by
    obtain ⟨p, h₀, h, b⟩ := A.bound
    exact ⟨⟨p, h₀, h⟩, b⟩

variable {q} in
lemma fromFence_isometric (A : Fence (B := gBoard q 𝕜) Y) :
    (fromFence A).Isometric :=
  fun i n r hr => (read_inj (S := B) _ _).mp (A.isometry i n r hr)

abbrev asFence (A : Dyad.Fence Y) (h : A.Isometric) : Fence (B := gBoard q 𝕜) Y where
  obj := A.obj
  inc := A.arrow
  bound := by
    obtain ⟨p, b⟩ := A.bound
    exact ⟨p, p.nonneg, p.below, b⟩
  isometry i n r hr := (read_inj (S := B) _ _).mpr (h i n r hr)

lemma balls_eq (X : Ban 𝕜 P) (r) :
    balls (B := gBoard q 𝕜) X r = readPart (S := B) (X.ball r) := rfl

lemma output_eq {X Y : Ban 𝕜 P} (f : X ⟶ Y) :
    output (B := gBoard q 𝕜) f = readPart (S := B) (Dyad.Fence.output f) := by
  unfold output
  rw [balls_eq]
  erw [push_eq (S := B)]
  rfl

variable {q} in
lemma subspace_eq (A : Fence (B := gBoard q 𝕜) Y) (i n) :
    A.subspace i n = readPart (S := B) ((fromFence A).shadow i n) :=
  push_eq (S := B) ((fromFence A).arrow i n).hom ⊤

variable {q} in
lemma catches_iff (A : Fence (B := gBoard q 𝕜) Y) (f : ∀ i, X i ⟶ Y i) :
    A.Catches f ↔ (fromFence A).Holds f := by
  unfold Fence.Catches
  simp_rw [output_eq, subspace_eq, balls_eq, plus_eq]
  rfl

lemma tamed_iff (f : ∀ i, X i ⟶ Y i) :
    Tamed (B := gBoard q 𝕜) f ↔ Dyad.Tamed f := by
  constructor
  · rintro ⟨ht, A, hA⟩
    exact ⟨(tight_spec ..).mp ht, fromFence A, (catches_iff ..).mp hA⟩
  · intro h
    obtain ⟨A, hi, ha⟩ := h.fence
    exact ⟨(tight_spec ..).mpr h.tight, asFence q A hi, (catches_iff ..).mpr ha⟩

lemma tame_iff (X : W → Pair (Ban 𝕜 P) (ZMod 2)) :
    Appendix.Tame (fun i => gGrid q (X i)) ↔ Dyad.TamedPair X := by
  simp only [Appendix.Tame, tamed_iff, Dyad.TamedPair]
  have z {X Y : W → Ban 𝕜 P} (f : ∀ i, X i ⟶ Y i) :
      Dyad.Tamed (fun i => f i - 0) ↔ Dyad.Tamed f := by simp
  constructor
  · intro h t i
    obtain ⟨a,b,c,p⟩ := h i
    cases t
    · exact (z _).mpr a
    · exact (z _).mpr b
    · exact (z _).mpr c
    · exact p
  · intro h i
    exact ⟨(z _).mp (h .a i), (z _).mp (h .b i), (z _).mp (h .c i), h .p i⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid
