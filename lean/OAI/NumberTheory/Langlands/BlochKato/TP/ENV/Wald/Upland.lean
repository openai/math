module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Well
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed.Bump
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Staves
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Salt

/-!
# Inland readings from bumped beds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
open CMP
variable {B : Album S.nominal} {A : Affix S.F B} {g : A.Billed}

variable [Fabric.ForestTheorem]

lemma test_inland {F : Fabric R (Paint K)} (X : Test) {P : Packets K} {b : ℕ → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ b i) (loom : F.Loom ((P.bed b).bump X.root r) (shortRoad K))
    (ch : F.Chord) :
    Inland F (X.cut K) X.face X.root where
  dry := X.dry loom.reg
  amenities port := by
    have tight := port.tight (X.leaves.finite_toSet.image _) (loom.reg (X.forest K))
      (fun x y h => by
        rw [tack_eq,tack_eq]
        exact loom.covered X.root (by rw [← Pole.pin_inf,h,map_zero]))
    have join := port.joined_test ch
    refine ⟨Port.ok tight join ?_,join⟩
    apply Clutch.salt loom loom.bounds (fun _ => rfl)
      (by simp [Fan.leaves]) (X.arbor K)
    intro j hj
    have ne : j ≠ X.root := ne_of_mem_of_not_mem (Finset.mem_insert_self ..) hj |>.symm
    rw [Bed.bump_rug,Packets.bed_rug,ite_eq_right ne,add_zero]
    exact pos j

lemma has_wells {P : Packets K} {b : ℕ → ℝ}
    (pos : ∀ i, 0 ≤ b i)
    (upland : ∀ x a c m, ∃ r,
      ((T.patch x a c).F m).Loom ((P.bed b).bump x r) (shortRoad K) ∧
      ((T.patch x a c).F m).Chord)
    (crew : O.Crew ρ D) (g : A.Billed) :
    Nonempty (Wells O g) := by
  refine ⟨⟨fun {X x k} h a c m => (has_well g h a c m crew ?_).some⟩⟩
  obtain ⟨rfl,rfl⟩ := h
  rw [← X.test_cut K]
  obtain ⟨_,loom,ch⟩ := upland X.root a c m
  exact test_inland X.test pos loom ch

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
