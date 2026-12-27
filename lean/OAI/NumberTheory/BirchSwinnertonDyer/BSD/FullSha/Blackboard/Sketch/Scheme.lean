module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Presents

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# The model projective embedding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Common

namespace BSD.FullSha.Blackboard

namespace Sketch

variable {O R : Type} [CommRing O] [CommRing R] {n : ℕ} (M : Sketch O n) {i : O →+* R}

def L : LineBundle M.G.space := (PS.hyperplane O (Fin n)).pull M.σ

def sec (j : Fin n) : M.L.Section := (PS.coord O j).pull M.σ

lemma generated : LineBundle.Generated M.sec := LineBundle.Generated.pull (PS.generated _ _) M.σ

lemma toPS_eq : LineBundle.Generated.toPS M.generated = M.σ := by
  change LineBundle.Generated.toPS (LineBundle.Generated.pull (PS.generated _ _) M.σ) = _
  rw [LineBundle.Generated.toPS_pull (PS.generated _ _), LineBundle.Generated.toPS_coord, Category.comp_id]

lemma coords_total (u : M.L.Total i) : M.Coords u.point (fun j => u.coord (M.sec j)) := by
  have := LineBundle.Generated.coords_toPS M.generated u
  rwa [toPS_eq] at this

lemma separates : LineBundle.Separates M.sec where
  generated := M.generated
  separate u v e := by
    have hu := M.coords_total u
    rw [funext e] at hu
    exact hu.unique (M.coords_total v)

instance closed : IsClosedImmersion M.σ.scheme.left := by
  rw [← M.toPS_eq]
  exact M.separates.closed

instance mono : Mono M.σ := by
  rw [← M.toPS_eq, ← LineBundle.Generated.separates_iff_mono]
  exact M.separates

lemma veryAmple : M.L.IsVeryAmpleClosed := M.separates.isVeryAmpleClosed

lemma ps_injective : Function.Injective (fun x : M.G.pt i => M.ps x) :=
  (Sch.mono_iff_app M.σ).mp inferInstance i

namespace Coords
variable {M} {x : M.G.pt i} {a : Fin n → R}

def total (ha : M.Coords x a) : M.L.Total i := ⟨x,ha.ps.frame⟩

@[simp] lemma point_total (ha : M.Coords x a) : ha.total.point = x := rfl

@[simp] lemma coord_total (ha : M.Coords x a) (j : Fin n) :
    ha.total.coord (M.sec j) = a j := ha.ps.frame_coord j
end Coords

variable {K : Type} [Field K]

instance isAV (N : Sketch K n) : N.G.IsAV := N.G.isAV_of_proper

def av (N : Sketch K n) : AV K := ⟨N.G,N.isAV⟩

instance bc_isAV (f : O →+* K) : (M.G.bc f).IsAV := (M.bc f).isAV

namespace Pins
variable {M} {g : ℕ} (P : M.Pins g)

def sectionF (t : Option (Fin g)) : M.L.Section :=
  ∑ j, P.f t j • M.sec j

lemma coord_sectionF (u : M.L.Total i) (t : Option (Fin g)) :
    u.coord (P.sectionF t) = (i ∘ P.f t) ⬝ᵥ (fun j => u.coord (M.sec j)) := by
  change u.frame.coord (M.L.evalSection u.point _) = _
  rw [sectionF,map_sum,map_sum,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smulₛₗ,map_smul]
  rfl

lemma coord_total_sectionF {x : M.G.pt i} {a} (ha : M.Coords x a) (t) :
    ha.total.coord (P.sectionF t) = (i ∘ P.f t) ⬝ᵥ a := by
  simp [coord_sectionF]

lemma generatedF : LineBundle.Generated P.sectionF := by
  apply LineBundle.Generated.of_field
  intro K _ i x
  obtain ⟨a,ha⟩ := M.exists_coords x
  obtain ⟨t,ht⟩ := P.free _ _ _ ha
  refine ⟨t, fun hz => ht.ne_zero ?_⟩
  rw [← coord_total_sectionF P ha]
  unfold LineBundle.Total.coord
  rw [show (P.sectionF t).app ha.total.point = 0 from hz,map_zero]

def project : M.G.space ⟶ PS O (Option (Fin g)) :=
  LineBundle.Generated.toPS P.generatedF

lemma coords_project {x : M.G.pt i} {a} (ha : M.Coords x a) :
    PS.Point.Coords (P.project.app i x) (fun t => (i ∘ P.f t) ⬝ᵥ a) := by
  simp_rw [← coord_total_sectionF P ha]
  exact LineBundle.Generated.coords_toPS P.generatedF ha.total

lemma zero_iff [IsLocalRing R] {x : M.G.pt i} {a} (ha : M.Coords x a) :
    (∀ t, (i ∘ P.f (some t)) ⬝ᵥ a = 0) ↔ ∃ j, x = P.atPt i j := by
  refine Iff.trans ?_ (P.cut _ _ _ ha)
  refine ⟨fun hz => ⟨?_,hz⟩,And.right⟩
  obtain ⟨_|t,h⟩ := P.free _ _ _ ha
  · exact h
  · rw [hz] at h
    exact (not_isUnit_zero h).elim

end Pins
end Sketch
end BSD.FullSha.Blackboard

end OAI.NumberTheory.BirchSwinnertonDyer
