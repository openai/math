module

public import OAI.NumberTheory.Langlands.EN.Lift.Mixes
public import OAI.NumberTheory.Langlands.LMS.DyadicMix

/-!
# Dyadic mixes for the underlying lift geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN
open ProbabilityTheory LMS

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C] {F : SGFun K.groupoid (Row.core C)}

namespace LiftGeo
variable {G : Geo K} {S : LMS C}

def Mixes (L : LiftGeo G S F) : Prop :=
  ∀ A k, DyadicMix 1 (L.map (A := A)) k

lemma Mixes.isometric {L : LiftGeo G S F} (h : L.Mixes) : L.Isometric := by
  intro A x y
  have e := (DyadicMix.at_zero.mp (h A 0)).1 x y
  rwa [one_mul, sq_eq_sq₀ dist_nonneg dist_nonneg] at e

lemma Mixes.tight {L : LiftGeo G S F} (h : L.Mixes) {A} (x : State G A) :
    L.Tight x := by rw [Tight, ← L.map_zero A, h.isometric]

lemma Mixes.gaussian {L : LiftGeo G S F} (h : L.Mixes) {A} (x : State G A) :
    displacement 0 (L.map x) = gaussianReal 0 (dist x 0 ^ 2).toNNReal := by
  rw [← h.tight x]
  exact (DyadicMix.at_zero.mp (h A 0)).2 x

end LiftGeo

lemma Lift.mixes_iff {V : Type} {W : World K V} {n} {T : Stage C n} (L : Lift W T F) :
    L.Mixes ↔ L.gen.Mixes := by
  constructor
  · intro h A k
    obtain ⟨m⟩ := h A k
    refine ⟨m.mix, m.diagonal, ?_, m.gaussian⟩
    intro x y
    rw [m.dist_mix_sq, Nat.cast_pow, Nat.cast_ofNat, one_mul]
  · intro h A k
    obtain ⟨m, hd, hm, hg⟩ := h A k
    refine ⟨⟨m, hd, ?_, hg⟩⟩
    intro x y
    rw [hm, one_mul, Nat.cast_pow, Nat.cast_ofNat]

end OAI.NumberTheory.Langlands.EN
