module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Chord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable [Shifts A]

/-- Sections of a core cut with linear pin conditions imposed, paired
with their coefficient lattice subject to the corresponding shifts.
We take presentations at all sufficiently high levels to conveniently
combine conditions. -/
def Weave (T : Tape A) (w : ℝ) (L : Subobject X) (B : Cut (T.obj w ⊗ X)) : Prop :=
  ∀ᶠ F : Level in atTop, ∃ (s : Cut X) (K : Finset (Knot F X)),
    T.Core F s ∧ Rational s ∧ L = sat s ⊓ patch K 1 ∧ B = T.Γ w s ⊓ T.braid K w

variable {T : Tape A}

lemma Core.weave {s : Cut X} (hs : T.Core F s) (rs : Rational s) (w : ℝ) :
    T.Weave w (sat s) (T.Γ w s) := by
  filter_upwards [eventually_ge_atTop F] with E h
  exact ⟨s, ∅, hs.mono h, rs, by simp⟩

variable [H.Good A] [T.Good] [Neutral X] [Neutral Y]
  {w : ℝ} {L : Subobject X} {B : Cut (T.obj w ⊗ X)}

/-- The constrained rank formula. -/
lemma Weave.rank [T.Detection] (h : T.Weave w L B) : size B = H0 (L : A.C) w := by
  obtain ⟨F, s, K, hs, rs, rfl, rfl⟩ := Eventually.exists h
  exact hs.size_braid rs K w

lemma Weave.inf {L' B'} (h : T.Weave w L B) (k : T.Weave w L' B') :
    T.Weave w (L ⊓ L') (B ⊓ B') := by
  classical
  filter_upwards [h, k] with F h k
  obtain ⟨s, K, hs, rs, rfl, rfl⟩ := h
  obtain ⟨t, K', ht, rt, rfl, rfl⟩ := k
  refine ⟨s ⊓ t, K ∪ K', hs.inf ht, rs.inf rt, ?_, ?_⟩
  · rw [rs.sat_inf rt, patch_union]
    ac_rfl
  · rw [hs.Γ_inf ht, braid_union]
    ac_rfl

lemma Weave.pull (h : T.Weave w L B) (j : Y ⟶ X) :
    T.Weave w (L.pull j) (pullCut (_ ◁ j) B) := by
  classical
  filter_upwards [h] with F h
  obtain ⟨s, K, hs, rs, rfl, rfl⟩ := h
  refine ⟨_, K.image (Knot.pre j), hs.pull j, rs.pull j, ?_, ?_⟩
  · rw [rs.sat_pull, patch_pre, Subobject.pull_inf]
  · rw [hs.Γ_pull, braid_pre, pullCut_inf]

private lemma induct_places {P : Pole} (hp : P.IsPin) (p : 0 ≤ P) (h : P.AtLevel F)
    (R : Pole → Prop) (zero : R 0)
    (place : ∀ (v : Place F) (s : ℝ), 0 < s → R (s • (Cell.place F v).pole))
    (plus : ∀ U V : Pole, U.IsPin → V.IsPin → 0 ≤ U → 0 ≤ V → U ⊓ V = 0 →
      R U → R V → R (U + V)) :
    R P := by
  classical
  rw [← hp.pin_eq, h.pin_eq_ofPlaces]
  let f (v : Place F) := P.down F v • (Cell.place F v).pole
  have pos (v : Place F) : 0 ≤ f v := smul_nonneg (Pole.down_nonneg p v) (Cell.pole_nonneg _)
  have pin (v : Place F) : (f v).IsPin := (Cell.isPin_place F v).smul _
  suffices ∀ S : Finset (Place F), R (∑ v ∈ S, f v) from this _
  intro S
  induction S using Finset.induction with
  | empty => simpa
  | @insert v S hv ih =>
    rw [Finset.sum_insert hv]
    refine plus _ _ (pin v) (.sum fun _ _ => pin _) (pos v)
      (Finset.sum_nonneg (fun _ _ => pos _)) (le_antisymm ?_
        (le_inf (pos v) (Finset.sum_nonneg fun _ _ => pos _))) ?_ ih
    · rintro (x|y)
      · by_cases g : x.res F = v
        · apply inf_le_of_right_le
          rw [Pole.sum_apply, Finset.sum_eq_zero]; exact le_refl 0
          intro w hw
          have : v ≠ w := by aesop
          simp [f,g,this]
        · apply inf_le_of_left_le
          simp [f,g]
      · exact inf_le_of_left_le (pin v y).le
    · rcases (Pole.down_nonneg p v).eq_or_lt with eq | lt
      · simpa [f, ← eq]
      · exact place v _ lt

variable (T)

/-- Scalar constraints woven, arbitrary neutral coefficient. -/
lemma weave_pin' (w : ℝ) (X : A.C) [Neutral X] {P : Pole} (p : 0 ≤ P) (hp : P.IsPin) :
    T.Weave w ((A.depth P).down X) (cylL (T.cut w P) X) := by
  classical
  obtain ⟨E,h⟩ := P.exists_atLevel
  filter_upwards [eventually_ge_atTop E] with F hf
  suffices ∃ K : Finset (Knot F X), (A.depth P).down X = patch K 1 ∧
      cylL (T.cut w P) X = T.braid K w by
    obtain ⟨K,h₁,h₂⟩ := this
    refine ⟨⊤, K, T.core_top F, rational_top _, ?_⟩
    simp [h₁,h₂,T.Γ_of_clear (clear_top X), cylR]
  refine induct_places hp p (h.mono hf) (fun Q => ∃ K : Finset (Knot F X),
    (A.depth Q).down X = patch K 1 ∧ cylL (T.cut w Q) X = T.braid K w) ?_ ?_ ?_
  · exact ⟨∅, by simp [cylL]⟩
  · intro v s hs
    refine ⟨{⟨X, inferInstance, 𝟙 X, v, s, hs⟩}, ?_⟩
    simp [A.depth_place F v hs.le, patch, braid, Knot.pin, Knot.place, wind_one]
  · rintro U V hu hv u v dis ⟨K,hk,bk⟩ ⟨L,hl,bl⟩
    refine ⟨K ∪ L, ?_⟩
    have e : U + V = U ⊔ V := by rw [← inf_add_sup, dis, zero_add]
    rw [patch_union, braid_union, A.depth_add u hu v hv,
      (A.depth_coprm u hu v hv dis).down_inf, hk,hl,e,T.cut_sup _ u v,
      cylL, inf_tensorCut, ← bk, ← bl]
    exact ⟨rfl,rfl⟩

lemma weave_pin (w a : ℝ) {P : Pole} (p : 0 ≤ P) (hp : P.IsPin) :
    T.Weave w ((A.depth P).down (T.obj a)) (cylL (T.cut w P) (T.obj a)) :=
  T.weave_pin' w _ p hp

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
