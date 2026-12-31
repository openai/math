module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Valid.TempFrame
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneRel
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Temperature identity and isometry
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cart


open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit}
  {C : Cart F}

lemma isometry_score (C : Cart F) : Isometry C.hom.mapScore2 :=
  Isometry.of_dist_eq fun x y => by rw [RankHom.dist_mapScore2, hom_scale, Real.sqrt_one, one_mul]

@[simp] lemma mean_temp (C : Cart F) (p : Place A) (t) : (C.temp p t).mean = 0 :=
  Centered.mean_zero _

namespace Valid

open Langlands

variable [StabilizeAPI] (h : C.Valid)
include h

lemma temp_zero (p : Place A) : C.temp p 0 = 0 := by
  rw [temp, Tone.state_zero, h.stabHeat.zero]
  rfl

lemma temp_sends {p q : Place A} {c : Circuit} (hp : p.Sends q c) (t) :
    c • C.temp p t = C.temp q t :=
  congrArg Centered.val (h.stabHeat.sends hp _)

lemma temp_pull {D : Lab finiteKit} (p : Place A) (e : Gate A D) {t : Tone D} (ht : t.Good) :
    C.temp p (t.pull e) = C.temp (p.trans e.toEquiv) t := by
  rw [temp, Tone.state_pull _ _ ht, h.stabHeat.push]
  rfl

lemma temp_smul (p : Place A) {t : Tone A} (ht : t.Good) {r : ℝ} (hr : 0 ≤ r) :
    C.temp p (r • t) = (C.temp p t).scale r := by
  have := (h.heat.ambient h.bare).cone
  have iso : Isometry (C.heat.ambient.eval p) := Isometry.of_dist_eq (h.stabHeat.dist_eval p)
  rw [temp, Tone.state_smul _ ht hr, iso.dilate (h.stabHeat.zero A p),
    Centered.val_dilate, Score2.dilate_eq]
  rfl

variable [Fam.SweepAPI]

lemma temp_eval (p : Place A) (t) : C.hom.mapScore2 (C.temp p t) =
    C.draw p (t.state C.X) := by
  let R (A : Lab finiteKit) (x) (y) :=
    ∀ p : Place A, C.hom.mapCentered (C.heat.ambient.eval p x) = C.eval p y
  refine congrArg Centered.val (t.state_rel R ?_ ?_ ?_ p)
  · intro A s p
    rw [h.stabHeat.anchor, h.stab.anchor]
    rfl
  · intro _ _ _ _ _ hx p
    rw [h.stabHeat.push, h.stab.push, hx]
  · intro A D x y x' y' hx hx' w
    let q := Classical.ofNonempty (α := Place D)
    obtain ⟨p,d⟩ := Place.exists_disjoint A (.of_finite q.finite)
    obtain ⟨c,hc⟩ := (p.prod q d).exists_sends w
    rw [← h.stabHeat.sends hc, ← h.stab.sends hc, h.stabHeat.tens, h.stab.tens,
      C.hom.mapCentered_smul c (h.hom_gate c)]
    change c • C.hom.mapCentered (_ + _) = _
    rw [C.hom.mapCentered_add, hx p, hx' q]
    rfl

lemma temp_dist (p : Place A) (s t) :
    dist (C.temp p s) (C.temp p t) = dist (s.state C.X) (t.state C.X) := by
  rw [← C.isometry_score.dist_eq, h.temp_eval, h.temp_eval, h.dist_draw]

end Valid
end OAI.NumberTheory.Langlands.BlochKato.Cart
