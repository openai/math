module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Fringe
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Meter

/-!
# Far reflection comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter Probability.Langlands.Cov EN Lab Grant


lemma Trimly.dist {g : Ground} {A : ℕ → Lab finiteKit} {x y : ∀ k, State (g.G k) (A k)}
    (hx : Trimly g x) (hy : Trimly g y) :
    home.M 0.39 (fun k => dist (x k) (y k)) :=
  ((hx.size.add hy.size).pay (y := fun k => Dist.dist (x k) (y k)) (.of_forall fun k =>
    (dist_triangle _ 0 _).trans_eq (congrArg _ (dist_comm 0 _)))).linear_m
      (.of_forall fun _ => dist_nonneg) (by norm_num)

variable {R J : Type} {n : R → ℕ} [∀ r, NeZero (n r)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}

namespace Cloth
variable {c : Cloth g (Tag.shape (J := J) n) W}

/-- Full far tests for weave measurements. -/
def FarTests (c : Cloth g (Tag.shape (J := J) n) W) : Prop :=
  ∀ (b : Bool) {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (L : Layout (Tag.shape (J := J) n) I C),
    FarStable reach finish L (c.measure b L)

variable {C : Type} [Fintype C]

/-- Plain ideal model, early external tier only. -/
abbrev plain (c : Cloth g (Tag.shape (J := J) n) W) (k : ℕ) (Q : Point C) :=
  c.ideal (Layout.outer _ (fun _ => false)) k Q

omit [∀ (r : R), NeZero (n r)] in
lemma Law.plain (H : c.Law) (Q : ℕ → Point C) :
    Trimly g (fun k => c.plain k (Q k)) := (H.ideal _ Q).toTrimly

lemma Law.trim (H : c.Law) (S) (Q : ℕ → Point C) :
    Trimly g (fun k => H.shuttle k S (Q k)) := H.weave _ Q

variable [Finite R] [Finite J] [DecidableEq C]

set_option backward.isDefEq.respectTransparency.types false in
/-- Comparison of fringe (physical) and plain (ideal) measurements. -/
lemma Law.reflected (H : c.Law) (r : RateCosts g W) (t : c.FarTests) (b)
    (S : Stack (Marker.shape (J := J) n) C) {Q P : ℕ → Point C} (q : Hue Q) (p : Hue P) :
    home.N 0.39 (fun k => meter b (c.plain k (Q k)) (c.plain k (P k)) -
      meter b (H.shuttle k S (Q k)) (H.shuttle k S (P k))) := by
  let L := Layout.outer (Tag.shape (J := J) n) (fun _ : C => false)
  have m := FarRead.compare_outer (H.pads b) (t b) S.fringe S.fringe_covers
    (fun _ => false) q p
  have m := (fee_iff _ _ _ _ rfl rfl).mp m
  have e (Q : ℕ → Point C) : (tiny home).Pays (fun k =>
      (clear g home k).gap (push (.refl _) (c.ideal L k (Q k))) (c.weave L k (Q k))) := by
    simp only [push_refl]
    exact H.external L Q
  have n := (clear_scene (p := home) (g := g)).toFocus.meter (r C) b
    (H.ideal L Q).lit (H.ideal L P).lit (H.weave L Q).lit (H.weave L P).lit
    (fun _ => .refl _) (e Q) (e P)
  exact (m.sub n).congr (.of_forall fun _ => sub_sub_sub_cancel_left _ _ _)

namespace Law
variable (H : c.Law) (r : RateCosts g W) (t : c.FarTests)
    (S : Stack (Marker.shape (J := J) n) C) {Q P : ℕ → Point C} (q : Hue Q) (p : Hue P)
include r t q p

lemma square :
    home.N 0.39 (fun k =>
      dist (c.plain k (Q k)) (c.plain k (P k)) ^ 2 -
      dist (H.shuttle k S (Q k)) (H.shuttle k S (P k)) ^ 2) := by
  have z := ((H.plain Q).dist (H.plain P)).add ((H.trim S Q).dist (H.trim S P))
  exact (z.mn (H.reflected r t false S q p)).congr (.of_forall fun _ => (sq_sub_sq ..).symm)

lemma heated {u} (hu : home.M 0.39 u) :
    home.N 0.39 (fun k =>
      dist (warm (c.plain k (Q k)) (u k)) (c.plain k (P k)) ^ 2 -
      dist (warm (H.shuttle k S (Q k)) (u k)) (H.shuttle k S (P k)) ^ 2) := by
  refine ((H.square r t S q p).add (((Run.M.const 2).mul hu).mn
    (H.reflected r t true S p q))).congr (.of_forall fun k => ?_)
  simp only [meter, dist_warm_sq]
  ring

end Law
end Cloth

end OAI.NumberTheory.Langlands.BlochKato.Cal
