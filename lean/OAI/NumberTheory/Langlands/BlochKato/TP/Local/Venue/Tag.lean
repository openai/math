module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI

/-!
# Tags on a seam cap

Tagging projects to two local badges then restricts to
a color piece. Joint detection and naturality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

  {d d' d'' : Paint K}

abbrev part (V : Venue p W) (F : GField) (σ : F.G) : Venue p W :=
  { V with e := V.e.piece F σ }

lemma up_left (V : Venue p W) (n) (h : d ≤ d') (a z) :
    (V.up n h).f ((V.capL n d a).f z) =
      (V.capL n d' a).f ((V.up n h).f z) :=
  (V.lx n).cap_up _ _ h a z

lemma up_trans (V : Venue p W) (n) (h : d ≤ d') (k : d' ≤ d'') (z) :
    (V.up n k).f ((V.up n h).f z) = (V.up n (h.trans k)).f z :=
  ((W.F n).capUpTo _ _ h).map_trans ((W.F n).capUpTo _ _ k) z

lemma piece_left (V : Venue p W) (nn : 0 ≤ V.e) (F : GField) (σ : F.G) (n d a z) :
    (V.pieceMap nn F σ n d).f ((V.capL n d a).f z) =
      ((V.part F σ).capL n d a).f ((V.pieceMap nn F σ n d).f z) :=
  (V.lx n).cap_nat _ _ (V.piece_capTo nn F σ n d) a z

lemma piece_up (V : Venue p W) (nn : 0 ≤ V.e) (F : GField) (σ : F.G)
    (n) (h : d ≤ d') (z) :
    (V.pieceMap nn F σ n d').f ((V.up n h).f z) =
      ((V.part F σ).up n h).f ((V.pieceMap nn F σ n d).f z) :=
  (((W.F n).capUpTo _ _ h).map_trans (V.piece_capTo nn F σ n d') z).trans
    ((V.piece_capTo nn F σ n d).map_trans ((W.F n).capUpTo _ _ h) z).symm

private lemma apply_comm {X : DC R₀} {f g : End X} (c : Commute f g) (z : X) :
    f.f (g.f z) = g.f (f.f z) :=
  congrArg (fun k : End X => k.f z) c.eq

namespace PairGood

variable (g : V.PairGood)

lemma up_right (n) (h : d ≤ d') (a z) :
    (V.up n h).f ((g.Ract n d a).f z) =
      (g.Ract n d' a).f ((V.up n h).f z) :=
  (V.ly n).cap_up _ _ h a z

lemma badges_comm_left (F : GField) (r s : F.G) (n d a) :
    Commute (g.badges F r s n d) (V.capL n d a) :=
  ((Commute.all ..).map (V.capL n d)).mul_left (g.cap_comm ..).symm

lemma badges_comm_right (F : GField) (r s : F.G) (n d a) :
    Commute (g.badges F r s n d) (g.Ract n d a) :=
  (g.cap_comm ..).mul_left ((Commute.all ..).map (g.Ract n d))

lemma sum_badges (F : GField) (n d) :
    ∑ r, ∑ s, g.badges F r s n d = 1 := by
  simp only [badges, ← Finset.mul_sum, ← map_sum, sum_badge, map_one, mul_one]

lemma sum_badges_f (F : GField) (n d z) :
    ∑ r, ∑ s, (g.badges F r s n d).f z = z := by
  simp only [← LinearMap.sum_apply, ← Hom.sum_f, sum_badges]
  rfl

variable (nn : 0 ≤ V.e) (F : GField) (σ r s : F.G)

lemma sum_tag (n d z) :
    ∑ r, ∑ s, (g.tag nn F σ r s n d).f z = (V.pieceMap nn F σ n d).f z := by
  simp only [tag, Hom.comp_f, LinearMap.comp_apply, ← map_sum, sum_badges_f]

lemma tag_up (n) (h : d ≤ d') (z) :
    (g.tag nn F σ r s n d').f ((V.up n h).f z) =
      ((V.part F σ).up n h).f ((g.tag nn F σ r s n d).f z) := by
  simp only [tag, Hom.comp_f, LinearMap.comp_apply, badges, Hom.mul_f,
    ← g.up_right, ← V.up_left, piece_up]

lemma tag_left (n d a z) :
    (g.tag nn F σ r s n d).f ((V.capL n d a).f z) =
      ((V.part F σ).capL n d a).f ((g.tag nn F σ r s n d).f z) := by
  simp only [tag, Hom.comp_f, LinearMap.comp_apply]
  rw [apply_comm (g.badges_comm_left ..), piece_left]

variable (g' : (V.part F σ).PairGood)

lemma piece_right (n d a z) :
    (V.pieceMap nn F σ n d).f ((g.Ract n d a).f z) =
      (g'.Ract n d a).f ((V.pieceMap nn F σ n d).f z) :=
  (V.ly n).cap_nat _ _ (V.piece_capTo nn F σ n d) a z

lemma tag_right (n d a z) :
    (g.tag nn F σ r s n d).f ((g.Ract n d a).f z) =
      (g'.Ract n d a).f ((g.tag nn F σ r s n d).f z) := by
  simp only [tag, Hom.comp_f, LinearMap.comp_apply]
  rw [apply_comm (g.badges_comm_right ..), g.piece_right nn F σ g']

lemma tag_swap (n d z) :
    (g.tag nn F σ r s n d).f z =
      (g'.badges F r s n d).f ((V.pieceMap nn F σ n d).f z) := by
  simp only [tag, badges, Hom.comp_f, Hom.mul_f, LinearMap.comp_apply]
  rw [piece_left, g.piece_right nn F σ g']

end PairGood

lemma Tuned.detect_tags {l h b} (g : V.Tuned l h b) (F : GField) {n d}
    {z w : V.cap n d}
    (hz : ∀ σ r s, (g.tag g.sash.nonneg F σ r s n d).f z =
      (g.tag g.sash.nonneg F σ r s n d).f w) : z = w := by
  refine g.detect F fun σ => ?_
  rw [← g.sum_tag, ← g.sum_tag]
  simp only [hz]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
