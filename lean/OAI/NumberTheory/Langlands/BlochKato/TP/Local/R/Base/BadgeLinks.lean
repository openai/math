module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Matched.Tagging
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Linked
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Fee

/-!
# Linkedness via coarse mask fees
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


variable {l h b : ℝ}

lemma Matched.support (hm : B.Matched) (he : e.Sash l h b)
    {n k d} (g : (B.V a e).Over n k d)
    (F : GField) (σ r s : F.G)
    (hue : (B.V a e).Tagged n k F σ)
    (no : ∀ v, label p F r s v ≠ σ) :
    g.box.l (badge p F r).ind * g.box.r (badge p F s).ind = 0 :=
  hm a (he.piece F σ) (e.monoHue_piece F σ) r s no hue g.left g.right

private lemma lift (I : Gap p) {c : TiltO p} (hc : c ≠ 0)
    (hs : 0 ≤ s) (small : s ≤ I.slow * tv c)
    {k} (seen : (B.F n).Seen (B.tick a.x) k d) (z) :
    ∃ y, ((B.F n).up k (sub_le_self d (map_nonneg (B.tick a.x) hs))).f y =
      ((B.g.lit n a.x).act seen (I.zone.ind * Light.teich c)).f z := by
  let i := Set.subset_insert (B.tick a.x s) k
  apply ((B.F n).exact_cut _ (map_nonneg _ hs) _ _).mp
  have h := ((B.g.clock n).speed a.x).sat_send k d I.zone c hc hs (fun x hx =>
    small.trans (mul_le_mul_of_nonneg_right (Near.Cell.speed_mem hx).1.le (tv_nonneg _)))
  exact ((B.g.lit n a.x).res seen ((B.F n).seen_insert _ hs) i _ z).trans
    (DFunLike.congr_fun (congrArg Hom.f h) _)

lemma linked (hm : B.Matched) (he : e.Sash l h b) :
    (B.rhythm a he.fray).Linked b where
  support i F σ r s tag no := by
    rw [Duet.tag, Duet.box, map_mul, Venue.Rhythm.run_L, Venue.Rhythm.run_R]
    exact Matched.support B a hm he i.over F σ r s tag no
  joint n d F _ hs := by
    have fee := B.coarse_fee a he F
    exact ⟨_, le_add_of_nonneg_right fee.nn, fun _ => fee.joint he.fray hs⟩
  lift n d F I c hc hi t ht z := by
    let u := 4*b * F.toll ⟨p,Fact.out⟩
    have hu : u ≤ I.slow * tv c := by
      rw [← div_le_iff₀' I.slow_pos]
      unfold u; rw [mul_div_right_comm,mul_div_assoc]; exact hi.le
    have fee := B.coarse_fee a he F
    have k := fee.tariff n ht
    choose y hy using fun σ => B.lift a I hc fee.nn hu (B.x_seen a n d ht) (z σ)
    obtain ⟨w,hw⟩ := k.patch_slot (sub_add_cancel d _).le (sub_le_self d k.nonneg) y
    refine ⟨w,fun σ => ?_⟩
    rw [Venue.Rhythm.run_L]
    exact (hw σ).trans (hy σ)

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
