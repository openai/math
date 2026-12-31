module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.BadgeLinks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Raise

/-!
# Descending joint winding support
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


private lemma vanish (he : Fray e)
    {k} (u : (B.V a e).Over n k d) (r)
    (h : ∀ {t} (ht : 0 ≤ t), B.act a he n d ht r = 0) :
    (B.rhythm a he).run u.box r = 0 := by
  obtain ⟨t,ht,hk⟩ := u.left
  have i : (B.F n).To (B.cuts a e t) d k d := by
    refine ⟨le_rfl,(B.F n).den_le ?_⟩
    rintro _ (rfl | rfl) _
    · exact hk
    · simpa using! u.guard.le (d - (B.V a e).cut)
  ext z
  obtain ⟨z,rfl⟩ := i.same_surj z
  let g := B.rhythm a he
  calc _ = i.map.f ((B.act a he n d ht r).f z) :=
           (g.run_move (g.X.view n d ht) u le_rfl i r z).symm
       _ = _ := by rw [h]; simp

lemma tuned (ma : B.Matched) {P : B.Firing} (hr : Raises P) (bd : Boundaries P)
    {l h b} (he : e.Sash l h b) (hb : 0 < b) :
    (B.V a e).Tuned l h b where
  toPairGood := (B.rhythm a he.fray).toPairGood
  sash := he
  pos := hb
  badge_slot g := Matched.support B a ma he g
  gap_slot u I J no := by
    let g := B.rhythm a he.fray
    have h := B.vanish a he.fray u (Duet.gap I J) (fun ht =>
      hr.idem a he.fray _ ht (Duet.gap_mul_self I J)
        (fun _ hd => bd a he hb I J no hd ht) _)
    rwa [Duet.gap, Duet.box, map_mul, g.run_L,g.run_R] at h
  detect F n d z w h := by
    rw [← sub_eq_zero]
    ext s hs
    let V := B.V a e
    let g := B.rhythm a he.fray
    obtain ⟨t,le,joint⟩ := (B.linked a ma he).joint n d F hs
    have ht := hs.trans le
    rw [← Fabric.capEval_short _ _ _ _ hs le (z-w), map_zero]
    apply joint
    intro σ
    let p := V.piece_capTo he.nonneg F σ n d
    have hp : p.map.f (z-w) = 0 := by rw [map_sub,sub_eq_zero]; exact h σ
    exact (p.eval_map ht ht (g.sprout F σ n t d) (z-w)).symm.trans (by rw [hp,map_zero]; rfl)

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
