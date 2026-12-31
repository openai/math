module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Digital
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.TaperPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Tracks.Pass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper
import OAI.NumberTheory.Langlands.Profile.Step.RefineStep
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Contact comparison in the first tape rooms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}

open Set

variable {s : Trip z p F} {v : AbovePrime (T.K k) p}
    {y : AinfC p} {t : ℝ} {j : ℤ} {c : F.G}

abbrev Melody (s : Trip z p F) (j c) :=
  Plays s.q.S (s.q.tier s.le j c z.source)

abbrev Echo (s : Trip z p F) (j c) :=
  Plays s.q.S (z.hub.level s.q.u s.q.r p j c)

abbrev Touch (s : Trip z p F) :=
  s.q.b.Touch s.q.r s.q.ι

theorem Touch.ok (h : s.Touch j c y t) : s.OK y t :=
  ⟨h.thick, h.mem⟩

theorem Valid.pair (h : s.Valid) (j c) :
    ∃ x y, z.d.pair.rel x y ∧ s.Melody j c x ∧ s.Echo j c y := by
  obtain ⟨x, y, hp, hx, hy⟩ := Task.Valid.song h.stage.source h.stage.full.toValid
    h.stage.sync h.task s.le j c
  refine ⟨_, _, hp, hx, hy.band, fun ha ↦ ?_⟩
  rw [hy.gt ha, Hub.level, sup_comm (z.hub.L _)]
  unfold Stage.hub
  rw [Hub.slot_ofReed _ _ s.le]
  rfl

variable {x : Score (z.M.Slab (T.K k) z.m z.W)}

theorem Valid.sends [Digit.API] (h : s.Valid)
    (hm : s.Matches v) (ht : s.Touch j c y t) (pos : 0 < t)
    (hx : s.Melody j c x) :
    (z.d.frame.room v.val).prism.Sends (x.scale t) (s.key.pull v (s.stair.shell y t)) := by
  obtain ⟨_, hit, le⟩ := ht.hit
  have track := s.stair.hit ht.thick ht.k_mem hit ht.mem le _ hm
  have hs : 0 < (s.q.S : ℝ) :=
    Nat.cast_pos.mpr (zero_lt_one.trans h.task.plan.one_lt)
  have := h.geom
  refine Tracks.sends_scale (g := s.geom) track hs pos _ hx.band _
    (s.key.pull_inf v) (s.key.pull_mono v) ht.ok.valid ?_
  intro a ha b hb
  rw [hx.gt ha.1]
  apply s.key.rectangle
  · exact (h.task.fits.piece_step j c a).by_refine s.le
  · exact s.q.u.indexAt_nonneg _
  · rw [refineSlot_mass, add_comm]
    exact (h.task.fits.mass_eq j c a).ge.trans (h.task.fits.mass_lt ha.1).le
  · exact hb.1
  · exact s.stair.broad _ hm j ht.k_mem c a ha b
      ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left ht.mem.2 (by positivity))⟩

theorem Valid.marked [Digit.API] (h : s.Valid)
    (hm : s.Matches v) (ht : s.Touch j c y t) (pos : 0 < t)
    (hx : s.Melody j c x) :
    z.D.sky.res _ (s.key.state (s.stair.shell y t)) = z.d.frame.mark v.val (x.scale t) := by
  have hb := hx.band.scale pos.le
  rw [mul_zero] at hb
  exact s.key.marked v ht.ok.valid hb.bounded hb.1 (h.sends hm ht pos hx).send_eq.symm

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
