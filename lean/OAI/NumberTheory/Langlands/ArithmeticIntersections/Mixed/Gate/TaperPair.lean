module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Task
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Level
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationDefs
import OAI.NumberTheory.Langlands.Generators
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Tap.Taps
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# The full paired score for a trial contact
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

variable {K F : GField} {p : Nat.Primes}
  {L M : Type} [CompleteLattice L] [CompleteLattice M]

def Task.slot (q : Task p F) (le : F ≤ K) (k h s) :=
  refineSlot le (q.u.piece q.r p k h s)

def Task.tier (q : Task p F) (le : F ≤ K) (k : ℤ) (h : F.G) (D : Reed K L) (s : ℝ) :=
  D.slot (q.slot le k h s) ⊔ D.index (q.u.index p s)

structure Plays (S : ℝ) (v : ℝ → L) (x : Score L) : Prop where
  band : x.InRange 0 S
  gt {s} : 0 ≤ s → x.gt s = v s

private theorem params {q : Task p F} {w} (hq : q.Valid w) :
    ∃ a b : ℝ, 0 < a ∧ a * max b 0 ≤ q.S ∧
      ∀ s, 0 ≤ s → max (b - s/a) 0 = q.u.indexAt s := by
  have hs : 1 < q.S := hq.plan.one_lt
  have ht : 0 ≤ q.t := hq.plan.nonneg
  simp_rw [Task.u, Taper.stair_indexAt hs]
  rcases ht.eq_or_lt with ht|ht
  · exact ⟨1, 0, one_pos, by simp, fun s hs ↦ by simp [← ht, hs]⟩
  · have hs' : 0 < (q.S:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hs)
    refine ⟨((q.S:ℝ)-1)/q.t, q.t*q.S/(q.S-1), by positivity, ?_, ?_⟩
    · rw [max_eq_left (by positivity)]
      exact le_of_eq (by field_simp)
    · intro s _
      congr 1
      rw [div_div_eq_mul_div, ← sub_div]
      ring

variable [Ranked L] [CutOK L] [Ranked M] [CutOK M]
  {D : Reed K L} {E : Reed K M} {r v r' v' : ℝ}
  {P : ScorePair L M} {S : ℝ}

private def Song (P : ScorePair L M) (S : ℝ) (u : ℝ → L) (v : ℝ → M) : Prop :=
  ∃ x y, P.rel x y ∧ Plays S u x ∧ Plays S v y

private theorem Song.congr {u u' : ℝ → L} {v v' : ℝ → M}
    (h : Song P S u v) (e : ∀ s, 0 ≤ s → u s = u' s)
    (f : ∀ s, 0 ≤ s → v s = v' s) : Song P S u' v' := by
  obtain ⟨x, y, p, hx, hy⟩ := h
  exact ⟨x, y, p, ⟨hx.band, fun hs => (hx.gt hs).trans (e _ hs)⟩,
    ⟨hy.band, fun hs => (hy.gt hs).trans (f _ hs)⟩⟩

private theorem Song.sup {u u' : ℝ → L} {v v' : ℝ → M}
    (h : Song P S u v) (h' : Song P S u' v') :
    Song P S (fun s => u s ⊔ u' s) (fun s => v s ⊔ v' s) := by
  obtain ⟨x, y, p, hx, hy⟩ := h
  obtain ⟨x', y', p', hx', hy'⟩ := h'
  exact ⟨_, _, p.sup p', ⟨hx.band.sup hx'.band, fun hs => by
    rw [Score.gt_sup, hx.gt hs, hx'.gt hs]⟩,
    ⟨hy.band.sup hy'.band, fun hs => by
      rw [Score.gt_sup, hy.gt hs, hy'.gt hs]⟩⟩

private theorem tap_play (h : D.Valid r v) {d : Tap K} (hd : d.Good S) (hs : 0 ≤ S) :
    Plays S (fun s => D.slot (d.piece s)) (D.taper d.f d.g) where
  band := by simpa only [Real.coe_toNNReal _ hs] using h.taper_range hd.le
  gt := fun h' ↦ h.gt_taper hd.f_step hd.g_step hd.le h'

private theorem weight_play (h : D.Valid r v) {q : Task p F}
    {a b : ℝ} (ha : 0 < a) (hab : a * max b 0 ≤ q.S)
    (e : ∀ s, 0 ≤ s → max (b - s/a) 0 = q.u.indexAt s) :
    Plays q.S (fun s => D.index (q.u.index p s)) ((D.weight p b).scale a) where
  band := ((h.weight_range p b).scale ha.le).mono (by simp) hab
  gt {s} hs := by
    rw [Score.gt_scale _ ha, h.gt_weight p b (div_nonneg hs ha.le), e s hs]
    rfl

omit [CutOK L] in
private theorem tap_sum (h : D.Valid r v) {d e : Tap K}
    (hd : d.Good S) (he : e.Good S) (s) :
    D.slot (d.piece s) ⊔ D.slot (e.piece s) ⊔ D.slot ((d+e).piece s) =
      D.slot (d.piece s + e.piece s) := by
  rw [Tap.sum, h.sup ((hd.step s).sup (he.step s)) ((hd.add he).step s),
    h.sup (hd.step s) (he.step s)]

theorem Task.Valid.song (h : D.Valid r v) (h' : E.Valid r' v') (sync : D.Sync E P)
    {q : Task p F} {w} (hq : q.Valid w) (le : F ≤ K) (k g) :
    ∃ x y, P.rel x y ∧ Plays q.S (q.tier le k g D) x ∧ Plays q.S (q.tier le k g E) y := by
  have tap {d : Tap K} (hd : d.Good q.S) : Song P q.S
      (fun s => D.slot (d.piece s)) (fun s => E.slot (d.piece s)) :=
    ⟨_, _, sync.taper h h' hd.f_step hd.g_step hd.le,
      tap_play h hd (by positivity), tap_play h' hd (by positivity)⟩
  have hS : 0 < q.S := zero_lt_one.trans hq.plan.one_lt
  apply Song.sup
  · obtain ⟨_, hr⟩ : ∃ w, q.r.Fits p w := hq.plan.fit
    obtain ⟨d, e, hd, he, dec⟩ := Tap.decompose le hr hS hq.plan.dies q.t k g
    exact (((tap hd).sup (tap he)).sup (tap (hd.add he))).congr
      (fun s hs ↦ (tap_sum h hd he s).trans (congrArg _ (dec s hs).symm))
      (fun s hs ↦ (tap_sum h' hd he s).trans (congrArg _ (dec s hs).symm))
  · obtain ⟨_, _, ha, hab, e⟩ := params hq
    exact ⟨_, _, (sync.weight _ _).scale _, weight_play h ha hab e, weight_play h' ha hab e⟩

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
