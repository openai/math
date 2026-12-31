module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Leak
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Needle

/-!
# Focusing at a star
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

open DC Filter Function

namespace Space

lemma off (h : Space b q x y c d) (w : Woven q c A) :
    Off A ∅ (b.cuts x) d 1 := by
  simpa using w.boom_heat h.legal h.rect {y} (by simpa using h.room)

lemma pure (h : Space b q x y c d) (w : Woven q c A)
    (cold : q.w d y ≤ -c y) :
    (A.slot (b.cuts x) d).Pure 1 :=
  (w.boom_tepid h.legal h.out h.rect cold h.room).1

/-- Demand inducing a drop far enough for cold concentration. -/
def pit (_h : Space b q x y c d) (i : ℕ) :=
  max 0 (q.w d i + c i + b.fee x i)

lemma pit_nn (h : Space b q x y c d) (i) : 0 ≤ h.pit i := le_max_left ..

end Space

structure Star (h : Space b q x y c d) (G r : ℝ) where
  ε : ℝ
  tiny : 0 < ε
  cold : q.w d y + 4*ε ≤ 0
  H : ℝ
  high : 0 < H
  m : ℝ
  u : ℝ
  deep : q.w d x + G + c x + b.fee x x ≤ m - u

variable {h : Space b q x y c d} {G r : ℝ}

namespace Star

structure Beam (s : Star h G r) where
  F : Seam K
  lag : ℝ
  needle : Needle F r lag s.H
  mass : F.mass = s.m
  tax : q.P.Allows F s.u s.ε

def Beam.cuts {s : Star h G r} (a : Beam s) :=
  insert (seam x y a.F) (b.cuts x)

def far (s : Star h G r) : Filter (Beam s) := comap Beam.lag atBot

lemma far_lag (s : Star h G r) : Tendsto Beam.lag s.far atBot := tendsto_comap

lemma exists_far (h : Space b q x y c d) (cold : q.w d y < 0) (G) (hr : 0 < r) :
    ∃ s : Star h G r, s.far.NeBot := by
  obtain ⟨H,m,u,hH,deep,a⟩ := early q.P hr (q.w d x + G + c x + b.fee x x)
  let s : Star h G r := ⟨- q.w d y / 4, by linarith, by linarith,
    H,hH,m,u,by linarith⟩
  use s
  rw [far,comap_neBot_iff]
  intro t ht
  obtain ⟨d,td,F,n,f,tax⟩ := (Eventually.and ht (a _ s.tiny)).exists
  exact ⟨⟨F,d,n,f,tax⟩,td⟩

variable {s : Star h G r} (a : Beam s)

lemma Beam.tree : LoomTree (shortRoad K) (insert y (b.axes x)) a.cuts :=
  h.legal.beam_tree h.out a.needle.nn a.needle.short

structure Mood (s : Star h G r) (g : ℕ → ℝ) (e : Paint K) : Prop where
  ok (i) : i ≠ y → g i ≤ c i
  thin : g y ≤ s.ε
  slide : ∃ Y, Pole.width Y ≤ s.ε ∧ e = d+mark y Y

variable {g : ℕ → ℝ} {e : Paint K}

lemma Mood.room (m : Mood s g e) : Space b q x y g e := by
  obtain ⟨Y,_,rfl⟩ := m.slide
  exact (h.slide Y).mono m.ok

lemma Mood.w (m : Mood s g e) (i) (n : i ≠ y) : q.w e i = q.w d i := by
  obtain ⟨Y,_,rfl⟩ := m.slide; simp [n]

lemma Mood.yr (m : Mood s g e) : q.w e y + g y ≤ -s.ε := by
  obtain ⟨Y,n,rfl⟩ := m.slide
  rw [q.w_mark,Finsupp.single_eq_same]
  linarith [s.cold,s.tiny,m.thin]

lemma Mood.cold (m : Mood s g e) : q.w e y ≤ -g y := by
  linarith [m.yr,s.tiny]

lemma Beam.focus [Fabric.ForestTheorem] (m : Mood s g e)
    (w : Woven q g A) (drop : b.Drop q g A x h.pit G) :
    (A.slot a.cuts e).Pure 1 ∧
      Injective ((A.res (Set.subset_insert (seam x y a.F) (b.cuts x)) e).H 1) := by
  refine w.focus h.legal h.out a.needle.nn a.needle.short a.needle.pos.ne'
    m.room.rect m.cold ?_ (drop.beam_cold w h.legal h.out m.room.rect a.tax ?_ ?_ ?_)
  · intro i hi; exact m.room.lit.hot i (by rintro rfl; simp at hi)
  · rw [a.mass,m.w x h.ne]
    linarith [m.ok x h.ne,s.deep]
  · linarith [Seam.mass_nonneg a.needle.pos_flip.le,m.yr]
  · intro i hi _
    have n : i ≠ y := by rintro rfl; exact h.out hi
    rw [m.w i n]
    refine le_trans (add_le_add (add_le_add le_rfl (m.ok i n)) le_rfl) (le_max_right ..)

end Star

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
