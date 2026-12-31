module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HP
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HS
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Couple
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
/-- Hyper twists. -/
abbrev HD := Twist (HP I K) (HS I K)

/-- Short seams only. -/
def Twist.AllShort (d : HD I K) : Prop := ∀ r, (d.2 r).Short

variable (I K) in
def hRoad : Roads (HS I K) := fun _ _ x => x.Short

structure PaintFit (f : RowSeq I (Paint K)) : Prop where
  pole (j : ℕ) : PoleFit (fun n i => (f n i).1 j)
  seam (r : Pair) : SeamFit (fun n i => (f n i).2 r)
  axes : ∃ s : Finset ℕ, ∀ᶠ n in uf.f, ∀ i, (f n i).axes ⊆ s

lemma Draw.axes {d : HD I K} {f : RowSeq I (Paint K)} (h : Draw d f) :
    ∀ᶠ n in uf.f, ∀ i, (f n i).axes ⊆ d.axes := by
  filter_upwards [h.fst.support,h.snd.support] with n hn kn i
  exact Finset.union_subset_union (hn i) (Finset.biUnion_subset_biUnion_of_subset_left _ (kn i))

lemma Draw.paintFit {d : HD I K} {f : RowSeq I (Paint K)} (h : Draw d f) : PaintFit f :=
  ⟨fun j => (h.fst.get j).poleFit, fun r => (h.snd.get r).seamFit, _, h.axes⟩

/-- As `reps d n i`, with return type helpful for field notation. -/
abbrev Twist.rep (d : HD I K) (n : ℕ) (i : I n) : Paint K := reps d n i

namespace HD

lemma within_finite {s : Set ℕ} (hs : s.Finite) : (Pair.within s).Finite :=
  (hs.prod hs).preimage (f := fun r : Pair => (r.i,r.j))
    (Function.Injective.injOn (by
      intro _ _ h; exact Pair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))

private lemma exists_draw (f : RowSeq I (Paint K)) (h : PaintFit f) :
    ∃ d : HD I K, Draw d f := by
  obtain ⟨s,hs⟩ := h.axes
  obtain ⟨a,ha⟩ := exists_draw_fin (f := fun n i => (f n i).1)
    s (by
      filter_upwards [hs] with n hn i
      exact Finset.subset_union_left.trans (hn i)) (fun j => ⟨_, HP.draw_mk _ (h.pole j)⟩)
  obtain ⟨b,hb⟩ := exists_draw_fin (f := fun n i => (f n i).2)
    (within_finite s.finite_toSet).toFinset (by
      filter_upwards [hs] with n hn i
      intro r hr; rw [Set.Finite.mem_toFinset]
      by_contra e
      exact Finsupp.mem_support_iff.mp hr ((Twist.axes_subset.mp (hn i)).2 r e))
    (fun r => ⟨_, HS.draw_mk _ (h.seam r)⟩)
  exact ⟨(a,b),ha.pair hb⟩

/-- Constructor from arrays. -/
@[no_expose]
def mk (f : RowSeq I (Paint K)) (h : PaintFit f) : HD I K :=
  (exists_draw f h).choose

lemma draw_mk (f : RowSeq I (Paint K)) (h : PaintFit f) : Draw (mk f h) f :=
  (exists_draw f h).choose_spec

def const (I) : Paint K →+ HD I K :=
  (Finsupp.mapRange.addMonoidHom (HP.const I)).prodMap
    (Finsupp.mapRange.addMonoidHom (HS.const I))

lemma draw_const (d : Paint K) : Draw (const I d) (fun _ _ => d) := by
  have h := (draw_fin_const (HP.const I) (.id _) HP.draw_const d.1).pair
    (draw_fin_const (HS.const I) (.id _) HS.draw_const d.2)
  refine h.iff.mpr (Eventually.of_forall fun n i => ?_)
  ext <;> rfl

end HD

variable {a : ℕ →₀ HP I K} {b : Pair →₀ HS I K} {p : HP I K} {s : HS I K} {d : HD I K}

namespace Draw

lemma rect {f} (h : Draw a f) : Draw (rect a : HD I K) (fun n i => rect (f n i)) :=
  h.pair draw_zero

lemma mark {f} (h : Draw p f) (j) : Draw (mark j p : HD I K) (fun n i => mark j (f n i)) :=
  (h.single j).rect

lemma web {f} (h : Draw b f) : Draw (web b : HD I K) (fun n i => web (f n i)) :=
  draw_zero.pair h

lemma stitch {f} (h : Draw s f) (r) :
    Draw (stitch r s : HD I K) (fun n i => stitch r (f n i)) :=
  (h.single r).web

lemma seam {f} (h : Draw s f) (j k) :
    Draw (seam j k s : HD I K) (fun n i => seam j k (f n i)) := by
  rcases lt_trichotomy j k with e|rfl|e
  · simp only [seam_of_lt e]
    exact h.stitch _
  · simp only [seam_self]; exact draw_zero
  · simp only [seam_of_gt e]
    exact h.turn.stitch _

lemma read {f : RowSeq I (Paint K)} (h : Draw d f) (j k) :
    Draw (d.read j k) (fun n i => (f n i).read j k) := by
  rcases lt_trichotomy j k with e|rfl|e
  · simp only [Twist.read_of_lt _ e]; exact h.snd.get _
  · simp only [Twist.read_self]; exact draw_zero
  · simp only [Twist.read_of_gt _ e]; exact (h.snd.get _).turn

end Draw

namespace Slices

@[scoped ultra_rule] lemma reel_d {f : RowSeq I (Paint K)} (h : PaintFit f) :
    HD.mk f h = reel (HD.draw_mk f h) := rfl

@[scoped ultra_rule] lemma reel_dconst (x : Paint K) :
    HD.const I x = reel (HD.draw_const x) := rfl

@[scoped ultra_rule] lemma reel_rect {f} (h : Draw a f) :
    rect (reel h) = reel h.rect := rfl

@[scoped ultra_rule] lemma reel_web {f} (h : Draw b f) :
    web (reel h) = reel h.web := rfl

@[scoped ultra_rule] lemma reel_mark {f} (h : Draw p f) (j) :
    mark j (reel h) = reel (h.mark j) := rfl

@[scoped ultra_rule] lemma reel_stitch {f} (h : Draw s f) (r) :
    stitch r (reel h) = reel (h.stitch r) := rfl

@[scoped ultra_rule] lemma reel_seam {f} (h : Draw s f) (j k) :
    seam j k (reel h) = reel (h.seam j k) := rfl

@[scoped ultra_rule] lemma reel_read {f} (h : Draw d f) (j k) :
    (reel h).read j k = reel (h.read j k) := rfl

end Slices

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
