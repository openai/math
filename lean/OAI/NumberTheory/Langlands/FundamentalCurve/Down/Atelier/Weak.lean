module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import Mathlib.Tactic.LinearCombination

/-! 
Weak morphisms in palettes of transverse directions. The weak-arrow lemma.
A replacement for the Serre vanishing step in BSDRank, in Paper2 alignment. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atelier

open scoped Ac

variable {G : Ac} [Abel G] {J : Type} (S : Atelier G J) (j : J)
  {X Y Z W : G} (x : S.M X) (y : S.M Y) (z : S.M Z) (w : S.M W)
  {f : Mor X Y} {g : Mor Y Z} {e : IsoA X Y}

/-- Arrows generated multiplicatively by sound arrows and those good in one
of the directions p. -/
inductive Weak (S : Atelier G J) (p : Set J) :
    {X Y : G} → S.M X → S.M Y → Mor X Y → Prop where
  | ofSound {X Y : G} {x : S.M X} {y : S.M Y} {f : Mor X Y}
      (h : S.Sound x y f) : Weak S p x y f
  | cons {X Y Z : G} {x : S.M X} {y : S.M Y} {z : S.M Z}
      {f : Mor X Y} {g : Mor Y Z} {j : J}
      (hj : j ∈ p) (h : S.Good j x y f) (k : Weak S p y z g) :
      Weak S p x z (f ≫ₐ g)

/-- A cover detects integrality by weakness. -/
def Clears (cover : Set (Set J)) : Prop :=
  ∀ {X Y : G} {x : S.M X} {y : S.M Y} {f : Mor X Y},
    (∀ p ∈ cover, S.Weak p x y f) → S.Sound x y f

/-- Difference source minus graph. -/
def pole (f : Mor X Y) : ℝ := S.d j x ⊤ - S.d j (S.plus x y) f.graph

section Closure

variable {S j x y z w} {p : Set J}

namespace Weak

theorem single (hj : j ∈ p) (h : S.Good j x y f) : S.Weak p x y f := by
  simpa only [Mor.seq_aid] using cons hj h (.ofSound (S.good_aid _ y))

theorem pre (k : S.Weak p y z g) (h : S.Sound x y f) :
    S.Weak p x z (f ≫ₐ g) := by
  cases k with
  | ofSound k => exact ofSound (h.seq k)
  | cons hj k l =>
    rw [← Mor.seq_assoc]
    exact cons hj ((h.all _).seq k) l

theorem seq (h : S.Weak p x y f) (k : S.Weak p y z g) :
    S.Weak p x z (f ≫ₐ g) := by
  induction h with
  | ofSound h => exact k.pre h
  | cons hj h l ih =>
    rw [Mor.seq_assoc]
    exact cons hj h (ih k)

theorem neg (h : S.Weak p x y f) : S.Weak p x y (-f) := by
  simpa using h.pre (S.good_aid S.tr x).neg

open bip

private theorem left (h : S.Weak p x y f) (z : S.M Z) :
    S.Weak p (S.plus x z) (S.plus y z) (map f (aid Z)) := by
  induction h with
  | ofSound h => exact ofSound (h.map (S.good_aid ..))
  | cons hj h l ih =>
    simpa only [map_seq_map, Mor.seq_aid] using cons hj (h.map (S.good_aid ..)) ih

private theorem right (h : S.Weak p x y f) (z : S.M Z) :
    S.Weak p (S.plus z x) (S.plus z y) (map (aid Z) f) := by
  induction h with
  | ofSound h => exact ofSound ((S.good_aid ..).map h)
  | cons hj h l ih =>
    simpa only [map_seq_map, Mor.seq_aid] using cons hj ((S.good_aid ..).map h) ih

theorem map (h : S.Weak p x y f) {k} (hk : S.Weak p z w k) :
    S.Weak p (S.plus x z) (S.plus y w) (bip.map f k) := by
  simpa [map_seq_map] using (h.left z).seq (hk.right y)

theorem lift (h : S.Weak p x y f) {k} (hk : S.Weak p x z k) :
    S.Weak p x (S.plus y z) (bip.lift f k) := by
  rw [show bip.lift f k = bip.lift (aid X) (aid X) ≫ₐ bip.map f k by
    apply bip.ext_in <;> simp]
  exact (h.map hk).pre ((S.good_aid ..).lift (S.good_aid ..))

theorem desc (h : S.Weak p x y f) {k} (hk : S.Weak p z y k) :
    S.Weak p (S.plus x z) y (bip.desc f k) := by
  rw [show bip.desc f k = bip.map f k ≫ₐ bip.desc (aid Y) (aid Y) by
    apply bip.ext_out <;> simp]
  exact (h.map hk).seq (.ofSound ((S.good_aid ..).desc (S.good_aid ..)))

theorem add (h : S.Weak p x y f) {k} (hk : S.Weak p x y k) :
    S.Weak p x y (f + k) := by
  simpa [lift_desc] using (h.desc hk).pre ((S.good_aid ..).lift (S.good_aid ..))

/-- Weak descends to interval maps. -/
theorem descend (h : S.Weak p x y f) {q : Sq X Z} {r : Sq Y W}
    (hq : (S.proto S.tr).Sat x z q) (hr : (S.proto S.tr).Sat y w r)
    {k : Mor Z W} (e : q.Square r f k) :
    S.Weak p z w k := by
  induction h generalizing Z with
  | ofSound h => exact .ofSound (hq.descend hr e h)
  | @cons X Y U x y u f g j hj h h' ih =>
    let s := Sq.interval (f.push q.lo) (f.push q.hi)
    have lo : s.lo = _ := Sq.interval_lo (f.push_mono q.lo_le_hi)
    have hi : s.hi = _ := Sq.interval_hi _ _
    have fs : q.Carries s f := ⟨by rw [lo], by rw [hi]⟩
    have gs : s.Carries r g := by
      obtain ⟨l,m⟩ := e.carries
      constructor
      · rwa [lo, ← Mor.seq_push]
      · rwa [hi, ← Mor.seq_push]
    rw [e.unique (fs.square.seq gs.square)]
    let hs := S.sat_span S.tr y s
    exact cons hj ((sat_all hq j).descend (sat_all hs j) fs.square h) (ih hs hr gs.square)

end Weak

theorem Sub.weak (hg : S.Sub S.tr y z g)
    (h : S.Weak p x z (f ≫ₐ g)) : S.Weak p x y f := by
  apply Weak.descend h ((S.proto _).sat_refl _) ((sub_mono hg.monic).mp hg)
  intro a b
  simp +contextual

theorem Qu.weak (hf : S.Qu S.tr x y f)
    (h : S.Weak p x z (f ≫ₐ g)) : S.Weak p y z g := by
  apply Weak.descend h ((qu_epi hf.epic).mp hf) ((S.proto _).sat_refl _)
  intro a b
  simp +contextual

end Closure

/-- A cross-cancellation hypothesis. In the application, p consists of
two column tests, s,t correspond to their sum and difference, and it
follows from Cauchy-Schwarz on a PSD quadratic difference. -/
def Chord (p : Set J) (s t : J) : Prop :=
  ∀ {j}, j ∈ p → ∀ {X : G} (x y : S.M X) (U : Sb X),
    (∀ i, S.d i x U ≤ S.d i y U) →
    S.d j y U ≤ S.d j x U →
    S.d s y U - S.d s x U = S.d t y U - S.d t x U

theorem pole_nonneg (f : Mor X Y) : 0 ≤ S.pole j x y f :=
  sub_nonneg.mpr (S.graph_le ..)

theorem pole_eq_zero (f : Mor X Y) : S.pole j x y f = 0 ↔ S.Good j x y f := by
  rw [pole, sub_eq_zero, good_iff]
  exact ⟨Eq.le, fun h => h.antisymm (S.graph_le ..)⟩

variable {S j x y z w} {p : Set J} {s t : J} {x' : S.M X}

theorem Good.pole (h : S.Good j x y f) : S.pole j x y f = 0 :=
  (S.pole_eq_zero ..).mpr h

theorem Good.compare (h : S.Good j x' x (aid X)) (U : Sb X) :
    S.d j x' U ≤ S.d j x U := by
  simpa only [Mor.aid_push] using
    h.mono (Mor.monic_iff_ker.mpr (Mor.ker_aid _)) U

theorem Good.plus_right (h : S.Good j x' x (aid X)) (y : S.M Y) :
    S.Good j (S.plus x' y) (S.plus x y) (aid _) := by
  simpa only [bip.map_aid] using h.map (S.good_aid j y)

/-- Degrade source (use graph model instead) so the arrow becomes sound.
The degradation costs nothing in directions where it is already good. -/
theorem Good.degrade (h : S.Good j x y f) :
    ∃ x' : S.M X,
      S.Sound x' x (aid _) ∧ S.Good j x x' (aid _) ∧ S.Sound x' y f := by
  have m := Mor.Monic.of_seq (show (bip.lift (aid _) f ≫ₐ bip.fst).Monic by
    rw [bip.lift_fst]
    exact Mor.monic_iff_ker.mpr (Mor.ker_aid _))
  have s := S.sub_span S.tr (S.plus x y) m
  refine ⟨S.span (S.plus x y) (.mono _ m), ?_, ?_, ?_⟩
  · simpa only [bip.lift_fst] using s.good.seq (S.good_fst ..)
  · apply (s.all j).lift
    rw [Mor.aid_seq]
    exact (S.good_aid ..).lift h
  · simpa only [bip.lift_snd] using s.good.seq (S.good_snd ..)

/-- Change source while preserving the difference in poles. -/
theorem Chord.change (c : S.Chord p s t) (hj : j ∈ p)
    (h : S.Sound x' x (aid _)) (k : S.Good j x x' (aid _))
    (ih : S.pole s x' y f = S.pole t x' y f) :
    S.pole s x y f = S.pole t x y f := by
  have H := c hj x' x ⊤ (fun i => (h.all i).compare _) (k.compare _)
  have K := c hj _ _ f.graph (fun i => ((h.all i).plus_right y).compare _)
    ((k.plus_right y).compare _)
  unfold pole at *
  linear_combination H - K + ih

private theorem Weak.pre_diagonal (H : S.Weak p x y f) (c : S.Chord p s t)
    {i} (hi : S.Sound w x i) :
    S.pole s w y (i ≫ₐ f) = S.pole t w y (i ≫ₐ f) := by
  induction H generalizing w with
  | ofSound h => rw [((hi.seq h).all s).pole, ((hi.seq h).all t).pole]
  | cons hj h k ih =>
    obtain ⟨w', a, b, d⟩ := ((hi.all _).seq h).degrade
    rw [← Mor.seq_assoc]
    exact c.change hj a b (ih d)

/-- Weak-arrow lemma: the pole form has vanishing cross coefficient.
Applies to composites even though pole of composite isn't determined
by poles. -/
theorem Weak.diagonal (H : S.Weak p x y f) (c : S.Chord p s t) :
    S.pole s x y f = S.pole t x y f := by
  simpa using H.pre_diagonal c (S.good_aid ..)


variable {cover : Set (Set J)}

theorem Clears.sub (c : S.Clears cover)
    (hf : S.Sound x y f) (m : f.Monic)
    (split : ∀ p ∈ cover, ∃ g, f ≫ₐ g = aid X ∧ S.Weak p y x g) :
    S.Sub S.tr x y f := by
  have s := S.sub_span S.tr y m
  refine ⟨hf, m, le_antisymm ?_ (hf.range m)⟩
  rw [s.degree]
  apply Good.compare
  apply c
  intro p hp
  obtain ⟨g,e,hg⟩ := split p hp
  rw [← e]
  exact hg.pre s.good

theorem Clears.qu (c : S.Clears cover)
    (hf : S.Sound x y f) (m : f.Epic)
    (split : ∀ p ∈ cover, ∃ g, g ≫ₐ f = aid Y ∧ S.Weak p y x g) :
    S.Qu S.tr x y f := by
  have s := S.qu_span S.tr x m
  refine ⟨hf, m, le_antisymm ?_ ?_⟩
  · rw [add_comm, ← m.range]
    exact hf.total
  rw [s.degree]
  apply add_le_add_right
  apply Good.compare
  apply c
  intro p hp
  obtain ⟨g,e,hg⟩ := split p hp
  rw [← e]
  exact hg.seq (.ofSound s.good)

/-- The determinant push inequality for an interval maximum
is an equality in presence of weak splits on that interval. -/
theorem Clears.push (c : S.Clears cover) (hf : S.Sound x y f)
    {U : Sb X} {V : Sb Y} (im : f.push U = V)
    (split : ∀ p ∈ cover, ∃ g, g ≫ₐ f = aid Y ∧ S.Weak p y x g ∧ g.Sends V U)
    (j : J) :
    S.d j x U = S.d j y V + S.d j x (U ⊓ f.ker) := by
  have s : f.Sends U V := Mor.sends_iff_push.mpr im.le
  let u := S.span x (.mono _ U.incl_monic)
  let v := S.span y (.mono _ V.incl_monic)
  have hu : S.Sub S.tr u x U.incl := S.sub_span ..
  have hv : S.Sub S.tr v y V.incl := S.sub_span ..
  have q : S.Qu S.tr u v s.restrict := by
    apply c.qu
    · apply hv.lift
      rw [s.restrict_incl]
      exact hu.good.seq hf
    · apply Mor.epic_iff_range.mpr
      apply V.incl_monic.push_injective
      rw [← Mor.range_seq, s.restrict_incl, Mor.range_seq, U.range_incl,
        im, Mor.push_top, V.range_incl]
    · intro p hp
      obtain ⟨g,e,hg,t⟩ := split p hp
      refine ⟨t.restrict, V.incl_monic.cancel.mp ?_, hu.weak ?_⟩
      · rw [Mor.seq_assoc, s.restrict_incl, ← Mor.seq_assoc, t.restrict_incl,
          Mor.seq_assoc, e, Mor.seq_aid, Mor.aid_seq]
      · rw [t.restrict_incl]
        exact hg.pre hv.good

  have ker : s.restrict.ker = U.incl.pull f.ker := by
    rw [← Mor.ker_seq, ← s.restrict_incl, Mor.ker_seq, V.incl_monic.ker,
      Mor.pull_bot]
  have d := (q.all j).degree
  rw [ker, ← (hu.all j).degree, ← (hv.all j).degree, ← (hu.all j).push,
    Mor.push_pull, U.range_incl, V.range_incl, inf_comm, add_comm] at d
  exact d

end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
