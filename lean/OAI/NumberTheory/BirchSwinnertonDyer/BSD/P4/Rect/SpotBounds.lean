module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GuardSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Epic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Inc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# From finite spot bounds

* Star tests are finite.
* Quotient lemma for comparing paid stages along a pole
  or cutoff increase. Given short exact sequences at the stage
  and its guarded shift, the transition on quotients is guarded.
* Star tests on slabs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits P3.Stars SharedCat Tail

universe v
variable {p : Cfg} {C D : Type*} [Category.{v} C] [Abelian C]
  [Category* D] [Abelian D] {X : Raw p C} {r : Rate p} {q : Spot p}

namespace Spot

@[instance_reducible]
def sub {u} (h : u ≤ q.locus) : Spot p where
  locus := u
  ok := h.trans q.ok
  fix a b := q.fix (h _ a) (h _ b)

lemma inside_of_le {A} (a : q.inside A) {q' : Spot p} (l : q'.locus ≤ q.locus) :
    q'.inside A :=
  fun s => a ⟨_, l _ s.property⟩

lemma finite_range {I : Type} [Finite I] (f : I → q.Stars) :
    ∃ q' : Spot p, Finite q'.Stars ∧ q'.locus ≤ q.locus ∧ ∀ i, q'.locus (f i).val :=
  let le : (fun s => ∃ i, (f i).val = s) ≤ q.locus := by
    rintro _ ⟨i,rfl⟩
    exact (f i).property
  ⟨sub le, (Set.finite_range (fun i => (f i).val)).to_subtype, le, fun i => ⟨i,rfl⟩⟩

lemma finite_cut {b : BinaryCut ℝ Unit} (w : b.Within q.locus) :
    ∃ q' : Spot p, Finite q'.Stars ∧ q'.locus ≤ q.locus ∧ b.Within q'.locus := by
  let f : Bool × Bool → q.Stars
    | (false,false) => ⟨_, w.parent⟩
    | (false,true) => ⟨_, w.left⟩
    | (true,false) => ⟨_, w.right⟩
    | (true,true) => ⟨_, w.meet⟩
  obtain ⟨q', fin, l, a⟩ := finite_range f
  exact ⟨q', fin, l, a (false,false), a (false,true), a (true,false), a (true,true)⟩

variable {S : q.Stars ⥤ D}

omit [Abelian D] in
lemma subdivision_of_finite
    (h : ∀ q' : Spot p, [Finite q'.Stars] → ∀ l : q'.locus ≤ q.locus,
      Subdivision ((restrict l).obj S)) :
    Subdivision S where
  empty s := by
    obtain ⟨q', fin, l, a⟩ := finite_range (fun _ : Unit => s)
    exact (h q' l).empty ⟨_, a ()⟩
  pullback b w := by
    obtain ⟨q', fin, l, w'⟩ := finite_cut w
    exact (h q' l).pullback b w'

lemma shrink_of_finite
    (h : ∀ q' : Spot p, [Finite q'.Stars] → ∀ l : q'.locus ≤ q.locus,
      AcyclicShrink ((restrict l).obj S)) :
    AcyclicShrink S := by
  intro J e
  obtain ⟨q', fin, l, a⟩ := finite_range e.stars.obj
  exact h q' l { e with good := fun s hs => a ⟨s,hs⟩ }

lemma insert_of_finite
    (h : ∀ q' : Spot p, [Finite q'.Stars] → ∀ l : q'.locus ≤ q.locus,
      AcyclicInsert ((restrict l).obj S) p.span p.bw) :
    AcyclicInsert S p.span p.bw := by
  intro J e
  obtain ⟨q', fin, l, a⟩ := finite_range e.stars.obj
  exact h q' l { e with good := fun s hs => a ⟨s,hs⟩ }

lemma tests_of_finite
    (hs : ∀ q' : Spot p, [Finite q'.Stars] → ∀ l : q'.locus ≤ q.locus,
      Subdivision ((restrict l).obj S))
    (ha : ∀ q' : Spot p, [Finite q'.Stars] → ∀ l : q'.locus ≤ q.locus,
      AcyclicShrink ((restrict l).obj S))
    (hi : ∀ {r A}, StableOn X r A → ∀ q' : Spot p, [Finite q'.Stars] →
      ∀ l : q'.locus ≤ q.locus, q'.inside A →
      AcyclicInsert ((restrict l).obj S) p.span p.bw) :
    StarTests X S where
  toSubdivision := subdivision_of_finite hs
  shrink := shrink_of_finite ha
  insert h _ l a := insert_of_finite (q := sub l)
    (fun q' _ l' => hi h q' (l'.trans l) (fun s => a _ (l' _ s.property)))

section Helpers

variable {A B Z : q.Stars ⥤ C} {i : A ⟶ B} {π : B ⟶ Z}

lemma shrink_quotient (h : IsSES i π) (ha : AcyclicShrink A) (hb : AcyclicShrink B) :
    AcyclicShrink Z := by
  intro J e n pos
  have h' : IsSES (Functor.whiskerLeft e.stars i) (Functor.whiskerLeft e.stars π) :=
    .of_app fun _ => h.app _
  exact (h'.map (cubeFr J).cochainFunctor).les.exactAt₃ n (hb e n pos) (ha e (n+1) (by omega))

lemma shrink_zero (h : ∀ s, IsZero (A.obj s)) : AcyclicShrink A := by
  intro J e n _
  have z : IsZero (e.diagram A) := (Functor.isZero_iff _).mpr fun _ => h _
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    ((cubeFr J).cochainFunctor.map_isZero z)

variable (t : BinaryCut ℝ Unit) (w : t.Within q.locus)

omit [Abelian C] in
lemma cut_zero (h : ∀ s, IsZero (A.obj s)) : (cutSquare t w A).IsPullback := by
  let s := cutSquare t w A
  have : IsIso s.f₁₂ := (h _).isIso (h _) _
  have : IsIso s.f₃₄ := (h _).isIso (h _) _
  exact IsPullback.of_horiz_isIso ⟨s.fac⟩

lemma cut_top_epi (h : AcyclicShrink A) :
    Epi (cutSquare t w A).f₁₂ :=
  h.epi_single _ t.single_toLeft

lemma cut_bot_epi (h : AcyclicShrink A) :
    Epi (cutSquare t w A).f₃₄ :=
  h.epi_single _ t.single_rightMeet

lemma cut_squareSES (h : IsSES i π) :
    SquareSES (cutMap t w i) (cutMap t w π) :=
  ⟨h.app _, h.app _, h.app _, h.app _⟩

omit [Abelian C] in
lemma cut_comm {A' B' : q.Stars ⥤ C} {i' : A' ⟶ B'} {u : A ⟶ A'} {v : B ⟶ B'}
    (h : i ≫ v = u ≫ i') :
    cutMap t w i ≫ cutMap t w v = cutMap t w u ≫ cutMap t w i' :=
  congrArg (cutMap t w) h

end Helpers
end Spot

lemma Rate.le_shift (r : Rate p) (t) (a) : a ≤ a + r.guard t :=
  le_add_of_nonneg_right (r.nonneg t)

variable {a b : PVec p} {c d : ℝ}

lemma Spot.Paid.shift (ha : q.Paid r c a) (t) :
    q.Paid r c (a + r.guard t) :=
  ha.mono (r.le_shift t _)

namespace Strong

variable (h : Strong X r) [Finite q.Stars]

lemma mono_cut_k (ha : q.Paid r c a) (t : BinaryCut ℝ Unit) (w : t.Within q.locus) :
    Mono (Guard.k (cutSquare t w (h.upper ha))) :=
  (h.guard q ha t w).mono_k
    ((h.wide _ _).mono_inc (ha _) (r.le_shift t _))

omit [Finite q.Stars] in
lemma upper_shift_comm (ha : q.Paid r c a) (hb : q.Paid r d b)
    (cd : c ≤ d) (ab : a ≤ b) (t : BinaryCut ℝ Unit) :
    h.upperMap ha hb cd ab ≫ h.raise hb (r.le_shift t _) =
      h.raise ha (r.le_shift t _) ≫
        h.upperMap (ha.shift t) (hb.shift t) cd (add_le_add_left ab _) := by
  ext s
  let go := (ha s).trip (hb.shift t s) cd (ab.trans (r.le_shift t _))
  exact (h.carry_carry ((ha s).trip (hb s) cd ab) ((hb s).inc (r.le_shift t _)) go).trans
    (h.carry_carry ((ha s).inc (r.le_shift t _))
      ((ha.shift t s).trip (hb.shift t s) cd (add_le_add_left ab _)) go).symm

lemma quotient_guard {Z Z' : q.Stars ⥤ C} (g : Z ⟶ Z')
    (ha : q.Paid r c a) (hb : q.Paid r d b) (cd : c ≤ d) (ab : a ≤ b)
    (t : BinaryCut ℝ Unit) (w : t.Within q.locus)
    {π : h.upper hb ⟶ Z} {π' : h.upper (hb.shift t) ⟶ Z'}
    (s : IsSES (h.upperMap ha hb cd ab) π)
    (s' : IsSES (h.upperMap (ha.shift t) (hb.shift t) cd (add_le_add_left ab _)) π')
    (e : π ≫ g = h.raise hb (r.le_shift t _) ≫ π') :
    Guard (cutMap t w g) :=
  Guard.ses (Spot.cut_squareSES t w s) (Spot.cut_squareSES t w s').one.zero
    (Spot.cut_top_epi t w (h.shrink q ha)) (Spot.cut_bot_epi t w (h.shrink q ha))
    (Spot.cut_comm t w (h.upper_shift_comm ha hb cd ab t)) (Spot.cut_comm t w e)
    (h.guard q ha t w) (h.guard q hb t w)
    (h.mono_cut_k (ha.shift t) t w) (h.mono_cut_k (hb.shift t) t w)

end Strong

namespace FrameLaw

variable (h : FrameLaw X r)

def sliceSee (ha : q.Paid r c a) (I : Slab) :
    h.upper ha ⟶ h.slice q I where
  app _ := X.see ..
  naturality _ _ f := (h.see_turn (ha.go f) _).symm

lemma sliceSee_ses (ha : q.Paid r d a) (cd : c ≤ d) :
    IsSES (h.pushCut ha cd) (h.sliceSee ha ⟨c,d⟩) :=
  .of_app fun s => h.see_ses cd (ha s)

end FrameLaw

namespace Strong

variable (h : Strong X r) (q : Spot p) [Finite q.Stars] (I : Slab)

lemma slice_shrink : AcyclicShrink (h.slice q I) := by
  rcases le_total I.hi I.lo with k | k
  · exact Spot.shrink_zero fun s => h.step_empty _ I k
  · obtain ⟨a, ha⟩ := (q.eventually_paid r I.hi).exists
    exact Spot.shrink_quotient (h.sliceSee_ses ha k) (h.shrink q _) (h.shrink q ha)

lemma slice_subdivision : Subdivision (h.slice q I) where
  empty s := h.step_dead (q.play s) I
  pullback t w := by
    rcases le_total I.hi I.lo with k | k
    · exact Spot.cut_zero (A := h.slice q I) t w fun s => h.step_empty _ I k
    · obtain ⟨a, ha⟩ := (q.eventually_paid r I.hi).exists
      have g := h.quotient_guard (𝟙 (h.slice q I)) (ha.lower k) ha k le_rfl t w
        (h.sliceSee_ses ha k) (h.sliceSee_ses (ha.shift t) k) (by
          rw [Category.comp_id]
          ext s
          exact (h.carry_see ((ha s).inc (r.le_shift t a)) I).symm)
      exact Guard.pullback g (Spot.cut_top_epi t w (h.slice_shrink q I))

end Strong

lemma Valid.slice_tests_impl (x : Valid X) (q : Spot p) (I : Slab) :
    StarTests X (x.sight.slice q I) :=
  Spot.tests_of_finite
    (fun q' _ _ => x.spec.slice_subdivision q' I)
    (fun q' _ _ => x.spec.slice_shrink q' I)
    (fun h q' _ _ a => h.insert_slice q' a I)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
