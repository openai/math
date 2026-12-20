module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.AxisSplit
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.BandSplit
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Closure

/-!
# A common chart for band cuts and opposite pairs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace Page
variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Page T E ι} {w : ℝ} {B : Box} {C : Set T.Color} {P Q : Labels T E ι}

/-- Intermediate chart specification. -/
structure Rooted (p : Page T E ι) (w : ℝ) (B : Box) (C : Set T.Color) (P Q : Labels T E ι)
    (D : EventChart (p.L w) (Age.law B p.span)) : Prop where
  lo : D.lo = ⊥
  hi : D.hi = p.packet w B C
  scale : D.scale = p.scale C
  event {U} (hU : IsLowerSet U) : D.Has (Prod.snd ⁻¹' U) (p.event w B C P U)
  left (n : Notch B) : D.Has {r | r.x ≤ n.x} (p.packet w (B.withBand n.lband) C)
  right (n : Notch B) : D.Has {r | r.x ≤ n.x}ᶜ (p.packet w (B.withBand n.rband) C)
  rear (m : Axis p C P Q) : D.Has {r | r.y m.i ≤ m.d}ᶜ (m.right w B)

namespace Rooted

private def root (C : Set T.Color) (h : p.Geometry) (hw : B.mass ≤ w) (hP : Named T P) :
    Prechart (p.L w) (Age.law B p.span) where
  lo := ⊥
  hi := p.packet w B C
  scale := p.scale C
  scale_nonneg := p.scale_nonneg C
  Has s x := ∃ U, IsLowerSet U ∧ s = Prod.snd ⁻¹' U ∧ x = p.event w B C P U
  empty := ⟨∅, isLowerSet_empty, rfl, (h.event_empty hw C P).symm⟩
  univ := ⟨univ, isLowerSet_univ, rfl, (h.event_univ hw C P).symm⟩
  nullMeasurable := by
    rintro _ _ ⟨U, hU, rfl, _⟩
    change NullMeasurableSet _ (Measure.prod (volume.restrict B.oc) (fiber B.h p.span))
    exact (nullMeasurable_fiber hU B.h p.span).preimage Measure.quasiMeasurePreserving_snd
  len_eq := by
    rintro _ _ ⟨U, hU, rfl, rfl⟩
    rw [h.len_event hw C hP hU, len_bot, zero_add, law_snd, mul_assoc]
  has_union := by
    rintro _ _ _ _ ⟨U, hU, rfl, rfl⟩ ⟨V, hV, rfl, rfl⟩
    exact ⟨_, hU.union hV, rfl, (h.event_union hw C hP hU hV).symm⟩
  has_inter := by
    rintro _ _ _ _ ⟨U, hU, rfl, rfl⟩ ⟨V, hV, rfl, rfl⟩
    exact ⟨_, hU.inter hV, rfl, (h.event_inter hw C hP hU hV).symm⟩

private def e : Notch B ⊕ Axis p C P Q → Set (Age ι)
  | .inl n => {r | r.x ≤ n.x}
  | .inr m => {r | r.y m.i ≤ m.d}

private def pair (h : p.Geometry) (hw : B.mass ≤ w) (hP : Named T P) (hQ : Named T Q) :
    Notch B ⊕ Axis p C P Q → Duo (p.packet w B C)
  | .inl n => n.duo h hw C
  | .inr m => m.duo h hw hP hQ

private lemma fit (h : p.Geometry) (hw : B.mass ≤ w) (hP : Named T P) (hQ : Named T Q)
    (i j : Notch B ⊕ Axis p C P Q) :
    (pair h hw hP hQ i).Fits (pair h hw hP hQ j) := by
  have aux (n : Notch B) (m : Axis p C P Q) :
      (n.duo h hw C).Fits (m.duo h hw hP hQ) := by
    constructor
    · dsimp only [Axis.duo]
      rw [m.left_eq h]
      exact n.split h hw C hP (lower_axisTest ..)
    · dsimp only [Axis.duo]
      rw [m.right_eq h]
      exact n.split h hw C hQ (lower_axisTest ..)
  rcases i with a|a <;> rcases j with b|b
  · exact a.fits b h hw C
  · exact aux a b
  · exact (aux b a).symm
  · exact a.fits b h hw hP hQ

private lemma has_axis (h : p.Geometry) (hw : B.mass ≤ w)
    (hP : Named T P) (hQ : Named T Q) (m : Axis p C P Q) :
    (root C h hw hP).Has (e (B := B) (.inr m)) (pair h hw hP hQ (.inr m)).l :=
  ⟨_, lower_axisTest .., rfl, m.left_eq h⟩

private def req (h : p.Geometry) (hw : B.mass ≤ w) (hP : Named T P) (hQ : Named T Q) :
    Requests (root C h hw hP) (Notch B ⊕ Axis p C P Q) where
  e := e
  left i := (pair h hw hP hQ i).l
  right i := (pair h hw hP hQ i).r
  measurable := by
    rintro (n|m)
    · exact (measurableSet_le measurable_fst measurable_const).nullMeasurableSet
    · exact (has_axis h hw hP hQ m).nullMeasurable
  disjoint i := (pair h hw hP hQ i).disj
  cover i := (pair h hw hP hQ i).total
  split_left i j := (fit h hw hP hQ i j).1
  split_right i j := (fit h hw hP hQ i j).2
  split_root := by
    rintro _ _ i ⟨U, hU, rfl, rfl⟩
    rcases i with n|m
    · exact n.split h hw C hP hU
    · exact m.split h hw hP hQ hU
  len_root := by
    rintro _ _ (n|m) hx
    · obtain ⟨U, hU, rfl, rfl⟩ := hx
      exact n.len_left h hw C hP hU
    · rw [(hx.inter (has_axis h hw hP hQ m)).len_eq,
        show (root C h hw hP).lo = ⊥ from rfl, len_bot, zero_add]
  chain := by
    rintro (n|m) j
    · right
      rcases j with n'|m'
      · right
        rcases le_total n.x n'.x with he|he
        · exact Or.inl ⟨fun _ hx => le_trans hx he, n.mono_left n' h hw C he⟩
        · exact Or.inr ⟨fun _ hx => le_trans hx he, n'.mono_left n h hw C he⟩
      · exact Or.inl (has_axis h hw hP hQ m')
    · exact Or.inl (has_axis h hw hP hQ m)

end Rooted

lemma Geometry.rooted (h : p.Geometry) (hw : B.mass ≤ w) (C)
    (hP : Named T P) (hQ : Named T Q) :
    ∃ D, p.Rooted w B C P Q D := by
  obtain ⟨D, lo, hi, scale, event, side⟩ :=
    (Rooted.req (C := C) h hw hP hQ).adjoin rfl
  exact ⟨D.extend, {
    lo := lo
    hi := hi
    scale := scale
    event hU := (event ⟨_, hU, rfl, rfl⟩).extend
    left n := (side (.inl n)).1.extend
    right n := (side (.inl n)).2.extend
    rear m := (side (.inr m)).2.extend }⟩

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
