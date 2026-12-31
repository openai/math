module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Prelude
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Cascade.Flow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Read
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Power

/-!
# Playing raw cascades on desks
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp Concerto Studio REC
open scoped ENNReal

namespace Gait.Orchestra

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} (O : Orchestra K E) (d : Desk K)

theorem steady
    (lower : ∀ x, O.standard.LowerOK x)
    (finite : ∀ x k, (O.voice x k).rank ≠ ∞)
    (stable : ∀ {x y} (f : Label K), x ≠ y → f.Valid → ∀ k, E.Stable (O.gear x y f k))
    (framed : ∀ {x y} (f : Label K), x ≠ y → f.Valid →
      O.standard.Framed (x := x) (y := y) f) :
    (O.tactus d).Steady where
  lower := lower
  finite := finite
  stable ok := stable _ ok.1 ok.2
  framed ok := framed _ ok.1 ok.2
  lag_mono {x y f} _ := Label.next_mono f
  chart {x y f} _ := by
    obtain ⟨U,C,h⟩ := Label.eventually_cheap f
    refine ⟨(U,C), ?_⟩
    have s : Tendsto dy atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
    exact s.eventually h
  legal_mono h le :=
    ⟨h.1,h.2.mono (Nat.pow_le_pow_right (by decide) le)⟩
  lag_le {x y c f k} h := by
    change Label K at f
    calc
      (2:ℕ) ^ f.next k ≤ 2 ^ (k + f.lag) :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      _ = 2^k * 2^f.lag := pow_add ..
      _ ≤ 2^k * 2^k := Nat.mul_le_mul_left _ h.2.day
      _ = (2^k)^2 := (sq _).symm
  boost_ok b := ⟨b.1, b.2.valid⟩
  boost_lag {x y f} b k := by
    change Label K at f
    change k + f.lag - 1 = _
    rw [b.2.lag,add_zero]
  genuine _ _ _ _ m := ⟨m.1,m.2.1⟩
  boost {_ x y} hη ne := by
    obtain ⟨l,al,b⟩ := d.exists_booster y hη
    exact ⟨l,⟨ne,al⟩,ne,b⟩

theorem drive_iff {x y : ℕ} {l : ℕ → Label K} {k} :
    (O.tactus d).Drive (x := x) (y := y) l k ↔ x ≠ y ∧ Drive l k := by
  constructor
  · intro h
    obtain ⟨n,ne,v⟩ := h.ok.exists
    obtain ⟨⟨U,C⟩,f⟩ := h.legal
    exact ⟨ne,h.fine,h.reaches,h.ok.mono (fun _ o => o.2),U,C,f.mono fun _ g => g.2⟩
  · rintro ⟨ne,h⟩
    obtain ⟨U,C,e⟩ := h.cheap
    exact ⟨h.swift,h.reaches,(U,C),(h.valid.and e).mono fun _ v => ⟨⟨ne,v.1⟩,v.2⟩⟩

variable {U : Zoom E} {I : Batch} {J : Type} [Fintype J]
  {F : Fabric U.target.R (HD I K)} (M : CX.Roll F J)
  (digit : ∀ x k, O.standard.Pulse U I x k → d.Mark F J x k)

/-- Cascade built from the raw port system and a change of representation for prefixes. -/
def pedal : Cascade O.standard U I where
  Mark := d.Mark F J
  Thread := d.Rollup F J
  lower x j k := d.lower x k j
  peek := d.peek
  Match := fun {x y} => d.Match M x y
  Lines A η q := d.Lines M A η q ∧ ∀ x ∉ A, q x = 0
  digit := digit

variable (st : (O.tactus d).Steady) (ay : d.Assay M)
include st ay

theorem rides_iff {x y} (ne : x ≠ y) {l : Label K} (v : l.Valid)
    (a : d.Rollup F J x) (b : d.Rollup F J y) :
    (O.pedal d M digit).Rides (O.tactus d) l a b ↔ d.On M x y l a b := by
  constructor
  · intro h
    refine ay.on_of_matches ne v ?_
    intro k k'
    obtain ⟨j,t,le⟩ := st.beyond (f := l) ⟨ne,v⟩ k'
    exact ⟨j,le,((O.drive_iff d).mp t).2,h _ t⟩
  · intro h k t
    exact ay.match_of_on ne ((O.drive_iff d).mp t).2 h

omit st in
theorem line_span {A : Set ℕ} {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) {q}
    (h : d.Lines M A η q) : d.Lines M A θ q := by
  intro x hx y hy ne
  exact (ay.read ne hθ hη _ _).mpr ((ay.read ne hη hη _ _).mp (h x hx y hy ne))

theorem pedal_alive (v : d.Valid) : (O.pedal d M digit).Alive (O.tactus d) where
  peek_lower k' j' le q := v.lower_peek q k' j' le
  peek_ext h := v.peek_ext h
  knit f g := (v.series_eq (f := f) (fun k m => g m k)).exists
  zero _ := Span.zero
  sub _ := Span.sub
  predict {_ _ _ _} boost dr {_} h := ay.predict boost.1 ((O.drive_iff d).mp dr).2 boost.2 h Span.zero
  descend {_ _ _ _ _} f g le {_ _} h := by
    obtain ⟨ne,f'⟩ := (O.drive_iff d).mp f
    exact ay.downgrade ne le ((O.drive_iff d).mp g).2 f' h
  lines hη := by
    constructor
    · rintro ⟨h,s⟩
      refine ⟨s,fun x hx y hy l m => ?_⟩
      apply (O.rides_iff d M digit st ay m.1 m.2.1 _ _).mpr
      exact (ay.read m.1 hη hη _ _).mp (h x hx y hy m.1) l m.2
    · rintro ⟨s,h⟩
      refine ⟨?_,s⟩
      intro x hx y hy ne
      apply (ay.read ne hη hη _ _).mpr
      exact fun l a => (O.rides_iff d M digit st ay ne a.1 _ _).mp (h x hx y hy l ⟨ne,a⟩)
  span hη hθ _ h := ⟨line_span d M ay hη hθ h.1,h.2⟩
  extend {S η q} hη many {x} _ ln := by
    have non : (S : Set ℕ).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp many
    obtain ⟨q',ln',eq⟩ := ay.extend hη non q ln.1
    let p : ∀ y, d.Rollup F J y := fun y => if y ∈ insert x S then q' y else 0
    refine ⟨p, ⟨?_,fun y hy => ite_eq_right hy⟩,
      fun y hy => (ite_eq_left (Finset.mem_insert_of_mem hy)).trans (eq y hy)⟩
    intro i hi j hj ne
    unfold p
    rw [ite_eq_left (show i ∈ insert x S from hi),ite_eq_left (show j ∈ insert x S from hj)]
    exact ln' i trivial j trivial ne
