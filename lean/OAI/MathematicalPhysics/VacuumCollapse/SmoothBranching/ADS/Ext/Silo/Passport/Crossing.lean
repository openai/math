module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportPortfolio

/-!
# Crossing from the quiet annulus

Assembling wave-packet geometry checks across different regimes — thin,
short chords near the quiet annulus (the first three rows), longer-range
geometry elsewhere. These do interact. We use the interface
`D.Geo.Pair`: for example a new relay chord can meet an earlier short
chord if

* the nomination agrees with the quiet metric where the short chord
  is actually relevant, and
* on a zone including these points the relay geometry itself passes
  velocity clearance tests (the cuff).

We give modular checks for one year (`Inner.merge`), its relation to
another (`Inner.after`), and meeting a short-chord guest. Each half
attests to its own repertoire of geometry for the weather in effect;
the assembly uses their proofs of compliance with the above interface
to additionally license all the crossings, in the sense needed for the
full solver (see `Contracts`).

The zone can change from year to year: for example, for meeting a chord
of the year ahead one can use a very thin strip. But if the *short*
chords of the year in progress can overlap longer-range chords from
ahead, we take care to test those on a bigger strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc DSL Tabs T.Glide
open D.Geo (Skein)
open D.Geo.Pair (Hem Lapel)

variable [Request] [Design]

/-- Part serviced by short chords. -/
def inner (s : Finset Year.Cell) : Finset Year.Cell := s.filter (fun a => a.rank.val < 3)

def outer (s : Finset Year.Cell) : Finset Year.Cell := s.filter (fun a => 3 ≤ a.rank.val)

variable {s s' : Finset Year.Cell}

theorem mem_inner {a} : a ∈ inner s ↔ a ∈ s ∧ a.rank.val < 3 :=
  Finset.mem_filter

theorem mem_outer {a} : a ∈ outer s ↔ a ∈ s ∧ 3 ≤ a.rank.val :=
  Finset.mem_filter

theorem inner_mono (h : s ⊆ s') : inner s ⊆ inner s' :=
  fun _ ha => mem_inner.mpr ((mem_inner.mp ha).imp_left (fun h' => h h'))

theorem outer_mono (h : s ⊆ s') : outer s ⊆ outer s' :=
  fun _ ha => mem_outer.mpr ((mem_outer.mp ha).imp_left (fun h' => h h'))

theorem inner_or_outer {a} (ha : a ∈ s) : a ∈ inner s ∨ a ∈ outer s := by
  rw [mem_inner, mem_outer, ← and_or_left]
  exact ⟨ha, lt_or_ge _ _⟩

theorem inner_lt_outer {a a'} (ha : a ∈ inner s) (ha' : a' ∈ outer s') : a < a' := by
  have h := (mem_inner.mp ha).2.trans_le (mem_outer.mp ha').2
  exact Year.Cell.lt_iff.mpr (.inl h)

variable [Zoom] [Forecast] {ρ : Type}

abbrev occ (Z : Set K4) : Set (Tabs.State ρ) := Prod.snd ⁻¹' Z

/-- License for the inner part of a portfolio, backed by skeins of
short chords for annulus `b` and interacting in zone `Z`. -/
structure Inner (P : Weather ρ) (t : Toll) (p : Portfolio ρ) (s : Finset Year.Cell)
    (b : Ann K) (Z : Set K4) (σ : ℝ) (c : Year.Cell → Bool → Skein) : Prop where
  valid : p.Valid P t (inner s)
  quiet (v) {x} : x ∈ Z → p.base v x = b.gCart x
  bill {a} : a ∈ inner s →
    Skein.Bill (c a) P (p.gear t a) t.wide σ p.base (p.stave a) (p.mast a)
  occupies {a} : a ∈ inner s → ∀ e, Skein.Occupies (fun v => (p.stave a v).wing e) (occ Z)
  ann {a} : a ∈ inner s → ∀ e, (c a e).b = b

/-- License for the outer part of a portfolio. -/
structure Outer (P : Weather ρ) (t : Toll) (p : Portfolio ρ) (s : Finset Year.Cell)
    (b : Ann K) (Z : Set K4) (σ : ℝ) : Prop where
  valid : p.Valid P t (outer s)
  lapel {a} : a ∈ outer s →
    Lapel P t.wide σ (p.gear t a) b.gCart (occ Z) (p.stave a) (p.mast a)

/-- Clearance of outer pens to be a counterpart to short chords even
if those come later. Can be on a larger zone. -/
abbrev Allow (P : Weather ρ) (t : Toll) (p : Portfolio ρ) (s : Finset Year.Cell)
    (b : Ann K) (Z : Set K4) (σ : ℝ) :=
  ∀ a ∈ outer s, ∀ e, Hem P t.wide σ t.charge b.gCart (occ Z) (p.ruling a e)

variable {P P' : Weather ρ} {t : Toll} {p q : Portfolio ρ}
  {b : Ann K} {Z Z' : Set K4} {σ σ' : ℝ} {c c' : Year.Cell → Bool → Skein}

theorem Outer.mono (h : Outer P t p s b Z σ) (hP : P' ⊆ P) (hs : s' ⊆ s) (hz : Z' ⊆ Z) :
    Outer P' t p s' b Z' σ where
  valid := (h.valid.mono (outer_mono hs)).sub hP
  lapel ha := (h.lapel (outer_mono hs ha)).sub hP (Set.preimage_mono hz)

theorem Allow.mono (h : Allow P t p s b Z σ) (hP : P' ⊆ P) (hs : s' ⊆ s) (hz : Z' ⊆ Z) :
    Allow P' t p s' b Z' σ :=
  fun a ha e => (h a (outer_mono hs ha) e).sub hP (Set.preimage_mono hz)

namespace Inner

variable (h : Inner P t p s b Z σ c)
include h

theorem mono (hP : P' ⊆ P) (hs : s' ⊆ s) (hσ : 0 ≤ σ') (hy : σ' ≤ σ) :
    Inner P' t p s' b Z σ' c where
  valid := (h.valid.mono (inner_mono hs)).sub hP
  quiet := h.quiet
  occupies ha := h.occupies (inner_mono hs ha)
  ann ha := h.ann (inner_mono hs ha)
  bill ha :=
    let l := h.bill (inner_mono hs ha)
    l.mono hP (l.funded false).width hσ (by gcongr)

theorem agrees {a} (ha : a ∈ inner s) (e) :
    (c a e).Agrees (fun v => (p.stave a v).wing e) p.base := by
  intro v x hx
  rw [h.ann ha e]; exact h.quiet v (h.occupies ha e v x hx)

variable [Finite ρ] [D.Geo.Pair]

/-- Crossing a short chord guest with the inner half. -/
theorem beats_inner {d : Skein} {w}
    (hf : d.Funded w P t.wide σ t.charge)
    (hne : ∀ a ∈ inner s, ∀ e, (c a e).Distinct d) :
    p.Beats P t (inner s) (fun v => Tabs.ruling (w v)) :=
  fun a ha => (h.bill ha).cross (h.agrees ha) hf (hne a ha)

/-- Crossing a short chord guest with the outer half. -/
theorem beats_outer (k : Outer P t p s b Z σ) {d : Skein} {w}
    (hf : d.Funded w P t.wide σ t.charge)
    (hb : d.b = b) (ho : Skein.Occupies w (occ Z)) :
    p.Beats P t (outer s) (fun v => Tabs.ruling (w v)) := by
  intro a ha
  have hd : d.Agrees w p.base := by
    intro v x hx
    rw [hb]
    exact h.quiet v (ho v x hx)
  refine D.Geo.Pair.cross_lapel hf hd ho (k.valid.solo ha) (k.valid.each ha).quality ?_
  rw [hb]; exact k.lapel ha

theorem beats (k : Outer P t p s b Z σ) {d : Skein} {w}
    (hf : d.Funded w P t.wide σ t.charge)
    (hb : d.b = b) (ho : Skein.Occupies w (occ Z))
    (hne : ∀ a ∈ inner s, ∀ e, (c a e).Distinct d) :
    p.Beats P t s (fun v => Tabs.ruling (w v)) := by
  intro a ha
  rcases inner_or_outer ha with ha|ha
  · exact h.beats_inner hf hne a ha
  · exact h.beats_outer k hf hb ho a ha

/-- Crossing with a guest whose cuff we checked. -/
theorem beats_hem {f}
    (hf : Ready P t.wide f) (hc : Hem P t.wide σ t.charge b.gCart (occ Z) f) :
    p.Beats P t (inner s) f := by
  intro a ha
  refine (h.bill ha).cross_hem (h.agrees ha) hf (fun e => ⟨occ Z, h.occupies ha e, ?_⟩)
  rw [h.ann ha e]
  exact hc

variable (k : Outer P t p s b Z σ)
include k

theorem merge : p.Valid P t s where
  leaflet := by
    rintro ⟨a,ha⟩
    rcases inner_or_outer ha with ha|ha
    · exact h.valid.leaflet ⟨a,ha⟩
    · exact k.valid.leaflet ⟨a,ha⟩
  each ha := (inner_or_outer ha).elim h.valid.each k.valid.each
  solo ha := (inner_or_outer ha).elim h.valid.solo k.valid.solo
  pair {a a'} ha ha' hl e := by
    rcases inner_or_outer ha with ha|ha <;> rcases inner_or_outer ha' with ha'|ha'
    · exact h.valid.pair ha ha' hl e
    · exact (inner_lt_outer ha ha' |>.not_gt hl).elim
    · exact h.beats_outer k ((h.bill ha').funded e) (h.ann ha' e) (h.occupies ha' e) a ha
    · exact k.valid.pair ha ha' hl e

/-- Crossing the portfolio with one from another year. The outer-half
licenses of `q` needn't be on the full zone `Z`, but the cuff
permission for the reverse crossing is checked there. -/
theorem after (h' : Inner P t q s' b Z' σ c') (k' : Outer P t q s' b Z' σ)
    (hz : Z' ⊆ Z)
    (hne : ∀ a ∈ inner s, ∀ a' ∈ inner s', ∀ e e', (c a e).Distinct (c' a' e'))
    (hu : Allow P t q s' b Z σ)
    (ho : p.After P t (outer s) q (outer s')) :
    p.After P t s q s' := by
  intro a' ha' e'
  rcases inner_or_outer ha' with ha'|ha'
  · exact h.beats k ((h'.bill ha').funded e') (h'.ann ha' e')
      (fun v x hx => hz (h'.occupies ha' e' v x hx))
      (fun a ha e => hne a ha a' ha' e _)
  intro a ha
  rcases inner_or_outer ha with ha|ha
  · exact h.beats_hem ((k'.valid.solo ha').ready e') (hu a' ha' e') a ha
  · exact ho a' ha' e' a ha

end Inner

/-! ## Using local layouts

Often a geometry sector prepares its licenses in an auxiliary portfolio
which has the same data on that sector.
-/

namespace Portfolio

structure Coincide (p q : Portfolio ρ) (s : Finset Year.Cell) : Prop where
  year : p.year = q.year
  leaflet : p.leaflet = q.leaflet
  base : p.base = q.base
  stave {a} : a ∈ s → p.stave a = q.stave a
  band {a} : a ∈ s → p.band a = q.band a
  mast {a} : a ∈ s → p.mast a = q.mast a

namespace Coincide

theorem refl : p.Coincide p s := ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

variable (h : p.Coincide q s)
include h

theorem symm : q.Coincide p s :=
  ⟨h.year.symm,h.leaflet.symm,h.base.symm,
   fun ha => (h.stave ha).symm,fun ha => (h.band ha).symm,fun ha => (h.mast ha).symm⟩

theorem gear {a} (ha : a ∈ s) (t) : p.gear t a = q.gear t a := by
  rw [Portfolio.gear, h.year, h.leaflet, h.stave ha]

theorem ruling {a} (ha : a ∈ s) : p.ruling a = q.ruling a := by
  rw [Portfolio.ruling, h.stave ha]

theorem beats {f} (hp : p.Beats P t s f) : q.Beats P t s f := by
  intro a ha
  rw [← h.base, ← h.gear ha, ← h.stave ha, ← h.mast ha]
  exact hp a ha

theorem valid (hp : p.Valid P t s) : q.Valid P t s where
  leaflet := by
    rw [← h.leaflet, ← h.year]
    exact hp.leaflet
  each ha := by
    rw [← h.base, ← h.gear ha, ← h.stave ha, ← h.band ha, ← h.mast ha]
    exact hp.each ha
  solo ha := by
    rw [← h.base, ← h.gear ha, ← h.stave ha, ← h.mast ha]
    exact hp.solo ha
  pair ha ha' := by
    rw [← h.base, ← h.gear ha, ← h.stave ha, ← h.mast ha, ← h.ruling ha']
    exact hp.pair ha ha'

theorem after {p' q' : Portfolio ρ} (h' : p'.Coincide q' s') (hp : p.After P t s p' s') :
    q.After P t s q' s' := by
  intro a ha e
  rw [← h'.ruling ha]
  exact h.beats (hp a ha e)

end Coincide

theorem Coincide.transport_inner (h : p.Coincide q (inner s))
    (hp : Inner P t p s b Z σ c) : Inner P t q s b Z σ c where
  valid := h.valid hp.valid
  quiet := by rw [← h.base]; exact hp.quiet
  bill ha := by
    rw [← h.base, ← h.gear ha, ← h.stave ha, ← h.mast ha]
    exact hp.bill ha
  occupies ha := by rw [← h.stave ha]; exact hp.occupies ha
  ann := hp.ann

theorem Coincide.transport_outer (h : p.Coincide q (outer s))
    (hp : Outer P t p s b Z σ) : Outer P t q s b Z σ where
  valid := h.valid hp.valid
  lapel ha := by
    rw [← h.gear ha, ← h.stave ha, ← h.mast ha]
    exact hp.lapel ha

theorem Coincide.allow (h : p.Coincide q (outer s)) (hp : Allow P t p s b Z σ) :
    Allow P t q s b Z σ := by
  intro a ha e
  rw [← h.ruling ha]
  exact hp a ha e

end Portfolio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
