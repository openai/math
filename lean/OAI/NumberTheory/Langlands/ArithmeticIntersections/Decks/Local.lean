module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Generic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Crew
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-!
# Old decks: Local

Part of P1 realization:F:comparison.

Final deduction of old-deck pricing from palettes. Locally we can
splice both ways between the deck of multiple tags as in the generic
pricing and the singleton-tag ship deck.

`fwd` and `bwd` move one tag at a time from one port to the other;
they have the desired price bounds by shifting. The expansion going
to singleton-tag is immediate from `Crew`, and the expansion in
the other direction uses `total`.

`speakers_sound` concludes.
-/

@[expose] public section

noncomputable section

/-! ## Local splicing -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

namespace Palette
variable {R : Arith} {v : R.Place} [v.Central] {z : ℝ} {X : R.B}
    (d : Palette R) (e : IsoA (d.ship v z) X)

def fwd (i : d.I) : Mor (v.atL (bipro d.raw)) (v.atL X) :=
  v.atL.map (bipro.proj d.raw i) ≫ₐ (d.unit v z i).hom ≫ₐ
    v.atL.map (bipro.incl (d.moved v z) i ≫ₐ e.hom)

def bwd (i : d.I) : Mor (v.atL X) (v.atL (bipro d.raw)) :=
  v.atL.map (e.inv ≫ₐ bipro.proj (d.moved v z) i) ≫ₐ
    (d.unit v z i).inv ≫ₐ v.atL.map (bipro.incl d.raw i)

private lemma bound_fwd (i) : v.HasBound (d.fwd e i) (-(z*d.score i)) :=
  ((v.hasBound_atL _).seq ((d.bound_hom v z i).seq (v.hasBound_atL _))).mono (by simp)

private lemma bound_bwd (i) : v.HasBound (d.bwd e i) (z*d.score i) :=
  ((v.hasBound_atL _).seq ((d.bound_inv v z i).seq (v.hasBound_atL _))).mono (by simp)

lemma total : ∑ᶠ i, d.bwd e i ≫ₐ d.fwd e i = aid _ := by
  have per (i) : d.bwd e i ≫ₐ d.fwd e i =
      v.atL.map (e.inv ≫ₐ
        (bipro.proj (d.moved v z) i ≫ₐ bipro.incl (d.moved v z) i) ≫ₐ e.hom) := by

    simp only [fwd, bwd, Mor.seq_assoc]
    rw [← Mor.seq_assoc _ (v.atL.map (bipro.proj d.raw i)), ← AF.map_seq, bipro.incl_proj]
    simp
  let := Fintype.ofFinite d.I
  simp_rw [per]
  rw [finsum_eq_sum_of_fintype, ← AF.map_sum, ← Mor.seq_sum, ← Mor.sum_seq, bipro.total,
    Mor.aid_seq, e.inv_hom, AF.map_aid]
end Palette

open Directed PF

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [Full B.R] [B.R.BsClosed] [LocalSingAPI B.R]
    {N : Type} {X : Roster B N} {r z : ℝ}
    (hr : 0 < r) (cal : X.Q.Calibration r)
    {p : Nat.Primes}
include hr cal

section
variable (i : X.world p) (d : Palette B.R)
    {Q : B.R.B} (e : IsoA (d.ship (B.prime p) z) Q)

private lemma cost_fwd (j) :
    (X.localD p i).size 0 0 (d.fwd e j) ≤ ↑(0 - z*r*d.score j) :=
  (loc_size hr cal i d.safe (d.crew_good _ _ e) (d.bound_fwd e j)).trans_eq
    (congrArg _ (by ring))

private lemma cost_bwd (j) :
    (X.localD p i).size 0 0 (d.bwd e j) ≤ ↑(z*r*d.score j - 0) :=
  (loc_size hr cal i (d.crew_good _ _ e) d.safe (d.bound_bwd e j)).trans_eq
    (congrArg _ (by ring))
end

variable {A : B.R.Bundle}

theorem Inks.Crew.link {d : Inks A} {u : Inlet ((B.prime p).atL A.inB)}
    (h : d.Crew z u) :
    d.deck.Link X p (z*r) u := by
  obtain ⟨e, m⟩ := h
  let v := B.prime p
  let f : Mor (v.atL (v.ofL u.port).inB) (v.atL A.inB) := u.f
  have good := d.crew_good _ _ e
  have one (i) : v.atL.map (d.deck.leg i) = d.fwd e i ≫ₐ f := by
    change v.atL.map (bipro.proj d.raw i ≫ₐ d.leg i) = _
    erw [AF.map_seq, m]
    simp only [Palette.fwd, Mor.seq_assoc]
    rfl
  refine ⟨good, ?_, ?_⟩
  · intro i
    exact Input.splice_of_single d.safe good
      fun j => ⟨(), _, one j, cost_fwd hr cal i _ e j⟩
  · intro i
    refine ⟨fun _ j => d.bwd e j, fun _ => ?_, fun _ j => cost_bwd hr cal i _ e j⟩
    change f = ∑ᶠ j, d.bwd e j ≫ₐ v.atL.map (d.deck.leg j)
    simp_rw [one]
    simp_rw [← Mor.seq_assoc]
    rw [← Mor.finsum_seq, d.total e, Mor.aid_seq]

theorem Dyes.Crew.link {d : Dyes A} {u : Outlet ((B.prime p).atL A.inB)}
    (h : d.Crew z u) :
    d.deck.Link X p (z*r) u := by
  obtain ⟨g, m⟩ := h
  let e := g.symm
  let v := B.prime p
  let f : Mor (v.atL A.inB) (v.atL (v.ofL u.port).inB) := u.f
  have good := d.crew_good _ _ e
  have one (i) : v.atL.map (d.deck.leg i) = f ≫ₐ d.bwd e i := by
    change v.atL.map (d.leg i ≫ₐ bipro.incl d.raw i) = _
    erw [AF.map_seq, m]
    simp only [Palette.bwd, Mor.seq_assoc]
    rfl
  refine ⟨good, ?_, ?_⟩
  · intro i
    exact Output.splice_of_single d.safe good
      fun j => ⟨(), _, one j, cost_bwd hr cal i _ e j⟩
  · intro i
    refine ⟨fun _ j => d.fwd e j, fun _ => ?_, fun _ j => cost_fwd hr cal i _ e j⟩
    change f = ∑ᶠ j, v.atL.map (d.deck.leg j) ≫ₐ d.fwd e j
    simp_rw [one, Mor.seq_assoc]
    rw [← Mor.seq_finsum, d.total e, Mor.seq_aid]

omit hr cal

/-- Soundness from palettes. -/
theorem speakers_sound
    (ceil : Ceiling B.R) {d d' : Inks A} {e e' : Dyes A} {s t : Stereo A}
    {Z : ℝ} (hz : 0 < Z) (hd : d.Tuned d' Z s) (he : e.Tuned e' Z t) :
    ∃ k : Speakers A, k.Sound Z ∧ k.s = s ∧ k.t = t := by
  have ink (p) (z) : ∃ u, 0 ≤ z →
      d.Crew z u ∧ Feeds u (Crate.canonical (s.bass p z)) := by
    by_cases h : 0 ≤ z
    · obtain ⟨u, m⟩ := (hd.bass p h).crew.1
      exact ⟨u, fun _ => m⟩
    · exact ⟨low (s.bass p z), fun k => (h k).elim⟩
  have dye (p) (z) : ∃ u, 0 ≤ z →
      e.Crew z u ∧ Reads u (Crate.canonical (t.bass p z)) := by
    by_cases h : 0 ≤ z
    · obtain ⟨u, m⟩ := (he.bass p h).crew.1
      exact ⟨u, fun _ => m⟩
    · exact ⟨high (t.bass p z), fun k => (h k).elim⟩
  choose u hu using ink
  choose v hv using dye
  refine ⟨⟨s, t, u, v⟩, ⟨fun p z h => (hu p z h).2, fun p z h => (hv p z h).2, ?_⟩, rfl, rfl⟩
  intro N L _ _ _ X S g M _ play r hr cal H hH

  refine compatible g hH _ play hz (d := d.deck) (d' := d'.deck)
    (e := e.deck) (e' := e'.deck) (r := r) ?_ ?_
  · exact ⟨d.safe, d'.safe, hd.factor.splice ceil hr cal hz,
      fun p z h => (hu p z h).1.link hr cal,
      fun p z h => ((hd.plain p h).crew.2 hd.trust).link hr cal⟩
  · exact ⟨e.safe, e'.safe, he.factor.splice ceil hr cal hz,
      fun p z h => (hv p z h).1.link hr cal,
      fun p z h => ((he.plain p h).crew.2 he.trust).link hr cal⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
