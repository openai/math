module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Test
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Clear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.DensityBound

/-!
# Clearance with signal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Filter

/-- Exact-lag cost estimate for one pole and a slot. -/
def Budget.Warrant {G : Galaxy g K} (w : Budget G) (i : ℕ) : Prop :=
  ∀ (q : Pole g K) {b : Spark g}, b.Short → b.slot = i → ∀ u : (q.orbit G).V,
    ∃ L : ℝ, 0 < L ∧ ∀ k v, q.Runway G k v →
      w.All q v (q.atLag k b) (q.back G k u) (L / q.amp k v)

variable {Y X : Galaxy g K}
variable (wy : Budget Y) (wx : Budget X) (b : Spark g) (d : Dial)

/-- Inputs to detection. -/
structure Ready : Prop where
  short : b.Short
  opp : Opposite Y X
  wy_ok : wy.Warrant b.twin.slot
  wx_ok : wx.Warrant b.slot
  test : Test wy wx b d

variable {q p : Pole g K}

namespace Ready

variable {wy wx b d}
variable (h : Ready wy wx b d)
include h

private lemma costs (q p : Pole g K) :
    ∃ C : Extreme.Costs (q.orbit Y) (p.orbit X),
      ∀ {a : Pilot q p} {T : Finset (Extreme.Station g.d.High)}
        (_ : a.Flight b Y X T) (_ : ∀ t ∈ T, Legal q p t)
        {B} (_ : Safe wy wx b d a B),
        Extreme.Meets _ _ C T B := by
  obtain ⟨y, fy⟩ := exists_fresh (b := b.twin) ⟨h.short.short, h.short.rat⟩
  obtain ⟨x, fx⟩ := exists_fresh h.short
  choose M hM byY using h.wy_ok q fy.short fy.slot
  choose N hN byX using h.wx_ok p fx.short fx.slot
  obtain ⟨C,_,rho⟩ := d.m.bound y x q p
  refine ⟨fun u w => d.c * N w * M u * C, ?_⟩
  intro a T flight legal B safe
  refine ⟨safe.row, ?_⟩
  intro t ht u w
  obtain ⟨hl,hk⟩ := flight.tests t ht
  exact (safe.bound fy fx hl.site hk.site
    (div_pos (hM u) (q.amp_pos ..)) (div_pos (hN w) (p.amp_pos ..))
    (byY u _ _ hl) (byX w _ _ hk)).trans <|
      (mul_le_mul_of_nonneg_left (rho t (legal t ht) a.v)
      (mul_pos (mul_pos d.pos (hN w)) (hM u)).le).trans' (le_of_eq (by ring))

lemma testable [HasDonors g K] (hne : q.d.p ≠ p.d.p) :
    Extreme.Testable (q.orbit Y) (p.orbit X) p.d.p q.d.p := by
  obtain ⟨C,hC⟩ := h.costs q p
  refine ⟨C,1,one_pos,fun T legal => ?_⟩
  obtain ⟨a,_,flight⟩ :=
    Pilot.fly Y X hne h.short (aligned_zero q p h.short) legal
  obtain ⟨B,safe⟩ := h.test a flight.valid flight.full
  exact ⟨B, hC flight legal safe⟩

end Ready

/-- Pilot has signal (at a state of bounded cost and at the
varying pole creator). -/
structure Radar (a : Pilot q p) (L : ℝ) : Prop where
  valid : a.Valid b
  full : a.Full Y X
  detects : ∃ u, wy.All q a.v (a.box b).twin u L ∧ Signal wy wx b d a u (p.z X a.s.k)

variable {wy wx b d}

lemma Ready.locate [HasDonors g K] [Nonempty g.d.High]
    (h : Ready wy wx b d) (det : Extreme.Detection) (q : Pole g K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {p : Pole g K}, q.d.p ≠ p.d.p →
      ∀ P : Extreme.Principal g.d.High p.d.p q.d.p, ∀ᶠ k in P.u.f,
        ∃ a : Pilot q p, a.s = P.station k ∧ Radar wy wx b d a L := by
  obtain ⟨u,hit⟩ := det (q.orbit Y) q.d.p q.d.p.property.one_lt
  obtain ⟨L,hL,warrant⟩ := h.wy_ok q (show b.twin.Short from ⟨h.short.short, h.short.rat⟩) rfl u
  refine ⟨L,hL,?_⟩
  intro p hne P
  have force := hit p.d.p p.d.p.property.one_lt (p.orbit X) (q.orbit X) (p.orbit Y)
    (h.opp q) (h.opp p).symm (h.testable hne.symm)
  obtain ⟨C,hC⟩ := h.costs q p
  filter_upwards [eventually_aligned q p P.returns h.short, force C 1 one_pos P] with k align hk
  obtain ⟨T,legal,test⟩ := hk
  obtain ⟨a,ha,flight⟩ := Pilot.fly Y X hne h.short align legal
  refine ⟨a,ha,flight.valid,flight.full,q.back Y a.s.l u,?_,fun B safe => ?_⟩
  · have e : q.amp a.s.l a.v = 1 := by simp [Pole.amp, Pilot.v, g.amp_zero]
    have cost := warrant _ _ flight.left
    rw [e, div_one] at cost
    exact cost
  · rw [← ha] at test
    exact test B (hC flight legal safe)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
