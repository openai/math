module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.GeneralLinear
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarEquations

/-!
# Polarization correspondences
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

abbrev Marks [M : World] (i : Ix) := ★ (i → ℤ)

lemma slide : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    ∀ {A A' : Mc i}, MR R A A' → ∀ d e : Marks i,
      ☆(slideTest d e A → slideTest d e A') := by
  eventually M =>
  intro i R r A A' h d e
  have t : ∀ a b : i.E, ☆(A a b) = 0 → ☆(A' a b) = 0 := by
    intro a b g
    exact r.func (h a b) (by rw [g]; exact r.zero)
  transfer [t]
  exact fun k _ _ l => t _ _ (k _ _ l)

lemma loom_eq : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {A A' B B' : Gc i}, GR R A A' → GR R B B' → ∀ d e : Marks i,
      ☆(loom A d = loom B e → loom A' d = loom B' e) := by
  eventually M =>
  intro i _ R r A A' B B' h g d e
  have s := ‡slide r (‡g_mul r (‡g_inv g) h).val e d
  have t := ‡slide r (‡g_mul r (‡g_inv h) g).val d e
  transfer [s,t]
  rw [← loom_le,← loom_le] at s t
  exact fun eq => le_antisymm (s eq.le) (t eq.ge)

lemma pass_lower : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {A A' : Gc i}, GR R A A' → ∀ {N : Mc i}, MR R N N → ∀ d : Marks i,
      ☆(Lowers N (loom A d) → Lowers N (loom A' d)) := by
  eventually M =>
  intro i _ R r A A' h N n d
  have t := ‡slide r (‡m_mul r (‡m_mul r h.back n) h.val)
    ☆(fun a => d a + 1) d
  transfer [t]; rw [loom_lowers,loom_lowers]; exact t

abbrev Pc [M : World] (i : Ix) := ★ (Pairing i)

structure PR [M : World] [Arith M] {i : Ix} (R : Link) (P P' : Pc i) : Prop where
  mat : MR R ☆P.Q ☆P'.Q
  steps : ☆(P.steps = P'.steps)

lemma pass_skew : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {P P' : Pc i}, PR R P P' → ∀ {N : Mc i}, MR R N N → ☆(P.Skew N → P'.Skew N) := by
  eventually M =>
  intro i _ R r P P' h N n
  have t := ‡m_eq r.toStrand
    (‡m_add r.toStrand (‡m_mul r (‡m_adj r n) h.mat) (‡m_mul r h.mat n))
    (‡m_zero r.toStrand)
  transfer [t]; exact t

theorem pass_positive : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {P P' : Pc i}, PR R P P' →
    ∀ {A A' S S' : Gc i}, GR R A A' → GR R S S' → ∀ d e : Marks i, ∀ w : ★ ℤ,
      ☆(OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame P (loom A d) e S.val ∧ OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal P w (loom A d) →
        OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal P' w (loom A' d)) := by
  eventually M =>
  intro i _ R r P P' p A A' S S' h g d e w
  have q : MR R ☆(OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix e) ☆(OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix e) := by
    intro a b; apply ‡three r; transfer
    rw [OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix,diagonal_apply]; split
    · right
      rcases Int.even_or_odd (e a) with u|u
      · exact .inl u.neg_one_zpow
      · exact .inr u.neg_one_zpow
    · exact .inl rfl
  have t := ‡m_eq r.toStrand (‡m_mul r (‡m_mul r (‡m_adj r g.val) p.mat) g.val) q
  have a := ‡loom_eq r g h e d
  have b := ‡loom_eq r g (‡g_conj r g) ☆(fun x => w - e x) e
  have c := p.steps
  transfer [t,a,b,c]
  rw [loom_frame,c]
  rintro ⟨s,diag,m,n⟩
  exact ((loom_frame ..).mpr ⟨s,t diag,a m,b n⟩).2

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
