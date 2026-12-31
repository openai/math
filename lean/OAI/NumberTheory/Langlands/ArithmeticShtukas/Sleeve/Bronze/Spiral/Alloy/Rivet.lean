module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pontoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Eyelet

/-! # Choose a still Y oar fixing supports in the X chamber -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

namespace Alloy

open Supply PIT DG Probe

variable {a : b.Spiral} {p : b.Socket} (r : a.Alloy p) (w : Width)

open Filter

omit [WaterLaw] [MintLaw] [RoofLaw] [PricingAPI] in
private lemma rivet {S : Store} {x y z : S.Region} (bank : S.Bank z)
    (d : Disjoint x z) (left : x ≤ y) (right : z ≤ y) :
    ∃ m, S.act m ⊤ ≤ y ∧ S.Agree x m 1 := by
  obtain ⟨n, hn⟩ := bank
  have l := (S.act_le n xᶜ).trans hn
  have h : Disjoint (S.act 1 x) (S.act n xᶜ) := by
    rw [S.one_act]
    exact d.mono_right l
  obtain ⟨m, e, f⟩ := S.glue h
  refine ⟨m, ?_, e⟩
  rw [← sup_compl_eq_top (x := x), S.act_sup, e _ le_rfl, f _ le_rfl, S.one_act]
  exact sup_le left (l.trans right)

abbrev eligible : (r.cart w).Eligible := (r.satellite w).1
abbrev star : b.Y.V := Trolley.star (r.eligible w)
lemma post : b.Y.Post a.t (r.star w) := ⟨(r.satellite w).2, r.pinned⟩

structure Cargo (r : a.Alloy p) (w : Width) where
  k : b.Y.shore.Oar
  fixed : (b.h w).Still k

lemma cargo : Nonempty (r.Cargo w) := by
  let h := b.h w
  let o := (p.Y.ship.flotilla w).oar.some
  have hval := ((a.offers p).permit w).layout
  let S i := ((b.x.years w) i).bench.S
  let R i m := (S i).act m ⊤ ≤ h.hedgeY.region i ∧ (S i).Agree (h.hedgeX.region i) m 1
  have : ∀ i, Nonempty (S i).Move := fun _ => ⟨1⟩
  let m i := Classical.epsilon (R i)
  have hm : ∀ᶠ i in U.f, R i (m i) := hval.mono fun _ t =>
    Classical.epsilon_spec (rivet t.bank t.seed_gap t.seed_le t.gap_le)
  exact ⟨⟨⟨o.clear, m, hm.mono fun _ a => a.1⟩, hm.mono fun _ a => a.2⟩⟩

variable {r w}

abbrev Cargo.pontoon (c : r.Cargo w) : p.Y.Pontoon w a.t :=
  ⟨r.star w, r.post w, r.cool.right, c.k⟩
