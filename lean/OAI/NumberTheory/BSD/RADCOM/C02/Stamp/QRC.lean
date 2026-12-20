module

public import OAI.NumberTheory.BSD.RADCOM.C02.Box
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.HeckeWeil.G.Copies

/-!
# Rational comparison cards and contacts

Bridge rational boxes to the card syntax. A rational comparison card
is a good box on a layout with the rows exposed at distance H. A
contact is a choice of one good box per extra-leg type.

Includes finite center-cost bounds uniform over all setups.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G Filter Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

namespace QBox

variable {A E : Type}

/-- Generator with just centered legs. -/
@[instance_reducible]
def toGen (x : QBox A E) (K : Type) [Field K] : Gen K (A × E) where
  X := x.C
  view := OAI.NumberTheory.ExtendedRiemannHypothesis.View.atom 0 x.C
  sep := fun _ _ h => h 0 rfl
  s := x.s
  hs := .site 0 (fun _ _ h => congrArg _ (h rfl))
  T := Matrix.of fun p c => x.col c p.1 p.2

/-- A radius bounding all scores. -/
def radius (x : QBox A E) : ℝ :=
  ∑ c, |x.s c|

theorem radius_nonneg (x : QBox A E) : 0 ≤ x.radius :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem radius_ge (x : QBox A E) (c : x.C) : |x.s c| ≤ x.radius :=
  Finset.single_le_sum (f := fun c => |x.s c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

theorem radius_units [Fintype A] [Fintype E] :
    (units A E).radius = 0 := by simp [radius, units]

theorem radius_upper (x : QBox A E) [Fintype A] [Fintype E] :
    x ≤ (units A E).shift x.radius :=
  le_of_columns fun c => (spreads_shift_units ..).down (le_trans (le_abs_self _) (x.radius_ge c))

theorem Good.radius_lower {x : QBox A E} [Fintype A] [Fintype E] (hx : x.Good) :
    units A E ≤ x.shift x.radius := by
  obtain ⟨_, h⟩ := hx
  refine le_of_columns fun d => ?_
  obtain ⟨b, _, ha⟩ := h ((units A E).col d)
  exact ⟨b, fun c _ => neg_le_iff_add_nonneg.mp (abs_le.mp (x.radius_ge c)).1, ha⟩

theorem supp_toGen (x : QBox A E) (K : Type) [Field K] :
    (x.toGen K).supp ⊆ {0} := by
  rintro a ⟨c,d,h⟩
  change a = 0
  by_contra h'
  exact h fun e => (h' e).elim

theorem centered_toGen (x : QBox A E) (K : Type) [Field K] :
    (x.toGen K).Centered :=
  fun _ h => .inl (x.supp_toGen K h)

theorem toGen_units [Fintype A] [Fintype E] (K : Type) [Field K] :
    (units A E).toGen K = Gen.wire K (A × E) 0 := by
  unfold toGen Gen.wire units
  congr
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.one_apply, delta]
  split <;> simp

variable {K : Type} [Field K] [CharZero K] {I : Type 1}

theorem eventually_push (S : Setup K I) {x y : QBox A E} {b b' : ℝ}
    (h : y ≤ x.shift b) (hb : b < b') :
    ∀ᶠ i in S.u, Gen.Pushes (S.C i) (x.toGen K) (y.toGen K) b' := by
  choose M hm he using column_le h
  filter_upwards [eventually_all.mpr fun d => eventually_all.mpr fun c =>
    S.rat (M d c) _ (sub_pos.mpr hb)] with i hi
  refine ⟨x.centered_toGen K, y.centered_toGen K, Matrix.of fun d c => (M d c : K),
    ⟨?_, ?_⟩⟩
  · change ∀ d c, _ ≤ (↑(b' - y.s d + x.s c) : WithBot ℝ)
    intro d c
    by_cases hm0 : M d c = 0
    · simp [hm0, Tariff.scalar, Tariff.charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot]
    refine (hi d c).trans (WithBot.coe_le_coe.mpr ?_)
    have hm' : y.s d ≤ x.s c + b := hm d c hm0
    linarith
  · rintro ⟨a,j⟩ d
    simp [toGen, finsum_eq_sum_of_fintype, he]
    rfl

theorem seqClose_origin (S : Setup K I) {x : QBox A E} [Finite A] [Finite E]
    (hx : x.Good) :
    SeqClose S (fun _ => x.toGen K) (fun _ => Gen.wire K _ 0) x.radius := by
  let := Fintype.ofFinite A; let := Fintype.ofFinite E
  intro c hc
  simp_rw [← toGen_units]
  filter_upwards [eventually_push S hx.radius_lower hc, eventually_push S (radius_upper x) hc]
    using fun _ h k => ⟨h,k⟩

end QBox
namespace Stamp

variable {τ : Type}

/-- Rational comparison datum. -/
structure QRC (D : Decor τ) where
  L : Layout τ
  r : Slots
  box : QBox r (D.Let L)
  good : box.Good

/-- One comparison box for each type, on singleton layout. -/
structure Contact (D : Decor τ) where
  r : τ → Slots
  box : ∀ t, QBox (r t) (D.Let (.one t))
  good : ∀ t, (box t).Good

variable {D : Decor τ}

@[instance_reducible]
def Contact.rc (P : Contact D) (t : τ) : QRC D :=
  ⟨_, _, P.box t, P.good t⟩

namespace QRC

@[instance_reducible]
def identity (D : Decor τ) (L : Layout τ) : QRC D :=
  ⟨L, Slots.of Unit, QBox.units .., QBox.good_units ..⟩

variable (x : QRC D) (K : Type) [Field K]

@[instance_reducible]
def card (H : ℝ) : Card K D x.L :=
  Gen.contract D.dir H (.wire K _ 0) (x.box.toGen K)

variable (H : ℝ)

theorem card_s (a : x.r) (c : x.box.C) :
    (x.card K H).s (a,c) = x.box.s c := zero_add _

theorem card_val (u : D.Let x.L) (a : x.r) (c : x.box.C) :
    (x.card K H).T u (a,c) = ↑(x.box.col c a u) := by
  simp [card, Gen.contract, Gen.wire, QBox.toGen, Matrix.one_apply]

theorem card_rel (p : Plane) (a b : x.r) (c d : x.box.C) :
    (x.card K H).view.rel p (a,c) (b,d) ↔
      (p = D.spot H → a = b) ∧ (p = 0 → c = d) := by
  change ((∀ t, t - H • D.dir = p → t = 0 → a = b) ∧ _) ↔ _
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h e
    exact h 0 (by simpa [Decor.spot] using e.symm) rfl
  · rintro h _ rfl rfl
    exact h (by simp [Decor.spot])

theorem card_supp : (x.card K H).supp ⊆ {D.spot H, 0} := by
  rintro p ⟨⟨a,c⟩, ⟨b,d⟩, h⟩
  rw [card_rel] at h
  by_contra! hn
  exact h ⟨fun e => (hn (.inl e)).elim, fun e => (hn (.inr e)).elim⟩

theorem caged_card {I : Type 1} (u : Ultrafilter I) :
    Caged u (fun _ => x.card K H) := by
  refine ⟨‖D.spot H‖, .of_forall fun _ p hp => ?_⟩
  rcases x.card_supp K H hp with h|h
  · rw [h]
  · rw [show p = 0 from h, norm_zero]; exact norm_nonneg _

theorem card_ne [CharZero K] : (x.card K H).T ≠ 0 := by
  intro h
  obtain ⟨a⟩ := x.r.ne
  obtain ⟨u⟩ := (inferInstance : Nonempty (D.Let x.L))
  obtain ⟨s, hs⟩ := x.good
  obtain ⟨b, _, hb⟩ := hs (fun _ _ => 1)
  have hcol (c : x.box.C) : x.box.col c a u = 0 := by
    have hv := x.card_val K H u a c
    rw [h] at hv
    change (0:K) = _ at hv
    exact_mod_cast hv.symm
  simpa [hcol] using hb a u

theorem live_card [CharZero K] {I : Type 1} (u : Ultrafilter I) :
    Live u (fun _ => x.card K H) :=
  .of_forall fun _ => x.card_ne K H

end QRC
end Stamp
end OAI.NumberTheory.BSD.RADCOM
