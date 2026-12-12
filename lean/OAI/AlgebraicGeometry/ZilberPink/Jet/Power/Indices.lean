module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Covariance
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TrivialPowers

/-!
# Cost and index setup
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

/-- Compatible cast and type equality. -/
def Tag (n : Type) [Fintype n] [DecidableEq n] (u t : TensorExpr)
    (e : t.idx n ≃ u.idx n) : Prop :=
  t = u ∧ HEq e (Equiv.refl (u.idx n))

lemma Tag.hit {n : Type} [Fintype n] [DecidableEq n] {u : TensorExpr} :
    Tag n u u (Equiv.refl _) :=
  ⟨rfl, HEq.rfl⟩

local instance : Nonempty TensorExpr := ⟨.one⟩

/-- Set up trivial slots for at least h entries. -/
lemma rack : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
    ∀ h : ℕ,
    ∃ (U : ★ TensorExpr) (_ : Finite (IxOf X U)),
      FinStock U ∧ h ≤ Fintype.card (IxOf X U) ∧ ☆(∃ a, U = unitsExpr a) := by
  eventually M =>
  intro _ _ X H f F k G y P s h
  let r := (h : ★ ℕ)
  let U : ★ TensorExpr := ☆(unitsExpr r)
  have stock : FinStock U := by
    refine ⟨2*h+1, ?_⟩
    push_cast
    transfer +zeta
    simp [stock_unitsExpr]
  have := ‡finite_track s.limited s.good stock
  refine ⟨U,inferInstance,stock,?_,?_⟩
  · have := ‡indexWorld
    apply Nat.cast_le (α := ★ ℕ) |>.mp
    rw [IndexWorld.card]
    transfer +zeta
    exact (Nat.le_succ _).trans (card_idx_unitsExpr X.X.n _).ge
  · transfer +zeta
    exact ⟨_,rfl⟩

abbrev iEquiv [M : World] (I J : Type) [FrameIx I] [FrameIx J] :=
  ★((⬡(ixOf I)).α ≃ (⬡(ixOf J)).α)

def slots (U W Y : TensorExpr) :=
  U.plus (W.plus (U.tens Y))

lemma slots_cost {U : TensorExpr} (s : ∃ a, U = unitsExpr a) (W Y : TensorExpr)
    {c u v L : ℕ} (hu : u ≤ L) (hv : v ≤ L)
    (w : c * (Period.cost W + 1) ≤ u) (y : c * (Period.cost Y + 1) ≤ v) :
    c * Period.cost (slots U W Y) ≤ L := by
  obtain ⟨a,rfl⟩ := s
  simp only [slots,Period.cost,cost_unitsExpr]
  rcases le_total (Period.cost W) (Period.cost Y) with h|h
  · refine (Nat.mul_le_mul_left _ ?_).trans (y.trans hv)
    omega
  · refine (Nat.mul_le_mul_left _ ?_).trans (w.trans hu)
    omega

abbrev SlotSystem [M : World] (X : InternalSystem) (U W Y : ★ TensorExpr) :=
  IxOf X U ⊕ IxOf X W ⊕ IxOf X U × IxOf X Y

/-- Set up stage. -/
lemma curtain : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
    {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P}, FieldPoint F f k G y P →
    ∀ {U}, FinStock U → ☆(∃ a, U = unitsExpr a) →
    ∀ {c u v L} (W : Token F y k P c u) (Y : Token F y k P c v),
      u ≤ L → v ≤ L →
    ∃ (t : ★ TensorExpr) (_ : Finite (IxOf X t))
      (m : Mirror (IxOf X t) (SlotSystem X U W.e Y.e)),
      FinStock t ∧ Paid X c ☆(Period.cost t) L ∧
      ☆(Tag X.X.n (slots U ⬡(W.e) ⬡(Y.e)) t ⬡(m.inside)) := by
  eventually M =>
  intro _ _ _ X H f F k G y P s U hs spec c u v L W Y hu hv
  obtain ⟨t,e,h⟩ : ∃ (t : ★ TensorExpr) (e : iEquiv (IxOf X t) (SlotSystem X U W.e Y.e)),
      ☆(Tag X.X.n (slots U ⬡(W.e) ⬡(Y.e)) t e) := by
    transfer; exact ⟨_,_,.hit⟩
  obtain ⟨m,rfl⟩ := ‡mirrored _ _ e
  have st : FinStock t := by
    refine ((hs.add ((W.gem.stock.add ((hs.add Y.gem.stock).add standard_one)).add
      standard_one)).add standard_one).of_le ?_
    transfer [h]
    obtain ⟨rfl,_⟩ := h; simp [slots,Period.stock]
  refine ⟨t, ‡finite_track s.limited s.good st,m,st,?_,h⟩
  have uu : (u : ★ ℕ) ≤ L := Nat.cast_le.mpr hu
  have vv : (v : ★ ℕ) ≤ L := Nat.cast_le.mpr hv
  have ww := W.paid
  have yy := Y.paid
  unfold Paid at *
  transfer [h,spec,uu,vv,ww,yy]
  obtain ⟨rfl,_⟩ := h
  exact ⟨slots_cost spec _ _ uu vv ww.1 yy.1,slots_cost spec _ _ uu vv ww.2 yy.2⟩

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
