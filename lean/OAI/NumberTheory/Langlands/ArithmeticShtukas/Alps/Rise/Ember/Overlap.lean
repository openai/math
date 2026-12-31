module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Shots
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout.Gradient

/-! Lo-array kernel matching along the era including every dust position. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard
open Lander Dust
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}

/- PARAMETERS -/
variable (R : t.DayRights s l y H)
variable {w : I → ℝ} (W : Covers x d w)
variable (h : x.Status t f d r) (k : x.PageOK m e d n)

omit [Blend] [VelocityKit] in
theorem loft_rank {r' : B.N.op → ℝ} (a : m.toPodium.Aligned r')
    (c : Cabin) (w : Height) (X : B.N.op) :
    (loftPort m c w).rank X = r' X :=
  ((loftArmor m c).rank w (loftWire m c X)).trans
    ((tendsto_nhds_unique
      (c.V.tendsto_brew_rank _ ((c.V.bconst m.A) (m.emb X.unop)))
      (tendsto_const_nhds (x := m.A.W.rank (m.emb X.unop)))).trans (a X))

variable (P : Crated m) (o : x.Orbit)

theorem damage (i : I) (c : Cell Badge) (g₀ : c.Fits (d.tray i).badges) :
    (negative R W h e o i).error (positive R W h k P i) c * w i ≤
      c.bill (cost R W r e n o i) := by
  refine Layout.error_le _ _ _ ?_ _ (W.pos i).le
    (fun _ L => price R W h k P o i (L.sub g₀))
  rw [loft_rank R.mood.aligned]
  exact (R.mood.ready.on.mill (h.valid.tray_names i)).light _ g₀.grains

theorem overlap [SprintKit] {Y : I → Tokens} {μ : I → Marker}
    (good : ∀ᶠ i in U.f, Tagged f r Y μ i) :
    Tendsto (fun i =>
      (negative R W h e o i).error (positive R W h k P i) ((d.tray i).cell (Y i))
        * w i / denom r μ i) U.f (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun i =>
    div_nonneg (mul_nonneg (Layout.error_nonneg ..) (W.pos i).le)
      (denom_pos r μ i).le) ?_ (term_errors R W h k good o)
  filter_upwards [good] with i gi
  obtain ⟨_,gi⟩ := gi
  rw [h.tray] at gi ⊢
  exact div_le_div_of_nonneg_right
    (damage R W h k P o i _ ((h.valid.tray_names i).fits gi.valid))
    (denom_pos r μ i).le

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
