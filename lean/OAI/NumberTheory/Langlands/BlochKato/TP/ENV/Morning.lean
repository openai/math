module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Diner
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.WingLaw
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Rib
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Mesa.Ease
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.ShaderQuotes
import OAI.ArithmeticGeometry.Langlands.CycloRes

/-!
# Assembling the coefficient constructions

All these results are proved from scalar and Kit inputs and local hop
existence; we invoke hop existence and source specifications in Closure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

open ArithmeticGeometry.Langlands

open Studio Local Armor Filter BKF
open Shader

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {X : Warp R (Paint K)}
  {I : Type} [Fintype I] [DecidableEq I]
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {S : Shader p I} {D : Finset (Place ℚ)} {g : Gleam p X (tack K)}

theorem Shader.square_base (n : ℤ) (v) :
    square ℚ p n ((base p).galMap v) = square ℚ_[p] p n v := by
  ext i j
  rw [square_apply,square_apply,cyclo_galMap]

namespace Diner

theorem shader (k : Diner g D) (good : S.Good) (s : Sound ρ D)
    (res : ∀ v, ρ ((base p).galMap v) = S.ρ v) :
    ∀ᶠ c in atTop, ∃ (T : Staff X I) (O : Coat S T), O.c = c ∧ O.Seated ρ D g :=
  (k.mesas good s res).mono fun _ m => m.fits

theorem kit (k : Diner g D) {L : Kit p I} {W : L.Wing} (w : W.Sound.{0})
    (s : Sound ρ D) (res : ∀ v, ρ ((base p).galMap v) = L.ρ v) :
    ∀ᶠ c in atTop, ∃ (T : Staff X I) (O : Coat (ofKit L) T),
      O.c = c ∧ O.Seated ρ D g ∧ O.Warren ρ D g W := by
  have good := good_ofKit w.upper
  filter_upwards [k.shader (good_ofKit w.under) s res,eventually_ge_atTop (ofKit W.over).budget,
    k.table good] with c hc large table
  obtain ⟨T,O,rfl,a⟩ := hc
  exact ⟨T,O,rfl,a,warren w s.cont res k.vicinal k.flat good large table⟩

theorem cafe (k : Diner g D) {U : Kit p Unit} (u : U.Sound.{0}) (t : U.Tate) :
    Cafe g D where
  kit w _ s res := k.kit w s res
  plus n s := k.shader (good_plus u t n) s (square_base _)
  minus n s := k.shader (good_minus u t n) s (square_base _)
  rib w _ s _ low _ _ _ _ a o :=
    Rib.build (k.counter (good_ofKit w) s) low a.toCushioned o.toCushioned

end Diner

/-- The coefficient Cafe API follows from a Tate kit and the local hops theorem. -/
theorem cafeAPI_of
    (tate : ∀ p [Fact (Nat.Prime p)], ∃ U : Kit p Unit, U.Tate ∧ U.Sound.{0})
    (hops : ∀ {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      [MeasurableSpace K] [BorelSpace K] [Ring R]
      {p : ℕ} [Fact p.Prime] {X : Warp R (Paint K)} {g : Gleam p X (tack K)}
      {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}, S.Good → g.Vicinal → S.Hops g) :
    CafeAPI := by
  intro K _ _ _ _ _ P p hp g D prim ch strong sf vic
  obtain ⟨U,t,u⟩ := tate p
  exact (Diner.make prim ch strong sf vic (fun good => hops good vic)).cafe u t

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
