module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Synchrony
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Optics
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMatch

/-!
# To maneuver it suffices to match one ordinary tint on each layer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {x y : ℕ} {E : Seam K}
  {ax cx ay cy l h b : ℝ}
  {m n : ℕ} {r d : Paint K}

local notation "sp" m:max => Fabric.powSpokes (Warp.F X m) I
local notation "Y" => Staff.patch T y ay cy
local notation "Z" => Staff.patch T x ax cx
local notation "C" => ({seam x y E} : Set (Paint K))
local notation "Price'" => Coat.Price O D x y E ax cx ay cy l h b
local notation "move'" m:max r:max => Fabric.Op (Warp.F Y m) (Warp.F Z m) C r

local notation "E₀" => tariff K D (Coat.c O) x b
local notation "dx" => Coat.due O x ax cx m
local notation "dy" => Coat.due O y ay cy m
local notation "tx" => timer p (tack K x)
local notation "ty" => timer p (tack K y)

namespace Coat

theorem Authentic.of_one (o : Orchestra X ρ D) (e : Price' r)
    {f : move' m r} {V : Matrix I I ((X.F m).Op (X.F m) C d)} (v : Score ρ V)
    (k : ((O.peekAt x ax cx m C).comp f).Matches
      (((sp m).block (sp m) V).comp (O.peekAt y ay cy m C))) :
    O.Authentic ρ f := by
  intro u W _ w
  have tint : ((sp m).block (sp m) V).Matches ((sp m).block (sp m) W) := by
    intro t i j
    rw [Spokes.block_pay,Spokes.block_pay,
      (v.tint.pay i).unique (w.pay j) (o.spark m) o.sound e.ne e.sash]
  refine k.trans (tint.compRight _) ((sp m).silent (o.edge m e.ne e.neat) _ ?_)
  change 0 + d.2 - (r.2 + 0) = 0
  rw [v.snd,e.oars.snd,sub_self]

theorem Authentic.extend (o : Orchestra X ρ D) (e : Price' r)
    {f : move' m E₀} (a : O.Authentic ρ f) :
    ∃ g : move' m r, O.Authentic ρ g := by
  obtain ⟨g,i⟩ := (e.grants m).extend_to f
  refine ⟨g,a.transfer i ((sp m).silent (o.edge m e.ne e.neat) _ ?_)⟩
  change 0 - r.2 = 0
  rw [e.oars.snd,sub_self]

theorem funded (o : Orchestra X ρ D) (e : Price' r)
    (px : (O.probe x ax cx).OK) (py : (O.probe y ay cy).OK)
    (a : Price' E₀ → ∀ m, ∃ f : ((Y).F m).Op ((Z).F m) C E₀, O.Authentic ρ f) :
    ∃ f : (Y).CoOp Z C r, ∀ m, O.Authentic ρ (f.op m) :=
  toCoOp o e px py fun m =>
    let ⟨_,b⟩ := a e.tariff m
    b.extend o e

end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
