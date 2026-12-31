module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew

/-!
# Authentic movements

The meromorphic test in Crew compares a patch operator with every
ordinary tinted movement at nonnegative cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV.Coat

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {O : Coat S T}
  {D : Finset (Place ℚ)}
  {x y : ℕ} {E : Seam K} {ax cx ay cy : ℝ}
  {m : ℕ} {r : Paint K}

local notation "F" => Warp.F X m
local notation "sp" => Fabric.powSpokes F I
local notation "L" => ({seam x y E} : Set (Paint K))

def Authentic (O : Coat S T) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (f : ((T.patch y ay cy).F m).Op ((T.patch x ax cx).F m) L r) : Prop :=
  ∀ ⦃d : Paint K⦄ ⦃V : Matrix I I ((F).Op F L d)⦄, 0 ≤ d → Armor.Tinted m ρ V →
    ((O.peekAt x ax cx m L).comp f).Matches
      (((sp).block sp V).comp (O.peekAt y ay cy m L))

theorem Crew.authentic (c : O.Crew ρ D) {l h b}
    (k : O.Price D x y E ax cx ay cy l h b r) (m) :
    O.Authentic ρ ((T.move x y E ax cx ay cy r).op m) :=
  fun _ _ hd hV => c.move k hd hV

/-- What is needed to assemble a staff. -/
def Maneuver (O : Coat S T) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) (D : Finset (Place ℚ)) : Prop :=
  ∀ ⦃x y E ax cx ay cy l h b r⦄, O.Price D x y E ax cx ay cy l h b r →
    ∃ f : (T.patch y ay cy).CoOp (T.patch x ax cx) {seam x y E} r, ∀ m, O.Authentic ρ (f.op m)

namespace Authentic

variable {s : Paint K}
  {f : ((T.patch y ay cy).F m).Op ((T.patch x ax cx).F m) {seam x y E} r}
  {g : ((T.patch y ay cy).F m).Op ((T.patch x ax cx).F m) {seam x y E} s}

theorem transfer (a : O.Authentic ρ f) (i : g.Matches f)
    (t : ((F).pow I).Floating L (r-s)) :
    O.Authentic ρ g := by
  intro d V hd hV
  refine (i.compLeft _).trans (a hd hV) ?_
  simpa using t

theorem pay (a : O.Authentic ρ f) (i : r ≤ s) : O.Authentic ρ (f.pay i) :=
  a.transfer ((Op.Matches.refl _).pay_left i) (.of_nonpos (sub_nonpos.mpr i))

end Authentic
end ENV.Coat
end OAI.NumberTheory.Langlands.BlochKato.TP
