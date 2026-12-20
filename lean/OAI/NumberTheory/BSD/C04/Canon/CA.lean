module
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.HeckeWeil.AR.Arith

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C04

open HeckeWeil.AR ShaFiniteness C02

structure CA (K : NF) where
  L : Type 1
  [rank : RankLat L]
  Y : K.Pl → Type 1
  [loc : ∀ v, WBT (Y v)]
  R : (v : K.Pl) → F L → Y v
  h : F L → WithTop ℝ
  arith : Arithmetic K.wt R h

attribute [instance] CA.rank CA.loc

namespace CA
variable {K : NF} (A : CA K)

abbrev ar : Arith K.wt where
  X := F A.L
  Y := A.Y
  R := A.R
  h := A.h
  arith := A.arith

/-- Cut height. -/
abbrev ht (U : A.L) : WithTop ℝ := A.ar.ht U

/-- Specialization at duration d. -/
abbrev spec (v : K.Pl) (U : A.L) (d : ℝ) : A.Y v := A.ar.spec v U d

abbrev cost (s : Finset K.Pl) (f z : F A.L) : F A.L → WithTop ℝ :=
  aug K.wt A.R A.h s (fun v => A.R v z) f

/-- Corresponding optimizer. -/
abbrev opt (s : Finset K.Pl) (f z : F A.L) : F A.L :=
  hn (A.cost s f z)

end CA
end OAI.NumberTheory.BSD.C04
