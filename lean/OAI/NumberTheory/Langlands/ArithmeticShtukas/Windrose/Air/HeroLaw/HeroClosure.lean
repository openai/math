module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.HeroLaw.Hero
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MotionLaw.MotionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.AuctioneerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch

/-! # Powered flight -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications

public theorem HeroLaw.proved : HeroLaw := by
  have := Pair.Illum.CoreLaw.proved
  have := Pair.Illum.MotionLaw.proved
  have := Pair.Illum.auctioneer
  have := themeGrow
  exact ignition

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
