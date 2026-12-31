module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wages
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Waters
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Sparing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Expedition
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Operable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NoonBase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Fund
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.ClearanceClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.HeroLaw.HeroClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.VoltageClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.HeightClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.YTravelClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.SpeakerClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.WarmClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Tips
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI.PlateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.RegionalClosure

/-! # Setting sail with a funded pair -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter Windrose Aero
open scoped AG.Concrete Concrete

variable [Zenith] [DG.Db.Law]

attribute [local instance]
  Pair.GridAPI.proved Pair.ValueAPI.proved Pair.PlotAPI.proved
  Pair.Illum.CoreLaw.proved themeGrow Air.HeroLaw.proved

public theorem sails :
    ∀ᶠ t in season, t.Each fun x => ∀ (b : Spark t.g), b.Short → ∀ c,
      ∃ y : Estate t.W.street, ∃ ox oy, y.Comfort ∧ x.NearAccounts ox ∧ y.NearAccounts oy ∧
        Opposite y.galaxy x.galaxy ∧
          SeaRoute b (fun _ _ a => Glider.broker t.W t.d b a) (wage y oy c) (wage x ox c) := by
  filter_upwards [yearReady, operable, amberLaw, height, illuminated, travel, mama, speaker,
    eventually_tip, eventually_funded] with t year service law geo shelf cedar warm rains tip fund
  have : HasDonors t.g t.W.T.K := t.hasDonors
  have h : Expedition t.W t.d t.r t.c := by
    refine ⟨year, service law, geo, ?_, cedar, warm, claim_thrift t.W, rains⟩
    intro d hd
    obtain ⟨sheet, light⟩ := shelf d hd
    exact ⟨sheet, light, @fun _ => light.lit.festival.jets⟩
  intro u B e b _ c
  have power := t.W.power
  have press := h.press u power (fun _ X => tip power u _ X.e)
  exact matched t.W u t.total (fund u) B e c _ (fun Y X => press.sails Y X b c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
