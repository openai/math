module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.API
public import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.JewelPaid
import OAI.NumberTheory.Langlands.ED.StandardCode.CodeClosure
import OAI.NumberTheory.Langlands.ED.Standard
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPResults
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field

/-!
# Closure
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticGeometry.Langlands

open ED ArithmeticIntersections FundamentalCurve
open scoped ED.Standard

open scoped ED.StandardCode in
public theorem api : API := by
  have := PennantAPI.proof
  have := SetupPricesAPI.proof
  have := Jet.SetupAPI.proved
  have := FixedAPI.proof
  have := BaseFormCompleteAPI.proved
  have := HaveAtlas.proved
  have := edgeGeometryDone
  have := ParadeAPI.proof
  have := FocusSlopeAPI.proved
  have := HaveTapeSource.proved
  have := Arith.DeviationAPI.proof
  have := HaveManyScalars.proved
  have := Forms.Actual.canonicalFlatProduct
  apply assemble Script.Generic.results
  apply paid

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
