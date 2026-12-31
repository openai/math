module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar
public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.OrdinaryLands
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System.PrimeCalibration
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System.Cheap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Station.Travel
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Stations and clearing
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac PrimeCentral

public theorem station [OC.PathAPI] [OC.WireAPI] [Literal.BridgeTheorem] :
    StationTheorem where
  station X := by
    have h p i := X.law.primeCalibration X.d
      (X.d.good ⊥).neutral_wire (X.d.good ⊥).rank_wire p (post _ p).property i
    choose reader bridge using fun p i =>
      Literal.BridgeTheorem.exists_reader (X.localD p i) (X.law.loc (post _ p) i)
        ((h p i).compatible (X.primeAct p))
    exact ⟨{
      lands := X.d.lands _ (by rintro _ ⟨v,rfl⟩; exact ⟨⊥,v,rfl⟩)
      calibration := h
      cheap p i := X.law.cheap (post _ p) i
      reader := reader
      bridge := bridge
    }⟩

variable {R : Arith}

private lemma form_deg (x : R.Bundle) : x.form.deg = R.deg x.obj :=
  R.deg_iso (Bundle.Integral.liftIso (e := IsoA.refl _) x.integral_ofRep x.integral_toRep)

private lemma reframe_deg {P Q : R.G} (a : Form P) (i : IsoA P Q) :
    (a.reframe i).deg = a.deg :=
  form_deg (a.rep.reframe i)

private lemma add_deg (a b : R.UnitForm) :
    (a+b).deg = a.deg + b.deg := by
  change ((a.tensor b).reframe (tLUnit _)).deg = _
  rw [reframe_deg]
  change (a.rep.tensor b.rep).form.deg = _
  rw [form_deg]
  change R.deg (a.rep.obj ⊗ₒ b.rep.obj) = _
  have h (f : R.UnitForm) : R.rk f.rep.obj = 1 :=
    (R.rank_iso f.rep.iso).trans R.rank_unit
  rw [R.deg_tensor, h a,h b]
  simp only [one_mul,mul_one]
  exact add_comm ..

private lemma desk (B : Base) [B.Regular] : Desk B where
  injective := by
    intro p q e
    by_contra ne
    have h : (B.prime p).Coprime (B.prime q) := B.coprime_prime ne
    rw [← e] at h
    have hw := (B.prime p).isLocal_window 0 1
    have hz := B.R.deg_eq_zero_of (h.isZero hw hw)
    rw [Place.deg_window,B.weight_prime] at hz
    norm_num [width] at hz
  weight := B.weight_prime
  zero := by
    have h := add_deg (0 : B.R.UnitForm) 0
    rw [add_zero] at h
    change (0 : B.R.UnitForm).deg = _
    linarith
  add a b := add_deg a.form b.form

public theorem clearing : ClearingTheorem where
  clearing {B} _ _ _ _ _ _ _ S := by
    have := desk B
    exact S.clearing

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
