module

public import OAI.NumberTheory.Langlands.Duality.LocalP
public import OAI.NumberTheory.Langlands.PeriodDuality
public import OAI.ArithmeticGeometry.Langlands.HT
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.ClosureHom.LocalLabel
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.PadicLocalField

/-! Applying period duality. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality.LocalP

open Analysis.Langlands ArithmeticGeometry.Langlands

open Function Module Fseq

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (a : ClosureHom ℚ_[p] K) (ha : Isometry a.base)
include ha

private theorem deg :
    finrank ℚ_[p] (fixedBase a.galMap.toMonoidHom) = absDegree K := by
  let := normedAlgebraOfIsometry _ ha
  let e : K ≃ₐ[ℚ_[p]] fixedBase a.galMap.toMonoidHom :=
    { a.fixedBaseEquiv ha with commutes' := a.fixedBaseEquiv_base ha }
  rw [absDegree_eq_padic_finrank p, e.toLinearEquiv.finrank_eq]

omit ha

variable [PeriodRings] [PeriodRingFacts] [PeriodFilLift]

private theorem good {G : Type} [Group G] {i : G →* Gp p}
    (hi : IsOpen (Set.range i)) {X : FRep ℚ_[p] G} (hx : X.DRAdmissible i) :
    Good i X :=
  ⟨hx.finiteDdR hi, surjective_Dq _ _ fun _ => PeriodFilLift.lift hi hx⟩

public theorem inputs [StDuality] [DRDuality] : Inputs where
  info a ha X Y _ _ P lx ly px := by
    have hf := a.finite_of_padic ha
    have hi := a.injective_galMap hf
    let i := a.galMap.toMonoidHom
    have hr : IsOpen (Set.range i) := a.isOpen_range hf
    have ho : IsOpenMap i := Topology.IsOpenEmbedding.isOpenMap
      ⟨(a.galMap.continuous.isClosedEmbedding hi).isEmbedding, hr⟩
    have hb : CyclotomicDuality i P.b := ⟨lx, ly, fun g x y => by
      change _ = cycloQ _ _ (a.galMap g) * _
      simp [P.equiv]⟩
    have flu : CyclotomicDuality i P.b.flip :=
      ⟨ly, lx, fun _ _ _ => hb.multiplier _ _ _⟩
    have py := StDuality.pot ho hb px
    have x := px.dR hi ho
    have y := py.dR hi ho
    refine ⟨good hr x, py, ?_, ?_⟩
    · rw [mul_comm, ← deg a ha, ← y.finrank_DdR hr]
      have := (good hr x).t_eq
      have := (good hr y).t_eq
      have := DRDuality.dimension hr flu y x
      change t i X + t i Y = _
      omega
    · obtain ⟨b, _, h, f, n⟩ := StDuality.pairing ho hb px py
      exact ⟨b, h.1, fun x y => by rw [Nat.cast_smul_eq_nsmul]; exact f x y, n⟩

end OAI.NumberTheory.Langlands.Duality.LocalP
