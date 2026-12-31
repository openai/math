module

public import OAI.NumberTheory.Langlands.ED.Diagram.Boxing.BoxPrice
public import OAI.NumberTheory.Langlands.Meter.Categorical

/-!
# Box with full-event spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Set
variable {e : Type} [Fintype e]
variable {A : Diagram d R.B} {B : Diagram e R.B} {X : Diagram (d ⊕ e) R.B}

namespace Boxing

variable (i : Boxing A B X)
variable {S : Type*} [MeasurableSpace S] {m : A.EMeter S} {E : Set S}

/-- The induced event label of a box family, solely from events on the left. -/
def onLeft (m : A.EMeter S) : X.EMeter S :=
  (((m.onLeft (Sb.pair ..)).via (R.genT.mul (A 0) (B 0))).via
    (R.gen.iso i.base).symm)

/-- Projection law for a left label. -/
theorem test_onLeft (pm : A.Paints m) (hE : MeasurableSet E) :
    i.Test (i.onLeft m) E (fun W V => A.proj m E W ▷ₐ B V) where
  natural a b := by rw [tMap_seq_tMap, tMap_seq_tMap, (nat_proj m E).univ,
    Mor.seq_aid, Mor.aid_seq]
  eq := by
    let u := R.genT.mul (A 0) (B 0)
    have l :
        ((m.onLeft (Sb.pair _ _)).via u).proj E = R.gen.map (A.proj m E 0 ▷ₐ B 0) := by
      rw [Meter.via, Meter.proj_push_iso, m.proj_onLeft, ← pm.gen_proj hE,
        ← R.genT.map_aid]
      erw [R.genT.mul_nat, ← Mor.seq_assoc, u.inv_hom, Mor.aid_seq]
      rfl
    let b := R.gen.iso i.base
    erw [onLeft, Meter.via, Meter.proj_push_iso, l]
    change (b.hom ≫ₐ _ ≫ₐ b.inv) ≫ₐ b.hom = _
    rw [Mor.seq_assoc, Mor.seq_assoc, b.inv_hom, Mor.seq_aid]
    rfl

private def fullSummand (B : Diagram e R.B) : B.Summand where
  obj := B
  i _ := aid _
  p _ := aid _
  nat_i := .aid
  nat_p := .aid
  id _ := Mor.aid_seq _

variable [PencilExtension.{0}] [Division.Laws] {s : Scalar R}
    (hx : s.Family univ X) (pm : A.Paints m)
include hx pm

theorem paints_onLeft : X.Paints (i.onLeft m) :=
  fun _ hE => (i.test_onLeft pm hE).projects hx hE

private theorem split_onLeft (hE : MeasurableSet E) :
    s.Product (A.slice m E) B (X.slice (i.onLeft m) E) := by
  let b := fullSummand B
  have k := (i.test_onLeft pm hE).sq hx hE (i.paints_onLeft hx pm)
  apply product _ (slice_family hx _ E)
  apply i.restrict (A.part m E) b (X.part (i.onLeft m) E)
  intro W V
  have u : b.proj V = aid _ := Mor.aid_seq _
  rw [u]
  exact k W V

open scoped InnerProductSpace

theorem test_charge [R.Coherent] (ha : s.Horizontal A) (hb : s.Horizontal B)
    (hE : MeasurableSet E) (x : d → ℂ) (y : e → ℂ) :
    ⟪s.vec B y, A.charge s m x E⟫_ℂ =
      X.price (i.onLeft m) (leftRow x) (rightRow y) E := by
  have p := i.product hx
  have q := i.split_onLeft hx pm hE
  have pk := i.paints_onLeft hx pm
  have px : 0 < brank (X 0) := (ha.product hb p).pos
  have law : (i.onLeft m).law.real E = m.law.real E := by
    apply mul_right_cancel₀ px.ne'
    rw [← measure_eq, ← pk.slice_base hE, q.rank_zero, pm.slice_base hE,
      measure_eq, p.rank_zero, mul_assoc]
  rw [charge, price, law]
  rcases (MeasureTheory.measureReal_nonneg (μ := m.law) (s := E)).eq_or_lt with z | z
  · rw [← z, zero_smul, zero_smul, inner_zero_right]
  have hs := hx.valid
  have a := pm.slice_horizontal ha hs hE z
  rw [← Complex.coe_smul, inner_smul_right, hs.inner_vec a hb,
    a.pair_eq hs hb q, Complex.real_smul]

end Boxing
end OAI.NumberTheory.Langlands.ED.Diagram
