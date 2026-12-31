module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Distance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.Sb.GradeCyl

/-! Polarization of replica distance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith}

@[implicit_reducible] def source (f : Gauge R) : R.Bundle := Bundle.of f.U.obj

lemma rank_source (f : Gauge R) : f.source.rank = f.B.rank := by
  rw [f.B.rank_eq_rk, R.rk_exact f.U.short, IsTorsion.rk_eq f.U.quot, add_zero]
  rfl

variable (f g : Gauge R)

/-- Intersect the reduction by f with an object M. -/
def bill (f : Gauge R) (M : R.C) : ℝ :=
  R.deg (M ⊗ₒ f.U.quot) / f.B.rank

def pair : ℝ :=
  R.deg (f.U.quot ⊗ₒ g.U.quot) / (f.B.rank * g.B.rank)

def gap : ℝ :=
  g.mass - f.pair g

lemma pair_comm : f.pair g = g.pair f := by
  rw [pair, pair, R.deg_iso (tBraid ..), mul_comm]

lemma pair_bill : f.pair g = g.bill f.U.quot / f.B.rank := by
  rw [pair, bill, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

lemma gap_swap : f.gap g = g.gap f + (g.mass - f.mass) := by
  rw [gap, gap, pair_comm f]
  ring

lemma mass_nonneg : 0 ≤ f.mass := div_nonneg (R.deg_nonneg _) f.pos.le

def replica : Replica R := ⟨f.B, f.U⟩

lemma good : f.replica.Good := ⟨f.pos, f.torsion⟩

/-- External inclusion. -/
def Below : Prop := f.replica.Below g.replica

abbrev west : Sb (f.B.obj ⊗ₒ g.B.obj) := (tRight g.B.obj).sub f.U

abbrev east : Sb (f.B.obj ⊗ₒ g.B.obj) := (tLeft f.B.obj).sub g.U

lemma below_iff : f.Below g ↔ f.west g ≤ f.east g := Iff.rfl

@[no_expose] def westQuot : IsoA (f.west g).quot (f.U.quot ⊗ₒ g.B.obj) :=
  ((R.rightExact_right _).quotComp_isIso _).iso

@[no_expose] def eastQuot : IsoA (f.east g).quot (f.B.obj ⊗ₒ g.U.quot) :=
  ((R.rightExact_left _).quotComp_isIso _).iso

lemma east_bill : R.deg (f.east g).quot = f.B.rank * R.deg g.U.quot := by
  rw [R.deg_iso (f.eastQuot g), R.deg_tensor, IsTorsion.rk_eq g.U.quot, mul_zero, add_zero,
    f.B.rank_eq_rk]

lemma west_bill : R.deg (f.west g).quot = R.deg f.U.quot * g.B.rank := by
  rw [R.deg_iso (f.westQuot g), R.deg_tensor_right, IsTorsion.rk_eq, zero_mul, zero_add,
    g.B.rank_eq_rk]

private lemma pull_bill {X Y : R.C} {p : Mor X Y} (hp : p.Epic) (V : Sb Y) :
    R.deg (p.pull V).quot = R.deg V.quot := by
  rw [R.deg_quot, R.deg_pull_of_epic hp, R.deg_quot,
    R.deg_exact ⟨p.ker.incl_monic, p.exact_ker, hp⟩]
  ring

lemma roof_bill : R.deg (f.west g ⊔ f.east g).quot = R.deg (f.U.quot ⊗ₒ g.U.quot) := by
  change R.deg (f.U.boxPlus g.U).quot = _
  rw [Sb.boxPlus_projL]
  have hp : (f.U.proj ▷ₐ g.B.obj).Epic := (R.rightExact_right _).map_epic f.U.proj_epic
  rw [pull_bill hp]
  exact R.deg_iso ((R.rightExact_left _).quotComp_isIso _).iso

lemma gap_cylinder :
    f.gap g * (f.B.rank * g.B.rank) =
      R.deg (f.west g).obj - R.deg (f.west g ⊓ f.east g).obj := by
  have e : f.gap g * (f.B.rank * g.B.rank) =
      f.B.rank * R.deg g.U.quot - R.deg (f.U.quot ⊗ₒ g.U.quot) := by
    unfold gap pair mass
    have := f.pos
    have := g.pos
    field_simp
  rw [e, ← east_bill, ← roof_bill, R.deg_quot, R.deg_quot]
  linarith [R.deg_sup_add_deg_inf (f.west g) (f.east g)]

lemma gap_cylinder' :
    g.gap f * (f.B.rank * g.B.rank) =
      R.deg (f.east g).obj - R.deg (f.west g ⊓ f.east g).obj := by
  have e : g.gap f * (f.B.rank * g.B.rank) =
      R.deg f.U.quot * g.B.rank - R.deg (f.U.quot ⊗ₒ g.U.quot) := by
    rw [gap, pair_comm, pair, mass]
    have := f.pos
    have := g.pos
    field_simp
  rw [e, ← west_bill, ← roof_bill, R.deg_quot, R.deg_quot]
  linarith [R.deg_sup_add_deg_inf (f.west g) (f.east g)]

lemma gap_nonneg : 0 ≤ f.gap g := by
  apply nonneg_of_mul_nonneg_left _ (mul_pos f.pos g.pos)
  rw [gap_cylinder, ← R.deg_proj_push]
  have : IsTorsion (f.east g).quot := .of_iso (f.eastQuot g)
  exact R.deg_nonneg _

lemma below_iff_gap : f.Below g ↔ f.gap g ≤ 0 := by
  rw [below_iff, ← mul_le_mul_iff_left₀ (mul_pos f.pos g.pos), zero_mul, gap_cylinder]
  constructor
  · intro h
    rw [inf_eq_left.mpr h]
    exact le_of_eq (sub_self _)
  rw [← R.deg_proj_push]
  have : IsTorsion (f.east g).quot := .of_iso (f.eastQuot g)
  intro h
  have h' := R.eq_bot_of_deg_eq_zero (le_antisymm h (R.deg_nonneg _))
  simpa using Mor.push_le_iff.mp h'.le

lemma delta_gap : f.delta g = f.gap g + g.gap f := by
  simp only [delta, Sb.tensor_top, Sb.top_tensor]
  change (R.deg (f.west g ⊔ f.east g).obj - R.deg (f.west g ⊓ f.east g).obj) / _ = _
  rw [div_eq_iff (mul_pos f.pos g.pos).ne', add_mul, gap_cylinder, gap_cylinder']
  linarith [R.deg_sup_add_deg_inf (f.west g) (f.east g)]

lemma delta_mass : f.delta g = f.mass + g.mass - 2 * f.pair g := by
  rw [delta_gap, gap, gap, pair_comm g]
  ring

lemma delta_comm : f.delta g = g.delta f := by rw [delta_gap, delta_gap, add_comm]

lemma delta_nonneg : 0 ≤ f.delta g := delta_gap f g ▸ add_nonneg (gap_nonneg ..) (gap_nonneg ..)

lemma gap_le_delta : f.gap g ≤ f.delta g := by rw [delta_gap]; exact le_add_of_nonneg_right (gap_nonneg ..)

lemma abs_mass : |f.mass - g.mass| ≤ f.delta g := by
  rw [delta_gap, abs_le]
  constructor <;> linarith [gap_swap f g, gap_nonneg f g, gap_nonneg g f]

variable {f g}

lemma Below.gap (h : f.Below g) : f.gap g = 0 :=
  le_antisymm ((below_iff_gap ..).mp h) (gap_nonneg ..)

lemma Below.delta (h : f.Below g) : f.delta g = f.mass - g.mass := by
  rw [delta_gap, gap_swap g, h.gap]
  ring

lemma Below.mass (h : f.Below g) : g.mass ≤ f.mass := sub_nonneg.mp (h.delta ▸ delta_nonneg f g)

lemma ideal_mass (I : R.Ideal) : (ofIdeal I).mass = I.mass := I.pre_mass

lemma below_ideal (f : Gauge R) (I : R.Ideal) :
    f.Below (ofIdeal I) ↔ f.U ≤ I.act f.B.obj :=
  f.replica.below_ideal _

lemma below_ideals (I J : R.Ideal) :
    (ofIdeal I).Below (ofIdeal J) ↔ I ≤ J := I.pre_below J

lemma delta_self_ideal (I : R.Ideal) : (ofIdeal I).delta (ofIdeal I) = 0 := by
  rw [((below_ideals I I).mpr le_rfl).delta, sub_self]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
