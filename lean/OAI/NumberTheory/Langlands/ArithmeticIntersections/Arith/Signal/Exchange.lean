module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorSignal
import OAI.NumberTheory.Langlands.Bind
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal.Enlarge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat

/-!
# Stable pole and pricing
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal

open Langlands Langlands.ArithmeticIntersections Langlands.ArithmeticIntersections Langlands.FundamentalCurve Langlands.FundamentalCurve Forms Trop _root_.CategoryTheory Filter Topology
open scoped Ac

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}

attribute [local instance] HavePricing.proved

variable [Uncountable k]

private lemma packet' {x : Signal s A} (hx : x.Good) (hi : x.Inversive) :
    x.Packet ((Reading.fixed x.act).price x.meter) := by
  obtain ⟨ℓ, t⟩ := HavePricing.full R
  exact packet hx hi (HavePricing.priced x.carrier.form s) t

open scoped IsMulCommutative in
private theorem adjoin_units (s : k →+* R.k) {X : R.Bundle} {ι : Type}
    (u : ι → Mor X.gen X.gen) (hr : ∀ i, X.Rat X (u i)) (hi : ∀ i, (u i).IsIso)
    (hc : ∀ i j, u i ≫ₐ u j = u j ≫ₐ u i) :
    ∃ (B : CommAlgCat.{0} k) (σ : B →ₐ[k] X.End s) (v : ι → Bˣ),
      (X.meter s).Rational σ ∧ Inversive ⟨X, σ⟩ ∧
      ∀ i, KEnd.hom (σ (v i).val) = u i := by
  let w : ι → X.End s := fun i => KEnd.hom.symm (u i)
  have we (i) : KEnd.hom (w i) = u i := KEnd.hom.apply_symm_apply _
  let U := Algebra.adjoin k (Set.range w)
  have : IsMulCommutative U := by
    refine Algebra.isMulCommutative_adjoin k ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact KEnd.ext (by simp only [KEnd.hom_mul, we]; exact hc ..)
  let C := CommAlgCat.of k U
  let ρ : C →ₐ[k] X.End s := U.val

  have rat : (X.meter s).Rational ρ := by
    rintro ⟨b, h⟩
    apply (Bundle.meter_rat b).mpr
    induction h using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; rw [we]; exact hr _
    | algebraMap =>
      apply Bundle.Integral.rat
      rw [KEnd.hom_algebraMap, ← Bundle.map_scalar]
      exact ⟨_, rfl⟩
    | add _ _ _ _ h j => rw [map_add]; exact h.add j
    | mul _ _ _ _ h j => rw [KEnd.hom_mul]; exact j.seq h
  let := (HavePricing.priced X.form s).regular
  obtain ⟨B, σ, f, e, rat', _, inv, _⟩ := enlargeAction rat
  let w' i := f (⟨w i, Algebra.subset_adjoin (Set.mem_range_self _)⟩ : C)
  have we' i : KEnd.hom (σ (w' i)) = u i :=
    (congrArg KEnd.hom (DFunLike.congr_fun e _)).trans (we _)
  have units i : IsUnit (w' i) := by
    apply inv
    have hu : IsUnit (KEnd.hom (σ (w' i))) := by rw [we', Mor.isUnit_iff]; exact hi i
    simpa using hu.map (KEnd.hom (s := R.genericScalar s)).symm
  exact ⟨B, σ, fun i => (units i).unit, rat', inv, we'⟩

public theorem Exchange.proved (s : k →+* R.k) : Exchange s where
  finite {X u} hr L := by
    rw [← Mor.seq_aid u, ← Mor.aid_seq u]
    have hf := L.finite
    have hg := hf
    rw [edist_comm] at hg
    rw [Form.edist_lt_top] at hf hg
    exact (Form.pole_seq L.val X.form L.val _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(Form.pole_seq _ X.form _ _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨hf, Bundle.form_pole_lt_top_iff.mpr hr⟩), hg⟩)
  minimum {X} hx {ι} _ u hr hi hc := by
    obtain ⟨B, σ, v, rat, inv, e⟩ := adjoin_units s u hr hi hc
    let x : Signal s B := ⟨X, σ⟩
    have p := packet' (show x.Good from ⟨hx, rat⟩) inv
    rw [← funext e]
    exact ⟨fun i => _, fun i => p.market (v i), fun i L => p.lower (v i) L, p.upper v⟩
  enlarge {A x} hx := by
    let := (HavePricing.priced x.carrier.form s).regular
    exact hx.enlarge
  alpha hx hi :=
    ⟨_, (packet' hx hi).market, fun _ => (packet' hx hi).unique hx⟩
  gain hx hi _ ha := by
    have p := packet' hx hi
    exact p.unique hx ha ▸ p.gains

private theorem prices (s : k →+* R.k) : Prices s where
  regular L := (HavePricing.priced L s).regular
  carries L := (HavePricing.priced L s).carries

public theorem Table.proved (s : k →+* R.k) [Points k] [Points.HeightAPI k] :
    Table s := by
  let := prices s
  exact {
    along := Good.q_comp
    read := by
      intro A x hx hi a ha p
      have hp := packet' hx hi
      rw [hp.unique hx ha]
      exact congrArg (fun q : RatPSD _ => q p)
        ((Reading.ok_fixed hx.rat).q_eq_price hp.gains.many)
    tensor := Good.tensor }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal
