module

public import OAI.NumberTheory.Langlands.ED.Squares
public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.On.FormLat
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FrameStep
import OAI.NumberTheory.Langlands.ED.Pivot
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # Gauge lattices in rational charts -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Gauge

open Division ArithmeticIntersections FundamentalCurve
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]
variable {A : Diagram d R.B} {X : R.Bundle}

@[expose] public def Charted (g : Gauge A X) : Prop :=
  ∀ W, edist (g.lat W) X.form < ⊤

variable {g : Gauge A X}

@[expose] public def Charted.chart (hg : g.Charted) (W : Width d) : X.form.Component :=
  ⟨g.lat W, hg W⟩

variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]
variable {s : k →+* R.k} {ρ : B →ₐ[k] R.End s X.gen} {p : Framed k d B}
variable (h : X.form.On ρ) (hr : g.Reads p (fun b => KEnd.hom (ρ b)))

include hr in
public lemma bind (W x) :
    (p.system W x).sub ≤ Arith.Form.binds ρ (g.lat W) (g.lat (W + twice x)) := by
  rw [Framed.sub_system,Submodule.span_le]
  have he (a : Arrow W (W + twice x)) : p.eval a ∈ Arith.Form.binds ρ (g.lat W) (g.lat (W + twice x)) := by
    have := g.integral_op a
    rw [hr a] at this
    exact this
  exact Set.insert_subset (he _) (Set.singleton_subset_iff.mpr (he _))

omit [Division] in
lemma eiff {α : Type*} [EMetricSpace α] {a b c : α} (h : edist a b < ⊤) :
    edist a c < ⊤ ↔ edist b c < ⊤ :=
  ⟨fun ha => (edist_triangle ..).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(edist_comm b a).trans_lt h, ha⟩),
   fun hb => (edist_triangle ..).trans_lt (ENNReal.add_lt_top.mpr ⟨h,hb⟩)⟩

include h hr

lemma step (W x) :
    edist (g.lat W) X.form < ⊤ ↔ edist (g.lat (W + twice x)) X.form < ⊤ := by
  obtain ⟨u,hu⟩ := h.many.exists_unit (p.system W x)
  let i := KEnd.isoOf ρ u
  have hle : (g.lat W).reframe i ≤ g.lat (W + twice x) :=
    (Arith.Form.unit_binds ρ u ..).mp (bind hr _ _ hu)
  have he : edist (X.form.reframe i) X.form < ⊤ :=
    (Arith.Form.pole_hom_finite ..).mp (h.rat _)
  rw [← eiff (Arith.Form.edist_lt_of_le hle), ← Arith.Form.edist_reframe (g.lat W) X.form i,
    edist_comm, eiff he, edist_comm]

public lemma charted (hb : g.Based) : g.Charted := by
  let P W := edist (g.lat W) X.form < ⊤
  have hi V : ∀ W, P W ↔ P (W + V) := by
    induction V using twice_induction with
    | base x => exact fun W => step h hr W x
    | add V U a b => intro W; rw [← add_assoc, ← b, ← a]
    | neg V a => intro W; rw [a (W + -V)]; simp
  intro W
  exact zero_add W ▸ (hi W 0).mp hb

end OAI.NumberTheory.Langlands.ED.Gauge

/-! # Exact pricing in a horizontal chart -/

namespace OAI.NumberTheory.Langlands.ED

open Division ArithmeticIntersections FundamentalCurve
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]
variable {A : Diagram d R.B} {s : Scalar R}
variable [PencilExtension.{0}]

namespace Scalar.Horizontal

variable [R.Coherent] (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

public lemma bdeg_add_sq (W : Width d) (x : d → GaussRat) :
    bdeg (A (W + Width.sq x)) - bdeg (A W) =
      brank (A 0) * (gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re := by
  have e := ha.dxy_eq hs (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x) W.mat
  rw [dxy, ← Width.mat_sq, ← Width.mat_add,
    (ha.family hs).isDegree.eval (Set.mem_univ _),
    (ha.family hs).isDegree.eval (Set.mem_univ _)] at e
  simpa using congrArg Complex.re e

public lemma bdeg_add_twice (W : Width d) (x : d → GaussRat) :
    (bdeg (A (W + twice x)) - bdeg (A W)) / brank (A 0) =
      2 * (gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re := by
  rw [div_eq_iff ha.pos.ne', twice,two_smul, ← add_assoc]
  linarith [ha.bdeg_add_sq hs W x, ha.bdeg_add_sq hs (W + Width.sq x) x]

end Scalar.Horizontal

namespace Gauge.Charted

variable {X : R.Bundle} {g : Gauge A X} (hg : g.Charted)
variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]
variable {s' : k →+* R.k} {ρ : B →ₐ[k] R.End s' X.gen} {p : Framed k d B}
variable {ℓ : Arith.TorsionLength R}

variable (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

public lemma act (h : X.form.On ρ) (hr : g.Reads p (fun b => KEnd.hom (ρ b)))
    (t : ℓ.Tariff) (W : Width d) (x) :
    (h.lat t).act (p.system W x) (hg.chart W) = hg.chart (W + twice x) := by
  refine le_antisymm ?_ ?_
  · rw [Trop.LatticeData.act_le,Arith.Form.On.binds]
    exact bind hr W x

  · have hw : ∃ V, W = V + twice x := ⟨W - twice x, by simp⟩
    obtain ⟨V,rfl⟩ := hw
    have e := ha.pencil.pencil_sq hs.effective (Set.mem_univ V) x
      (Set.mem_univ _) (Set.mem_univ _)
    have hb := (h.lat t).act_binds (p.system (V + twice x) x) (hg.chart (V + twice x))
    rw [Framed.sub_system,Arith.Form.On.binds,Submodule.span_le] at hb
    refine lat_le g e ?_ ?_
    · rw [hr]; exact hb (Set.mem_insert ..)
    · rw [hr]; exact hb (Set.mem_insert_of_mem _ rfl)

variable [R.Coherent]

omit [Algebra K0 k] in
public lemma deg_sub (h : X.form.On ρ) (t : ℓ.FullTariff) (W : Width d) (x) :
    (h.lat t.toTariff).deg (hg.chart (W + twice x)) - (h.lat t.toTariff).deg (hg.chart W) =
      2 * (gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re := by
  have e (V) : (hg.chart V).val.deg = bdeg (A V) := by
    change (g.lat V).deg = _
    erw [lat, Arith.Form.deg_reframe, Arith.Bundle.deg_form]
    rfl
  rw [h.full_deg t,h.full_deg t,← sub_div,sub_sub_sub_cancel_right,e,e,← R.rank_iso (g.e 0)]
  exact ha.bdeg_add_twice hs W x

public theorem accurate [Laws] (h : X.form.On ρ) (hr : g.Reads p (fun b => KEnd.hom (ρ b)))
    (t : ℓ.FullTariff) :
    p.Accurate (h.lat t.toTariff) hg.chart :=
  p.accurate_of_affine _ _ (h.full_permute t) (hg.act ha hs h hr t.toTariff)
    (fun x => ⟨_,fun W => (sub_eq_iff_eq_add'.mp (hg.deg_sub ha hs h t W x))⟩)

end Gauge.Charted
end OAI.NumberTheory.Langlands.ED
