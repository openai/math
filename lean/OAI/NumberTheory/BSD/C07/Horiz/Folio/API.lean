module

public import OAI.NumberTheory.BSD.C07.Horiz.Diag
import OAI.NumberTheory.BSD.AG.Widths.Level
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C07.Horiz.BookAPI

public section
noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.Horiz
open RankCircuits.EC Lit ShaFiniteness Filter
open scoped ComplexOrder Topology

-- Avoid costly searches via ℂ-scalar restriction
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

section
variable {E : Geo} {I J : Scope} {U V W : Width} {D : ℕ+}

/-! ## Truncation and scaling -/

/-- Interior determinant; zero off the PD cone. -/
@[expose] def posDet (J : Scope) (W : Width) : ℝ :=
  open Classical in if W.PD J then (W.det J).re else 0

lemma posDet_pd (h : W.PD J) : posDet J W = (W.det J).re := ite_eq_left h

lemma posDet_not_pd (h : ¬ W.PD J) : posDet J W = 0 := ite_eq_right h

lemma trunc_pd (h : W.PD J) :
    trunc E J W D = sections E false (K D • W) :=
  ite_eq_left h

lemma trunc_not_pd (h : ¬ W.PD J) :
    trunc E J W D = ⊥ :=
  ite_eq_right h

lemma trunc_le :
    trunc E J W D ≤ sections E false (K D • W) := by
  unfold trunc
  split
  · exact le_rfl
  · exact bot_le

lemma tendsto_sq_dlarge : Tendsto (fun D => D^2) dlarge dlarge := by
  apply Axis.dlarge_tendsto
  intro m
  refine eventually_dlarge.mpr ⟨m, ?_⟩
  intro n hn
  exact dvd_pow hn (by decide)

lemma Valid.ag_scaled (h : Valid J W) :
    ∀ᶠ D in dlarge, AGWidth false (K D • W) :=
  tendsto_sq_dlarge.eventually (h.good.1.eventually_agWidth h.good.1.herm)

lemma Pos.pd_scaled (h : Pos J W) (D : ℕ+) : (K D • W).PD J := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact h.pd.smul (Nat.cast_pos.mpr (K_pos D))

lemma power_width (W : Width) {q : ℚ} (hq : 0 ≤ q) :
    ∀ᶠ D in dlarge, K D • (q • W) = powerNat q D • W := by
  filter_upwards [eventually_powerNat_cast hq] with D he
  simp_rw [← Nat.cast_smul_eq_nsmul ℚ, he, smul_smul]
  rw [mul_comm]

end

/-! ## Page operations -/

class PageAPI : Prop where
  mul_mem_trunc {E J U V W D} (h : Step J U V W) {s t}
      (hs : s ∈ sections E false (K D • W)) (ht : t ∈ trunc E J U D) :
    s * t ∈ trunc E J V D

  mat_cost {E J W B} (h : Book.Good B E J W) {X : Space} {v : ∀ D, X.idx D → MarkVal}
      {d} (hv : Page E J W v d) :
    (B.mat v).Cost d

  mul {E J U V W} {X : Space} {v : ∀ D, X.idx D → MarkVal}
      {d f e} (hv : Page E J U v d) (h : Step J U V W) (hf : OK E W f e) :
    Page E J V (fun D j => f D * v D j) (e + d)

  join {E I I' J U U' V} {X Y : Space} {v : ∀ D, X.idx D → MarkVal}
      {w : ∀ D, Y.idx D → MarkVal} {d e} (hv : Page E I U v d) (hw : Page E I' U' w e)
      (h : Parts₂ I I' J U U' V) :
    Page E J V (X := X.tens Y) (fun D j => v D j.1 * w D j.2) (d + e)

  pull {E I J U V M} {X : Space} {v : ∀ D, X.idx D → MarkVal}
      {d} (hv : Page E I U v d) (h : Changed I J U V M) :
    Page E J V (fun D j => pullM M (v D j)) d

  one (E) {J V} (hJ : J = ∅) (hV : V = 0) :
    Page E J V (X := .unit) 1 0

  canon_good (E) {J W} (h : Valid J W) :
    (canon E J W).Good E J W

  Ztable_good (E) {i : Axis} (hi : i.div = true) (w) :
    ZSpec E i w (Ztable E i w)

  trunc_finrank (E) {J W} (h : Valid J W) :
    ∀ᶠ D in dlarge,
      (Module.finrank Kalg (trunc E J W D) : ℝ) / (K D : ℝ) ^ J.card = posDet J W

  tendsto_sections_finrank (E) {J W} (h : Valid J W) :
    Tendsto (fun D =>
      (Module.finrank Kalg (sections E false (K D • W)) : ℝ) / (K D : ℝ) ^ J.card)
      dlarge (𝓝 (posDet J W))

export PageAPI (mul_mem_trunc canon_good Ztable_good trunc_finrank tendsto_sections_finrank)
namespace Page
export PageAPI (mul pull join one)
end Page
namespace Book.Good
export PageAPI (mat_cost)
end Book.Good

variable [PageAPI]

lemma Zbook_good (E) {i U w} (h : Unary i U w) :
    (Zbook E i w).Good E {i} U := by
  rw [h.eq]
  exact (Ztable_good E h.div w).good

variable {E : Geo} {J : Scope} {U V W : Width} {B T : Book}

lemma Book.Good.rank (h : B.Good E J W)
    {u : Ultrafilter ℕ+} (hu : (u : Filter ℕ+) ≤ dlarge) :
    B.space.rank u = posDet J W := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr' (hu ?_)
  filter_upwards [h.basis, trunc_finrank E h.page.valid] with D hb hd
  rw [h.page.grade, hb.card, hd]

lemma Book.Good.mat_good (h : B.Good E J W) {X : Space} {v : ∀ D, X.idx D → MarkVal}
    {d} (hv : Page E J W v d) :
    (B.mat v).Good ⊤ :=
  ⟨hv.grade.trans h.page.grade.symm, d, h.mat_cost hv⟩

lemma Book.Good.mulMat_cost (h : B.Good E J U) (h' : T.Good E J V)
    (s : Step J U V W) {f d} (hf : OK E W f d) :
    (B.mulMat T f).Cost d := by
  simpa only [mulMat, opMat, add_zero] using h'.mat_cost (h.page.mul s hf)

end OAI.NumberTheory.BSD.Horiz
