module

public import OAI.NumberTheory.BSD.C04.Small.UnaryDefs
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefs
public import OAI.NumberTheory.BSD.AG.Deck.Defined

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open RankCircuits RankCircuits.EC ShaFiniteness AG Module Filter Topology
open scoped ComplexOrder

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

structure OrdBasisSpec (E : Geo) (W : Width) {ι : Type}
    (b : Basis ι Kalg (sections E false W)) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  defined (i : ι) : DefinedOrd E W gaussField (b i)
  fin {p : Nat.Primes} (σ : ℂ ≃+* Cp p) (i : ι) : supOrd E W (.fin σ) (b i) ≤ 1
  arch (g : AutC) (i : ι) : supOrd E W (.inf g) (b i) ≤ Real.exp e
  coord (w : World) (x : sections E false W) (i : ι) :
    w.v (b.repr x i) ≤ Real.exp e * supOrd E W w x
  good {p : Nat.Primes} (hp : E.Good p) (σ : ℂ ≃+* Cp p) (x : sections E false W) (i : ι) :
    (World.fin σ).v (b.repr x i) ≤ supOrd E W (.fin σ) x

class OrdBasisAPI : Prop where
  exists_ordBasis (E : Geo) (J : Scope) (W : Width)
      (h : RatBlock W) (hp : W.PD J) :
    ∃ err : ℕ → ℝ, Tendsto (fun n => err n / n) atTop (𝓝 0) ∧
      ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → d ∣ n →
        ∃ b : Basis (Fin (finrank Kalg (sections E false (n • W)))) Kalg (sections E false (n • W)),
          OrdBasisSpec E (n • W) b (err n)

class OrdUnaryAPI : Prop where
  exists_unary (E : Geo) (i : Axis) (n : ℕ) [NeZero n] :
    ∃ b : Basis (Fin n) Kalg (sections E false (n • i.sq)),
      OrdBasisSpec E (n • i.sq) b (unaryErr (i.color.geo E) n) ∧
        ∀ j, toS E i n (b j) = (unaryBasis (i.color.geo E) n j).val

namespace OrdBasisSpec

variable {E : Geo} {W : Width} {ι κ : Type} {b : Basis ι Kalg (sections E false W)} {e : ℝ}
  (h : OrdBasisSpec E W b e)
include h

theorem bound (w : World) (i : ι) : supOrd E W w (b i) ≤ Real.exp e := by
  cases w with
  | inf g => exact h.arch g i
  | fin σ => exact (h.fin σ i).trans (Real.one_le_exp h.nonneg)

theorem mono {d : ℝ} (hd : e ≤ d) : OrdBasisSpec E W b d where
  nonneg := h.nonneg.trans hd
  defined := h.defined
  fin := h.fin
  arch g i := (h.arch g i).trans (Real.exp_le_exp.mpr hd)
  coord w x i := by
    have p := h.coord w x i
    have nn : 0 ≤ supOrd E W w x :=
      nonneg_of_mul_nonneg_right ((w.v.nonneg _).trans p) (Real.exp_pos _)
    exact p.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) nn)
  good := h.good

theorem reindex (r : ι ≃ κ) : OrdBasisSpec E W (b.reindex r) e where
  nonneg := h.nonneg
  defined i := by rw [Basis.reindex_apply]; exact h.defined _
  fin σ i := by rw [Basis.reindex_apply]; exact h.fin σ _
  arch g i := by rw [Basis.reindex_apply]; exact h.arch g _
  coord w x i := by rw [Basis.repr_reindex_apply]; exact h.coord w x _
  good hp σ x i := by rw [Basis.repr_reindex_apply]; exact h.good hp σ x _

end OrdBasisSpec

end OAI.NumberTheory.BSD
