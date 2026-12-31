module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing.Cert.Rename
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing.Factors
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock

/-!
# Pairing acceptances
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}
variable {d d' : Cap c.s p N L} {z : d.Signal} {z' : d'.Signal}
variable {cash cash' fund fund' : Probe c.D.data L}

variable [Helpers] [Process]

private lemma pair_aux {e : Backing c d} {e' : Backing c d'}
    (h : e.Cert z cash fund) (h' : e'.Cert z' cash' fund')
    (hd : Disjoint e.K.osc.dom e'.K.osc.dom) :
    (reserve c).accept (d.pair d') (d.pairSignal d' z z')
      (cash * cash') (fund * fund') := by
  have hc := (Kit.empty_apart.mpr hd).compat Kit.empty_sub Kit.empty_sub
  have hg := h.good.union h'.good hc
  have hp := (Kit.sub_union_left.legal_stamp h.good hg h.legal).pair
    (hc.sub_union_right.legal_stamp h'.good hg h'.legal)
  obtain ⟨u,v,hk⟩ := c.frame.kernel_union noPenalty h.good.toValid h'.good.toValid hd
    (Caps.merge_left (a := e.caps) (b := e'.caps)) (Caps.merge_right hd)
  let g : d.Var ⊕ d'.Var ≃ (d.pair d').Var := Equiv.sumSumSumComm ..
  let r : Backing c (d.pair d') := {
    K := e.K.union e'.K
    stampVal := (e.stamp.pair e'.stamp).val
    caps := Caps.merge e.K.osc.dom e.caps e'.caps
    src := .trans (.iso u.symm) (e.src.pair e'.src)
    dst := .trans (.iso v.symm) (e.dst.pair e'.dst)
    actual := Sum.elim e.actual e'.actual ∘ g.symm }
  have hl : ∀ j, r.actual (d.inl d' j) = e.actual j := by rintro (_|_) <;> rfl
  have hr : ∀ j, r.actual (d.inr d' j) = e'.actual j := by rintro (_|_) <;> rfl
  have split : ∀ j, (∃ i, d.inl d' i = j) ∨ ∃ i, d.inr d' i = j := by
    rintro ((x|x)|(x|x))
    · exact .inl ⟨.inl x,rfl⟩
    · exact .inr ⟨.inl x,rfl⟩
    · exact .inl ⟨.inr x,rfl⟩
    · exact .inr ⟨.inr x,rfl⟩
  refine ⟨r,hg,hp,?_,?_, Backing.agrees_pair h h' ?_ (by intros; rfl) hl hr, ?_⟩
  · intro j
    rcases split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [hl]; exact (h.live _).extend Kit.sub_union_left h.good hg
    · rw [hr]; exact (h'.live _).extend hc.sub_union_right h'.good hg
  · intro j
    rcases split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [hl,Cap.weight_inl]; exact (h.supply _).extend Kit.sub_union_left hg
    · rw [hr,Cap.weight_inr]; exact (h'.supply _).extend hc.sub_union_right hg
  · intro l i b a P Q hP hQ
    change 1 * (e.dst.factor i b.1 * e'.dst.factor i b.2) *
      (1 * (e.src.factor i a.1 * e'.src.factor i a.2)) *
      c.frame.kernel (e.K.osc.union e'.K.osc) (Caps.merge e.K.osc.dom e.caps e'.caps) l i
      ((v.row i).symm (e.dst.row i b.1, e'.dst.row i b.2))
      ((u.row i).symm (e.src.row i a.1, e'.src.row i a.2)) (P * Q) = _
    rw [hk _ _ _ _ _ _ hP hQ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        one_mul, one_mul, mul_mul_mul_comm (e.dst.factor i b.1), mul_mul_mul_comm]
  · change cash * cash' * bill c (e.K.union e'.K) (e.stamp.pair e'.stamp) ≤ _
    rw [bill_union h.good h'.good hd h.legal h'.legal, mul_mul_mul_comm]
    exact mul_le_mul' h.bound h'.bound

lemma pair (h : (reserve c).accept d z cash fund) (h' : (reserve c).accept d' z' cash' fund') :
    (reserve c).accept (d.pair d') (d.pairSignal d' z z')
      (cash * cash') (fund * fund') := by
  obtain ⟨e,h⟩ := h
  obtain ⟨e',h'⟩ := h'
  obtain ⟨r,-,hr⟩ := Kit.exists_apart .empty e.K e'.K
  obtain ⟨_,h,eq⟩ := h.rename r
  exact pair_aux h h' (eq.symm ▸ Kit.empty_apart.mp hr)

end Vault

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
