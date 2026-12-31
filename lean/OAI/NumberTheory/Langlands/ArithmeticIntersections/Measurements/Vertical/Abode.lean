module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Through
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
# Closure of residence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {K J : Kit c.s p N L}
variable {P : Probe c.D.data L} {d d' t : ℝ}
variable {x y : State c.D.data L}

lemma Abode.congr (h : Abode c x d K t)
    (le : x.val ≤ y.val.shift d') (ge : y.val ≤ x.val.shift d') :
    Abode c y (d+d') K t where
  good := h.good
  printed := h.printed
  upper := h.upper.trans (by
    rw [add_comm,EReal.coe_add,← Probe.shift_shift]
    exact Probe.shift_mono le le_rfl)
  lower := ge.trans (by
    rw [EReal.coe_add,← Probe.shift_shift]
    exact Probe.shift_mono h.lower le_rfl)
  through := (h.through.shift d').mono ge le_rfl

lemma resident_of_approx (h : ∀ ε : ℝ, 0 < ε → ∃ y, Resident c y ∧
    State.gap x y ≤ ENNReal.ofReal ε ∧ State.gap y x ≤ ENNReal.ofReal ε) :
    Resident c x := by
  intro ε he
  obtain ⟨y,hy,le,ge⟩ := h _ (half_pos he)
  obtain ⟨K,t,hk⟩ := hy _ (half_pos he)
  rw [← add_halves ε]
  exact ⟨_,_,hk.congr ((Probe.gap_le_ofReal_iff (half_pos he).le).mp le)
    ((Probe.gap_le_ofReal_iff (half_pos he).le).mp ge)⟩

variable [Process] [Helpers]

omit [Helpers] in
lemma output_pull (h : K.Good) (g : M → L) :
    output c (K.pull g) t = (output c K t).pull g := by
  rw [output,output,Probe.pull_shift,← bill_pull h Stamp.legal_one]
  rw [Stamp.pull_one]

lemma output_vert (h : K.Good) (e : ℝ) :
    output c (K.shift e) t = c.D.vert e (output c K t) := by
  rw [output,output,Scene.vert_shift,← bill_vertical h Stamp.legal_one,Stamp.vertical,
    Stamp.move_one, Stamp.retime_nil rfl]

lemma output_rename (h : K.Good) (e : Equiv.Perm Var) :
    output c (K.rename e) t = output c K t := by
  rw [output,output,← bill_rename h Stamp.legal_one e,
    show (Stamp.one : Stamp c.s p N L).rename e = .one by simp [Stamp.rename,Stamp.one]]

lemma output_union {s} (h : K.Good) (j : J.Good) (hd : Disjoint K.osc.dom J.osc.dom) :
    output c (K.union J) (t+s) = output c K t * output c J s := by
  unfold output
  rw [bill_union_one h j hd Stamp.legal_one,Probe.mul_shift,Probe.shift_mul,
    Probe.shift_shift,EReal.coe_add]

omit [Helpers] in
lemma Abode.pull (h : Abode c x d K t) (g : M → L) :
    Abode c (x.pull g) d (K.pull g) t where
  good := h.good.pull _
  printed := h.printed.pull _
  upper := by
    rw [output_pull h.good,State.val_pull,← Probe.pull_shift]
    exact Probe.pull_mono _ h.upper
  lower := by
    rw [output_pull h.good,State.val_pull,← Probe.pull_shift]
    exact Probe.pull_mono _ h.lower
  through := by simpa using h.through.pull g

lemma Abode.vert (h : Abode c x d K t) (e : ℝ) :
    Abode c (c.D.vertState e x) d (K.shift e) t where
  good := h.good.shift _
  printed := h.printed.shift _
  upper := by
    rw [output_vert h.good,Scene.vertState_val,← Scene.vert_shift]
    exact Scene.vert_mono _ _ h.upper
  lower := by
    rw [output_vert h.good,Scene.vertState_val,← Scene.vert_shift]
    exact Scene.vert_mono _ _ h.lower
  through := by simpa using h.through.vert e

lemma Abode.rename (h : Abode c x d K t) (e : Equiv.Perm Var) :
    Abode c x d (K.rename e) t where
  good := h.good.rename _
  printed := h.printed.rename h.good _
  upper := by rw [output_rename h.good]; exact h.upper
  lower := by rw [output_rename h.good]; exact h.lower
  through := h.through.rename _

lemma Abode.union {s} (h : Abode c x d K t) (j : Abode c y d' J s)
    (hd : Disjoint K.osc.dom J.osc.dom) :
    Abode c (x ⊔ y) (d+d') (K.union J) (t+s) := by
  have hc := (Kit.empty_apart.mpr hd).compat Kit.empty_sub Kit.empty_sub
  refine ⟨h.good.union j.good hc,h.printed.union j.printed hc h.good j.good,?_,?_,?_⟩
  · rw [output_union h.good j.good hd,State.val_sup,EReal.coe_add,← Probe.shift_shift,
      ← Probe.shift_mul,← Probe.mul_shift]
    exact mul_le_mul' h.upper j.upper
  · rw [output_union h.good j.good hd,State.val_sup,EReal.coe_add,← Probe.shift_shift,
      ← Probe.shift_mul,← Probe.mul_shift]
    exact mul_le_mul' h.lower j.lower
  · rw [State.val_sup]
    exact (h.through.extend Kit.sub_union_left).mul (j.through.extend hc.sub_union_right)

omit [Helpers] in
lemma Resident.pull (h : Resident c x) (f : M → L) :
    Resident c (x.pull f) := by
  intro ε he
  obtain ⟨_,_,ha⟩ := h ε he
  exact ⟨_,_,ha.pull f⟩

lemma Resident.vert (h : Resident c x) (e : ℝ) :
    Resident c (c.D.vertState e x) := by
  intro ε he
  obtain ⟨_,_,ha⟩ := h ε he
  exact ⟨_,_,ha.vert e⟩

lemma Resident.sup (h : Resident c x) (k : Resident c y) :
    Resident c (x ⊔ y) := by
  intro ε he
  obtain ⟨K,_,hx⟩ := h _ (half_pos he)
  obtain ⟨J,_,hy⟩ := k _ (half_pos he)
  obtain ⟨e,_,ha⟩ := Kit.empty.exists_apart K J
  rw [← add_halves ε]
  exact ⟨_,_,(hx.rename e).union hy (Kit.empty_apart.mp ha)⟩

omit [Process] [Helpers] in
lemma resident_of_exact (hg : K.Good) (hp : Printed c K)
    (he : bill c K .one = x.val) (ht : Through c 1 K x.val 0) :
    Resident c x := by
  intro ε he'
  have : x.val ≤ x.val.shift ε := by
    nth_rw 1 [← Probe.shift_zero x.val]
    exact Probe.shift_mono le_rfl (by exact_mod_cast he'.le)
  exact ⟨K,0,hg,hp,by simpa [output,he], by simpa [output,he], ht.mono le_rfl he'.le⟩

lemma resident_bot : Resident c (⊥ : State c.D.data L) :=
  resident_of_exact Kit.good_empty printed_empty bill_empty_one through_one

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
