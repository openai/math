module

public import OAI.NumberTheory.Langlands.BlochKato.Script.Product

public import OAI.NumberTheory.Langlands.BlochKato.Peak
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Copies

/-!
# Script products and repetitions

Validity, readings, presentation results for transport, external
product and repeated registers. Note that the product of *arbitrary*
scripts need not be valid, because relative proportions of temperatures
on overlapping depth slots need not take finitely many values.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Script

open Lab Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {A A' A'' : Lab finiteKit} {ι : Type} [Fintype ι]

section
variable {D : DivSys}

variable (s : Script D A) (t : Script D A') (f : A' → A)

@[simp] lemma pull_zero : pull f (0 : Script D A) = 0 := rfl
lemma pull_pull (g : A'' → A') : pull g (pull f s) = pull (f ∘ g) s := rfl

lemma pull_single (d : D) (u : Tone A) :
    pull f (single d u) = single d (Tone.pull f u) := rfl

lemma pull_chart (d : ι → D) (u : ι → Tone A) :
    pull f (chart d u) = chart d (fun j => Tone.pull f (u j)) := by
  funext a b; simp [chart, single, pull, Tone.pull]

@[simp] lemma product_zero_zero :
    product (0 : Script D A) (0 : Script D A') = 0 := by
  funext a b; simp [product]

lemma see_pull (v) : (pull f s).see v = Tone.pull f (s.see v) := rfl

lemma see_product (v) :
    (s.product t).see v = (s.see v).product (t.see v) := by
  funext a b
  simp only [see, product, Tone.product]
  split_ifs <;> simp

/-- Repeat on all copies of a register. -/
def copies : (n : ℕ) → Script D A → Script D (rep n A)
  | 0, u => u
  | n+1, u => product (copies n u) (copies n u)

@[simp] lemma copies_zero (n) : copies n (0 : Script D A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact Eq.trans (congrArg₂ product ih ih) product_zero_zero

lemma see_copies (n) (v) :
    (copies n s).see v = Tone.copies n (s.see v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (see_product _ _ v).trans (congrArg₂ Tone.product ih ih)

end

section
variable (s : Script B.D A) (t : Script B.D A') (f : A' → A)

@[simp] lemma rel_pull (z) : (pull f s).rel z = Tone.pull f (s.rel z) := rfl

@[simp] lemma axis_pull (i p z) : (pull f s).axis i p z = Tone.pull f (s.axis i p z) := rfl

@[simp] lemma rel_product (z) : (s.product t).rel z = (s.rel z).product (t.rel z) :=
  see_product s t (B.readRel z)

@[simp] lemma axis_product (i p z) :
    (s.product t).axis i p z = (s.axis i p z).product (t.axis i p z) :=
  see_product s t (B.readAxis i p z)

@[simp] lemma rel_copies (n) (z) : (copies n s).rel z = Tone.copies n (s.rel z) :=
  see_copies s n (B.readRel z)

@[simp] lemma axis_copies (n) (i p z) :
    (copies n s).axis i p z = Tone.copies n (s.axis i p z) :=
  see_copies s n (B.readAxis i p z)

lemma relOnly_pull : (pull f s).relOnly = pull f s.relOnly := rfl

lemma axisOnly_pull (i) : (pull f s).axisOnly i = pull f (s.axisOnly i) := rfl

lemma relOnly_product : (s.product t).relOnly = s.relOnly.product t.relOnly := by
  funext a b
  simp only [product, relOnly]
  split_ifs <;> simp

lemma axisOnly_product (i) :
    (s.product t).axisOnly i = (s.axisOnly i).product (t.axisOnly i) := by
  funext a b
  simp only [product, axisOnly]
  split_ifs <;> simp

lemma relOnly_copies (n) : (copies n s).relOnly = copies n s.relOnly := by
  induction n with
  | zero => rfl
  | succ n ih => exact (relOnly_product _ _).trans (congrArg₂ product ih ih)

lemma axisOnly_copies (n i) : (copies n s).axisOnly i = copies n (s.axisOnly i) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (axisOnly_product _ _ i).trans (congrArg₂ product ih ih)
end

section
variable {d : ι → B.D} {u : ι → Tone A} {v : ι → Tone A'}

omit [Fintype ι] in
lemma Good.product (hu : Good d u) (hv : Good d v) :
    Good d (fun j => (u j).product (v j)) :=
  ⟨hu.slot, hu.sep, fun j => (hu.tone j).product (hv.tone j)⟩

lemma product_chart (hu : Good d u) (hv : Good d v) :
    (chart d u).product (chart d v) = chart d (fun j => (u j).product (v j)) := by
  apply eq_see
  intro r
  rw [see_product]
  by_cases hz : ∀ j, r (d j) = 0
  · simp [see_chart, hz, Tone.product_zero_zero]
  obtain ⟨j,hj⟩ := not_forall.mp hz
  rw [hu.see_eq _ hj, hv.see_eq _ hj, (hu.product hv).see_eq _ hj]
  exact Tone.product_smul _ _ (r.nonneg (hu.nonneg j))

omit [Fintype ι] in
lemma Good.copies (hu : Good d u) (n) : Good d (fun j => (u j).copies n) :=
  ⟨hu.slot, hu.sep, fun j => (hu.tone j).copies n⟩

lemma copies_chart (hu : Good d u) (n) :
    (chart d u).copies n = chart d (fun j => (u j).copies n) := by
  apply eq_see
  intro r
  rw [see_copies]
  by_cases hz : ∀ j, r (d j) = 0
  · simp [see_chart, hz]
  obtain ⟨j,hj⟩ := not_forall.mp hz
  rw [hu.see_eq _ hj, (hu.copies n).see_eq _ hj]
  exact Tone.copies_smul _ (r.nonneg (hu.nonneg j)) _

end

namespace Chart

variable (C : Chart B A)

@[instance_reducible] def pull (f : A' → A) : Chart B A' where
  ι := C.ι
  d := C.d
  t j := Tone.pull f (C.t j)

@[instance_reducible] def padRight (A' : Lab finiteKit) : Chart B (A.prod A') where
  ι := C.ι
  d := C.d
  t j := (C.t j).product 0

@[instance_reducible] def padLeft (A' : Lab finiteKit) : Chart B (A'.prod A) where
  ι := C.ι
  d := C.d
  t j := Tone.product 0 (C.t j)

@[instance_reducible] def copies (n) : Chart B (rep n A) where
  ι := C.ι
  d := C.d
  t j := (C.t j).copies n

@[simp] lemma script_pull (f : A' → A) :
    (C.pull f).script = C.script.pull f := (pull_chart f C.d C.t).symm

variable {C} {s : Script B.D A}

lemma Good.pull (hc : C.Good) (e : Gate A' A) : (C.pull e).Good :=
  ⟨hc.slot,hc.sep,fun j => (hc.tone j).pull e⟩

lemma Presents.pull (hc : C.Presents s) (e : Gate A' A) :
    (C.pull e).Presents (s.pull e) := ⟨hc.1.pull e, by rw [script_pull,hc.2]⟩

lemma Good.padRight (hc : C.Good) (A' : Lab finiteKit) : (C.padRight A').Good :=
  ⟨hc.slot,hc.sep,fun j => (hc.tone j).product Tone.good_zero⟩

lemma Good.padLeft (hc : C.Good) (A' : Lab finiteKit) : (C.padLeft A').Good :=
  ⟨hc.slot,hc.sep,fun j => Tone.good_zero.product (hc.tone j)⟩

private lemma empty_chart (d : ι → B.D) : chart d (fun _ => (0 : Tone A)) = 0 := by
  funext a b; simp [chart, single]

lemma Presents.padRight (hc : C.Presents s) (A' : Lab finiteKit) :
    (C.padRight A').Presents (s.product 0) := by
  refine ⟨hc.1.padRight _, ?_⟩
  rw [← hc.2, ← empty_chart C.d]
  exact (product_chart hc.1 ⟨hc.1.slot,hc.1.sep,fun _ => Tone.good_zero⟩).symm

lemma Presents.padLeft (hc : C.Presents s) (A' : Lab finiteKit) :
    (C.padLeft A').Presents (product 0 s) := by
  refine ⟨hc.1.padLeft _, ?_⟩
  rw [← hc.2, ← empty_chart C.d]
  exact (product_chart ⟨hc.1.slot,hc.1.sep,fun _ => Tone.good_zero⟩ hc.1).symm

lemma Good.copies (hc : C.Good) (n) : (C.copies n).Good :=
  Script.Good.copies hc n

lemma Presents.copies (hc : C.Presents s) (n) :
    (C.copies n).Presents (s.copies n) :=
  ⟨hc.1.copies n, by rw [← hc.2]; exact (copies_chart hc.1 n).symm⟩

lemma Good.see_eq_zero (hc : C.Good) (v : LHom B.D ℝ) (h : v C.total = 0) :
    C.script.see v = 0 := by
  have hd j : v (C.d j) = 0 :=
    le_antisymm ((v.monotone (hc.le_total j)).trans_eq h) (v.nonneg (hc.nonneg j))
  simp [script, see_chart, hd]

variable {D : Chart B A'} {t : Script B.D A'}

lemma Good.or_see (hc : C.Good) (hd : D.Good) (h : C.total ⊓ D.total = 0) (v) :
    C.script.see v = 0 ∨ D.script.see v = 0 := by
  have e : v (C.total ⊓ D.total) = 0 := by rw [h, map_zero]
  rw [map_inf] at e
  rcases min_choice (v C.total) (v D.total) with a|b
  · exact .inl (hc.see_eq_zero v (a.symm.trans e))
  · exact .inr (hd.see_eq_zero v (b.symm.trans e))

lemma Presents.apart (hc : C.Presents s) (hd : D.Presents t)
    (h : C.total ⊓ D.total = 0) : s.Apart t := by
  rw [← hc.2, ← hd.2]
  exact apart_of_read (fun z => hc.1.or_see hd.1 h (B.readRel z))
    (fun i p z => hc.1.or_see hd.1 h (B.readAxis i p z))

end Chart

variable {s : Script B.D A} {t : Script B.D A'}

lemma Apart.product (h : s.Apart t) : s.product t = s.product 0 + product 0 t := by
  apply eq_see
  intro v
  rw [see_add, see_product, see_product, see_product, see_zero, see_zero]
  rcases h.or_see v with a|b
  · rw [a, Tone.product_zero_zero, zero_add]
  · rw [b, Tone.product_zero_zero, add_zero]

lemma Chart.Presents.product {C : Chart B A} {D : Chart B A'}
    (hc : C.Presents s) (hd : D.Presents t) (h : C.total ⊓ D.total = 0) :
    ((C.padRight A').plus (D.padLeft A)).Presents (s.product t) := by
  rw [(hc.apart hd h).product]
  exact (hc.padRight _).plus (hd.padLeft _) h

lemma Valid.pull (hs : s.Valid) (e : Gate A' A) : (s.pull e).Valid := by
  obtain ⟨_,h⟩ := hs.exists_chart
  exact (h.pull e).valid

lemma Valid.product_zero (hs : s.Valid) (A' : Lab finiteKit) :
    (s.product (0 : Script B.D A')).Valid := by
  obtain ⟨_,h⟩ := hs.exists_chart
  exact (h.padRight A').valid

lemma Valid.zero_product (hs : s.Valid) (A' : Lab finiteKit) :
    (product (0 : Script B.D A') s).Valid := by
  obtain ⟨_,h⟩ := hs.exists_chart
  exact (h.padLeft A').valid

lemma Valid.product (hs : s.Valid) (ht : t.Valid) (h : s.Apart t) : (s.product t).Valid := by
  obtain ⟨_,hc,ce⟩ := hs.peak_chart
  obtain ⟨_,hd,de⟩ := ht.peak_chart
  exact (hc.product hd (by rw [ce,de]; exact h)).valid

lemma Valid.copies (hs : s.Valid) (n) : (s.copies n).Valid := by
  obtain ⟨_,h⟩ := hs.exists_chart
  exact (h.copies n).valid

end OAI.NumberTheory.Langlands.BlochKato.Script
