module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs

/-!
# Penalty syntax and loss inequalities
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pens

open OAI.NumberTheory.HeckeWeil.AR

variable {ι κ L M N : Type*}

section Projections
variable (p : Pens ι L) (q : Pens κ L) (w : ℝ) (x : L) (f : L → M)

@[simp] theorem w_single : (single w x).w = (fun _ ↦ w) := rfl
@[simp] theorem tgt_single : (single w x).tgt = (fun _ ↦ x) := rfl

@[simp] theorem w_map : (p.map f).w = p.w := rfl
@[simp] theorem tgt_map : (p.map f).tgt = (fun i ↦ f (p.tgt i)) := rfl

@[simp] theorem w_scale : (p.scale w).w = (fun i ↦ w * p.w i) := rfl
@[simp] theorem tgt_scale : (p.scale w).tgt = p.tgt := rfl

@[simp] theorem w_append : (p.append q).w = Sum.elim p.w q.w := rfl
@[simp] theorem tgt_append : (p.append q).tgt = Sum.elim p.tgt q.tgt := rfl

@[simp] theorem w_push : (p.push w x).w = Sum.elim p.w (fun _ ↦ w) := rfl
@[simp] theorem tgt_push : (p.push w x).tgt = Sum.elim p.tgt (fun _ ↦ x) := rfl

@[simp] theorem w_reindex (r : κ → ι) : (p.reindex r).w = (fun i ↦ p.w (r i)) := rfl
@[simp] theorem tgt_reindex (r : κ → ι) : (p.reindex r).tgt = (fun i ↦ p.tgt (r i)) := rfl

end Projections

section Algebra
variable (p : Pens ι L) (q : Pens κ L) (w c : ℝ) (x : L) (f : L → M)

theorem eq_empty (p : Pens Empty L) : p = empty := by ext i <;> cases i

@[simp] theorem map_empty : map (ι := Empty) empty f = empty := eq_empty _
@[simp] theorem map_single : (single w x).map f = single w (f x) := rfl
@[simp] theorem map_append :
    (p.append q).map f = (p.map f).append (q.map f) := by
  ext i <;> cases i <;> rfl
@[simp] theorem map_push :
    (p.push w x).map f = (p.map f).push w (f x) := map_append ..

theorem map_map (g : M → N) :
    (p.map f).map g = p.map (fun i ↦ g (f i)) := rfl
@[simp] theorem map_id : p.map (fun x ↦ x) = p := rfl

@[simp] theorem scale_empty : scale (L := L) empty c = empty := eq_empty _
@[simp] theorem scale_single : (single w x).scale c = single (c * w) x := rfl
@[simp] theorem scale_append :
    (p.append q).scale c = (p.scale c).append (q.scale c) := by
  ext i <;> cases i <;> rfl
@[simp] theorem scale_push :
    (p.push w x).scale c = (p.scale c).push (c * w) x := scale_append ..

theorem scale_map : (p.map f).scale c = (p.scale c).map f := rfl
theorem scale_scale : (p.scale w).scale c = p.scale (c * w) := by ext <;> simp [mul_assoc]
@[simp] theorem scale_one : p.scale 1 = p := by ext <;> simp

@[simp] theorem empty_nonneg : (empty (L := L)).Nonneg := fun i ↦ i.elim
@[simp] theorem single_nonneg : (single w x).Nonneg ↔ 0 ≤ w := by simp [Nonneg]
@[simp] theorem map_nonneg : (p.map f).Nonneg ↔ p.Nonneg := .rfl
@[simp] theorem append_nonneg : (p.append q).Nonneg ↔ p.Nonneg ∧ q.Nonneg := by
  simp [Nonneg, Sum.forall]
@[simp] theorem push_nonneg : (p.push w x).Nonneg ↔ p.Nonneg ∧ 0 ≤ w := by simp [push]

variable {p q w c x f}

theorem Nonneg.map (hp : p.Nonneg) (f : L → M) : (p.map f).Nonneg := hp
theorem Nonneg.scale (hp : p.Nonneg) (hc : 0 ≤ c) : (p.scale c).Nonneg :=
  fun i ↦ mul_nonneg hc (hp i)
theorem Nonneg.append (hp : p.Nonneg) (hq : q.Nonneg) : (p.append q).Nonneg :=
  (append_nonneg ..).mpr ⟨hp, hq⟩
theorem Nonneg.push (hp : p.Nonneg) (hw : 0 ≤ w) (x : L) : (p.push w x).Nonneg :=
  (push_nonneg ..).mpr ⟨hp, hw⟩
theorem Nonneg.reindex (hp : p.Nonneg) (r : κ → ι) : (p.reindex r).Nonneg := fun i ↦ hp (r i)

end Algebra

section Sum
variable [Fintype ι] [Fintype κ]
  (p : Pens ι L) (q : Pens κ L) (w : ℝ) (x : L)

@[simp] theorem mass_empty : (empty (L := L)).mass = 0 := by simp [mass]
@[simp] theorem mass_single : (single w x).mass = w := by simp [mass]
@[simp] theorem mass_map (f : L → M) : (p.map f).mass = p.mass := rfl
@[simp] theorem mass_scale : (p.scale w).mass = w * p.mass := by simp [mass, Finset.mul_sum]
@[simp] theorem mass_append : (p.append q).mass = p.mass + q.mass := by
  simp [mass, Fintype.sum_sum_type]
@[simp] theorem mass_push : (p.push w x).mass = p.mass + w := by simp [push]
@[simp] theorem mass_reindex_equiv (e : κ ≃ ι) : (p.reindex e).mass = p.mass := e.sum_comp _

variable [ValLat L]

theorem loss_eq : p.loss x = ∑ i, p.w i * gap x (p.tgt i) := rfl

@[simp] theorem loss_empty : empty.loss x = 0 := by simp [loss_eq]
@[simp] theorem loss_single (y : L) : (single w y).loss x = w * gap x y := by simp [loss_eq]
@[simp] theorem loss_scale : (p.scale w).loss x = w * p.loss x := by
  simp [loss_eq, Finset.mul_sum, mul_assoc]
@[simp] theorem loss_append : (p.append q).loss x = p.loss x + q.loss x := by
  simp [loss_eq, Fintype.sum_sum_type]
@[simp] theorem loss_push (y : L) : (p.push w y).loss x = p.loss x + w * gap x y := by
  simp [push]
@[simp] theorem loss_reindex_equiv (e : κ ≃ ι) : (p.reindex e).loss x = p.loss x :=
  e.sum_comp (fun i ↦ p.w i * gap x (p.tgt i))

theorem loss_zero {x : L} (h : ∀ i, x ≤ p.tgt i) : p.loss x = 0 := by
  simp [loss_eq, gap_of_le (h _)]

@[simp] theorem loss_bot [OrderBot L] : p.loss ⊥ = 0 := p.loss_zero fun _ ↦ bot_le

end Sum

section Nonneg
variable [Fintype ι] {p q : Pens ι L}

theorem Nonneg.mass_nonneg (hp : p.Nonneg) : 0 ≤ p.mass :=
  Finset.sum_nonneg fun i _ ↦ hp i

variable [ValLat L]

theorem Nonneg.loss_nonneg (hp : p.Nonneg) (x : L) : 0 ≤ p.loss x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (gap_nonneg x (p.tgt i))

theorem Nonneg.loss_mono (hp : p.Nonneg) : Monotone p.loss :=
  fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (gap_mono_left h (p.tgt i)) (hp i)

theorem Nonneg.loss_sub_le (hp : p.Nonneg) (x y : L) :
    p.loss x - p.loss y ≤ p.mass * gap x y := by
  rw [loss_eq, loss_eq, mass, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (gap_triangle ..)) (hp i)

theorem Nonneg.loss_submod (hp : p.Nonneg) (x y : L) :
    p.loss (x ⊓ y) + p.loss (x ⊔ y) ≤ p.loss x + p.loss y := by
  simp only [loss_eq, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (by simpa using gap_sort x y (p.tgt i) (p.tgt i)) (hp i)

theorem Nonneg.loss_change (hp : p.Nonneg) (hw : p.w = q.w) (x : L) :
    p.loss x - q.loss x ≤ ∑ i, p.w i * gap (q.tgt i) (p.tgt i) := by
  rw [loss_eq, loss_eq, ← Finset.sum_sub_distrib, ← hw]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr (gap_triangle ..)) (hp i)

theorem Nonneg.loss_ge (hp : p.Nonneg) (hw : p.w = q.w) (ht : p.tgt ≤ q.tgt) (x : L) :
    q.loss x ≤ p.loss x := by
  rw [loss_eq, loss_eq, ← hw]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (gap_anti_right x (ht i)) (hp i)

theorem loss_sort {w : ι → ℝ} (hw : 0 ≤ w) (a b : ι → L) (x y : L) :
    loss ⟨w, a ⊓ b⟩ (x ⊓ y) + loss ⟨w, a ⊔ b⟩ (x ⊔ y) ≤
      loss ⟨w, a⟩ x + loss ⟨w, b⟩ y := by
  simp only [loss_eq, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (gap_sort x y (a i) (b i)) (hw i)

end Nonneg

section Perturb
variable [ValLat L] [Fintype ι]

private lemma abs_gap_sub (x a b : L) : |gap x a - gap x b| ≤ d1 a b := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [d1_comm]
    exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_d1 ..)
  · exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_d1 ..)

theorem abs_loss_le (p : Pens ι L) (x : L) {R : ℝ} (h : ∀ a, gap x a ≤ R) :
    |p.loss x| ≤ (∑ i, |p.w i|) * R := by
  rw [loss_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (gap_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem abs_loss_sub_le (p q : Pens ι L) (x : L) {R : ℝ} (h : ∀ a, gap x a ≤ R) :
    |p.loss x - q.loss x| ≤
      ∑ i, (|p.w i| * d1 (p.tgt i) (q.tgt i) + |p.w i - q.w i| * R) := by
  rw [loss_eq, loss_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  apply (abs_sub_le _ (p.w i * gap x (q.tgt i)) _).trans
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (gap_nonneg ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_gap_sub ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))

end Perturb

section Interval
variable [ValLat L] [Fintype ι]

lemma loss_map_inf (p : Pens ι L) {x b : L} (h : x ≤ b) :
    (p.map (· ⊓ b)).loss x = p.loss x := by
  simp [loss, ← inf_assoc, inf_eq_left.mpr ((inf_le_left (b := _)).trans h)]

lemma loss_map_sup (p : Pens ι L) {a x : L} (h : a ≤ x) :
    (p.map (· ⊔ a)).loss x = p.loss x - p.loss a := by
  simp only [loss_eq, w_map, tgt_map, ← Finset.sum_sub_distrib, ← mul_sub, gap_eq_sup]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sup_comm (p.tgt i) a, ← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]

lemma loss_map_clamp (p : Pens ι L) {a x b : L} (ha : a ≤ x) (hb : x ≤ b) :
    (p.map (fun y ↦ (y ⊔ a) ⊓ b)).loss x = p.loss x - p.loss a :=
  ((p.map (· ⊔ a)).loss_map_inf hb).trans (p.loss_map_sup ha)

end Interval

section Topology
open Filter
open scoped Topology
variable [TopologicalSpace L] {α : Type*} {p : α → Pens ι L}

lemma tendsto_iff {l : Filter α} {q : Pens ι L} :
    Tendsto p l (𝓝 q) ↔
      Tendsto (fun x ↦ (p x).w) l (𝓝 q.w) ∧ Tendsto (fun x ↦ (p x).tgt) l (𝓝 q.tgt) := by
  have h : Topology.IsInducing (fun p : Pens ι L ↦ (p.w, p.tgt)) := ⟨rfl⟩
  rw [h.tendsto_nhds_iff]
  exact Prod.tendsto_iff ..

variable [TopologicalSpace α]

lemma continuous_iff :
    Continuous p ↔ Continuous (fun x ↦ (p x).w) ∧ Continuous (fun x ↦ (p x).tgt) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff, forall_and]

@[fun_prop] lemma continuous_w : Continuous (fun p : Pens ι L ↦ p.w) :=
  (continuous_iff.mp continuous_id).1

@[fun_prop] lemma continuous_tgt : Continuous (fun p : Pens ι L ↦ p.tgt) :=
  (continuous_iff.mp continuous_id).2

@[fun_prop] lemma continuous_mk {f : α → ι → ℝ} {g : α → ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ mk (f x) (g x)) :=
  continuous_iff.mpr ⟨hf, hg⟩

@[fun_prop] lemma continuous_single {f : α → ℝ} {g : α → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ single (f x) (g x)) := continuous_mk
      (continuous_pi (fun _ ↦ hf)) (continuous_pi (fun _ ↦ hg))

@[fun_prop] lemma continuous_scale {f : α → ℝ}
    (hp : Continuous p) (hf : Continuous f) :
    Continuous (fun x ↦ (p x).scale (f x)) :=
  continuous_mk (continuous_pi fun i ↦
    hf.mul ((continuous_apply i).comp (continuous_w.comp hp))) (continuous_tgt.comp hp)

@[fun_prop] lemma continuous_append {q : α → Pens κ L}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun x ↦ (p x).append (q x)) := by
  apply continuous_mk <;> apply continuous_pi
  · rintro (i|i)
    · exact (continuous_apply i).comp (continuous_w.comp hp)
    · exact (continuous_apply i).comp (continuous_w.comp hq)
  · rintro (i|i)
    · exact (continuous_apply i).comp (continuous_tgt.comp hp)
    · exact (continuous_apply i).comp (continuous_tgt.comp hq)

@[fun_prop] lemma continuous_push {f : α → ℝ} {g : α → L}
    (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (p x).push (f x) (g x)) :=
  continuous_append hp (continuous_single hf hg)

lemma continuous_map [TopologicalSpace M] {f : α → L → M}
    (hp : Continuous p) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ (p x).map (f x)) :=
  continuous_mk (continuous_w.comp hp) (continuous_pi fun i ↦
    hf.comp (continuous_id.prodMk ((continuous_apply i).comp (continuous_tgt.comp hp))))

@[fun_prop] lemma continuous_mass [Fintype ι] (hp : Continuous p) :
    Continuous (fun x ↦ (p x).mass) :=
  continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).comp (continuous_w.comp hp))

@[fun_prop] lemma continuous_loss [Fintype ι] [ValLat L]
    [ContinuousInf L] [ContinuousLen L] {x : α → L}
    (hp : Continuous p) (hx : Continuous x) :
    Continuous (fun i ↦ (p i).loss (x i)) :=
  continuous_finsetSum _ (fun i _ ↦
    ((continuous_apply i).comp (continuous_w.comp hp)).mul
      (hx.gap ((continuous_apply i).comp (continuous_tgt.comp hp))))

end Topology
end OAI.NumberTheory.BSD.RADCOM.Pens
