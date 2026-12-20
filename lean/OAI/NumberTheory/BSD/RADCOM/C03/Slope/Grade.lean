module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Telesc

/-!
# Weighted products and grading of degrees

The degree on a graded lattice is a sum of interval degrees. These
definitions work also for vector-valued degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Set OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

section Product
variable {ι : Type*} [Fintype ι] {L : ι → Type*} {V : Type*}
    (w : ι → {r : ℝ // 0 < r})

section
variable [AddCommMonoid V] [SMul ℝ V]

def wprod (d : ∀ i, Deg (L i) V) : Deg (WProd L w) V where
  Reg x := ∀ i, (d i).Reg (x i)
  deg x := ∑ i, (w i).val • (d i).deg (x i)

@[simp] lemma reg_wprod (d : ∀ i, Deg (L i) V) (x : WProd L w) :
    (wprod w d).Reg x ↔ ∀ i, (d i).Reg (x i) := Iff.rfl

lemma deg_wprod (d : ∀ i, Deg (L i) V) (x : WProd L w) :
    (wprod w d).deg x = ∑ i, (w i).val • (d i).deg (x i) := rfl

lemma wprod_eq_sum (d : ∀ i, Deg (L i) V) :
    wprod w d = ∑ i, (w i).val • (d i).comap (fun x => x i) := by
  ext
  · simp
  · simp [deg_wprod]

lemma Same.wprod {d e : ∀ i, Deg (L i) V} (h : ∀ i, (d i).Same (e i)) :
    (wprod w d).Same (wprod w e) where
  iff x := forall_congr' fun i => (h i).iff (x i)
  eq hx := by
    rw [deg_wprod, deg_wprod]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).eq (hx i)]

end

variable [∀ i, RankLat (L i)]

lemma law_wprod [AddCommMonoid V] [Preorder V] [IsOrderedAddMonoid V]
    [Module ℝ V] [PosSMulMono ℝ V]
    {d : ∀ i, Deg (L i) V} (h : ∀ i, (d i).Law) :
    (wprod w d).Law := by
  rw [wprod_eq_sum]
  exact Law.sum fun i _ =>
    ((h i).comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl)).smul (w i).property.le

lemma good_wprod {d : ∀ i, Deg (L i) ℝ} (h : ∀ i, (d i).Good) :
    (wprod w d).Good := by
  rw [wprod_eq_sum]
  exact Good.sum fun i _ =>
    ((h i).comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (WProd.uniformContinuous_apply i).continuous).smul (w i).property

lemma full_wprod {d : ∀ i, Deg (L i) ℝ} (h : ∀ i, (d i).Full) :
    (wprod w d).Full :=
  (good_wprod w (fun i => (h i).toGood)).full fun i => (h i).top

lemma score_wprod (d : ∀ i, Deg (L i) ℝ) (t : ℝ) (x) :
    (wprod w d).score t x = ∑ i, (w i).val * (d i).score t (x i) := by
  unfold score
  rw [deg_wprod, WProd.len_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring

end Product

variable {L : Type*} [RankLat L] {V : Type*}

structure ChainReg (d : Deg L V) (c : FChain L) : Prop where
  lo (i) : d.Reg (c.lo i)
  hi (i) : d.Reg (c.hi i)

section
variable [AddCommGroup V] [Module ℝ V] (d : Deg L V) (c : FChain L)

def grade : Deg c.Gr V :=
  wprod _ (fun i => d.interval (c.lo i) (c.hi i))

@[simp] lemma reg_grade (x : c.Gr) :
    (d.grade c).Reg x ↔ ∀ i, d.Reg (x i) := Iff.rfl

lemma deg_grade (x : c.Gr) :
    (d.grade c).deg x = ∑ i, (d.deg (x i) - d.deg (c.lo i)) := by
  simp [grade, deg_wprod]

variable {d c}
lemma Same.grade {e : Deg L V} (h : d.Same e) (r : d.ChainReg c) :
    (d.grade c).Same (e.grade c) :=
  Same.wprod _ fun i => h.interval (r.lo i) _

variable [Preorder V] [IsOrderedAddMonoid V]

lemma Law.grade [PosSMulMono ℝ V] (h : d.Law) (r : d.ChainReg c) :
    (d.grade c).Law :=
  law_wprod _ fun i => h.interval (r.lo i)

variable {x : L}

omit [IsOrderedAddMonoid V] in
lemma Law.grade_reg (h : d.Law) (r : d.ChainReg c) (hx : d.Reg x) :
    (d.grade c).Reg (c.grade x) :=
  fun i => h.sup (r.lo i) (h.inf (r.hi i) hx)

omit [Module ℝ V] in
lemma Law.grade_gain (h : d.Law) (r : d.ChainReg c) (hx : d.Reg x) (i : c.ι) :
    d.deg (c.hi i ⊓ x) - d.deg (c.lo i ⊓ x) ≤
      d.deg (c.grade x i) - d.deg (c.lo i) := by
  have := h.supermod (r.lo i) (h.inf (r.hi i) hx)
  rw [← inf_assoc, inf_of_le_left (c.le i)] at this
  rw [le_sub_iff_add_le', ← add_sub_assoc, sub_le_iff_le_add']
  exact this

lemma Law.le_grade (h : d.Law) (r : d.ChainReg c) (hx : d.Reg x) :
    d.deg x ≤ (d.grade c).deg (c.grade x) := by
  have ht := c.telesc_add (fun U => d.deg (U ⊓ x))
  rw [top_inf_eq, bot_inf_eq, h.deg_bot, sub_zero] at ht
  rw [← ht, deg_grade]
  exact Finset.sum_le_sum fun i _ => h.grade_gain r hx i

variable {b : FChain L}

omit [IsOrderedAddMonoid V] in
lemma Law.tr_reg (h : d.Law) (f : b.Refine c) (r : d.ChainReg c)
    {U : b.Gr} (hU : (d.grade b).Reg U) :
    (d.grade c).Reg (f.tr U) :=
  fun i => h.sup (r.lo i) (h.inf (r.hi i) (hU (f.parent i)))

omit [Module ℝ V] [Preorder V] [IsOrderedAddMonoid V] in
private lemma tr_sum (f : b.Refine c) (U : b.Gr) :
    ∑ i : c.ι, (d.deg (c.hi i ⊓ U (f.parent i)) - d.deg (c.lo i ⊓ U (f.parent i))) =
      ∑ j : b.ι, (d.deg (U j) - d.deg (b.lo j)) := by
  rw [← Finset.sum_fiberwise _ f.parent]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht := f.telesc_add j (fun X => d.deg (X ⊓ U j))
  rw [inf_of_le_right (U j).property.2, inf_of_le_left (U j).property.1] at ht
  rw [← ht]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

lemma Law.le_tr (h : d.Law) (f : b.Refine c) (r : d.ChainReg c)
    {U : b.Gr} (hU : (d.grade b).Reg U) :
    (d.grade b).deg U ≤ (d.grade c).deg (f.tr U) := by
  rw [deg_grade, deg_grade, ← tr_sum f U]
  exact Finset.sum_le_sum fun i _ => h.grade_gain r (hU (f.parent i)) i

section Comparable
omit [Preorder V] [IsOrderedAddMonoid V]

omit [Module ℝ V] in
lemma grade_gain_eq (i : c.ι) (a : c.lo i ≤ x ∨ x ≤ c.lo i) :
    d.deg (c.grade x i) - d.deg (c.lo i) =
      d.deg (c.hi i ⊓ x) - d.deg (c.lo i ⊓ x) := by
  change d.deg (c.lo i ⊔ c.hi i ⊓ x) - _ = _
  rcases a with lo | lo
  · rw [inf_of_le_left lo, sup_of_le_right (le_inf (c.le i) lo)]
  · rw [inf_of_le_right lo, inf_of_le_right (lo.trans (c.le i)), sup_of_le_left lo,
      sub_self, sub_self]

lemma grade_eq (hb : d.deg ⊥ = 0) (a : ∀ i, c.lo i ≤ x ∨ x ≤ c.lo i) :
    (d.grade c).deg (c.grade x) = d.deg x := by
  have ht := c.telesc_add (fun U => d.deg (U ⊓ x))
  rw [top_inf_eq, bot_inf_eq, hb, sub_zero] at ht
  rw [deg_grade, ← ht]
  exact Finset.sum_congr rfl fun i _ => grade_gain_eq i (a i)

lemma tr_eq (f : b.Refine c) (U : b.Gr)
    (a : ∀ i, c.lo i ≤ U (f.parent i) ∨ (U (f.parent i) : L) ≤ c.lo i) :
    (d.grade c).deg (f.tr U) = (d.grade b).deg U := by
  rw [deg_grade, deg_grade, ← tr_sum f U]
  exact Finset.sum_congr rfl fun i _ => grade_gain_eq i (a i)

end Comparable
end

section Scalar

variable {d : Deg L ℝ} {c : FChain L}

lemma Good.grade (h : d.Good) (r : d.ChainReg c) : (d.grade c).Full :=
  full_wprod _ fun i => h.full_interval (r.lo i) (r.hi i)

lemma score_grade (t : ℝ) (x : c.Gr) :
    (d.grade c).score t x =
      ∑ i, (d.score t (x i) - d.score t (c.lo i)) := by
  unfold grade
  rw [score_wprod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (⟨1, zero_lt_one⟩ : {r : ℝ // 0 < r}).val = 1 from rfl, one_mul]
  unfold score
  rw [deg_interval, len_Icc]
  ring

lemma grade_shift (d : Deg L ℝ) (t : ℝ) (c : FChain L) :
    (d.shift t).grade c = (d.grade c).shift t := by
  ext x
  · rfl
  · rw [deg_grade, deg_shift, deg_grade, WProd.len_eq, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [len_Icc]
    ring

lemma Good.H_le_grade (h : d.Good) (r : d.ChainReg c) (t : ℝ) :
    d.H t ≤ (d.grade c).H t := by
  rw [h.H_le_iff]
  intro x hx
  apply le_trans _ ((h.grade r).score_le_H t (h.grade_reg r hx))
  have := (h.shift (-t)).le_grade (c := c) ⟨r.lo, r.hi⟩ hx
  rw [grade_shift] at this
  simpa only [score, sub_eq_add_neg, deg_shift, neg_mul] using this

end Scalar

section Average
variable (d : Deg L V)

def avg [SMul ℝ V] : V := (total L)⁻¹ • d.deg ⊤

abbrev layerD [Sub V] (c : FChain L) (i : c.ι) : Deg (c.Layer i) V :=
  d.interval (c.lo i) (c.hi i)

def means [Sub V] [SMul ℝ V] (c : FChain L) (i : c.ι) : V :=
  (d.layerD c i).avg

lemma means_def [Sub V] [SMul ℝ V] (c : FChain L) (i : c.ι) :
    d.means c i = (c.mass i)⁻¹ • (d.deg (c.hi i) - d.deg (c.lo i)) :=
  rfl

variable [AddCommGroup V] [Module ℝ V]

lemma total_smul_avg (hb : d.deg ⊥ = 0) : total L • d.avg = d.deg ⊤ := by
  by_cases h : total L = 0
  · rw [h, zero_smul, (len_eq_zero (x := (⊤ : L))).mp h, hb]
  · exact smul_inv_smul₀ h _

lemma mass_smul_means (c : FChain L) (i : c.ι) :
    c.mass i • d.means c i = d.deg (c.hi i) - d.deg (c.lo i) :=
  (d.layerD c i).total_smul_avg (sub_self _)

lemma sum_mass_smul_means (hb : d.deg ⊥ = 0) (c : FChain L) :
    ∑ i, c.mass i • d.means c i = d.deg ⊤ := by
  simp only [mass_smul_means, c.telesc_add, hb, sub_zero]

end Average
end OAI.NumberTheory.BSD.RADCOM.Deg
