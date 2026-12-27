module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete

/-! # Towers in cost categories -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

universe v u

/-- Towers are products for contractions. -/
class TowerCost (C : Type u) [Category.{v} C] [Preadditive C] [CostCat C]
    [HasTower C] : Prop where
  proj (X : DSeq C) (x : X.ι) : ocost (X.tπ x) 0 = 0
  lift (X : DSeq C) {A : C} (f : ∀ x, A ⟶ X.obj x) (h : ∀ x, ocost (f x) 0 = 0) :
    ∃ g : A ⟶ X.tower, ocost g 0 = 0 ∧ ∀ x, g ≫ X.tπ x = f x

variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C] [HasTower C]

namespace DSeq

variable (X : DSeq C)

def tTrunc (s : Finset X.ι) : X.tower ⟶ X.tower :=
  ∑ x ∈ s, X.tπ x ≫ X.tι x

omit [CostCat C] in
@[reassoc] lemma tTrunc_tπ (s : Finset X.ι) [DecidableEq X.ι] (x : X.ι) :
    X.tTrunc s ≫ X.tπ x = if x ∈ s then X.tπ x else 0 := by
  rw [tTrunc, Preadditive.sum_comp, ← Finset.sum_ite_eq' s x (fun _ => X.tπ x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  split
  · subst y; simp
  · rename_i h; rw [Category.assoc, tι_tπ_ne _ h, Limits.comp_zero]

variable [TowerCost C]

lemma ocost_tπ (x : X.ι) : ocost (X.tπ x) 0 = 0 :=
  TowerCost.proj ..

lemma ocost_tower {A : C} {f : A ⟶ X.tower} (h : ∀ x, ocost (f ≫ X.tπ x) 0 = 0) :
    ocost f 0 = 0 := by
  obtain ⟨g,hg,e⟩ := TowerCost.lift X _ h
  exact X.tower_ext e ▸ hg

lemma ocost_tι (x : X.ι) : ocost (X.tι x) 0 = 0 := by
  refine X.ocost_tower fun y => ?_
  by_cases h : x = y
  · subst y; rw [tι_tπ, ocost_id _ le_rfl]
  · rw [tι_tπ_ne _ h, ocost_zero]

lemma ocost_trunc (s : Finset X.ι) : ocost (X.tTrunc s) 0 = 0 := by
  classical
  refine X.ocost_tower fun x => ?_
  rw [tTrunc_tπ]
  split <;> simp [ocost_tπ]

lemma ocost_id_sub_trunc (s : Finset X.ι) : ocost (𝟙 _ - X.tTrunc s) 0 = 0 := by
  classical
  refine X.ocost_tower fun x => ?_
  rw [Preadditive.sub_comp, Category.id_comp, tTrunc_tπ]
  split <;> simp [ocost_tπ]

end DSeq

omit [HasTower C] in
lemma edist_pre_contraction {A B D : C} {a : A ⟶ B} (ha : ocost a 0 = 0)
    (f g : B ⟶ D) :
    edist (a ≫ f) (a ≫ g) ≤ edist f g := by
  change CostCat.gauge _ ≤ CostCat.gauge _
  rw [← Preadditive.comp_sub]
  refine iInf_mono fun t => max_le_max le_rfl ?_
  simpa only [ha, zero_add] using ocost_comp a (f - g) 0 t

open Filter Topology

lemma normalRow_iff {X : DSeq C} {A : C} {f : X.tower ⟶ A} :
    NormalRow X f ↔ Tendsto (fun s => X.tTrunc s ≫ f) atTop (𝓝 f) := by
  simp only [DSeq.tTrunc, Preadditive.sum_comp, Category.assoc]
  rfl

lemma normalRow_iff_tail {X : DSeq C} {A : C} {f : X.tower ⟶ A} :
    NormalRow X f ↔ Tendsto (fun s => (𝟙 _ - X.tTrunc s) ≫ f) atTop (𝓝 0) := by
  simp only [normalRow_iff, Preadditive.sub_comp, Category.id_comp]
  constructor
  · intro h; simpa using tendsto_const_nhds (x := f) |>.sub h
  · intro h; simpa using tendsto_const_nhds (x := f) |>.sub h

instance (priority := 100) [TowerCost C] : TowerClosed C where
  isClosed X A := by
    refine closure_subset_iff_isClosed.mp fun f hf =>
      normalRow_iff_tail.mpr (EMetric.tendsto_nhds.mpr fun ε hε => ?_)
    have hε' := ENNReal.half_pos hε.ne'
    obtain ⟨g,hg,hfg⟩ := EMetric.mem_closure_iff.mp hf _ hε'
    have ht := EMetric.tendsto_nhds.mp (normalRow_iff_tail.mp hg) _ hε'
    filter_upwards [ht] with s hs
    exact (edist_triangle _ _ _).trans_lt ((ENNReal.add_lt_add
      ((edist_pre_contraction (X.ocost_id_sub_trunc s) f g).trans_lt hfg) hs).trans_le (by simp))

variable [TowerCost C] [Linear ℝ C] [CostLinear ℝ C]
    {X : DSeq C} {p q : X.ι → ℝ}

private lemma exists_inc (h : ∀ x, p x ≤ q x) :
    ∃ f, ocost f 0 = 0 ∧ Emits (Mat.id X) p q f := by
  have hc (x : X.ι) : ocost (Real.exp (p x - q x) • X.tπ x) 0 = 0 := by
    refine nonpos_iff_eq_zero.mp ((ocost_smul _ _ ?_).trans (X.ocost_tπ x).le)
    simpa [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff] using h x
  obtain ⟨f,hf,e⟩ := TowerCost.lift X _ hc
  refine ⟨_, hf, Emits.id_of q fun x => ?_⟩
  rw [DSeq.rProj, DSeq.rProj, Linear.comp_smul, e, smul_smul, ← Real.exp_add, add_sub_cancel]

lemma emits_inc (h : ∀ x, p x ≤ q x) :
    Emits (Mat.id X) p q ((Mat.id X).emit p q) :=
  Emits.of_exists ((exists_inc h).imp (fun _ => And.right))

lemma ocost_inc (h : ∀ x, p x ≤ q x) :
    ocost ((Mat.id X).emit p q) 0 = 0 := by
  obtain ⟨f,hf,e⟩ := exists_inc h
  rwa [e.emit_eq]

end BSD.Depth
end

/-! ### Series -/

noncomputable section
open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C]
    {X Y : DSeq (Formal C)}

/-- Coefficient of a matrix (compare `Mat.head`). -/
def Mat.coeff (F : Mat X Y) (n : ℕ) : Mat X.base Y.base :=
  ⟨fun y x => F y x n⟩

@[simp] lemma Mat.coeff_apply (F : Mat X Y) (n : ℕ) (y x) :
    F.coeff n y x = F y x n := rfl

variable [HasTower C]

instance : HasTower (Formal C) where
  obj X := Formal.of X.base.tower
  π X x := Formal.const (X.base.tπ x)
  inj X x := Formal.const (X.base.tι x)
  self X x := by rw [← Formal.const_comp, DSeq.tι_tπ, Formal.const_id]
  ne X _ _ h := by rw [← Formal.const_comp, DSeq.tι_tπ_ne X.base h, Formal.const_zero]
  ext X A f g h := by
    ext n
    refine X.base.tower_ext fun x => ?_
    have := congrArg (fun a : A ⟶ X.obj x => a n) (h x)
    simpa using this

lemma DSeq.tπ_series (X : DSeq (Formal C)) (x : X.ι) :
    X.tπ x = Formal.const (X.base.tπ x) := rfl

lemma DSeq.tι_series (X : DSeq (Formal C)) (x : X.ι) :
    X.tι x = Formal.const (X.base.tι x) := rfl

variable [CostCat C]

lemma normalRow_series {A : Formal C} (f : X.tower ⟶ A) :
    NormalRow X f ↔ ∀ n, NormalRow X.base (f n) := by
  simp only [NormalRow, Formal.hasSum_iff, DSeq.tπ_series, DSeq.tι_series, Formal.const_comp_apply]

instance [TowerClosed C] : TowerClosed (Formal C) where
  isClosed X A := by
    have he : {f : X.tower ⟶ A | NormalRow X f} =
        ⋂ n, (fun f : X.tower ⟶ A => f n) ⁻¹' {g | NormalRow X.base g} := by
      ext; simp [normalRow_series]
    rw [he]
    have hc (n : ℕ) : Continuous (fun f : X.tower ⟶ A => f n) :=
      Formal.continuous_iff.mp continuous_id n
    exact isClosed_iInter (fun n => (TowerClosed.isClosed X.base A.base).preimage (hc n))

variable [Linear ℝ C]

omit [CostCat C] in
lemma DSeq.rProj_series (X : DSeq (Formal C)) (p : X.ι → ℝ) (x : X.ι) :
    X.rProj p x = Formal.const (X.base.rProj p x) := by
  rw [rProj, rProj, Formal.const_smul, tπ_series]

omit [CostCat C] in
lemma DSeq.rIn_series (X : DSeq (Formal C)) (p : X.ι → ℝ) (x : X.ι) :
    X.rIn p x = Formal.const (X.base.rIn p x) := by
  rw [rIn, rIn, Formal.const_smul, tι_series]

variable {F : Mat X Y} {p : X.ι → ℝ} {q : Y.ι → ℝ} {f : X.tower ⟶ Y.tower}

lemma emits_series :
    Emits F p q f ↔ ∀ n, Emits (F.coeff n) p q (f n) := by
  simp only [Emits, Formal.hasSum_iff, DSeq.rProj_series, Formal.const_comp_apply,
    Formal.comp_const_apply, Mat.coeff_apply]
  exact forall_comm

lemma Emits.coeff (h : Emits F p q f) (n : ℕ) :
    Emits (F.coeff n) p q (f n) :=
  emits_series.mp h n

end BSD.Depth

namespace BSD.Depth

universe w

/-- Tower projection and injection maps have weight zero. -/
class WSys.Towers {C : Type*} [Category* C] [Preadditive C] [HasTower C]
    {R : Type} [Zero R] (S : WSys.{w} C R) : Prop where
  proj {I : Type w} (X : I → DSeq C) (x : ∀ i, (X i).ι) (u : I → ℝ) :
    S.Good u (fun _ => 0) (fun _ => 0) (fun i => (X i).tπ (x i))
  inj {I : Type w} (X : I → DSeq C) (x : ∀ i, (X i).ι) (u : I → ℝ) :
    S.Good u (fun _ => 0) (fun _ => 0) (fun i => (X i).tι (x i))

variable {C : Type*} [Category* C] [Preadditive C] [HasTower C] [CostCat C] [TowerCost C]

instance : (weightSys.{w} C).Towers where
  proj _ _ _ := ScaledWeight.of_ocost_zero (fun _ => DSeq.ocost_tπ ..)
  inj _ _ _ := ScaledWeight.of_ocost_zero (fun _ => DSeq.ocost_tι ..)

instance : (entireSys.{w} C).Towers where
  proj X x u := EWeight.const (WSys.Towers.proj (S := weightSys C) (fun i => (X i).base) x u)
  inj X x u := EWeight.const (WSys.Towers.inj (S := weightSys C) (fun i => (X i).base) x u)

end BSD.Depth

end
end OAI.NumberTheory.BirchSwinnertonDyer
