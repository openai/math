module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cobound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFunctor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.SharedCat

namespace SplitCube

abbrev Face := Finset ℕ

variable {C : Type*} [Category* C]

abbrev Vec (X : Face → C) (T : C) := ∀ I, T ⟶ X I

abbrev Up (X : Face → C) := ∀ {i} {I J : Face}, Adds i I J → (X I ⟶ X J)
abbrev Down (X : Face → C) := ∀ {i} {I J : Face}, Adds i I J → (X J ⟶ X I)

end SplitCube

open SplitCube

variable {C : Type*} [Category* C]

/-- Cube with retractions on a summand.
We don't need the retractions to commute for the prefix contraction. -/
structure SplitCube (X : Face → C) where
  u : ∀ I, X I ⟶ X I
  ins : Up X
  rm : Down X
  u_sq : ∀ I, u I ≫ u I = u I

  u_ins : ∀ {i I J} (e : Adds i I J), u I ≫ ins e = ins e
  ins_u : ∀ {i I J} (e : Adds i I J), ins e ≫ u J = ins e
  u_rm : ∀ {i I J} (e : Adds i I J), u J ≫ rm e = rm e
  rm_u : ∀ {i I J} (e : Adds i I J), rm e ≫ u I = rm e
  retract : ∀ {i I J} (e : Adds i I J), ins e ≫ rm e = u I
  square : ∀ {i j I J K L} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L),
    ins e ≫ ins e' = ins f ≫ ins f'
  mixed : ∀ {i j I J K L} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L),
    ins e' ≫ rm f' = rm e ≫ ins f

namespace SplitCube
attribute [reassoc] u_sq u_ins ins_u u_rm rm_u retract square mixed

@[instance_reducible] def of (F : Face ⥤ C) (rm : Down F.obj)
    (retract : ∀ {i I J} (e : Adds i I J), F.map e.hom ≫ rm e = 𝟙 _)
    (mixed : ∀ {i j I J K L} (e : Adds i I J) (e' : Adds j J L)
      (f : Adds j I K) (f' : Adds i K L),
      F.map e'.hom ≫ rm f' = rm e ≫ F.map f.hom) :
    SplitCube F.obj where
  u _ := 𝟙 _
  ins e := F.map e.hom
  rm e := rm e
  u_sq _ := Category.id_comp _

  u_ins _ := Category.id_comp _
  ins_u _ := Category.comp_id _
  u_rm _ := Category.id_comp _
  rm_u _ := Category.comp_id _
  retract e := retract e
  square _ _ _ _ := by rw [← F.map_comp, ← F.map_comp]; congr 1
  mixed := mixed

variable [Preadditive C] {X : Face → C} {T : C} {I J K : Face} {i j : ℕ}

section
variable (R : SplitCube X)

/-- Projection factor at one index, zero where the index is absent. -/
def button (i : ℕ) (J : Face) : X J ⟶ X J :=
  if h : i ∈ J then R.u J - R.rm (.of_mem h) ≫ R.ins (.of_mem h)
  else 0

lemma button_zero (h : i ∉ J) : R.button i J = 0 := _root_.dite_eq_right h

lemma button_eq (e : Adds i I J) : R.button i J = R.u J - R.rm e ≫ R.ins e := by
  obtain rfl : I = _ := e.erase_eq.symm
  exact _root_.dite_eq_left e.mem

@[reassoc] lemma ins_button_zero (e : Adds i I J) : R.ins e ≫ R.button i J = 0 := by
  rw [R.button_eq e, comp_sub, R.ins_u, R.retract_assoc, R.u_ins, sub_self]

@[reassoc] lemma button_rm_zero (e : Adds i I J) : R.button i J ≫ R.rm e = 0 := by
  rw [R.button_eq e, sub_comp, R.u_rm, Category.assoc, R.retract, R.rm_u, sub_self]

@[reassoc] lemma button_natural (i : ℕ) (f : Adds j J K) :
    R.button i J ≫ R.ins f = R.ins f ≫ R.button i K := by
  by_cases h : i ∈ J

  · let e := Adds.of_mem h
    obtain ⟨_,f',e'⟩ := e.swap f
    rw [R.button_eq e, R.button_eq e', sub_comp, comp_sub, R.u_ins, R.ins_u,
        Category.assoc, R.square e f f' e', R.mixed_assoc e f f' e']
  rw [R.button_zero h, zero_comp]
  by_cases eq : i = j
  · subst j; rw [R.ins_button_zero]
  rw [R.button_zero, comp_zero]
  exact fun h' => h (f.pred_mem_iff.mpr ⟨eq, h'⟩)

@[reassoc] lemma button_u (i : ℕ) (I : Face) : R.button i I ≫ R.u I = R.button i I := by
  unfold button
  split
  · rw [sub_comp, R.u_sq, Category.assoc, R.ins_u]
  · exact zero_comp

/-- Prefix projection. -/
def zip : ℕ → ∀ I, X I ⟶ X I
  | 0 => R.u
  | n+1 => fun I => zip n I ≫ R.button n I

lemma zip_zero (I : Face) : R.zip 0 I = R.u I := by rw [zip]

lemma zip_succ (n : ℕ) (I : Face) : R.zip (n+1) I = R.zip n I ≫ R.button n I := by
  rw [zip]

@[reassoc] lemma u_zip (n : ℕ) (I : Face) : R.u I ≫ R.zip n I = R.zip n I := by
  induction n with
  | zero => rw [zip_zero, R.u_sq]
  | succ n ih => rw [zip_succ, ← Category.assoc, ih]

@[reassoc] lemma zip_u (n : ℕ) (I : Face) : R.zip n I ≫ R.u I = R.zip n I := by
  cases n with
  | zero => rw [zip_zero, R.u_sq]
  | succ n => rw [zip_succ, Category.assoc, R.button_u]

lemma zip_missing {n : ℕ} (h : ¬ Finset.range n ⊆ I) : R.zip n I = 0 := by
  induction n with
  | zero => exact (h (by simp)).elim
  | succ n ih =>
    by_cases hn : n ∈ I
    · rw [zip_succ, ih, zero_comp]
      exact fun s => h (by rw [Finset.range_add_one]; exact Finset.insert_subset hn s)
    rw [zip_succ, R.button_zero hn, comp_zero]

lemma zip_small {n : ℕ} (h : I.card < n) : R.zip n I = 0 :=
  R.zip_missing (fun s => h.not_ge (by simpa using Finset.card_le_card s))

@[reassoc] lemma zip_natural (n : ℕ) (e : Adds i I J) :
    R.zip n I ≫ R.ins e = R.ins e ≫ R.zip n J := by
  induction n with
  | zero => rw [zip_zero, zip_zero, R.u_ins, R.ins_u]
  | succ n ih =>
    rw [zip_succ, zip_succ, Category.assoc, R.button_natural, ← Category.assoc, ih,
        Category.assoc]

@[reassoc] lemma ins_zip_zero {n : ℕ} (e : Adds i I J) (lt : i < n) :
    R.ins e ≫ R.zip n J = 0 := by
  rw [← R.zip_natural, R.zip_missing (fun s => e.notMem (s (Finset.mem_range.mpr lt))),
    zero_comp]

lemma zip_universal (n : ℕ) (s : Finset.range n ⊆ J) (a : X J ⟶ T)
    (ha : R.u J ≫ a = a)
    (h : ∀ {i I} (e : Adds i I J), i < n → R.ins e ≫ a = 0) :
    R.zip n J ≫ a = a := by
  induction n with
  | zero => rw [zip_zero, ha]

  | succ n ih =>
    let e := Adds.of_mem (s (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    rw [zip_succ, Category.assoc, R.button_eq e, sub_comp, ha, Category.assoc,
        h e (Nat.lt_succ_self _), comp_zero, sub_zero]
    exact ih ((Finset.range_mono (Nat.le_succ _)).trans s) (fun e lt => h e (by omega))

@[reassoc] lemma zip_idem (n : ℕ) (I : Face) : R.zip n I ≫ R.zip n I = R.zip n I := by
  by_cases s : Finset.range n ⊆ I
  · exact R.zip_universal n s _ (R.u_zip ..) (fun e => R.ins_zip_zero e)
  · rw [R.zip_missing s, zero_comp]

/-- Contribution in the homotopy, for an edge removed by the prefix.
It can only be nonzero on removal of the least missing index of the output. -/
def coeff (e : Adds i I J) : X J ⟶ X I :=
  Cube.sign i I • (R.zip i J ≫ R.rm e)

end

/-! ## Differential on vectors -/

section
variable (a : Up X)

/-- Signed differential contribution at direction i, evaluated at a face. -/
def upAt (i : ℕ) (J : Face) : Vec X T →+ (T ⟶ X J) where
  toFun x :=
    if h : i ∈ J then
      let e := Adds.of_mem h
      Cube.sign i (J.erase i) • (x _ ≫ a e)
    else 0
  map_zero' := by simp
  map_add' _ _ := by split <;> simp [smul_add]

variable (x : Vec X T)

lemma upAt_zero (h : i ∉ J) : upAt a i J x = 0 := _root_.dite_eq_right h

lemma upAt_eq (e : Adds i I J) : upAt a i J x = Cube.sign i I • (x I ≫ a e) := by
  obtain rfl := e.erase_eq.symm
  exact _root_.dite_eq_left e.mem

def up (i : ℕ) : Vec X T →+ Vec X T :=
  AddMonoidHom.pi fun J => upAt a i J

lemma up_zero (h : i ∉ J) : up a i x J = 0 := upAt_zero _ _ h
lemma up_eq (e : Adds i I J) : up a i x J = Cube.sign i I • (x I ≫ a e) := upAt_eq _ _ e

def D : Vec X T →+ Vec X T where
  toFun x J := ∑ i ∈ J, up a i x J
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]

lemma D_apply (J : Face) : D a x J = ∑ i ∈ J, up a i x J := rfl

lemma D_sum (s : Finset ℕ) (hs : J ⊆ s) : D a x J = ∑ i ∈ s, up a i x J :=
  Finset.sum_subset hs (fun _ _ h => up_zero _ _ h)

lemma D_congr (y : Vec X T) (J : Face) (h : ∀ {i I}, Adds i I J → x I = y I) :
    D a x J = D a y J := by
  rw [D_apply, D_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  let e := Adds.of_mem hi
  rw [up_eq _ _ e, up_eq _ _ e, h e]

lemma D_add (b c : Up X) (h : ∀ {i I J} (e : Adds i I J), a e = b e + c e) :
    D a x = D b x + D c x := by
  funext J
  rw [D_apply, Pi.add_apply, D_apply, D_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ hi => ?_
  let e := Adds.of_mem hi
  rw [up_eq _ _ e, up_eq _ _ e, up_eq _ _ e, h, comp_add, smul_add]

end

abbrev edges (F : Face ⥤ C) : Up F.obj := fun e => F.map e.hom

lemma cube_inc (e : Adds i I J) : (cube ℕ).inc I J = Cube.sign i I := by
  rw [← e.insert_eq]
  exact Cube.inc_insert _ _ e.notMem

lemma D_edges (F : Face ⥤ C) (x : Vec F.obj T) :
    D (edges F) x = (cube ℕ).δ F x := by
  funext J
  rw [D_apply, Cell.δ]
  apply Finset.sum_bij (fun i _ => J.erase i)
  · intro i hi
    rw [Cell.mem_faces, cube_inc (Adds.of_mem hi)]
    exact Cube.sign_ne_zero _ _
  · intro i hi j hj eq
    exact (Adds.of_mem hi).index_unique (eq.symm ▸ Adds.of_mem hj)
  · intro I hI
    obtain ⟨i,hi,rfl⟩ := (cube_inc_ne_zero _ _).mp ((cube ℕ).mem_faces.mp hI)
    exact ⟨i,(Adds.of_notMem hi).mem,(Adds.of_notMem hi).erase_eq⟩
  · intro i hi
    let e := Adds.of_mem hi
    rw [up_eq _ _ e, Cell.edge_of_le _ _ e.subset, cube_inc e, comp_zsmul]

def diag (v : ∀ I, X I ⟶ X I) : Vec X T →+ Vec X T where
  toFun x I := x I ≫ v I
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma diag_apply (v : ∀ I, X I ⟶ X I) (x : Vec X T) (I : Face) :
    diag v x I = x I ≫ v I := rfl

/-! ## Removing one direction -/

variable (R : SplitCube X)

def down (i : ℕ) : Vec X T →+ Vec X T where
  toFun x I :=
    if h : i ∈ I then 0
    else Cube.sign i I • (x _ ≫ R.rm (.of_notMem h))
  map_zero' := by ext; simp
  map_add' _ _ := by funext; split <;> simp [*, smul_add]

variable (x : Vec X T)

lemma down_zero (h : i ∈ I) : R.down i x I = 0 := _root_.dite_eq_left h

lemma down_eq (e : Adds i I J) :
    R.down i x I = Cube.sign i I • (x J ≫ R.rm e) := by
  obtain rfl := e.insert_eq.symm
  exact _root_.dite_eq_right e.notMem

lemma down_sum (i : ℕ) (a : Up X) (s : Face) (hs : I ⊆ s) (hi : i ∈ s) :
    R.down i (D a x) I = ∑ j ∈ s, R.down i (up a j x) I := by
  rw [← Finset.sum_apply, ← map_sum]
  by_cases h : i ∈ I
  · rw [R.down_zero _ h, R.down_zero _ h]
  · let e := Adds.of_notMem h
    rw [R.down_eq _ e, R.down_eq _ e, D_sum _ _ s (Finset.insert_subset hi hs),
        Finset.sum_apply]

lemma sign_self (i : ℕ) (I : Face) : Cube.sign i I * Cube.sign i I = 1 := by
  rw [Cube.sign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma sign_cross (ne : i ≠ j) (e : Adds i I J) (f : Adds j I K) :
    Cube.sign i K * Cube.sign j J = -(Cube.sign j I * Cube.sign i I) := by
  rw [← f.insert_eq, ← e.insert_eq, Cube.sign_insert _ _ _ f.notMem,
    Cube.sign_insert _ _ _ e.notMem]
  rcases lt_or_gt_of_ne ne with h|h <;> simp [h, not_lt_of_gt h, mul_comm]

lemma down_up_other (I : Face) (ne : i ≠ j) :
    R.down i (up R.ins j x) I + up R.ins j (R.down i x) I = 0 := by
  by_cases hi : i ∈ I
  · rw [R.down_zero _ hi, zero_add]
    by_cases hj : j ∈ I
    · let f := Adds.of_mem hj
      rw [up_eq _ _ f, R.down_zero _ (f.pred_mem_iff.mpr ⟨ne,hi⟩),
          zero_comp, smul_zero]
    exact up_zero _ _ hj
  let e' := Adds.of_notMem hi
  by_cases hj : j ∈ I
  · let f := Adds.of_mem hj
    obtain ⟨_,e,f'⟩ := f.swap e'
    rw [R.down_eq _ e', up_eq _ _ f', up_eq _ _ f, R.down_eq _ e, zsmul_comp,
      zsmul_comp, Category.assoc, R.mixed e f' f e', Category.assoc,
      ← mul_smul, ← mul_smul, sign_cross ne e f, neg_smul, neg_add_cancel]
  rw [R.down_eq _ e', up_zero _ _ (by simp [ne.symm,hj]), up_zero _ _ hj,
    zero_comp, smul_zero, add_zero]

lemma down_up_same (I : Face) (i : ℕ) :
    R.down i (up R.ins i x) I + up R.ins i (R.down i x) I =
      x I ≫ R.u I - x I ≫ R.button i I := by
  by_cases h : i ∈ I
  · let e := Adds.of_mem h
    rw [R.down_zero _ h, up_eq _ _ e, R.down_eq _ e, zsmul_comp, ← mul_smul,
        sign_self, one_smul, zero_add, R.button_eq e, comp_sub, sub_sub_cancel, Category.assoc]
  let e := Adds.of_notMem h
  rw [up_zero _ _ h, add_zero, R.button_zero h, comp_zero, sub_zero, R.down_eq _ e,
      up_eq _ _ e, zsmul_comp, ← mul_smul, sign_self, one_smul, Category.assoc, R.retract]

lemma down_D (i : ℕ) :
    R.down i (D R.ins x) + D R.ins (R.down i x) =
      diag R.u x - diag (R.button i) x := by
  funext I
  rw [Pi.add_apply, R.down_sum _ i _ (insert i I) (Finset.subset_insert ..)
        (Finset.mem_insert_self ..), D_sum _ _ (insert i I) (Finset.subset_insert ..),
      ← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · exact R.down_up_same ..
  · intro j _ ne; exact R.down_up_other _ _ ne.symm
  · simp

lemma zip_D (n : ℕ) : diag (R.zip n) (D R.ins x) = D R.ins (diag (R.zip n) x) := by
  funext J
  rw [diag_apply, D_apply, D_apply, sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  let e := Adds.of_mem hi
  rw [up_eq _ _ e, up_eq _ _ e, diag_apply, zsmul_comp, Category.assoc,
      ← R.zip_natural n e, Category.assoc]

/-- Step on direction i in the prefix contraction. -/
def step (i : ℕ) : Vec X T →+ Vec X T :=
  (R.down i).comp (diag (R.zip i))

lemma step_zero (h : i ∈ I) : R.step i x I = 0 := R.down_zero _ h

lemma step_eq (e : Adds i I J) : R.step i x I = x J ≫ R.coeff e := by
  change R.down i (diag (R.zip i) x) I = _
  rw [R.down_eq _ e, diag_apply, coeff, comp_zsmul, Category.assoc]

lemma step_small (hs : I.card < i) : R.step i x I = 0 := by
  by_cases h : i ∈ I
  · exact R.step_zero _ h
  let e := Adds.of_notMem h
  have miss : ¬ Finset.range i ⊆ insert i I := by
    intro s
    have := e.subset_pred s (by simp)
    exact hs.not_ge (by simpa using Finset.card_le_card this)
  rw [R.step_eq _ e, coeff, R.zip_missing miss, zero_comp, smul_zero, comp_zero]

lemma step_D (i : ℕ) :
    R.step i (D R.ins x) + D R.ins (R.step i x) =
      diag (R.zip i) x - diag (R.zip (i+1)) x := by
  change R.down i (diag (R.zip i) (D R.ins x)) +
    D R.ins (R.down i (diag (R.zip i) x)) = _
  rw [R.zip_D, R.down_D]
  funext I
  simp only [Pi.sub_apply, diag_apply, zip_succ, Category.assoc, zip_u]

/-- Homotopy on first k directions. -/
def g (k : ℕ) : Vec X T →+ Vec X T :=
  ∑ i ∈ Finset.range k, R.step i

lemma g_apply (k : ℕ) : R.g k x = ∑ i ∈ Finset.range k, R.step i x := by
  simp [g]

lemma g_apply_at (k : ℕ) (I : Face) :
    R.g k x I = ∑ i ∈ Finset.range k,
      if h : i ∈ I then 0 else x _ ≫ R.coeff (.of_notMem h) := by
  rw [R.g_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact R.step_zero _ ‹_›
  · exact R.step_eq _ _

lemma g_D (k : ℕ) :
    R.g k (D R.ins x) + D R.ins (R.g k x) =
      diag R.u x - diag (R.zip k) x := by
  rw [R.g_apply, R.g_apply, map_sum, ← Finset.sum_add_distrib]
  simp_rw [R.step_D]
  rw [Finset.sum_range_sub' (fun i => diag (R.zip i) x), zip]

lemma g_stable {m n : ℕ} (hm : I.card < m) (le : m ≤ n) :
    R.g m x I = R.g n x I := by
  rw [R.g_apply, R.g_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_subset (Finset.range_mono le) fun i _ hi => ?_
  exact R.step_small _ (hm.trans_le (by simpa using hi))

lemma g_zero {n : ℕ} (h : Finset.range n ⊆ I) :
    R.g n x I = 0 := by
  rw [R.g_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ hi => R.step_zero _ (h hi)

end SplitCube
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
