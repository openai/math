module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair

/-! # The smooth de Rham complex -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (M : Stage X) (N : Stage Y) (P : Stage Z)

/-- The de Rham complex of global smooth forms. Carrier: `M.smoothForms`.
Use e.g. `a.val`, `a.val x` on `a : M.dR`. -/
@[instance_reducible]
def dR : DG where
  carrier := M.smoothForms
  d := M.smoothD.toAddMonoidHom
  part i := (M.smoothTotal.part i).toAddMonoidHom
  d_d := M.smoothD_sq
  part_d i a := (by simpa using (M.smoothD_part (i-1) a).symm)
  part_part i j a := by by_cases e : i = j <;> simpa [e] using M.smoothTotal.part_part i j a
  sum_part := M.smoothTotal.fin

instance : Ring M.dR := (inferInstance : Ring M.smoothForms)
instance : Algebra ℂ M.dR := (inferInstance : Algebra ℂ M.smoothForms)
instance : Algebra ℝ M.dR := (inferInstance : Algebra ℝ M.smoothForms)

instance : IsScalarTower ℝ ℂ M.dR := (inferInstance : IsScalarTower ℝ ℂ M.smoothForms)

instance : Coe M.dR M.Form := ⟨Subtype.val⟩

@[simp] lemma dR_d_val (a : M.dR) : (M.dR.d a).val = M.d a.val := rfl

instance : M.dR.Linear ℂ where
  d_smul r x := M.smoothD.map_smul r x
  part_smul i r x := (M.smoothTotal.part i).map_smul r x

instance : M.dR.Linear ℝ where
  d_smul r x := (M.smoothD.restrictScalars ℝ).map_smul r x
  part_smul i r x := ((M.smoothTotal.part i).restrictScalars ℝ).map_smul r x

/-- Inclusion in raw forms. -/
def dRVal : M.dR →ₐ[ℂ] M.Form := M.smoothForms.val

section
variable (a b : M.dR)

@[simp] lemma dRVal_apply : M.dRVal a = a.val := rfl
@[simp] lemma dR_part_val (i) : (M.dR.part i a).val = M.part i a.val := rfl
@[simp] lemma dR_zero_val : (0 : M.dR).val = 0 := rfl
@[simp] lemma dR_one_val : (1 : M.dR).val = 1 := rfl
@[simp] lemma dR_add_val : (a+b).val = a.val + b.val := rfl
@[simp] lemma dR_neg_val : (-a).val = -a.val := rfl
@[simp] lemma dR_sub_val : (a-b).val = a.val - b.val := rfl
@[simp] lemma dR_mul_val : (a*b).val = a.val * b.val := rfl
@[simp] lemma dR_smul_val (c : ℂ) : (c • a).val = c • a.val := rfl
@[simp] lemma dR_smul_real_val (c : ℝ) : (c • a).val = c • a.val := rfl
@[simp] lemma dR_tw_val (i) : (tw i a).val = tw i a.val := map_tw M.dRVal _ _

@[simp] lemma dR_nsmul_val (n : ℕ) : (n • a).val = n • a.val := map_nsmul M.dRVal _ _
@[simp] lemma dR_zsmul_val (n : ℤ) : (n • a).val = n • a.val := map_zsmul M.dRVal _ _
@[simp] lemma dR_pow_val (n : ℕ) : (a ^ n).val = a.val ^ n := map_pow M.dRVal _ _

@[simp] lemma dR_sum_val {ι : Type*} (s : Finset ι) (f : ι → M.dR) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum M.dRVal _ _

@[simp] lemma dR_good (x) : M.Good a.val x := a.2 x

end

@[ext] lemma dR_ext {a b : M.dR} (e : a.val = b.val) : a = b := Subtype.ext e

variable {i j : ℤ}

lemma dR_deg {a} : M.dR.Deg i a ↔ M.Deg i a.val := M.smoothTotal_deg
lemma dR_cycle {a} : M.dR.Cycle a ↔ M.d a.val = 0 :=
  ⟨fun h => congrArg Subtype.val h.eq, fun h => M.dR_ext h⟩

lemma odd_tw {a} (ha : M.Deg i a) : M.odd a = tw i a := by
  rw [M.odd_of_deg ha]
  rcases Int.even_or_odd i with e|e
  · rw [tw_even _ e, e.neg_one_zpow, one_smul]
  · rw [tw_odd _ e, e.neg_one_zpow, neg_one_smul]

lemma mul_tw_comm {a b} (ha : M.Deg i a) (hb : M.Deg j b) :
    a * b = tw (i*j) (b*a) := by
  rw [M.mul_comm_of_deg ha hb]
  rcases Int.even_or_odd (i*j) with e|e
  · rw [tw_even _ e, e.neg_one_zpow, one_smul]
  · rw [tw_odd _ e, e.neg_one_zpow, neg_one_smul]

@[simp] lemma dR_odd_val (a : M.dR) : (M.dR.odd a).val = M.odd a.val := by
  induction a using DG.induction with
  | deg _ _ da => rw [da.odd, dR_tw_val, M.odd_tw (M.dR_deg.mp da)]
  | add => simp [*]

@[simp] lemma dR_d_one : M.dR.d 1 = 0 := M.dR_ext M.d_one
lemma dR_cycle_one : M.dR.Cycle 1 := M.dR_d_one

@[simp] lemma dR_deg_one : M.dR.Deg 0 1 := M.smoothTotal.unit_grade

lemma dR_deg_mul {a b} (ha : M.dR.Deg i a) (hb : M.dR.Deg j b) : M.dR.Deg (i+j) (a*b) :=
  M.smoothTotal.mul_grade ha hb

lemma dR_mul_comm {a b} (ha : M.dR.Deg i a) (hb : M.dR.Deg j b) :
    a * b = tw (i*j) (b*a) := by
  apply M.dR_ext
  simp only [dR_tw_val,dR_mul_val]
  exact M.mul_tw_comm (M.dR_deg.mp ha) (M.dR_deg.mp hb)

lemma dR_d_mul (a b) : M.dR.d (a*b) = M.dR.d a * b + M.dR.odd a * M.dR.d b := by
  apply M.dR_ext
  simpa using M.d_mul (M.dR_good a) (M.dR_good b)

/-- Product pairing of complexes. -/
def dRCup : M.dR.Pair M.dR M.dR :=
  .mk' (· * ·) add_mul mul_add (fun _ _ _ _ => M.dR_deg_mul) M.dR_d_mul

@[simp] lemma dRCup_apply (a b) : M.dRCup a b = a * b := rfl

lemma dRCup_bilinear : M.dRCup.Bilinear ℂ :=
  ⟨fun _ _ _ => smul_mul_assoc .., fun _ _ _ => mul_smul_comm ..⟩

lemma dR_ge : M.dR.GE 0 := fun _ e => DG.vanishes_iff.mpr (M.smoothTotal.nonneg e)

lemma dR_le (h : ∀ x, (M.dim x : ℤ) ≤ i) : M.dR.LE i :=
  fun _ e => DG.vanishes_iff.mpr fun _ =>
    M.dR_ext (M.part_eq_zero_of_lt (fun x => (h x).trans_lt e) _)

lemma dR_bddAbove : M.dR.BddAbove := by
  obtain ⟨n,h⟩ := M.dim_bound
  exact ⟨n,M.dR_le fun x => by exact_mod_cast h x⟩

/-- Conjugation of global forms as chain map. -/
def dRBar : M.dR.Hom M.dR :=
  .mkZero M.smoothBar.toLinearMap.toAddMonoidHom
    (.of_part (fun i a => M.dR_ext (M.bar_part i a.val).symm)) M.smoothD_bar

@[simp] lemma dRBar_val (a) : (M.dRBar a).val = M.bar a.val := rfl
@[simp] lemma dRBar_dRBar (a) : M.dRBar (M.dRBar a) = a := M.smoothBar_sq a
@[simp] lemma dRBar_one : M.dRBar 1 = 1 := map_one M.smoothBar
@[simp] lemma dRBar_mul (a b) : M.dRBar (a*b) = M.dRBar a * M.dRBar b := map_mul M.smoothBar a b

lemma dRBar_semilinear : M.dRBar.Semilinear (starRingEnd ℂ) := M.smoothBar_smul
lemma dRBar_linear : M.dRBar.Linear ℝ := fun _ _ => map_smul M.smoothBar _ _

variable {f : X → Y} {p : Y → Z}

/-- Pullback of smooth forms as chain map. -/
def dRPull (hf : M.Smooth N f) : N.dR.Hom M.dR :=
  .mkZero (M.smoothPull N hf).toLinearMap.toAddMonoidHom
    (.of_part (fun i a => M.dR_ext (M.pull_part N f i a.val).symm))
    (M.smoothD_pull N hf)

@[simp] lemma dRPull_val (hf : M.Smooth N f) (a) :
    (M.dRPull N hf a).val = M.pull N f a.val := rfl

@[simp] lemma dRPull_id (a) : M.dRPull M M.smooth_id a = a :=
  M.dR_ext (M.pull_id _)

lemma dRPull_dRPull (hf : M.Smooth N f) (hp : N.Smooth P p) (a) :
    M.dRPull N hf (N.dRPull P hp a) = M.dRPull P (hf.trans hp) a :=
  M.dR_ext (hf.pull_pull hp _)

section
variable (hf : M.Smooth N f)

@[simp] lemma dRPull_one : M.dRPull N hf 1 = 1 := map_one (M.smoothPull N hf)

@[simp] lemma dRPull_mul (a b) : M.dRPull N hf (a*b) = M.dRPull N hf a * M.dRPull N hf b :=
  map_mul (M.smoothPull N hf) a b

lemma dRPull_bar (a) : M.dRPull N hf (N.dRBar a) = M.dRBar (M.dRPull N hf a) :=
  M.dR_ext (M.pull_bar ..)

lemma dRPull_linear : (M.dRPull N hf).Linear ℂ :=
  fun _ _ => map_smul (M.smoothPull N hf) _ _

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
