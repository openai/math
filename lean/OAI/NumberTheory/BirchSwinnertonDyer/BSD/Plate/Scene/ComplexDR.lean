module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR

/-! Hodge filtration of the de Rham complex, Dolbeault complex. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (C : Scene X) (D : Scene Y)
  {p q : ℤ} {f : X → Y}

/-- Total tint, also the DG grading. -/
abbrev dRT : Tint C.dR := C.smoothTotal

def dRL : Tint C.dR :=
  C.leftTint.subalgebra _ (fun p _ h x => (h x).left p)

@[simp] lemma dRL_val (p a) : (C.dRL.part p a).val = C.left p a.val := rfl
lemma dRL_deg {a} : C.dRL.Deg p a ↔ C.leftTint.Deg p a.val := Tint.subalgebra_deg ..
lemma dRL_high {a} : C.dRL.High p a ↔ C.leftTint.High p a.val := Tint.subalgebra_high ..

lemma dRL_part (p i a) :
    C.dRL.part p (C.dR.part i a) = C.dR.part i (C.dRL.part p a) :=
  C.dR_ext (C.left_part ..)

def dRR : Tint C.dR :=
  C.rightTint.subalgebra _ (fun p _ h x => (h x).right p)

@[simp] lemma dRR_val (p a) : (C.dRR.part p a).val = C.right p a.val := rfl
lemma dRR_deg {a} : C.dRR.Deg p a ↔ C.rightTint.Deg p a.val := Tint.subalgebra_deg ..
lemma dRR_high {a} : C.dRR.High p a ↔ C.rightTint.High p a.val := Tint.subalgebra_high ..

lemma dRR_part (p i a) :
    C.dRR.part p (C.dR.part i a) = C.dR.part i (C.dRR.part p a) :=
  C.dR_ext (C.right_part ..)

lemma dRBi : Tint.Bi C.dRT C.dRL C.dRR :=
  .of_parts (fun _ _ _ => C.dR_ext (C.left_right ..))
    (fun _ _ a => C.dR_ext ((C.bi.both_part _ _ a.val).degree.eq))

lemma dRBar_dRL (p a) :
    C.dRBar (C.dRL.part p a) = C.dRR.part p (C.dRBar a) :=
  C.dR_ext (C.bar_left ..)

lemma dRPull_dRL (hf : C.Hol D f) (p a) :
    C.dRPull D.toStage hf.smooth (D.dRL.part p a) = C.dRL.part p (C.dRPull D.toStage hf.smooth a) :=
  C.dR_ext (hf.pull_left ..)

lemma dRL_bound {n : ℤ} (h : ∀ x, C.cdim x ≤ n) :
    C.dRL.Bound (Finset.Icc 0 n) :=
  fun _ hi _ => C.dR_ext (C.left_bound h _ hi _)

def dRDel : C.dR →ₗ[ℂ] C.dR where
  toFun a := ⟨C.del a.val,fun x => (a.2 x).del⟩
  map_add' _ _ := C.dR_ext (map_add ..)
  map_smul' _ _ := C.dR_ext (map_smul ..)

@[simp] lemma dRDel_val (a) : (C.dRDel a).val = C.del a.val := rfl

@[simp] lemma dRDel_sq (a) : C.dRDel (C.dRDel a) = 0 := C.dR_ext (del_del (C.dR_good a))
@[simp] lemma dRDel_one : C.dRDel 1 = 0 := C.dR_ext C.del_one

lemma dRBar_dRR (p a) :
    C.dRBar (C.dRR.part p a) = C.dRL.part p (C.dRBar a) :=
  C.dR_ext (C.bar_right ..)

lemma dRPull_dRR (hf : C.Hol D f) (p a) :
    C.dRPull D.toStage hf.smooth (D.dRR.part p a) = C.dRR.part p (C.dRPull D.toStage hf.smooth a) :=
  C.dR_ext (hf.pull_right ..)

lemma dRR_bound {n : ℤ} (h : ∀ x, C.cdim x ≤ n) :
    C.dRR.Bound (Finset.Icc 0 n) :=
  fun _ hi _ => C.dR_ext (C.right_bound h _ hi _)

def dRDelbar : C.dR →ₗ[ℂ] C.dR where
  toFun a := ⟨C.delbar a.val,fun x => (a.2 x).delbar⟩
  map_add' _ _ := C.dR_ext (map_add ..)
  map_smul' _ _ := C.dR_ext (map_smul ..)

@[simp] lemma dRDelbar_val (a) : (C.dRDelbar a).val = C.delbar a.val := rfl

@[simp] lemma dRDelbar_sq (a) : C.dRDelbar (C.dRDelbar a) = 0 := C.dR_ext (delbar_delbar (C.dR_good a))
@[simp] lemma dRDelbar_one : C.dRDelbar 1 = 0 := C.dR_ext C.delbar_one

lemma dRDel_part (i a) :
    C.dRDel (C.dR.part i a) = C.dR.part (i+1) (C.dRDel a) :=
  C.dR_ext (C.del_part ..)
lemma dRDel_dRL (i a) :
    C.dRDel (C.dRL.part i a) = C.dRL.part (i+1) (C.dRDel a) :=
  C.dR_ext (C.del_left ..)
lemma dRDel_dRR (i a) :
    C.dRDel (C.dRR.part i a) = C.dRR.part i (C.dRDel a) :=
  C.dR_ext (C.del_right ..)
lemma dRDel_mul (a b) :
    C.dRDel (a*b) = C.dRDel a * b + C.dR.odd a * C.dRDel b := by
  apply C.dR_ext
  simpa using del_mul (C.dR_good a) (C.dR_good b)

lemma dRDel_bar (a) : C.dRDel (C.dRBar a) = C.dRBar (C.dRDelbar a) :=
  C.dR_ext (C.del_bar ..)
lemma dRDel_dRDelbar (a) : C.dRDel (C.dRDelbar a) = - C.dRDelbar (C.dRDel a) :=
  C.dR_ext (del_delbar (C.dR_good a))
lemma dRDel_pull (hf : C.Hol D f) (a) :
    C.dRDel (C.dRPull D.toStage hf.smooth a) = C.dRPull D.toStage hf.smooth (D.dRDel a) :=
  C.dR_ext (del_pull hf (D.dR_good a))

lemma dRDelbar_part (i a) :
    C.dRDelbar (C.dR.part i a) = C.dR.part (i+1) (C.dRDelbar a) :=
  C.dR_ext (C.delbar_part ..)
lemma dRDelbar_dRR (i a) :
    C.dRDelbar (C.dRR.part i a) = C.dRR.part (i+1) (C.dRDelbar a) :=
  C.dR_ext (C.delbar_right ..)
lemma dRDelbar_dRL (i a) :
    C.dRDelbar (C.dRL.part i a) = C.dRL.part i (C.dRDelbar a) :=
  C.dR_ext (C.delbar_left ..)
lemma dRDelbar_mul (a b) :
    C.dRDelbar (a*b) = C.dRDelbar a * b + C.dR.odd a * C.dRDelbar b := by
  apply C.dR_ext
  simpa using delbar_mul (C.dR_good a) (C.dR_good b)

lemma dRDelbar_bar (a) : C.dRDelbar (C.dRBar a) = C.dRBar (C.dRDel a) :=
  C.dR_ext (C.delbar_bar ..)
lemma dRDelbar_dRDel (a) : C.dRDelbar (C.dRDel a) = - C.dRDel (C.dRDelbar a) :=
  C.dR_ext (delbar_del (C.dR_good a))
lemma dRDelbar_pull (hf : C.Hol D f) (a) :
    C.dRDelbar (C.dRPull D.toStage hf.smooth a) = C.dRPull D.toStage hf.smooth (D.dRDelbar a) :=
  C.dR_ext (delbar_pull hf (D.dR_good a))

lemma dR_split (a) : C.dR.d a = C.dRDel a + C.dRDelbar a :=
  C.dR_ext (d_split (C.dR_good a))

/-- The Hodge filtration on the smooth de Rham complex. -/
def dRF (p : ℤ) : C.dR.Sub where
  carrier := {a | C.High p a.val}
  zero_mem' := C.leftTint.high_zero _
  add_mem' := fun ha hb => Tint.High.add ha hb
  neg_mem' := fun ha => Tint.High.neg ha
  part_mem' := fun _ ha => C.bi.total_high ha
  d_mem' := fun _ ha => High.d ha (C.dR_good _)

/-- The conjugate Hodge filtration. -/
def dRFbar (p : ℤ) : C.dR.Sub := C.opp.dRF p

lemma mem_dRF {a} : a ∈ C.dRF p ↔ C.High p a.val := Iff.rfl
lemma mem_dRF' {a} : a ∈ C.dRF p ↔ C.dRL.High p a := C.dRL_high.symm
lemma mem_dRFbar {a} : a ∈ C.dRFbar p ↔ C.rightTint.High p a.val := Iff.rfl
lemma mem_dRFbar' {a} : a ∈ C.dRFbar p ↔ C.dRR.High p a := C.dRR_high.symm

instance (p) : (C.dRF p).Linear ℂ :=
  ⟨fun r _ ha => Tint.High.smul ha r⟩
instance (p) : (C.dRFbar p).Linear ℂ :=
  ⟨fun r _ ha => Tint.High.smul ha r⟩

lemma dRF_anti : Antitone C.dRF :=
  fun _ _ h _ ha => Tint.High.mono ha h

lemma dRF_top (h : p ≤ 0) : C.dRF p = ⊤ :=
  top_unique fun _ _ => C.leftTint.high_of_nonpos h _

lemma dRF_bot (h : ∀ x, C.cdim x < p) : C.dRF p = ⊥ :=
  bot_unique fun _ ha => C.dR_ext (funext fun x =>
    (C.J x).zero_of_high (High.apply ha x) (h x))

lemma dRF_eventually_bot : ∀ᶠ p in Filter.atTop, C.dRF p = ⊥ := by
  obtain ⟨n,h⟩ := C.cdim_bound
  filter_upwards [Filter.eventually_gt_atTop (n : ℤ)] with i hi
  exact C.dRF_bot fun x => lt_of_le_of_lt (by exact_mod_cast h x) hi

lemma dRF_mul {a b} (ha : a ∈ C.dRF p) (hb : b ∈ C.dRF q) :
    a*b ∈ C.dRF (p+q) :=
  Tint.High.mul ha hb

lemma dRF_pull (hf : C.Hol D f) {a} (ha : a ∈ D.dRF p) :
    C.dRPull D.toStage hf.smooth a ∈ C.dRF p :=
  High.pull ha hf

lemma dRBar_mem_dRF {a} : C.dRBar a ∈ C.dRF p ↔ a ∈ C.dRFbar p := by
  rw [mem_dRF', mem_dRFbar']
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · rw [← C.dRBar_dRBar a, ← C.dRBar_dRL,h _ hi,map_zero]
  · rw [← C.dRBar_dRR,h _ hi,map_zero]

lemma dRFbar_eq (p) : C.dRFbar p = (C.dRF p).comap C.dRBar :=
  DG.Sub.ext fun _ => C.dRBar_mem_dRF.symm

lemma dRL_d_high {a} (ha : a ∈ C.dRF p) :
    C.dRL.part p (C.dR.d a) = C.dRDelbar (C.dRL.part p a) :=
  C.dR_ext (High.left_d ha (C.dR_good _))

lemma dRL_d (p a) :
    C.dRL.part p (C.dR.d a) = C.dRDel (C.dRL.part (p-1) a) + C.dRDelbar (C.dRL.part p a) :=
  C.dR_ext (left_d (C.dR_good a) p)

/-- Dolbeault complex. Same carrier and grading as de Rham. -/
@[instance_reducible]
def dol : DG where
  carrier := C.dR
  d := C.dRDelbar.toAddMonoidHom
  part := C.dR.part
  d_d := C.dRDelbar_sq
  part_d i a := by simpa using (C.dRDelbar_part (i-1) a).symm
  part_part := C.dR.part_part
  sum_part := C.dR.sum_part

instance : Ring C.dol := (inferInstance : Ring C.dR)
instance : Algebra ℂ C.dol := (inferInstance : Algebra ℂ C.dR)
instance : Algebra ℝ C.dol := (inferInstance : Algebra ℝ C.dR)
instance : IsScalarTower ℝ ℂ C.dol := (inferInstance : IsScalarTower ℝ ℂ C.dR)

instance : Coe C.dol C.Form := ⟨Subtype.val⟩

instance : C.dol.Linear ℂ where
  d_smul := C.dRDelbar.map_smul
  part_smul i := (C.dRT.part i).map_smul

instance : C.dol.Linear ℝ where
  d_smul := (C.dRDelbar.restrictScalars ℝ).map_smul
  part_smul i := ((C.dRT.part i).restrictScalars ℝ).map_smul

lemma dol_d (a) : C.dol.d a = C.dRDelbar a := rfl
lemma dol_part (i a) : C.dol.part i a = C.dR.part i a := rfl
lemma dol_deg {a} : C.dol.Deg p a ↔ C.dR.Deg p a := Iff.rfl

lemma dol_odd (a) : C.dol.odd a = C.dR.odd a := by
  induction a using DG.induction with
  | deg _ _ h => exact h.odd.trans (C.dol_deg.mp h).odd.symm
  | add => rw [map_add]; erw [map_add]; congr 1

@[simp] lemma dol_d_val (a) : (C.dol.d a).val = C.delbar a.val := rfl
@[simp] lemma dol_part_val (i a) : (C.dol.part i a).val = C.part i a.val := rfl

def dolCup : C.dol.Pair C.dol C.dol :=
  .mk' (· * ·) add_mul mul_add (fun _ _ _ _ => C.dR_deg_mul)
    (fun a b => by rw [dol_odd]; exact C.dRDelbar_mul a b)

@[simp] lemma dolCup_apply (a b) : C.dolCup a b = a * b := rfl

lemma dolCup_bilinear : C.dolCup.Bilinear ℂ :=
  ⟨fun _ _ _ => smul_mul_assoc .., fun _ _ _ => mul_smul_comm ..⟩

def dolPull (hf : C.Hol D f) : D.dol.Hom C.dol :=
  .mkZero (C.dRPull D.toStage hf.smooth).toAddMonoidHom
    ((C.dRPull D.toStage hf.smooth).graded)
    (C.dRDelbar_pull D hf)

lemma dolPull_eq (hf : C.Hol D f) (a) :
    C.dolPull D hf a = C.dRPull D.toStage hf.smooth a := rfl
@[simp] lemma dolPull_val (hf : C.Hol D f) (a) :
    (C.dolPull D hf a).val = C.pull D.toStage f a.val := rfl
lemma dolPull_linear (hf : C.Hol D f) : (C.dolPull D hf).Linear ℂ :=
  C.dRPull_linear D.toStage hf.smooth

/-- Dolbeault column. -/
def dolLeft (p : ℤ) : C.dol.Sub where
  carrier := {a | C.dRL.Deg p a}
  zero_mem' := C.dRL.deg_zero p
  add_mem' := fun ha hb => Tint.Deg.add ha hb
  neg_mem' := fun ha => Tint.Deg.neg ha
  part_mem' := fun _ ha => C.dRBi.part_of_left ha
  d_mem' := fun _ ha => (C.dRDelbar_dRL _ _).symm.trans (congrArg _ ha)

instance (p) : (C.dolLeft p).Linear ℂ :=
  ⟨fun _ _ ha => Tint.Deg.smul ha _⟩

lemma mem_dolLeft {a} : a ∈ C.dolLeft p ↔ C.dRL.Deg p a := Iff.rfl
lemma mem_dolLeft_val {a} : a ∈ C.dolLeft p ↔ C.Left p a.val := C.dRL_deg

lemma dolLeft_mul {a b} (ha : a ∈ C.dolLeft p) (hb : b ∈ C.dolLeft q) :
    a*b ∈ C.dolLeft (p+q) :=
  Tint.Deg.mul ha hb

lemma dolLeft_pull (hf : C.Hol D f) {a} (ha : a ∈ D.dolLeft p) :
    C.dolPull D hf a ∈ C.dolLeft p :=
  (C.dRPull_dRL D hf _ _).symm.trans (congrArg _ ha)

def dolProj (p) : C.dol.Hom (C.dolLeft p).dg :=
  DG.Hom.codRestrict (A := C.dol) (B := C.dol)
    (.mkZero (C.dRL.part p).toAddMonoidHom
      (.of_part (fun _ _ => (C.dRL_part ..).symm))
      (C.dRDelbar_dRL p))
    _ (fun _ => C.dRL.deg_part ..)

lemma dolProj_val (p a) : (C.dolProj p a).val = C.dRL.part p a := rfl

lemma dolProj_ι (p a) : C.dolProj p ((C.dolLeft p).ι a) = a := Subtype.ext a.2

lemma dolProj_linear (p) : (C.dolProj p).Linear ℂ :=
  fun _ _ => Subtype.ext ((C.dRL.part _).map_smul ..)

/-- Projection to associated graded, viewed as Dolbeault column. -/
def dRFProj (p) : (C.dRF p).dg.Hom (C.dolLeft p).dg :=
  DG.Hom.codRestrict (B := C.dol)
    (.mkZero ((C.dRL.part p).toAddMonoidHom.comp (C.dRF p).ι.toAddMonoidHom)
      (.of_part (fun _ _ => (C.dRL_part ..).symm))
      (fun a => (C.dRL_d_high a.2).symm))
    _ (fun _ => C.dRL.deg_part ..)

lemma dRFProj_val (p a) : (C.dRFProj p a).val = C.dRL.part p a.val := rfl

lemma dRFProj_linear (p) : (C.dRFProj p).Linear ℂ :=
  fun r a => Subtype.ext ((C.dRL.part p).map_smul r a.val)

lemma dRFProj_surjective (p) : Function.Surjective (C.dRFProj p) :=
  fun a => ⟨⟨a.val,C.mem_dRF'.mpr (C.mem_dolLeft.mp a.2).high⟩, Subtype.ext a.2⟩

lemma dRFProj_zero (p a) : C.dRFProj p a = 0 ↔ a.val ∈ C.dRF (p+1) := by
  rw [Subtype.ext_iff,dRFProj_val,mem_dRF']
  exact ⟨(C.mem_dRF'.mp a.2).succ, fun h => h _ (by omega)⟩

/-- The other differential. -/
def dolDel : C.dol.Hom C.dol 1 where
  toAddMonoidHom := C.dRDel.toAddMonoidHom
  map_deg := .of_part fun i a => C.dR_ext (C.part_del i a.val)
  d_map a := by rw [tw_one]; exact C.dRDelbar_dRDel a

lemma dolDel_eq (a) : C.dolDel a = C.dRDel a := rfl
lemma dolDel_sq (a) : C.dolDel (C.dolDel a) = 0 := C.dRDel_sq a
lemma dolDel_pull (hf : C.Hol D f) (a) : C.dolDel (C.dolPull D hf a) =
    C.dolPull D hf (D.dolDel a) := C.dRDel_pull D hf a
lemma dolDel_linear : C.dolDel.Linear ℂ := C.dRDel.map_smul

def dolStep (p) : (C.dolLeft p).dg.Hom (C.dolLeft (p+1)).dg 1 :=
  C.dolDel.restrict _ _ fun _ ha =>
    (C.dRDel_dRL _ _).symm.trans (congrArg _ ha)

lemma dolStep_val (p a) : (C.dolStep p a).val = C.dRDel a.val := rfl
lemma dolStep_linear (p) : (C.dolStep p).Linear ℂ :=
  fun r a => Subtype.ext (C.dolDel_linear r a.val)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
