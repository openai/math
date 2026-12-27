module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Recording raw forms as classes

`M.Holds a` means a raw form is good everywhere and is closed.
`M.record a` is its class then. Extended linearly to arbitrary raw forms;
this is convenient to reason about linear combinations as one can rewrite
inside `record` unconditionally.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (M : Stage X) (N : Stage Y)

structure Holds (a : M.Form) : Prop where
  good : ∀ x, M.Good a x
  d : M.d a = 0

lemma holds_val {x : M.dR} (h : M.dR.Cycle x) : M.Holds x.val :=
  ⟨x.2, M.dR_cycle.mp h⟩

variable {M N} {a b : M.Form}

@[expose] def Holds.form (ha : M.Holds a) : M.dR := ⟨a,ha.good⟩

@[simp] lemma Holds.val_form (ha : M.Holds a) : ha.form.val = a := rfl

lemma Holds.cycle (ha : M.Holds a) : M.dR.Cycle ha.form := M.dR_cycle.mpr ha.d

lemma Holds.add (ha : M.Holds a) (hb : M.Holds b) : M.Holds (a+b) :=
  M.holds_val (ha.cycle.add hb.cycle)

lemma Holds.neg (ha : M.Holds a) : M.Holds (-a) :=
  M.holds_val ha.cycle.neg

lemma Holds.sub (ha : M.Holds a) (hb : M.Holds b) : M.Holds (a-b) :=
  M.holds_val (ha.cycle.sub hb.cycle)

lemma Holds.smul (ha : M.Holds a) (c : ℂ) : M.Holds (c • a) :=
  M.holds_val (ha.cycle.smul c)

lemma Holds.part (ha : M.Holds a) (i) : M.Holds (M.part i a) :=
  M.holds_val (ha.cycle.part i)

lemma Holds.bar (ha : M.Holds a) : M.Holds (M.bar a) :=
  M.holds_val (M.dRBar.cycle ha.cycle)

lemma Holds.mul (ha : M.Holds a) (hb : M.Holds b) : M.Holds (a*b) :=
  M.holds_val (M.dRCup.cycle ha.cycle hb.cycle)

lemma Holds.pull (ha : M.Holds a) {f} (hf : N.Smooth M f) : N.Holds (N.pull M f a) :=
  N.holds_val ((N.dRPull M hf).cycle ha.cycle)

variable (M)

@[simp] lemma holds_zero : M.Holds 0 := M.holds_val (DG.cycle_zero _)
@[simp] lemma holds_one : M.Holds 1 := M.holds_val M.dR_cycle_one

lemma holds_d (ha : ∀ x, M.Good a x) : M.Holds (M.d a) :=
  M.holds_val (M.dR.cycle_d ⟨a,ha⟩)

lemma holds_sum {ι : Type*} {s : Finset ι} {f : ι → M.Form} (h : ∀ i ∈ s, M.Holds (f i)) :
    M.Holds (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Holds.add) M.holds_zero h

private theorem exists_record : ∃ f : M.Form →ₗ[ℂ] M.dR.H,
    ∀ (x : M.dR) (h : M.dR.Cycle x), f x.val = M.dR.cl x h := by
  let i : M.dR.cycles.dg →ₗ[ℂ] M.Form :=
    ⟨⟨fun x => x.val.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective <|
    LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext (Subtype.ext h))
  refine ⟨(M.dR.classMap_linear ℂ).map.comp g, fun x hx => ?_⟩
  exact congrArg M.dR.classMap (DFunLike.congr_fun hg ⟨x,hx⟩)

/-- Cohomology class (arbitrary linear extension from forms satisfying `Holds`). -/
noncomputable def record : M.Form →ₗ[ℂ] M.dR.H :=
  M.exists_record.choose

lemma record_val {x : M.dR} (h : M.dR.Cycle x) :
    M.record x.val = M.dR.cl x h :=
  M.exists_record.choose_spec x h

lemma record_d (ha : ∀ x, M.Good a x) : M.record (M.d a) = 0 :=
  (M.record_val (M.dR.cycle_d ⟨a,ha⟩)).trans (M.dR.cl_d _)

lemma record_cl (ha : M.Holds a) :
    M.record a = M.dR.cl ha.form ha.cycle :=
  M.record_val ha.cycle

lemma record_deg (ha : M.Holds a) {i} (hd : M.Deg i a) :
    M.dR.H.Deg i (M.record a) := by
  rw [M.record_cl ha]
  exact (M.dR_deg.mpr hd).cl ha.cycle

lemma record_one : M.record 1 = M.dR.cl 1 M.dR_cycle_one :=
  M.record_val M.dR_cycle_one

lemma record_part (ha : M.Holds a) (i) :
    M.record (M.part i a) = M.dR.H.part i (M.record a) := by
  rw [M.record_cl ha, DG.part_cl]
  exact M.record_val (ha.cycle.part i)

lemma record_mul (ha : M.Holds a) (hb : M.Holds b) :
    M.record (a*b) = M.dRCup.H (M.record a) (M.record b) := by
  rw [M.record_cl ha, M.record_cl hb, DG.Pair.H_cl]
  exact M.record_val (M.dRCup.cycle ha.cycle hb.cycle)

lemma record_bar (ha : M.Holds a) :
    M.record (M.bar a) = M.dRBar.H (M.record a) := by
  rw [M.record_cl ha, DG.Hom.H_cl]
  exact M.record_val (M.dRBar.cycle ha.cycle)

lemma record_pull {b : N.Form} (hb : N.Holds b) {f} (hf : M.Smooth N f) :
    M.record (M.pull N f b) = (M.dRPull N hf).H (N.record b) := by
  rw [N.record_cl hb, DG.Hom.H_cl]
  exact M.record_val ((M.dRPull N hf).cycle hb.cycle)

lemma record_eq_zero_iff (ha : M.Holds a) :
    M.record a = 0 ↔ ∃ b, (∀ x, M.Good b x) ∧ M.d b = a := by
  rw [M.record_cl ha, DG.cl_eq_zero]
  exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,congrArg Subtype.val e⟩,
    fun ⟨b,h,e⟩ => ⟨⟨b,h⟩,Subtype.ext e⟩⟩

lemma record_rep (x : M.dR.H) : ∃ a, M.Holds a ∧ M.record a = x := by
  obtain ⟨b,h,rfl⟩ := M.dR.exists_cl x
  exact ⟨_, M.holds_val h, M.record_val h⟩

lemma record_rep_deg {x : M.dR.H} {i} (h : M.dR.H.Deg i x) :
    ∃ a, M.Holds a ∧ M.Deg i a ∧ M.record a = x := by
  obtain ⟨b,hb,d,rfl⟩ := h.exists_cl
  exact ⟨_, M.holds_val hb, M.dR_deg.mp d, M.record_val hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
