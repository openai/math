module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DeRham
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Const

/-!
# The de Rham unit

Constant sheaf into smooth forms, and evaluation of germs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (M : Stage X) (N : Stage Y) {f : X → Y}

/-- Map of constants into smooth forms. -/
def deRhamUnit : (Sheaf.constant X ℂ).Hom M.deRham :=
  M.deRham.point ℂ (M.dRToΓ 1) (M.dRToΓ.graded M.dR_deg_one)
    (M.dRToΓ.cycle M.dR_cycle_one)

lemma deRhamUnit_linear : M.deRhamUnit.Linear ℂ :=
  Sheaf.point_linear _ _ _ _ _

lemma deRhamUnit_smul (x) (c : ℂ) :
    M.deRhamUnit x c = c • M.germ x 1 := Sheaf.point_apply ..

lemma deRhamUnit_germ (x) (c : ℂ) :
    M.deRhamUnit x c = M.germ x (c • 1) :=
  (M.deRhamUnit_smul x c).trans (M.pre.germ_smul M.good_one c).symm

lemma deRhamUnit_Γ_unit :
    M.deRhamUnit.Γ (Sheaf.unit X ℂ) = M.dRToΓ 1 :=
  Sheaf.point_Γ_unit ..

lemma deRhamUnit_pull (hf : M.Smooth N f) :
    (M.deRhamPull N hf).comp N.deRhamUnit =
      M.deRhamUnit.comp (Sheaf.constantMove ℂ hf.cmap) := by
  ext x c
  change M.deRhamPull N hf x (N.deRhamUnit (f x) c) = M.deRhamUnit x c
  change ℂ at c
  rw [deRhamUnit_germ,deRhamUnit_germ,M.deRhamPull_germ N hf (N.good_one.smul _),
    map_smul,map_one]

lemma deRhamUnit_bar (x) (c : ℂ) :
    M.deRhamBar x (M.deRhamUnit x c) = M.deRhamUnit x (starRingEnd ℂ c) := by
  rw [deRhamUnit_germ,deRhamUnit_germ,M.deRhamBar_germ (M.good_one.smul _),bar_smul,map_one]

lemma deRhamUnit_cup_left (x) (c : ℂ) (a) :
    M.deRhamCup x (M.deRhamUnit x c) a = c • a := by
  rw [deRhamUnit_smul,(M.deRhamCup_bilinear x).smul_left,deRhamCup_one_left]

lemma deRhamUnit_cup_right (x a) (c : ℂ) :
    M.deRhamCup x a (M.deRhamUnit x c) = c • a := by
  rw [deRhamUnit_smul,(M.deRhamCup_bilinear x).smul_right,deRhamCup_one_right]

lemma deRhamUnit_cup (x c d) :
    M.deRhamUnit x (Sheaf.mulPair X ℂ x c d) =
      M.deRhamCup x (M.deRhamUnit x c) (M.deRhamUnit x d) := by
  rw [deRhamUnit_cup_left]
  exact M.deRhamUnit_linear x (c : ℂ) d

/-- Value of a germ. -/
def germValue (x : X) : M.deRham.stalk x →+ Blade (M.Tx x) :=
  M.pre.descAdd x (fun a => a x) (fun _ _ _ _ => rfl) (fun _ h => (M.pre_null.mp h).eq)

variable {x : X} {a : M.Form}

lemma germValue_germ (ha : M.Good a x) : M.germValue x (M.germ x a) = a x :=
  Pre.descAdd_germ _ _ ha

lemma germValue_smul (x) (c : ℂ) (z) : M.germValue x (c • z) = c • M.germValue x z := by
  obtain ⟨u,h,rfl⟩ := M.exists_germ z
  rw [← M.pre.germ_smul h,germValue_germ _ (h.smul _),germValue_germ _ h]
  rfl

lemma germValue_part (x i z) :
    M.germValue x ((M.deRham.stalk x).part i z) = Blade.part i (M.germValue x z) := by
  obtain ⟨u,h,rfl⟩ := M.exists_germ z
  rw [M.part_germ h,germValue_germ _ (h.part _),germValue_germ _ h,part_apply]

lemma germValue_cup (x z w) :
    M.germValue x (M.deRhamCup x z w) = M.germValue x z * M.germValue x w := by
  obtain ⟨u,h,rfl⟩ := M.exists_germ z
  obtain ⟨v,k,rfl⟩ := M.exists_germ w
  rw [M.deRhamCup_germ h k,germValue_germ _ (h.mul k),germValue_germ _ h,germValue_germ _ k]
  rfl

lemma germValue_unit (x) (c : ℂ) :
    M.germValue x (M.deRhamUnit x c) = c • 1 := by
  rw [deRhamUnit_germ,germValue_germ _ (M.good_one.smul _)]
  rfl

lemma germValue_bar (x z) :
    M.germValue x (M.deRhamBar x z) = Blade.bar (M.germValue x z) := by
  obtain ⟨u,h,rfl⟩ := M.exists_germ z
  rw [M.deRhamBar_germ h,germValue_germ _ h.bar,germValue_germ _ h,bar_apply]

lemma germValue_pull (hf : M.Smooth N f) (x z) :
    M.germValue x (M.deRhamPull N hf x z) =
    Blade.pull (M.D N f x) (N.germValue (f x) z) := by
  obtain ⟨u,h,rfl⟩ := N.exists_germ z
  change N.Good u (f x) at h
  rw [M.deRhamPull_germ N hf h,germValue_germ _ (h.pull (hf x)),germValue_germ _ h,pull_apply]

open Filter Topology

lemma good_germValue {s} (hs : M.deRham.Good x s) :
    M.Good (fun y => M.germValue y (s y)) x ∧
    M.germ x (fun y => M.germValue y (s y)) = s x := by
  obtain ⟨u,h,e⟩ := M.pre.sheaf_good.mp hs
  have k : M.Agree x (fun y => M.germValue y (s y)) u := by
    filter_upwards [h.eventually,e] with y hy ey
    rw [← ey,M.germValue_germ hy]
  exact ⟨Good.congr h k.symm,k.germ.trans e.self_of_nhds⟩

/-- Augmentation of the stalk by scalar value (not a sheaf map). -/
def germEval (x : X) : (M.deRham.stalk x).Hom (DG.single ℂ) :=
  .mkZero (Blade.scalar.toLinearMap.toAddMonoidHom.comp (M.germValue x))
    (.of_part (fun i z => by
      change (DG.single ℂ).part i (Blade.scalar _) = Blade.scalar _
      rw [germValue_part, Blade.scalar_part]
      by_cases h : i = 0 <;> simp [DG.single,h]))
    (fun z => by
      obtain ⟨u,h,rfl⟩ := M.exists_germ z
      change (0:ℂ) = Blade.scalar _
      rw [M.d_germ h,M.germValue_germ h.d,← scalar_apply,M.scalar_d]
      rfl)

lemma germEval_apply (x z) :
    M.germEval x z = Blade.scalar (M.germValue x z) := rfl

lemma germEval_germ (ha : M.Good a x) : M.germEval x (M.germ x a) = M.scalar a x := by
  rw [germEval_apply,M.germValue_germ ha,scalar_apply]

lemma germEval_linear (x) : (M.germEval x).Linear ℂ := by
  intro c z
  rw [germEval_apply,germValue_smul,map_smul,germEval_apply]; rfl

lemma germEval_unit (x c) : M.germEval x (M.deRhamUnit x c) = c := by
  rw [germEval_apply,germValue_unit,map_smul,map_one]
  change ℂ at c
  exact mul_one c

lemma deRhamUnit_injective : M.deRhamUnit.Injective :=
  fun x => (Function.LeftInverse.injective (M.germEval_unit x))

lemma germEval_pull (hf : M.Smooth N f) (x z) :
    M.germEval x (M.deRhamPull N hf x z) = N.germEval (f x) z := by
  rw [germEval_apply,germValue_pull,Blade.scalar_pull,germEval_apply]

lemma deRhamPull_const (y : Y) (x z) :
    M.deRhamPull N (M.smooth_const N (c := y)) x z = M.deRhamUnit x (N.germEval y z) := by
  obtain ⟨u,h,rfl⟩ := N.exists_germ z
  rw [M.deRhamPull_germ N (M.smooth_const N (c := y)) h,N.germEval_germ h,pull_const,deRhamUnit_germ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
