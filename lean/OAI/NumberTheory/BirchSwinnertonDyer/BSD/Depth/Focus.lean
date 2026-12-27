module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Taylor

/-! # Focusing from entire to disk-local

Given a holomorphic map `g : D → ℂ`, apply substitution to a
sufficiently large target disk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.P3.Germ Filter Topology BSD.P3.ArcCat

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {A B : C} {X Y : DSeq (Formal C)}
  {f : Series A B} {F : Mat X Y}

namespace Lv

variable (C) in
@[instance_reducible]
def onDisk (r : ℝ) : Entire C ⥤ LSeries C r where
  obj X := ⟨X.base⟩
  map f := ⟨_,.of_entire f.isEntire⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
@[instance_reducible]
def onDiskCat (r : ℝ) : EntCat C ⥤ LCat C r where
  obj X := ⟨X.seq⟩
  map f := ⟨f.mat, by
    obtain ⟨_,h⟩ := f.ebound
    exact DBound.isPropagator (DWt.toLocal h r)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (r) : (onDisk C r).Additive where map_add := rfl
instance (r) : (onDiskCat C r).Additive where map_add := rfl

/-- A holomorphic map from a disk to the plane. -/
structure Hol (D : Disk) where
  fn : ℂ → ℂ
  anal : AnalyticOnNhd ℂ fn D.set

namespace Hol

variable {D E : Disk}

instance : CoeFun (Hol D) (fun _ => ℂ → ℂ) := ⟨fn⟩

def self (D : Disk) : Hol D :=
  ⟨_, analyticOnNhd_id⟩

def comp (g : Hol E) (h : Travel D E) : Hol D :=
  ⟨g ∘ h, g.anal.comp h.anal h.maps⟩

variable (g : Hol D)

/-- Target disk centered at the center value. -/
def target : Disk where
  c := g D.c
  r := Metric.diam (g.fn '' D.set)
  nonneg := Metric.diam_nonneg

def travel : Travel D g.target where
  fn := g.fn
  anal := g.anal
  maps _ hz := Disk.mem.mpr (Metric.dist_le_diam_of_mem
    (D.compact.image_of_continuousOn g.anal.continuousOn).isBounded
    (Set.mem_image_of_mem _ hz) (Set.mem_image_of_mem _ D.center_mem))

variable [Linear ℂ C] [CostLinear ℂ C]

def focus (f : Series A B) : Series A B :=
  g.travel.pull (Formal.center f (g D.c) 1)

omit [CostLinear ℂ C] in
theorem focus_eq (f : Series A B) :
    g.focus f = substTaylor g.fn D.c (Formal.center f (g D.c) 1) := by
  ext n : 1
  have e (k) : g.travel.zeta k n = tcoef g.fn D.c k n := rfl
  rw [focus, Travel.pull, tsum_eq_sum (s := Finset.range (n+1))]
  · rfl
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [e, tcoef_vanish (g.anal _ D.center_mem) (by omega), zero_smul]

theorem local_focus (h : IsEntire f) : IsLocal D.r (g.focus f) :=
  (IsLocal.of_entire (h.center _ 1)).pull _

omit [CostLinear ℂ C] in
@[simp] theorem focus_const (f : A ⟶ B) :
    g.focus (Formal.const f) = Formal.const f := by
  rw [focus,Formal.center_const,Travel.pull_const]

theorem run_focus (h : IsEntire f) {z} (hz : z ∈ D.set) :
    ∀ᶠ y in 𝓝 z, run D (g.focus f) y = Formal.eval f (g y) := by
  filter_upwards [(IsLocal.of_entire (h.center (g D.c) 1)).run_pull g.travel hz] with y e
  rw [focus,e,run,h.eval_center]
  simp [travel,target]

theorem focus_self (h : IsEntire f) :
    (self D).focus f = Formal.center f D.c 1 := by
  apply ((self D).local_focus h).run_ext (.of_entire (h.center D.c 1))
  filter_upwards [(self D).run_focus h D.center_mem] with y e
  rw [e,run,h.eval_center]
  simp [self]

theorem focus_comp (h : IsEntire f) (j : Travel E D) :
    (g.comp j).focus f = j.pull (g.focus f) := by
  apply ((g.comp j).local_focus h).run_ext ((g.local_focus h).pull j)
  filter_upwards [(g.comp j).run_focus h E.center_mem,
    (g.local_focus h).run_pull j E.center_mem,
    (j.anal _ E.center_mem).continuousAt.eventually
      (g.run_focus h (j.maps E.center_mem))] with y e e' e''
  rw [e,e',e'']
  rfl

variable (C) in
abbrev cone : Entire C ⥤ LSeries C D.r :=
  Entire.center (g D.c) 1 ⋙ onDisk C g.target.r ⋙ g.travel.substitute C

variable (C) in
abbrev coneCat : EntCat C ⥤ LCat C D.r :=
  EntCat.center (g D.c) 1 ⋙ onDiskCat C g.target.r ⋙ g.travel.substituteCat C

end Hol
end Lv

open Lv
variable {D : Disk} [Linear ℂ C] [CostLinear ℂ C]

def Mat.focus (F : Mat X Y) (g : Hol D) : Mat X Y :=
  .of fun y x => g.focus (F y x)

theorem DBound.focus {l} (h : EBound l F) (g : Hol D) :
    LBound D.r l (F.focus g) :=
  (DWt.toLocal (h.center (g D.c) 1) g.target.r).walk g.travel

theorem Lv.Hol.cone_series (g : Hol D) {X Y : Entire C} (f : X ⟶ Y) :
    ((g.cone C).map f).series = g.focus f.series := rfl

theorem Lv.Hol.cone_mat (g : Hol D) {X Y : EntCat C} (f : X ⟶ Y) :
    ((g.coneCat C).map f).mat = f.mat.focus g := rfl

theorem Emits.focus [HasTower C] [Linear ℝ C] [TowerCost C]
    {p q} {f : X.tower ⟶ Y.tower} (h : Emits F p q f) (hf : IsEntire f) (g : Hol D) :
    Emits (F.focus g) p q (g.focus f) :=
  (h.center hf (g D.c) 1).walk (.of_entire (hf.center _ _)) g.travel

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
