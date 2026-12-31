module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model.Zoom
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Scale.Focus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model.Torque

/-! Standard skin and cubes. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space QC


open Laurent Laurent.Grid HTheory

variable (K : Type) [Field K] (d : ℕ)

abbrev world := Over.mk (base K d)

abbrev scene : Scene (world K d) where
  X := Over.mk (𝟙 _)
  B := Over.mk (π K d ≫ base K d)
  E := proj K d
  i := Over.homMk (i K d) rfl
  π := Over.homMk (π K d) rfl
  j := Over.homMk (j K d) rfl
  p := Over.homMk (p K d) rfl
  pb := pb K d

abbrev skin : Skin (Idx d) (scene K d).B where
  U _ := Y K d
  u l := slot K l.down

lemma deck : Deck (skin K d).fam where
  fin := inferInstanceAs (Finite (Idx d))
  op _ := open_slot _
  all x := by
    obtain ⟨k,h⟩ := ProjSpace.cover_chart _ (ptMap (touch K d) x)
    exact ⟨⟨k⟩,(pul (K:=K) k).range_ptMap.symm ▸
      (show x ∈ ptMap (touch K d) ⁻¹' Set.range _ from h)⟩

def frames : Gm.Frames (stamp K d).L (skin K d).fam where
  win k := Gm.Window.ofIso
    ((QC.pull (ratios K k.down)).mapIso (ProjSpace.chartIso (Y K d) k.down))

abbrev patch := (scene K d).patch (skin K d)

variable {d} {n : ℕ}

abbrev high (w : W d n) := (skin K d).cloth (scene K d).π w
abbrev low (w : W d n) := ((skin K d).pull (scene K d).j).cloth (scene K d).p w
abbrev gap (w : W d n) : low K w ⟶ high K w := (patch K d).obj w

abbrev goal (w : W d n) : high K w ⟶ world K d := (skin K d).land (scene K d).π w

variable {K} in
def v {w : W d n} (a : Die (high K w)) : Fin d → a.A :=
  coords a.toPlot (goal K w).left

lemma cube0 (w : W d 0) (a : Die (high K w)) : Forms.Cubic a.f (v a) ∅ :=
  cube a.toPlot _ (goal K w).left rfl ∅ (fun _ => Function.injective_id) (fun _ y =>
    iff_of_true ⟨y,rfl⟩ (by simp))

variable (w : W d (n+1))

abbrev who := (w 0).down
abbrev first : (high K w).left ⟶ Y K d := (skin K d).fam.π w 0
abbrev toB : (high K w).left ⟶ B K d := (skin K d).fam.base w

lemma toB_eq : toB K w = first K w ≫ slot K (who w) :=
  ((skin K d).fam.over w 0).symm

lemma goal_eq : (goal K w).left = first K w ≫ slot K (who w) ≫ π K d :=
  congrArg (· ≫ π K d) (toB_eq K w)

lemma first_over : first K w ≫ base K d = (high K w).hom :=
  (congrArg (· ≫ base K d) (goal_eq K w).symm).trans (Over.w (goal K w))

lemma hit {A : CommAlgCat.{0} ℤ} (x : (Y K d).obj A) :
    (∃ y, (first K w).app y = x) ↔ ∀ l ∈ support w \ {who w}, IsUnit (x.2 l) := by
  constructor
  · rintro ⟨y,rfl⟩ _ ⟨⟨m,rfl⟩,e⟩
    exact (slot_hit _ _ _).mp ⟨_,(y.property m).trans (y.property 0).symm⟩ e
  · intro h
    choose y e using fun j => (slot_hit (who w) (w j).down x).mpr
      (fun e => h _ ⟨⟨j,rfl⟩,e⟩)
    have := (open_slot (K:=K) (who w)).mono
    exact ⟨⟨(_,y),e⟩,app_injective (slot K (who w)) (e 0)⟩

lemma cube1 (a : Die (high K w)) :
    Forms.Cubic a.f (coords a.toPlot (first K w)) (support w \ {who w}) :=
  cube a.toPlot _ _ (first_over K w) _ (fun _ => by
    have : Mono (first K w) := ((deck K d).leg w 0).mono
    exact app_injective _) (fun _ => hit K w)

variable {K w} (a : Die (high K w))

def r (l : Fin d) : a.A :=
  if l = who w then 1 else coords a.toPlot (first K w) l

lemma v_eq (l) : v a l =
    ((ratios K (who w)).app ((first K w).app a.pt)).1.2 l := by
  unfold v; rw [goal_eq]; rfl

lemma v_self : v a (who w) = coords a.toPlot (first K w) (who w) :=
  (v_eq a _).trans (ratios_self ..)

lemma still : Still a.f (support w) (who w) (v a) (r a) where
  hj := ⟨0,rfl⟩
  eq l := by
    by_cases h : l = who w
    · rw [h,r,ite_eq_left rfl,mul_one]
    · rw [r,ite_eq_right h,v_self,v_eq,mul_comm]; exact (ite_eq_right h).symm
  rj := ite_eq_left rfl
  cubic := by
    have e : chartCoords (who w) (v a) (r a) = coords a.toPlot (first K w) := by
      funext l; by_cases h : l = who w
      · rw [chartCoords,ite_eq_left h,h,v_self]
      · rw [chartCoords,ite_eq_right h,r,ite_eq_right h]
    rw [e]; exact cube1 ..

lemma thread_res {X Y Z : Spc} (s : QIdeal.Stamp Z)
    {f : X ⟶ Z} {g : Y ⟶ Z} (e : Gm.Window s.L f)
    (r : Y ⟶ X) (w : r ≫ f = g) :
    Needle.thread s (e.res r w) = Gm.Func.pull r (Needle.thread s e) := by
  subst g; rfl

variable (K w) in
abbrev window : Gm.Window (stamp K d).L (toB K w) :=
  (frames K d).slice ((skin K d).fam.meetSlice w 0)

lemma frame : a.capture (Needle.thread (stamp K d) (window K w)) = v a (who w) := by
  unfold window Gm.Frames.slice
  rw [thread_res,v_eq]
  exact stamp_value _ (ratios_mem ..)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model
