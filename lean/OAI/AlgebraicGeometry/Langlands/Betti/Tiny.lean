module

public import OAI.AlgebraicGeometry.Langlands.Betti.Flight.Ball
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Cohom
public import OAI.AlgebraicGeometry.Langlands.Betti.Value

/-! Small neighborhoods with trivial cohomology. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory Form Function TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X] [TopologicalSpace Y] [PlotSpace Y]

lemma Flight.agree {f g : X → Y} (p : Flight f g) (hf : Holo f) (hg : Holo g) (i x) :
    pullH hf i x = pullH hg i x := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  rw [pullH_cls,pullH_cls]
  exact ((cls_eq ..).mpr ⟨_,p.d_path hf hg ha.closed⟩).symm

lemma Form.scalar_inj (x : X) : Injective (fun r : ℂ => r • (H X).one) := by
  intro a b e
  apply sub_eq_zero.mp
  have h : (a-b) • (1 : Form X) = 0 :=
    (cls_zero_iff (Cocycle.one.smul _)).mp (by rw [cls_smul Cocycle.one,sub_smul,sub_eq_zero]; exact e)
  have k := congrArg (valAt x) h
  rwa [map_smul,map_one,map_zero,smul_eq_mul,mul_one] at k

lemma Flight.tiny {x : X} (p : Flight (fun _ : X => x) id) : (H X).Point := by
  constructor
  · refine ⟨scalar_inj x, fun y => ?_⟩
    rw [← pullH_id y, ← p.agree (holo_const _) holo_id]
    obtain ⟨a,ha,rfl⟩ := exists_cls y
    refine ⟨valAt x a,?_⟩
    dsimp only
    rw [← cls_one, ← cls_smul Cocycle.one, pullH_cls]
    exact cls_congr (pull_const ..).symm
  · intro n hn
    have e (y : H X n) : y = 0 := by
      rw [← pullH_id y, ← p.agree (holo_const _) holo_id]
      obtain ⟨a,ha,rfl⟩ := exists_cls y
      rw [pullH_cls,← cls_zero X n]
      refine cls_congr ((proj_eq (ha.pull _).grade).symm.trans ?_)
      rw [pull_const,map_smul,proj_eq_zero one_mem_grade (by omega),smul_zero]
    exact ⟨fun y z => (e y).trans (e z).symm⟩

lemma Flight.tiny_inj {f : Y → X} (hf : Holo f) (y : Y) (hx : (H X).Point) (i) :
    Injective (pullH hf i) := by
  cases i with
  | zero =>
    intro a b
    obtain ⟨a,rfl⟩ := hx.1.2 a
    obtain ⟨b,rfl⟩ := hx.1.2 b
    rw [map_smul,map_smul,GAlg.Hom.map_one]
    intro e
    rw [scalar_inj y e]
  | succ i => exact fun _ _ _ => (hx.2 _ (by omega)).allEq ..

lemma Flight.tiny_surj {f : Y → X} (hf : Holo f) (hy : (H Y).Point) (i) :
    Surjective (pullH hf i) := by
  cases i with
  | zero =>
    intro a
    obtain ⟨a,rfl⟩ := hy.1.2 a
    exact ⟨a • (H X).one,by rw [map_smul,GAlg.Hom.map_one]⟩
  | succ i => exact fun _ => ⟨0,(hy.2 _ (by omega)).allEq ..⟩

lemma Flight.snd_iso {x : X} (p : Flight (fun _ : X => x) id) (i) :
    Bijective (pullH (holo_snd (X:=X) (Y:=Y)) i) := by
  have h : Holo (fun y : Y => (x,y)) := (holo_const x).prodMk holo_id
  refine bijective_iff_has_inverse.mpr ⟨pullH h i,fun y =>
    (pullH_comp' holo_snd h holo_id rfl y).trans (pullH_id _),fun y =>
    (pullH_comp ..).symm.trans ?_⟩
  exact (p.times.agree (h.comp holo_snd) holo_id _ y).trans (pullH_id _)

lemma Flight.two_iso {f : X → Y} (hf : Holo f) {g : Y → X} (hg : Holo g)
    (l : LeftInverse g f) (r : RightInverse g f) (i) :
    Bijective (pullH hf i) :=
  bijective_iff_has_inverse.mpr ⟨pullH hg i,
    fun y => (pullH_comp' hf hg holo_id (funext r) y).trans (pullH_id _),
    fun y => (pullH_comp' hg hf holo_id (funext l) y).trans (pullH_id _)⟩

end OAI.AlgebraicGeometry.Langlands.Betti
