module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Bed
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.MonoScale

/-!
# Loom at a stage

Uniform nets of mixed packets. Reduction of the loom law to single
thread pairs (`Strung.law`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Loom
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {Ps : GoodSet} {Λ : Type*}

section
variable (l : Loom W Λ) (s : CombStage W Ps)

def view (B : Box) (w : ℝ) : Net Λ s.S.Cut where
  lo := ⊥
  hi := s.hi (l.obj B w)
  box A := s.sp (l.obj B w) ((l.net B w).box A)
  y i g x := s.sp (l.obj B w) ((l.net B w).y i g x)
  z i g x := s.sp (l.obj B w) ((l.net B w).z i g x)

def horiz (i : ℕ) (g : Λ) (x : ℝ) := s.sp l.Z (l.packZ i g x)

def warp (B : Box) (w : ℝ) (i : ℕ) := l.R.warp (l.packY i) B w

def weft (i : ℕ) (tag : Λ → Λ) : Weft s Λ := ⟨l.Z, fun g => l.horiz s i (tag g)⟩

structure Strung (Ps : GoodSet) (sh : Shape) : Prop where
  rf : l.R.PeriodRF Ps
  thread ⦃i⦄ : i ∈ sh.Y → l.R.Threaded Ps (sh.a i) (l.packY i)
  vertical (B w) : IsFanFam ⊥ (W.η.ob (l.R.S B w)).full sh.Y sh.a (fun i => l.packY i B w)
  bundle : W.Bundle l.Z
  horizontal (s : CombStage W Ps) : IsFanFam ⊥ (s.hi l.Z) sh.Z sh.c (l.horiz s)

end

namespace Strung

variable {l : Loom W Λ} {sh : Shape} (h : l.Strung Ps sh)
  (s : CombStage W Ps) (B : Box) (w : ℝ)

include h

theorem generic_horizontal : IsFanFam ⊥ (W.η.ob l.Z).full sh.Z sh.c l.packZ :=
  h.horizontal .gen

theorem bundle_obj : W.Bundle (l.obj B w) := (h.rf.bundle_S B w).mul h.bundle

theorem grid :
    (l.view s B w).toGrid = (l.R.loomBed B w).mixed s l.Z := by
  refine Grid.ext rfl rfl (funext fun A => ?_)
  exact s.sp_right (h.rf.loomBed_host w B A) h.bundle

theorem y {i} (hi : i ∈ sh.Y) (g x) :
    (l.warp B w i).pkt s g x * s.hi l.Z = (l.view s B w).y i g x :=
  (s.sp_right ⟨h.rf.bundle_S B w,((h.vertical B w).fan hi |>.mem g x).2⟩ h.bundle).symm

theorem z {i} (hi : i ∈ sh.Z) (g x) :
    s.hi (l.R.S B w) * l.horiz s i g x = (l.view s B w).z i g x :=
  (s.sp_left (h.rf.bundle_S B w) ⟨h.bundle,(h.generic_horizontal.fan hi |>.mem g x).2⟩).symm

theorem frame (p : Pairing Λ) {i : ℕ} (hi : i ∈ sh.Y) (hj : p.j i ∈ sh.Z) :
    (l.view s B w).frame p i =
      (l.warp B w i).frame (l.weft s (p.j i) (p.tag i)) :=
  Single.Frame.ext rfl rfl (congrArg Grid.box (h.grid s B w))
    (funext fun _ => funext fun _ => (h.y s B w hi ..).symm)
    (funext fun _ => funext fun _ => (h.z s B w hj ..).symm)

private theorem right_cyl :
    LatMapOn ⊥ (s.hi (l.R.S B w)) (l.view s B w).lo (l.view s B w).hi (· * s.hi l.Z) :=
  (s.scale_right (h.rf.bundle_S B w) h.bundle).toLatMapOn

private theorem left_cyl :
    LatMapOn ⊥ (s.hi l.Z) (l.view s B w).lo (l.view s B w).hi (s.hi (l.R.S B w) * ·) :=
  (s.scale_left (h.rf.bundle_S B w) h.bundle).toLatMapOn

theorem compatible {i j} (hi : i ∈ sh.Y) (hj : j ∈ sh.Z) :
    CompatibleFans (l.view s B w).lo (l.view s B w).hi (sh.a i) (sh.c j)
      ((l.view s B w).y i) ((l.view s B w).z j) :=
  .of_cylinder ((h.thread hi).fan s B w) ((h.horizontal s).fan hj)
    (h.right_cyl s B w) (h.left_cyl s B w) (h.y s B w hi) (h.z s B w hj)

variable [W.TorComplete] [Infinite Λ]

theorem warp_good {i} (hi : i ∈ sh.Y) : (l.warp B w i).Good Ps (sh.a i) :=
  (h.thread hi).good B w

theorem vertical_stage :
    IsFanFam ⊥ (s.hi (l.R.S B w)) sh.Y sh.a (fun i => (l.warp B w i).pkt s) :=
  (s.monoScale (h.rf.bundle_S B w)).isFanFam
    (.ofLen bot_le) (s.rank _).toIsStrictOn (h.vertical B w)
    (fun _ hi => (h.thread hi).fan s B w) (fun _ _ _ _ => rfl)

theorem fans :
    IsFanFam (l.view s B w).lo (l.view s B w).hi sh.axes sh.width (l.view s B w).packet := by
  have Y := (h.vertical_stage s B w).map (h.right_cyl s B w)
    (fun _ hi => h.y s B w hi)
  have Z := (h.horizontal s).map (h.left_cyl s B w)
    (fun _ hi => h.z s B w hi)
  refine ⟨bot_le,?_,?_⟩
  · rintro (i|i) <;> simp only [Shape.axes, Finset.mem_coe, Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum]
    · exact fun hi => Y.fan hi
    · exact fun hi => Z.fan hi
  · rintro (i|i) (j|j) hi hj ne <;>
      simp only [Shape.axes, Finset.mem_coe, Finset.inl_mem_disjSum,
        Finset.inr_mem_disjSum] at hi hj
    · exact Y.stable hi hj (ne ∘ congrArg _)
    · exact (h.compatible s B w hi hj).stable_right
    · exact (h.compatible s B w hj hi).stable_left
    · exact Z.stable hi hj (ne ∘ congrArg _)

theorem uniform :
    (l.view s B w).Uniform B sh s.q (s.d * l.mult) where
  grid := by
    rw [h.grid s B w]
    exact (h.rf.loomBed_good w B).mixed_basic s h.bundle
  fans := h.fans s B w
  stable A hA := by
    have mx : (l.R.loomBed B w).Good Ps := h.rf.loomBed_good w B
    have mem := (mx.mixed_basic s h.bundle).bound hA
    rw [h.grid s B w]
    refine ⟨mem,?_⟩
    rintro (i|i) hi <;>
      simp only [Shape.axes, Finset.mem_coe, Finset.inl_mem_disjSum,
        Finset.inr_mem_disjSum] at hi
    · exact ((h.vertical_stage s B w).fan hi).map_stable (f := (· * s.hi l.Z))
        (h.right_cyl s B w) (h.y s B w hi) ((h.warp_good B w hi).stable s hA)
    · exact ((h.horizontal s).fan hi).stable_cylinder_left
        (h.left_cyl s B w) (h.z s B w hi) (mx.box_le s A)
  isRank := s.rank _
  mass := by
    rw [h.grid s B w]
    exact (h.rf.loomBed_good w B).mixed_uniform s h.bundle

theorem law {p : Pairing Λ} (valid : p.Valid sh.Y sh.Z)
    (bij : ∀ i ∈ p.s, Function.Bijective (p.tag i))
    (single : ∀ s : CombStage W Ps, ∀ B w, ∀ i ∈ p.s,
      let v := l.warp B w i
      let z := l.weft s (p.j i) (p.tag i)
      (v.frame z).Law B s.q (v.mass s z.obj) (sh.a i) (sh.c (p.j i))) :
    l.Law Ps sh p := by
  have stage (s : CombStage W Ps) (B w) :
      (l.view s B w).Law B sh s.q (s.d * l.mult) p := by
    refine ⟨h.uniform s B w,valid,bij,?_⟩
    intro i hi
    rw [h.frame s B w p (valid.left hi) (valid.right i hi)]
    exact single s B w i hi
  refine ⟨fun B w => ?_, fun B w _ _ hp hd => stage (.loc _ _ hp hd) B w⟩
  rw [← one_mul l.mult]
  exact stage .gen B w

end Strung
end OAI.NumberTheory.BSD.RADCOM.Cones.Loom
