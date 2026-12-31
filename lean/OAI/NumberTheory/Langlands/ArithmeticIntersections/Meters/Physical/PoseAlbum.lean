module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.Pose
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Album
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Multi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Listed

/-!
# The physical album
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} (d : DialWeight u.single)

abbrev agenda (u : Basis) (T : PlaceTower) := (script T).multi u.atlas

variable [VerticalSystem]

def shot (p : Nat.Primes) (x : Reading) (h : ℝ≥0) : Reel p x.lab :=
  fun j _ => j.ear.r.physical j.ear.e x Crest.sharp.σ j.m h

abbrev award (t w : PosReal) (x : Reading) (c : Crest) :
    Grant (slot u.single.loom (crown d) t (u.atlas w x.lab)) :=
  (d.drum t).shotPhys (K u w) x c

@[instance_reducible] def album (T : PlaceTower) : Album (crown d) (agenda u T) where
  sample i := Reel.photo u i.1 (pose i.2)
  shot p i h := Reel.photo u i.1 (shot p i.2 h)
  grant i t := award d t i.1 i.2 .sharp

variable [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow]

omit [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow] in
lemma wet (i t h) :
    gleam (crown d) t ((album d T).shot p i h) = ((album d T).grant i t).glimpse p h.val := by
  funext j; unfold gleam portrait Lantern.whirl Rollup; simp only [Wheel.mono_spin]; rfl

omit [PeriodAPI] [PacketAPI] [Digit.RowAPI] in
lemma shot_bright (x : Reading) (h) (j) : Bright (shot p x h j) :=
  fun _ => (ReadingGlow.reading j.ear.listener x .sharp).tame (Nat.cast_nonneg _) h.2

lemma funded : (album d T).Funded E sch where
  on := on d
  sample _ i := ⟨Reel.soft (.of_forall (pose_bright i.2)) _,pose_filed u i.2 _⟩
  shot _ i h := Reel.soft (.of_forall (shot_bright i.2 h)) _
  wet _ := wet d
  listed i t := (d.drum t).listed_shotPhys (K u i.1) i.2 .sharp
  illum i t := (d.drum t).illum_phys (K u i.1) (tendsto u i.1) i.2 .sharp E
  paid i t b h := by
    obtain ⟨_,⟨g,rfl⟩,rfl⟩ := h
    exact (d.drum t).paid_phys _ (tendsto u i.1) i.2 .sharp g E sch
  meter _ i z := by
    change Metered _ _ (Reel.photo u i.1 (pose i.2)) (Photo.fever _ (u.atlas i.1 i.2.D.lab) z)
      (i.1 * samples.sq i.2 - 2*z*(i.1 * samples.lon i.2) +
        z^2 * u.single.labScale.rate (u.atlas i.1 i.2.D.lab))
    rw [u.rate_atlas,← Reel.photo_fever]
    convert (pose_travel u i.2 z).meter d le_rfl i.1 using 1
    unfold rate
    ring

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
