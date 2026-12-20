module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Stage
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Regular
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.MonoScale

/-!
# Single threads for the mixed loom

* Vertical: `Warp`. A grid on a vertical object and one packet family
  (all generic).
* Horizontal: `Weft`. One packet family on a horizontal object. Given
  at a fixed stage (generic or local).
* `Warp.frame`: the mixed single pair frame, at that fixed stage. The
  vertical data are specialized to that stage.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

structure LoomBed (W : Coh) where
  B : Box
  ρ : ℝ
  obj : W.C.Ob
  cut : Box → W.G.Cut

structure Warp (W : Coh) (Λ : Type*) extends LoomBed W where
  vert : Λ → ℝ → W.G.Cut

variable {W : Coh} {Ps : GoodSet}

structure Weft (s : CombStage W Ps) (Λ : Type*) where
  obj : W.C.Ob
  pkt : Λ → ℝ → s.S.Cut

open Sheet
variable [W.Here] {Λ : Type*}

namespace LoomBed
variable (b : LoomBed W)

def grid (s : CombStage W Ps) : Grid s.S.Cut where
  lo := ⊥
  hi := s.hi b.obj
  box A := s.sp b.obj (b.cut A)

def mixed (s : CombStage W Ps) (Z : W.C.Ob) : Grid s.S.Cut where
  lo := ⊥
  hi := s.hi (b.obj * Z)
  box A := (b.grid s).box A * s.hi Z

def mass (s : CombStage W Ps) (Z : W.C.Ob) : ℝ :=
  s.d * (b.ρ * W.r Z)

structure Good (Ps : GoodSet) : Prop where
  bundle : W.Bundle b.obj
  host (A : Box) : W.Host b.obj (b.cut A)
  basic (s : CombStage W Ps) : (b.grid s).Basic b.B
  uniform (s : CombStage W Ps) : (b.grid s).Uniform b.B s.q (s.d * b.ρ)

theorem carries (s : CombStage W Ps) (Z : W.C.Ob) :
    (b.grid s).Carries (b.mixed s Z) b.B (· * s.hi Z) :=
  ⟨Cut.bot_mul_cut _, (s.hi_mul ..).symm, fun _ _ => rfl⟩

namespace Good
variable {b} (h : b.Good Ps)
include h

theorem mixed_basic (s : CombStage W Ps) {Z : W.C.Ob} (z : W.Bundle Z) :
    (b.mixed s Z).Basic b.B :=
  (h.basic s).map (b.carries s Z) (s.scale_right h.bundle z).toLatMapOn

theorem mixed_uniform (s : CombStage W Ps) {Z : W.C.Ob} (z : W.Bundle Z) :
    (b.mixed s Z).Uniform b.B s.q (b.mass s Z) := by
  rw [mass, ← mul_assoc, mul_comm]
  exact (h.uniform s).map (h.basic s) (b.carries s Z) (s.scale_right h.bundle z)

theorem box_le (s : CombStage W Ps) (A : Box) :
    (b.grid s).box A ≤ s.hi b.obj :=
  s.sp_le (h.host A)

end Good
end LoomBed

namespace Weft

structure Good {s : CombStage W Ps} (z : Weft s Λ) (c : ℝ) : Prop where
  bundle : W.Bundle z.obj
  fan : IsFan ⊥ (s.hi z.obj) c z.pkt

end Weft

namespace Warp

variable (v : Warp W Λ)

def pkt (s : CombStage W Ps) (g : Λ) (x : ℝ) := s.sp v.obj (v.vert g x)

def frame {s : CombStage W Ps} (z : Weft s Λ) : Single.Frame Λ s.S.Cut where
  toGrid := v.mixed s z.obj
  y g x := v.pkt s g x * s.hi z.obj
  z g x := s.hi v.obj * z.pkt g x

theorem slab_vert {s : CombStage W Ps} (z : Weft s Λ) (g : Λ) (x : ℝ) (A : Box) :
    (v.frame z).slab .vert g x A =
      ((v.grid s).box A ⊔ v.pkt s g x) * s.hi z.obj :=
  (Cut.sup_mul_cut ..).symm

structure Good (Ps : GoodSet) (a : ℝ) : Prop extends v.toLoomBed.Good Ps where
  fan (s : CombStage W Ps) : IsFan ⊥ (s.hi v.obj) a (v.pkt s)
  stable (s : CombStage W Ps) ⦃A : Box⦄ : A ≤ v.B →
    FanStable ⊥ (s.hi v.obj) a (v.pkt s) ((v.grid s).box A)

namespace Good
variable {v} {a : ℝ} (h : v.Good Ps a)
include h

theorem fan_vert : IsFan ⊥ (W.η.ob v.obj).full a v.vert :=
  h.fan .gen

theorem stable_vert {A : Box} (hA : A ≤ v.B) :
    FanStable ⊥ (W.η.ob v.obj).full a v.vert (v.cut A) :=
  h.stable .gen hA

theorem host_vert (g x) : W.Host v.obj (v.vert g x) :=
  ⟨h.bundle,(h.fan_vert.mem g x).2⟩

theorem host_slab (A g x) : W.Host v.obj (v.cut A ⊔ v.vert g x) :=
  ⟨h.bundle,sup_le (h.host A).le (h.host_vert g x).le⟩

variable [W.TorComplete]

theorem sup_vert [Infinite Λ] (s : CombStage W Ps) {A : Box} (hA : A ≤ v.B) (g x) :
    s.sp v.obj (v.cut A ⊔ v.vert g x) = (v.grid s).box A ⊔ v.pkt s g x :=
  (s.monoScale h.bundle).sup_packet (.ofLen bot_le) (s.rank _).toIsStrictOn
    h.fan_vert (h.fan s) (fun _ _ => rfl) (h.stable_vert hA) g x

variable {s : CombStage W Ps}

theorem regular {z : Weft s Λ} {c} (hz : z.Good c) :
    (v.frame z).Regular v.B s.q (v.mass s z.obj) a c where
  grid := h.mixed_basic s hz.bundle
  isRank := s.rank _
  mass := h.mixed_uniform s hz.bundle
  fans := CompatibleFans.of_cylinder (h.fan s) hz.fan
    (s.scale_right h.bundle hz.bundle).toLatMapOn
    (s.scale_left h.bundle hz.bundle).toLatMapOn
    (fun _ _ => rfl) (fun _ _ => rfl)
  stable_y _ hA := (h.fan s).map_stable (f := (· * s.hi z.obj))
    (s.scale_right h.bundle hz.bundle).toLatMapOn (fun _ _ => rfl) (h.stable s hA)
  stable_z _ _ := hz.fan.stable_cylinder_left
    (s.scale_left h.bundle hz.bundle).toLatMapOn (fun _ _ => rfl) (h.box_le s _)

theorem rect [Infinite Λ] (z : Weft s Λ) (g x t)
    {A : Box} (hA : A ≤ v.B) :
    (v.frame z).rect g x t A =
      s.sp v.obj (v.cut A ⊔ v.vert g x) * s.hi z.obj ⊔ s.hi v.obj * z.pkt g t := by
  rw [h.sup_vert s hA, Cut.sup_mul_cut]
  rfl

end Good
end Warp

end OAI.NumberTheory.BSD.RADCOM.Cones
