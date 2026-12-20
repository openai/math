module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Warp
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# Extending a horizontal thread

Horizontal isomorphisms and spectators transfer mixed frames by scale maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Sheet Arr Ob Cut

variable {W : Coh} [W.Here] {Ps : GoodSet} {Λ : Type*} {s : CombStage W Ps}
  {z z' : Weft s Λ} {a c : ℝ}

namespace Weft

def right (z : Weft s Λ) (B : W.C.Ob) : Weft s Λ :=
  ⟨z.obj * B, fun g x => z.pkt g x * s.hi B⟩

def left (B : W.C.Ob) (z : Weft s Λ) : Weft s Λ :=
  ⟨B * z.obj, fun g x => s.hi B * z.pkt g x⟩

theorem Good.right (hz : z.Good c) {B : W.C.Ob} (b : W.Bundle B) :
    (z.right B).Good c :=
  ⟨hz.bundle.mul b, hz.fan.map (s.scale_right hz.bundle b).toLatMapOn (fun _ _ => rfl)⟩

theorem Good.left (hz : z.Good c) {B : W.C.Ob} (b : W.Bundle B) :
    (z.left B).Good c :=
  ⟨b.mul hz.bundle, hz.fan.map (s.scale_left b hz.bundle).toLatMapOn (fun _ _ => rfl)⟩

structure IsIso (z z' : Weft s Λ) (f : s.S.Arr) : Prop where
  on : f :ₒ s.F.ob z.obj ⟶ s.F.ob z'.obj
  iso : f.Iso
  map (g x) : f.map (z.pkt g x) = z'.pkt g x

variable {f : s.S.Arr}

theorem Good.swap (hz : z.Good c) (B : W.C.Ob) :
    (z.right B).IsIso (z.left B) ((s.F.ob z.obj).swap (s.F.ob B)) where
  on := by
    change _ :ₒ s.F.ob (z.obj * B) ⟶ s.F.ob (B * z.obj)
    rw [s.ob_mul, s.ob_mul]
    exact ⟨src_swap ..,tgt_swap ..⟩
  iso := iso_swap ..
  map g x := map_swap_mul (hz.fan.mem g x).2 le_rfl

theorem Good.of_iso (hz : z.Good c) (i : z.IsIso z' f) (b : W.Bundle z'.obj) :
    z'.Good c :=
  ⟨b,hz.fan.map (i.iso.scaleOn_charge i.on s.q).toLatMapOn i.map⟩

theorem IsIso.mass (i : z.IsIso z' f) (b : LoomBed W)
    (a : W.Bundle z.obj) (a' : W.Bundle z'.obj) :
    b.mass s z'.obj = b.mass s z.obj := by
  have t := (i.iso.scaleOn_charge i.on s.q).monoScaleOn
  have e := t.scale (Set.right_mem_Icc.mpr bot_le)
  rw [t.hi, s.q_hi a', s.q_hi a, one_mul, sub_left_inj] at e
  unfold LoomBed.mass
  rw [mul_left_comm, e, mul_left_comm]

theorem right_mass (z : Weft s Λ) (b : LoomBed W) (B : W.C.Ob) :
    b.mass s (z.right B).obj = W.r B * b.mass s z.obj := by
  simp only [right, LoomBed.mass, W.r_mul]
  ring

end Weft

namespace Warp.Good
variable [W.TorComplete] {v : Warp W Λ} (h : v.Good Ps a)
include h

theorem transfer_iso (hz : z.Good c) {f} (i : z.IsIso z' f) :
    (v.frame z).Transfer (v.frame z') v.B s.q s.q (v.mass s z.obj) a c
      ((s.F.ob v.obj).id * f).map 1 := by
  have t := ((iso_id _).mul i.iso).scaleOn_charge (s.on_id_mul i.on v.obj) s.q
  have left {X} (u : X ≤ s.hi v.obj) :
      ((s.F.ob v.obj).id * f).map (X * s.hi z.obj) = X * s.hi z'.obj := by
    rw [map_mul_cut u (i.on.src ▸ le_rfl), map_id, inf_eq_left.mpr u,
      map_full i.on.src, i.iso.epi.im, i.on.tgt]
  refine ⟨h.regular hz,
    ⟨⟨t.lo,t.hi,fun _ _ => left (h.box_le s _)⟩,
     fun g x => left ((h.fan s).mem g x).2, ?_⟩,
    t, s.rank _⟩
  intro g x
  change ((s.F.ob v.obj).id * f).map (s.hi v.obj * z.pkt g x) = _
  rw [map_mul_cut (show s.hi v.obj ≤ _ from le_rfl)
      (i.on.src.symm ▸ (hz.fan.mem g x).2),
    map_id, inf_eq_left.mpr le_rfl, i.map]
  rfl

theorem law_iso (hz : z.Good c) {f} (i : z.IsIso z' f) (b : W.Bundle z'.obj)
    (l : (v.frame z).Law v.B s.q (v.mass s z.obj) a c) :
    (v.frame z').Law v.B s.q (v.mass s z'.obj) a c := by
  rw [i.mass _ hz.bundle b, ← one_mul (v.mass s z.obj)]
  exact (h.transfer_iso hz i).law l

theorem transfer_right (hz : z.Good c) {B : W.C.Ob} (b : W.Bundle B) :
    (v.frame z).Transfer (v.frame (z.right B)) v.B s.q s.q (v.mass s z.obj) a c
      (· * s.hi B) (W.r B) := by
  have t := s.scale_right (h.bundle.mul hz.bundle) b
  rw [mul_assoc v.obj z.obj B] at t
  have left (X) :
      X * s.hi z.obj * s.hi B = X * s.hi (z.obj * B) := by rw [mul_assoc, s.hi_mul]
  exact ⟨h.regular hz,
    ⟨⟨t.lo,t.hi,fun _ _ => left _⟩, fun _ _ => left _, fun _ _ => mul_assoc ..⟩,
    t, s.rank _⟩

theorem law_right (hz : z.Good c) {B : W.C.Ob} (b : W.Bundle B)
    (l : (v.frame z).Law v.B s.q (v.mass s z.obj) a c) :
    (v.frame (z.right B)).Law v.B s.q (v.mass s (z.right B).obj) a c := by
  rw [z.right_mass]
  exact (h.transfer_right hz b).law l

theorem transfer_left (hz : z.Good c) {B : W.C.Ob} (b : W.Bundle B) :
    ∃ f, (v.frame z).Transfer (v.frame (z.left B)) v.B s.q s.q (v.mass s z.obj) a c f (W.r B) := by
  have t := h.transfer_right hz b
  have t' := h.transfer_iso (hz.right b) (hz.swap B)
  have m := t'.scale.comp t.scale
  rw [one_mul] at m
  exact ⟨_, t.reg, {
    lo := m.lo
    hi := m.hi
    box _ hA := by rw [Function.comp_apply, t.carries.box hA, t'.carries.box hA]
    y _ _ := by rw [Function.comp_apply, t.carries.y, t'.carries.y]
    z _ _ := by rw [Function.comp_apply, t.carries.z, t'.carries.z]
  }, m, t'.target⟩

end Warp.Good
end OAI.NumberTheory.BSD.RADCOM.Cones
