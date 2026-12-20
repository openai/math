module

public import OAI.NumberTheory.BSD.C14.Register.API
public import OAI.NumberTheory.BSD.C14.Register.BlockEmbed

/-!
# Direct decompositions through frames
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Frames.Generic

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {S T : Sites A} {X Y : A.G.Obj} (f : F.Generic X S)
  {ι : Type*} [Fintype ι]

/-- Send a direct decomposition to the bank. -/
def sendBlocks (b : Blocks X.DCut ι) : Blocks F.B.L ι :=
  f.send_embed.blocks b

@[simp] theorem block_sendBlocks (b) (i : ι) :
    (f.sendBlocks b).block i = f.send (b.block i) := rfl

theorem sendBlocks_here (b) (i : ι) : F.B.Here S ((f.sendBlocks b).block i) :=
  f.send_here _

theorem sendBlocks_injective : Function.Injective (f.sendBlocks (ι := ι)) :=
  f.send_embed.blocks_injective (inv_pos.mpr f.pos)

theorem sendBlocks_eq_iff {b} {b' : Blocks F.B.L ι} :
    f.sendBlocks b = b' ↔ ∀ i, f.send (b.block i) = b'.block i :=
  f.send_embed.blocks_eq_iff b

@[simp] theorem sendBlocks_eq_sendBlocks {b b' : Blocks X.DCut ι} :
    f.sendBlocks b = f.sendBlocks b' ↔ b = b' :=
  f.sendBlocks_injective.eq_iff

theorem exists_sendBlocks {b : Blocks F.B.L ι}
    (h : ∀ i, F.B.Here S (b.block i)) : ∃ b₀, f.sendBlocks b₀ = b :=
  f.send_embed.exists_blocks (inv_pos.mpr f.pos) (fun i => f.exists_send (h i))


theorem choose_block (b : Blocks F.B.L ι) (h : ∀ i, F.B.Here S (b.block i)) :
    (f.exists_sendBlocks h).choose.block = (fun i => f.back (b.block i)) := by
  funext i
  rw [← f.send_eq_send, f.send_back (h i)]
  exact f.sendBlocks_eq_iff.mp (f.exists_sendBlocks h).choose_spec i

/-- Recover the direct decomposition on a frame. -/
def unBlocks (b : Blocks F.B.L ι) (h : ∀ i, F.B.Here S (b.block i)) : Blocks X.DCut ι where
  block i := f.back (b.block i)
  cover := by rw [← f.choose_block b h, Blocks.cover]
  mass := by
    change ∑ i, len ((fun j => f.back (b.block j)) i) = _
    rw [← f.choose_block b h, Blocks.mass]

@[simp] theorem block_unBlocks (b : Blocks F.B.L ι) (h) (i) :
    (f.unBlocks b h).block i = f.back (b.block i) := rfl

@[simp] theorem sendBlocks_unBlocks (b : Blocks F.B.L ι) (h) :
    f.sendBlocks (f.unBlocks b h) = b :=
  f.sendBlocks_eq_iff.mpr fun i => f.send_back (h i)

@[simp] theorem unBlocks_sendBlocks (b : Blocks X.DCut ι) (h) :
    f.unBlocks (f.sendBlocks b) h = b :=
  f.sendBlocks_injective (f.sendBlocks_unBlocks ..)

/-! ## Operations -/

variable (b : Blocks X.DCut ι)

theorem send_glue (x) : f.send (b.glue x) =
    (f.sendBlocks b).glue (fun i => f.send (x i)) :=
  f.send_embed.map_glue ..

theorem send_mask (s) : f.send (b.mask s) = (f.sendBlocks b).mask s :=
  f.send_embed.map_mask ..

theorem send_grade [LinearOrder ι] (x) :
    f.send (b.grade x) = (f.sendBlocks b).grade (f.send x) :=
  f.send_embed.map_grade ..

@[simp] theorem blocks_split_send {x} :
    (f.sendBlocks b).Split (f.send x) ↔ b.Split x :=
  f.send_embed.split_map_iff b (inv_pos.mpr f.pos)

theorem sendBlocks_coarsen {κ : Type*} [Fintype κ] (p : ι → κ) :
    f.sendBlocks (b.coarsen p) = (f.sendBlocks b).coarsen p :=
  f.send_embed.blocks_coarsen ..

theorem sendBlocks_joint {κ : Type*} [Fintype κ] (d : Blocks X.DCut κ)
    (h : ∀ j, b.Split (d.block j)) :
    f.sendBlocks (b.joint d h) = (f.sendBlocks b).joint (f.sendBlocks d)
      (fun j => (f.blocks_split_send b).mpr (h j)) :=
  f.send_embed.blocks_joint ..

theorem lift_mix (x) : f.lift (b.mix x) =
    (f.sendBlocks b).mix (fun i => f.lift (x i)) :=
  f.send_embed.pushF_mix ..

theorem lift_flag (s) : f.lift (b.flag s) = (f.sendBlocks b).flag s :=
  f.send_embed.pushF_flag ..

theorem lift_blocks_add (x s) :
    f.lift (b.add x s) = (f.sendBlocks b).add (f.lift x) s :=
  f.send_embed.pushF_blocks_add ..

theorem lift_grF [LinearOrder ι] (x) :
    f.lift (b.grF x) = (f.sendBlocks b).grF (f.lift x) :=
  f.send_embed.pushF_grF ..

@[simp] theorem fits_lift {x} :
    (f.sendBlocks b).Fits (f.lift x) ↔ b.Fits x :=
  f.send_embed.fits_pushF_iff b (inv_pos.mpr f.pos)

end OAI.NumberTheory.BSD.C14.Frames.Generic
