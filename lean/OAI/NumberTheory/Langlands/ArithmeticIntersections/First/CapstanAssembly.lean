module

public import OAI.NumberTheory.Langlands.BaseAmbient

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Lantern
public import OAI.NumberTheory.Langlands.EN.World.AtlasPack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Overlay

/-! # Outfitting a returning dock -/

public section

open OAI.ArithmeticGeometry.Langlands OAI.Geometry.Langlands

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

open Arrows Arith EN

variable [Fire] [RecognitionAPI.{0}] [Win.RoomAPI]
    {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
    {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
    (P : Plate N T C)
    {k : ℕ} {m : o.Axes} {D W : o.Width} {p : Nat.Primes}

local notation "F" => T.K k
local notation "Q" => P.frame k m W

attribute [local instance] Rated.goodWorld

lemma send [AtlasPrismTheorem] (v : AbovePrime F p)
    {f : Score (P.machine.Slab F m W)} (hf : f.L2) :
    (P.console.disk v).W.localStateWire (wire F m W) ((Q).room v.1)
      (((Q).room v.1).prism.send f) = (Q).mark v.1 f := by
  conv_rhs => unfold frame
  dsimp only
  rw [dite_eq_left hf, Scene.Windows.localStateWire]
  refine congrArg _ ?_
  exact (Rated.world T N k).decode_send
    (hr := P.console.rated.ratesOK)
    (hp := (P.console.rated.atlas T k).n_pos)
    (g := P.console.rated.indicators)
    (w := fun v => P.console.rated.windows (B.place F v.toPlace))
    (v := v.1) (X := tape F m W) ((Q).room v.1) ⟨f,hf⟩

theorem switches [AtlasPrismTheorem] [N.Grouped] [HaveGroupingKit] [BoxBranchAPI] [ReadTheory]
    (full : P.machine.Full) : (P.frame k m W).Switches P.screen := by
  intro p D hd h
  have := hd.vec F m
  have ok (v : AbovePrime F p) := P.run trivial v
  refine ⟨{
    state := P.light F m h
    σ := (rollerPivot F m h).σ.symm.gate
    padded := P.pad F m h
    state_std := congrArg Em.state ((P.lamp p).turn_std F m h (P.lamp_valid p))
    reg := P.light_reg F m h
    eval i := P.light_eval F m h i
    pull v := (P.console.disk v).pull F m h ((P.frame k m W).room v.1)
    pull_std v := Disk.pull_std F m h (ok v) _
    pull_mono v := Disk.pull_mono F m h (ok v) _
    pull_inf v := Disk.pull_inf F m h (ok v) _
    pull_dist v := Disk.pull_dist F m h (ok v) _
    rectangle := ?_
    marked := ?_
  }⟩
  · intro v f t H hf ht hw hH prec
    rw [AR.Room.prism_strip]
    have ent := (P.console.disk v).pull_header F m h ((P.frame k m W).room v.1)
      _ ⟨ok v,overlay_good (through T le_rfl v) hf ht⟩ hH ⟨hd,prec⟩
    exact ⟨ent.1, ent.2.trans (congrArg _ (P.overlay_strip full le_rfl v m hf ht hw hH).symm)⟩
  · intro v x f hx hf _ he
    erw [P.light_res F m h v hx,← P.send v hf.l2,← he]
    exact ((P.console.disk v).decoded ..).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith in
theorem post_complete [RecognitionAPI.{0}] [Win.RoomAPI] [Arrows.AtlasPrismTheorem]
    [HaveGroupingKit] [BoxBranchAPI] [ReadTheory] [MountAPI] [PairAPI] : PostAPI where
  launch G _ _ _ P full := by
    have := G.blue
    exact P.launch G fun _ _ _ _ _ => P.switches full

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
