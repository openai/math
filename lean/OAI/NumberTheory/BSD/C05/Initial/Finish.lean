module

public import OAI.NumberTheory.BSD.C05.Initial.Casting
public import OAI.NumberTheory.BSD.MRP.Rich
public import OAI.NumberTheory.BSD.MRP.StencilLaw
public import OAI.NumberTheory.BSD.MRP.Recording
public import OAI.NumberTheory.BSD.C05.Var.Border.Theory
public import OAI.NumberTheory.BSD.C05.Var.Call.Closure
import OAI.NumberTheory.BSD.C05.Initial.Pair
import OAI.NumberTheory.BSD.C05.Initial.Shade

/-!
# Assembling the initial terms

Choose a layout of axis pairs. Fusion for each matching realizes
a direct change of spans, and respects simultaneous tests because
they only involve axis walls. This supplies the product kit for casting.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Initial

open ShaFiniteness Stage Term MRP

variable {P : Type}

abbrev blocks (i : Bool × P) := Duet i.1

namespace Layout

variable (L : Layout P) (π : Equiv.Perm P)

/-- Identify the sum of pair axes with two copies of the positions.
The second copy has the permutation applied. -/
def arrange (b : Bool) : Total (blocks (P := P)) b ≃ P ⊕ P where
  toFun
    | ⟨(_,i), .inl _⟩ => .inl i
    | ⟨(_,i), .inr _⟩ => .inr (π i)
  invFun
    | .inl i => ⟨(b,i), Duet.left b⟩
    | .inr i => ⟨(b,π.symm i), Duet.right b⟩
  left_inv := by
    rintro ⟨⟨c,i⟩, ⟨⟨h⟩⟩|⟨⟨h⟩⟩⟩
    · cases h; rfl
    · change b = c at h
      subst c
      change (⟨(b,π.symm (π i)), Duet.right b⟩ : Total blocks b) = _
      rw [π.symm_apply_apply]
      rfl
  right_inv
    | .inl _ => rfl
    | .inr i => congrArg Sum.inr (π.apply_symm_apply i)

def slots : Slots (blocks (P := P)) (idx L.s) where
  total b := (arrange π b).trans (L.e b)

theorem inc_left (i : Bool × P) :
    (L.slots π).inc i i.1 (Duet.left i.1) = L.left i.1 i.2 := rfl

theorem inc_right (i : Bool × P) :
    (L.slots π).inc i i.1 (Duet.right i.1) = L.right i.1 (π i.2) := rfl

theorem fence_pad (i : Bool × P) :
    (Duet.fence i.1).pad ((L.slots π).inc i) = L.fence π i.1 i.2 := by
  rw [Duet.fence, DWall.pad_mk, Wall.pad_wall, Duet.col, Col.pad_pair,
    L.inc_left, L.inc_right]
  rfl

theorem lift_neg (i : Bool × P) (r) :
    (Duet.shard i.1 r).neg.lift ((L.slots π).emb i) =
      if r then 0 else (L.fence π i.1 i.2).single 1 := by
  cases r
  · change ((Duet.fence i.1).single 1).lift ((L.slots π).inc i).toEmb = (_ : DWallPos _)
    rw [DWallPos.lift_pad, DWall.pad_single, L.fence_pad]
    rfl
  · exact DWallPos.lift_zero _

theorem mem_support (b : Bool) (r w) :
    w ∈ (Duet.shard b r).face.support ↔ r = true ∧ w = Duet.fence b := by
  cases r <;> simp [Duet.shard, polarityShard, Shard.wall, support_panel]

variable [Fintype P]

def slotShard (t : Rec P) (i : Bool × P) : Shard (blocks i) :=
  Duet.shard i.1 (t.left i)

theorem matched (t : Rec P) {z : Shard (idx L.s)}
    (h : (L.slots π).Fuses (slotShard t) z) : L.Matched t π z where
  neg := h.neg.trans (Finset.sum_congr rfl fun i _ => L.lift_neg π i _)
  face b w := by
    rw [← DFace.mk_mem_support, h.face]
    simp only [slotShard, mem_support, Slots.emb, DWall.push_pad]
    constructor
    · rintro ⟨⟨c,i⟩, _, ⟨hi,rfl⟩, hw⟩
      rw [L.fence_pad, fence] at hw
      dsimp only at hw
      cases hw
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(b,i), _, ⟨hi,rfl⟩, L.fence_pad π (b,i)⟩

/-! ## Tests -/

def simultaneous (x y : Bool × P → Stamp) : DWallPos (idx L.s) :=
  (∑ i : Bool × P, axisCut i.1 (L.left i.1 i.2) (x i)) +
  (∑ i : Bool × P, axisCut i.1 (L.right i.1 i.2) (y i))

def localTest (x y : Bool × P → Stamp) (i : Bool × P) : DWallPos (blocks i) :=
  axisCut i.1 (Duet.left i.1) (x i) + axisCut i.1 (Duet.right i.1) (y (duplicate π i))

theorem tests_sum (x y : Bool × P → Stamp) :
    ∑ i, (localTest π x y i).lift ((L.slots π).emb i) = L.simultaneous x y := by
  simp only [localTest, Slots.emb, DWallPos.lift_add, axisCut_lift,
    inc_left, inc_right, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Equiv.sum_comp (duplicate π)
    (fun i => axisCut i.1 (L.right i.1 i.2) (y i)))

end Layout

variable [Fintype P]
variable {M : MarkAlg} {C : Stage} [C.Tensor] {k : C.Scalars Kalg} {W : DSys M C k}

namespace Layout

variable {L : Layout P} {p : Equiv.Perm P}

open Stage.Obj

theorem test_eq (W : DSys M C k) (p : Equiv.Perm P) (z : Wide)
    (x y : Bool × P → Stamp) :
    (reel W z).test p x y = Cut.tensor (fun i => image W z.val (localTest p x y i)) :=
  congrArg Cut.tensor <| funext fun i =>
    Duet.mix_test W i.1 z (x i) (y (duplicate p i))

theorem sync (u : (L.slots p).Universal W) (z : Wide) (x y : Bool × P → Stamp) :
    (u.combine z.val).ambient.hom.map ((reel W z).test p x y) =
      image W z.val (L.simultaneous x y) :=
  (congrArg _ (test_eq W p z x y)).trans <|
    (u.image z.val (localTest p x y)).trans (congrArg (image W z.val) (L.tests_sum p x y))

variable {S : Type} {π : S → Equiv.Perm P}
variable (u : ∀ s, (L.slots (π s)).Universal W)

@[implicit_reducible]
def patch : Patch (idx L.s) (Reel.CompatWith π) where
  shard t a := (u a.val).out (slotShard t)

@[implicit_reducible]
def screen : Screen π where
  s := L.s
  p := patch u
  shade t := L.shade t π (patch u) fun a =>
    L.matched _ t ((u a.val).shape _)

def mount (z : Wide) :
    (reel W z).Mount π (((patch u).pattern (backdrop _ z.val)).stencil W.d) where
  shift s := (u s).select (fun i (t : {t // Reel.CompatWith π t s}) => slotShard t.val i) z.val
  probe x y := image W z.val (L.simultaneous x y)
  sync s := sync (u s) z

end Layout

theorem has_kit [C.Full] (W : DSys M C k) (h : W.TriangleEstimate) :
    Kit W.d := by
  refine ⟨reelSet W h, ?_⟩
  intro P S _ _ π
  obtain ⟨L⟩ := Layout.exists_layout (P := P)
  let u s := ((L.slots (π s)).universal W).some
  exact ⟨Layout.screen u, fun z => ⟨Layout.mount u z⟩⟩

public theorem casting [RichRecording] [Recording] [Stencil.Grading]
    [Variation.CanvasTheory] [BorderTheory] : Casting :=
  casting_of_kit fun W h => has_kit W h

end OAI.NumberTheory.BSD.C05.Initial
