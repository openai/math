module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

/-!
# Generate the active sun
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K} {s : Stage σ S}
  {G H : Stock K S} {O : Orchestra σ G H} {t d : ℝ} {X Y Z : K}
variable {b : s.Floor H.F} {p : s.Score O.motif} {j : s.Day t} {u : Filter (Key H)}

local notation "A" => s.D
local notation "W" => s.D.W
local notation "act" => s.D.R.active
local notation "r" => s.root
local notation "cf" f:max => s.D.W.coeff f t

structure Clock (b : s.Floor H.F) (p : s.Score O.motif) (j : s.Day t) (d : ℝ)
    (u : Filter (Key H)) : Prop where
  floor : b.Laws H.stored
  dawn : j.Dawn d b p
  ne : u.NeBot
  unlock {X Y : K} (f : H.arr X Y) : ∀ᶠ l in u, j.Includes b (l.opens f)

inductive Sun (b : s.Floor H.F) (j : s.Day t) :
    {X Y : K} → s.Ray X Y → s.SunRay j.big X Y → s.SunRay j.small X Y → Prop
  | pale {X Y : K} {f g h} : j.Sun X Y f g h → Sun b j f g h
  | fixed {X Y : K} (f : H.arr X Y) :
      Sun b j (b.fixed f) ((act).wr (b.fixed f) j.big) ((act).wr (b.fixed f) j.small)
  | add {X Y : K} {f a : s.Ray X Y} {g h z y} :
      Sun b j f g h → Sun b j a z y → Sun b j (f+a) (g+z) (h+y)
  | seq {X Y Z : K} {f : s.Ray X Y} {a : s.Ray Y Z} {g h z y} :
      Sun b j f g h → Sun b j a z y → Sun b j (f ≫ₐ a) (g ≫ₐ z) (h ≫ₐ y)

variable (c : Clock b p j d u)
include c

theorem fixed_seq (f : H.arr X Y) (g : H.arr Y Z) :
    b.fixed (f ≫ₐ g) = b.fixed f ≫ₐ b.fixed g :=
  c.floor.seq (r X) (r Y) (r Z) _ _

theorem fixed_wire (f : Mor X Y) :
    b.fixed (H.F.map f) = (W).wire.map ((r).map f) :=
  c.floor.wire ((r).map f)

theorem fixed_aid (X : K) :
    b.fixed (aid (H.F X)) = aid _ := by
  rw [← H.F.map_aid, fixed_wire c, (r).map_aid, (W).wire.map_aid]

theorem fixed_wr (f : H.arr X Y) (Z : K) :
    b.fixed (H.A.wr f Z) = (act).wr (b.fixed f) (r Z) :=
  c.floor.whisker (r X) (r Y) (fun _ => f) (r Z)

theorem fixed_wl (f : H.arr X Y) (Z : K) :
    b.fixed (H.A.wl Z f) = (act).wl (r Z) (b.fixed f) := by
  rw [Active.wl, Active.wl, fixed_seq c, fixed_seq c,
    fixed_wire c, fixed_wr c, fixed_wire c]
  rfl

theorem fixed_move (f : H.arr X Y) (m : S.Move) :
    b.fixed (H.stored.move m f) = s.D.R.stored.move (s.U.cls fun _ => m) (b.fixed f) :=
  c.floor.move (r X) (r Y) _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
