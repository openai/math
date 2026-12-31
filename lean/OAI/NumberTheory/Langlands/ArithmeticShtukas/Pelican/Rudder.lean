module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tusk

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

/-!
The rebracketing part of the calculation. `fore` factors a tester pair
into static and dynamic ingredients. The second pocket (`aft`) no
longer mentions the dynamic tester reel. This allows naturality in **address**
by cancelling that dynamic dependence, rather than invoking a
multi-stage coherence simplification on cubed wires.
-/

local infixl:70 " ☆ " => Batch.mul
local infixr:61 " ≫̂ " => Latch.trans

namespace Lanyard

variable {M : Machine I}
variable (a b c d : Batch M.N)

def still : Latch M a a := .rib (.refl _)

def bend : Latch M (a ☆ b ☆ c) (a ☆ (b ☆ c)) := .rib (.assoc _ _ _)

def swap : Latch M (a ☆ b) (b ☆ a) := .rib (.braid _ _)

def loose : Latch M (Batch.unit _ ☆ a) a := .rib (.left _)

def looseR : Latch M (a ☆ Batch.unit _) a := .rib (.right _)

/-- Exchange on right. -/
def rake : Latch M (a ☆ b ☆ c) (a ☆ c ☆ b) :=
  bend .. ≫̂ (swap _ _).wl _ ≫̂ (bend ..).symm

/-- Exchange on left. -/
def hoe : Latch M (a ☆ (b ☆ c)) (b ☆ (a ☆ c)) :=
  (bend ..).symm ≫̂ (swap _ _).wr _ ≫̂ bend ..

/-- Exchange in middle. -/
def slip : Latch M (a ☆ b ☆ (c ☆ d)) (a ☆ c ☆ (b ☆ d)) :=
  bend .. ≫̂ (hoe ..).wl _ ≫̂ (bend ..).symm


variable (s r q e v w : Batch M.N)

/-- The common rebracket at the end of Fore. -/
def fender :
    Latch M (s ☆ r ☆ q ☆ (e ☆ v ☆ w)) (s ☆ (r ☆ q ☆ (e ☆ v)) ☆ w) :=
  (bend ..).symm ≫̂
    (((bend ..).wr _ ≫̂ bend ..).wr _)

end Lanyard

open Lanyard

/-! Split and entangle. -/

namespace Address

variable (u : Address z F G (joint r)) (e : z.Cell F (small r))

abbrev leftS := z.grain u.xword (tUnit _)
abbrev rightT := z.grain u.right (tUnit _)
abbrev leftT := z.grain u.xword u.V

def splitS (d : Disjoint F.slots G.slots) :
    Latch z.M (Bow.inside (u.cell d)).box (u.leftS.box ☆ (Bow.inside u.baseS).box) :=
  .unpack _ _ _ (fun _ => (tLUnit _).symm)

def splitT (d : Disjoint F.slots G.slots) :
    Latch z.M (Bow.inside (u.cell d)).box (u.leftT.box ☆ u.rightT.box) :=
  .unpack _ _ _ (fun _ => (tRUnit _).symm)

/-- Entangle the left components; in the none branch, eliminate an empty grain. -/
def lossT :
    Latch z.M ((Bow.inside e).box ☆ u.leftT.box) (Bow.inside (u.baseT e)).box := by
  rcases u with ⟨_ | v, w⟩
  · exact (Latch.void _ (fun _ => .refl _)).wl _ ≫̂ looseR _
  · exact (Latch.unpack _ _ _ (fun _ => .refl _)).symm

end Address

namespace Tusk

variable (a : Tusk z r F G d d') (u : Address z F G (joint r))
  (e : z.Cell F (small r)) (t : Line ℚ d) (s : Line ℚ d')

/-- Insert (if requested) into the X reel. -/
def lossS :
    Latch z.M (u.leftS.box ☆ a.X.reel.packet t) ((a.XS u).reel.packet t) := by
  rcases u with ⟨_ | v, w⟩
  · exact (Latch.void _ (fun _ => .refl _)).wr _ ≫̂ loose _
  · exact still _

/-! Fore and aft. -/

def knotS :=
  a.X.stamp ☆ (Bow.inside (u.cell a.split)).box ☆
    ((Bow.inside e).box ☆ a.X.reel.packet t)

def knotT :=
  a.Y.stamp ☆ (Bow.inside (u.cell a.split)).box ☆
    ((Bow.inside e).box ☆ a.Y.reel.packet s)

def foreS :
    Latch z.M (a.film u e t s)
      (a.Y.stamp ☆ a.knotS u e t ☆ a.Y.reel.packet s) :=
  ((swap ..).wr _).wr _ ≫̂ fender ..

def foreT :
    Latch z.M (a.film u e t s)
      (a.X.stamp ☆ a.knotT u e s ☆ a.X.reel.packet t) :=
  ((rake ..).wl _) ≫̂ fender ..

def patchS :
    Latch z.M ((Bow.inside (u.cell a.split)).box ☆ a.X.reel.packet t)
      ((a.XS u).reel.packet t ☆ (Bow.inside u.baseS).box) :=
  (u.splitS a.split).wr _ ≫̂ rake .. ≫̂ (a.lossS u t).wr _

def patchT :
    Latch z.M (a.Y.stamp ☆ (Bow.inside (u.cell a.split)).box)
      (u.leftT.box ☆ (a.Y.stamp ☆ u.rightT.box)) :=
  (u.splitT a.split).wl _ ≫̂ hoe ..

def aftS :
    Latch z.M (a.knotS u e t)
      (a.billS u e t ☆ (Bow.inside u.baseS).box) :=
  slip .. ≫̂ (a.patchS u t).wl _ ≫̂ (bend ..).symm

def aftT :
    Latch z.M (a.knotT u e s)
      ((Bow.inside (u.baseT e)).box ☆ a.billT u s) :=
  (a.patchT u).wr _ ≫̂ slip .. ≫̂
    (swap .. ≫̂ u.lossT e).wr _

/-- Rebracket after crossing a dynamic dock. -/
def rudderS :
    Latch z.M (a.Y.stamp ☆ (a.billS u e t ☆ (Bow.inside u.baseS).box) ☆ a.Y.reel.packet s)
      (a.film u e t s) :=
  (((a.aftS u e t).symm.wl _).wr _) ≫̂
    (a.foreS u e t s).symm

def rudderT :
    Latch z.M
      (a.X.stamp ☆ ((Bow.inside (u.baseT e)).box ☆ a.billT u s) ☆ a.X.reel.packet t)
      (a.film u e t s) :=
  (((a.aftT u e s).symm.wl _).wr _) ≫̂
    (a.foreT u e t s).symm


/-! Via an actual `Cube` (in particular, we remember its destination,
to compare at distinguished cells). -/

def flagS := a.billS u e t ☆ a.Y.box u.baseS.y u.baseS.X s
def flagT := a.X.box (u.baseT e).y (u.baseT e).X t ☆ a.billT u s

def bendS : Latch z.M (a.flagS u e t s) (a.film u e t s) :=
  (Latch.rib (Cache.Freight.shuffle false _ _ _ _)).symm ≫̂
    a.rudderS u e t s

def bendT : Latch z.M (a.flagT u e t s) (a.film u e t s) :=
  (Latch.rib (Cache.Freight.shuffle true _ _ _ _)).symm ≫̂
    a.rudderT u e t s

def cubeS : Tape z.M (a.filmS u e t s) (a.flagS u e t s) :=
  Cache.Freight.cube false _ _ (Bow.inside u.baseS) _

def cubeT : Tape z.M (a.filmT u e t s) (a.flagT u e t s) :=
  Cache.Freight.cube true _ _ (Bow.inside (u.baseT e)) _

def viaS : Tape z.M (a.filmS u e t s) (a.film u e t s) :=
  (a.cubeS u e t s).seq (a.bendS u e t s).hom

def viaT : Tape z.M (a.filmT u e t s) (a.film u e t s) :=
  (a.cubeT u e t s).seq (a.bendT u e t s).hom

end Tusk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
