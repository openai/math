module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Noon.FlatTile
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
# Travel step on a tile
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open _root_.CategoryTheory Travel

variable {a b c : H.Stop U}

omit [Serre.Available] in
private lemma direct_of_factoring {C N P : Type*} [Category* C] [Canvas P] [Preorder P]
    {T : Tram N C} {a b : Travel.Stop U P N} {m}
    {f : T.obj a.face a.data ⟶ T.obj a.face b.data}
    (hi : IsIso (T.incl a.face b.data m))
    (fac : f ≫ T.incl a.face b.data m = T.incl a.face a.data m) :
    T.direct a b m = f ≫ T.enter a.face b.face b.data := by
  rw [Tram.direct, Tram.back_eq hi, ← fac, Category.assoc, IsIso.hom_inv_id_assoc]

namespace RushHour

variable [Theme.GrowLaw] (h : H.RushHour D U q d)
include h

lemma tile {m} (u : (H.realm U d n).Tile a b m) :
    H.travel D d n a b = H.inc D d a.pal b.pal (H.flat a) (H.flat b) := by
  have g := h.ground (flat_at u.tgt).pal.eligible (flat_at u.src).pal.eligible.nonempty u.pal.sub
  have s := g.step h.basic (h.flatTile u)
  exact ((h.valid n).travel_eq u).trans
    (direct_of_factoring (T := H.tram D U) (a := a) (b := b)
      (f := D.walk (H.years I) (H.bureau.patch d b.pal.toRamp)
        a.pal.shape b.pal.shape (H.flat a) (H.flat b)) s.iso s.eq)

lemma tile_platform {m} (hi : H.At d n x i) (hj : H.At d n y j)
    (u : (H.realm U d n).Tile (H.platform x i) (H.platform y j) m) :
    H.travel D d n (H.platform x i) (H.platform y j) = H.inc D d x y i j := by
  rw [← hi.flat_eq, ← hj.flat_eq]
  exact h.tile u

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
