module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Shiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Input

/-!
# Concert input

A **book** of studios gives us positive transfers on short
samples at each scope. We ask for coherence under composition
of scope inclusions (extending by spectators).
We work over the auxiliary scopes simultaneously at all
placements; here we ask also for the marking criterion of
Dye (`Gleam` and `Shiny`).

What must be supplied:
* At each triple: `Trio`, seats for B/C and an additional
  seat with restrictions to both, together with a
  duality (`Tie`); and snake equation up to homotopy in
  joint cuts.
* For each ray to be tested: concert listens — wire
  actions, socket actions respecting the marking,
  compatibility with spectators and with the duality.
* Mixed comparisons (target vs auxiliary): at each
  placement, a book on *all* scopes, compatible with the
  auxiliary one, with a seat tuning the target projector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.SharedCat BSD.P3.Vol BSD.P3.Stars

namespace BSD.P6.Gear

open Route Chamber Motion

variable {C : Type*} [Category C] [Preadditive C]
  [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
  {W : C}
  {I : Type} {u : I → ℝ} {m : Pitch} {core : Scope}

structure Book (m : Pitch) (D : Chamber W u) (core : Scope) where
  page (s) (hs : s ⊆ core) : Studio m (D.base s)
  up {s t} (h : s ⊆ t) (ht : t ⊆ core) :
    Spur (page s (h.trans ht)) (page t ht) (D.extend h)
  same {s t z} (h : s ⊆ t) (g : t ⊆ z) (hz : z ⊆ core) :
    ((up h (g.trans hz)).move.trans (up g hz).move).Same
      (up (h.trans g) hz).move

/-- Full-scope book at a point, compatible on pure scopes. -/
structure Over {D : Chamber W u} (B : Book m D core) (i : I) where
  full : Book m (D.atIndex i) Finset.univ
  pt (s) (hs : s ⊆ core) :
    Spur (B.page s hs) (full.page s (Finset.subset_univ _)) (D.point i s)
  square {s t} (h : s ⊆ t) (ht : t ⊆ core) :
    ((B.up h ht).move.trans (pt t ht).move).Same
      ((pt s (h.trans ht)).move.trans (full.up h (Finset.subset_univ _)).move)

section

variable {s : Region W}

structure Echo (S : Studio m s.stage) where
  ink : Ink S.X
  gleam : Gleam S.X ink
  shiny : Shiny S.X ink m.ℓ m.bw

structure Ear {S : Studio m s.stage} (E : Echo S) (R : Ray W) where
  act : Sockets R S.X
  safe {i j} {f : S.X.obj i ⟶ S.X.obj j} (hf : Forward f) (mark : E.ink i j f) :
    R.Safe s (act i) (act j) (s.read hf)

end

variable {D : Chamber W Place.cost} {k : ℤ} {j : Tri}

abbrev Album (m : Pitch) (D : Chamber W Place.cost) := Book m D aux

structure Bar (P : Album m D) (k : ℤ) (q : Fresh) where
  K : D.C (homeF q)
  seat : Seat (P.page _ (aux_fresh q)) K
  ready : seat.Ready k
  fixed : seat.Fixed
  nailed (n) : Nailed (D.p (homeF q)) (K.X n)
  bright (i n) : Bright ((D.atZone i K).d n (n+1))
  bounded (i) : RList.Bounded (fun n => (K.X n).l i)

abbrev Book.liftB (P : Album m D) (b : Bar P k (.b j)) :=
  (P.up (splitB_LC j).left (aux_triple j)).push b.seat

abbrev Book.liftC (P : Album m D) (c : Bar P k (.c j)) :=
  (P.up (splitBL_C j).right (aux_triple j)).push c.seat

structure Trio (P : Album m D) (k : ℤ) (j : Tri) where
  b : Bar P k (.b j)
  c : Bar P k (.c j)
  thin (n i) : ((b.K.X n).l i).Thin
  Y : D.C (triple j)
  y : Seat (P.page _ (aux_triple j)) Y
  rb : Scroll y (P.liftB b)
  rc : Scroll y (P.liftC c)
  tie : Tie (D.joint (splitBL j)) (D.joint (splitLC j)) (D.vac _) (D.vac _)
    b.seat.go c.seat.go
  sunk (n) : Nailed (D.p (VL j)) (tie.L n)
  snake :
    let U := (D.base (triple j)).Dcut
    ∃ f : (P.liftC c).cut U ⟶ (P.liftB b).cut U,
      (∀ n, f.f n = tie.snake (D.adds (splitBL_C j).swap) (D.adds (splitB_LC j)) n) ∧
      Nonempty (Homotopy (rc.cut U ≫ f) (rb.cut U))

abbrev Record (P : Album m D) :=
  ∀ s hs, Echo (s := D.region s) (P.page s hs)

variable {P : Album m D}

structure Choir (E : Record P) (R : Ray W) where
  ear (s hs) : Ear (E s hs) R
  w : D.Wires R
  waves {s t} (h : s ⊆ t) (ht : t ⊆ aux) :
    (P.up h ht).flows.Waves (D.adds (.of_subset h)) R
      (w.wire _ (Finset.sdiff_subset.trans ht))
      (ear _ (h.trans ht)).act (ear _ ht).act

variable {E : Record P} {R : Ray W}

/-- Compatibility with a choir. -/
def Trio.Sings (T : Trio P k j) (χ : Choir E R) : Prop :=
  ∀ u v, Hums R T.b.seat.drv (χ.ear _ _).act u →
    Hums R T.c.seat.drv (χ.ear _ _).act v →
    Nonempty (T.tie.Signal R u v
      (χ.w.wire _ ((splitBL_C j).left.trans (aux_triple j)))
      (χ.w.wire _ ((splitB_LC j).right.trans (aux_triple j))))


/-- Concerts are chosen independently of the target seat and point. -/
structure Concert (P : Album m D) (k : ℤ) where
  record : Record P
  trio (j : Tri) : Trio P k j

def Concert.Sings (α : Concert P k) (R : Ray W) : Prop :=
  ∃ χ : Choir α.record R, ∀ j, (α.trio j).Sings χ

def Hosts (P : Album m D) (X : D.PointX) (p : PMor k X X) : Prop :=
  ∀ i, ∃ (O : Over P i) (x : Seat (O.full.page VX (Finset.subset_univ _)) X), Tuned x p

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
