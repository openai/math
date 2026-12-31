module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Paint

/-!
# Film costume
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
set_option backward.isDefEq.lazyProjDelta false
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Camera Replay DG.Brand ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {L' : Layout S} {b : Dock z F L'} {ap : Aperture z F d}
variable {p}

variable {c : Crown p r d}


abbrev Crown.reel (c : Crown p r d) (k : Stroke S) :=
  c.lyre.reels (k.tandem U p.κ)

abbrev Crown.tint (c : Crown p r d) (k : Stroke S) :=
  c.lyre.tint k.l

namespace Take
variable (t : Take c b)

abbrev center := c.cup.j.ob t.anchor
abbrev drape : b.D.Obj ⥤ c.cup.C.Obj := t.coat.h ⋙ c.cup.j.h
abbrev actor : (Db p.Z.C).Obj ⥤ c.cup.C.Obj := t.lead.c.h

end Take

/-- Apparatus for playing the film. `tie` goes from pairing to draping.
`spin` goes from tinted draping back to draping. `matchbook` reads draping. -/
structure Costume (t : Take c b) (s : Snapshot G b ap) where
  cost : ℝ
  tandem : Stock.Tandem (SSP.Depot U S)
  pack : x.Spool → (rainbow p).wired
  tie : x.Spool → Brand c.cup.C.Obj
  spin : DyeIndex → b.D.Obj → Brand c.cup.C.Obj
  out : b.D.Obj → c.cup.C.Obj
  right {D} : (s.meter ⟶ D) → (t.center ⟶ out D)
  left {X Y} : x.Ws.arr X Y → Mor (pack X) (pack Y)
  ink : Tint x.Ws (Db p.Z.C).Obj
  matchbook : Pixel G → x.Spool → Brand (Db p.Z.C).Obj


namespace Costume

variable {t : Take c b} {s : Snapshot G b ap} (q : Costume t s)
variable (m : S.Move) (k : Stroke S)

local notation "reel" => c.reel k
local notation "tint" => c.tint k
local notation "wear" => Stock.wearing (rainbow p)
local notation:max "eye" u:max => c.see m (s.pixel u)

def entrance (i : DyeIndex) (X : x.Spool) : Brand c.cup.C.Obj :=
  map (tint i) (t.ripple X) * q.spin i (s.source X) * (q.tie X)⁻¹

def label (u : Pixel G) (X : x.Spool) : Brand (Db p.Z.C).Obj :=
  q.matchbook u X * map (eye u) (q.tie X)⁻¹


structure Tailored : Prop where
  fits : t.lead.Fits
  cued : t.Cued s
  tie (X) : Fits (q.tie X) (reel (q.pack X) t.center) (t.drape.obj (s.source X))
  spin (i D) : Fits (q.spin i D) ((tint i).obj (t.drape.obj D)) (t.drape.obj D)
  spin_nat (i) {D E} (f : D ⟶ E) :
    Across (q.spin i D) (q.spin i E) ((tint i).map (t.drape.map f)) (t.drape.map f)
  color (i) {X Y : x.Spool} (f : (rainbow p).arr X Y) :
    ∃ a : Mor (q.pack X) (q.pack Y),
      Across (q.entrance k i X) (q.entrance k i Y)
        ((tint i).map (t.actor.map (printWire _ f))) ((reel).map a (𝟙 t.center))


  positive : 0 < q.cost
  packed (X) : len _ (q.pack X) ≤ q.cost * x.Ws.rank X
  rates : q.ink.Rates (gold p) q.cost
  bound (u : Pixel G) {D} (f : s.meter ⟶ D) {Z} (a : x.Ws.arr (s.page u) Z) :
    (feeTint x).Reads (s.lettering u) a ((s.fee u).map f) →
      (gold p).Icc 0 0 ((eye u).obj (q.out D)) ∧
      (gold p).mass ((eye u).obj (q.out D)) ≤ q.cost * x.Ws.rank Z
  paint (u : Pixel G) (X) {M : Type} {D} (f : M → (s.source X ⟶ D))
    {Z} (a : M → x.Ws.arr (X ⊗ₒ s.page u) Z) :
    (feeTint x).Shows (s.load u X) a (fun i => (s.fee u).map (f i)) →
      Paint q.ink (q.matchbook u X) a (fun i => (eye u).map (t.drape.map (f i)))
  read (u : Pixel G) {D} (f : s.meter ⟶ D) {Z} (a : x.Ws.arr (s.page u) Z)
    {X Y} (g : x.Ws.arr X Y) :
    (feeTint x).Reads (s.lettering u) a ((s.fee u).map f) →
      Dot q.ink (q.label m u X) (x.Ws.join q.tandem g a)
        ((eye u).map ((reel).map (q.left g) (q.right f)))

end Costume

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
