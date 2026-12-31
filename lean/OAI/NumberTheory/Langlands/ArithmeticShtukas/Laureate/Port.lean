module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Glitter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Expand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cover

/-!
# Passing active colors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}


abbrev kaleido (i : DyeIndex) : Gate p.Z y.W :=
  ⟨g.j, (p.perm i).seq p.pin⟩

abbrev port (i : DyeIndex) : Gate (rainbow p) y.W :=
  (Gate.pull p.Z x.t).seq (kaleido p i)

/-- Carry through the pin, over the given covers. -/
def beach (i : DyeIndex) (c : Cover g X X') (d : Cover g Y Y')
    (f : (rainbow p).arr X Y) : y.Ws.arr X' Y' :=
  c.haul (port p i) d f

lemma port_moves (i) {n : S.Move} (h : S.Agree core n 1) :
    (port p i).Moves (stretch p n) (V.std n) := by
  suffices a : (kaleido p i).Moves (stretch p n) (V.std n) from
    fun {_ _} g => Gate.Moves.seq (Gate.pull_moves x.t _) a g
  intro X Y f
  refine (y.W.pull_move g.j _ _).symm.trans
    ((p.pin_move (fun _ => n) (fun _ => h) ((p.perm i).map f)).trans ?_)
  exact congrArg p.pin.map (p.perm_move i (fun _ => Function.Embedding.refl _) (fun _ => n) f)

variable (i : DyeIndex) (c : Cover g X X') (d : Cover g Y Y') (e : Cover g Z Z')


lemma beach_seq (f : (rainbow p).arr X Y) (k : (rainbow p).arr Y Z) :
    beach p i c e (f ≫ₐ k) = beach p i c d f ≫ₐ beach p i d e k :=
  Ferry.haul_seq (port p i) c d e f k

lemma beach_aid (d : Cover g X Y') :
    beach p i c d (aid _) = c.pass d (aid _) :=
  (Ferry.haul_ratio (port p i) c d).trans (c.pass_ratio d).symm

lemma beach_sheen (s : DyeIndex) (f : (rainbow p).arr X Y) :
    beach p i c d (sheen p s f) = beach p (i * s) c d f :=
  congrArg (fun a => c.ride d (p.pin.map a)) (p.perm_mul i s f).symm

lemma beach_expand {n : S.Move} (h : S.Agree core n 1) (f : (rainbow p).arr X Y) :
    beach p i c d ((expand p n).map f) = y.Ws.stored.move (V.std n) (beach p i c d f) :=
  Ferry.haul_move (port p i) c d (port_moves p i h) f

lemma beach_wr (f : (rainbow p).arr X Y) :
    beach p i (c.zip e) (d.zip e) ((rainbow p).A.wr f Z) = y.Ws.A.wr (beach p i c d f) Z' :=
  Ferry.haul_wr (port p i) c d e f

lemma beach_wl (f : (rainbow p).arr X Y) :
    beach p i (e.zip c) (e.zip d) ((rainbow p).A.wl Z f) = y.Ws.A.wl Z' (beach p i c d f) :=
  Ferry.haul_wl (port p i) c d e f


lemma beach_aid_moved (d : Cover g X Y') (m : (Brine.store S V).Move) :
    y.Ws.stored.move m (beach p i c d (aid _)) = c.pass d (aid _) := by
  rw [beach_aid, Cover.pass_ratio]
  exact (c.free_ratio d).fix (fun t ht => by rw [le_bot_iff.mp ht, Store.act_bot, Store.act_bot])

lemma beach_walk (f : (rainbow p).arr X Y) :
    Across (sig c.walkway) (sig d.walkway)
      (printWire y.W ((pin p i).map f)) (Brine.dye (beach p i c d f)) := by
  apply (across _ _).mpr
  let D := Db.up y.E
  change D.map _ ≫ D.map _ = D.map _ ≫ D.map _
  erw [← D.map_comp, ← D.map_comp]
  exact congrArg D.map (c.hom_ride d _).symm

variable [Db.Law]

def byway :=
  push (bell p i) (added p (x.t X)) *
    vertex (x.W.wearing (x.t X)) ((guild p).bond i) * sig c.step

lemma byway_eq :
    byway p i c = (pinned p i (x.t X))⁻¹ * sig c.walkway := by
  have h : sig c.step = (loaded g (x.t X))⁻¹ * sig c.walkway := by
    erw [Cover.step,sig_trans,sig_symm]
    rfl
  rw [byway,h,← guildBond p i]
  group


lemma beach_step (f : (rainbow p).arr X Y) :
    Across (byway p i c) (byway p i d)
      ((bell p i).h.map (printWire (rainbow p) f)) (Brine.dye (beach p i c d f)) := by
  rw [byway_eq,byway_eq]
  exact ((pinMark p i).across f).symm.trans (beach_walk p i c d f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
