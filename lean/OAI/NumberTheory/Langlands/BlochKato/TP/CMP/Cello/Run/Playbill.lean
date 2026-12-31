module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Broadcast
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Board

/-!
# The packed reading complex as a finite board
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Function
open scoped Classical

variable {E : Point} {X : Sys E.R Area} {D : Deck} {A : Pack D}
variable {c : Run X D} {S T : Stage D c.toll}
variable {i j : Tab D}

namespace Run

variable (c)

def chorus (S : Stage D c.toll) (I) : Submodule E.R (Verse X D I) where
  carrier := {x | Talk S x}
  zero_mem' := Talk.zero
  add_mem' := fun hx hy => Talk.add hx hy
  smul_mem' := fun r _ hx => Talk.smul hx r

def rest (S : Stage D c.toll) (I) : Submodule E.R (Verse X D I) where
  carrier := {x | Silent S x}
  zero_mem' A := (c.mode S I A .all).zero_mem
  add_mem' hx hy A := (c.mode S I A .all).add_mem (hx A) (hy A)
  smul_mem' r _ hx A := (c.mode S I A .all).smul_mem r (hx A)

def part (S : Stage D c.toll) (i : Tab D) : SQ E.R (Verse X D i.face) :=
  ⟨c.chorus S i.face,c.rest S i.face⟩

lemma part_anti (le : S ≤ T) (i : Tab D) : c.part T i ≤ c.part S i :=
  ⟨fun _ hx => Talk.earlier hx le, fun _ hx => Silent.earlier hx le⟩

lemma duet (S : Stage D c.toll) (l : j ≤ i) :
    (c.part S i).Graph (c.part S j) (Arrow S (Tab.inc l)) where
  total _ hx := by
    obtain ⟨y,hy⟩ := Talk.arrow hx (Tab.inc l) j.sub i.ok.1
    exact ⟨y,hy.talk j.sub i.ok.1 hx,hy⟩
  add h k := by simpa using h.sub (Arrow.zero.sub k)
  smul r _ _ h := h.smul r
  zero _ _ _ _ h := h.silent j.sub i.ok.1

variable {x : Verse X D i.face} {y : Verse X D j.face}

abbrev concert (S : Stage D c.toll) : Board E D where
  val i := (c.part S i).ob
  res l := (c.duet S l).via
  res_self {i} z := by
    obtain ⟨x,hx,rfl⟩ := (c.part S i).exists_cls z
    exact SQ.Graph.via_cls _ hx hx Arrow.self
  res_res {k j i} m l z := by
    obtain ⟨x,hx,rfl⟩ := (c.part S i).exists_cls z
    obtain ⟨y,hy,a⟩ := (c.duet S l).total x hx
    obtain ⟨u,hu,b⟩ := (c.duet S m).total y hy
    rw [SQ.Graph.via_cls _ hx hy a, SQ.Graph.via_cls _ hy hu b,
      SQ.Graph.via_cls _ hx hu (a.trans b k.sub i.ok.1 hx)]

lemma cast (l : j ≤ i) (hx : Talk S x) (a : Arrow S (Tab.inc l) x y) :
    (c.concert S).res l ((c.part S i).cls x) = (c.part S j).cls y :=
  (c.duet S l).via_cls hx (a.talk j.sub i.ok.1 hx) a

def fade (le : S ≤ T) : (c.concert T).Hom (c.concert S) where
  app i := SQ.incl (c.part_anti le i)
  map_res {j i} l z := by
    obtain ⟨x,hx,rfl⟩ := (c.part T i).exists_cls z
    obtain ⟨y,hy,a⟩ := (c.duet T l).total x hx
    rw [c.cast l hx a,SQ.incl_cls _ hx,SQ.incl_cls _ hy,
      c.cast l (Talk.earlier hx le) (a.earlier le)]

lemma fade_cls (le : S ≤ T) (hx : Talk T x) :
    (c.fade le).app i ((c.part T i).cls x) = (c.part S i).cls x :=
  SQ.incl_cls (c.part_anti le i) hx

lemma fade_comp {U} (g : T ≤ U) (h : S ≤ T) :
    c.fade (h.trans g) = (c.fade h).comp (c.fade g) :=
  Sys.Hom.ext (funext fun i => SQ.incl_trans (c.part_anti g i) (c.part_anti h i))

lemma fade_self (S : Stage D c.toll) : c.fade (le_refl S) = Sys.Hom.id _ := by
  refine Sys.Hom.ext (funext fun i => (c.part S i).ext_lin fun x hx => ?_)
  exact c.fade_cls _ hx

variable (X D) in
abbrev orchestra : Board E D :=
  X.reindex (fun i : Tab D => Area.full i.face) (fun _ _ h => Area.full_anti (Tab.inc h))

/-- Restriction from the full board, represented by constant verses. -/
def tune (S : Stage D c.toll) : (orchestra X D).Hom (c.concert S) where
  app i :=
    { toFun := fun x => (c.part S i).cls (fun _ => x)
      map_add' x y := (c.part S i).cls_add (Talk.constant x) (Talk.constant y)
      map_smul' r x := (c.part S i).cls_smul r (Talk.constant x) }
  map_res l x := (c.cast l (Talk.constant x) (Arrow.constant x)).symm

lemma fade_tune (le : S ≤ T) :
    (c.fade le).comp (c.tune T) = c.tune S := by
  ext i x
  exact c.fade_cls le (Talk.constant x)

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
