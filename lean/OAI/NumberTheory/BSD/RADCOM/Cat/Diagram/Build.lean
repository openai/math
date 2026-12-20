module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Rack
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.BuildAb
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Exact

/-!
# Existence of the rack on all diagrams
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
namespace DiagramBuilder

open Table Ob Arr
variable {C : Sheet} {N : Net} [C.Ab]
variable {X Y : (cat C N).Ob} {a : (cat C N).Arr} {f : N.V → C.Arr}

def eval (a : (cat C N).Arr) : N.V → C.Arr := (exists_track a).choose

lemma spec (a : (cat C N).Arr) : Track a a.src a.tgt (eval a) :=
  (exists_track a).choose_spec

lemma spec_on (h : a :ₒ X ⟶ Y) : Track a X Y (eval a) :=
  h.src ▸ h.tgt ▸ spec a

lemma Track.eval_eq (ha : Track a X Y f) (i) : eval a i = f i :=
  congrFun ((spec_on ha.on).unique ha) i

variable (C)

def pt (i : N.V) : (cat C N).Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := obj X i
  arr a := eval a i
  src_arr a := ((spec a).typed i).src
  tgt_arr a := ((spec a).typed i).tgt
  arr_id' X _ := (Track.id X).eval_eq i
  arr_add' _ g p _ _ := ((spec_on p).add (spec g)).eval_eq i
  arr_comp' b _ e _ _ _ := ((spec b).comp (spec_on ⟨rfl,e⟩)).eval_eq i

def edge (e : N.E) : (pt C (N.src e)).Trans (pt C (N.tgt e)) where
  dom _ := trivial
  app X := (lab X).val.arr e
  on X := (lab X).property e
  natural' a _ _ := (spec a).hom.comm e

variable (i : N.V)

instance : (pt C i).Total := ⟨fun _ => trivial⟩

instance : (pt C i).StrictAdd where
  zero := rfl
  fst X Y _ _ := (Track.fst X Y).eval_eq i
  snd X Y _ _ := (Track.snd X Y).eval_eq i

instance : (pt C i).MidExact where
  mid {a b} h _ _ _ := by
    constructor
    · rw [Map.tgt_arr, Map.src_arr, h.mid]
    · exact congrFun (show (fun j => (eval a j).im) = (fun j => (eval b j).ker) by
        rw [← (spec a).cuts_im, ← (spec b).cuts_ker, h.eq, h.mid]) i

instance : (pt C i).PP := (pt C i).canonicalPP

lemma cut_pt {X : (cat C N).Ob} {U} (h : U ≤ X.full) :
    (pt C i).cut U = cuts X U i := by
  rw [← im_incl h, Map.cut_imT, (track_incl h).cuts_im]
  exact congrArg im ((track_incl h).eval_eq i)

instance : (pt C i).StrictSub where
  incl _ _ _ _ h := by rw [cut_pt _ _ h]; exact (track_incl h).eval_eq i

instance : (pt C i).StrictQuot where
  proj _ _ _ _ h := by rw [cut_pt _ _ h]; exact (track_proj h).eval_eq i

end DiagramBuilder

open DiagramBuilder

public def diagramRack (C : Sheet) (N : Net) [C.Ab] :
    Rack (Table.Valid (C := C) (N := N)) where
  cat := cat C N
  pt := pt C
  edge := edge C
  total _ := inferInstance
  add _ := inferInstance
  sub _ := inferInstance
  quot _ := inferInstance
  bij := fun X Y h => show lab X = lab Y from Subtype.ext h
  range T := by
    constructor
    · rintro ⟨X,rfl⟩; exact (lab X).property
    · intro h; exact ⟨ob ⟨T,h⟩, rfl⟩
  faithful {a b} p e := by
    have E : eval a = eval b := funext e
    exact (spec_on p).inj (by rw [E]; exact spec b)
  full {X Y _} h := ⟨arr X Y h, (track_arr h).on, (track_arr h).eval_eq⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
