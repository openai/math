module

public import OAI.NumberTheory.Langlands.AG.Dormant.Unspool
public import OAI.NumberTheory.Langlands.AG.Dormant.Germ
public import OAI.NumberTheory.Langlands.AG.Dormant.Euler

/-! # A total valuation on clad modules -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

class Confluent (C : Clock k) : Prop where
  join (i : C.I) {M x y} (f : Flag i.atAge M x) (g : Flag i.atAge M y) :
    Next i (fun _ u => u.push x = u.push y)

variable {C : Clock k} {i j l : C.I}

open Classical in
def bid (i : C.I) (M : i.sheaves) : Visible i :=
  if h : Flies i.atAge M then see i (Classical.choose h)
  else 0

def value (i : C.I) (M : i.sheaves) : Ghost i :=
  germ Visible i (fun j u => bid j (u.pull.obj M))

variable [CladAPI k] [Confluent C]

lemma Flag.bid {M x} (f : Flag i.atAge M x) : bid i M = see i x := by
  have h : Flies i.atAge M := ⟨x,f⟩
  rw [Dormant.bid,dite_eq_left h]
  exact see_eq fun _ u => Confluent.join _ ((Classical.choose_spec h).pull u.toRise) (f.pull _)

lemma Flag.value {M x} (f : Flag i.atAge M x) :
    value i M = haunt i x :=
  germ_eq (Often.always fun _ u => (f.pull u.toRise).bid)

variable [Forge C]

omit [Confluent C] in
lemma Coat.often {M} (h : Coat i.room M) :
    Often i (fun j u => Flies j.atAge (u.pull.obj M)) :=
  fun _ u =>
    Next.map (Forge.fly _ (h.pull u.toArrow))
      (fun _ _ f _ w => f.pull w.toRise)

lemma value_total (i : C.I) : Total i.room (value i) where
  van h := (Flag.band (.van h)).value.trans (map_zero _)
  iso m e :=
    germ_eq (m.toCoat.often.mono fun _ u ⟨_,f⟩ =>
      f.bid.trans (f.transport (u.pull.mapIso e)).bid.symm)
  ses l _ n e := by
    rw [value,value,value,← map_add]
    refine germ_eq ((l.toCoat.often.both n.toCoat.often).mono ?_)
    rintro j u ⟨⟨_,f⟩,⟨_,g⟩⟩
    simpa only [Pi.add_apply,f.bid,g.bid,map_add] using (Flag.pair (e.pull u.toArrow n) f g).bid

end OAI.NumberTheory.Langlands.AG.Dormant
