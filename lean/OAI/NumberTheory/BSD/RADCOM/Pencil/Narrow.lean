module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowLinear
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push

/-!
# Restricting codomain of pencil to a wide subcategory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet} [C.Ab] (P : C.Ob → Prop) [Wide P]

namespace Narrow
open Classical

def ob (X : C.Ob) : (C.narrow P).Ob :=
  if p : P X then X.narrow p else 0

def arr (f : C.Arr) : (C.narrow P).Arr :=
  if p : P f.src ∧ P f.tgt then f.narrow p.1 p.2
  else (ob P f.src).zero (ob P f.tgt)

variable {P}

theorem widen_ob {X : C.Ob} (p : P X) : (ob P X).widen = X := by simp [ob, p]

theorem widen_arr {f : C.Arr} (p : P f.src) (q : P f.tgt) :
    (arr P f).widen = f := by simp [arr, p, q]

variable (P)

theorem on {X Y : C.Ob} {f : C.Arr} (e : f :ₒ X ⟶ Y) :
    arr P f :ₒ ob P X ⟶ ob P Y := by
  rw [← e.src, ← e.tgt, arr]
  split
  · rename_i h
    rw [ob, ob, dite_eq_left h.1, dite_eq_left h.2]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

end Narrow

def narrow (F : Pen T C) (P : C.Ob → Prop) [Wide P] : Pen T (C.narrow P) where
  supp := F.supp
  dom := F.dom
  obj u := Narrow.ob P (F.obj u)
  map u v s := Narrow.arr P (F.map u v s)
  map_on u v s := Narrow.on P (F.map_on u v s)

@[simp] theorem narrow_supp (F : Pen T C) : (F.narrow P).supp = F.supp := rfl
@[simp] theorem narrow_dom (F : Pen T C) : (F.narrow P).dom = F.dom := rfl

variable {P} {F : Pen T C} {u v : HMat ℕ}

theorem All.widen_narrow_obj (h : F.All P) (hu : u ∈ F.dom) :
    ((F.narrow P).obj u).widen = F.obj u :=
  Narrow.widen_ob (h hu)

theorem All.widen_narrow_map (h : F.All P) (hu : u ∈ F.dom) (hv : v ∈ F.dom) (s : T.A) :
    ((F.narrow P).map u v s).widen = F.map u v s :=
  Narrow.widen_arr (by rw [src_map]; exact h hu) (by rw [tgt_map]; exact h hv)

theorem All.push_narrow (h : F.All P) :
    ((F.narrow P).push (C.narrowIncl P)).EqOn F F.dom where
  obj hu := h.widen_narrow_obj hu
  map hu hv _ := h.widen_narrow_map hu hv _

theorem Linear.narrow [C.Linear KB] (hl : F.Linear) (h : F.All P) : (F.narrow P).Linear := by
  refine (push_linear (C.narrowIncl P) (all_dom ..)).mp ⟨fun hu a => ?_⟩
  rw [push_map, push_obj, narrowIncl_arr, narrowIncl_ob,
    h.widen_narrow_map hu hu, h.widen_narrow_obj hu]
  exact hl.map_sca hu a

variable [T.BasicLaws]

theorem Act.narrow (hf : F.Act) (h : F.All P) : (F.narrow P).Act :=
  (push_act (C.narrowIncl P) (all_dom ..)).mp (h.push_narrow.act_congr hf rfl rfl)

theorem Lex.narrow (hf : F.Lex) (h : F.All P) : (F.narrow P).Lex :=
  (push_lex (C.narrowIncl P) (all_dom ..)).mp (h.push_narrow.lex_congr hf rfl rfl)

theorem Ex.narrow (hf : F.Ex) (h : F.All P) : (F.narrow P).Ex :=
  (push_ex (C.narrowIncl P) (all_dom ..)).mp (h.push_narrow.ex_congr hf rfl rfl)

theorem RawLex.narrow (hf : F.RawLex) (h : F.All P) : (F.narrow P).RawLex :=
  (push_rawLex (C.narrowIncl P) (all_dom ..)).mp (h.push_narrow.rawLex_congr hf rfl rfl)

theorem RawEx.narrow (hf : F.RawEx) (h : F.All P) : (F.narrow P).RawEx :=
  (push_rawEx (C.narrowIncl P) (all_dom ..)).mp (h.push_narrow.rawEx_congr hf rfl rfl)

variable [C.Linear KB]

theorem Fine.narrow (hf : F.Fine) (h : F.All P) : (F.narrow P).Fine :=
  ⟨hf.ex.narrow h, hf.linear.narrow h, hf.nonempty⟩

theorem Sound.narrow (hf : F.Sound P) : (F.narrow P).Fine :=
  hf.fine.narrow hf.all

theorem PD.narrow {s : Finset ℕ} (hf : F.PD s) (h : F.All P) :
    (F.narrow P).PD s :=
  { hf.toEx.narrow h, hf.toLinear.narrow h with supp := hf.supp, dom := hf.dom }

end OAI.NumberTheory.BSD.RADCOM.Pen
