module

public import OAI.NumberTheory.Langlands.ALab.Approx

/-!
# Approximately additive gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ALab

open Lab

variable {K : LabelKit}

/-- A gate with small additive error. -/
@[ext]
structure ApproxGate (N : Nulls K) (A B : ALab K) where
  gate : Gate A.lab B.lab
  err : Small N (A.lab.prod A.lab) B.lab (fun x => gate (x.1 + x.2) - gate x.1 - gate x.2)

variable {N : Nulls K} {A B C D : ALab K} {X : Lab K}

namespace ApproxGate

/-- Forward approximately additive map. -/
def fwd (e : ApproxGate N A B) : Approx N A B :=
  ⟨e.gate, e.gate.isMap, e.err⟩

@[simp] theorem fwd_apply (e : ApproxGate N A B) (x : A) : e.fwd x = e.gate x := rfl

/-- An input difference is small iff the output difference is small. -/
theorem small_sub_iff (e : ApproxGate N A B) {f g : X → A}
    (hf : IsMap X A.lab f) (hg : IsMap X A.lab g) :
    Small N X B.lab (fun x => e.gate (f x) - e.gate (g x)) ↔
    Small N X A.lab (fun x => f x - g x) := by
  refine ⟨fun h => ?_, fun h => e.fwd.small_sub h hg⟩
  have t : Small N X B.lab (fun x => e.gate (f x - g x)) :=
    (h.sub B (e.fwd.err_add hg (hf.sub A hg))).congr fun x => by
      rw [← sub_sub, add_sub_cancel]
      exact sub_sub_cancel _ _
  exact (t.post e.gate.symm.isMap).congr fun _ => e.gate.symm_apply_apply _

/-- The inverse is automatically approximately additive. -/
def symm (e : ApproxGate N A B) : ApproxGate N B A :=
  ⟨e.gate.symm, by
    have l := IsMap.fst B.lab B.lab
    have r := IsMap.snd B.lab B.lab
    have h := e.gate.symm.isMap
    simp only [sub_sub]
    apply (e.small_sub_iff (h.comp (l.add B r)) ((h.comp l).add A (h.comp r))).mp
    exact ((e.fwd.err_add (h.comp l) (h.comp r)).neg B).congr fun x => by
      simp only [fwd_apply, Gate.apply_symm_apply, neg_sub]⟩

def refl (N : Nulls K) (A : ALab K) : ApproxGate N A A :=
  ⟨.refl _, (Approx.id N A).err⟩

def trans (e : ApproxGate N A B) (f : ApproxGate N B C) : ApproxGate N A C :=
  ⟨e.gate.trans f.gate, (f.fwd.comp e.fwd).err⟩

def prod (e : ApproxGate N A C) (f : ApproxGate N B D) :
    ApproxGate N (A.prod B) (C.prod D) :=
  ⟨e.gate.prod f.gate, (e.fwd.prod f.fwd).err⟩

/-- Exact additive case. -/
def exact (N : Nulls K) (e : Gate A.lab B.lab) (h : ∀ x y : A, e (x + y) = e x + e y) :
    ApproxGate N A B :=
  ⟨e, by simpa [h] using Small.const N (A.lab.prod A.lab) B.lab 0⟩

@[simp] theorem symm_gate (e : ApproxGate N A B) : e.symm.gate = e.gate.symm := rfl
@[simp] theorem refl_gate (N : Nulls K) (A : ALab K) : (refl N A).gate = .refl _ := rfl
@[simp] theorem trans_gate (e : ApproxGate N A B) (f : ApproxGate N B C) :
    (e.trans f).gate = e.gate.trans f.gate := rfl
@[simp] theorem prod_gate (e : ApproxGate N A C) (f : ApproxGate N B D) :
    (e.prod f).gate = e.gate.prod f.gate := rfl
@[simp] theorem exact_gate (N : Nulls K) (e : Gate A.lab B.lab) (h) :
    (exact N e h).gate = e := rfl

end ApproxGate

def Approx.toGate (f : Approx N A B) (h : Function.Bijective f) : ApproxGate N A B :=
  ⟨⟨Equiv.ofBijective f h, f.isMap⟩, f.err⟩

@[simp] theorem Approx.fwd_toGate (f : Approx N A B) (h) : (f.toGate h).fwd = f := rfl

end OAI.NumberTheory.Langlands.ALab
