module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Wire

/-!
A representation chart bridges a list system to a replica.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis ALab
open scoped Ac

structure Chart (g : ℕ) (A : Bass) where
  label : Case g
  read : Tune (band label) A
  bij : read.Bij

variable {g : ℕ} {A B C : Bass}

namespace Chart

variable (a : Chart g A) (b : Chart g B) (c : Chart g C)

abbrev node := post a.label

def write : Tune A (band a.label) := a.bij.inv

lemma read_write : a.read.comp a.write = .id _ := a.bij.comp_inv

lemma write_read : a.write.comp a.read = .id _ := a.bij.inv_comp

lemma read_write_apply {i} (x : A i) : a.read.atI (a.write.atI x) = x :=
  congrArg (fun t : Tune A A => t.atI x) a.read_write

lemma write_read_apply {i} (x : band a.label i) : a.write.atI (a.read.atI x) = x :=
  congrArg (fun t : Tune (band _) (band _) => t.atI x) a.write_read

def line : Tune A B →+ Mor b.node a.node :=
  AddMonoidHom.mk' (fun t => wire a.label b.label (b.write.comp (t.comp a.read)))
    (fun s t => by rw [Tune.add_comp,Tune.comp_add,wire_add])

lemma line_id : a.line a (.id _) = aid a.node := by
  change wire _ _ (a.write.comp a.read) = _
  rw [write_read,wire_id]

lemma line_comp (t : Tune B C) (s : Tune A B) :
    a.line c (t.comp s) = b.line c t ≫ₐ a.line b s := by
  change wire _ _ _ = wire _ _ _ ≫ₐ wire _ _ _
  rw [← wire_comp]
  refine congrArg _ (Tune.ext fun _ x => ?_)
  exact (congrArg (fun y => c.write.atI (t.atI y))
    (b.read_write_apply (s.atI (a.read.atI x)))).symm

def iso {t : Tune A B} (h : t.Bij) : IsoA b.node a.node where
  hom := a.line b t
  inv := b.line a h.inv
  hom_inv := by rw [← line_comp,h.comp_inv,line_id]
  inv_hom := by rw [← line_comp,h.inv_comp,line_id]

lemma line_rep {t : Tune A B}
    {φ : Approx (frame g).plan.N a.label.obj b.label.obj}
    {f : ∀ n, keys a.label n → keys b.label n}
    (r : a.label.Reps b.label φ f)
    (h : ∀ i (x : Run i (keys a.label)),
      t.atI (a.read.atI (sing g x)) = b.read.atI (sing g (alter f x))) :
    a.line b t = (chord a.label).dual (chord b.label) φ := by
  refine wire_rep ?_ r
  intro i x
  change b.write.atI (t.atI _) = _
  rw [h,b.write_read_apply]

end Chart

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
