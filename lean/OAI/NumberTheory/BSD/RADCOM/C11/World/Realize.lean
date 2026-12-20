module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Pack
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.WaveCfg
public import OAI.NumberTheory.BSD.RADCOM.C12.ZSeq
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm

/-!
# Realization data

In a diagram environment, for an abstract type `P` of probes, we assign
horizontal bundles for:

* a blank, with neutral pack;
* H-wave at p, with a pack;
* V-wave at p translated by z.

These assignments are on a **common carrier**. Use wave configurations to
index the three choices (`WaveCfg`; `WaveMode` here with our translation
parameter type). Given a translation rule `t` on probes, each mode has an
effective probe: zero for blank, probe itself for H, probe translated by
the limit of z for V.

A word of modes gives the tensor product of the corresponding bundles;
if all modes are H-compatible (blank or H) we also have product pack.

This file: core data plus validity at letter; no readiness or tests here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Diag

/-- Mode on a letter at given phase group, outer index type and probe type. -/
abbrev WaveMode (G : QGroup) (ι : Type*) (P : Type) :=
  WaveCfg (ZSeq G ι) P

variable {ι : Type*}

namespace WaveCfg

variable {G : QGroup} {P : Type} [Zero P] (U : Ultrafilter ι) (t : P → Z G → P)

def effective : WaveMode G ι P → P :=
  effect fun p z => t p (z.lim U)

def probes {I : Type*} (m : I → WaveMode G ι P) : I → P :=
  effective U t ∘ m

@[simp] theorem probes_apply {I : Type*} (m : I → WaveMode G ι P) (i) :
    probes U t m i = effective U t (m i) := rfl

@[simp] theorem effective_blank : effective U t .blank = 0 := rfl

@[simp] theorem effective_H (p) : effective U t (.H p) = p := rfl

@[simp] theorem effective_V (p) (z : ZSeq G ι) :
    effective U t (.V p z) = t p (z.lim U) := rfl

end WaveCfg

variable [UPTheory] [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Strict] [T.Strict]

structure Realize (G : QGroup) (F : W.Strong T) (L : Joint U T D) (P : Type) where
  blank : Pack F L
  H : P → Pack F L
  V : P → ZSeq G ι → D.C.Ob

namespace Realize

variable {G : QGroup} {F : W.Strong T} {L : Joint U T D}
  {P : Type} (r : Realize G F L P)

@[simp] def obj : WaveMode G ι P → D.C.Ob
  | .blank => r.blank.tgt
  | .H p => (r.H p).tgt
  | .V p z => r.V p z

/-- Set to blank pack at V. -/
@[simp] def pack : WaveMode G ι P → Pack F L
  | .H p => r.H p
  | .blank | .V .. => r.blank

theorem pack_tgt {m} (h : WaveCfg.IsH m) :
    (r.pack m).tgt = r.obj m := by
  cases m with
  | blank | H => rfl
  | V => exact False.elim h

structure Valid (X : D.G.Ob) : Prop where
  blank : r.blank.NL
  form (m) : D.Form (r.obj m) X

theorem Valid.pack {r : Realize G F L P} {X} (h : r.Valid X) (m) :
    D.Form (r.pack m).tgt X := by
  cases m with
  | blank | V => exact h.form .blank
  | H p => exact h.form (.H p)

variable {I : Type} [Fintype I]

def wordObj (m : I → WaveMode G ι P) : D.C.Ob :=
  Finset.univ.ten fun i => r.obj (m i)

def wordPack (m : I → WaveMode G ι P) : Pack F L :=
  Finset.univ.ten fun i => r.pack (m i)

theorem wordPack_tgt {m : I → WaveMode G ι P} (hm : ∀ i, (m i).IsH) :
    (r.wordPack m).tgt = r.wordObj m := by
  unfold wordPack wordObj Finset.ten
  induction (Finset.univ (α := I)).toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Pack.tgt_mul, ih, pack_tgt _ (hm _)]

theorem wordObj_unary [Subsingleton I] (m : I → WaveMode G ι P) (i) :
    r.wordObj m = r.obj (m i) :=
  Finset.ten_univ_unique _ i

theorem wordPack_unary [Subsingleton I] (m : I → WaveMode G ι P) (i) :
    r.wordPack m = r.pack (m i) :=
  Finset.ten_univ_unique _ i

end Realize
end OAI.NumberTheory.BSD.RADCOM
