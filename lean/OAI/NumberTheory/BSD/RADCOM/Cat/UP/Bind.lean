module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs

/-!
# Pointed UP links

A `F.Bind A B` is an `F.UPLink` between fixed endpoints. Thus e.g. for
several squares of functors, link operations maintain types strictly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open UP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}

structure Bind (F : (UP U C).Map D) (A : ∀ i, (C i).Ob) (B : D.Ob) where
  fits : Fits U A
  dom : F.Dom (UP.ob U A)
  iso : D.Arr
  iso_on : iso :ₒ F.ob (UP.ob U A) ⟶ B
  isIso : iso.Iso

variable {F : (UP U C).Map D} {A : ∀ i, (C i).Ob} {B : D.Ob}

def Bind.link (b : F.Bind A B) : F.UPLink := { b with src := A, tgt := B }

@[simp] lemma Bind.src_link (b : F.Bind A B) : b.link.src = A := rfl
@[simp] lemma Bind.tgt_link (b : F.Bind A B) : b.link.tgt = B := rfl

def UPLink.bind (l : F.UPLink) : F.Bind l.src l.tgt := { l with }

@[simp] lemma UPLink.link_bind (l : F.UPLink) : l.bind.link = l := rfl

def Bind.mk' (l : F.UPLink) (ha : l.src = A) (hb : l.tgt = B) : F.Bind A B := by
  subst A B; exact l.bind

@[simp] lemma Bind.link_mk' (l : F.UPLink) (ha : l.src = A) (hb : l.tgt = B) :
    (Bind.mk' l ha hb).link = l := by
  subst A B; rfl

lemma Bind.ext {b b' : F.Bind A B} (e : b.link = b'.link) : b = b' := by
  rcases b; rcases b'; simp only [Bind.link] at e; cases e; rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
