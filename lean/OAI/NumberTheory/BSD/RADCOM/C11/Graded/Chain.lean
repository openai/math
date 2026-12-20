module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.OfChain
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainOrder
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Telesc

/-!
# Chains of slices as chains in the cut lattice

Conversions `href.fchain` (where `href : f.Chain`) and `FChain.toFil`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Set
variable {C : Sheet}

namespace Sheet.Fil.Chain
variable {γ : Type} [Finite γ] [LinearOrder γ] {f : C.Fil γ} (hf : f.Chain)

def fchain : FChain (Iic f.base.full) :=
  let := Fintype.ofFinite γ
  FChain.ofSteps
    (fun i => ⟨f.lo i, hf.lo_le i⟩) (fun i => ⟨f.hi i, hf.hi_le i⟩)
    (fun i => f.lo_le_hi i)
    (fun h => Subtype.ext (hf.step h))
    (fun h => Subtype.ext (hf.first h))
    (fun h => Subtype.ext (hf.last h))
    (fun h => Subtype.ext (hf.empty h).symm)

theorem fchain_ι : hf.fchain.ι = γ := rfl
@[simp] theorem fchain_lo (i : γ) : (hf.fchain.lo i : C.Cut) = f.lo i := rfl
@[simp] theorem fchain_hi (i : γ) : (hf.fchain.hi i : C.Cut) = f.hi i := rfl

include hf

theorem disjoint {i j : γ} (h : i < j) : f.hi i ≤ f.lo j := hf.fchain.disjoint h

theorem mono_lo : Monotone f.lo := by
  intro i j h
  rcases h.eq_or_lt with rfl|h'
  · exact le_rfl
  · exact (f.lo_le_hi i).trans (hf.disjoint h')

theorem mono_hi : Monotone f.hi := by
  intro i j h
  rcases h.eq_or_lt with rfl|h'
  · exact le_rfl
  · exact (hf.disjoint h').trans (f.lo_le_hi j)

theorem telesc [inst : Fintype γ] {A : Type*} [AddCommGroup A] (p : C.Cut → A) :
    ∑ i, (p (f.hi i) - p (f.lo i)) = p f.base.full - p ⊥ := by
  rw [Subsingleton.elim inst hf.fchain.finite]
  exact hf.fchain.telesc_add (p ∘ Subtype.val)

theorem push_lo (i j : γ) :
    (f.cell i).push (f.lo j) = if i < j then (f.stack.part i).full else ⊥ := by
  split
  next h =>
    apply le_antisymm (hf.push_le _ _)
    rw [← hf.obj, ← (hf.cell i).push_hi]
    exact (f.cell i).push_mono (hf.disjoint h)
  next h =>
    apply bot_unique
    rw [← (hf.cell i).push_lo]
    exact (f.cell i).push_mono (hf.mono_lo (le_of_not_gt h))

theorem push_hi (i j : γ) :
    (f.cell i).push (f.hi j) = if i ≤ j then (f.stack.part i).full else ⊥ := by
  split
  next h =>
    apply le_antisymm (hf.push_le _ _)
    rw [← hf.obj, ← (hf.cell i).push_hi]
    exact (f.cell i).push_mono (hf.mono_hi h)
  next h =>
    apply bot_unique
    rw [← (hf.cell i).push_lo]
    exact (f.cell i).push_mono (hf.disjoint (lt_of_not_ge h))

theorem cut_lo (j : γ) :
    f.cut (f.lo j) = f.stack.box fun i => if i < j then (f.stack.part i).full else ⊥ :=
  congrArg f.stack.box (funext fun i => hf.push_lo i j)

theorem cut_hi (j : γ) :
    f.cut (f.hi j) = f.stack.box fun i => if i ≤ j then (f.stack.part i).full else ⊥ :=
  congrArg f.stack.box (funext fun i => hf.push_hi i j)

end Sheet.Fil.Chain

namespace FChain

variable [C.Ab] {X : C.Ob} (c : FChain (Iic X.full))

@[simp] theorem toFil_lo (i : c.ι) : c.toFil.lo i = (c.lo i : C.Cut) :=
  Fil.ofCuts_lo (c.le i) (c.hi i).property

@[simp] theorem toFil_hi (i : c.ι) : c.toFil.hi i = (c.hi i : C.Cut) :=
  Fil.ofCuts_hi _ (c.hi i).property

theorem chain_toFil : c.toFil.Chain where
  toValid := Fil.valid_ofCuts ..
  step h := by rw [toFil_hi, toFil_lo, c.step h]
  first h := by rw [toFil_lo, c.first h]; rfl
  last h := by rw [toFil_hi, c.last h]; rfl
  empty _ := congrArg Subtype.val c.empty.symm

theorem fchain_toFil : (c.chain_toFil.fchain : FChain (Iic X.full)) = c := by
  apply eq_of_eq
  · exact funext fun i => Subtype.ext (c.toFil_lo i)
  · exact funext fun i => Subtype.ext (c.toFil_hi i)
where
  eq_of_eq {L : Type 1} [PartialOrder L] [BoundedOrder L] {ι : Type}
      [LinearOrder ι] {l h l' h' : ι → L} {t t' : Fintype ι}
      {e d p e' d' p'} (hl : l = l') (hh : h = h') :
      @FChain.mk L _ _ ι t _ l h e d p = @FChain.mk L _ _ ι t' _ l' h' e' d' p' := by
    subst l h
    have := Subsingleton.elim t t'
    subst t
    rfl

end FChain
end OAI.NumberTheory.BSD.RADCOM
