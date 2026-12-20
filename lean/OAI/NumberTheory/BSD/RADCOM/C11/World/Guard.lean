module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Raw
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Append
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {C : Sheet} [C.Tensor] {W : C.Ob}

def FChain.wordAppend [C.Rectangle] {I J : Type} [Fintype I] [Fintype J]
    (a : FChain (W.word J).Lat) (b : a.ι → FChain W.Lat)
    (e : J ⊕ Unit ≃ I) : FChain (W.word I).Lat :=
  a.append b (W.word I) (W.wordSplit e).inv
    (W.wordAppend_inv_on e) (W.wordSplit_iso e).inv.epi

namespace C11

section

variable {I J : Type} {U : Type*}

def appendFn (p : J → U) (q : U) (e : J ⊕ Unit ≃ I) : I → U :=
  Sum.elim p (fun _ => q) ∘ e.symm

@[simp] theorem appendFn_inl (p : J → U) (q : U) (e : J ⊕ Unit ≃ I) (j : J) :
    appendFn p q e (e (.inl j)) = p j := by simp [appendFn]

@[simp] theorem appendFn_inr (p : J → U) (q : U) (e : J ⊕ Unit ≃ I) (k : Unit) :
    appendFn p q e (e (.inr k)) = q := by simp [appendFn]

end

section

variable {σ : Type} [Finite σ]

def Quat.group (w : Quat W σ) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    Quat (W.word J) (J × σ) where
  chart I _ _ _ :=
    { D := fun A =>
      ((w.chart (I × J)).D (A.flatten (.refl _))).map fun g =>
        g.select (Equiv.prodAssoc I J σ).symm }

def Raw.group (w : Raw W σ) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    Raw (W.word J) (J × σ) where
  toQuat := w.toQuat.group J
  e := w.e.word J

end

structure HV (W : C.Ob) (σ : Type) where
  letter : QCol σ → FChain W.Lat → EReal
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (I → QCol σ) → FChain (W.word I).Lat → EReal

variable [C.Length] [C.Complete] [C.Rectangle]

structure HV.Valid {σ : Type} [Finite σ]
    (v : HV W σ) (w : Raw W σ) (β : Beta) : Prop where
  word_nonneg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → QCol σ) (c) :
    (w.words.chart p).single.ChainReg c → 0 ≤ v.word p c
  letter_nonneg (x) (c) :
    (w.words.letter x).single.ChainReg c → 0 ≤ v.letter x c
  word_le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → QCol σ) (c) :
    (w.words.chart p).single.ChainReg c → (w.words.chart p).single.withinV c ≤ v.word p c
  word_zero {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (c) :
    (w.words.chart (I := I) 0).single.ChainReg c → v.word (I := I) 0 c = 0
  letter_zero (c) :
    (w.words.letter 0).single.ChainReg c → v.letter 0 c = 0
  upper (x) (c) :
    (w.words.letter x).single.ChainReg c →
    (β.val : EReal) * v.letter x c ≤
      (w.words.letter x).single.withinV c +
        (((1 - β.val) * (w.words.letter x).single.betweenV c - w.e x.cov x.cov : ℝ) : EReal)
  append {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (p : J → QCol σ) (x) (e : J ⊕ Unit ≃ I) (a) (b : _ → _) :
    (w.words.chart p).single.ChainReg a →
    (∀ i, (w.words.letter x).single.ChainReg (b i)) →
    v.word (appendFn p x e) (a.wordAppend b e) =
      v.word p a + ∑ i, (a.mass i : EReal) * v.letter x (b i)

structure Guard.Valid [C.Linear KB] (G : Guard C) (β : Beta) : Prop where
  group {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] {w : Raw W σ} :
    w.Valid β → G.Holds w →
      ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J], G.Holds (w.group J)
  hv {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] {w : Raw W σ} :
    w.Valid β → G.Holds w → ∃ v : HV W σ, v.Valid w β

end C11
end OAI.NumberTheory.BSD.RADCOM
