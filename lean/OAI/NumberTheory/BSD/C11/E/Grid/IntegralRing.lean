module

public import OAI.NumberTheory.BSD.C11.E.Grid.Integral
public import OAI.NumberTheory.BSD.C11.Script.Warps
public import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Grid integrality lemmas
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.QColumn

open ShaFiniteness ShaFiniteness.Stage

variable {C : Stage} [C.Full] {X : C.Obj} {ι : Type} [Fintype ι]
variable (D : QColumn ι X)

def integralRing : Subring X.End where
  carrier := {f | D.Integral f}
  zero_mem' z := (D.probe z).chart.integral_zero _ _
  one_mem' z := (D.probe z).chart.integral_id _
  mul_mem' {f g} h h' z :=
    @Chart.Integral.comp _ _ _ (D.probe z).chart (.one X) (.one X) (.one X) g f (h z) (h' z)
  add_mem' {f g} h h' z :=
    @Chart.Integral.add _ _ _ (D.probe z).chart (.one X) (.one X) f g (h z) (h' z)
  neg_mem' {f} h z :=
    @Chart.Integral.neg _ _ _ (D.probe z).chart (.one X) (.one X) f (h z)

@[simp] lemma mem_integralRing (f : X.End) :
    f ∈ D.integralRing ↔ D.Integral f :=
  Iff.rfl

end OAI.NumberTheory.BSD.QColumn

namespace OAI.NumberTheory.BSD.C11
open D ShaFiniteness ShaFiniteness.Stage

variable {C C' : Stage} {X : C.Obj} {Y : C'.Obj}
variable {P S Q T α β : Type}

lemma D.Display.Amplifies.lands {g : Display X P S} {k : Display Y Q T}
    {f : X.End → Y.End} {j : P → Q} {e : T → S}
    (h : g.Amplifies k f j e) (hj : Function.Injective j) {R : Y.End → Prop}
    (hk : k.Lands R) : g.Lands (fun a => R (f a)) where
  rho a := by rw [h.rho]; exact hk.rho _
  shift b := by
    let b' := Function.extend j b 0
    have : b' ∘ j = b := funext fun p => hj.extend_apply ..
    rw [← this, h.shift b' (fun q hq => Function.extend_apply' _ _ q hq)]
    exact hk.shift _

namespace PowGrid
open scoped Quaternion

variable [C.Tensor] [Fintype α] [DecidableEq α] {g : PowGrid X α P S}

def rebase (g : PowGrid X α P S) (β : Type) : PowGrid X β P S where
  one := g.one
  word w := g.word (w.rebase α)

lemma Coherent.rebase (h : g.Coherent) (β : Type) :
    (g.rebase β).Coherent where
  scal w := h.scal (w.rebase α)
  single w i := h.single (w.rebase α) i
  embed w v := h.embed (w.rebase α) (v.rebase α)

variable [C.Full] {s : Script X α}

lemma Integral.scalars (h : g.Integral s) (hc : g.Coherent) :
    s.Scalars g.one.scal :=
  fun w => by rw [← hc.scal w]; exact (h.word w).scal

lemma Integral.rebase [Word.Coherence] [Fintype β] [DecidableEq β]
    (h : g.Integral s) (hs : s.Covariant) (M : Matrix α β ℍ) :
    (g.rebase β).Integral (s.rebase M) where
  one := by
    rw [hs.rebase_base]
    exact h.one.mono (fun _ hi => hi.rebase _)
  word w := (h.word (w.rebase α)).mono (fun _ hi => hi.rebase _)

end PowGrid
end OAI.NumberTheory.BSD.C11
