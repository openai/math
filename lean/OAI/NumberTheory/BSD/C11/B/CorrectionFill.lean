module

public import OAI.NumberTheory.BSD.C11.B.Correction
public import OAI.NumberTheory.BSD.C11.B.Engine
import OAI.NumberTheory.BSD.C11.B.Assembly

/-! # Correcting variation, conclusion -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open C10 ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable [QEngine] [SlopeTheorem]
variable {G : Stage} [G.Tensor] [G.TensorFlat] [G.TensorVol] [G.Full] {X : G.Obj}
  {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℝ} {β : Set.Ioc (0:ℝ) 1} {e : Biform ι}
  {A : Atlas X ι}

private theorem of_dual
    (hw : A.toScript.Warps) (hv : X.vol = 1) (hn : A.Nice) (ha : A.Width a)
    (hb : β.val = a⁻¹) (hs : ∀ U V, e U V = e V U)
    (hd : A.Dual a (A.additive e).e) :
    let s := A.additive e
    s.Blue β ∧
      ∀ w t x {M : Type 1} [RankLat M] i (h : Degree M),
        Horizontal ((A.col w).d t) (A.W w t) x i h →
        Bridge i ((s.col w).d t).reg (((s.col w).d t).probe x) h β (s.fee w t x) := by
  intro s
  have box := hn.toBase.boxField ha
  have bridge : ∀ w t x {M : Type 1} [RankLat M] i (h : Degree M),
      Horizontal ((A.col w).d t) (A.W w t) x i h →
      Bridge i ((s.col w).d t).reg (((s.col w).d t).probe x) h β (s.fee w t x) := by
    intro w t x M _ i h hor
    rw [hb]
    exact SlopeTheorem.bridge (box w t) (hd w t) hor
  refine ⟨{
    law_spec := {
      model := fun w x => ?_
      perm := hn.perm
      tensor := hn.tensor
    }
    warps := hw
    vol := hv
    top := fun w t => (box w t).top
    bonus := fun w t => ?_
    closed := fun w t => (box w t).closed
    e_split := A.e_additive_split e
  }, bridge⟩
  · obtain ⟨M,I,i,h,hor,hb⟩ := hn.model w x
    refine ⟨M,I,i,h,hor.embed,hor.closed,hor.agree,?_,hb⟩
    rw [← s.fee_one]
    exact bridge _ _ _ _ _ hor
  · refine Atlas.to_bonus hb (fun U V => ?_) (box w t) (hd w t)
    rw [Slate.euler_apply, Slate.euler_apply]
    exact congrArg _ (A.e_additive_symm e hs w U V)

public theorem correction : Correction where
  pin := Atlas.pin
  correct hw hv hn ha hb hd hp := of_dual hw hv hn ha hb
    (Schedule.correct_symm _ _ _ _)
    (Atlas.additive_dual hw hv hn ha hb hd hp)

end OAI.NumberTheory.BSD.C11
