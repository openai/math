module

public import OAI.NumberTheory.BSD.C11.Script.Warps
public import OAI.NumberTheory.BSD.C11.E.Grid.WordSlot
import OAI.NumberTheory.BSD.C09.Chart.Follows
import OAI.NumberTheory.BSD.C08.Slot.NAction
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Integrality on words

For a script with the tensor rule, an endomorphism acting in one
slot is integral if locally integral at that slot's probe.
Similarly for a full tensor of endomorphisms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11

variable {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type}

namespace Word

/-- Tensor action on word. -/
def act (w : Word X ι) (f : w.idx → X.End) : w.obj.End :=
  w.repr.symm.hom ∘ₒ Hom.tensor f ∘ₒ w.repr.hom

theorem act_sq (w : Word X ι) (f : w.idx → X.End) :
    Sq w.repr.hom w.repr.hom (w.act f) (Hom.tensor f) :=
  Sq.of_apply (fun _ => w.repr.apply_symm_apply _)

theorem act_eq_of_sq (w : Word X ι) {f : w.idx → X.End} {g : w.obj.End}
    (h : Sq w.repr.hom w.repr.hom g (Hom.tensor f)) : w.act f = g :=
  Hom.ext fun _ => w.repr.injective (((w.act_sq f).w_apply _).trans (h.w_apply _).symm)

theorem add_act (u v : Word X ι) (f : u.idx ⊕ v.idx → X.End) :
    (u.add v).act f = u.act (f ∘ Sum.inl) ⊗ₕ v.act (f ∘ Sum.inr) :=
  (u.add v).act_eq_of_sq (((u.act_sq _).tens (v.act_sq _)).vert (tensorSum_sq f).vinv)

theorem perm_act (u v : Word X ι) (e : u.idx ≃ v.idx) (f : v.idx → X.End) :
    Sq (u.permObj v e).hom (u.permObj v e).hom (u.act (f ∘ e)) (v.act f) :=
  (u.act_sq _).vert ((tensorEquiv_sq e f).vert (v.act_sq f).vinv)

theorem bind_act (u : Word X ι) (v : Word u.obj u.axis)
    (f : v.idx × u.idx → X.End) :
    (u.bind v).act f = v.act (fun i => u.act fun j => f (i,j)) :=
  (u.bind v).act_eq_of_sq ((v.act_sq _).vert
    ((Sq.tensor (fun i => u.act_sq (fun j => f (i,j)))).vert (tensorProd_sq f).vinv))

theorem act_mulSingle [G.TensorVol] [G.Strict] (w : Word X ι) (i : w.idx) (f : X.End) :
    w.act (Pi.mulSingle i f) = (w.slot i).end f := by
  rw [slot, Slot.comp_end, Slot.single_end, tensorOneEnd_apply]
  exact (Slot.iso_end_eq_of_sq (w.act_sq _).vinv).symm

variable [Fintype ι] [DecidableEq ι]

theorem one_act (f : Unit → X.End) :
    (one X ι).act f = f () :=
  (one X ι).act_eq_of_sq (tensorOne_sq f).vinv

theorem of_act (j : Type) [Fintype j] [DecidableEq j] [Nonempty j]
    (f : j → X.End) :
    (of X ι j).act f = Hom.tensor f :=
  (of X ι j).act_eq_of_sq (.vid _)

end Word

namespace Script.Warps

variable [G.TensorVol] [G.TensorFlat] [G.Full]
variable [Fintype ι] [DecidableEq ι] {S : Script X ι}

theorem integral_act (h : S.Warps) (w : Word X ι) (x : QCol w.axis)
    {f : w.idx → X.End} (hf : ∀ i, (S.base.probe (w.localize x i)).Integral (f i)) :
    ((S.col w).probe x).Integral (w.act f) := by
  induction w using Word.induction with
  | one =>
    rw [Word.one_act]
    exact hf ()
  | add u v hu hv =>
    rw [Word.add_act, ← Matrix.fromRows_toRows x]
    exact h.integral_tens u v x.toRows₁ x.toRows₂
      (hu _ (fun i => hf (.inl i))) (hv _ (fun i => hf (.inr i)))
  | perm u v e hu =>
    apply ((h.perm u v e x).integral_iff (u.perm_act v e f).w).mp
    refine hu _ fun i => ?_
    rw [Shape.localize_perm]
    exact hf _

theorem integral_slot (h : S.Warps) (w : Word X ι) (x : QCol w.axis)
    (i : w.idx) {f : X.End} (hf : (S.base.probe (w.localize x i)).Integral f) :
    ((S.col w).probe x).Integral ((w.slot i).end f) := by
  rw [← Word.act_mulSingle]
  refine h.integral_act _ _ fun j => ?_
  rcases eq_or_ne j i with rfl|hne
  · rw [Pi.mulSingle_eq_same]; exact hf
  · rw [Pi.mulSingle_eq_of_ne hne]
    exact Chart.integral_id ..

theorem integral_tensor (h : S.Warps) (j : Type) [Fintype j] [DecidableEq j] [Nonempty j]
    (x : QCol (j × ι)) {f : j → X.End}
    (hf : ∀ i, (S.base.probe ((Shape.of ι j).localize x i)).Integral (f i)) :
    ((S.col (.of X ι j)).probe x).Integral (Hom.tensor f) := by
  rw [← Word.of_act (ι := ι) j f]
  exact h.integral_act (.of X ι j) x hf

end Script.Warps
end OAI.NumberTheory.BSD.C11
