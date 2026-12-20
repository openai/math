module

public import OAI.NumberTheory.BSD.Cat.Joint
public import OAI.NumberTheory.BSD.Cat.FunDefs
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Functoriality of joint monos and epis
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj
variable {C D : Stage} {F : AddFun C D}
variable {ι : Type*} [Finite ι] {A : ι → C.Obj} {X : C.Obj}
variable {a : ι → D.Obj} {x : D.Obj}

namespace JointMono

variable {f : ∀ i, X ⟶ₒ A i}

theorem map (hf : JointMono f) (F : AddFun C D) [F.LExact] :
    JointMono (fun i => F.map (f i)) := by
  classical
  cases nonempty_fintype ι
  have h (s : Finset ι) :
      s.inf (fun i => (F.map (f i)).ker) = F.cut (s.inf (fun i => (f i).ker)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, F.cut_inf, F.cut_ker, ih]
  exact of_inf_ker (by rw [h, hf.inf_ker, F.cut_bot])

theorem link [F.LExact] (hf : JointMono f)
    (l : F.Link X x) (m : ∀ i, F.Link (A i) (a i))
    {g : ∀ i, x ⟶ₒ a i} (h : ∀ i, l.relHom (m i) (f i) (g i)) :
    JointMono g := by
  rw [← show (fun i => l.map (m i) (f i)) = g from funext h]
  exact ((hf.map F).precomp l.iso.symm.injective).postcomp (fun i => (m i).iso.injective)

end JointMono

namespace JointEpi

variable {f : ∀ i, A i ⟶ₒ X}

theorem map (hf : JointEpi f) (F : AddFun C D) [F.RExact] :
    JointEpi (fun i => F.map (f i)) := by
  classical
  cases nonempty_fintype ι
  have h (s : Finset ι) :
      s.sup (fun i => (F.map (f i)).range) = F.cut (s.sup (fun i => (f i).range)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, F.cut_sup, F.cut_range, ih]
  exact of_sup_range (by rw [h, hf.sup_range, F.cut_top])

theorem link [F.RExact] (hf : JointEpi f)
    (m : ∀ i, F.Link (A i) (a i)) (l : F.Link X x)
    {g : ∀ i, a i ⟶ₒ x} (h : ∀ i, (m i).relHom l (f i) (g i)) :
    JointEpi g := by
  rw [← show (fun i => (m i).map l (f i)) = g from funext h]
  exact ((hf.map F).precomp (fun i => (m i).iso.symm.surjective)).postcomp l.iso.surjective

end JointEpi

end OAI.NumberTheory.ShaFiniteness.Stage
