module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShootTape
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Changing payload through wire isos
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply PIT Filter


open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I}

lemma Match.wl {a b} {f : Tape M a b}
    (h : Match U f) (c : Batch M.N) : Match U (f.wl c) where
  grades := by
    funext i
    rw [grades_mul, grades_mul, h.grades]
  rate := by
    obtain ⟨r,hr,hw⟩ := h.rate
    refine ⟨_, hr, ?_⟩
    filter_upwards [hw] with i hi
    rw [weight_mul, weight_mul, hi, mul_left_comm]
  half := by
    filter_upwards [h.half] with i hi
    obtain ⟨g,e⟩ := hi
    change HalfIso M i ((f.val i).wl (c i))
    refine ⟨g.wl _, ?_⟩
    rw [← Mat.wl_seq, ← Mat.wl_seq]
    exact Or.imp (fun x => by rw [x,Mat.wl_id]) (fun x => by rw [x,Mat.wl_id]) e

lemma wireMatch (a b : Grain M.N) (h : a.w = b.w)
    (e : ∀ i, IsoA ((M.bench i).F (a.aux i)) ((M.bench i).F (b.aux i))) :
    Match U (Shoot.fromWire M a b h (fun i => (e i).hom)).tape where
  grades := by
    funext i
    change (Set.range fun _ : Unit => deg (b.w i)) = (Set.range fun _ : Unit => deg (a.w i))
    rw [h]
  rate := by
    refine ⟨_, tendsto_const_nhds, .of_forall fun i => ?_⟩
    rw [one_mul, Grain.weight_box, Grain.weight_box]
    exact ((M.bench i).rank_eq (e i)).symm
  half := by
    refine .of_forall fun i => ?_
    refine ⟨(Shoot.fromWire M b a h.symm (fun j => (e j).inv)).tape.val i, Or.inl ?_⟩
    apply Mat.ext
    rintro ⟨⟩ ⟨⟩
    erw [Mat.id_same, Mat.seq_at]
    let k : (a.atom i).g = (b.atom i).g := congrArg deg (congrFun h i)
    change (∑ _ : Unit, (Ent.ofEq _ _ k (e i).hom).seq (Ent.ofEq _ _ k.symm (e i).inv)) = _
    erw [Fintype.sum_unique, Ent.ofEq_seq, IsoA.hom_inv]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
