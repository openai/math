module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.RollLift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.Roller
import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.ED.Width.WidthCone
public import OAI.NumberTheory.Langlands.ED.Code.Shift

/-!
# Liftable products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C] [OpenSea C]
variable {d e : Type} [Fintype d] [Fintype e] {Y Z : C}
variable [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw]

namespace Platen

open CategoryTheory.Langlands

variable (p : Platen d Y) (q : Platen e Z)

variable [Phases] [PhaseLaws] {I : Type}

def row (r : Row d I) (s : Row e I) : Row (d ⊕ e) I where
  W := r.W.sum s.W
  nonneg := r.nonneg.sum s.nonneg
  coeff i := crossFn (r.coeff i) (s.coeff i)
  mem i := gamma_box (r.mem i) (s.mem i)

def ones : Row d I :=
  ⟨0,Width.nonneg_zero,fun _ => 1,fun _ => gamma_one⟩

omit [OpenSea C] [Framed.FlatProductLaw] in
lemma op_ones (z : Still d Y) (c) (i : I) : op z c ones i = aid Y := by
  have h : shift 0 c 1 = 1 := funext fun x => by simp [shift_apply, hol]
  simp only [op,ones,h,z.look_one]
  rfl

omit [OpenSea C] [Framed.FlatProductLaw] in
lemma nose_ones (j c) (i : I) : p.nose j c ones i = p.first j := by
  rw [nose,op_ones,Mor.seq_aid]

variable [Division.Laws] [UnaryLaws]

lemma op_duo (x : Still d Y) (y : Still e Z) (c) (r : Row d I) (s : Row e I) (i) :
    op (x.duo y) c (row r s) i = op x (c ∘ Sum.inl) r i ⊗ₐ op y (c ∘ Sum.inr) s i := by
  simp only [op,row]
  unfold crossFn
  rw [shift_sum _ _ _ (r.coeff i) (s.coeff i)]
  exact Still.duo_look x y (gamma_shift (r.mem i) _) (gamma_shift (s.mem i) _)

omit [Division.Laws] [UnaryLaws] [PhaseLaws] [OpenSea C] [Framed.FlatProductLaw] in
lemma op_back (j) (c) (r : Row d I) (i) :
    op p.back c r i ≫ₐ p.cut.proj j = p.cut.proj j ≫ₐ op (p.y j) c r i :=
  p.back_look ..

lemma op_back_duo (c) (r : Row d I) (s : Row e I) (i) :
    op (p.duo q).back c (row r s) i =
    op p.back (c ∘ Sum.inl) r i ⊗ₐ op q.back (c ∘ Sum.inr) s i := by
  apply (p.duo q).cut.ext_in
  rintro ⟨j,k⟩
  rw [op_back]
  change (p.cut.proj j ⊗ₐ q.cut.proj k) ≫ₐ op ((p.y j).duo (q.y k)) _ _ _ =
    _ ≫ₐ (p.cut.proj j ⊗ₐ q.cut.proj k)
  rw [op_duo, tMap_seq_tMap, tMap_seq_tMap, op_back, op_back]

lemma nose_duo (j k c) (r : Row d I) (s : Row e I) (i) :
    (p.duo q).nose (j,k) c (row r s) i =
    p.nose j (c ∘ Sum.inl) r i ⊗ₐ q.nose k (c ∘ Sum.inr) s i := by
  simp only [nose,duo,op_duo,tMap_seq_tMap]

variable [Abel C] [TensorExact C] [Fintype I]
variable {A : Sb Y} {B : Sb Z}

lemma Resolves.left {p : Platen d Y} {G : Param d → Sb (Vec I Y)}
    (hp : p.Resolves A G) :
    (p.duo q).Resolves (A.tensor B) (fun c => (tRight Z).columns (G (c ∘ Sum.inl))) := by
  refine hp.lift _ (tRight_exact Z) _ ?_ _ (row · ones) (fun c r i => ?_) ?_
  · rw [← Sb.tensor_top]; exact Sb.tensor_mono le_rfl le_top
  · rw [op_back_duo,op_ones]; rfl
  · rintro ⟨j,k⟩ c r
    refine ⟨j,p.D ◁ₐ q.first k,fun i => ?_⟩
    rw [nose_duo,nose_ones]
    exact (wr_seq_wl ..).symm

lemma Resolves.right {q : Platen e Z} {G : Param e → Sb (Vec I Z)}
    (hq : q.Resolves B G) :
    (p.duo q).Resolves (A.tensor B) (fun c => (tLeft Y).columns (G (c ∘ Sum.inr))) := by
  refine hq.lift _ (tLeft_exact Y) _ ?_ _ (row ones) (fun c r i => ?_) ?_
  · rw [← Sb.top_tensor]; exact Sb.tensor_mono le_top le_rfl
  · rw [op_back_duo,op_ones]; rfl
  · rintro ⟨j,k⟩ c r
    refine ⟨k,p.first j ▷ₐ q.D,fun i => ?_⟩
    rw [nose_duo,nose_ones]
    exact (wl_seq_wr ..).symm

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
