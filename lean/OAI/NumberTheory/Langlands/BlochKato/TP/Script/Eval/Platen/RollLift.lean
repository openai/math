module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.Sampling
public import OAI.NumberTheory.Langlands.AF.Columns
import OAI.NumberTheory.Langlands.AF.ColumnsProd
import OAI.NumberTheory.Langlands.ColumnKernel

/-!
# Resolving lifted columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C]
variable {d e : Type} [Fintype d] [Fintype e] {Y : C}
variable [Division] [TorsionData] [TorsionLaws] [Phases] [Abel C]
variable {I : Type} [Fintype I]

namespace Platen

variable (p : Platen d Y)

def op (z : Still d Y) (c : Param d) (r : Row d I) (i : I) :=
  z.look r.W (shift r.W c (r.coeff i))

def nose (j : p.J) (c : Param d) (r : Row d I) (i : I) :=
  p.first j ≫ₐ op (p.x j) c r i

lemma mem_nose (j) (c) (r : Row d I) (v) :
    v ∈ (bipro.desc (p.nose j c r)).ker ↔
      (p.x j).Tests c r (fun i => p.first j (proj Y i v)) := by
  rw [Mor.mem_ker, bipro.desc_apply]
  simp only [nose,Mor.seq_apply]
  rfl

variable [OpenSea C]

lemma sentence_eq (c) (r : Row d I) :
    p.sentence c r = (bipro.desc (op p.back c r)).ker := by
  ext v
  rw [mem_sentence,Mor.mem_ker,bipro.desc_apply]
  rfl

lemma Resolves.lift {p : Platen d Y} {E : Sb Y} {G : Param d → Sb (Vec I Y)}
    (h : p.Resolves E G) (F : AF C C) (hf : F.Exact) (q : Platen e (F Y))
    {E' : Sb (F Y)} (he : E' ≤ F.sub E)
    (cut : Param e → Param d) (up : Row d I → Row e I)
    (hy : ∀ c r i, op q.back c (up r) i = F.map (op p.back (cut c) r i))
    (hx : ∀ j c r, ∃ a w, ∀ i, q.nose j c (up r) i = F.map (p.nose a (cut c) r i) ≫ₐ w) :
    q.Resolves E' (fun c => F.columns (G (cut c))) := by
  classical
  obtain ⟨s,x,y⟩ := h
  refine ⟨s.image up, ?_, fun c v hv => ?_⟩
  · intro c v hv j r hr
    obtain ⟨r,hrr,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨a,w,eq⟩ := hx j c r
    have hle : G (cut c) ≤ (bipro.desc (p.nose a (cut c) r)).ker :=
      fun v hv => (p.mem_nose ..).mpr (x _ v hv a r hrr)
    have ok : v ∈ F.columns (bipro.desc (p.nose a (cut c) r)).ker :=
      F.subVia_mono _ hle hv
    rw [F.columns_ker_desc hf, Mor.mem_ker] at ok
    rw [← mem_nose,funext eq,← bipro.desc_seq,Mor.mem_ker,Mor.seq_apply,ok,Mor.map_zero]
  let T := Sb.prodPi (fun _ : I => E)
  have eq : T ⊓ G (cut c) = T ⊓ s.inf (p.sentence (cut c)) := by
    ext b
    rw [Sb.mem_inf,Sb.mem_inf,p.sentences]
    exact and_congr_right (fun hb => y _ b hb)
  have eq' := congrArg F.columns eq
  simp only [AF.columns,hf.subVia_inf,hf.subVia_finset_inf] at eq'
  have mv : v ∈ F.columns T := by
    unfold T
    rw [← F.colVia_refl,AF.colVia,F.subVia_prodPi]
    simp only [F.subVia_refl]
    exact fun i => he (hv i)
  have es : F.columns ∘ p.sentence (cut c) = q.sentence c ∘ up := by
    funext r
    simp only [Function.comp_apply,sentence_eq,F.columns_ker_desc hf,funext (hy c r)]
  change F.columns T ⊓ F.columns (G (cut c)) = F.columns T ⊓ s.inf (F.columns ∘ _) at eq'
  rw [← q.sentences,Finset.inf_image,← es]
  have mm := congrArg (fun A => v ∈ A) eq'
  simpa only [Sb.mem_inf,mv,true_and] using iff_of_eq mm

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
