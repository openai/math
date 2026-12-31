module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.StorageOp
public import OAI.NumberTheory.Langlands.OpLength
import OAI.NumberTheory.Langlands.Law.PortVal

/-!
# Transposing a trial
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Active

open CategoryTheory.Langlands

open Law
open scoped Ac

variable {A C N : Ac.{0}} {ι : Type}

def fmt (p : Fmt C ι) : Fmt C.op ι := ⟨p.tgt.op,p.src.op,fun i => (p.arr i).op⟩
def unfmt (p : Fmt C.op ι) : Fmt C ι := ⟨p.tgt.unop,p.src.unop,fun i => (p.arr i).unop⟩

variable [Tensor A] [Tensor N] {F : AF A C} (d : Active F) (k : TFun N A)

lemma retro_trial {x y : A} {n} (g : Fin n → Mor (F x) (F y)) (p : Fmt N (Fin n)) :
    (d.trial k g p).op =
      d.op.trial k.op (x := y.op) (y := x.op) (fun i => (g i).op) (fmt p) := by
  unfold trial
  change (∑ i, (d.wr _ _ ≫ₐ _).op) = ∑ i, _
  apply Finset.sum_congr rfl
  intro i _
  rw [d.wr_natural]
  rfl

variable [Abel N] [Abel N.op] [Measured N] [Fintype ι]

lemma transpose {x y} {r : Fmt N ι → ℝ} (h : AdmissiblePort N x y r) :
    AdmissiblePort N.op y x (r ∘ unfmt) := by
  let f (v : PortVal N ι) : PortVal N.op ι := (v.tgt,v.src,v.rk ∘ unfmt)

  have c : Continuous f := continuous_snd.fst.prodMk (continuous_fst.prodMk
    (continuous_pi fun q => (continuous_apply (unfmt q)).comp continuous_snd.snd))
  refine Set.MapsTo.closure (t := Set.range (fun p : Fmt N.op ι => port p (.id _))) ?_ c h
  rintro _ ⟨p,rfl⟩
  refine ⟨fmt p, PortVal.ext rfl rfl (fun q => ?_)⟩
  exact len_rk_op (Fmt.pair (tensorBi N) p (unfmt q))

variable {d k} [Abel C] [Abel C.op] [Measured C]

public lemma Rote.retro (h : d.Rote k) : d.op.Rote k.op := by
  intro x n g
  let f : Fin n → Mor (F x.unop) (F x.unop) := fun i => (g i).unop
  convert! transpose (h n f) using 1
  funext q
  exact (congrArg (len C.op).rk (retro_trial d k f (unfmt q))).symm.trans (len_rk_op _)

end OAI.NumberTheory.Langlands.Active
