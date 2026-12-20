module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.EvalExact
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Good
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps

/-! Evaluation arrows in integral base frames. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Op

open Sheet AG

variable {k : Type} [Field k] {X : Space k} {C : Sheet} [C.Linear k] {W : C.Ob}
variable {S : Shell C} {c : Chart S ℝ} {F A B : S.F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : C.Stack ι} {t : C.Stack κ}
variable {P : Op W X}

namespace Integral
variable (h : P.Integral c F) (hc : c.Law)
variable (hs : c.Stable s (fun _ => F) A) (ht : c.Stable t (fun _ => F) B)

include h hc hs ht

theorem integral_actArr (M : Matrix κ ι P.A) :
    c.Integral A B (P.actArr s t M) :=
  hs.integral_mat hc ht (fun i j => h (M i j))

variable [DecidableEq κ]

theorem integral_arr (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn)
    (f : Matrix κ ι X.Fn) :
    c.Integral A B (P.arr s t e e' f) :=
  h.integral_actArr hc hs ht _

variable [DecidableEq ι]

theorem tight_actArr {M : Matrix κ ι P.A} (hm : Mat.SplitMono M ∨ Mat.SplitEpi M) :
    c.Tight A B (P.actArr s t M) := by
  have eta : S.η F = W := (h 0).on.src.symm.trans (P.act 0).on.src
  have es : ∀ i, s.part i = W := fun i => (hs.part i).trans eta
  have et : ∀ i, t.part i = W := fun i => (ht.part i).trans eta
  have hi := h.integral_actArr hc hs ht M
  rcases hm with ⟨N,hn⟩ | ⟨N,hn⟩
  · apply hi.tight_section hc (h.integral_actArr hc ht hs N)
    rw [← P.actArr_mul es et es, hn, P.actArr_one es, hs.total]
  · apply hi.tight_retraction hc (h.integral_actArr hc ht hs N)
    rw [← P.actArr_mul et es et, hn, P.actArr_one et, ht.total]

theorem tight_arr {U : Bundle X ι} {V : Bundle X κ}
    {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn} {f : Matrix κ ι X.Fn}
    (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V)
    (hm : Mat.SplitMono f ∨ Mat.SplitEpi f) :
    c.Tight A B (P.arr s t e e' f) :=
  h.tight_actArr hc hs ht (hm.imp (P.readMat_splitMono he he' hf) (P.readMat_splitEpi he he' hf))

end Integral
end OAI.NumberTheory.BSD.RADCOM.C11.Op
