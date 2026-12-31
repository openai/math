module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Value
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar

/-!
# Meaning of printed signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

variable [Finite M] [Nontrivial N]
variable [RawLaw] [Assembly.Theorem]
variable {a : Apt N} {P : UpgradeProgram p M}
variable [Process] [Helpers]

namespace Printer

variable (A : Printer P a)
variable {b t : ℝ} {f : L → M} {D : Stage p N κ} {u v w : World D}
variable {m : Ω → ℕ} {hm : Tendsto m D.U atTop} {e : Perms Ω}

lemma means_eval {r : Ω → P.R → QpBar p} {ρ : P.R → D.model.A w t}
    (hs : (A.stack D hm r t f e).In w)
    (hr : ∀ j, w.Means t (Raw.scalars (fun n => r n j)) (ρ j)) :
    w.Means t (A.stack D hm r t f e).signal (w.evalProgram P a t f ρ) := by
  let z (n) := (A.atlas.page (D.c n) (m n)).place t (f ∘ κ n) (e n)
  let Y := Sum.elim (fun j n => (z n).x j) (fun j => Raw.scalars (fun n => r n j))
  have he : (A.stack D hm r t f e).signal = MvPolynomial.aeval Y P.polynomial := by
    funext n
    change run (z n).x P.polynomial (r n) = _
    rw [run,Raw.aeval_apply]
    congr 2
    funext j
    cases j <;> rfl
  rw [he]
  refine World.means_poly _ ?_
  rintro (j|j)
  · exact A.atlas.accurate t f e hm hs j
  · exact hr j

lemma means_value {r : P.R → QpBar p}
    (hs : (A.stack D hm (fun _ => r) t f e).In w) :
    w.Means t (A.stack D hm (fun _ => r) t f e).signal (w.value P a t f r) :=
  A.means_eval hs fun _ => World.means_const _

lemma means_bounded {r : Ω → P.R → QpBar p}
    (hs : (A.stack D hm r t f e).In w)
    {d} (hr : ∀ n j, Grade (r n j) d) :
    w.Means t (A.stack D hm r t f e).signal
      (w.evalProgram P a t f
        (fun j => D.model.val w t (Raw.scalars (fun n => r n j)))) :=
  A.means_eval hs fun j =>
    (World.Val.mean (World.val_scalars (.of_forall fun n => hr n j))).1

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
