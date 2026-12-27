module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Post

/-!
# Using the post-composition argument
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


theorem Thread.mem {F : Type} [Field F] [NumberField F] {A : AV F} {p : Nat.Primes}
    (hs : SS A p) (hp : ∀ x : A.ShortMW p.val, (∀ u ∈ translations p A, u x = 0) → x = 0)
    (w) (hw : Thread A p w) :
    w ∈ translations p A :=
  post_full _ _ hs (translations_stable p A) hp w hw

namespace Ground

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {p : Nat.Primes}
    (h : Ground P p) (hs : SS A p)
include h hs

theorem translation_of_thread (w) (hw : Thread A p w) :
    w ∈ translations p A :=
  Thread.mem hs h.separates w hw

theorem translation_full (hsml : Small A p) : Surjective (A.translation p.val) :=
  fun w => h.translation_of_thread hs w (hsml.thread w)

theorem translation_iff_respects (hl : Lifts A p) (w) :
    w ∈ translations p A ↔ respects A p w :=
  ⟨respects_of_translation A p _, fun e => h.translation_of_thread hs w (hl.thread w e)⟩

theorem sum_of_paired (b) (hb : Paired A p P b) :
    ∃ (n : ℕ) (u v : Fin n → translations p A),
      ∀ x y, b.val x y = ∑ i, P.eP p.val ((u i).val x) ((v i).val y) :=
  post_pair (residual A p) (translations p A) hs (translations_stable p A)
    h.separates _ _ h.perfect hb

variable (t : A.LiftProfile P p.val)

theorem shift (b) (hb : Paired A p P b) :
    (fun x y => b.val x y) ∈ available t := by
  obtain ⟨n,u,v,e⟩ := h.sum_of_paired hs b hb
  exact available_of_sum t h.odd h.perfect b n u v e

theorem flat (hsml : Small A p) : Flat t :=
  fun b => h.shift hs t b (hsml.paired _ _)

end Ground
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
