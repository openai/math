module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Rep
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {n : ℕˢ}

/-- Chain criterion insensitive to global size. -/
theorem Ray.chain {f : ℕˢ → E.Ray} (l : Legal f) (m : (n:ℝˢ) ≼ₐ[p.val] 1)
    (h : ∀ i : HFin n, f (hval i) ≈ᵣ[p] f (hval i + 1)) :
    f 0 ≈ᵣ[p] f n := by
  let d := (f 0).d2 (f n)
  have dd : 0 ≤ d := d2_nonneg ..
  let check i := ((f i).pair (f n) - (f i).pair (f 0)) / (1 + d)
  have lc : Legal check := by unfold check; simp only [div_eq_mul_inv]; legal
  have : G.Small (HFin n) := Scale.small_hFin (by rtrop)
  have e : check n - check 0 =ₐ[p] 0 := by
    have sh : G.res (hcard (HFin n)) ≼ₐ[p] 1 := by rw [hcard_hFin]; rtrop
    rw [← lc.sum_step n]
    focus_sum; intro i; unfold check
    rw [← sub_div,sub_sub_sub_comm]
    unfold d
    xtrop only [(f (hval i)).quad_cs (f (hval i+1)) (f 0) (f n), h i]
  unfold check at e
  have eq : d = (f n).pair (f n) - (f n).pair (f 0) -
        ((f 0).pair (f n) - (f 0).pair (f 0)) := by
    unfold d; rw [d2_formula,energy,energy,(f n).pair_comm (f 0)]; ring
  rw [← sub_div, ← eq] at e
  change d ≺ₐ[p] 1; trop only [e,dd]

open Lookup
variable {U R I : NSA.Obj.{0}}

theorem align_apply (g : HPerm (Packet U)) (x : Tape U R) (r) :
    align g x r = g (x r) := by standardize; rfl

theorem align_mul (g h : HPerm (Packet U)) :
    align (R:=R) (g*h) = align g * align h := by standardize; rfl

theorem align_one : align (U:=U) (R:=R) 1 = 1 := by standardize; rfl

theorem mem_himage {σ : HPerm U} {S u} :
    u ∈ himage σ S ↔ ∃ i ∈ S, σ i = u := by standardize; exact Finset.mem_map

theorem sew_apply (σ : HPerm U) (x u) : sew σ x (σ u) = x u := by
  standardize; exact Local.here ..

variable [HFinite U] [HFinite R] [Testable (Tape U R)] {V : C.Obj} {pos : 0 < V.dim}

/-- Covariance on pure moves and on coordinate permutations. -/
structure Keyed (p : G.R) (menu : Menu U) (X : HFinset U → (room (Tape U R) pos).Ray) : Prop where
  reads (S) (x y : Tape U R) (h : ∀ r i, i ∈ S → x r i = y r i) : X S x = X S y
  key (S) (g) (hg : g ∈ menu) (ok : Pure g S) : (X S).pull (align g) ≈ᵣ[p] X S
  perm (S) (σ : HPerm U) : (X (himage σ S)).pull (align (sew σ)) ≈ᵣ[p] X S

theorem Ray.word {X : (room (Tape U R) pos).Ray} {w : HFin n ⟶ᵢ HPerm (Packet U)}
    (m : (n:ℝˢ) ≼ₐ[p.val] 1) (step : ∀ i, X.pull (align (w i)) ≈ᵣ[p] X) :
    X.pull (align (hword w)) ≈ᵣ[p] X := by
  have e : X.pull (align (hsuffix w 0)) ≈ᵣ[p] X.pull (align (hsuffix w n)) :=
    chain (f := fun i => X.pull (align (hsuffix w i))) (by legal) m (fun i => by
      rw [hsuffix_mul,align_mul,pull_mul]
      exact (step i).pull _)
  rwa [hsuffix_zero,hsuffix_end,align_one,pull_self] at e

namespace Keyed

variable {source : Menu I} {menu : Menu U} {m : ℕˢ}
variable {X : HFinset U → (room (Tape U R) pos).Ray}
    (k : Keyed p menu X) (scripts : Scripts source menu m)
    (short : (hlength m (hcard I):ℝˢ) ≼ₐ[p.val] 1)
include k scripts short

/-- Activate on one block large enough for scratch within reading
(more precisely, the reading in the ambient packet must be large). -/
theorem block {g} (req : g ∈ source) (e : Patch I U) (r : HFinset U) (s : HFinset I)
    (eq : ∀ i, e i ∈ r ↔ i ∈ s)
    (large : m*(m+1) + hcard I ≤ HFinset.card r)
    (pres : Preserves g s) :
    (X r).pull (align (implant e g)) ≈ᵣ[p] X r := by
  obtain ⟨σ,w,wk,a⟩ := scripts.event req e r s eq large pres
  apply ((k.perm r σ).symm.pull _).trans
  have v : (X (himage σ r)).pull (align (hword w)) ≈ᵣ[p] X (himage σ r) :=
    Ray.word short (fun i => k.key _ _ (wk i).1 (wk i).2)
  refine Ray.Near.trans ?_ ((v.pull _).trans (k.perm r σ))
  have eq : ((X (himage σ r)).pull (align (sew σ))).pull (align (implant e g)) =
      ((X (himage σ r)).pull (align (hword w))).pull (align (sew σ)) := by
    ext1; funext x; dsimp only [labEval]
    apply k.reads
    intro z u m
    obtain ⟨i,h,rfl⟩ := mem_himage.mp m
    rw [align_apply,sew_apply,align_apply,align_apply,align_apply,a _ _ h]
  rw [eq]

/-- Echo invariance: replication ensures large enough reading unless trivial. -/
theorem echo_key {g} (req : g ∈ source) (e : FieldPatch n I U) (r : HFinset U) (s : HFinset I)
    (eq : ∀ j i, slotAt e j i ∈ r ↔ i ∈ s) (pres : Preserves g s)
    (many : m*(m+1) + hcard I ≤ n) (small : (n:ℝˢ) ≼ₐ[p.val] 1) :
    (X r).pull (align (echo e g)) ≈ᵣ[p] X r := by
  by_cases nonempty : ∃ i, i ∈ s
  · rw [echo_word]
    refine Ray.word small (fun j => by
      rw [echo_step]
      apply k.block scripts short req (slotAt e j) r s (eq j) _ pres
      apply many.trans
      obtain ⟨i,h⟩ := nonempty
      simp only [slotAt_apply] at eq
      standardize with eq h
      simpa using Fintype.card_le_of_injective (fun j => (⟨e (j,i),(eq j i).mpr h⟩ : r))
        (fun _ _ z => congrArg Prod.fst (e.injective (congrArg Subtype.val z))))
  · have a : (X r).pull (align (echo e g)) = X r := by
      ext1; funext x; dsimp only [labEval]
      apply k.reads; intro z u m
      rw [align_apply,echo_off]
      rintro j i rfl
      exact nonempty ⟨i,(eq j i).mp m⟩
    rw [a]

end Keyed
end OAI.NumberTheory.RankCircuits.XTR.Lab
