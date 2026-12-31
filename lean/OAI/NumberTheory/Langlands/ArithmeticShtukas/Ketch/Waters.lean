module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Voyage.Gulf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Stove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.VPath

/-!
# Align the arc geometry for vertical comparisons
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArcRY VTraj Filter
open scoped _root_.Topology

variable {I J A M : Type} {U : UFrame I} {V : UFrame J} {R : UFrame M}
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable (v : Voyage U V) (w : Winter U V R)
variable (p : Nat.Primes) (l : g.setup.Scope p) (q : Spark g)

namespace Voyage

lemma depth (j : J) : (v.d j).1 = (v.ν j).1 * (v.ratio j).1 := by
  rw [mul_comm]
  exact (div_mul_cancel₀ _ (v.ν j).2.ne').symm

section

variable {B : Type} [Fintype B] (x y : B) (Z : UFrame A)

abbrev outbound : Passage p y U (v.sky p x Z) :=
  (longTrip p x y (AddAngle.frame V Z) (v.ν ∘ Sigma.fst) (v.ratio ∘ Sigma.fst)).pre
    (v.morning Z)

abbrev back : Passage p y U (v.sky p x Z) :=
  (thinTrip p x y (AddAngle.frame V Z) (v.ν ∘ Sigma.fst) (v.ratio ∘ Sigma.fst)
    (v.d ∘ Sigma.fst)).pre (v.morning Z)

lemma out_valid [DecidableEq B] : (v.outbound p x y Z).Valid :=
  (long_valid ..).pre _

lemma back_valid [DecidableEq B] (h : Tendsto (fun j => (v.d j).1) V.f (𝓝 0)) :
    (v.back p x y Z).Valid :=
  (thin_valid p x y _ _ _ _ (h.comp (AddAngle.branch V Z).tendsto)
    (fun _ => v.depth _)).pre _

end

section

variable {s : Stage g.d.N} (x y : s.Packet) (Z : UFrame A)

lemma out_horizontal :
    (fun j => ((v.outbound p x y Z).isle g l q.colors j).T false) =
      (v.longLine p x Z).T l q :=
  funext fun _ => Passage.eq_horizontal _ _ _ _ _ _ rfl (fun _ _ => rfl)

end

section

variable (s : Stage g.d.N) (h : s.size < g.d.N)

abbrev x {N} (s : Stage N) (h : s.size < N) : (s.next h).Packet :=
  s.tail.castSucc

abbrev y {N} (s : Stage N) (h : s.size < N) : (s.next h).Packet :=
  Fin.last _

lemma back_horizontal (h : s.size < g.d.N) (Z : UFrame A) :
    (fun j => ((v.back p (x s h) (y s h) Z).isle g l q.colors j).T false) =
      (v.line p (x s h) Z (s := s) Fin.castSucc).T l q := by
  funext j
  let lags := lag j
  let k' : (s.next h).Packet → ℤ := lags ∘ Fin.castSucc ∘ s.merge
  have eq : k' ∘ (s.next h).pack = lags ∘ Fin.castSucc ∘ s.pack := by
    funext i
    simp only [k', Function.comp_apply, s.merge_pack h]
  change _ = g.plainLag l (lags ∘ Fin.castSucc ∘ s.pack) q.colors
  rw [← eq]
  apply Passage.eq_horizontal
  · simp only [y, k', Function.comp_apply, s.merge_last]
    rfl
  · intro i ne
    obtain ⟨i,rfl⟩ : ∃ i', Fin.castSucc i' = i := by
      induction i using Fin.lastCases with
      | last => cases ne rfl
      | cast i => exact ⟨i,rfl⟩
    simp only [k',Function.comp_apply,s.merge_castSucc]
    rfl

end

end Voyage

lemma Winter.Thin.valid {B : Type} [Fintype B] [DecidableEq B]
    (x y : B) (Z : UFrame A) (h : w.Thin) :
    (w.voyage.back p x y Z).Valid :=
  w.voyage.back_valid p x y Z (w.b.limits (.of_forall h.small))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
