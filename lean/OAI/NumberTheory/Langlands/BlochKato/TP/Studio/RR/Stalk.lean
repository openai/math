module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Spun
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen

/-!
# A countable cofinal path of null threads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K]

structure Stalk (P : Packets K) where
  s : ℕ → Thread K
  r : ℕ → Pair
  p : ℕ → Seam K
  pm n : p n ∈ P.null
  pn n : 0 ≤ p n
  base : s 0 = 0
  step n : s (n+1) = Finsupp.single (r n) (p n) + s n
  mono : Monotone s
  cofinal u : ∃ n, u ≤ s n

theorem Stalk.plain {P : Packets K} (a : Stalk P) (n) : Plain P (a.s n) := by
  induction n with
  | zero => rw [a.base]; exact .zero
  | succ n ih => rw [a.step]; exact (Plain.single _ (a.pm _)).add ih

open Filter

theorem stalk (P : Packets K) : Nonempty (Stalk P) := by
  have inj : Function.Injective (fun r : Pair => (r.i,r.j)) :=
    fun _ _ e => Pair.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  let := inj.countable
  let : Nonempty Pair := ⟨⟨0,1,Nat.zero_lt_succ _⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Pair × ℕ)
  let r n := (f n).1
  let p n := ((f n).2 : ℝ) • P.veil
  have pn n : 0 ≤ p n := fun x => mul_nonneg (Nat.cast_nonneg _) (P.veil_nonneg x)
  let s : ℕ → Thread K := Nat.rec 0 (fun n s => Finsupp.single (r n) (p n) + s)
  have mono : Monotone s :=
    monotone_nat_of_le_succ (fun n =>
      le_add_of_nonneg_left (Finsupp.single_nonneg.mpr (pn n)))
  have nn n : 0 ≤ s n := mono (Nat.zero_le n)
  refine ⟨⟨s,r,p,fun n => P.null.smul_mem _ P.veil_mem,pn,rfl,fun _ => rfl,mono,fun u => ?_⟩⟩
  have ev (q) : ∀ᶠ n in atTop, u q ≤ s n q := by
    obtain ⟨k,l⟩ := exists_nat_gt ((u q).weight 0)
    obtain ⟨n,e⟩ := hf (q,k)
    have a : u q ≤ p n := by
      unfold p
      rw [e]
      exact (P.le_veil _).trans fun x =>
        mul_le_mul_of_nonneg_right l.le (P.veil_nonneg x)
    apply eventually_atTop.mpr
    refine ⟨n+1,fun m le => le_trans a (le_trans ?_ (mono le q))⟩
    change p n ≤ (Finsupp.single (r n) (p n) + s n) q
    rw [show r n = q from congrArg Prod.fst e,Finsupp.add_apply,Finsupp.single_eq_same]
    exact le_add_of_nonneg_right (nn n q)
  obtain ⟨n,h⟩ := ((eventually_all_finite u.support.finite_toSet).mpr (fun q _ => ev q)).exists
  refine ⟨n,fun q => ?_⟩
  by_cases z : u q = 0
  · rw [z]; exact nn n q
  exact h q (Finsupp.mem_support_iff.mpr z)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
