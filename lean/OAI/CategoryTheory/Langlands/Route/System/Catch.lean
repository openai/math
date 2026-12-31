module

public import OAI.CategoryTheory.Langlands.Route.System.Routes
public import Mathlib.Basic.Finite.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas
/-!
# Capturing persistent length by sequences
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Route.System

open NumberTheory.Langlands

open scoped Ac

universe u

open Filter
open scoped ENNReal

variable {C : Ac} {I : Type*} [Preorder I]

def select (X : System C I) (p : ℕ →o I) : SeqA C :=
  SeqA.mk (fun n => X.atI (p n)) (fun _ => X.step (p.monotone (Nat.le_succ _)))

theorem select_tr (X : System C I) (p : ℕ →o I) {n m} (h : n ≤ m) :
    SeqA.tr (X.select p) h = X.step (p.monotone h) := by
  induction h using Nat.leRec with
  | refl => rw [SeqA.tr_refl, X.refl]; rfl
  | le_succ_of_le h ih =>
    rw [SeqA.tr_succ _ h, ih,
      X.seq (p.monotone h) (p.monotone (Nat.le_succ _))]
    rfl


variable [Abel C] [Measured C]

theorem live_le_select (X : System C I) (p : ℕ →o I) (n) :
    X.live (p n) ≤ SeqA.live (X.select p) n := by
  apply SeqA.le_live
  intro m h
  rw [X.select_tr]
  exact X.live_le _

/-- Both bounds: lengths agree, and the selected stages suffice to compute
the original supremum. -/
structure Catches (p : ℕ →o I) (X : System C I) : Prop where
  enough : X.length ≤ ⨆ n, X.live (p n)
  length : SeqA.length C (X.select p) = X.length

private def Advances (X : System C I) (q : ℝ≥0∞) (i j : I) : Prop :=
  (q < X.length → q < X.live j) ∧ (X.length < q → ∀ h : i ≤ j, X.rank h < q)

private theorem test [IsDirectedOrder I]
    (X : System C I) (q : ℝ≥0∞) (i : I) : ∀ᶠ j in atTop, X.Advances q i j := by
  unfold Advances
  rw [eventually_and, eventually_all, eventually_all]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := lt_iSup_iff.mp h
    exact (eventually_ge_atTop k).mono fun _ h' => hk.trans_le (X.live_mono h')
  · intro h
    have hi := (le_iSup X.live i).trans_lt h
    obtain ⟨k,hk⟩ := iInf_lt_iff.mp hi
    obtain ⟨hik,hr⟩ := iInf_lt_iff.mp hk
    exact (eventually_ge_atTop k).mono fun _ h' _ => (X.rank_trans_le hik h').trans_lt hr


private theorem enoughTests (q : ℕ → ℝ≥0∞)
    (hq : ∀ a b : ℝ≥0∞, a < b → ∀ N, ∃ n ≥ N, a < q n ∧ q n < b)
    (p : ℕ →o I) (X : System C I)
    (h : ∀ n, X.Advances (q n) (p n) (p (n+1))) : X.Catches p := by
  have hs : X.length ≤ ⨆ n, X.live (p n) := by
    by_contra! hn
    obtain ⟨n, -, h₁, h₂⟩ := hq _ _ hn 0
    exact (h₁.trans ((h n).1 h₂)).not_ge (le_iSup (fun n => X.live (p n)) _)
  refine ⟨hs, ?_⟩
  rw [SeqA.length_eq]
  apply le_antisymm _ (hs.trans (iSup_mono (X.live_le_select p)))
  apply iSup_le
  intro N
  by_contra! hn
  obtain ⟨n, hN, h₁, h₂⟩ := hq _ _ hn N
  have hi := SeqA.live_le (X.select p) (Nat.le_succ n)
  rw [X.select_tr] at hi
  exact (h₂.trans_le ((SeqA.live_monotone _ hN).trans hi)).not_ge ((h n).2 h₁ _).le


variable [IsDirectedOrder I] [Nonempty I]

theorem catch_many {A : Type*} [Finite A] (X : A → System C I) :
    ∃ p : ℕ →o I, ∀ a, (X a).Catches p := by
  let q (n : ℕ) := TopologicalSpace.denseSeq ℝ≥0∞ n.unpair.2
  have hq (a b : ℝ≥0∞) (h : a < b) (N) : ∃ n ≥ N, a < q n ∧ q n < b := by
    obtain ⟨k,hk⟩ :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0∞).exists_mem_open isOpen_Ioo (exists_between h)
    refine ⟨_,Nat.left_le_pair N k,?_⟩
    unfold q
    rw [Nat.unpair_pair]
    exact hk
  have aux (n : ℕ) (i : I) : ∃ j ≥ i, ∀ a, (X a).Advances (q n) i j :=
    ((eventually_ge_atTop i).and (eventually_all.mpr (fun a => test (X a) (q n) i))).exists
  choose f hf he using aux
  let g := Nat.rec (motive := fun _ => I) (Classical.arbitrary I) f
  let p : ℕ →o I := ⟨g, monotone_nat_of_le_succ fun n => hf n (g n)⟩
  exact ⟨p, fun a => enoughTests q hq p (X a) (fun n => he n (g n) a)⟩

theorem catch_three (X Y Z : System C I) :
    ∃ p, X.Catches p ∧ Y.Catches p ∧ Z.Catches p :=
  let ⟨_,h⟩ := catch_many fun
    | none => X
    | some false => Y
    | some true => Z
  ⟨_,h none,h (some false),h (some true)⟩

end OAI.CategoryTheory.Langlands.Route.System
