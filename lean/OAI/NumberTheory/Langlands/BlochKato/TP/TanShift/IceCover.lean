module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.IceSpread

/-! # Rounding with ice -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale
open scoped TargetRingTC

namespace TanShift

variable {E : Point} (T : TanShift E) (U : Zoom T.target)
variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
variable (I : Batch)
variable (A : ∀ n, ProLattice E (X n))

local notation "Z" => TanShift.zoom T U
local notation "cold" => Zoom.ice U (tray I (fun n => ProLattice.cloud (A n) T))

section Entry

variable (off : ∀ n, I n → Prop) (n : ℕ)

private def strength : ℝ := 2 + Fintype.card (I n) * (A n).v

private lemma strength_two : 2 ≤ strength I A n :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (A n).v_nn)

private def roundPair : Set ((I n → (A n).Fiber T) × (I n → T.copy (X n))) :=
  {p | ∀ i,
    p.1 i - (A n).lat T (p.2 i) ∈ (A n).disk T ((A n).margin (strength I A n)) ∧
    (off n i → p.2 i = 0)}

private lemma stable_roundPair :
    T.target.Stable (T.roundPair I A off n) := by
  rintro m ⟨x,y⟩ h i
  refine ⟨?_, ?_⟩
  · change m • x i - (A n).lat T (m • y i) ∈ _
    rw [T.target.equivar_linearMap]
    rw [← smul_sub]
    exact ((A n).disk_compact T _).stable m (h i).1
  · intro hi
    change m • y i = 0
    rw [show y i = 0 from (h i).2 hi,smul_zero]

private lemma force_roundPair (x : I n → (A n).Fiber T) (hx : ∀ i, off n i → x i = 0) :
    T.target.Force 1 (fun m => ∃ y, (m • x, y) ∈ T.roundPair I A off n) := by
  have p := strength_two I A n
  have q := (A n).one_margin (show 1 ≤ strength I A n by linarith)
  have v : 0 ≤ (A n).v / strength I A n := div_nonneg (A n).v_nn (by positivity)
  have entry (i : I n) : T.target.Force _ (fun m => ∃ y,
      m • x i - (A n).lat T y ∈ (A n).disk T ((A n).margin (strength I A n)) ∧
      (off n i → y = 0)) :=
    (Point.Force.of_h v ((A n).lat_cover T p) (mem_univ (x i))).imp (by
      rintro m ⟨y,hy⟩
      by_cases hi : off n i
      · refine ⟨0, ?_, fun _ => rfl⟩
        rw [hx i hi,smul_zero,map_zero,sub_zero, ← ProLattice.cloud_ball _ T (by positivity)]
        exact ACloud.zero ..
      · exact ⟨y,hy,fun k => (hi k).elim⟩)
  refine ((Point.Force.pi entry).mono ?_).imp fun m hm => ?_
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ← mul_div_assoc, div_le_one (by positivity)]
    unfold strength
    linarith
  · choose y hy using hm
    exact ⟨y,hy⟩

end Entry

theorem spread_round_sparse {C : ℕ} (fixed : ∀ n, (A n).C = C) (v : QP' (fun n => (A n).v))
    (off : ∀ n, I n → Prop)
    (x : U.Obj (fun n => I n → (A n).Fiber T))
    (hx : ∀ᶠ ω in U.env, ∀ i, off (U.idx ω) i → U.rep x ω i = 0) :
    ∃ y, T.spread U I A y - x ∈ cold 1 ∧
      ∀ᶠ ω in (Z).env, ∀ i, off ((Z).idx ω) i → (Z).rep y ω i = 0 := by
  have sol := U.solve (T.roundPair I A off)
    (Eventually.of_forall (T.stable_roundPair I A off)) x
  have stable n : T.target.Stable {z | ∃ y, (z,y) ∈ T.roundPair I A off n} := by
    rintro m z ⟨y,hy⟩
    have hu := T.stable_roundPair I A off n m hy
    exact ⟨m • y,hu⟩
  obtain ⟨z,hz⟩ := sol (U.mem_set.mp <|
    U.reflect_force (x := x) (Eventually.of_forall stable)
    (hx.mono fun _ e => T.force_roundPair I A off _ _ e))
  obtain ⟨y,rfl⟩ := (T.assocPi U I X).surjective z
  refine ⟨y, ?_, ?_⟩
  · let l (n : ℕ) := (A n).margin (strength I A n)
    have p n : 0 < l n := lt_of_lt_of_le zero_lt_one
      ((A n).one_margin ((by norm_num : (1:ℝ) ≤ 2).trans (strength_two I A n)))
    rw [← neg_sub]
    refine Submodule.neg_mem _ ⟨uf.cls l,?_,?_,?_⟩
    · ultra; exact Eventually.of_forall p
    · have hs : QP' (strength I A) := QP'.add (qp_std _) (QP'.mul I.small v)
      simp only [l,ProLattice.margin,fixed]
      change QP (uf.std ((C:ℝ)^2) * uf.cls (strength I A)^C)
      exact (qp_std _).mul (QP.pow hs _)
    · rw [mul_one,U.floe_cls,U.mem_set]
      filter_upwards [U.rep_sub x (T.spread U I A y),T.rep_spread U I A y,hz] with ω e f g
      rw [e,mem_tray_ball]
      intro i
      rw [Pi.sub_apply,f,ProLattice.cloud_ball _ T (p _).le]
      exact (g i).1
  · refine (T.entries_assocPi U I (fun n i => {z | off n i → z = 0}) y).mpr ?_
    filter_upwards [hz] with ω g i
    rw [T.mem_cset]
    by_cases hi : off (U.idx ω) i
    · have e : U.rep ((T.assocPi U I X) y) ω i = 0 := (g i).2 hi
      rw [e]
      exact T.rep_zero.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim

theorem spread_round {C : ℕ} (fixed : ∀ n, (A n).C = C) (v : QP' (fun n => (A n).v))
    (x : U.Obj (fun n => I n → (A n).Fiber T)) :
    ∃ y, T.spread U I A y - x ∈ cold 1 := by
  obtain ⟨y,g,-⟩ := T.spread_round_sparse U I A fixed v (fun _ _ => False) x
    (Eventually.of_forall fun _ _ => False.elim)
  exact ⟨y,g⟩

end TanShift
end OAI.NumberTheory.Langlands.BlochKato.TP
