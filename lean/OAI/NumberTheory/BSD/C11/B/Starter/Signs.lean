module
public import OAI.NumberTheory.BSD.C11.B.Patch
public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.C05.Flags.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped Quaternion RealInnerProductSpace Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.C11.Starter

open C10

variable {A Row : Type}

/-- A sign probe on one side. -/
structure Signs (b : Bool) (x : QCol (A × Bool)) : Prop where
  same (i : A) : x (i,b) () = 1 ∨ x (i,b) () = -1
  other (i : A) (b') : b' ≠ b → x (i,b') () = 0

variable [Fintype A]

lemma Signs.fourth {b} {x : QCol (A × Bool)} (h : Signs b x) :
    ∑ i, ‖x i ()‖ ^ 4 = (Fintype.card A : ℝ) := by
  have eq i b' : ‖x (i,b') ()‖ ^ 4 = if b' = b then 1 else 0 := by
    split
    · subst b'
      rcases h.same i with e|e <;> simp [e]
    · next ne => simp [h.other i b' ne]
  rw [Fintype.sum_prod_type]
  simp_rw [eq, Finset.sum_ite_eq' Finset.univ b]
  simp

lemma eval_neg_col (q : QHerm A) (x : QCol A) :
    q.eval (-x) = q.eval x := by
  simp [QHerm.eval_eq_inner]

variable [DecidableEq A]

lemma Signs.eval_mu {b} {x : QCol (A × Bool)} (h : Signs b x)
    (q : QHerm Bool) (s : Schedule A Row) (r : Row) :
    (s.mu q r).eval x = ∑ _i : A, q.eval (QCol.e b) := by
  rw [Schedule.mu, QHerm.eval_blocks]
  simp only [Equiv.symm_symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let m d := (s.reordering r (i,d)).1
  let y := x.submatrix (fun d => s.reordering r (i,d)) id
  have e (d) : y d () = x (m d,d) () := rfl
  change q.eval y = _
  rcases h.same (m b) with hb|hb
  · congr 1
    ext d ⟨⟩ : 1
    by_cases he : d = b
    · simp [e, he, hb]
    · simp [e, h.other _ d he, he]
  rw [← eval_neg_col q (QCol.e b)]
  congr 1
  ext d ⟨⟩ : 1
  by_cases he : d = b
  · simp [e, he, hb]
  · simp [e, h.other _ d he, he]

lemma Signs.centered {b} {x : QCol (A × Bool)} (h : Signs b x)
    (q : QHerm Bool) (s : Schedule A Row) (r : Row) :
    (s.mu q r - s.center q).eval x = 0 := by
  let f : QHerm (A × Bool) →ₗ[ℝ] ℝ :=
    { toFun := (·.eval x)
      map_add' := fun _ _ => QHerm.eval_add ..
      map_smul' := fun _ _ => QHerm.eval_smul .. }
  rw [QHerm.eval_sub, h.eval_mu, sub_eq_zero, Schedule.center]
  change _ = f _
  rw [← s.wt.avg_map_linear]
  change _ = s.wt.avg (fun r => (s.mu q r).eval x)
  simp [h.eval_mu]

private lemma spread_choose_sign {ι : Type} [Fintype ι]
    {L : Type*} [RankLat L] (D : QDegree ι L) (x y : QCol ι) {J : F L} (h : Simple J) :
    let c := fun z => spread (D.probe z).d J
    c x + c y ≤ c (x + y) ∨ c x + c y ≤ c (x - y) := by
  let d z := (D.probe z).d
  have par :
      (fun u => d (x + y) u + d (x - y) u) =
      (fun u => 2 * (d x u + d y u)) := by
    funext u
    simp only [d, QDegree.d_probe, sub_eq_add_neg, QHerm.eval_add_vec, eval_neg_col,
      Matrix.mul_neg, inner_neg_right]
    ring
  have hz z : d z ⊥ = 0 := (D.probe z).d_bot
  have eq := congrArg (fun f => spread f J) par
  erw [h.spread_add (hz (x+y)) (hz (x-y)),
    spread_mul 2 (fun u => d x u + d y u) J, h.spread_add (hz x) (hz y)] at eq
  dsimp only [d] at eq ⊢
  by_contra! hn
  linarith only [eq, hn.1, hn.2]

private lemma spread_choose_signs {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Type*} [RankLat L] (D : QDegree ι L) {J : F L} (h : Simple J) (s : Finset ι) :
    ∃ x : QCol ι,
      (∀ i, if i ∈ s then x i () = 1 ∨ x i () = -1 else x i () = 0) ∧
      ∑ i ∈ s, spread (D.probe (QCol.e i)).d J ≤ spread (D.probe x).d J := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, ?_⟩
    simp [spread, layer]
  | @insert i s hi ih =>
    obtain ⟨x, hx, le⟩ := ih
    have hz := hx i
    rw [ite_eq_right hi] at hz
    rw [Finset.sum_insert hi, add_comm]
    rcases spread_choose_sign D x (QCol.e i) h with hp | hp
    · refine ⟨_, ?_, (add_le_add_left le _).trans hp⟩
      intro j
      by_cases e : j = i
      · simp [e, hz]
      · simpa [e, Ne.symm e] using hx j
    · refine ⟨_, ?_, (add_le_add_left le _).trans hp⟩
      intro j
      by_cases e : j = i
      · simp [e, hz]
      · simpa [e, Ne.symm e] using hx j

variable {L : Type*} [RankLat L]

/-- A uniform upper bound for signs on either side controls the trace. -/
theorem trace_le_of_signs (D : QDegree (A × Bool) L) {J : F L} (h : Simple J) {C : ℝ}
    (hC : ∀ b x, Signs b x → spread (D.probe x).d J ≤ C) :
    ∑ i, spread (D.probe (QCol.e i)).d J ≤ 2 * C := by
  rw [Fintype.sum_prod_type_right]
  have aux (b : Bool) : ∑ i, spread (D.probe (QCol.e (i,b))).d J ≤ C := by
    obtain ⟨x,hx,hle⟩ := spread_choose_signs D h (Finset.univ ×ˢ {b})
    rw [Finset.sum_product] at hle
    simp only [Finset.sum_singleton] at hle
    exact hle.trans (hC b x ⟨fun i => by simpa using hx (i,b),
      fun i d he => by simpa [he, Ne.symm he] using hx (i,d)⟩)
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (aux _) (aux _)

end OAI.NumberTheory.BSD.C11.Starter
