module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecVectorSearch

/-!
# Block arrays

Specialization of the box search to blocks of coefficients, for
station verification (Vq).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

/-- Blocks of coefficients indexed by integer frequency. -/
abbrev Blocks (m : ℕ) := ℕ → (Fin m → ℤ) → ℝ

variable {m : ℕ}

/-- Unit box, finite support with zero padding. -/
def Blocks.Good (d N : ℕ) (a : Blocks m) : Prop :=
  (∀ i k, |a i k| ≤ 1) ∧ (∀ i k, ¬(i < d ∧ ∀ j, |k j| ≤ (N : ℤ)) → a i k = 0)

/-- Access by block and frequency. -/
def BlockAccess (P : Plan) (W : Work) (a : Var (Blocks m)) : Prop :=
  ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Hy ℕ, ∀ k : Var (Fin m → ℤ),
    (∀ j, Comp P U (k j : Var ℝ)) → Comp P U (a i k)

theorem BlockAccess.mono {a : Var (Blocks m)} (h : BlockAccess P W a)
    (e : U ⊒[P] W) : BlockAccess P U a :=
  fun _ r => h (r.trans e)

namespace BlockCode

abbrev Keys (m d N : ℕ) :=
  ((Fin m → Fin (2 * N + 1)) × Fin d) ⊕ Unit

def list (m d N : ℕ) : Listing (Keys m d N) :=
  Listing.sum
    (Listing.prod ⟨_, finFunctionFinEquiv⟩ (Listing.fin _))
    ⟨1, Equiv.ofUnique ..⟩

section
variable {d N : ℕ}

def store (a : Blocks m) : Keys m d N → ℝ :=
  Sum.elim (fun z => a z.2.val (fun j => (z.1 j).val - (N : ℤ))) (fun _ => 0)

abbrev valid (d N : ℕ) (i : ℕ) (k : Fin m → ℤ) : Prop :=
  i < d ∧ ∀ j, |k j| ≤ (N : ℤ)

def key (d N : ℕ) (i : ℕ) (k : Fin m → ℤ) : Keys m d N :=
  if h : valid d N i k then
    .inl (fun j => ⟨(k j + N).toNat, by obtain ⟨a, b⟩ := abs_le.mp (h.2 j); omega⟩, ⟨i, h.1⟩)
  else .inr ()

def read (x : Keys m d N → ℝ) : Blocks m :=
  fun i k => if valid d N i k then x (key d N i k) else 0

theorem store_key (a : Blocks m) (i k) (h : valid d N i k) :
    store a (key d N i k) = a i k := by
  unfold store key
  rw [dite_eq_left h]
  refine congrArg (a i) (funext fun j => ?_)
  change ((k j + N).toNat : ℤ) - N = k j
  obtain ⟨a, b⟩ := abs_le.mp (h.2 j)
  omega

theorem good (x : Keys m d N → ℝ) (b : ‖x‖ ≤ 1) : (read x).Good d N := by
  refine ⟨fun i k => ?_, fun i k h => ite_eq_right h⟩
  unfold read
  split
  · exact (norm_le_pi_norm x _).trans b
  · simp

theorem box (a : Blocks m) (h : a.Good d N) : ‖(store a : Keys m d N → ℝ)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  rintro (z|_)
  · exact h.1 _ _
  · exact norm_zero.trans_le zero_le_one

theorem close (a : Blocks m) (h : a.Good d N)
    (x : Keys m d N → ℝ) (i k) :
    |a i k - read x i k| ≤ ‖store a - x‖ := by
  unfold read
  split
  · next g =>
      rw [← store_key a _ _ g]
      exact norm_le_pi_norm (store a - x) _
  · next g =>
      rw [h.2 i k g, sub_zero, abs_zero]
      exact norm_nonneg _

theorem rank (i k) (h : valid d N i (k : Fin m → ℤ)) :
    ((list m d N).rank (key d N i k) : ℝ) =
      i + d * ∑ j, ((k j : ℝ) + N) * (2 * (N : ℝ) + 1) ^ j.val := by
  rw [key, dite_eq_left h, list, Listing.rank_inl, Listing.prod_rank]
  change ((i + d * (finFunctionFinEquiv _).val : ℕ) : ℝ) = _
  rw [finFunctionFinEquiv_apply_val]
  push_cast
  have e (j : Fin m) : ((k j + (N : ℤ)).toNat : ℝ) = k j + (N : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp (h.2 j)).1))
  simp only [e]

end

private theorem finite {I : Type} [Fintype I] (p : Var (I → Prop))
    (h : ∀ i, Flag M W (p i)) :
    Flag M W (∀ i, p i) := by
  classical
  have aux (s : Finset I) : Flag M W (∀ i ∈ s, p i) := by
    induction s using Finset.induction_on with
    | empty => exact .of_here (here_all by simp)
    | @insert i s _ ih => exact ((h i).and ih).congr (here_all by simp)
  exact (aux Finset.univ).congr (here_all by simp)

variable {d : Hy ℕ} {N : Var ℕ}

theorem access (sd : Std P.stage d) (c : Comp P W (N : Var ℝ))
    {x : Slice (Keys m d N → ℝ)} (a : VecAccess P W (list m d N) x) :
    BlockAccess P W (read x) := by
  intro U e i k ck
  have f : Flag P U (valid d N i k) :=
    (Flag.fixed (i < d)).and (finite _ (fun j =>
      ((ck j).int_exact.abs.le (.nat (c.mono e).safe)).congr
        (here_all by dsimp only; rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le])))
  refine Comp.branch f ?_ (Comp.zero.congr (here_all (ite_eq_right ¿(here_cut _)).symm))
  refine (a ((Ref.cut _).trans e) (key d N i k) ?_).congr
    (here_all (ite_eq_left ¿(here_cut _)).symm)
  let rhs : Var ℝ := ((min i d : ℕ) : ℝ) + d * ∑ j, ((k j : ℝ) + N) * (2 * (N : ℝ) + 1) ^ j.val
  have cu := c.mono e
  have g : Comp P U rhs :=
    (Comp.nat_std (sd.of_le (.of_forall (min_le_right ..)))).add
      ((Comp.nat_std sd).mul (Comp.sum_univ _ (fun j =>
        ((ck j).add cu).mul (((Comp.ofNat.mul cu).add Comp.one).pow _))))
  refine ((g.mono (.cut _)).congr ?_).safe.run
  exact here_all by
    dsimp only [rhs]
    rw [rank i k ¿(here_cut _), min_eq_left (¿(here_cut _)).1.le]

end BlockCode

open BlockCode in
theorem search_blocks (P : Plan) {d : Hy ℕ} {N : Var ℕ}
    (sd : Std P.stage d) (c : Comp P W (N : Var ℝ))
    (size : Here W ((2 * N + 1) ^ m * d ≤ P.base ^ 5))
    (f : Var (Blocks m → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ a : Var (Blocks m),
      BlockAccess P U a → Here U (a.Good d N) → Comp P U (f a)) :
    ∃ (a : Var (Blocks m)) (δ : Var ℝ), BlockAccess P W a ∧ Neglig P W δ ∧
      Here W (a.Good d N ∧ ∀ b : Blocks m, b.Good d N →
        ∃ b' : Blocks m, b'.Good d N ∧ (∀ i k, |b i k - b' i k| ≤ δ) ∧ f a ≤ f b' + δ) := by
  have s : Here W ((list m d N).n ≤ P.base ^ 6) :=
    here_all (¿size).trans_lt (pow_lt_pow_right₀ ¡(P.lt_base (.const 1)) (by decide))
  obtain ⟨x, δ, a, n, g⟩ := search_vec_box P s .one Comp.one.modest (here_all zero_le_one)
    (fun x => f (read x)) (fun _ e x h b =>
      score e _ (access sd (c.mono e) h) (here_all good x ¿b))
  refine ⟨read x, δ, access sd c a, n, ?_⟩
  exact here_all ⟨good x (¿g).1, fun b h =>
    let ⟨z, k, t, w⟩ := (¿g).2 (store b) (box b h)
    ⟨read z, good z k, fun _ _ => (close b h _ _ _).trans t, w⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
