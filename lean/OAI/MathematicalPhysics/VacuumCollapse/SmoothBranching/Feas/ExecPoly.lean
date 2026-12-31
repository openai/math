module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat

/-!
# Feasible polynomial evaluation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

public section
noncomputable section

open scoped FilterAll
open Ultra

variable {P : Plan} {W : Work} {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]

variable {x : Var (ι → ℝ)} {s : Hy (Finset (Multiset ι))} {f : Var (Multiset ι → E)}

private theorem std_mem {α : Type*} {v : Hy (Finset α)} {k : ℕ} {a : Hy α}
    (hv : Std k v) (h : Ev (a ∈ v)) : Std k a :=
  (hv.map (↑· : Finset α → Set α)).of_mem_finite (.of_forall v.finite_toSet) h

theorem Comp.poly_of_pow {l : ℕ} (hl : l ≤ P.stage) (hs : Std l s)
    (hf : ∀ m : Hy (Multiset ι), Ev (m ∈ s) → Comp P W (f m))
    (h : ∀ (i : ι) (n : Hy ℕ), Std l n → Comp P W (x i ^ n)) :
    Comp P W (Taylor.poly s f x) := by
  refine Comp.sum_std s ((hs.mono hl).map _) (fun m => Taylor.mon m x • f m) fun m hv => ?_
  refine Comp.smul ?_ (hf m hv)
  have hm := std_mem hs hv
  simp only [Taylor.mon, Taylor.powMon_eq_prod]
  apply Comp.mul
  · refine (Comp.rat_std ((hm.mono hl).map fun i => (Taylor.fact i : ℚ)⁻¹)).congr ?_
    exact here_all by simp
  refine Comp.product _ (fun i => x i ^ m.count i) fun i _ => ?_
  exact h i _ (hm.map (Multiset.count i))

theorem Comp.poly (hs : Std P.stage s)
    (hf : ∀ m : Hy (Multiset ι), Ev (m ∈ s) → Comp P W (f m))
    (hx : Comp P W x)
    (bound : ∀ [Point], Active W → ‖x‖ ≲[Budget.level P.stage] 1) :
    Comp P W (Taylor.poly s f x) := by
  refine Comp.poly_of_pow le_rfl hs hf fun i _ hn => ?_
  refine (hx.app i).pow_stage hn fun a => ?_
  simp only [norm_pow]
  refine Budget.Bound.mono (Budget.level_pow hn ?_) P.stage_le_poly
  have h : ‖x i‖ ≲ ‖x‖ := Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_pi_norm x i))
  exact (Budget.of_bound _ h).trans (bound a)

theorem Comp.poly_low (hs : Std P.k s)
    (hf : ∀ m : Hy (Multiset ι), Ev (m ∈ s) → Comp P W (f m))
    (hx : Comp P W x) :
    Comp P W (Taylor.poly s f x) :=
  Comp.poly_of_pow P.early.le hs hf fun i _ => (hx.app i).pow_std

theorem Comp.coeff {n : Hy ℕ} {p : Var ((ι → ℝ) → E)}
    (hn : Std P.stage n)
    (hp : Here W (Taylor.IsPoly n p))
    (hx : ∀ m : Hy (Multiset ι), Ev (m.card ≤ n) → Comp P W (p (Taylor.node m)))
    (s : Hy (Multiset ι)) :
    Comp P W (Taylor.coeff p s) := by
  by_cases h : Ev (s.card ≤ n)
  swap
  · have := ev_not.mpr h
    exact Comp.zero.congr (here_all ((¿hp).coeff_zero <| lt_of_not_ge ¡this).symm)
  have ht := hn.map (Taylor.through ι)
  have hs : Std P.stage s := std_mem ht (filter_all _ => Taylor.mem_through.mpr ¡h)
  let t : Var (Multiset ι → E) := fun m => Taylor.dual n s m • p (Taylor.node m)
  refine (Comp.sum_std _ (ht.map _) t ?_).congr (here_all ((¿hp).coeff_eq_sum s).symm)
  intro m hm
  have hle : Ev (m.card ≤ n) := filter_all _ => Taylor.mem_through.mp ¡hm
  refine Comp.smul ?_ (hx m hle)
  have hd := (hn.map₂ hs Taylor.dual).map₂ (std_mem ht hm) (fun f x => f x)
  obtain ⟨q, hq, e⟩ := (hd.map (fun x (q : ℚ) => (q : ℝ) = x)).ev_exists.mp
    (filter_all _ => Taylor.dual_rat ¡hle s)
  exact (Comp.rat_std hq).congr (here_all ¡e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
