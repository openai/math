module
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Furnace
public import OAI.NumberTheory.EllipticRank.Apex.Twist

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
open Aero Reg

variable (g : Gas S σ) (P : Price W v)

/-- Column combinations with coefficient bounds don't increase price. -/
lemma combine [Fintype I] (p : I → MvPolynomial σ K) (b q : I → ℝ)
    (x : I → I → K) (bound : ∀ i j, v (x i j) ≤ Real.exp (b j - q i)) :
    (g.scene (fun i => ∑ j, x i j • p j) q).price P ≤
      (g.scene p b).price P := by
  rw [scene_price,scene_price]
  refine run_le_run _ (add_le_add le_rfl (via
    (here_le_sum (here_atom ..) (here_atom ..) (fun _ j => j) x
      (fun _ => Finset.univ) (fun _ => rfl) ?_)))
  intro i j _ nz
  rw [add_comm, ←le_sub_iff_add_le]
  exact (Real.log_le_iff_le_exp (v.pos nz)).mpr (bound i j)

/-- Replicate variables and their facets for copies I. -/
def batch (I : Type) : Gas S (I × σ) := ⟨g.row, fun i => g.facets i.2, g.core⟩

variable [Fintype I]

/-- Tilted facet supplies give original facet supplies, since
we can tilt variables at any of their facets, and tilting twice
gives the original. -/
lemma walls_batch (t : Tilt I) :
    (g.batch I).walls P ≤ issue t.act ((g.batch I).walls P) := by
  refine (((g.batch I).walls_stock P).issue t.act).gather (fun ⟨i,s⟩ _ => ?_)
  apply (((g.batch I).walls_stock P).issue t.act).bank_le
  intro u hu
  rw [←t.act_act (X (i,s) : MvPolynomial (I × σ) K),←issue_port]
  apply OrderHomClass.monotone
  let f := furnace u.site ((g.batch I).walls_stock P)
  exact t.closed (f.ok u.score) (fun _ _ => f.add) (fun _ => f.neg) i s
    (fun _ => (g.batch I).wall P _ u hu)

lemma linear_grade (c : σ → ℝ) (a : I × σ →₀ ℕ) :
    linear (fun j => c j.2) a = ∑ s, c s * grade a s := by
  simp [linear,grade,Fintype.sum_prod_type_right,Finset.mul_sum]

omit [Fintype I] [Fintype σ] in
private lemma lin_ext {l m : MvPolynomial (I × σ) K →ₗ[K] K}
    (h : ∀ a, l (monomial a 1) = m (monomial a 1)) : l = m := by
  refine LinearMap.ext fun p => ?_
  rw [as_sum p, map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (p.coeff a) = (p.coeff a) • monomial a 1 from by rw [←map_smul,smul_eq_mul,mul_one],
    map_smul,map_smul,h]

/-- Reader composed with tilt is obtained by integral
combinations within degrees. -/
lemma out_batch (t : Tilt I) :
    Device.Le P
      (((g.batch I).out K).map (fun l => l.comp t.act.toLinearMap))
      ((g.batch I).out K) := by
  let block (b : I × σ →₀ ℕ) :=
    Finset.univ.image (expo : Reg I (grade b) → _)
  have mem b a : a ∈ block b ↔ grade a = grade b := by
    constructor
    · intro h
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp h
      exact grade_expo m
    · intro h
      obtain ⟨m,rfl⟩ := range_expo h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  refine here_le_sum ((here_atom ..).map _) (here_atom ..) (fun _ a => a)
    (fun b a => (t.act (monomial a 1)).coeff b) block ?_ ?_
  · intro b
    refine lin_ext fun a => ?_
    change (t.act (monomial a 1)).coeff b = _
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, out,
      lcoeff_apply, coeff_monomial, smul_eq_mul, mul_ite, mul_one,mul_zero,
      Finset.sum_ite_eq, mem]
    split
    · rfl
    · exact (t.coeff_guard a b).1 ‹_›
  · intro b a h _
    change linear (fun _ => -g.row.score) b + _ ≤
      linear (fun _ => -g.row.score) a
    rw [linear_grade (fun _ => -g.row.score) a,
      linear_grade (fun _ => -g.row.score) b, (mem b a).mp h]
    exact add_le_of_nonpos_right
      (Real.log_nonpos (v.nonneg _) ((t.coeff_guard a b).2 v P.ultra))

/-- Thus tilting columns can't increase price: if tilt walls
at the same time, equivalent to composing reader with tilt;
and tilted walls cover original walls. -/
lemma batch_turn (t : Tilt I) {J : Type}
    (p : J → MvPolynomial (I × σ) K) (b : J → ℝ) :
    ((g.batch I).scene (fun j => t.act (p j)) b).price P ≤
      ((g.batch I).scene p b).price P := by
  rw [scene_price,scene_price]
  refine le_trans ?_ (run_reader P (g.out_batch P t) _)
  have run_eq (x : Asset (sectorMarket P) (MvPolynomial (I × σ) K)) :
      run (((g.batch I).out K).map fun l => l.comp t.act.toLinearMap) x =
        run ((g.batch I).out K) (issue t.act x) := by
    obtain ⟨D,rfl⟩ := mint_surj _ x
    rw [run_mint,issue_mint,run_mint]; rfl
  rw [run_eq,map_add,issue_mint]
  exact run_le_run _ (add_le_add (g.walls_batch P t) le_rfl)

end Gas
end OAI.NumberTheory.EllipticRank.Apex
