module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TensorPower
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitBounds
public import OAI.AlgebraicGeometry.ZilberPink.Jet.OpenOrbit

/-!
# Orbit span dimension of high powers

Related Hilbert-growth uses in prior archive e.g. Helm.KeelProof.
Here using tensor dot products directly on boxes in a coordinate projection.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

namespace PowerFrame
open OAI.NumberTheory.Transcendence Groups
open MumfordTate Period Matrix
open scoped Matrix.Norms.Elementwise

open TPower

section
variable {n : Type} [Fintype n] [DecidableEq n]

def power (e : TensorExpr) := tensorPowerExpr (e.plus .one)

def beam {R : Type} [CommRing R] (e : TensorExpr) (v : e.idx n → R) (r : ℕ) :
    (power e r).idx n → R :=
  piKVec (fun _ => Sum.elim v 1) ∘ route n (e.plus .one) r

variable {R S : Type} [CommRing R] [CommRing S]

lemma beam_map (f : R →+* S) (e : TensorExpr) (v : e.idx n → R) (r) :
    beam e (f ∘ v) r = f ∘ beam e v r := by
  ext i
  change (∏ j, Sum.elim (f ∘ v) 1 (route n (e.plus .one) r i j)) =
    f (∏ j, Sum.elim v 1 (route n (e.plus .one) r i j))
  rw [map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  cases route n (e.plus .one) r i j <;> simp

lemma beam_zero (e : TensorExpr) (v : e.idx n → R) :
    beam e v 0 = 1 := by
  ext i
  change (∏ j, Sum.elim v 1 (route n (e.plus .one) 0 i j)) = 1
  exact Finset.prod_eq_one fun j _ => Fin.elim0 j

lemma beam_succ (e : TensorExpr) (v : e.idx n → R) (r) :
    beam e v (r+1) = vecTensor (Sum.elim v 1) (beam e v r) := by
  ext ⟨i,j⟩
  simp only [beam]
  change (∏ k, Sum.elim v 1 ((Fin.cons (α := fun _ => e.idx n ⊕ Unit) i (route n (e.plus .one) r j)) k)) = _
  rw [Fin.prod_univ_succ]
  rfl

lemma beam_action (e : TensorExpr) (g : GL n R) (v : e.idx n → R) (r) :
    ((power e r).eval g).val *ᵥ beam e v r =
      beam e ((e.eval g).val *ᵥ v) r := by
  unfold beam power
  rw [eval_tensorPowerExpr,submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id,tmat_mulVec_piKVec]
  rw [TensorExpr.eval_plus,TensorExpr.eval_one,glSum_val]
  congr 2
  funext k
  change fromBlocks (e.eval g).val 0 0 (1 : Matrix Unit Unit R) *ᵥ Sum.elim v 1 = _
  rw [fromBlocks_mulVec_sumElim_diag,one_mulVec]

private lemma lagrange {h m : ℕ} {e : TensorExpr}
    (u : Fin h → e.idx n) (a : Fin h → Fin m → ℂ) :
    ∃ row, ∀ v : e.idx n → ℂ,
      row ⬝ᵥ beam e v (m*h) =
        ∏ p : Fin m × Fin h, (v (u p.2) - a p.2 p.1) := by
  let I := (e.plus .one).idx n
  let f (p : Fin m × Fin h) : I → ℂ :=
    Pi.single (Sum.inl (u p.2)) 1 - Pi.single (Sum.inr ()) (a p.2 p.1)
  let w := route n (e.plus .one) (m*h)
  refine ⟨piKVec (f ∘ finProdFinEquiv.symm) ∘ w, fun v => ?_⟩
  have t (p) : f p ⬝ᵥ Sum.elim v 1 = v (u p.2) - a p.2 p.1 := by
    unfold f
    rw [sub_dotProduct,single_dotProduct,single_dotProduct]
    exact (congrArg₂ (· - ·) (one_mul _) (mul_one _))
  unfold beam
  have shift (x y : (Fin (m*h) → I) → ℂ) :
      (x ∘ w) ⬝ᵥ (y ∘ w) = x ⬝ᵥ y := w.sum_comp (x * y)
  erw [shift, MatrixApprox.piKVec_dotProduct,
    ← (finProdFinEquiv (m := m) (n := h)).prod_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, t]

variable {e : TensorExpr} {v : e.idx n → ℂ} {G : Subgroup (GL n ℂ)} {h : ℕ}

theorem beam_dim (op : OpenOrbit G e v h) (m : ℕ) :
    (m+1)^h ≤ orbitDim G (power e (m*h)) (beam e v (m*h)) := by
  obtain ⟨u,x,xin⟩ := op
  obtain ⟨r,rp,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp xin)
  rw [ball_pi x rp] at b
  let p (i : Fin h) := Set.Infinite.natEmbedding _
    (infinite_of_mem_nhds _ (Metric.ball_mem_nhds (x i) rp))
  let y (i : Fin h) (j : Fin (m+1)) := (p i j).val
  have inj i : Function.Injective (y i) :=
    fun _ _ e => Fin.ext ((p i).injective (Subtype.ext e))
  let I := Fin h → Fin (m+1)
  have ex (s : I) : ∃ g : G, ((e.eval g).val *ᵥ v) ∘ u = fun i => y i (s i) :=
    b (fun i _ => (p i (s i)).property)
  choose g eg using ex
  let z (s) := (e.eval (g s)).val *ᵥ v
  let w (s) := beam e (z s) (m*h)
  have li : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c sumzero s
    obtain ⟨row,e⟩ := lagrange u (fun i j => y i ((s i).succAbove j))
    have val (t : I) :
        row ⬝ᵥ w t = ∏ p : Fin m × Fin h,
          (y p.2 (t p.2) - y p.2 ((s p.2).succAbove p.1)) := by
      have run i : z t (u i) = y i (t i) := congrFun (eg t) i
      unfold w
      rw [e]
      simp only [run]
    have sep (t : I) (h : t ≠ s) : row ⬝ᵥ w t = 0 := by
      obtain ⟨i,n⟩ := Function.ne_iff.mp h
      obtain ⟨j,e⟩ := Fin.exists_succAbove_eq n
      rw [val]
      exact Finset.prod_eq_zero (Finset.mem_univ (j,i)) (by simp [e])
    have diag : row ⬝ᵥ w s ≠ 0 := by
      rw [val]
      exact Finset.prod_ne_zero_iff.mpr fun p _ =>
        sub_ne_zero.mpr ((inj _).ne (Fin.succAbove_ne _ _).symm)
    have o := congrArg (row ⬝ᵥ ·) sumzero
    rw [dotProduct_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)
        (fun t _ n => by rw [dotProduct_smul,sep t n,smul_zero]),
      dotProduct_smul, dotProduct_zero,smul_eq_mul] at o
    exact (mul_eq_zero.mp o).resolve_right diag
  unfold orbitDim
  rw [show (m+1)^h = Fintype.card I by simp [I], ← finrank_span_eq_card li]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨s,rfl⟩
  exact ⟨g s, beam_action e _ _ _⟩

lemma beam_norm (v : e.idx n → ℤ) (r : ℕ) :
    ‖beam e v r‖ ≤ (1 + ‖v‖)^r := by
  have b (i : (e.plus .one).idx n) : ‖Sum.elim v 1 i‖ ≤ 1 + ‖v‖ := by
    rcases i with i|i
    · exact (norm_le_pi_norm v i).trans (le_add_of_nonneg_left zero_le_one)
    · simp
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  change ‖∏ j, Sum.elim v 1 (route n (e.plus .one) r i j)‖ ≤ _
  rw [norm_prod]
  simpa using (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => b (route n (e.plus .one) r i j)) (s := Finset.univ))

end

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
