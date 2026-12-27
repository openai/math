module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Geometry
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Lagrange

/-!
Piecewise-polynomial weights by residue class. These are the weights
realized via quasimodular divisor sums.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

abbrev Ix := Fin 2 × Fin 2
abbrev Residue (L : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod L)

def reduce (L : ℕ) (M : Mat) : Residue L := M.map Int.cast

theorem reduce_apply (L : ℕ) (M : Mat) (i j) :
    reduce L M i j = (M i j : ZMod L) := rfl

variable {L d : ℕ} (K : Type*) [Field K]

def atom (r : Residue L) (e : Ix → ℕ) (M : Mat) : K :=
  if reduce L M = r then ∏ i : Ix, (M i.1 i.2 : K) ^ e i else 0

def Piece (L d : ℕ) : Submodule K (Mat → K) :=
  Submodule.span K {w | ∃ (r : Residue L) (e : Ix → ℕ),
    (∀ i, e i ≤ d) ∧ atom K r e = w}


namespace Piece
variable {K}

@[elab_as_elim] theorem induction {p : (Mat → K) → Prop}
    (atom : ∀ (r : Residue L) (e : Ix → ℕ), (∀ i, e i ≤ d) → p (Tile.atom K r e))
    (zero : p 0)
    (add : ∀ f g, p f → p g → p (f+g))
    (smul : ∀ (c : K) f, p f → p (c • f))
    {w} (h : w ∈ Piece K L d) : p w := by
  refine Submodule.span_induction (p:=fun x _ => p x) ?_ zero (fun _ _ _ _ => add _ _)
    (fun _ _ _ => smul _ _) h
  rintro _ ⟨r,e,he,rfl⟩
  exact atom _ _ he

theorem mem (r : Residue L) {e : Ix → ℕ} (he : ∀ i, e i ≤ d) :
    atom K r e ∈ Piece K L d :=
  Submodule.subset_span ⟨r,e,he,rfl⟩

theorem map {w} (h : w ∈ Piece K L d) {F : Type*} [Field F] (f : K →+* F) :
    (fun M => f (w M)) ∈ Piece F L d := by
  refine induction ?_ ?_ ?_ ?_ h
  · intro r e he
    convert mem (K:=F) r he using 1
    funext M; unfold atom; split <;> simp
  · simpa only [Pi.zero_apply,map_zero] using! (Piece F L d).zero_mem
  · intro u v hu hv
    convert Submodule.add_mem _ hu hv using 1
    funext M; simp
  · intro c u hu
    convert Submodule.smul_mem _ (f c) hu using 1
    funext M; simp


def base (r : Residue L) : Mat := r.map (fun t => t.val)

@[simp] theorem reduce_base [NeZero L] (r : Residue L) : reduce L (base r) = r := by
  ext i j
  change (((r i j).val : ℤ) : ZMod L) = _
  simp

theorem locally [NeZero L] (w : Mat → K)
    (h : ∀ M N, reduce L M = reduce L N → w M = w N) :
    w ∈ Piece K L 0 := by
  have : w = ∑ r : Residue L, w (base r) • atom K r (fun _ => 0) := by
    funext M
    simpa [atom] using h M (base (reduce L M)) (reduce_base _).symm
  rw [this]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (mem _ (fun _ => le_rfl)))

open Polynomial

theorem product (r : Residue L) (p : Ix → K[X]) (h : ∀ i, (p i).natDegree ≤ d) :
    (fun M => if reduce L M = r then ∏ i : Ix, (p i).eval (M i.1 i.2 : K) else 0) ∈ Piece K L d := by
  let I := Fintype.piFinset (fun _ : Ix => Finset.range (d+1))
  have : ∑ e ∈ I, (∏ i, (p i).coeff (e i)) • atom K r e ∈ Piece K L d :=
    Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (mem _ (by simpa [I,Nat.lt_succ_iff] using he))
  convert this using 1
  funext M
  by_cases g : reduce L M = r
  · simp only [eval_eq_sum_range' (Nat.lt_succ_of_le (h _)), _root_.ite_eq_left g,
      Finset.prod_univ_sum, Finset.prod_mul_distrib, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, atom]
    rfl
  · simp [atom,g]

def box (r : Residue L) (t : Ix → ℤ) : Mat :=
  of fun i j => base r i j + L*t (i,j)

variable [NeZero L]
@[simp] theorem reduce_box (r : Residue L) (t : Ix → ℤ) : reduce L (box r t) = r := by
  ext i j
  simpa [reduce_apply, box] using congrArg (fun m => m i j) (reduce_base r)


theorem box_surj (M : Mat) : ∃ (r : Residue L) (t : Ix → ℤ), M = box r t := by
  let r := reduce L M
  have h (i j) : (L:ℤ) ∣ M i j - base r i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, ← reduce_apply,
      ← reduce_apply, reduce_base]
  choose t ht using h
  refine ⟨r,fun i => t i.1 i.2, ?_⟩
  ext i j
  rw [box, of_apply, ← ht]
  ring

theorem slice {w} (h : w ∈ Piece K L d)
    (r : Residue L) (t : Ix → ℤ) (i : Ix) :
    ∃ p : K[X], p.natDegree ≤ d ∧ ∀ n : ℤ,
      w (box r (Function.update t i n)) = p.eval (n:K) := by
  refine induction ?_ ?_ ?_ ?_ h
  · intro s e he
    simp only [atom, reduce_box]
    by_cases g : r = s
    · let z := ∏ j ∈ Finset.univ.erase i, (box r t j.1 j.2 : K)^e j
      refine ⟨C z * (C (base r i.1 i.2 : K) + C (L:K)*X)^e i, ?_, ?_⟩
      · apply (natDegree_C_mul_le ..).trans (natDegree_pow_le.trans ?_)
        rw [add_comm]
        apply le_trans _ (Nat.mul_one d).le
        exact Nat.mul_le_mul (he i) natDegree_linear_le
      · intro n
        rw [_root_.ite_eq_left g, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        rw [eval_mul, eval_C]
        congr 1
        · exact Finset.prod_congr rfl fun j hj => by
            simp [box, Function.update_of_ne (Finset.mem_erase.mp hj).1]
        · simp [box]
    · exact ⟨0, by simp, by simp [g]⟩
  · exact ⟨0, by simp, by simp⟩
  · rintro u v ⟨p,h,h'⟩ ⟨q,g,g'⟩
    exact ⟨p+q, (natDegree_add_le ..).trans (max_le h g), by simp [h',g']⟩
  · rintro c u ⟨p,h,h'⟩
    exact ⟨C c*p, (natDegree_C_mul_le ..).trans h, by simp [h']⟩

abbrev Index (L d : ℕ) := Residue L × (Ix → Fin (d+1))
def grid (a : Index L d) : Mat := box a.1 fun i => (a.2 i : ℕ)

variable [CharZero K]

theorem hat (a : Index L d) :
    ∃ u ∈ Piece K L d, ∀ b : Index L d, u (grid b) = if a = b then 1 else 0 := by
  let v (i : Ix) (n : Fin (d+1)) : K := base a.1 i.1 i.2 + (L:K)*(n:ℕ)
  have inj (i) : Set.InjOn (v i) (Finset.univ : Finset (Fin (d+1))) := by
    have : (L:K) ≠ 0 := by exact_mod_cast NeZero.ne L
    intro n _ m _ h
    simpa [v,this,Fin.val_inj] using h
  refine ⟨_, product a.1 (fun i => Lagrange.basis Finset.univ (v i) (a.2 i))
    (fun i => by rw [Lagrange.natDegree_basis (inj i) (Finset.mem_univ _)]; simp), ?_⟩
  intro b
  rw [grid, reduce_box]
  split
  · rename_i h
    have eq (i : Ix) :
        (box b.1 (fun j => (b.2 j : ℕ)) i.1 i.2 : K) = v i (b.2 i) := by simp [v,box,h]
    simp only [eq]
    split
    · subst b
      exact Finset.prod_eq_one fun i _ => Lagrange.eval_basis_self (inj i) (Finset.mem_univ _)
    · rename_i hn
      obtain ⟨i,hi⟩ : ∃ i, a.2 i ≠ b.2 i := by
        by_contra! e; exact hn (Prod.ext h.symm (funext e))
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Lagrange.eval_basis_of_ne hi (Finset.mem_univ _))
  · simp; rintro rfl; contradiction

theorem onGrid (v : Index L d → K) :
    ∃ w ∈ Piece K L d, ∀ a, w (grid a) = v a := by
  choose u hu eq using hat (K:=K) (L:=L) (d:=d)
  refine ⟨∑ a, v a • u a, Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (hu _)),
    fun a => by simp [eq]⟩

def line (L : ℕ) (M : Mat) (i : Ix) (n : ℤ) : Mat :=
  M + single i.1 i.2 (L*n)

omit [NeZero L] in
theorem line_box (r : Residue L) (t : Ix → ℤ) (i) (n) :
    line L (box r (Function.update t i 0)) i n = box r (Function.update t i n) := by
  ext a b
  by_cases h : (a,b) = i
  · subst i; simp [line, box]
  · have : ¬ (i.1 = a ∧ i.2 = b) := fun he => h (Prod.ext he.1.symm he.2.symm)
    simp [line, box, Function.update_of_ne h, single, this]

/-- For pointwise constraints in characteristic zero it's enough to know that
agreement along d+1 consecutive terms on any coordinate progression propagates. -/
theorem interpolate (P : Mat → K → Prop)
    (exists_val : ∀ M, ∃ c, P M c)
    (propagate : ∀ M i (p : K[X]), p.natDegree ≤ d →
      (∀ n : ℕ, n ≤ d → P (line L M i n) (p.eval (n:K))) →
      ∀ n : ℤ, P (line L M i n) (p.eval (n:K))) :
    ∃ w ∈ Piece K L d, ∀ M, P M (w M) := by
  choose c hc using exists_val
  obtain ⟨w, hw, h⟩ := onGrid fun a : Index L d => c (grid a)
  refine ⟨w, hw, fun M => ?_⟩
  obtain ⟨r,t,rfl⟩ := box_surj (L:=L) M
  suffices ∀ s : Finset Ix, ∀ u : Ix → ℤ,
      (∀ i ∉ s, ∃ n : Fin (d+1), u i = (n:ℕ)) → P (box r u) (w (box r u)) from
    this Finset.univ t (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    choose v hv using fun i => hu i (Finset.notMem_empty i)
    rw [funext hv]
    change P (grid (r,v)) (w (grid (r,v)))
    rw [h]; exact hc _
  | @insert i s _ ih =>
    intro u hu
    obtain ⟨p,hp,e⟩ := slice hw r u i
    have a (n : ℕ) (hn : n ≤ d) :
        P (line L (box r (Function.update u i 0)) i n) (p.eval (n:K)) := by
      rw [line_box, show (n:K) = ((n:ℤ):K) by simp, ← e]
      refine ih _ fun j hj => ?_
      rcases eq_or_ne j i with rfl|hne
      · exact ⟨⟨n, by omega⟩, Function.update_self ..⟩
      · rw [Function.update_of_ne hne]
        exact hu j (by simp [hne,hj])
    have g := propagate _ _ p hp a (u i)
    rw [line_box, ← e, Function.update_eq_self] at g
    exact g

end Piece

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
