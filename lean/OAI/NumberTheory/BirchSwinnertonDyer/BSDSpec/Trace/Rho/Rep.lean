module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Regular representations

Toolkit for `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular`. Mainly:
* Coordinate representations `Rho.ofGL` and `Rho.toGL`.
* `Rho.Regular` for the defining representation of any subgroup.
* `Regular` closed under direct sum, tensor product, dual, subquotients etc.
* `ZDense` restriction preserves invariant subspaces, intertwiners etc.;
  subrepresentations lift in `Rho.Regular.lift`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

open Module

variable {G : Type} [Group G]
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {M : Subgroup (GL m ℂ)} {N : Subgroup (GL n ℂ)}

/-! ## Coordinates -/

section
variable (σ : G →* GL n ℂ)

lemma ofGL_apply (g : G) : (ofGL σ).ρ g = Matrix.toLin' (σ g).val := rfl

lemma toMatrix_ofGL (g : G) :
    LinearMap.toMatrix (Pi.basisFun ℂ n) (Pi.basisFun ℂ n) ((ofGL σ).ρ g) =
      (σ g).val := by
  rw [ofGL_apply, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

lemma char_ofGL (g : G) : (ofGL σ).char g = (σ g).val.trace :=
  Matrix.trace_toLin'_eq _

lemma roots_ofGL (g : G) : (ofGL σ).roots g = (σ g).val.charpoly.roots := by
  rw [roots, ofGL_apply, Matrix.charpoly_toLin']

lemma dim_ofGL : (ofGL σ).dim = Fintype.card n := by
  exact finrank_fintype_fun_eq_card ℂ

lemma ker_ofGL : (ofGL σ).ρ.ker = σ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ofGL_apply]
  change (Matrix.toLinAlgEquiv' _) = 1 ↔ _
  rw [map_eq_one_iff _ (Matrix.toLinAlgEquiv').injective]
  exact ⟨fun h => Units.ext h, fun h => by rw [h]; rfl⟩
end

section
variable (V : Rho G) (b : Basis n ℂ V)

/-- Write the representation in coordinates. -/
def toGL : G →* GL n ℂ :=
  MonoidHom.toHomUnits ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ)

lemma toGL_apply (g : G) : (V.toGL b g).val = LinearMap.toMatrix b b (V.ρ g) := by
  rfl

lemma trace_toGL (g : G) : (V.toGL b g).val.trace = V.char g :=
  (LinearMap.trace_eq_matrix_trace ℂ b _).symm

lemma roots_toGL (g : G) : (V.toGL b g).val.charpoly.roots = V.roots g := by
  rw [toGL_apply, LinearMap.charpoly_toMatrix]; rfl

lemma ker_toGL : (V.toGL b).ker = V.ρ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff]
  exact map_eq_one_iff _ (LinearMap.toMatrixAlgEquiv b).injective

lemma iso_toGL : V.Iso (ofGL (V.toGL b)) := by
  refine ⟨.mk b.equivFun fun g => LinearMap.ext fun v => ?_⟩
  change b.equivFun (V.ρ g v) = (V.toGL b g).val.mulVec (b.equivFun v)
  rw [Basis.equivFun_apply, Basis.equivFun_apply, toGL_apply,
    LinearMap.toMatrix_mulVec_repr]
end

/-! ## Regularity -/

variable {V W : Rho M} {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma Regular.entry_mem (h : V.Regular) (b : Basis ι ℂ V) (i j : ι) :
    (fun g => LinearMap.toMatrix b b (V.ρ g) i j) ∈ reg M := by
  simp_rw [LinearMap.toMatrix_apply]
  exact h (b j) (b.coord i)

lemma regular_iff (b : Basis ι ℂ V) :
    V.Regular ↔ ∀ i j : ι, (fun g => LinearMap.toMatrix b b (V.ρ g) i j) ∈ reg M := by
  refine ⟨fun h => h.entry_mem b, fun h v e => ?_⟩
  have hb (j) : (fun g => e (V.ρ g (b j))) ∈ reg M := by
    simp_rw [LinearMap.toMatrix_apply] at h
    refine RegFn.congr (RegFn.sum (u := Finset.univ) fun i _ =>
      RegFn.mul (h i j) (RegFn.const (e (b i)))) fun g => ?_
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg e (b.sum_repr (V.ρ g (b j)))
  rw [← b.sum_repr v]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  exact RegFn.sum fun j _ => RegFn.mul (RegFn.const _) (hb j)

lemma regular_ofGL_iff (σ : M →* GL n ℂ) :
    (ofGL σ).Regular ↔ ∀ i j, (fun g => (σ g).val i j) ∈ reg M := by
  rw [regular_iff (V := ofGL σ) (Pi.basisFun ℂ n)]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have h : (fun g => LinearMap.toMatrix (Pi.basisFun ℂ n) (Pi.basisFun ℂ n)
      ((ofGL σ).ρ g) i j) = (fun g => (σ g).val i j) :=
    funext fun g => congrArg (fun A : Matrix n n ℂ => A i j) (toMatrix_ofGL σ g)
  exact iff_of_eq (congrArg (fun f => f ∈ reg M) h)

lemma regular_ofGL (M : Subgroup (GL m ℂ)) : (ofGL M.subtype).Regular :=
  (regular_ofGL_iff _).mpr (reg_entry M)

lemma Regular.toGL_le (h : V.Regular) (b : Basis n ℂ V) : regAlong (V.toGL b) ≤ reg M := by
  have he (i j) : (fun g => (V.toGL b g).val i j) ∈ reg M := h.entry_mem b i j
  refine regAlong_le he fun i j => ?_
  simp_rw [← map_inv]
  exact reg_inv (he i j)

lemma Regular.continuous_toGL (h : V.Regular) (b : Basis n ℂ V) :
    Continuous (V.toGL b) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_matrix fun i j =>
    continuous_of_mem_reg (h.toGL_le b (regAlong_entry _ i j)),
    continuous_matrix fun i j =>
      continuous_of_mem_reg (h.toGL_le b (regAlong_invEntry _ i j))⟩

lemma Regular.continuous (h : V.Regular) (v : V) (e : Dual ℂ V) :
    Continuous (fun g => e (V.ρ g v)) :=
  continuous_of_mem_reg (h v e)

lemma Regular.char_mem (h : V.Regular) : V.char ∈ reg M := by
  let b := finBasis ℂ V
  refine RegFn.congr (RegFn.sum (u := Finset.univ) fun i _ => h.entry_mem b i i) fun g => ?_
  exact V.trace_toGL b g

lemma Regular.pull (h : V.Regular) {φ : N →* M} (hφ : RegularMap φ) :
    (V.pull φ).Regular :=
  fun v e => hφ _ (h v e)

lemma regular_triv (M : Subgroup (GL m ℂ)) : (triv M).Regular :=
  fun v e => RegFn.const (e v)

lemma regular_zero (M : Subgroup (GL m ℂ)) : (zero M).Regular :=
  fun v e => RegFn.const (e v)

lemma Regular.twist (h : V.Regular) {χ : M →* ℂ} (hχ : ⇑χ ∈ reg M) :
    (V.twist χ).Regular := by
  intro v e
  refine RegFn.congr (RegFn.mul hχ (h v e)) fun g => ?_
  exact (map_smul e (χ g) (V.ρ g v)).symm

lemma regular_line {χ : M →* ℂ} (hχ : ⇑χ ∈ reg M) : (line χ).Regular :=
  (regular_triv M).twist hχ

lemma Regular.dual (h : V.Regular) : V.dual.Regular := by
  intro e a
  obtain ⟨v, rfl⟩ := (evalEquiv ℂ V).surjective a
  exact reg_inv (h v e)

lemma Regular.prod (h : V.Regular) (k : W.Regular) : (V.prod W).Regular := by
  intro v e
  refine RegFn.congr (RegFn.add (h v.1 (e.comp (LinearMap.inl ℂ V W)))
    (k v.2 (e.comp (LinearMap.inr ℂ V W)))) fun g => ?_
  change e (V.ρ g v.1, 0) + e (0, W.ρ g v.2) = e (V.ρ g v.1, W.ρ g v.2)
  rw [← map_add]
  exact congrArg e (Prod.ext (add_zero _) (zero_add _))

lemma Regular.tprod (h : V.Regular) (k : W.Regular) : (V.tprod W).Regular := by
  let b := finBasis ℂ V
  let c := finBasis ℂ W
  refine (regular_iff (V := V.tprod W) (b.tensorProduct c)).mpr fun i j => ?_
  refine RegFn.congr (RegFn.mul (h.entry_mem b i.1 j.1) (k.entry_mem c i.2 j.2)) fun g => ?_
  exact congrArg (fun A : Matrix _ _ ℂ => A i j)
    (TensorProduct.toMatrix_map b c b c (V.ρ g) (W.ρ g)).symm

lemma Regular.of_injective (h : W.Regular) (i : V →ₗ[ℂ] W)
    (hi : Function.Injective i) (hI : ∀ g v, i (V.ρ g v) = W.ρ g (i v)) :
    V.Regular := by
  intro v e
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine RegFn.congr (h (i v) (e.comp p)) fun g => ?_
  rw [← hI]
  exact congrArg e (LinearMap.congr_fun hp _)

lemma Regular.of_surjective (h : V.Regular) (p : V →ₗ[ℂ] W)
    (hp : Function.Surjective p) (hP : ∀ g v, p (V.ρ g v) = W.ρ g (p v)) :
    W.Regular := by
  intro w e
  obtain ⟨v, rfl⟩ := hp w
  exact RegFn.congr (h v (e.comp p)) fun g => congrArg e (hP g v)

lemma Regular.iso (h : V.Regular) (hi : V.Iso W) : W.Regular := by
  obtain ⟨e⟩ := hi
  exact h.of_surjective e.toLinearMap e.toLinearEquiv.surjective
    (fun g v => LinearMap.congr_fun (e.isIntertwining' g) v)

/-! ## Restriction to dense subgroups or sets -/

namespace Regular
variable {s : Set M} {φ : G →* M}

lemma mem_of_zdense (h : V.Regular) (hs : ZDense M s)
    {L : Submodule ℂ V} {v : V} (hm : ∀ g ∈ s, V.ρ g v ∈ L) (g : M) :
    V.ρ g v ∈ L := by
  apply (Submodule.Quotient.mk_eq_zero L).mp
  refine eval_apply_injective ℂ (LinearMap.ext fun e => ?_)
  exact congrFun (hs.ext (h v (e.comp L.mkQ)) (RegFn.const (e 0))
    (fun x hx => congrArg e ((Submodule.Quotient.mk_eq_zero L).mpr (hm x hx)))) g

lemma mem_of_zdense_range (h : V.Regular) (hd : ZDense M (Set.range φ))
    {L : Submodule ℂ V} {v : V} (hm : ∀ g, V.ρ (φ g) v ∈ L) (g : M) :
    V.ρ g v ∈ L :=
  h.mem_of_zdense hd (by rintro _ ⟨x, rfl⟩; exact hm x) g

lemma invariants_eq (h : V.Regular) (hd : ZDense M (Set.range φ)) :
    (V.pull φ).ρ.invariants = V.ρ.invariants := by
  apply Submodule.ext
  intro v
  rw [Representation.mem_invariants, Representation.mem_invariants]
  refine ⟨fun hv g => eval_apply_injective ℂ (LinearMap.ext fun e => ?_),
    fun hv g => hv (φ g)⟩
  exact congrFun (hd.ext_range (h v e) (RegFn.const (e v))
    (fun x => congrArg e (hv x))) g

lemma invDim_eq (h : V.Regular) (hd : ZDense M (Set.range φ)) :
    (V.pull φ).invDim = V.invDim :=
  congrArg (fun L : Submodule ℂ V => finrank ℂ L) (h.invariants_eq hd)

lemma intertwines (h : V.Regular) (k : W.Regular) (hs : ZDense M s)
    (i : V →ₗ[ℂ] W) (hi : ∀ g ∈ s, ∀ v, i (V.ρ g v) = W.ρ g (i v))
    (g : M) (v : V) : i (V.ρ g v) = W.ρ g (i v) := by
  refine eval_apply_injective ℂ (LinearMap.ext fun e => ?_)
  exact congrFun (hs.ext (h v (e.comp i)) (k (i v) e)
    (fun x hx => congrArg e (hi x hx v))) g

lemma intertwines_range (h : V.Regular) (k : W.Regular) (hd : ZDense M (Set.range φ))
    (i : V →ₗ[ℂ] W) (hi : ∀ g v, i (V.ρ (φ g) v) = W.ρ (φ g) (i v))
    (g : M) (v : V) : i (V.ρ g v) = W.ρ g (i v) :=
  h.intertwines k hd i (by rintro _ ⟨x, rfl⟩; exact hi x) g v

lemma iso_of_pull (h : V.Regular) (k : W.Regular) (hd : ZDense M (Set.range φ))
    (hi : (V.pull φ).Iso (W.pull φ)) : V.Iso W := by
  obtain ⟨e⟩ := hi
  exact ⟨.mk e.toLinearEquiv fun g => LinearMap.ext
    (h.intertwines_range k hd e.toLinearMap
      (fun x => LinearMap.congr_fun (e.isIntertwining' x)) g)⟩

/-- Extend along a dense map, given a regular "ambient" representation.

If `A` embeds into the restriction of a regular representation, it lifts regularly,
even keeping the embedding. -/
lemma lift (h : V.Regular) (hd : ZDense M (Set.range φ)) (A : Rho G)
    (i : A →ₗ[ℂ] V) (hi : Function.Injective i)
    (hI : ∀ g v, i (A.ρ g v) = V.ρ (φ g) (i v)) :
    ∃ σ : Representation ℂ M A, (of σ).Regular ∧ σ.comp φ = A.ρ ∧
      ∀ g v, i (σ g v) = V.ρ g (i v) := by
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let f (g : M) : End ℂ A := p ∘ₗ V.ρ g ∘ₗ i
  have hf (g v) : i (f g v) = V.ρ g (i v) := by
    obtain ⟨a, ha⟩ : V.ρ g (i v) ∈ i.range :=
      h.mem_of_zdense_range hd (L := i.range) (v := i v) (fun x => ⟨_, hI x v⟩) g
    change i (p (V.ρ g (i v))) = _
    rw [← ha]
    exact congrArg i (LinearMap.congr_fun hp a)
  let σ : Representation ℂ M A := {
    toFun := f
    map_one' := LinearMap.ext fun v => hi (by rw [hf, map_one]; rfl)
    map_mul' x y := LinearMap.ext fun v => hi (by rw [hf, map_mul, End.mul_apply,
      End.mul_apply, hf, hf])
  }
  exact ⟨σ, h.of_injective i hi hf, MonoidHom.ext fun g => LinearMap.ext fun v =>
    hi ((hf (φ g) v).trans (hI g v).symm), hf⟩

/-- Variant of `Regular.lift` giving a representation with prescribed pullback. -/
lemma exists_pull (h : V.Regular) (hd : ZDense M (Set.range φ)) (A : Rho G)
    (i : A →ₗ[ℂ] V) (hi : Function.Injective i)
    (hI : ∀ g v, i (A.ρ g v) = V.ρ (φ g) (i v)) :
    ∃ B : Rho M, B.Regular ∧ B.pull φ = A := by
  obtain ⟨σ, hσ, he, -⟩ := h.lift hd A i hi hI
  exact ⟨of σ, hσ, congrArg of he⟩

end Regular
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
