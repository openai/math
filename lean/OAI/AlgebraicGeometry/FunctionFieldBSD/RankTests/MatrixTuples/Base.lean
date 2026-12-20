module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Approx

/-!
# Tuples: basic properties and coordinate representations
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

variable {Λ : Type}

namespace Tuple

variable {t u v : Tuple k Λ}

theorem Iso.symm (h : t.Iso u) : u.Iso t := by
  obtain ⟨f,h⟩ := h
  exact ⟨f.symm, fun a w => f.injective (by rw [h]; simp)⟩

theorem Iso.refl (t : Tuple k Λ) : t.Iso t :=
  ⟨.refl .., fun _ _ => rfl⟩

theorem Iso.trans (h : t.Iso u) (g : u.Iso v) : t.Iso v := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := g
  exact ⟨e.trans f, fun _ _ => by simp [he,hf]⟩

variable {δ ε : ℝ}

theorem Near.mono (h : t.Near u δ) (le : δ ≤ ε) : t.Near u ε := by
  obtain ⟨e,S,p,b⟩ := h
  exact ⟨e,S,p,b.trans (by gcongr)⟩

theorem Near.trans (h : t.Near u δ) (g : u.Near v ε) : t.Near v (δ+ε) := by
  obtain ⟨e,S,p,b⟩ := h
  obtain ⟨f,T,q,c⟩ := g
  refine ⟨e.trans f, S ⊓ T.map e.symm.toLinearMap, ?_, ?_⟩
  · rintro a _ ⟨h,y,hy,rfl⟩
    rw [LinearEquiv.trans_apply, p a _ h]
    simpa using q a y hy
  have r := S.finrank_sup_add_finrank_inf_eq (T.map e.symm.toLinearMap)
  rw [e.symm.finrank_map_eq] at r
  rw [← e.finrank_eq] at c
  have s := (S ⊔ T.map e.symm.toLinearMap).finrank_le
  have := congrArg (Nat.cast : ℕ → ℝ) r
  push_cast at this
  linarith only [b, c, this, (Nat.cast_le (α := ℝ)).mpr s]

variable {I : Type} [Finite I]

theorem Iso.pi {t u : I → Tuple k Λ} (h : ∀ i, (t i).Iso (u i)) :
    (Tuple.pi t).Iso (Tuple.pi u) := by
  choose f hf using h
  exact ⟨.piCongrRight f, fun a v => funext fun i => hf i a (v i)⟩

/-- Relative codimension for pi. -/
theorem pi_bound {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, Module.Finite k (V i)] {S : ∀ i, Submodule k (V i)}
    (h : ∀ i, (finrank k (V i) : ℝ) ≤ finrank k (S i) + δ * finrank k (V i)) :
    (finrank k (∀ i, V i) : ℝ) ≤ finrank k (Submodule.pi Set.univ S) +
      δ * finrank k (∀ i, V i) := by
  let := Fintype.ofFinite I
  let e : Submodule.pi Set.univ S ≃ₗ[k] (∀ i, S i) := {
    toFun v i := ⟨v.1 i, v.2 i (Set.mem_univ _)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun v := ⟨fun i => v i, fun i _ => (v i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem Near.pi {t u : I → Tuple k Λ} (h : ∀ i, (t i).Near (u i) δ) :
    (Tuple.pi t).Near (Tuple.pi u) δ := by
  choose e S p b using h
  exact ⟨.piCongrRight e, Submodule.pi Set.univ S,
    fun a v hv => funext fun i => p i a _ (hv i (Set.mem_univ _)), pi_bound b⟩

abbrev copyMap {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (I : Type) (f : X →ₗ[k] Y) : (I → X) →ₗ[k] (I → Y) :=
  LinearMap.pi fun j => f ∘ₗ LinearMap.proj j

omit [Finite I] in
theorem piShort {X Y Z : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z}
    (i : Injective f) (s : Surjective g) (e : LinearMap.ker g = LinearMap.range f) :
    Injective (copyMap I f) ∧ Surjective (copyMap I g) ∧
      LinearMap.ker (copyMap I g) = LinearMap.range (copyMap I f) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun _ _ h => funext fun j => i (congrFun h j)
  · intro w
    choose u hu using fun j => s (w j)
    exact ⟨u, funext hu⟩
  · apply le_antisymm
    · intro w hw
      choose u hu using fun j => show ∃ x, f x = w j from by
        change w j ∈ LinearMap.range f
        rw [← e]
        exact congrFun (LinearMap.mem_ker.mp hw) j
      exact ⟨u, funext hu⟩
    · rintro _ ⟨w,rfl⟩
      apply LinearMap.mem_ker.mpr
      exact funext fun j => show f (w j) ∈ LinearMap.ker g from by rw [e]; exact ⟨_,rfl⟩

theorem SES.copies (h : t.SES u v) (I : Type) [Finite I] :
    (t.copies I).SES (u.copies I) (v.copies I) := by
  obtain ⟨f,g,p,q,i,s,e⟩ := h
  exact ⟨copyMap I f, copyMap I g,
    fun a w => funext fun j => p a (w j),
    fun a w => funext fun j => q a (w j), piShort i s e⟩

end Tuple

variable {M N : Type} [Fintype M] [Fintype N]

theorem iso_reindex (L : Λ → Matrix M M k) (R : Λ → Matrix N N k)
    (e : M ≃ N) (h : ∀ a i j, L a i j = R a (e i) (e j)) :
    (ofMatrices L).Iso (ofMatrices R) := by
  let f : (M → k) ≃ₗ[k] (N → k) := {
    toFun v := v ∘ e.symm
    invFun v := v ∘ e
    left_inv v := funext fun _ => by simp
    right_inv v := funext fun _ => by simp
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine ⟨f, fun a v => funext fun i => ?_⟩
  change (M → k) at v
  change (L a).mulVec v (e.symm i) = (R a).mulVec (v ∘ e.symm) i
  rw [show L a = (R a).submatrix e e from Matrix.ext (h a),
    Matrix.submatrix_mulVec_equiv, comp_apply, e.apply_symm_apply]

/-- A tuple on a standard space. -/
structure Reg (k : Type) [Field k] (Λ : Type) where
  Idx : Type
  [finite : Fintype Idx]
  [dec : DecidableEq Idx]
  mat : Λ → Matrix Idx Idx k

attribute [instance] Reg.finite Reg.dec

abbrev Reg.tuple (r : Reg k Λ) := ofMatrices r.mat

namespace Tuple
variable (t : Tuple k Λ)

abbrev coord := (Module.finBasis k t.V).equivFun

def reg : Reg k Λ where
  Idx := Fin (finrank k t.V)
  mat a := LinearMap.toMatrix' (t.coord.conj (t.op a))

theorem reg_card : Fintype.card t.reg.Idx = finrank k t.V := Fintype.card_fin _

theorem iso_reg : t.Iso t.reg.tuple := by
  refine ⟨t.coord, fun a v => ?_⟩
  change t.coord (t.op a v) =
    Matrix.toLin' (LinearMap.toMatrix' (t.coord.conj (t.op a))) (t.coord v)
  simp

end Tuple
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
