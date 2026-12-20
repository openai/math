module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Dimension

/-!
# Realization

A system has constraints
`f x i ∈ R i` for each row i. Both the variables
and the rows live in `U`, the external product space, and the constraint
map is linear. For a family of such systems, we build a single test
realizing the rank:

`dim variables + ∑ i, dim (R i) - dim feasible`.

For uniformity, the constraint map is assumed compatible with scalar-column
substitutions, and the relations generated uniformly.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable {A B : Type}

/-- Feasible space of a constraint system. -/
def feasible
    (f : (A → U k C q ι) →ₗ[k] (B → U k C q ι))
    (R : B → Submodule k (U k C q ι)) :
    Submodule k (A → U k C q ι) :=
  (Submodule.pi Set.univ R).comap f

lemma mem_feasible
    {f : (A → U k C q ι) →ₗ[k] (B → U k C q ι)}
    {R : B → Submodule k (U k C q ι)} {x} :
    x ∈ feasible f R ↔ ∀ b, f x b ∈ R b := by
  simp [feasible, Submodule.mem_pi]

def plugAll (v : Pos q → ι → C) :
    (B → U k C q Unit) →ₗ[k] (B → U k C q ι) where
  toFun x b := plug v (x b)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

namespace Realization

variable (P : ∀ s : Scene k C q, Submodule k (B → U k C q s.ι))

/-- Scalar columns that are always valid for the given family. -/
def valid (τ : Pos q → Tag) : Submodule k (B → U k C q Unit) where
  carrier := {x | ∀ s v, s.Tagged τ v → plugAll v x ∈ P s}
  zero_mem' _ _ _ := by simp
  add_mem' hx hy s v h := by rw [map_add]; exact (P s).add_mem (hx s v h) (hy s v h)
  smul_mem' _ _ hx s v h := by rw [map_smul]; exact (P s).smul_mem _ (hx s v h)

/-- Fixed-size decomposition of any scalar value into pure tensors. -/
lemma decompose [FiniteDimensional k C] :
    ∃ (D : Type) (_ : Fintype D), ∀ x : U k C q Unit,
      ∃ v : D → Pos q → Unit → C, x = ∑ t, word k (v t) := by
  let b := finBasis k (Unit → C)
  let e := Basis.piTensorProduct (fun _ : Pos q => b)
  refine ⟨Pos q → Fin (finrank k (Unit → C)), inferInstance, fun x => ?_⟩
  refine ⟨fun t => Function.update (fun i => b (t i)) 0 (e.coord t x • b (t 0)), ?_⟩
  refine (sum_coord e x).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [MultilinearMap.map_update_smul, Function.update_eq_self_iff.mpr]
  · exact congrArg _ (Basis.piTensorProduct_apply _ _)
  · rfl

/-- Finite-column realization. -/
lemma finite_columns [Fintype B] [FiniteDimensional k C]
    (h : ∀ (s : Scene k C q) (K : Submodule k (B → U k C q s.ι)),
      (∀ τ, ∀ x ∈ valid P τ, ∀ v, s.Tagged τ v → plugAll v x ∈ K) → P s ≤ K) :
    ∃ T : Test C q, ∀ s : Scene k C q, T.rank s.S = finrank k (P s) := by
  let Col := Σ τ, Fin (finrank k (valid P τ))
  have hf (τ) : Free k (valid P τ) := Free.of_divisionRing k (valid P τ)
  let b τ := finBasis k (valid P τ)
  let c (i : Col) : B → U k C q Unit := (b i.1 i.2).val
  obtain ⟨D, _, hd⟩ := decompose (k := k) (C := C) (q := q)
  choose w hw using (fun r i => hd (c i r))
  let T : Test C q := {
    Row := B
    Col := Col
    Term := D
    tag := fun i => i.1
    coeff := fun r i t j => w r i t j ()
  }
  have run {ι : Type} (i : Col) (v : Pos q → ι → C) :
      T.run k i v = plugAll v (c i) := by
    funext r
    change _ = plug v (c i r)
    rw [hw, map_sum]
    exact Finset.sum_congr rfl (fun _ _ => (plug_word _ _).symm)
  refine ⟨T, fun s => ?_⟩
  let K : Submodule k (B → U k C q s.ι) := T.output s.S
  suffices K = P s by
    change finrank k K = _
    rw [this]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, v, hv, rfl⟩
    rw [run]
    exact (b i.1 i.2).property s v hv
  apply h
  intro τ x hx v hv
  let f := (plugAll v).comp (valid P τ).subtype
  change f ⟨x,hx⟩ ∈ K
  have hh := (b τ).sum_repr ⟨x,hx⟩
  rw [← hh, map_sum]
  apply K.sum_mem
  intro j _
  rw [map_smul]
  exact K.smul_mem _ (Submodule.subset_span ⟨⟨τ,j⟩, v, hv, run _ _⟩)

end Realization

lemma realize [Fintype A] [Fintype B] [FiniteDimensional k C]
    (f : ∀ ι : Type, (A → U k C q ι) →ₗ[k] (B → U k C q ι))
    (R : ∀ s : Scene k C q, B → Submodule k (U k C q s.ι))
    (hf : ∀ (ι : Type) v x, plugAll v (f Unit x) = f ι (plugAll v x))
    (hr : ∀ b, Generated (fun s => R s b)) :
    ∃ T : Test C q, ∀ s : Scene k C q,
      T.rank s.S + finrank k (feasible (f s.ι) (R s)) =
      finrank k (A → U k C q s.ι) + ∑ b, finrank k (R s b) := by
  classical
  let P (s : Scene k C q) := LinearMap.range (f s.ι) ⊔ Submodule.pi Set.univ (R s)
  suffices ∃ T : Test C q, ∀ s : Scene k C q, T.rank s.S = finrank k (P s) by
    obtain ⟨T, he⟩ := this
    refine ⟨T, fun s => ?_⟩
    rw [he, ← finrank_pi_space]
    exact finrank_range_sup _ _
  apply Realization.finite_columns
  intro s K h
  apply sup_le
  · rintro _ ⟨x, rfl⟩
    let v (p : Pos q → s.ι) (i : Pos q) : s.ι → C := Pi.single (p i) 1
    let w (p : Pos q → s.ι) (a : A) := pick p (x a)
    have ex : ∑ p, plugAll (v p) (w p) = x := by
      funext a
      rw [Finset.sum_apply]
      exact sum_plug_pick (x a)
    rw [← ex, map_sum]
    apply K.sum_mem
    intro p _
    rw [← hf]
    refine h (fun _ => .full) _ ?_ _ (fun _ => trivial)
    intro t u _
    rw [hf]
    exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
  · intro x hx
    rw [← Finset.univ_sum_single x]
    apply K.sum_mem
    intro b _
    let K' := K.comap (LinearMap.single k _ b)
    change x b ∈ K'
    refine hr b s K' ?_ (hx b trivial)
    intro τ y hy u hu
    change Pi.single b (plug u y) ∈ K
    have e : plugAll u (Pi.single b y) = Pi.single b (plug u y) := by
      funext c
      change plug u ((Pi.single b y : B → _) c) = _
      by_cases ec : c = b <;> simp [ec]
    rw [← e]
    refine h τ _ ?_ _ hu
    intro t w hw
    apply Submodule.mem_sup_right
    intro c _
    change plug w ((Pi.single b y : B → _) c) ∈ R t c
    by_cases ec : c = b
    · subst c; rw [Pi.single_eq_same]; exact hy t w hw
    · simp [ec]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
