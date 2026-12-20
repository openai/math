module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Saturated subspaces for a semilinear system

Let `σ` be an automorphism of a field `k` with finite fixed field, and let
the `C i` be `σ`-semilinear endomorphisms of a finite-dimensional space.
A subspace is saturated if it is stable under every `C i` and the induced
maps on the quotient are jointly injective.

`finite_saturated_subspaces` proves finiteness by induction on dimension.
For a maximal proper stable subspace `U` and a saturated subspace `W`,
the intersection `J = W ∩ U` is saturated in `U`. Either `W = J` or
`W` is the kernel of an equivariant map to `U / J`. Such maps form a
finite set by descent to the fixed field.

`exists_finite_cover_of_chains` treats chains of subspaces, each of which
is an intersection of preimages of other subspaces in the same chain.
-/

@[expose] public section

namespace OAI.LinearAlgebra.Semilinear

open Module

variable {k E F ι : Type*} [Field k] [AddCommGroup E] [AddCommGroup F]
  [Module k E] [Module k F] {σ : k →+* k}

/-- Finiteness of equivariant linear maps between finite-dimensional semilinear
systems with jointly injective target. -/
theorem finite_equivariant_maps [Module.Finite k E] [Module.Finite k F]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) (D : ι → F →ₛₗ[σ] F)
    (hD : ∀ x y : F, (∀ i, D i x = D i y) → x = y) :
    {f : E →ₗ[k] F | ∀ i x, f (C i x) = D i (f x)}.Finite := by
  set S := {f : E →ₗ[k] F | ∀ i x, f (C i x) = D i (f x)}
  -- Pick a k-basis for the span of the equivariant maps from those maps.
  obtain ⟨b, hsub, hspan, hlin⟩ := exists_linearIndependent k S
  have := hlin.finite
  let := Fintype.ofFinite b
  let L : (b → k) → E →ₗ[k] F := fun a ↦ ∑ j : b, a j • j.val
  have hfin : {a : b → k | ∀ j, σ (a j) = a j}.Finite := Set.Finite.pi' (fun _ ↦ hf)
  refine (hfin.image L).subset ?_
  intro f h
  obtain ⟨a, ha⟩ : ∃ a, L a = f := by
    apply (Submodule.mem_span_range_iff_exists_fun k (v := Subtype.val)).mp
    rw [Subtype.range_val, hspan]
    exact Submodule.subset_span h
  -- For f equivariant, its coordinates a are in the fixed field. Indeed,
  -- applying inverse σ to coordinates leaves its composites with every D i unchanged.
  choose c hc using fun j ↦ hs (a j)
  have e : L c = f := by
    ext x
    apply hD
    intro i
    have e' (j : b) : j.val (C i x) = D i (j.val x) := hsub j.property i x
    rw [← h i x, ← ha]
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smulₛₗ,
      hc, e']
  have eca : ∀ j, c j = a j := Fintype.linearIndependent_iffₛ.mp hlin c a (e.trans ha.symm)
  exact ⟨c, fun j ↦ (hc j).trans (eca j).symm, e⟩

-- Project E along W onto U / (W ∩ U).
private lemma exists_projection {U W : Submodule k E} (h : U ⊔ W = ⊤)
    {J : Submodule k U} (hJ : W.comap U.subtype = J) :
    ∃ f : E →ₗ[k] U ⧸ J, ∀ x (y : U), f x = J.mkQ y ↔ x - (y : E) ∈ W := by
  have ex (x : E) : ∃ y : U, x - (y : E) ∈ W := by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ W from h.symm ▸ trivial)
    exact ⟨⟨u, hu⟩, by simpa using hw⟩
  choose u hu using ex
  have e (x : E) (y : U) : J.mkQ (u x) = J.mkQ y ↔ x - (y : E) ∈ W := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hJ]
    change (u x : E) - (y : E) ∈ W ↔ _
    rw [← sub_sub_sub_cancel_left (y : E) (u x : E) x, W.sub_mem_iff_left (hu x)]
  refine ⟨⟨⟨fun x ↦ J.mkQ (u x), ?_⟩, ?_⟩, e⟩
  · intro x y
    rw [← map_add, e, Submodule.coe_add, add_sub_add_comm]
    exact W.add_mem (hu x) (hu y)
  · intro a x
    change J.mkQ (u (a • x)) = a • J.mkQ (u x)
    rw [← map_smul, e, Submodule.coe_smul_of_tower, ← smul_sub]
    exact W.smul_mem a (hu x)

/-- Finiteness of saturated subspaces of a finite-dimensional semilinear system
over a field with finite fixed field. -/
theorem finite_saturated_subspaces [Module.Finite k E]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) :
    {W : Submodule k E | ∀ x, x ∈ W ↔ ∀ i, C i x ∈ W}.Finite := by
  induction h : finrank k E using Nat.strong_induction_on generalizing E with | h n ih =>
  cases subsingleton_or_nontrivial (Submodule k E)
  · exact Set.Finite.of_subsingleton _
  let stable (U : Submodule k E) := ∀ i, ∀ x ∈ U, C i x ∈ U
  have stbot : stable ⊥ := by simp [stable]
  obtain ⟨U, -, ⟨hproper, hU⟩, hmax⟩ :=
    exists_maximal_ge_of_wellFoundedGT (fun U => U ≠ ⊤ ∧ stable U) ⊥ ⟨bot_ne_top, stbot⟩
  let C' : ι → U →ₛₗ[σ] U := fun i ↦ (C i).restrict (hU i)
  let S := {W : Submodule k E | ∀ x, x ∈ W ↔ ∀ i, C i x ∈ W}
  let r : Submodule k E → Submodule k U := fun W ↦ W.comap U.subtype
  have hsub : r '' S ⊆ {J | ∀ x, x ∈ J ↔ ∀ i, C' i x ∈ J} := by
    rintro _ ⟨W, hW, rfl⟩ x
    exact hW x
  apply Set.Finite.of_finite_fibers r
  · exact (ih _ ((Submodule.finrank_lt hproper).trans_eq h) C' rfl).subset hsub
  intro J hJ
  have hsat := hsub hJ
  -- Taking the quotient of U by J gives a jointly injective system.
  let D : ι → (U ⧸ J) →ₛₗ[σ] U ⧸ J :=
    fun i ↦ J.mapQ J (C' i) (fun x hx ↦ (hsat x).mp hx i)
  have hD : ∀ x y, (∀ i, D i x = D i y) → x = y := by
    intro x y
    obtain ⟨x, rfl⟩ := J.mkQ_surjective x
    obtain ⟨y, rfl⟩ := J.mkQ_surjective y
    intro hxy
    refine (Submodule.Quotient.eq J).mpr ((hsat _).mpr (fun i ↦ ?_))
    rw [map_sub]
    exact (Submodule.Quotient.eq J).mp (hxy i)
  refine (((finite_equivariant_maps hs hf C D hD).image LinearMap.ker).insert
    (J.map U.subtype)).subset ?_
  rintro W ⟨hW, hres : W.comap U.subtype = J⟩
  by_cases hsup : U ⊔ W = ⊤
  · -- W is the kernel of some equivariant linear map E → U / J.
    right
    obtain ⟨f, ef⟩ := exists_projection hsup hres
    refine ⟨f, fun i x ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := J.mkQ_surjective (f x)
      rw [← hy]
      apply (ef _ (C' i y)).mpr
      change C i x - C i y ∈ W
      rw [← map_sub]
      exact (hW _).mp ((ef _ _).mp hy.symm) i
    · ext x
      rw [LinearMap.mem_ker]
      simpa only [map_zero, Submodule.coe_zero, sub_zero] using ef x 0
  · -- W ≤ U, hence W = J as a submodule of E.
    left
    have st : stable (U ⊔ W) := by
      intro i x hx
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr
        ⟨_, hU i _ hu, _, (hW _).mp hw i, (map_add (C i) u w).symm⟩
    have le : W ≤ U := le_sup_right.trans (hmax ⟨hsup, st⟩ le_sup_left)
    rw [← hres, Submodule.map_comap_subtype, inf_eq_right.mpr le]

/-- Finite-state version of `finite_saturated_subspaces`, where each operator is equipped
with an action `j ↦ t j i` on a finite set of states. -/
theorem finite_saturated_families [Module.Finite k E]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) {J : Type*} [Finite J] (t : J → ι → J) :
    {W : J → Submodule k E | ∀ j x, x ∈ W j ↔ ∀ i, C i x ∈ W (t j i)}.Finite := by
  classical
  -- Encode the states in the product space J → E, with one operator per edge
  -- (apply C i to the source coordinate and write to the target coordinate).
  -- Postulated family saturation gives saturation of the product subspace.
  let s := LinearMap.single k (fun _ : J ↦ E)
  let D : J × ι → (J → E) →ₛₗ[σ] J → E :=
    fun ji ↦ (s (t ji.1 ji.2)).comp ((C ji.2).comp (LinearMap.proj ji.1))
  have mem (W : J → Submodule k E) (j : J) (x : E) :
      s j x ∈ Submodule.pi Set.univ W ↔ x ∈ W j := by
    rw [Submodule.mem_pi]
    constructor
    · intro h
      simpa [s] using h j trivial
    · rintro h j' -
      by_cases e : j' = j
      · simpa [e, s] using h
      · simp [s, e]
  apply Set.Finite.of_finite_image (f := Submodule.pi Set.univ)
  · apply (finite_saturated_subspaces hs hf D).subset
    rintro _ ⟨W, hW, rfl⟩ x
    rw [Submodule.mem_pi]
    constructor
    · intro hx ji
      exact (mem _ _ _).mpr ((hW _ _).mp (hx ji.1 trivial) ji.2)
    · intro hx j _
      exact (hW j _).mpr (fun i ↦ (mem _ _ _).mp (hx (j, i)))
  · intro W _ W' _ e
    ext j x
    rw [← mem, ← mem, e]

/-- A finite set contains every chain of subspaces in which each member
is the simultaneous preimage of a tuple in the chain. -/
theorem exists_finite_cover_of_chains [Module.Finite k E] [Finite ι]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) :
    ∃ P : Set (Submodule k E), P.Finite ∧
      ∀ S : Set (Submodule k E), IsChain (· ≤ ·) S →
      (∀ w ∈ S, ∃ r : ι → S, ∀ x, x ∈ w ↔ ∀ i, C i x ∈ (r i).val) →
      S ⊆ P := by
  let J := Fin (finrank k E + 1)
  let fam (t : J → ι → J) :=
    {W : J → Submodule k E | ∀ j x, x ∈ W j ↔ ∀ i, C i x ∈ W (t j i)}
  refine ⟨⋃ t, ⋃ W ∈ fam t, Set.range W, Set.finite_iUnion (fun t ↦
    (finite_saturated_families hs hf C t).biUnion (fun W _ ↦ Set.finite_range W)), ?_⟩
  intro S hS hpre w hw
  -- Index the chain by dimension; pad to a family indexed by J.
  let d : S → J := fun u ↦ ⟨_, Nat.lt_succ_of_le u.val.finrank_le⟩
  have hinj : Function.Injective d := by
    intro u v e
    have he := congrArg Fin.val e
    apply Subtype.ext
    rcases hS.total u.property v.property with h | h
    · exact Submodule.eq_of_le_of_finrank_eq h he
    · exact (Submodule.eq_of_le_of_finrank_eq h he.symm).symm
  have : Nonempty S := ⟨⟨w, hw⟩⟩
  let W : J → Submodule k E := fun j ↦ (Function.invFun d j).val
  have hd (u : S) : W (d u) = u.val :=
    congrArg Subtype.val (Function.leftInverse_invFun hinj u)
  choose r hr using fun j ↦ hpre (W j) (Function.invFun d j).property
  let t : J → ι → J := fun j i ↦ d (r j i)
  have hmem : W ∈ fam t := fun j x ↦ by simpa only [t, hd] using hr j x
  exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion₂.mpr ⟨W, hmem, _, hd ⟨w, hw⟩⟩⟩

end OAI.LinearAlgebra.Semilinear
