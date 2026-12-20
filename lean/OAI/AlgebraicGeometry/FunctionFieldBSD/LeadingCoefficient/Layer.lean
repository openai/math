module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Primary

/-!
# A finite-layer stabilization criterion

In the leading value calculation, the deep Selmer group S' need not
a priori have finite primary part. However one can bound the length
of its ℓ^m-torsion modulo the local contribution. This suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function AddCommGroup

variable {X Q T S : Type*} [AddCommGroup X] [AddCommGroup Q]
    [AddCommGroup T] [AddCommGroup S] {ℓ c t m : ℕ} [Fact ℓ.Prime]

/-- The local-to-global sequence X → Q → T (= deep Selmer) → S (= Sha).
At level m suppose T[ℓ^m] finite. Its length minus the known local
contribution is an apparent Sha length. A sufficiently small bound
either on *that number* or on the true Sha length implies Sha stabilization. -/
theorem stabilize [Finite Q] [Finite (layer ℓ m T)]
    (loc : X →+ Q) (bd : Q →+ T) (down : T →+ S)
    (ex : Exact loc bd) (ed : Exact bd down) (surj : Surjective down)
    (hq : ∀ x ∈ primaryComponent Q ℓ, ℓ^c • x = 0)
    (ht : c+t < m)
    (small : (Finite (primaryComponent S ℓ) ∧ len ℓ (primaryComponent S ℓ) ≤ t) ∨
      len ℓ (layer ℓ m T) - (len ℓ Q - len ℓ loc.range) ≤ t) :
    Finite (primaryComponent S ℓ) ∧
      len ℓ (layer ℓ m T) =
        len ℓ Q - len ℓ loc.range + len ℓ (primaryComponent S ℓ) ∧
      ∀ x ∈ primaryComponent T ℓ, ℓ^(c+t) • x = 0 := by
  have local_kill (x : T) (hx : x ∈ primaryComponent T ℓ) (h : down x = 0) :
      ℓ^c • x = 0 := by
    obtain ⟨y,rfl⟩ := (ed _).mp h
    obtain ⟨z,hz,e⟩ := primary_lift bd y hx
    rw [← e, ← map_nsmul, hq z hz, map_zero]
  let f := down.comp (layer ℓ m T).subtype
  have hr : f.range ≤ primaryComponent S ℓ := by
    rintro _ ⟨x,rfl⟩
    exact primary_map down (layer_le_primary x.property)
  have K : down.ker = bd.range := SetLike.ext ed
  have : Finite down.ker := K ▸ (Finite.of_surjective _ bd.rangeRestrict_surjective)
  -- ker f counts exactly the local contribution (ℓ-primary part)
  have amount : len ℓ f.ker = len ℓ Q - len ℓ loc.range := by
    let j (x : primaryComponent down.ker ℓ) : f.ker :=
      ⟨⟨x.val.val, kill_mono (by omega)
        (local_kill _ (primary_map down.ker.subtype x.property) x.val.property)⟩,x.val.property⟩
    have bj : Bijective j := by
      constructor
      · exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => x.val.val) e))
      · rintro ⟨⟨x,hx⟩,h⟩
        exact ⟨⟨⟨x,h⟩,m,Subtype.ext hx⟩,rfl⟩
    rw [← len_bijective ℓ bj,len_primary,K,len_exact ℓ ex]
    change len ℓ bd.range = len ℓ loc.range + len ℓ bd.range - len ℓ loc.range
    omega
  have sum := len_ker_add_range ℓ f
  rw [amount] at sum
  have test : len ℓ f.range ≤ t := by
    rcases small with ⟨fin,h⟩|h
    · exact (len_le_inj _ (AddSubgroup.inclusion_injective hr)).trans h
    · omega
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have kill (x : T) (hx : x ∈ primaryComponent T ℓ) : ℓ^(c+t) • x = 0 := by
    refine kill_stop ht (fun y hy => ?_) hx
    have hd : down y ∈ f.range := ⟨⟨y,hy⟩,rfl⟩
    rw [pow_add,mul_smul]
    refine local_kill _ (nsmul_mem (layer_le_primary hy) _) ?_
    rw [map_nsmul]
    exact congrArg Subtype.val (kill_len test (x := ⟨_,hd⟩)
      (primary_inj f.range.subtype_injective (hr hd)))
  have eq : f.range = primaryComponent S ℓ := by
    refine le_antisymm hr (fun y hy => ?_)
    obtain ⟨x,rfl⟩ := surj y
    obtain ⟨z,hz,e⟩ := primary_lift down x hy
    exact ⟨⟨z,kill_mono ht.le (kill z hz)⟩,e⟩
  rw [← eq]
  exact ⟨this,sum,kill⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
