module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Reciprocal
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Locus
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim

/-!
# ReturnEstimates independence after inversion

Extend the original independent coordinates as parameters on the
joint locus. Its projection to these is dense. Transformation holds
on the joint locus. Projection to the transformed coordinates is
injective, hence dense too by dimension. Genericity on joint locus
thus prevents a low equation in the transformed coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard AG Set MvPolynomial

private lemma full {ι κ : Type} [Fintype ι] [Fintype κ] {π τ : ι → κ}
    (inj : Function.Injective π)
    (cov : ∀ j, j ∈ range π ∨ j ∈ range τ)
    {r : Root κ} {z : κ → ℂ} (hz : z ∈ r.base)
    (h : range π ⊆ range r.idx)
    {c d} (f : ∀ u ∈ r.hull z, Flip c d (u ∘ π) (u ∘ τ))
    {p : MvPolynomial ι ℤ}
    (zero : ∀ u ∈ r.hull z, eval u (rename τ (map (algebraMap ℤ ℂ) p)) = 0) :
    p = 0 := by
  have g (α : ι → κ) : Morph (fun u : κ → ℂ => u ∘ α) :=
    Morph.pi fun _ => Morph.id.apply _
  have hi : InjOn (fun u => u ∘ τ) (r.hull z) := by
    intro u hu v hv e
    dsimp only at e
    have e' : u ∘ π = v ∘ π := (f u hu).symm.unique (by rw [e]; exact (f v hv).symm)
    funext j
    rcases cov j with ⟨i,rfl⟩|⟨i,rfl⟩
    exacts [congrFun e' i, congrFun e i]
  have dense : zcl ((fun u => u ∘ τ) '' r.hull z) = univ := by
    refine (zi_univ_pi_complex _).eq_of_dimZ
      ⟨_,subset_zcl ⟨_,r.mem_hull hz,rfl⟩⟩ zc_zcl (subset_univ _) ?_
    rw [dimZ_zcl,(g τ).dimZ_image_injOn (r.zc_hull hz).zk hi Subset.rfl,
        ← r.zcl_project hz π inj h,dimZ_zcl]
    exact dimZ_image_le (g π) _
  let q := map (algebraMap ℤ ℂ) p
  have all : univ ⊆ (fun x => eval x q) ⁻¹' {0} := by
    rw [← dense]
    apply zcl_minimal _ (zc_singleton.preimage (Morph.mvPolynomial_eval Morph.id.apply q))
    rintro _ ⟨u,hu,rfl⟩
    exact (eval_rename ..).symm.trans (zero u hu)
  refine map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℂ) ?_
  rw [map_zero]
  exact funext (fun x => all (mem_univ x))

theorem free_flip :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix}, StdArity i →
      ∀ {x y c d : Space i}, Pays l c → Pays l d → ☆(Flip c d x y) →
        FreeAt l x → FreeAt l y := by
  eventually M =>
  have := ‡book
  intro l g i hi x y c d hc hd hf hx
  obtain ⟨k,z,π,τ,hπ,hτ,card,cov,ex,ey⟩ :
      ∃ (k : Ix) (z : Space k) (π τ : ★(i.α → k.α)),
        ☆(Function.Injective π) ∧ ☆(Function.Injective τ) ∧
        ☆(Fintype.card k.α) = ☆(Fintype.card i.α) + ☆(Fintype.card i.α) ∧
        ☆(∀ j, j ∈ range π ∨ j ∈ range τ) ∧ ☆(x = z ∘ π) ∧ ☆(y = z ∘ τ) := by
    transfer
    exact ⟨.of (i.α ⊕ i.α), Sum.elim x y, Sum.inl, Sum.inr,
      Sum.inl_injective, Sum.inr_injective, Fintype.card_sum, by rintro (_|_) <;> simp, rfl, rfl⟩
  have hk : StdArity k := (hi.add hi).of_le card.le
  obtain ⟨s,hs,h⟩ : ∃ s : ChosenParameters k, ☆(range π = range s.idx) ∧
      ∀ D H : ★ ℝ, ☆(Avoids D H x) → ☆(Avoids D H (z ∘ s.idx)) := by
    transfer [ex,hπ]
    subst x
    exact ⟨⟨_,_,hπ⟩,rfl,fun _ _ h => h⟩
  obtain ⟨r,cap,ext⟩ := ‡slot_extend hk g (x:=z) (s:=s)
    (fun D H hD hH => h _ _ ((‡free_iff).mp hx _ _ hD hH))
  have hz := cap.mem
  have prop (j : i.E) : ☆(∀ u ∈ r.hull z,
      (u (π j)-c j)*(u (τ j)-d j) = 1) := by
    obtain ⟨l₁,l₂,e₁,e₂⟩ : ∃ l₁ l₂ : k.E, ☆(l₁ = π j) ∧ ☆(l₂ = τ j) := by transfer; simp
    have pc := ‡MPay.add g (‡MPay.var g l₁)
      (‡MPay.neg (‡MPay.const g (hc j)))
    have pd := ‡MPay.add g (‡MPay.var g l₂)
      (‡MPay.neg (‡MPay.const g (hd j)))
    have p := ‡MPay.add g (‡MPay.mul g hk pc pd)
      (‡MPay.neg (‡MPay.const g (Paid.one g.toSound)))
    have a := ‡Captures.generic hk g cap p
    transfer [a,hf,ex,ey,e₁,e₂]
    subst x y l₁ l₂
    simp [← sub_eq_add_neg, sub_eq_zero] at a
    exact a (hf j)
  intro p hp
  have zero := ‡Captures.generic hk g cap
    (‡MPay.rename (‡ZPay.up g hp) τ hτ)
  transfer [hπ,cov,hz,ey,hs,ext,prop,zero]
  subst y
  refine or_iff_not_imp_left.mpr fun neg =>
    full hπ cov hz (hs.trans_subset ext) (c:=c) (d:=d) (τ:=τ)
      (fun u hu j => prop j u hu) (zero ?_)
  rw [eval_rename,eval_map]
  exact not_not.mp neg

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
