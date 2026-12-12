module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Field
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Countable
public import OAI.AlgebraicGeometry.ZilberPink.AG.QSch
import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd

/-!
# Fields and orbits

Spread finite orbits to qbar constructible relations with finite fibers.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set
open _root_.AlgebraicGeometry

variable {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]

lemma fld_countable (x : X) : Countable (fld x) := by
  let f (z : fld x) := qsupp (x,z.val)
  refine Function.Injective.countable (f := f) (fun z w h => ?_)
  obtain ⟨σ,hσ⟩ := exists_qconj h
  rw [qconj_prodMk,qconj_complex,Prod.mk.injEq] at hσ
  exact Subtype.ext ((mem_fld_iff.mp z.property σ hσ.1).symm.trans hσ.2)

/-- Orbit of y under automorphisms fixing x. -/
def orbitOver (x : X) (y : Y) : Set Y := {b | ∃ σ, qconj σ x = x ∧ qconj σ y = b}

lemma orbitOver_finite {x : X} {z : ℂ} (hz : IsAlgebraic (fld x) z) :
    (orbitOver x z).Finite := by
  obtain ⟨p,hp,e⟩ := hz
  refine (Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f :=
    algebraMap (fld x) ℂ) hp)).subset ?_
  rintro _ ⟨σ,hσ,rfl⟩
  let τ : ℂ →ₐ[fld x] ℂ := { σ.toAlgHom with
    commutes' := fun a => mem_fld_iff.mp a.property σ hσ }
  rw [qconj_complex,mem_ofPred,Polynomial.IsRoot,Polynomial.eval_map_algebraMap]
  change Polynomial.aeval (τ z) p = _
  rw [Polynomial.aeval_algHom_apply,e,map_zero]

lemma orbitOver_vec {ι : Type} [Finite ι] {x : X} {a : ι → ℂ}
    (ha : ∀ i, IsAlgebraic (fld x) (a i)) : (orbitOver x a).Finite := by
  refine (Set.Finite.pi (fun i => orbitOver_finite (ha i))).subset ?_
  rintro _ ⟨σ,hσ,rfl⟩ i -
  exact ⟨_,hσ,(qconj_pi_apply ..).symm⟩

lemma qconj_of_zk {x x' : X}
    (h : ∀ s, ZK s → Defined s → x ∈ s → x' ∈ s) :
    ∃ σ, qconj σ x = x' := by
  suffices qsupp x = qsupp x' from exists_qconj this
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  intro t ht
  have z := zk_preimage_qsupp (constr_open ht)
  have d := defined_preimage_qsupp t
  exact ⟨h _ z d, not_imp_not.mp (h _ z.compl d.compl)⟩

/-- A finite bound on orbit size above x spreads to a finite bound on all
fibers of a constructible relation. -/
lemma spread_bound {ι : Type} [Finite ι] {x : X} {y : Y}
    (h : ∀ f : ι → Y, (∀ i, f i ∈ orbitOver x y) → ¬ Function.Injective f) :
    ∃ s : Set (X × Y), ZK s ∧ Defined s ∧ (x,y) ∈ s ∧
      ∀ (x' : X) (f : ι → Y), (∀ i, (x',f i) ∈ s) → ¬ Function.Injective f := by
  by_cases hempty : IsEmpty ι
  · exact (h (fun _ => y) (fun i => isEmptyElim i) (fun i => isEmptyElim i)).elim
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hempty
  let A := {s : Set (X × Y) | ZK s ∧ Defined s ∧ (x,y) ∈ s}
  have : Nonempty A := ⟨⟨_,zk_univ,defined_univ,mem_univ _⟩⟩
  have : Countable A := by
    change A.Countable
    apply countable_defined_zk.mono
    exact fun _ hs => ⟨hs.1,hs.2.1⟩
  let a (s : A) := {p : X × (ι → Y) | (∀ i, (p.1,p.2 i) ∈ s.val) ∧ Function.Injective p.2}
  by_contra! bad
  obtain ⟨⟨x',f⟩,hf⟩ := exists_forall_mem_zk a (by
    intro s
    rw [show a s = _ from ofPred_and]
    refine ZK.inter ?_ ?_
    · rw [ofPred_forall]
      exact zk_iInter fun i => s.property.1.preimage (morph_fst.prodMk (morph_snd.apply i))
    · have e : {p : X × (ι → Y) | Function.Injective p.2} =
          ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {p | p.2 i = p.2 j}ᶜ := by
        ext p; simp only [mem_ofPred,mem_iInter,mem_compl_iff]
        exact ⟨fun q _ _ n e => n (q e),fun q i j => not_imp_not.mp (q i j)⟩
      rw [e]
      exact zk_iInter fun i => zk_iInter fun j => zk_iInter fun _ =>
        (zc_eq (morph_snd.apply i) (morph_snd.apply j)).zk.compl)
    (fun s => by
      obtain ⟨b,g,hg⟩ := bad _ s.property.1 s.property.2.1 s.property.2.2
      exact ⟨(b,g),hg⟩)
    (by
      rintro ⟨s,z,d,m⟩ ⟨t,z',d',m'⟩
      exact ⟨⟨_,z.inter z',d.inter d',m,m'⟩,
        fun _ hp => ⟨fun i => (hp.1 i).1,hp.2⟩,fun _ hp => ⟨fun i => (hp.1 i).2,hp.2⟩⟩)
  have cong (i) : ∃ σ, qconj σ x = x' ∧ qconj σ y = f i := by
    obtain ⟨σ,hσ⟩ := qconj_of_zk (x := (x,y)) (x' := (x',f i)) (fun s z d m =>
      (hf ⟨s,z,d,m⟩).1 i)
    rw [qconj_prodMk,Prod.mk.injEq] at hσ
    exact ⟨σ,hσ⟩
  obtain ⟨τ,ht,-⟩ := cong i₀
  refine h (qconj τ⁻¹ ∘ f) ?_
    ((qconj_bijective _).1.comp (hf (Classical.ofNonempty)).2)
  intro i
  obtain ⟨σ,hx,hy⟩ := cong i
  exact ⟨τ⁻¹ * σ, by rw [qconj_mul,hx, ← ht,qconj_inv_qconj],
    by rw [qconj_mul,hy]; rfl⟩

lemma spread_finite {x : X} {y : Y} (h : (orbitOver x y).Finite) :
    ∃ s : Set (X × Y), ZK s ∧ Defined s ∧ (x,y) ∈ s ∧
      ∀ x', {y' | (x',y') ∈ s}.Finite := by
  let := h.fintype
  obtain ⟨s,z,d,m,k⟩ := spread_bound (x := x) (y := y)
    (ι := Fin (Fintype.card (orbitOver x y)+1)) (by
      intro f hf hi
      have := Fintype.card_le_of_injective (fun i => (⟨_,hf i⟩ : orbitOver x y))
        (fun _ _ e => hi (congrArg Subtype.val e))
      simp at this)
  refine ⟨s,z,d,m,fun x' => ?_⟩
  by_contra! hi
  have := hi.to_subtype
  let e := Infinite.natEmbedding {y' | (x',y') ∈ s}
  exact k x' (fun i => (e i).val) (fun i => (e i).property)
    (Subtype.val_injective.comp (e.injective.comp Fin.val_injective))

lemma spread_unique {x : X} {y : Y} (h : fld y ≤ fld x) :
    ∃ s : Set (X × Y), ZK s ∧ Defined s ∧ (x,y) ∈ s ∧
      ∀ x', {y' | (x',y') ∈ s}.Subsingleton := by
  have e {b} (hb : b ∈ orbitOver x y) : y = b := by
    obtain ⟨σ,hx,rfl⟩ := hb
    exact (fld_le_fld_iff.mp h σ hx).symm
  obtain ⟨s,z,d,m,k⟩ := spread_bound (x := x) (y := y) (ι := Bool)
    (fun f hf hi => Bool.false_ne_true (hi ((e (hf false)).symm.trans (e (hf true)))))
  refine ⟨s,z,d,m,fun x' a ha b hb => ?_⟩
  by_contra hne
  exact k x' (Bool.rec a b) (by rintro (_ | _); exact ha; exact hb)
    (by rintro (_ | _) (_ | _) g <;> first | rfl | exact (hne g).elim | exact (hne g.symm).elim)

end OAI.AlgebraicGeometry.ZilberPink.AG
