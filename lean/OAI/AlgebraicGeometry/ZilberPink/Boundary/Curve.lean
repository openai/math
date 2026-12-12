module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Puncture
import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineCover
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Interpolation
import OAI.AlgebraicGeometry.ZilberPink.Boundary.FiniteValence

/-!
# Finite-valence curve lemma

A holomorphic map from the punctured line with finite fibers, whose image is
contained in countably many algebraic curves, is algebraic. Reduce to the
scalar case via a nonconstant regular function on an affine open.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set
open _root_.AlgebraicGeometry Analytic Filter Topology

variable {X : Type} [Var X] {C : Set X}

/-- A piecewise regular finite-fiber projection on an irreducible curve. -/
private lemma curve_projection (hc : ZC C) (hi : ZI C) (hd : dimZ C ≤ 1) (hn : C.Infinite) :
    ∃ g : X → ℂ, ∃ U : Set X, (C \ U).Finite ∧
      (∀ x ∈ U, HolAt g x) ∧
      ThinZ {p : ℂ × X | p.2 ∈ C ∧ g p.2 = p.1} := by
  classical
  obtain ⟨a,ha⟩ := hi.nonempty
  obtain ⟨U,hU,op,ha',-,aff⟩ := exists_affine_open (show univ ∈ znhds a from univ_mem)
  have exc : (C \ U).Finite := finite_curve_inter hi hd op.compl (fun h => h ha ha')
  obtain ⟨b,hb,hb'⟩ := hn.exists_notMem_finite (exc.insert a)
  let x : U := ⟨a,ha'⟩
  let y : U := ⟨b,not_not.mp fun h => hb' (Or.inr ⟨hb,h⟩)⟩
  obtain ⟨k,hk,hy,h⟩ := zc_singleton.compl.exists_nz (show y ∈ ({x} : Set U)ᶜ from
    fun e => hb' (Or.inl (congrArg Subtype.val (show y = x from e))))
  have ne : k y ≠ k x := fun e => h (show x ∈ nz k from
    fun z => hy (e.trans z)) rfl
  let D := (Subtype.val : U → X) ⁻¹' C
  have di : ZI D := op.openImm_val.zi_preimage hi ⟨x,ha⟩
  have dd : dimZ D ≤ 1 := (imm_val.dimZ_preimage_le C).trans hd
  have fin (z) : {u ∈ D | k u = z}.Finite :=
    finite_curve_inter di dd (zc_eq hk (Morph.const z)) (fun h =>
      ne ((show k y = z from h hb).trans (show k x = z from h ha).symm))
  let l (p : X) : U := if hp : p ∈ U then ⟨p,hp⟩ else x
  let g := k ∘ l
  have eq (u : U) : g u = k u := by simp [g,l,u.property]
  refine ⟨g,U,exc,?_,⟨?_,?_⟩⟩
  · intro p hp
    exact (hk.holAt _).comp (regAt_subtype.mpr (regAt_id.congr
      ((op.isOpen.eventually_mem hp).mono fun q hq => by simp [l,hq])))
  · have e : {p : ℂ × X | p.2 ∈ C ∧ g p.2 = p.1} =
        (fun u : U => (k u,u.val)) '' D ∪ (fun p => (g p,p)) '' (C \ U) := by
      ext ⟨z,p⟩
      constructor
      · rintro ⟨hp,e⟩
        change g p = z at e
        subst z
        by_cases h : p ∈ U
        · left
          exact ⟨⟨p,h⟩,hp,Prod.ext (eq ⟨p,h⟩).symm rfl⟩
        · exact Or.inr ⟨p,⟨hp,h⟩,rfl⟩
      · rintro (⟨u,hu,e⟩|⟨q,hq,e⟩)
        · exact e ▸ (show u.val ∈ C ∧ g u.val = k u from ⟨hu,eq u⟩)
        · exact e ▸ (show q ∈ C ∧ g q = g q from ⟨hq.1,rfl⟩)
    rw [e]
    exact ((hc.preimage morph_val).zk.image (hk.prodMk morph_val)).union
      (zc_finite (exc.image _)).zk
  · intro z
    refine (((fin z).image Subtype.val).union exc).subset ?_
    rintro p ⟨hp,e⟩
    by_cases h : p ∈ U
    · exact Or.inl ⟨⟨p,h⟩,⟨hp,(eq ⟨p,h⟩).symm.trans e⟩,rfl⟩
    · exact Or.inr ⟨hp,h⟩

private lemma scalar_sparse {U : Set ℂ} {g : ℂ → ℂ} (hu : U ∈ cofinite)
    (ha : AnalyticOnNhd ℂ g U) (hf : ∀ y, {x ∈ U | g x = y}.Finite) :
    Sparse (fun x y => y = g x) := by
  obtain ⟨p,q,h⟩ := Boundary.finite_valence hu ha hf
  let G := {x | q.eval x ≠ 0 ∧ g x * q.eval x = p.eval x}
  have hg : Gᶜ.Finite := h
  have gk : ZK G := by simpa using (zc_finite hg).zk.compl
  refine Sparse.of_thin ?_ (fun _ => finite_singleton _)
  have e : {z : ℂ × ℂ | z.2 = g z.1} =
      (Prod.fst ⁻¹' G ∩ {z | z.2 * q.eval z.1 = p.eval z.1}) ∪
      (fun x => (x, g x)) '' Gᶜ := by
    ext ⟨x,y⟩
    constructor
    · intro (h : y = g x)
      subst y
      by_cases h : x ∈ G
      · exact Or.inl ⟨h,h.2⟩
      · exact Or.inr ⟨x,h,rfl⟩
    · rintro (⟨⟨hx,he⟩,hy⟩|⟨z,_,e⟩)
      · exact mul_right_cancel₀ hx (Eq.trans hy he.symm)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rfl
  rw [e]
  exact ((gk.preimage morph_fst).inter
    (zc_eq (morph_snd.mul (morph_fst.polynomial_eval _))
      (morph_fst.polynomial_eval _)).zk).union (zc_finite (hg.image _)).zk

lemma morph_of_curve (f : ℂ → X) (ha : ∀ x, x ≠ 0 → HolAt f x)
    (hf : ∀ y, {x | x ≠ 0 ∧ f x = y}.Finite)
    {ι : Type} [Countable ι] (C : ι → Set X)
    (hd : ∀ i, ZC (C i) ∧ dimZ (C i) ≤ 1)
    (h : ∀ x, x ≠ 0 → ∃ i, f x ∈ C i) : Morph (fun x : Puncture => f x.val) := by
  have fin {A : Set X} (hA : A.Finite) : (f ⁻¹' A).Finite := by
    refine hA.preimage' (fun b _ => ((hf b).insert 0).subset (fun x e => ?_))
    exact or_iff_not_imp_left.mpr (fun h => ⟨h,e⟩)
  let F (x : Puncture) := f x
  have hol (x) : HolAt F x := (ha _ x.property).comp regAt_subtype_val
  have := zi_puncture.connectedSpace
  have := cManifold smooth_puncture
  obtain ⟨i,hi⟩ := hol_range_subset_of_iUnion hol (fun i => (hd i).1)
    (by rintro _ ⟨z,rfl⟩; exact mem_iUnion.mpr (h z z.property))
  let D := zcl (range F)
  have df (x) (hx : x ≠ 0) : f x ∈ D := subset_zcl ⟨⟨x,hx⟩,rfl⟩
  have dn : D.Infinite := by
    intro e
    apply infinite_univ (α := ℂ)
    exact ((fin e).insert 0).subset (fun x _ => or_iff_not_imp_left.mpr (df x))
  obtain ⟨g,U,exc,hg,hth⟩ := curve_projection zc_zcl (zi_hol_range hol).zcl
    ((dimZ_mono (zcl_minimal hi (hd i).1)).trans (hd i).2) dn
  let E := {x | x ≠ 0 ∧ f x ∈ U}
  have he : E ∈ cofinite := by
    refine ((fin exc).insert 0).subset fun x hx =>
      or_iff_not_imp_left.mpr (fun hn => ⟨df x hn,fun h => hx ⟨hn,h⟩⟩)
  have hs : Sparse (fun x y => y = g (f x)) := scalar_sparse he
    (fun _ hx => holAt_iff.mp ((hg _ hx.2).comp (ha _ hx.1)))
    (fun y => (fin (hth.finite y)).subset fun x hx => ⟨df x hx.1.1,hx.2⟩)
  exact ((hs.pull morph_val).bind (hth.sparse.pull morph_snd)).morph smooth_puncture hol
    (fun x => ⟨_,rfl,df x x.property,rfl⟩)

end OAI.AlgebraicGeometry.ZilberPink.AG
