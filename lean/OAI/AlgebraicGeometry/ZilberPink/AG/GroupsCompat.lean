module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZPi
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd
public import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar
public import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Compatibility with `OAI.NumberTheory.Transcendence.Groups`
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open OAI.NumberTheory.Transcendence.Groups

/-- Compatibility between the variety structure and the algebra
of regular functions in `OAI.NumberTheory.Transcendence.Groups`: one immersion
induces both the variety structure and the preaffine structure. -/
class GroupsCompat (X : Type) [Var X] [Preaffine X] : Prop where
  exists_embed (X) : ∃ (ι : Type) (_ : Finite ι) (f : X → ι → ℂ), Imm f ∧ ZInducing f

variable {X Y : Type} [Var X] [Preaffine X] [Var Y] [Preaffine Y] {f : X → Y}

theorem GroupsCompat.of_imm [GroupsCompat Y] (h : Imm f) (k : ZInducing f) :
    GroupsCompat X :=
  let ⟨ι,_,_,i,z⟩ := exists_embed Y
  ⟨ι,_,_,i.comp h,z.comp k⟩

instance : GroupsCompat ℂ :=
  ⟨Unit, inferInstance, fun x _ => x,
    Imm.of_comp (morph_apply ()) (.pi fun _ => .id) Imm.id,
    Regular.zInducing_of_leftInverse (regular_pi_iff.mpr fun _ => regular_id)
      (regular_apply ()) (fun _ => rfl)⟩

variable [GroupsCompat X] [GroupsCompat Y]

open GroupsCompat

instance : GroupsCompat (X × Y) := by
  obtain ⟨ι,_,_,i,z⟩ := exists_embed X
  obtain ⟨κ,_,_,j,w⟩ := exists_embed Y
  exact ⟨ι ⊕ κ, inferInstance, _,
    (isoMorph_sumArrow ι κ ℂ).symm.imm.comp (i.prodMap j),
    zInducing_sumElim.comp (z.prodMap w)⟩

instance {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Var (A i)] [∀ i, Preaffine (A i)]
    [∀ i, GroupsCompat (A i)] : GroupsCompat (∀ i, A i) := by
  choose J inst f g z using fun i => exists_embed (A i)
  let e := Equiv.piCurry (fun (i : ι) (_ : J i) => ℂ)
  have h : ZInducing e.symm :=
    Regular.zInducing_of_leftInverse
      (regular_pi_iff.mpr fun p => (regular_apply p.1).apply p.2)
      (regular_pi_iff.mpr fun i => regular_pi_iff.mpr fun j => regular_apply (⟨i,j⟩ : Sigma J))
      e.apply_symm_apply
  exact ⟨Sigma J, inferInstance, _,
    (isoMorph_piCurry _).symm.imm.comp (imm_piMap g),
    h.comp (zInducing_piMap z)⟩

instance {m n : Type} [Finite m] [Finite n] : GroupsCompat (Matrix m n ℂ) :=
  inferInstanceAs (GroupsCompat (m → n → ℂ))

instance {s : Set X} [Fact (ZLC s)] : GroupsCompat s :=
  .of_imm imm_val zInducing_subtype_val

variable (X) in
theorem GroupsCompat.finiteType : ZFiniteType X :=
  let ⟨_,_,_,_,z⟩ := exists_embed X
  z.finiteType

variable (X) in
theorem GroupsCompat.zSeparated : ZSeparated X :=
  let ⟨_,_,_,h,z⟩ := exists_embed X
  z.regular.zSeparated h.injective

attribute [local instance] GroupsCompat.zSeparated

theorem morph_of_regular (hf : Regular f) : Morph f := by
  obtain ⟨ι,_,_,h,z⟩ := exists_embed X
  obtain ⟨κ,_,_,k,w⟩ := exists_embed Y
  apply k.morph_of_comp
  refine morph_pi_iff.mpr fun i => ?_
  obtain ⟨p,e⟩ := z.regular_iff_polynomial.mp ((w.regular.comp hf).apply i)
  exact (Morph.mvPolynomial_eval h.morph.apply p).congr e

variable {s t : Set X}

lemma zc_iff_zClosed : ZC s ↔ ZClosed s := by
  constructor
  · intro hs
    obtain ⟨ι,_,_,h,z⟩ := exists_embed X
    obtain ⟨p,rfl⟩ := hs.equations h
    exact zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
      (z.regular.mv_eval _).zClosed_eq_zero
  · intro hs
    conv_rhs => rw [show s = {x | ∀ p : coords X, (∀ y ∈ s, p.val y = 0) → p.val x = 0}
      from Set.ext fun _ => hs.mem_iff]
    rw [ofPred_forall]
    refine zc_iInter fun p => ?_
    rw [ofPred_forall]
    exact zc_iInter fun _ => zc_eq (morph_of_regular (regular_coord p)) (.const _)

variable (X) in
lemma zar_eq_zariski : zar X = zariski X :=
  TopologicalSpace.ext_iff_isClosed.mpr fun _ => zc_iff_zClosed

lemma zo_iff_zOpen : ZO s ↔ ZOpen s := by rw [ZO,ZOpen,zar_eq_zariski]

lemma zi_iff_zIrreducible : ZI s ↔ ZIrreducible s := by rw [ZI,ZIrreducible,zar_eq_zariski]

lemma zk_iff_zConstructible : ZK s ↔ ZConstructible s :=
  by rw [ZK,ZConstructible,zar_eq_zariski]

lemma zcl_eq_zClosure : zcl s = zClosure s := by rw [zcl,zClosure,zar_eq_zariski]

lemma comp_iff_zIsComponent : Comp s t ↔ ZIsComponent t s :=
  ⟨fun h => ⟨zi_iff_zIrreducible.mp h.zi,h.subset,fun _ a b c =>
    (h.maximal (zi_iff_zIrreducible.mpr a) c b).ge⟩,
    fun h => ⟨zi_iff_zIrreducible.mpr h.irreducible,h.subset,fun _ a b c => h.eq (zi_iff_zIrreducible.mp a) c b⟩⟩

lemma imm_of_zInducing (h : ZInducing f) : Imm f := by
  obtain ⟨ι,_,i,k,z⟩ := exists_embed X
  choose g hg e using fun j => h.exists_extend (z.regular.apply j)
  apply Imm.of_comp (Morph.pi fun j => morph_of_regular (hg j)) (morph_of_regular h.regular)
  exact k.congr fun x => funext fun j => congrFun (e j).symm x

variable [Affine X]

lemma closedImm_of_zInducing (h : ZInducing f) : ClosedImm f :=
  (imm_of_zInducing h).closedImm (zc_iff_zClosed.mpr h.zClosed_range)

variable (X) in
lemma isAffine_of_groups : IsAffine (model X).X :=
  let ⟨_,_,_,_,z⟩ := exists_embed X
  (closedImm_of_zInducing z).affine

lemma Morph.regular (h : Morph f) : Regular f := by
  obtain ⟨ι,_,_,_,z⟩ := exists_embed X
  intro g hg
  have m := morph_of_regular (regular_coord ⟨g,hg⟩)
  exact (z.regular_iff_polynomial.mpr
    ((m.comp h).exists_poly (closedImm_of_zInducing z))).coord.prop

lemma morph_iff_regular : Morph f ↔ Regular f :=
  ⟨Morph.regular,morph_of_regular⟩

lemma closedImm_iff_zInducing [Affine Y] : ClosedImm f ↔ ZInducing f := by
  refine ⟨fun h => ?_,closedImm_of_zInducing⟩
  obtain ⟨ι,_,i,_,z⟩ := exists_embed Y
  apply h.morph.regular.zInducing_iff.mpr
  intro g
  obtain ⟨p,e⟩ := (morph_of_regular (regular_coord g)).exists_poly
    ((closedImm_of_zInducing z).comp h)
  exact ⟨(z.regular.mv_eval p).coord,Subtype.ext (funext e)⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
