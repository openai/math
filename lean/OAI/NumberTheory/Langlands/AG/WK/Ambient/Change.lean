module

public import OAI.NumberTheory.Langlands.AG.EG.Presentation
public import OAI.NumberTheory.Langlands.AG.WK.Ambient.Small

/-! # Change of presentation to the closed subspace
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}

namespace WK.Ambient
open EG
variable {W : Space k} {H : GD W} {u : W ⟶ X} {i : H.Map G u}
variable {A B : CommAlgCat.{0} k}
variable (h : Ambient i s)


structure Obj (h : Ambient i s) where
  V : MD G.mesh
  cart : V.Cart
  small : h.Small V.net

namespace Obj
def outer {h : Ambient i s} (x : h.Obj) := x.V.net
def inner {h : Ambient i s} (x : h.Obj) := (restrict i x.V).net
end Obj

variable [MeshAPI k]

lemma outer (g : G.CanNet) : Presents h.Small (Obj.outer (h := h)) where
  rep := h.replete_small
  good x := x.small
  cover V v := by
    obtain ⟨N,f,b⟩ := MeshAPI.md_ext g (MeshAPI.cart_md g v.ok.wet)
    exact ⟨⟨N.md,N.cart_md,(h.replete_small.bij b).mpr v⟩,f,b⟩

lemma inner (x : G.net.pt A) (d : Detect (h.cutter x)) (g : H.CanNet) :
    Presents (Ok H Set.univ) (Obj.inner (h := h)) where
  rep := replete
  good y := h.restrict_ok x d y.cart y.small.ok
  cover M m := by
    obtain ⟨N,f,b⟩ := MeshAPI.md_ext g (MeshAPI.cart_md g m.wet)
    have a := N.cart_md
    have v : MD.Bij (h.unit' N.md).net := fun _ y => h.unit'_bij a y.val
    exact ⟨⟨_,h.push_cart a,h.push_small a ((replete.bij b).mpr m)⟩,_,
      compBij (bij_inverse v) b⟩

omit [MeshAPI k] in
private lemma transfer {M N O : MD G.mesh} (f : M ⟶ N) (g : N ⟶ O)
    {φ : A ⟶ B} {x : X A} {y : X B} (a : G.Step φ x y)
    (m : Function.Bijective (M.map a)) (n : Function.Bijective (N.map a))
    (o : Function.Bijective (O.map a)) (b : SESAt f g x) :
    SESAt f g y := by
  refine ⟨?_,?_,?_⟩
  · intro u v e
    obtain ⟨u,rfl⟩ := m.2 u
    obtain ⟨v,rfl⟩ := m.2 v
    erw [← f.nat, ← f.nat] at e
    rw [b.1 (n.1 e)]
  · intro v
    obtain ⟨v,rfl⟩ := n.2 v
    erw [← g.nat]
    constructor
    · intro e
      obtain ⟨u,rfl⟩ := (b.2.1 _).mp (o.1 (e.trans (map_zero _).symm))
      exact ⟨_,(f.nat a u).symm⟩
    · rintro ⟨u,e⟩
      obtain ⟨u,rfl⟩ := m.2 u
      erw [← f.nat] at e
      rw [(b.2.1 _).mpr ⟨_,n.1 e⟩,map_zero]
  · intro v
    obtain ⟨v,rfl⟩ := o.2 v
    obtain ⟨u,rfl⟩ := b.2.2 v
    exact ⟨_,(g.nat a u).symm⟩

lemma ses (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) (g : G.CanNet) (g' : H.CanNet)
    (l m n : h.Obj) :
    MD.SES l.outer m.outer n.outer ↔ MD.SES l.inner m.inner n.inner := by
  have b (v : h.Obj) := restrict_cart (i := i) v.cart
  have c (v : h.Obj) : MD.Bij (h.unit v.V).net :=
    h.unit_bij v.cart v.small.killed
  constructor
  · intro t
    obtain ⟨a,f,e⟩ := exists_ses g l.cart m.cart n.cart t
    exact ses_of_test (b l) (b m) (b n) (a.pull _) (f.pull _) _ (h.atlas_cut x hx)
      (transfer a f (h.π x.val) (c l x) (c m x) (c n x) (e x))
  · intro t
    obtain ⟨a,f,e⟩ := exists_ses g' (b l) (b m) (b n) t
    exact sesOfBij (c l) (c m) (c n) ⟨(h.map a).net,(h.map f).net,fun _ y => e (h.cutter y)⟩

lemma change (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) (g : G.CanNet) (g' : H.CanNet)
    (d : Detect (h.cutter x)) :
    ∃ e : Groth h.Small ≃ₗ[ℚ] EG H Set.univ, ∀ v : h.Obj,
      e (Groth.cl _ v.outer) = Groth.cl _ v.inner :=
  (h.outer g).equiv (h.inner x d g') (h.ses x hx g g')

/-- Remaining hypotheses: regularity and small-module dévissage. -/
def incl (h : Ambient i s) : Groth h.Small →ₗ[ℚ] EG G s :=
  Groth.incl h.replete_small (fun _ m => m.ok)

structure Complete (h : Ambient i s) : Prop where
  coh : Coh G
  can : H.CanNet
  reg : Regular G s
  test : ∃ A, ∃ x : G.net.pt A, FpqcSurj (ofPoint x.val) ∧ Detect (h.cutter x)
  dev : Function.Bijective h.incl

variable {h}
namespace Complete

lemma presents (c : h.Complete) :
    Presents (Ok H Set.univ) (Obj.inner (h := h)) :=
  let ⟨_,x,_,d⟩ := c.test
  h.inner x d c.can

lemma compare (c : h.Complete) :
    ∃ e : EG H Set.univ ≃ₗ[ℚ] WK s G.steps, ∀ v : h.Obj,
      euler c.coh (e (Groth.cl _ v.inner)) = Groth.cl _ v.outer := by
  obtain ⟨_,x,hx,d⟩ := c.test
  obtain ⟨f,w⟩ := h.change x hx c.coh.can c.can d
  let i := LinearEquiv.ofBijective _ c.dev
  let p := LinearEquiv.ofBijective _ (c.reg.bijective c.coh)
  refine ⟨f.symm.trans (i.trans p.symm), fun v => ?_⟩
  change p (p.symm (i (f.symm _))) = _
  rw [← w v, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  exact Groth.incl_cl _ _ v.small

def equiv (c : h.Complete) := c.compare.choose

lemma equiv_cl (c : h.Complete) (v : h.Obj) :
    euler c.coh (c.equiv (Groth.cl _ v.inner)) = Groth.cl _ v.outer :=
  c.compare.choose_spec v

omit [MeshAPI k] in
private lemma cong {u' : W ⟶ X} {i' : H.Map G u'} (e : u = u') (b : i.arr = i'.arr)
    (M : MD G.mesh) : restrict i M = restrict i' M := by
  subst u'
  cases i; cases i'
  cases b
  rfl

variable {X' W' : Space k} {G' : GD X'} {H' : GD W'} {u' : W' ⟶ X'}
    {i' : H'.Map G' u'} {s' : Set X'.Pt} {h' : Ambient i' s'}
    {f : W' ⟶ W} {g : X' ⟶ X}

lemma natural (c : h.Complete) (c' : h'.Complete)
    (a : H'.Map H f) (b : G'.Map G g) (hf : Flat f) (hg : Flat g)
    (sq : IsPullback f u' u g) (w : a.arr ≫ i.arr = i'.arr ≫ b.arr)
    (e : ptMap g ⁻¹' s ⊆ s') :
    c'.equiv.toLinearMap ∘ₗ EG.pull a hf (Set.subset_univ _) =
      pullG b e ∘ₗ c.equiv.toLinearMap := by
  refine c.presents.ext fun v => ?_
  have z : h'.Killed (restrict b v.V).net := by
    intro A x r t
    refine v.small.killed ((netMap b hg).app x) r ?_
    change r ∈ (h.closed.ideal.pull g).val x.val
    rwa [(h.closed.defines.pull sq).unique h'.closed.defines]
  let v' : h'.Obj :=
    ⟨_,restrict_cart v.cart,v.small.ok.pull b hg e,z⟩
  have ii : v.inner.pull (netMap a hf) = v'.inner :=
    congrArg MD.net (cong (i := a.trans i) (i' := i'.trans b) sq.w w v.V)
  change c'.equiv (EG.pull _ _ _ _) = pullG b e (c.equiv _)
  apply (c'.reg.bijective c'.coh).1
  rw [EG.pull_cl _ _ _ (c.presents.good v),ii,c'.equiv_cl,
    ← pull_euler _ hg c.coh,c.equiv_cl]
  exact (EG.pull_cl _ _ _ v.small.ok).symm

end Complete

lemma api
    (all : ∀ {X W : Space k} {G : GD X} {H : GD W} {u : W ⟶ X} {i : H.Map G u}
      {s} (h : Ambient i s), h.Complete) : EGAPI k :=
  ⟨⟨{
    val H := EG H Set.univ
    pull a hf := EG.pull a hf (Set.subset_univ _)
    lift h := (all h).equiv.toEquiv
    pull_refl hf := EG.pull_refl hf (Set.subset_univ _)
    lift_pull h h' a b hf hg sq w e :=
      LinearMap.congr_fun ((all h).natural (all h') a b hf hg sq w e)
  }⟩⟩

end WK.Ambient

end OAI.NumberTheory.Langlands.AG
