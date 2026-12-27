module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Glance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad

/-!
# Comparing prices: the wide test

Cost comparisons made at short widths carry over the row covers,
hence test all sufficiently positive twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
section
variable {P Q P' Q' : Type 1} [Category.{0} P] [Category.{0} Q]
  [Category.{0} P'] [Category.{0} Q']
  [Preadditive P] [Preadditive Q] [Preadditive P'] [Preadditive Q']
variable {T U T' U' : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
  [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
variable {F : P ⥤ Q} {F' : P' ⥤ Q'} {R : P ⥤ P'} {S : Q ⥤ Q'}
  [F.Additive] [F'.Additive] [R.Additive] [S.Additive]
variable {X : Sh I T (Obj P)} {Y : Sh K U (Obj Q)}
  {X' : Sh I T' (Obj P')} {Y' : Sh K U' (Obj Q')}
variable {τ : TMap T U} {τ' : TMap T' U'} {r : TMap T T'} {s : TMap U U'}
variable {f : Txn (Obj.change F) τ X Y} {f' : Txn (Obj.change F') τ' X' Y'}
    {x : Txn (Obj.change R) r X X'} {y : Txn (Obj.change S) s Y Y'}

private lemma Junction.row (j : Junction f f' x y) {d} (h : Concentrated X d) {w}
    (i : w ≤ r d) (k : τ' w ≤ s (τ d)) :
    ((Obj.change F').map ((Γ X').map (homOfLE i) ≫ (x.app d).inv) ≫
      eqToHom (pivot j.strict.symm _)) ≫ (Obj.change S).map (f.app d).hom =
      (f'.app w).hom ≫ (Γ Y').map (homOfLE k) ≫ (y.app _).inv := by
  rw [← cancel_mono (y.app (τ d)).hom,Category.assoc,← j.square d h]
  simp only [Category.assoc,Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
  rw [eqToHom_trans_assoc, eqToHom_refl,Category.id_comp,← Functor.map_comp_assoc _ (x.app d).inv,
    Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp,f'.naturality_assoc,← Functor.map_comp]
  rfl

end
namespace Ward
variable {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
variable {R : Realization} [R.World] {h : b.Batch δ}
variable {X X' : Obj (House R (b.loose.comp (Sigma.fst (β := δ))) (fun j => D j.1))}
  {Y Y' : Obj (House R b.loose D)}
  {u : Ward (booth R (b.comp (Sigma.fst (β := δ))) (fun j => D j.1)) X}
  {u' : Ward (booth R (b.comp (Sigma.fst (β := δ))) (fun j => D j.1)) X'}
  {v : Ward (booth R b D) Y} {v' : Ward (booth R b D) Y'}
  {i : X ≅ X'} {j : Y ≅ Y'}
  {m : X ⟶ (Obj.change (VP.fan δ)).obj Y}
  {n : X' ⟶ (Obj.change (VP.fan δ)).obj Y'}

omit [Finite K] [LinearOrder K] in
private lemma switch (l : u.Cover v h m) (r : u'.Cover v' h n)
    (p : u.PIso u' i) (sq : m ≫ (Obj.change (VP.fan δ)).map j.hom = i.hom ≫ n) :
    v.PIso v' j := by
  refine ⟨l.test ?_,r.test ?_⟩
  · rw [sq]; exact p.hom.comp r.choose_spec.1.paid
  rw [← Iso.inv_hom_id_assoc i n,← sq,Category.assoc,Category.assoc,← Functor.map_comp,
    Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.comp_id]
  exact p.inv.comp l.choose_spec.1.paid

end Ward
namespace Outing
variable {u : Bill C P a A x c} {z : Bill C P b D (e x) c}
variable (t : Outing e u z) {r s : Register}

abbrev extend (f : Fringe a.loose) : Fringe b.loose :=
  f.reindex id t.rate.loose.lin

structure Sail (f : Fringe a.loose) where
  top : Outing e (u.pull f.drop) (z.pull f.drop)
  sq : Junction t.txn top.txn (u.pullTxn f.drop) (z.pullTxn f.drop)
  fan {W N d} : f.Fan x W N d →
    (t.extend f).Fan (e x) (t.τ W) (top.τ N) (t.τ d)
  space : VP.fan f.fiber ⋙ top.S = t.S ⋙ VP.fan f.fiber
  time : VP.fan f.fiber ⋙ top.T = t.T ⋙ VP.fan f.fiber
  adj : ∃ M : (VP.adj (fringe_batch f)).Hom
    (VP.adj (β := f.fiber) (fringe_batch (t.extend f))) t.S top.S,
      M.pullIso = eqToIso space

theorem coat (hr : r.Accurate) (hs : s.Accurate) (sail : ∀ f, t.Sail f) :
    (r.dress u).Coat t.path (s.dress z) t.txn := by
  refine Dress.coat_high t.rays (hr u).pmat (hs z).pmat ?_
  have sm : Slate c (u.margin x) := u.margin_x ▸ Slate.mult ..
  filter_upwards [Atlas.wideWith_high _ u.margin,Broad.fan u.hc sm] with d wd ⟨f,W,N,F,sl,w⟩
  refine ⟨(hs z).frame.toInertia.inZero (t.wide wd),?_⟩
  let g := sail f
  obtain ⟨M,k⟩ := g.adj
  have left := ((hr u).fan F w).strict t.path g.top.path M g.sq.strict.symm g.space g.time k
    (t.routed _) (g.top.routed _)
  rw [Ward.along_eq] at left
  exact Ward.switch left ((hs z).fan (g.fan F) (t.wide w))
    (g.top.glance (hr _) (hs _) (F.wideN w) sl)
    (g.sq.row (u.frameX.toInertia.inZero wd) F.ND (g.fan F).ND)

end Outing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
