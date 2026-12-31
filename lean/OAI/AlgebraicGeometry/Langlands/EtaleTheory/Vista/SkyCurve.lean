module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista.Sky
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.NumberTheory.Langlands.AG.SpreadProper
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista.SkyLift
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista.SkyBoundary
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Spreading curve compactifications -/

open CategoryTheory Filter
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista
open NumberTheory.Langlands.AG Space
open scoped InvSystem

variable {ι : Type} [Preorder ι] {X : Vista ι} {S U Y : Space ℤ}

def line (X : Vista ι) : Vista ι where
  obj i := Lyn (X.obj i)
  map e := Lyn.map (X.map e)
  map_refl i := by rw [X.map_refl, Lyn.map_id]
  map_trans _ _ := by rw [← Lyn.map_comp, X.map_trans]

def Anchor.line (s : Anchor X S) : Anchor X.line (Lyn S) where
  f i := Lyn.map (s.f i)
  w e := (Lyn.map_comp ..).symm.trans (congrArg Lyn.map (s.w e))

variable [CurveAPI]

def π (X : Vista ι) : Cart X.line X where
  f _ := Lyn.π _
  sq _ := Lyn.pullback _
  ft _ := (Curve.lyn _).proper.finiteType

variable [OrderBot ι] [IsDirectedOrder ι] [AffineSpreadLaw]

lemma curve {C : Vista ι} (f : Cart C X.line) (hx : Good X)
    (hd : ∀ i, DenseRange (ptMap (X.proj i))) (hf : ∀ i, FiniteMap (f.f i))
    (hc : Curve (f.f ⊤ ≫ Lyn.π _)) :
    ∀ᶠ i : ι in atTop, Curve (f.f i ≫ Lyn.π _) := by
  let s := f.comp (π X)
  change Curve (s.f ⊤) at hc
  filter_upwards [s.eventually_spread hx AffineSpreadLaw.smooth hc.smooth] with i hi
  refine ⟨hi, ?_, (hf i).proper.comp (Curve.lyn _).proper, _, rfl, hf i⟩
  have := hx.noeth i
  refine hi.fibersPureDim_of_dense (X.proj i) (hd i) ?_
  have t := s.sq (show (i : WithTop ι) ≤ ⊤ from le_top)
  have p := pb.isPullback (s.f i) (X.proj i)
  obtain ⟨u,w,e⟩ := t.exists_lift _ _ p.w
  refine hc.fibers.base (show IsPullback u (pb.snd _ _) (s.f ⊤) (𝟙 _) from ?_)
  exact .of_right (by rw [w, Category.id_comp]; exact p) (by rw [Category.comp_id,e]) t

variable {j : U ⟶ Lyn S} {g : Y ⟶ U}

lemma step (hx : Good X) (hd : ∀ i, DenseRange (ptMap (X.proj i)))
    (s : Anchor X S) (hj : OpenImm j) (hg : FiniteType g)
    {V : Vista ι} (k : Cart V X.line) (a : Anchor V U)
    (below : ∀ i, IsPullback (a.f i) (k.f i) j (Lyn.map (s.f i)))
    {C : Vista ι} (f : Cart C X.line) (hf : ∀ i, FiniteMap (f.f i))
    (hc : Curve (f.f ⊤ ≫ Lyn.π _)) (c : SplitBoundary (Lyn.π _) (k.f ⊤))
    (p : Box (f.f ⊤) (k.f ⊤)) (d : SplitBoundary (f.f ⊤ ≫ Lyn.π _) p.a)
    {b : p.T ⟶ Y} (hb : IsPullback b p.b g (a.f ⊤)) :
    ∃ i : ι, SplitAfter j g (s.f i) := by
  let z := Boxes.ofTop f.arr k.arr p
  have ho i : OpenImm (k.f i) := hj.base (below i)
  have so i := (Curve.lyn (X.obj i)).proper.separated
  have bv := (π X).boundary k hx so ho c
  have bz := (f.comp (π X)).boundary z.cartA hx
    (fun i => (hf i).proper.separated.comp (so i))
    (fun i => (ho i).base (z i).sq.flip) d
  have l := lift_anchor z.cartB (k.good ((π X).good hx)) hg a hb
  obtain ⟨i,⟨b,h⟩,cc,⟨v⟩,⟨w⟩⟩ := (l.and ((curve f hx hd hf hc).and (bv.and bz))).exists
  exact ⟨i,_,_,_,below i,_,b,_,h,⟨_,_,_,(z i).sq,hf i,cc⟩,v,w⟩

public lemma spread [SpreadProper] [NoetherianScheme S] (hx : Good X)
    (hd : ∀ i, DenseRange (ptMap (X.proj i)))
    (s : Anchor X S) (hj : OpenImm j) (hg : FiniteType g)
    (h : SplitAfter j g (s.f ⊤)) :
    ∃ i : ι, SplitAfter j g (s.f i) := by
  obtain ⟨V,a,k,below,T,b,r,hb,⟨c⟩⟩ := h
  have l := (π X).good hx
  have := l.noeth ⊤
  obtain ⟨i,D,t,f,hf,hfp,hp,ha⟩ := AffineSpreadLaw.descend l.lim
    (fp c.finite.finiteType) (SpreadProper.proper.and AffineSpreadLaw.affine)
    ⟨c.finite.proper,c.finite.affine⟩
  have hm := hp.finiteMap ha
  let J := Set.Ici i
  let u := s.cut i
  have := (Curve.lyn S).proper.finiteType.noetherian
  let p := Boxes.ofTop (constant J (open_ft hj)).arr u.line.arr ⟨_,_,_,below⟩
  let y : Anchor p.obj U := ⟨fun j => (p j).a, fun e => (p.a e).trans (Category.comp_id _)⟩
  let q := Boxes.ofTop (constant J hfp.finiteType).arr (X.line.platform i).arr ⟨_,_,_,hf⟩
  obtain ⟨j,hj'⟩ := step (hx.cut i) (fun j => hd j.val) u hj hg p.cartB y (fun j => (p j).sq)
    q.cartB (fun j => hm.base (q j).sq) c.curve c.below ⟨_,_,_,c.sq⟩ c.above hb
  exact ⟨j.val,hj'⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista
