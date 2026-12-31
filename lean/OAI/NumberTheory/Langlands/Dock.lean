module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lock
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Easel
import OAI.NumberTheory.Langlands.AG.GD.Action.Drape

/-! ## Gear filling with both projections, before stamp comparison -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD.Action
open Space

variable {k : Type} [CommRing k]
    {X Y Z Z' U : Space k} {G : GD X} {H : GD U}
    {g : Y ⟶ X} {u : Z ⟶ X} {v : Z' ⟶ X}
    {p : Y ⟶ Z} {q : Y ⟶ Z'}
    {P : G.Action g} {D : G.Action u} {D' : G.Action v}

private lemma paint_edge
    (e : P.Equivariant D (refl _) p)
    {x : U ⟶ Z} (F : H.Map D.gd x)
    {A} (b : H.arr A) (a : G.arr A)
    (ha : a = (F.arr.app b).val.1)
    (y : Y A) (hy : p.app y = x.app (H.src.app b)) (t) :
    p.app (P.act a y t) = x.app (H.tgt.app b) := by
  rw [e.act]
  exact (D.act_congr ha (hy.trans (F.src b).symm)).trans (F.tgt b)

private lemma paint_arr
    (e : P.Equivariant D (refl _) p)
    {x : U ⟶ Z} (F : H.Map D.gd x)
    {j : U ⟶ Y} (J : H.Map P.gd j) (h : j ≫ p = x)
    (hb : J.arr ≫ P.map.arr = F.arr ≫ D.map.arr) :
    J.arr ≫ e.map.arr = F.arr := by
  subst x
  exact Space.hom_ext fun _ b => Subtype.ext (Prod.ext
    (congrArg (·.app b) hb)
    ((congrArg p.app (J.src b)).trans (F.src b).symm))

lemma couple
    (e : P.Equivariant D (refl _) p)
    (e' : P.Equivariant D' (refl _) q)
    (joint : ∀ {A} {x y : Y A}, p.app x = p.app y → q.app x = q.app y → x = y)
    {x : U ⟶ Z} {x' : U ⟶ Z'} (F : H.Map D.gd x) (F' : H.Map D'.gd x')
    (arr : F.arr ≫ D.map.arr = F'.arr ≫ D'.map.arr)
    (fill : ∀ {A} (s : U A), ∃ y, p.app y = x.app s ∧ q.app y = x'.app s) :
    ∃ j, ∃ J : H.Map P.gd j, j ≫ p = x ∧ J.arr ≫ e.map.arr = F.arr ∧
      j ≫ q = x' ∧ J.arr ≫ e'.map.arr = F'.arr := by
  choose j₀ l r using @fill
  let j : U ⟶ Y := {
    app := j₀
    naturality f s := joint
      (by rw [l,x.naturality,p.naturality,l])
      (by rw [r,x'.naturality,q.naturality,r])
  }
  have over : j ≫ g = x ≫ u :=
    Space.hom_ext fun _ s => ((e.over (j₀ s)).symm.trans (congrArg u.app (l s)))
  obtain ⟨J,hJ⟩ := P.exists_over (F.trans D.map) j over fun b _ => joint
    ((paint_edge e F b _ rfl _ (l _) _).trans (l _).symm)
    ((paint_edge e' F' b _ (congrArg (·.app b) arr) _ (r _) _).trans (r _).symm)
  have hl : j ≫ p = x := Space.hom_ext @l
  have hr : j ≫ q = x' := Space.hom_ext @r
  exact ⟨_,J,hl,paint_arr e F J hl hJ,hr,paint_arr e' F' J hr (hJ.trans arr)⟩

end OAI.NumberTheory.Langlands.AG.GD.Action

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Paint
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    {i : R.I} {a : TipData R.n R.E} {h : (r.tip i).info = some a}
    {X : Space R.k} {G : GD X} {l l' : ℕ∞}
    {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'} {e : EStamp G}
    (t : r.Paint h F F' e)

include t

lemma swatch {A} (x : X A) : ∃ b b',
    (S.atlas l).map (core.proj R.p A) ((S.forget le_top).app b) = f.app x ∧
    (r.dst.atlas l').map (core.proj R.p A) ((r.dst.forget le_top).app b') = f'.app x ∧
    r.Joins 0 b b' := by
  obtain ⟨b,b',hb,hb',j⟩ := t.joins x
  obtain ⟨b,rfl⟩ := (S.atlas_core ⊤).2 b
  obtain ⟨b',rfl⟩ := (r.dst.atlas_core ⊤).2 b'
  rw [Hom.naturality] at hb hb'
  exact ⟨_,_,hb,hb',j.core⟩

variable {m s : ℕ∞} (k : S.Fits m l) (k' : r.dst.Fits m l')

lemma accents : f ≫ S.trimmings k = f' ≫ r.dst.trimmings k' :=
  Space.hom_ext fun _ x => by
    obtain ⟨b,b',p,q,j⟩ := t.swatch x
    rw [comp_app,comp_app,←p,←q,Hom.naturality,Hom.naturality,j.trimLamp k k']

lemma shade (hs : S.throttle m = s) (hs' : r.dst.throttle m = s) :
    let r₁ : uAtlas.Room (a.pre ++ ([a.x,a.y] ++ a.post)) m s :=
      S.voyageRoom i ((r.tip i).src h) hs
    let r₂ : uAtlas.Room (a.pre ++ ([a.y,a.x] ++ a.post)) m s :=
      r.dst.voyageRoom i ((r.tip i).tgt h) hs'
    ∃ z, ∃ Z : G.Map (uGear.bottleGD R.p R.k R.σ r₁ r₂) z,
      z ≫ uGear.fst .. = f ≫ S.voyage k i ((r.tip i).src h) ∧
      Z.arr ≫ (uGear.equivariant_fst R.p R.k R.σ r₁ r₂).map.arr =
        F.arr ≫ (S.voyageMap k i ((r.tip i).src h) hs).arr ∧
      z ≫ uGear.snd .. = f' ≫ r.dst.voyage k' i ((r.tip i).tgt h) ∧
      Z.arr ≫ (uGear.equivariant_snd R.p R.k R.σ r₁ r₂).map.arr =
        F'.arr ≫ (r.dst.voyageMap k' i ((r.tip i).tgt h) hs').arr := by
  intro r₁ r₂
  refine GD.Action.couple
    (uGear.equivariant_fst R.p R.k R.σ r₁ r₂) (uGear.equivariant_snd R.p R.k R.σ r₁ r₂)
    (fun p q => uGear.ext p q)
    (F.trans (S.voyageMap k i ((r.tip i).src h) hs))
    (F'.trans (r.dst.voyageMap k' i ((r.tip i).tgt h) hs'))
    (Space.hom_ext fun _ b =>
      launch_core k k' ((r.tip i).src h) ((r.tip i).tgt h) hs hs' _ _ ((t.rivets b).close i))
    fun x => ?_
  obtain ⟨b,b',p,q,j⟩ := t.swatch x
  obtain ⟨z,hz,hz'⟩ := j.gearFill k k' h
  rw [comp_app,comp_app,←p,←q,Hom.naturality,Hom.naturality,←hz,←hz']
  exact ⟨_, Hom.naturality .., Hom.naturality ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Paint
