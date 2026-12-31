module

public import OAI.NumberTheory.Langlands.AG.GD.Temple
public import OAI.NumberTheory.Langlands.AG.GD.PositiveAmpleAPI.PositiveAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Extra
import OAI.NumberTheory.Langlands.AG.GD.PolarPower
import OAI.NumberTheory.Langlands.AG.GD.Roof.Pull.PullRoofGeo
import OAI.NumberTheory.Langlands.AG.GD.Map.Cart.TransportCart
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform
import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Temple API
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [Field k] {X Y Z : Space k}
  {G : GD X} {H : GD Y} {I : GD Z}
  {f : X ⟶ Y} {g : Y ⟶ Z} {a : Map G H f} {b : Map H I g}

private lemma adj {j : X ⟶ Y} {c : Map G H j} (e : f = j) (t : a.arr = c.arr)
    (x : EPic H) :
    EPic.pull a x = EPic.pull c x := by
  subst j; cases a; cases c; cases t; rfl

private lemma match_sq {B : Space k} {r : Roof (discrete B) I} (u : r.Pull b)
    {L : ELine I} {N : ELine (discrete B)}
    (e : (N.pull r.forget).cls = (L.pull r.map).cls)
    {D : ELine H} {P : ELine (discrete u.C)}
    (d : (P.pull u.s.forget).cls = (D.pull u.s.map).cls) (n : ℤ) :
    ((P.mul ((N.pull (fromDiscrete _ u.p)).pow n)).pull u.s.forget).cls =
      ((D.mul ((L.pull b).pow n)).pull u.s.map).cls := by
  rw [← EPic.pull_cls, ← EPic.pull_cls (f := u.s.map), ELine.cls_mul, ELine.cls_mul,
    ELine.cls_pow, ELine.cls_pow, map_add,map_add,map_zsmul,map_zsmul]
  have e' := congrArg (EPic.pull u.down) e
  rw [← EPic.pull_cls, ← EPic.pull_cls (f := r.map), ← EPic.pull_comp, ← EPic.pull_comp,
    adj (a := u.down.trans _) (c := u.s.forget.trans (fromDiscrete _ u.p)) u.low.w u.low_arr,
    ← adj (a := u.s.map.trans b) (c := u.down.trans r.map) u.high.w u.high_arr,
    EPic.pull_comp, EPic.pull_comp, EPic.pull_cls, EPic.pull_cls (f := b)] at e'
  rw [e', EPic.pull_cls,d,EPic.pull_cls,EPic.pull_cls]

variable [AmpleAPI] [ChartedAPI k] [ChartedExtra k]

private lemma projective (h : (a.trans b).Temple)
    (hy : Charted Y) (hz : Charted Z) (hc : b.Cart)
    (D : ELine H) (ha : RelAmple g D.val) (hp : UniversallyClosed g) :
    a.Temple := by
  obtain ⟨L,t,N,hn,e⟩ := h
  have := t.pqp.qcSepScheme
  have := hy.fpqcSheaf
  have := hz.fpqcSheaf
  obtain ⟨u⟩ := t.r.pull b hc (relZariski g)
  obtain ⟨P,d⟩ := u.s.desc_polar D
  have hP : RelAmple u.p P.val := by
    apply u.relAmple t.zar
    exact (ha.base u.high).of_iso ((EQC.forget _).mapIso d.some.symm)
  obtain ⟨n,ha'⟩ := (hP.eventually_ample hn).exists
  have pq := u.perfectQP t.zar t.pqp hy hz ha'
  have prop : UniversallyClosed (toPt u.C) := (u.uc t.zar hp).comp t.proper
  have zar : ZarSurj u.s.src := by
    intro A x
    refine (t.zar (u.p.app x)).mono ?_
    rintro _ φ ⟨y,e⟩
    obtain ⟨w,-,h⟩ := u.low.exists_app y _ (e.trans (u.p.naturality ..).symm)
    exact ⟨w,h⟩
  obtain ⟨via,m,β,-⟩ := hc.cone u.high u.high_arr u.cart t.agrees.some.symm
  let w : Refuge a := ⟨_,pq,prop,_,zar,via,m,⟨β.symm⟩⟩
  refine ⟨D.mul ((L.pull b).pow n),w,P.mul ((N.pull (fromDiscrete _ u.p)).pow n),ha',?_⟩
  exact (ELine.cls_eq_iff ..).mp (match_sq u ((ELine.cls_eq_iff ..).mpr e)
    ((ELine.cls_eq_iff ..).mpr d) n)

lemma templeAPI [PositiveAmpleAPI] : TempleAPI k where
  pre h a := by
    obtain ⟨L,t,ht⟩ := h
    exact ⟨L,⟨_,t.pqp,t.proper,t.r,t.zar,_,a.trans t.map,⟨t.agrees.some.pre a⟩⟩,ht⟩
  of_transform h e := by
    obtain ⟨L,t,ht⟩ := h
    exact ⟨L,⟨_,t.pqp,t.proper,t.r,t.zar,_,t.map,⟨t.agrees.some.trans e⟩⟩,ht⟩
  projective := projective
  positive h _ hp := by
    obtain ⟨L,t,ht⟩ := h
    exact ⟨t,ht.positive hp⟩
  post h b L hp := by
    obtain ⟨_,t,ht⟩ := h
    exact ⟨L,⟨_,t.pqp,t.proper,⟨_,_,_,t.r.cover,t.r.map.trans b⟩,
      t.zar,_,t.map,⟨t.agrees.some.post b⟩⟩,ht.positive hp⟩

end OAI.NumberTheory.Langlands.AG.GD
