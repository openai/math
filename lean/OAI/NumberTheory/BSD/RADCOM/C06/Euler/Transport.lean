module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Transport of products and Gram through a monoidal functor

Iso invariance of product rank polynomials, Gram for valid tests.
Also non-strict tensor push of products up to iso (with
formula on split widths), and compatibility of Gram and push by
length-preserving exact monoidal maps, given valid tests corresponding
under push.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Eul

set_option maxHeartbeats 60000

variable {T : Tower} {C D : Sheet} [C.Tensor] [D.Tensor]
  {F G : Pen T C} {F' G' : Pen T C}

namespace Pen

namespace Joint

variable {H : Pen T C} {K : Pen T D}
  (L : C.Map D) [L.Sym] [L.Total]
  (j : H.Joint F G) (k : K.Joint (F.push L) (G.push L))
include j k

theorem isoBox_push [T.BasicLaws] :
    (H.push L).IsoBox K (fun u v => L.split (F.obj u) (G.obj v)) F.dom G.dom := by
  refine ⟨.of_mul ?_ ?_, fun _ _ => L.iso_splitT ..⟩
  · intro u v hu hv
    rw [push_obj, j.obj hu hv, k.obj hu hv]
    exact L.split_on ..
  · intro u u' v v' s t hu hu' hv hv' hs ht
    rw [push_map, j.map hu hu' hv hv' hs ht, k.map hu hu' hv hv' hs ht]
    exact L.split_nat_onT (F.map_on ..) (G.map_on ..)

theorem isoOn_push [T.BasicLaws] (hh : (H.push L).Act) (hk : K.Act)
    (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom) :
    ∃ a, (H.push L).IsoOn K a (boxDom F.dom G.dom) ∧
      ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → a (u+v) = L.split (F.obj u) (G.obj v) :=
  ⟨_, (j.isoBox_push L k).uncurryBox hf hg j.disjoint hh hk
    (Set.subset_inter j.subset k.subset),
    fun _ _ hu hv => uncurryBox_add hf hg j.disjoint _ hu hv⟩

theorem iso_push [T.Laws] [Laws] (hh : (H.push L).Lex) (hk : K.Lex)
    (hf : Board F.supp F.dom) (hg : Board G.supp G.dom) :
    ∃ a, (H.push L).Iso K a ∧
      ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → a (u+v) = L.split (F.obj u) (G.obj v) :=
  ⟨_, (j.isoBox_push L k).extend hf.toWidths hg.toWidths j.disjoint hh hk
    (Set.subset_inter j.subset k.subset) (k.board hf hg).cofinal⟩

end Joint

end Pen

open Pen

variable [T.Laws] [Laws] [C.Linear KB] [D.Linear KB] [C.Compatible KB] [D.Compatible KB]
  [C.Reg] [D.Reg] [C.Length] [D.Length] [C.Biexact] [D.Biexact]

namespace Pen

lemma iso_prod_ep_rank (hf : F.Fine) (hf' : F'.Fine) (hg : G.Fine) (hg' : G'.Fine)
    (hd : Disjoint F.supp G.supp) (hs : F.supp = F'.supp) (ht : G.supp = G'.supp)
    {a b} (ha : F.Iso F' a) (hb : G.Iso G' b) :
    (F.prod G).ep Ob.rk = (F'.prod G').ep Ob.rk := by
  have hd' : Disjoint F'.supp G'.supp := by rw [← hs, ← ht]; exact hd
  have hr := hf.ready hg hd
  have hr' := hf'.ready hg' hd'
  exact (hf.prod hg hd).sound_true.iso_ep additiveOn_rank
    (hf'.prod hg' hd').sound_true (by rw [prod_supp, prod_supp, hs, ht])
    (Iso.prodMap ha hb hr hr' hs ht).1

lemma prod_ep_rank_pushT (L : C.Map D) [L.Total] [L.Linear KB] [L.PP] [L.LengthPreserving]
    [L.Sym] (hf : F.Fine) (hg : G.Fine) (hd : Disjoint F.supp G.supp) :
    ((F.push L).prod (G.push L)).ep Ob.rk = (F.prod G).ep Ob.rk := by
  have hh := (hf.prod hg hd).pushT L
  have hk := (hf.pushT L).prod (hg.pushT L) hd
  obtain ⟨_, ha, -⟩ := (hf.product hg hd).iso_push L
    ((hf.pushT L).product (hg.pushT L) hd).toJoint hh.lex hk.lex hf.board hg.board
  exact (hh.sound_true.iso_ep additiveOn_rank hk.sound_true rfl ha).symm.trans
    (ep_rank_pushT L _)

end Pen

namespace Tests.Valid

variable {Y : Tests T C} (hy : Y.Valid)
include hy

lemma iso_gram_rank (hf : F.Fine) (hf' : F'.Fine) (hs : F.supp = F'.supp)
    {a} (ha : F.Iso F' a) (W) :
    F.gram Y Ob.rk W = F'.gram Y Ob.rk W := by
  unfold Pen.gram
  rw [← hs]
  apply gram_congr
  intro S hS
  exact iso_prod_ep_rank hf hf' (hy.fine hS.batch) (hy.fine hS.batch) (hy.disjoint hS)
    hs rfl ha (Iso.refl _)

variable (L : C.Map D) [L.Total] [L.Linear KB] [L.PP] [L.LengthPreserving] [L.Sym]

lemma gram_rank_pushT (hf : F.Fine) (W) :
    (F.push L).gram (Y.push L) Ob.rk W = F.gram Y Ob.rk W :=
  gram_congr (fun _ hS => prod_ep_rank_pushT L hf (hy.fine hS.batch) (hy.disjoint hS)) W

lemma gram_rank_pushT_iso {Z : Tests T D} (hz : Z.Valid)
    (h : ∀ S, Batch S → ∃ a, ((Y S).push L).Iso (Z S) a) (hf : F.Fine) (W) :
    (F.push L).gram Z Ob.rk W = F.gram Y Ob.rk W := by
  rw [← hy.gram_rank_pushT L hf]
  symm
  apply gram_congr
  intro S hS
  obtain ⟨_, ha⟩ := h S hS.batch
  exact iso_prod_ep_rank (hf.pushT L) (hf.pushT L) ((hy.fine hS.batch).pushT L)
    (hz.fine hS.batch) (hy.disjoint hS) rfl
    ((hy.supp hS.batch).trans (hz.supp hS.batch).symm) (Iso.refl _) ha
end Tests.Valid

end OAI.NumberTheory.BSD.RADCOM
