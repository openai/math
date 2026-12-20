module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedRank
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet}

def Projected (F : Pen T C) (X : HMat ℕ → C.Cut) : Prop :=
  ∃ (G : Pen T C) (Y : HMat ℕ → C.Cut) (a : HMat ℕ → C.Arr),
    G.Ex ∧ G.supp = F.supp ∧ G.dom = F.dom ∧ G.LexCut Y ∧ G.HomOn F a F.dom ∧
      ∀ u ∈ F.dom, (a u).map (Y u) = X u

variable {F G : Pen T C} {X Y : HMat ℕ → C.Cut}

lemma LexCut.projected_map {a} (hx : G.LexCut X) (hg : G.Ex)
    (hs : G.supp = F.supp) (hd : G.dom = F.dom) (ha : G.HomOn F a F.dom) :
    F.Projected (fun u => (a u).map (X u)) :=
  ⟨G, X, a, hg, hs, hd, hx, ha, fun _ _ => rfl⟩

lemma LexCut.biprod (hx : F.LexCut X) (hy : G.LexCut Y) :
    (F.plus G).LexCut (fun u => (F.obj u).box (G.obj u) (X u) (Y u)) := by
  simp only [Ob.box_eq]
  exact (hx.comap Set.inter_subset_left (F.homOn_fst G _)).inf
    (hy.comap Set.inter_subset_right (F.homOn_snd G _))

namespace Projected

lemma congr (hx : F.Projected X) (h : F.dom.EqOn X Y) : F.Projected Y := by
  obtain ⟨G,Z,a,hg,s,d,hz,ha,hx⟩ := hx
  exact ⟨G,Z,a,hg,s,d,hz,ha,fun _ hu => (hx _ hu).trans (h hu)⟩

lemma sup (hx : F.Projected X) (hy : F.Projected Y) : F.Projected (X ⊔ Y) := by
  obtain ⟨G,U,a,hg,sg,dg,hu,ha,hx⟩ := hx
  obtain ⟨H,V,b,hh,sh,dh,hv,hb,hy⟩ := hy
  have h : G.dom ∩ H.dom = G.dom := by rw [dg, dh, Set.inter_self]
  have ex := hg.plus hh (sg.trans sh.symm) (by rw [h]; exact hg.toDomain)
  refine ((hu.biprod hv).projected_map ex sg (h.trans dg) (ha.copair hb)).congr ?_
  intro v hv
  dsimp only [Pi.sup_apply]
  rw [Arr.map_copair_box (ha.src hv) (hb.src hv) ((ha.tgt hv).trans (hb.tgt hv).symm),
    hx v hv, hy v hv]

lemma stable (hx : F.Projected X) : F.Stable X := by
  obtain ⟨_,_,_,_,_,d,hy,ha,h⟩ := hx
  exact (hy.map d.ge ha).congr h

variable [T.Laws] [Steps] [C.Length] [C.Reg]

lemma lex [C.Ranked] (hx : F.Projected X) (hf : F.Ex) (hd : F.dom = all F.supp) :
    F.LexCut X := by
  obtain ⟨G,Y,a,hg,s,d,hy,ha,hx⟩ := hx
  have hk := hy.inf ((ha.mono d.le).lexCut_ker hf.toLex.toSeparated d.le)
  refine (hy.map_of_inf_ker ha hg.toLex hf.toLex d.ge ?_).congr hx
  rw [← d]
  exact hk.flatCut_all hg G.isLocal_loc (by rwa [s, d])

lemma len_eq {m u : Finset ℕ} {t A B} (hx : F.Projected X) (hf : F.MixedEx m u t)
    (hA : A ∈ F.dom) (hB : B ∈ F.dom) (e : A.onSet m = B.onSet m) :
    len (X A) = len (X B) := by
  obtain ⟨G,Y,a,hg,s,d,hy,ha,hx⟩ := hx
  have hk := hy.inf ((ha.mono d.le).lexCut_ker hf.toLex.toSeparated d.le)
  have hm : G.MixedEx m u t := ⟨hg, s.trans hf.supp, d.trans hf.dom⟩
  have rank {Z} (hz : G.LexCut Z) : len (Z A) = len (Z B) :=
    hm.cut_eq G.isLocal_loc hz (d.ge hA) (d.ge hB) e
  have form {w} (hw : w ∈ F.dom) :
      len (X w) = len (Y w) - len (Y w ⊓ (a w).ker) := by
    rw [← hx w hw, eq_sub_iff_add_eq]
    apply Arr.len_map_add
    rw [ha.src hw]
    exact hy.le (d.ge hw)
  rw [form hA, form hB]
  exact congrArg₂ _ (rank hy) (rank hk)

end Projected
end OAI.NumberTheory.BSD.RADCOM.Pen
