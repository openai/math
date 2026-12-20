module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

/-!
# Interchange and associativity of exterior products

* `Joint.middle`: middle-four comparison.
* `Joint.assoc`: comparison of triple joints (strict on the triple grid).
* `Product.assoc_dom` and `.assoc_overlap`: domain computations.
* `Product.triple`: strict triple product compatible with prescribed
  binary products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr
variable {T : Tower} {C : Sheet} [C.Tensor]
variable {F G I FG GI H K : Pen T C}

/-! ## Triple comparison -/

theorem Joint.widths (j : H.Joint F G) {D E}
    (hf : Widths F.supp D) (hg : Widths G.supp E) :
    Widths H.supp (boxDom D E) := by
  rw [j.supp]; exact hf.boxDom hg

theorem Widths.diffWidth {S D} (h : Widths S D) {u v : HMat ℕ}
    (hu : u ∈ D) (hv : v ∈ D) : (v-u).Width S :=
  (h.width hv).sub (h.width hu)

namespace Joint

variable (l : H.Joint FG I) (fg : FG.Joint F G)
  (r : K.Joint F GI) (gi : GI.Joint G I)
include l fg r gi

theorem assoc_supp : H.supp = K.supp := by
  rw [l.supp, fg.supp, r.supp, gi.supp, Finset.union_assoc]

theorem assoc_inter :
    boxDom (boxDom F.dom G.dom) I.dom ⊆ H.dom ∩ K.dom := by
  apply Set.subset_inter
  · exact (boxDom_mono fg.subset Set.Subset.rfl).trans l.subset
  · rw [boxDom_assoc]
    exact (boxDom_mono Set.Subset.rfl gi.subset).trans r.subset

theorem assoc_eqOn [T.BasicLaws]
    (hh : H.Act) (hk : K.Act)
    (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom) (hi : Widths I.supp I.dom) :
    H.EqOn K (boxDom (boxDom F.dom G.dom) I.dom) where
  obj := by
    rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩
    rw [l.obj (fg.mem hu hv) hw, fg.obj hu hv, add_assoc, r.obj hu (gi.mem hv hw),
      gi.obj hv hw, mul_assoc]
  map := by
    intro x x' p hx hx' hp
    have d := l.assoc_inter fg r gi hx
    have d' := l.assoc_inter fg r gi hx'
    obtain ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩ := hx
    obtain ⟨_,⟨u',hu',v',hv',rfl⟩,w',hw',rfl⟩ := hx'
    refine ((sections_split (hf.diffWidth hu hu') (hg.diffWidth hv hv') fg.disjoint).mul
      (sections_all ..)
      ((fg.widths hf hg).diffWidth (mem_boxDom hu hv) (mem_boxDom hu' hv'))
      (hi.diffWidth hw hw') l.disjoint).map_eq hh hk d d' ?_ hp
    rintro _ ⟨_,⟨s,hs,t,ht,rfl⟩,z,hz,rfl⟩
    rw [l.map (fg.mem hu hv) (fg.mem hu' hv') hw hw' (split_mul_mem hs ht) hz,
      fg.map hu hu' hv hv' hs ht, add_assoc, add_assoc, mul_assoc s,
      r.map hu hu' (gi.mem hv hw) (gi.mem hv' hw') hs (split_mul_mem ht hz),
      gi.map hv hv' hw hw' ht hz, mul_assoc]

theorem assoc [T.Laws] [Laws]
    (hh : H.Lex) (hk : K.Lex)
    (hf : Board F.supp F.dom) (hg : Board G.supp G.dom) (hi : Board I.supp I.dom) :
    ∃ a, H.Iso K a ∧ Set.EqOn a H.id (boxDom (boxDom F.dom G.dom) I.dom) :=
  ⟨_, (l.assoc_eqOn fg r gi hh.toAct hk.toAct hf.toWidths hg.toWidths hi.toWidths).extend
    hh hk (l.assoc_inter fg r gi)
    (by rw [boxDom_assoc]; exact (r.board hf (gi.board hg hi)).cofinal)⟩

end Joint

/-! ## Domains -/

namespace Product

theorem boxDom_iff_splitAt (p : H.Product F G)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom)
    {w} (hw : w ∈ H.dom) :
    w ∈ boxDom F.dom G.dom ↔ SplitAt F.supp w :=
  hf.boxDom_iff_splitAt hg p.disjoint (p.dom ▸ hw)

/-- Replace a product factor's domain by its grid when computing a hull. -/
theorem hull_left (p : H.Product F G) (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom)
    (E S) : hull S (boxDom H.dom E) = hull S (boxDom (boxDom F.dom G.dom) E) := by
  rw [p.dom, hull_boxDom_hull_left (hf.boxDom hg)]

theorem hull_right (p : H.Product F G) (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom)
    (E S) : hull S (boxDom E H.dom) = hull S (boxDom E (boxDom F.dom G.dom)) := by
  rw [p.dom, hull_boxDom_hull_right (hf.boxDom hg)]

theorem assoc_dom (l : H.Product FG I) (fg : FG.Product F G)
    (r : K.Product F GI) (gi : GI.Product G I)
    (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom) (hi : Widths I.supp I.dom) :
    H.dom = K.dom := by
  rw [l.dom, r.dom, fg.hull_left hf hg, gi.hull_right hg hi, boxDom_assoc,
    fg.supp, gi.supp, Finset.union_assoc]

theorem assoc_overlap (fg : FG.Product F G) (gi : GI.Product G I)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom) (hi : Domain I.supp I.dom)
    (hd : Disjoint FG.supp I.supp) :
    boxDom FG.dom I.dom ∩ boxDom F.dom GI.dom = boxDom (boxDom F.dom G.dom) I.dom := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨u,hu,v,hv,rfl⟩,h⟩
    refine mem_boxDom ((fg.boxDom_iff_splitAt hf hg hu).mpr ?_) hv
    rw [← onSet_add_left ((fg.domain hf hg).width hu).on (hi.width hv).on hd]
    refine (hf.toWidths.splitAt (gi.domain hg hi).toWidths ?_ h).onSet _
    rw [gi.supp, Finset.disjoint_union_right]
    exact ⟨fg.disjoint, hd.mono_left fg.supp_left⟩
  · refine Set.subset_inter (boxDom_mono fg.subset Set.Subset.rfl) ?_
    rw [boxDom_assoc]; exact boxDom_mono Set.Subset.rfl gi.subset

end Product

/-! ## Strictification -/

variable {D E : Set (HMat ℕ)} {a : HMat ℕ → C.Arr}

omit [C.Tensor] in
theorem IsoOn.eqOn_relabel (i : H.IsoOn K a D) : (H.relabel a).EqOn K D where
  obj hu := i.tgt hu
  map hu hv hs := (i.map_eq hu hv hs).symm

theorem Product.of_eqOn [T.BasicLaws] (p : K.Product F G) (hs : H.supp = K.supp)
    (hd : H.dom = K.dom) (e : H.EqOn K (boxDom F.dom G.dom)) :
    H.Product F G :=
  ⟨p.toJoint.of_eqOn hs (hd.symm ▸ p.subset) e, hd.trans p.dom⟩

omit [C.Tensor] in
/-- Transport H to coincide strictly with K on E, preserving H on D. -/
theorem IsoOn.splice (i : H.IsoOn K a E) (he : Set.EqOn a H.id (D ∩ E)) :
    ∃ L b, (L : Pen T C).supp = H.supp ∧ L.dom = H.dom ∧
      L.IsoOn H b L.dom ∧ L.EqOn H D ∧ L.EqOn K E := by
  classical
  let c u := if u ∈ E then a u else H.id u
  have hi (u) : (c u).src = H.obj u ∧ (c u).Iso := by
    unfold c
    split
    · rename_i hu; exact ⟨i.src hu, i.isIso hu⟩
    · exact ⟨rfl, Ob.iso_id _⟩
  refine ⟨H.relabel c, _, rfl, rfl,
    (H.isoOn_relabel (fun u _ => (hi u).1) (fun u _ => (hi u).2)).symm, ?_, ?_⟩
  · refine ((IsoOn.refl H D).congr ?_).eqOn_relabel
    intro u hu
    unfold c
    split
    · rename_i h; exact (he ⟨hu,h⟩).symm
    · rfl
  · exact (i.congr fun _ hu => (ite_eq_left hu).symm).eqOn_relabel

namespace Product

variable [T.Laws] [Laws]

theorem assoc_iso (l : H.Product FG I) (fg : FG.Product F G)
    (r : K.Product F GI) (gi : GI.Product G I)
    (hh : H.Lex) (hk : K.Lex)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom) (hi : Domain I.supp I.dom) :
    ∃ a, H.IsoOn K a H.dom ∧ Set.EqOn a H.id
      (boxDom FG.dom I.dom ∩ boxDom F.dom GI.dom) := by
  by_cases n : H.dom.Nonempty
  · obtain ⟨nfg,ni⟩ := l.nonempty_iff.mp n
    obtain ⟨nf,ng⟩ := fg.nonempty_iff.mp nfg
    obtain ⟨a,ha,e⟩ := l.assoc fg.toJoint r.toJoint gi.toJoint hh hk
      (hf.board nf) (hg.board ng) (hi.board ni)
    rw [fg.assoc_overlap gi hf hg hi l.disjoint]
    exact ⟨a,ha.left (l.assoc_dom fg r gi hf.toWidths hg.toWidths hi.toWidths).le,e⟩
  · exact ⟨H.id, .of_vacuous n, fun _ _ => rfl⟩

/-- A simultaneous strict triple product, isomorphic to H. -/
theorem assoc_strict (l : H.Product FG I) (fg : FG.Product F G)
    (r : K.Product F GI) (gi : GI.Product G I)
    (hh : H.Lex) (hk : K.Lex)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom) (hi : Domain I.supp I.dom) :
    ∃ L b, (L : Pen T C).Product FG I ∧ L.Product F GI ∧ L.IsoOn H b L.dom := by
  obtain ⟨a,ha,e⟩ := l.assoc_iso fg r gi hh hk hf hg hi
  have s := l.assoc_supp fg.toJoint r.toJoint gi.toJoint
  have d := l.assoc_dom fg r gi hf.toWidths hg.toWidths hi.toWidths
  obtain ⟨L,b,s',d',i,el,er⟩ := (ha.mono (r.subset.trans d.ge)).splice e
  exact ⟨L,b,l.of_eqOn s' d' el,r.of_eqOn (s'.trans s) (d'.trans d) er,i⟩

variable [C.Reg] [C.Linear KB] [C.Compatible KB]

theorem triple (fg : FG.Product F G) (gi : GI.Product G I)
    (l : FG.Ready I) (r : F.Ready GI) (hfg : FG.Ex) (hg : Domain G.supp G.dom) (hi : I.Ex) :
    ∃ L : Pen T C, L.Product FG I ∧ L.Product F GI ∧ L.Ex ∧ L.Linear := by
  obtain ⟨L,b,pl,pr,iso⟩ := l.product.assoc_strict fg r.product gi l.lex r.lex
    r.left.toDomain hg hi.toDomain
  exact ⟨L, pl, pr, iso.ex_congr (l.ex hfg hi) pl.supp pl.dom,
    iso.linear l.linear pl.dom.le⟩

end Product

/-! ## Middle four -/

/-- Iso on D given relationally. Single-valuedness follows by
naturality for section 1. -/
structure IsoRel (F G : Pen T C) (R : HMat ℕ → C.Arr → Prop) (D : Set (HMat ℕ)) :
    Prop where
  total {u} : u ∈ D → ∃ a, R u a
  on {u a} : R u a → a :ₒ F.obj u ⟶ G.obj u
  iso {u a} : R u a → a.Iso
  natural {u v a b s} : R u a → R v b → s ∈ T.H (v-u) →
    G.map u v s ⊚ a = b ⊚ F.map u v s

omit [C.Tensor] in
theorem IsoRel.unique [T.BasicLaws] {R} (r : F.IsoRel G R D)
    (hf : F.Act) (hg : G.Act)
    {u : HMat ℕ} (hu : u ∈ F.dom ∩ G.dom)
    {a b : C.Arr} (ha : R u a) (hb : R u b) : a = b := by
  have h := r.natural ha hb (T.one_at u)
  rwa [hg.map_one hu.2, hf.map_one hu.1,
    id_comp (r.on ha).tgt, comp_id (r.on hb).src] at h

omit [C.Tensor] in
theorem IsoRel.extend [T.Laws] [Laws] {R} (r : F.IsoRel G R D)
    (hf : F.Lex) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    ∃ a, F.Iso G a ∧ ∀ ⦃u b⦄, u ∈ D → R u b → a u = b := by
  let : Nonempty C.Arr := ⟨F.id 0⟩
  let c u := Classical.epsilon (R u)
  have hr {u} (hu : u ∈ D) : R u (c u) := Classical.epsilon_spec (r.total hu)
  have i : F.IsoOn G c D :=
    ⟨⟨fun h => r.on (hr h), fun hu hv => r.natural (hr hu) (hr hv)⟩,
      fun h => r.iso (hr h)⟩
  obtain ⟨hi,e⟩ := i.extend hf hg hd hc
  exact ⟨_, hi, fun _ _ hu h => (e hu).trans (r.unique hf.toAct hg.toAct (hd hu) (hr hu) h)⟩

variable {J IJ FI GJ : Pen T C}

theorem boxDom_middle (D E U V) :
    boxDom (boxDom D E) (boxDom U V) = boxDom (boxDom D U) (boxDom E V) := by
  rw [boxDom_assoc, ← boxDom_assoc E, boxDom_comm E U, boxDom_assoc U, boxDom_assoc]

/-- Interchange arrow on the four-fold split grid. -/
def middleRel (F G I J : Pen T C) (x : HMat ℕ) (f : C.Arr) : Prop :=
  ∃ u ∈ F.dom, ∃ v ∈ G.dom, ∃ w ∈ I.dom, ∃ z ∈ J.dom,
    x = u+v+(w+z) ∧ f = (F.obj u).interchange (G.obj v) (I.obj w) (J.obj z)

namespace Joint
variable (l : H.Joint FG IJ) (fg : FG.Joint F G) (ij : IJ.Joint I J)
  (r : K.Joint FI GJ) (fi : FI.Joint F I) (gj : GJ.Joint G J)
include l fg ij r fi gj

theorem middle_supp : H.supp = K.supp := by
  rw [l.supp, fg.supp, ij.supp, r.supp, fi.supp, gj.supp]
  ac_rfl

theorem middle_inter :
    boxDom (boxDom F.dom G.dom) (boxDom I.dom J.dom) ⊆ H.dom ∩ K.dom := by
  refine Set.subset_inter ((boxDom_mono fg.subset ij.subset).trans l.subset) ?_
  rw [boxDom_middle]
  exact (boxDom_mono fi.subset gj.subset).trans r.subset

theorem middle_isoRel [T.BasicLaws]
    (hh : H.Act) (hk : K.Act)
    (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom)
    (hi : Widths I.supp I.dom) (hj : Widths J.supp J.dom) :
    H.IsoRel K (middleRel F G I J) (boxDom (boxDom F.dom G.dom) (boxDom I.dom J.dom)) where
  total := by
    rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,_,⟨w,hw,z,hz,rfl⟩,rfl⟩
    exact ⟨_,u,hu,v,hv,w,hw,z,hz,rfl,rfl⟩
  iso := by
    rintro _ _ ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩
    exact Ob.iso_interchange ..
  on := by
    rintro _ _ ⟨u,hu,v,hv,w,hw,z,hz,rfl,rfl⟩
    rw [l.obj (fg.mem hu hv) (ij.mem hw hz), add_add_add_comm u v w,
      r.obj (fi.mem hu hw) (gj.mem hv hz), fg.obj hu hv, ij.obj hw hz,
      fi.obj hu hw, gj.obj hv hz]
    exact Ob.interchange_on ..
  natural := by
    rintro _ _ _ _ _ ⟨u,hu,v,hv,w,hw,z,hz,rfl,rfl⟩ ⟨u',hu',v',hv',w',hw',z',hz',rfl,rfl⟩ hp
    refine ((sections_split (hf.diffWidth hu hu') (hg.diffWidth hv hv') fg.disjoint).mul
      (sections_split (hi.diffWidth hw hw') (hj.diffWidth hz hz') ij.disjoint)
      ((fg.widths hf hg).diffWidth (mem_boxDom hu hv) (mem_boxDom hu' hv'))
      ((ij.widths hi hj).diffWidth (mem_boxDom hw hz) (mem_boxDom hw' hz'))
      l.disjoint).natural hh hk
      (l.middle_inter fg ij r fi gj (mem_boxDom (mem_boxDom hu hv) (mem_boxDom hw hz)))
      (l.middle_inter fg ij r fi gj (mem_boxDom (mem_boxDom hu' hv') (mem_boxDom hw' hz')))
      ?_ hp
    rintro _ ⟨_,⟨s,hs,t,ht,rfl⟩,_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    rw [l.map (fg.mem hu hv) (fg.mem hu' hv') (ij.mem hw hz) (ij.mem hw' hz')
        (split_mul_mem hs ht) (split_mul_mem ha hb),
      fg.map hu hu' hv hv' hs ht, ij.map hw hw' hz hz' ha hb,
      add_add_add_comm u v w, add_add_add_comm u' v' w', mul_mul_mul_comm s t a,
      r.map (fi.mem hu hw) (fi.mem hu' hw') (gj.mem hv hz) (gj.mem hv' hz')
        (split_mul_mem hs ha) (split_mul_mem ht hb),
      fi.map hu hu' hw hw' hs ha, gj.map hv hv' hz hz' ht hb]
    exact (Ob.interchange_nat_on (F.map_on ..) (G.map_on ..) (I.map_on ..) (J.map_on ..)).symm

theorem middle [T.Laws] [Laws]
    (hh : H.Lex) (hk : K.Lex)
    (hf : Board F.supp F.dom) (hg : Board G.supp G.dom)
    (hi : Board I.supp I.dom) (hj : Board J.supp J.dom) :
    ∃ a, H.Iso K a ∧ ∀ ⦃u v w z⦄, u ∈ F.dom → v ∈ G.dom → w ∈ I.dom → z ∈ J.dom →
      a (u+v+(w+z)) = (F.obj u).interchange (G.obj v) (I.obj w) (J.obj z) := by
  obtain ⟨a,h,e⟩ := (l.middle_isoRel fg ij r fi gj hh.toAct hk.toAct
    hf.toWidths hg.toWidths hi.toWidths hj.toWidths).extend hh hk
    (l.middle_inter fg ij r fi gj) (by
      rw [boxDom_middle]
      exact (r.board (fi.board hf hi) (gj.board hg hj)).cofinal)
  exact ⟨a,h,fun _ _ _ _ hu hv hw hz =>
    e (mem_boxDom (mem_boxDom hu hv) (mem_boxDom hw hz)) ⟨_,hu,_,hv,_,hw,_,hz,rfl,rfl⟩⟩

end Joint

theorem Product.middle_dom (l : H.Product FG IJ) (fg : FG.Product F G) (ij : IJ.Product I J)
    (r : K.Product FI GJ) (fi : FI.Product F I) (gj : GJ.Product G J)
    (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom)
    (hi : Widths I.supp I.dom) (hj : Widths J.supp J.dom) :
    H.dom = K.dom := by
  rw [l.dom, r.dom, ← l.supp, ← r.supp,
    l.middle_supp fg.toJoint ij.toJoint r.toJoint fi.toJoint gj.toJoint,
    fg.hull_left hf hg, ij.hull_right hi hj, fi.hull_left hf hi,
    gj.hull_right hg hj, boxDom_middle]

end OAI.NumberTheory.BSD.RADCOM.Pen
