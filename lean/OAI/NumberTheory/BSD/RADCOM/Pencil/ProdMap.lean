module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound

/-!
# Maps between exterior products

* `Board S D` packages widths cofinal in S.
* `H.jointMap K F G F' G' a b`: product of transformations.
  `Joint.prodHom` / `.prodIso` require factors `F.Located F'`
  (common domain is board for target support).
  `Product.prodHom` / `.prodIso` take only domains and equal supports.
* `Hom.prodMap`, `Iso.prodMap` on the canonical products if Ready.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr
variable {T : Tower} {C : Sheet} {F G F' G' H K : Pen T C} {a b : HMat ℕ → C.Arr}
variable {S U : Finset ℕ} {D E : Set (HMat ℕ)}

/-! ## Width packaging -/

structure Board (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop extends Widths S D where
  cofinal : Cofinal S D

theorem Domain.board (h : Domain S D) (n : D.Nonempty) : Board S D :=
  ⟨h.toWidths, h.cofinal n⟩

theorem Grid.board (h : Grid S D) (n : D.Nonempty) : Board S D :=
  ⟨h.toWidths, h.cofinal n⟩

theorem Fine.board [C.Linear KB] (hf : F.Fine) : Board F.supp F.dom :=
  hf.domain.board hf.nonempty

namespace Board

theorem nonempty (h : Board S D) : D.Nonempty := h.cofinal.nonempty

theorem boxDom (h : Board S D) (h' : Board U E) (hd : Disjoint S U) :
    Board (S ∪ U) (Pen.boxDom D E) :=
  ⟨h.toWidths.boxDom h'.toWidths, h.cofinal.boxDom h'.cofinal hd⟩

theorem inter (h : Board S D) (h' : Domain S E) (n : E.Nonempty) :
    Board S (D ∩ E) :=
  ⟨h.toWidths.of_subset Set.inter_subset_left, h.cofinal.inter_domain h' n⟩

theorem mono (h : Board S D) (h' : Widths S E) (sub : D ⊆ E) : Board S E :=
  ⟨h', h.cofinal.mono sub⟩

end Board

abbrev Located (F F' : Pen T C) : Prop := Board F'.supp (F.dom ∩ F'.dom)

theorem Board.located (h : Board F.supp F.dom) (h' : Domain F'.supp F'.dom)
    (n : F'.dom.Nonempty) (hs : F.supp = F'.supp) : F.Located F' :=
  Board.inter (hs ▸ h) h' n

theorem Domain.located (h : Domain F.supp F.dom) (h' : Domain F'.supp F'.dom)
    (n : F.dom.Nonempty) (n' : F'.dom.Nonempty) (hs : F.supp = F'.supp) :
    F.Located F' :=
  (h.board n).located h' n' hs

theorem Fine.located [C.Linear KB] (h : F.Fine) (h' : F'.Fine)
    (hs : F.supp = F'.supp) : F.Located F' :=
  h.board.located h'.domain h'.nonempty hs

theorem Located.of_subset (h' : Board F'.supp F'.dom) (hd : F'.dom ⊆ F.dom) :
    F.Located F' := by
  rwa [Located, Set.inter_eq_right.mpr hd]

variable [C.Tensor]

namespace Joint

theorem board (j : H.Joint F G) (hf : Board F.supp D) (hg : Board G.supp E) :
    Board H.supp (boxDom D E) := by
  rw [j.supp]; exact hf.boxDom hg j.disjoint

theorem inter (j : H.Joint F G) (k : K.Joint F' G') :
    boxDom (F.dom ∩ F'.dom) (G.dom ∩ G'.dom) ⊆ H.dom ∩ K.dom := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact ⟨j.mem hu.1 hv.1, k.mem hu.2 hv.2⟩

theorem located (j : H.Joint F G) (k : K.Joint F' G')
    (hk : Widths K.supp K.dom) (hf : F.Located F') (hg : G.Located G') :
    H.Located K :=
  (k.board hf hg).mono (hk.of_subset Set.inter_subset_right) (j.inter k)

end Joint

/-! ## Products of maps -/

def jointMap (H K F G F' G' : Pen T C) (a b : HMat ℕ → C.Arr) : HMat ℕ → C.Arr :=
  H.extendBox K (fun u v => a u * b v) (F.dom ∩ F'.dom) (G.dom ∩ G'.dom)

namespace Joint

theorem mulHomBox [T.BasicLaws] (j : H.Joint F G) (k : K.Joint F' G')
    (ha : F.Hom F' a) (hb : G.Hom G' b) :
    H.HomBox K (fun u v => a u * b v) (F.dom ∩ F'.dom) (G.dom ∩ G'.dom) := by
  apply HomBox.of_mul
  · intro _ _ hu hv
    rw [j.obj hu.1 hv.1, k.obj hu.2 hv.2]
    exact (ha.on hu).mul (hb.on hv)
  · intro _ _ _ _ _ _ hu hu' hv hv' hs ht
    have := ha.on hu; have := ha.on hu'; have := hb.on hv; have := hb.on hv'
    rwₒ [j.map hu.1 hu'.1 hv.1 hv'.1 hs ht, k.map hu.2 hu'.2 hv.2 hv'.2 hs ht,
      ← comp_mul_comp, ha.natural hu hu' hs, hb.natural hv hv' ht, comp_mul_comp]

theorem mulIsoBox [T.BasicLaws] (j : H.Joint F G) (k : K.Joint F' G')
    (ha : F.Iso F' a) (hb : G.Iso G' b) :
    H.IsoBox K (fun u v => a u * b v) (F.dom ∩ F'.dom) (G.dom ∩ G'.dom) :=
  ⟨j.mulHomBox k ha.toHom hb.toHom, fun hu hv => (ha.isIso hu).mul (hb.isIso hv)⟩

variable [T.Laws] [Laws]

theorem prodHom (j : H.Joint F G) (k : K.Joint F' G')
    (hh : H.Act) (hk : K.Lex) (hf : F.Located F') (hg : G.Located G')
    (ha : F.Hom F' a) (hb : G.Hom G' b) :
    H.Hom K (H.jointMap K F G F' G' a b) ∧
      ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom →
      H.jointMap K F G F' G' a b (u+v) = a u * b v :=
  (j.mulHomBox k ha hb).extend hf.toWidths hg.toWidths k.disjoint hh hk
    (j.inter k) (k.board hf hg).cofinal

theorem prodIso (j : H.Joint F G) (k : K.Joint F' G')
    (hh : H.Lex) (hk : K.Lex) (hf : F.Located F') (hg : G.Located G')
    (ha : F.Iso F' a) (hb : G.Iso G' b) :
    H.Iso K (H.jointMap K F G F' G' a b) ∧
      ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom →
      H.jointMap K F G F' G' a b (u+v) = a u * b v :=
  (j.mulIsoBox k ha hb).extend hf.toWidths hg.toWidths k.disjoint hh hk
    (j.inter k) (k.board hf hg).cofinal

theorem eq (j : H.Joint F G) (k : K.Joint F' G')
    (hk : K.Lex) (hf : F.Located F') (hg : G.Located G')
    (ha : H.Hom K a) (hb : H.Hom K b)
    (he : ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom → a (u+v) = b (u+v)) :
    Set.EqOn a b (H.dom ∩ K.dom) :=
  ha.eq_of_box hb hk (j.inter k) (k.board hf hg).cofinal fun _ hu _ => he hu

/-- Comparison iso between two joints, trivial on split widths. -/
theorem compare (j : H.Joint F G) (k : K.Joint F G)
    (hh : H.Lex) (hk : K.Lex) (hf : Board F.supp F.dom) (hg : Board G.supp G.dom) :
    ∃ a, H.Iso K a ∧ Set.EqOn a H.id (boxDom F.dom G.dom) :=
  ⟨_, (j.eqOn k hh.toAct hk.toAct hf.toWidths hg.toWidths).extend hh hk
    (Set.subset_inter j.subset k.subset) (k.board hf hg).cofinal⟩

end Joint

omit [C.Tensor] in
theorem IsoOn.of_vacuous (h : ¬ D.Nonempty) : F.IsoOn G a D where
  on hu := (h ⟨_,hu⟩).elim
  natural hu := (h ⟨_,hu⟩).elim
  isIso hu := (h ⟨_,hu⟩).elim

namespace Product
variable (p : H.Product F G) (q : K.Product F' G')
include p q

variable (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom)
  (hf' : Domain F'.supp F'.dom) (hg' : Domain G'.supp G'.dom)
  (sf : F.supp = F'.supp) (sg : G.supp = G'.supp)
include hf hg hf' hg' sf sg

theorem factors_located (n : (H.dom ∩ K.dom).Nonempty) :
    F.Located F' ∧ G.Located G' := by
  obtain ⟨nf,ng⟩ := p.nonempty_iff.mp (n.mono Set.inter_subset_left)
  obtain ⟨nf',ng'⟩ := q.nonempty_iff.mp (n.mono Set.inter_subset_right)
  exact ⟨hf.located hf' nf nf' sf, hg.located hg' ng ng' sg⟩

variable [T.Laws] [Laws]

theorem prodHom (hh : H.Act) (hk : K.Lex) (ha : F.Hom F' a) (hb : G.Hom G' b) :
    H.Hom K (H.jointMap K F G F' G' a b) ∧
      ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom →
      H.jointMap K F G F' G' a b (u+v) = a u * b v := by
  by_cases n : (H.dom ∩ K.dom).Nonempty
  · obtain ⟨lf,lg⟩ := p.factors_located q hf hg hf' hg' sf sg n
    exact p.toJoint.prodHom q.toJoint hh hk lf lg ha hb
  · exact ⟨(IsoOn.of_vacuous n).toHomOn, fun _ _ hu hv =>
      (n ⟨_,p.inter q.toJoint (mem_boxDom hu hv)⟩).elim⟩

theorem prodIso (hh : H.Lex) (hk : K.Lex) (ha : F.Iso F' a) (hb : G.Iso G' b) :
    H.Iso K (H.jointMap K F G F' G' a b) ∧
      ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom →
      H.jointMap K F G F' G' a b (u+v) = a u * b v := by
  by_cases n : (H.dom ∩ K.dom).Nonempty
  · obtain ⟨lf,lg⟩ := p.factors_located q hf hg hf' hg' sf sg n
    exact p.toJoint.prodIso q.toJoint hh hk lf lg ha hb
  · exact ⟨IsoOn.of_vacuous n, fun _ _ hu hv =>
      (n ⟨_,p.inter q.toJoint (mem_boxDom hu hv)⟩).elim⟩

theorem eq (hk : K.Lex) (ha : H.Hom K a) (hb : H.Hom K b)
    (he : ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom → a (u+v) = b (u+v)) :
    Set.EqOn a b (H.dom ∩ K.dom) := by
  intro u hu
  obtain ⟨lf,lg⟩ := p.factors_located q hf hg hf' hg' sf sg ⟨_,hu⟩
  exact p.toJoint.eq q.toJoint hk lf lg ha hb he hu

end Product

def prodMap (F G F' G' : Pen T C) (a b : HMat ℕ → C.Arr) : HMat ℕ → C.Arr :=
  (F.prod G).jointMap (F'.prod G') F G F' G' a b

section
variable [T.Laws] [Laws] [C.Linear KB] [C.Compatible KB] [C.Reg]

theorem Hom.prodMap (ha : F.Hom F' a) (hb : G.Hom G' b)
    (r : F.Ready G) (r' : F'.Ready G') (sf : F.supp = F'.supp) (sg : G.supp = G'.supp) :
    (F.prod G).Hom (F'.prod G') (F.prodMap G F' G' a b) ∧
      ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom →
      F.prodMap G F' G' a b (u+v) = a u * b v :=
  r.product.prodHom r'.product r.left.toDomain r.right.toDomain r'.left.toDomain
    r'.right.toDomain sf sg r.lex.toAct r'.lex ha hb

theorem Iso.prodMap (ha : F.Iso F' a) (hb : G.Iso G' b)
    (r : F.Ready G) (r' : F'.Ready G') (sf : F.supp = F'.supp) (sg : G.supp = G'.supp) :
    (F.prod G).Iso (F'.prod G') (F.prodMap G F' G' a b) ∧
      ∀ ⦃u v⦄, u ∈ F.dom ∩ F'.dom → v ∈ G.dom ∩ G'.dom →
      F.prodMap G F' G' a b (u+v) = a u * b v :=
  r.product.prodIso r'.product r.left.toDomain r.right.toDomain r'.left.toDomain
    r'.right.toDomain sf sg r.lex r'.lex ha hb

end

/-! ## Symmetry -/

def Apart (F G : Pen T C) : Prop :=
  ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → (F.obj u).Apart (G.obj v)

theorem Apart.symm (p : F.Apart G) : G.Apart F :=
  fun _ _ hv hu => (p hu hv).symm

theorem Joint.symm (j : H.Joint F G) (p : F.Apart G) : H.Joint G F where
  supp := by rw [j.supp, Finset.union_comm]
  disjoint := j.disjoint.symm
  mem hv hu := by rw [add_comm]; exact j.mem hu hv
  obj hv hu := by rw [add_comm, j.obj hu hv, (p hu hv).eq]
  map {v v' u u' t s} hv hv' hu hu' ht hs := by
    rw [add_comm v, add_comm v', mul_comm t, j.map hu hu' hv hv' hs ht]
    apply commute_of_apart
    · rw [src_map, src_map]; exact p hu hv
    · rw [tgt_map, tgt_map]; exact p hu' hv'

theorem Product.symm (j : H.Product F G) (p : F.Apart G) : H.Product G F :=
  ⟨j.toJoint.symm p, by rw [j.dom, Finset.union_comm, boxDom_comm]⟩

theorem prod_dom_comm (F G : Pen T C) : (F.prod G).dom = (G.prod F).dom := by
  rw [prod_dom, prod_dom, Finset.union_comm, boxDom_comm]

def jointSwap (H K F G : Pen T C) : HMat ℕ → C.Arr :=
  H.extendBox K (fun u v => (F.obj u).swap (G.obj v)) F.dom G.dom

section
variable [T.Laws] [Laws]

theorem Joint.swap (j : H.Joint F G) (k : K.Joint G F)
    (hh : H.Lex) (hk : K.Lex) (hf : Board F.supp F.dom) (hg : Board G.supp G.dom) :
    H.Iso K (H.jointSwap K F G) ∧
      ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom →
      H.jointSwap K F G (u+v) = (F.obj u).swap (G.obj v) := by
  have i : H.IsoBox K (fun u v => (F.obj u).swap (G.obj v)) F.dom G.dom := by
    refine ⟨.of_mul ?_ ?_, fun _ _ => Ob.iso_swap ..⟩
    · intro u v hu hv
      rw [j.obj hu hv, add_comm, k.obj hv hu]
      exact Ob.swap_on ..
    · intro u u' v v' s t hu hu' hv hv' hs ht
      rw [j.map hu hu' hv hv' hs ht, add_comm u, add_comm u',
        mul_comm s, k.map hv hv' hu hu' ht hs]
      exact (Ob.swap_nat_on (F.map_on ..) (G.map_on ..)).symm
  exact i.extend hf.toWidths hg.toWidths j.disjoint hh hk
    (Set.subset_inter j.subset (by rw [boxDom_comm]; exact k.subset))
    (by rw [boxDom_comm]; exact (k.board hg hf).cofinal)

theorem Product.swap (p : H.Product F G) (k : K.Joint G F)
    (hh : H.Lex) (hk : K.Lex) (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom) :
    H.Iso K (H.jointSwap K F G) ∧
      ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom →
      H.jointSwap K F G (u+v) = (F.obj u).swap (G.obj v) := by
  by_cases n : H.dom.Nonempty
  · obtain ⟨nf,ng⟩ := p.nonempty_iff.mp n
    exact p.toJoint.swap k hh hk (hf.board nf) (hg.board ng)
  · exact ⟨IsoOn.of_vacuous (fun h => n (h.mono Set.inter_subset_left)),
      fun _ _ hu hv => (n ⟨_,p.mem hu hv⟩).elim⟩

end

end OAI.NumberTheory.BSD.RADCOM.Pen
