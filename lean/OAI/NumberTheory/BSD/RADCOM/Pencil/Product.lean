module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Knit
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Linearity
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Values

/-!
# Exterior products

* `Joint`: strict product rule on split widths; `Product`:
  additionally domain specified as hull.
* `Ready.product`, `.lex`, `.ex`, `.linear`, `.all`: product theorem
  for `F.prod G`, by knitting and extending.
* `Product.all`, `Joint.all`: valuedness on any such product.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr
variable {T : Tower} {C : Sheet} [C.Tensor] {F F' G G' H K : Pen T C}
variable {u u' v v' : HMat ℕ} {s t : T.A}
variable {P Q R : C.Ob → Prop}

/-! ## Elementary properties -/

namespace Joint

theorem subset (h : H.Joint F G) : boxDom F.dom G.dom ⊆ H.dom := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact h.mem hu hv

theorem prod_dom_subset (h : H.Joint F G) (hh : Domain H.supp H.dom) :
    (F.prod G).dom ⊆ H.dom := by
  rw [prod_dom, ← h.supp]
  exact hh.hull_subset h.subset

theorem nonempty (h : H.Joint F G) (nf : F.dom.Nonempty) (ng : G.dom.Nonempty) :
    H.dom.Nonempty :=
  (boxDom_nonempty nf ng).mono h.subset

theorem cofinal (h : H.Joint F G)
    (hf : Cofinal F.supp F.dom) (hg : Cofinal G.supp G.dom) :
    Cofinal H.supp (boxDom F.dom G.dom) := by
  rw [h.supp]
  exact hf.boxDom hg h.disjoint

variable [T.BasicLaws]

theorem map_left (h : H.Joint F G) (hg : G.Act)
    (hu : u ∈ F.dom) (hu' : u' ∈ F.dom) (hv : v ∈ G.dom)
    (hs : s ∈ T.H (u'-u)) :
    H.map (u+v) (u'+v) s = F.map u u' s * (G.obj v).id := by
  simpa [hg.map_one hv] using h.map hu hu' hv hv hs (T.one_at v)

theorem map_right (h : H.Joint F G) (hf : F.Act)
    (hu : u ∈ F.dom) (hv : v ∈ G.dom) (hv' : v' ∈ G.dom)
    (ht : t ∈ T.H (v'-v)) :
    H.map (u+v) (u+v') t = (F.obj u).id * G.map v v' t := by
  simpa [hf.map_one hu] using h.map hu hu hv hv' (T.one_at u) ht

theorem slices (h : H.Joint F G) (hf : F.Act) (hg : G.Act) :
    H.Slices F.dom G.dom (fun v => F.tensR (G.obj v)) (fun u => G.tensL (F.obj u)) :=
  ⟨h.mem, h.obj, h.obj, h.map_left hg, h.map_right hf⟩

theorem eqOn (h : H.Joint F G) (k : K.Joint F G)
    (hh : H.Act) (hk : K.Act) (hf : Widths F.supp F.dom) (hg : Widths G.supp G.dom) :
    H.EqOn K (boxDom F.dom G.dom) :=
  .of_split hf hg h.disjoint hh hk (Set.subset_inter h.subset k.subset)
    (fun hu hv => by rw [h.obj hu hv, k.obj hu hv])
    (fun hu hu' hv hv' hs ht => by rw [h.map hu hu' hv hv' hs ht, k.map hu hu' hv hv' hs ht])

theorem of_eqOn (h : H.Joint F G) (hs : K.supp = H.supp)
    (hd : boxDom F.dom G.dom ⊆ K.dom) (e : K.EqOn H (boxDom F.dom G.dom)) :
    K.Joint F G where
  supp := hs.trans h.supp
  disjoint := h.disjoint
  mem hu hv := hd (mem_boxDom hu hv)
  obj hu hv := (e.obj (mem_boxDom hu hv)).trans (h.obj hu hv)
  map hu hu' hv hv' hs ht :=
    (e.map (mem_boxDom hu hv) (mem_boxDom hu' hv') (split_mul_mem hs ht)).trans
      (h.map hu hu' hv hv' hs ht)

end Joint

theorem Joint.restrict (h : H.Joint F G)
    (sf : F'.supp = F.supp) (sg : G'.supp = G.supp)
    (df : F'.dom ⊆ F.dom) (dg : G'.dom ⊆ G.dom)
    (ef : F'.EqOn F F'.dom) (eg : G'.EqOn G G'.dom) :
    H.Joint F' G' where
  supp := by rw [h.supp,sf,sg]
  disjoint := by rw [sf,sg]; exact h.disjoint
  mem hu hv := h.mem (df hu) (dg hv)
  obj hu hv := by rw [ef.obj hu, eg.obj hv, h.obj (df hu) (dg hv)]
  map hu hu' hv hv' hs ht := by
    rw [ef.map hu hu' hs, eg.map hv hv' ht]
    exact h.map (df hu) (df hu') (dg hv) (dg hv') hs ht

namespace Product

theorem nonempty_iff (h : H.Product F G) :
    H.dom.Nonempty ↔ F.dom.Nonempty ∧ G.dom.Nonempty := by
  refine ⟨?_, fun ⟨nf,ng⟩ => h.nonempty nf ng⟩
  rw [h.dom]
  rintro ⟨_, -, _, hx, -⟩
  exact boxDom_nonempty_iff.mp ⟨_,hx⟩

theorem domain (h : H.Product F G)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom) : Domain H.supp H.dom := by
  rw [h.supp, h.dom]; exact hf.hull_boxDom hg h.disjoint

theorem dom_eq (h : H.Product F G) : H.dom = (F.prod G).dom := h.dom

theorem add_mem (h : H.Product F G)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom)
    (hu : u.On F.supp) (hv : v.On G.supp) :
    u+v ∈ H.dom ↔ u ∈ F.dom ∧ v ∈ G.dom := by
  rw [h.dom]; exact add_mem_hull_boxDom hf hg h.disjoint hu hv

end Product

/-! ## Construction -/

/-- The knitting condition for `box`. -/
abbrev Crosses (F G : Pen T C) : Prop :=
  Knits F.supp G.supp F.dom G.dom (fun v => F.tensR (G.obj v))
    (fun u => G.tensL (F.obj u))

theorem match_box (hd : Disjoint F.supp G.supp) :
    Match F.supp G.supp F.dom G.dom (fun v => F.tensR (G.obj v))
      (fun u => G.tensL (F.obj u)) where
  disjoint := hd
  supp_left _ := rfl
  supp_right _ := rfl
  dom_left _ := rfl
  dom_right _ := rfl
  obj _ _ := rfl
  square _ _ _ _ _ _ := by
    simp only [tensL_map, tensR_map]
    rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, id_comp, comp_id, comp_id]

theorem Act.crosses [C.Linear KB] [C.Compatible KB]
    (hf : F.Act) (hg : G.Act) (lf : F.Linear) (lg : G.Linear)
    (hd : Disjoint F.supp G.supp) : F.Crosses G :=
  (match_box hd).knits (fun _ _ => hf.tensR _) (fun _ _ => hg.tensL _)
    (fun _ _ => lf.tensR _) (fun _ _ => lg.tensL _)

theorem joint_of_slices (hh : H.Act) (hs : H.supp = F.supp ∪ G.supp)
    (hd : Disjoint F.supp G.supp)
    (p : H.Slices F.dom G.dom (fun v => F.tensR (G.obj v))
      (fun u => G.tensL (F.obj u))) : H.Joint F G where
  supp := hs
  disjoint := hd
  mem := p.mem
  obj := p.obj_left
  map hu hu' hv hv' hs ht := by
    rwₒ [p.map_mul hh hu hu' hv hv' hs ht, tensL_map, tensR_map,
      ← comp_mul_comp, id_comp, comp_id]

section
variable [T.BasicLaws]

theorem Crosses.box_act (h : F.Crosses G) : (F.box G).Act :=
  h.act

theorem Crosses.box_joint (h : F.Crosses G) : (F.box G).Joint F G :=
  joint_of_slices h.box_act rfl h.disjoint h.slices

theorem Crosses.box_linear [C.Linear KB] [C.Compatible KB]
    (h : F.Crosses G) (lf : F.Linear) : (F.box G).Linear :=
  h.linear (fun _ _ => lf.tensR _)

end

section

variable [T.Laws] [Laws] [C.Reg]

theorem Crosses.box_rawLex (h : F.Crosses G)
    (hf : G.All fun X => (F.tensR X).RawLex)
    (hg : F.All fun X => (G.tensL X).RawLex) :
    (F.box G).RawLex :=
  h.rawLex (fun _ hv => hf hv) (fun _ hu => hg hu)

theorem Crosses.box_rawEx (h : F.Crosses G)
    (hf : G.All fun X => (F.tensR X).RawEx)
    (hg : F.All fun X => (G.tensL X).RawEx) :
    (F.box G).RawEx :=
  h.rawEx (fun _ hv => hf hv) (fun _ hu => hg hu)

theorem Crosses.product (h : F.Crosses G) (hr : (F.box G).RawLex) :
    (F.prod G).Product F G :=
  ⟨h.box_joint.of_eqOn rfl hr.toWidths.subset_up hr.up_eqOn, rfl⟩

end

namespace Ready
variable [C.Linear KB] [C.Compatible KB]
variable (h : F.Ready G)
include h

theorem crosses : F.Crosses G :=
  h.left.crosses h.right.toAct h.linear_left h.linear_right h.disjoint

theorem box_joint [T.BasicLaws] : (F.box G).Joint F G :=
  h.crosses.box_joint

theorem box_linear [T.BasicLaws] : (F.box G).Linear :=
  h.crosses.box_linear h.linear_left

variable [T.Laws] [Laws] [C.Reg]

theorem box_rawLex : (F.box G).RawLex :=
  h.crosses.box_rawLex (fun _ hv => (h.fits_left hv).1.rawLex)
    (fun _ hu => (tens_lex.mpr (h.fits_right hu).1).rawLex)

theorem box_rawEx (hf : F.Ex) (hg : G.Ex) : (F.box G).RawEx :=
  h.crosses.box_rawEx (fun _ hv => ((h.fits_left hv).2 hf).rawEx)
    (fun _ hu => (tens_ex.mpr ((h.fits_right hu).2 hg)).rawEx)

theorem product : (F.prod G).Product F G :=
  h.crosses.product h.box_rawLex

theorem lex : (F.prod G).Lex :=
  h.box_rawLex.up_lex

theorem ex (hf : F.Ex) (hg : G.Ex) : (F.prod G).Ex :=
  (h.box_rawEx hf hg).up_ex

theorem linear : (F.prod G).Linear :=
  h.box_rawLex.up_linear h.box_linear

theorem obj (hu : u ∈ F.dom) (hv : v ∈ G.dom) :
    (F.prod G).obj (u+v) = F.obj u * G.obj v :=
  h.product.obj hu hv

theorem map (hu : u ∈ F.dom) (hu' : u' ∈ F.dom) (hv : v ∈ G.dom) (hv' : v' ∈ G.dom)
    (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
    (F.prod G).map (u+v) (u'+v') (s*t) = F.map u u' s * G.map v v' t :=
  h.product.map hu hu' hv hv' hs ht

end Ready

/-! ## Valuedness -/

section
variable [T.Laws] [Laws]

theorem Joint.all (h : H.Joint F G) (hh : H.Lex)
    (hf : Cofinal F.supp F.dom) (hg : Cofinal G.supp G.dom)
    (hp : KClosed P) (hv : ∀ u ∈ F.dom, ∀ v ∈ G.dom, P (F.obj u * G.obj v)) :
    H.All P := by
  apply hh.all_of_cofinal hp h.subset (h.cofinal hf hg)
  rintro _ ⟨u,hu,v,hv',rfl⟩
  rw [h.obj hu hv']
  exact hv u hu v hv'

theorem Product.all_grid (h : H.Product F G) (hh : H.Lex)
    (hf : Grid F.supp F.dom) (hg : Grid G.supp G.dom)
    (hp : KClosed P) (hv : ∀ u ∈ F.dom, ∀ v ∈ G.dom, P (F.obj u * G.obj v)) :
    H.All P := by
  intro w hw
  obtain ⟨nf,ng⟩ := h.nonempty_iff.mp ⟨_,hw⟩
  exact h.toJoint.all hh (hf.cofinal nf) (hg.cofinal ng) hp hv hw

theorem Product.all (h : H.Product F G) (hh : H.Lex)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom)
    (hp : KClosed P) (hv : ∀ u ∈ F.dom, ∀ v ∈ G.dom, P (F.obj u * G.obj v)) :
    H.All P :=
  h.all_grid hh hf.grid hg.grid hp hv

variable [C.Reg] [C.Linear KB] [C.Compatible KB]

theorem Ready.all (h : F.Ready G) (hp : KClosed P)
    (hv : ∀ u ∈ F.dom, ∀ v ∈ G.dom, P (F.obj u * G.obj v)) :
    (F.prod G).All P :=
  h.product.all h.lex h.left.toDomain h.right.toDomain hp hv

theorem Ready.all_mul (h : F.Ready G) (hp : KClosed P) (hf : F.All Q) (hg : G.All R)
    (hm : ∀ ⦃X Y⦄, Q X → R Y → P (X*Y)) :
    (F.prod G).All P :=
  h.all hp fun _ hu _ hv => hm (hf hu) (hg hv)

end

/-! ## Reading exactness off a joint -/

namespace Joint

theorem supp_left (h : H.Joint F G) : F.supp ⊆ H.supp := by rw [h.supp]; exact Finset.subset_union_left
theorem supp_right (h : H.Joint F G) : G.supp ⊆ H.supp := by rw [h.supp]; exact Finset.subset_union_right

theorem subset_slice_left (h : H.Joint F G) (hf : Widths F.supp F.dom)
    (hv : v ∈ G.dom) : F.dom ⊆ (H.slice F.supp v).dom :=
  fun _ hu => ⟨hf.width hu, h.mem hu hv⟩

theorem subset_slice_right (h : H.Joint F G) (hg : Widths G.supp G.dom)
    (hu : u ∈ F.dom) : G.dom ⊆ (H.slice G.supp u).dom :=
  fun _ hv => ⟨hg.width hv, by rw [add_comm]; exact h.mem hu hv⟩

variable [T.BasicLaws]

theorem slice_left (h : H.Joint F G) (hg : G.Act) (hv : v ∈ G.dom) :
    (H.slice F.supp v).EqOn (F.tensR (G.obj v)) F.dom :=
  ⟨fun hu => h.obj hu hv, fun hu hu' hs => h.map_left hg hu hu' hv hs⟩

theorem slice_right (h : H.Joint F G) (hf : F.Act) (hu : u ∈ F.dom) :
    (H.slice G.supp u).EqOn (G.tensL (F.obj u)) G.dom where
  obj hv := by rw [slice_obj, add_comm]; exact h.obj hu hv
  map {v v' _} hv hv' ht := by
    rw [slice_map, add_comm v, add_comm v']; exact h.map_right hf hu hv hv' ht

theorem left_lex (h : H.Joint F G) (hh : H.Lex)
    (hf : Domain F.supp F.dom) (hg : G.Act) (hv : v ∈ G.dom) :
    (F.tensR (G.obj v)).Lex :=
  (h.slice_left hg hv).symm.lex (hh.slice h.supp_left _) Finset.Subset.rfl
    (h.subset_slice_left hf.toWidths hv) hf

theorem right_lex (h : H.Joint F G) (hh : H.Lex)
    (hf : F.Act) (hg : Domain G.supp G.dom) (hu : u ∈ F.dom) :
    (G.tensL (F.obj u)).Lex :=
  (h.slice_right hf hu).symm.lex (hh.slice h.supp_right _) Finset.Subset.rfl
    (h.subset_slice_right hg.toWidths hu) hg

theorem left_ex (h : H.Joint F G) (hh : H.Ex)
    (hf : Domain F.supp F.dom) (hg : G.Act) (hv : v ∈ G.dom) :
    (F.tensR (G.obj v)).Ex :=
  (h.slice_left hg hv).symm.ex (hh.slice h.supp_left _) Finset.Subset.rfl
    (h.subset_slice_left hf.toWidths hv) hf

theorem right_ex (h : H.Joint F G) (hh : H.Ex)
    (hf : F.Act) (hg : Domain G.supp G.dom) (hu : u ∈ F.dom) :
    (G.tensL (F.obj u)).Ex :=
  (h.slice_right hf hu).symm.ex (hh.slice h.supp_right _) Finset.Subset.rfl
    (h.subset_slice_right hg.toWidths hu) hg

end Joint

section RightExact
variable [C.RightExact]

theorem Ex.tensR_of_lex (hf : F.Ex) {X : C.Ob} (hx : (F.tensR X).Lex) :
    (F.tensR X).Ex where
  toLex := hx
  epi hu hd hs hp :=
    (push_row_epi_iff X.tensorRight trivial trivial).mpr ((hf.epi hu hd hs hp).mul_id X)

theorem Fits.of_lex (hh : G.All fun X => (F.tensR X).Lex) : F.Fits G :=
  fun _ hv => ⟨hh hv, fun hf => hf.tensR_of_lex (hh hv)⟩

theorem Joint.ready [C.Linear KB] [T.BasicLaws] (h : H.Joint F G) (hh : H.Lex)
    (hf : F.Lex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear) :
    F.Ready G :=
  ⟨h.disjoint, hf, hg, lf, lg,
    .of_lex (fun _ hv => h.left_lex hh hf.toDomain hg.toAct hv),
    .of_lex (fun _ hu => tens_lex.mp (h.right_lex hh hf.toAct hg.toDomain hu))⟩

variable [T.Laws] [Laws] [C.Reg]

theorem Product.ex (p : H.Product F G) (hh : H.Lex) (hf : F.Ex) (hg : G.Ex) : H.Ex := by
  apply hh.ex_of_grid _ (by rw [p.supp]; exact p.dom.symm)
  have j : (H.over (boxDom F.dom G.dom)).Joint F G :=
    p.of_eqOn rfl Set.Subset.rfl (H.eqOn_over _)
  apply (j.slices hf.toAct hg.toAct).rawEx (match_box p.disjoint)
    (hh.toAct.over p.subset) p.supp rfl
  · exact fun _ hv => (hf.tensR_of_lex (p.left_lex hh hf.toDomain hg.toAct hv)).rawEx
  · intro u hu
    apply Ex.rawEx
    apply tens_ex.mpr
    apply hg.tensR_of_lex
    exact tens_lex.mp (p.right_lex hh hf.toAct hg.toDomain hu)

end RightExact

section
variable [T.Laws] [Steps] [C.Linear KB] [C.Compatible KB]

theorem Joint.linear (h : H.Joint F G) (hh : H.Lex)
    (hf : Cofinal F.supp F.dom) (hg : Cofinal G.supp G.dom)
    (lf : F.Linear) (ag : G.Act) : H.Linear := by
  apply hh.linear_of_cofinal (h.cofinal hf hg)
  constructor
  rintro _ ⟨u,hu,v,hv,rfl⟩ a
  rw [over_map, over_obj, h.obj hu hv, h.map_left ag hu hu hv (T.scalar_at u a)]
  exact (lf.tensR (G.obj v)).map_sca hu a

theorem Product.linear (p : H.Product F G) (hh : H.Lex)
    (hf : Domain F.supp F.dom) (hg : Domain G.supp G.dom)
    (lf : F.Linear) (ag : G.Act) : H.Linear where
  map_sca hw := by
    obtain ⟨nf,ng⟩ := p.nonempty_iff.mp ⟨_,hw⟩
    exact (p.toJoint.linear hh (hf.cofinal nf) (hg.cofinal ng) lf ag).map_sca hw

end

end OAI.NumberTheory.BSD.RADCOM.Pen
