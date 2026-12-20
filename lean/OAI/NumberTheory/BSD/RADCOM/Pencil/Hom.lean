module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Submodule
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Transformations

* `HomOn.comp`, `HomOn.mono`, `IsoOn.symm`, ...
* Transport of laws by iso: `IsoOn.lex` etc, oriented like `EqOn.lex`
  (transfer **backwards**)
* `F.relabel a` along a family `a u` of isomorphisms with source
  `F.obj u`; `F.relabelTo X a` to prescribed targets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet Arr

variable {T : Tower} {C : Sheet} {F F' G G' H : Pen T C}
variable {D E : Set (HMat ℕ)} {a b : HMat ℕ → C.Arr} {u v d : HMat ℕ} {s t : T.A}

namespace HomOn

theorem src (h : F.HomOn G a D) (hu : u ∈ D) : (a u).src = F.obj u := (h.on hu).src
theorem tgt (h : F.HomOn G a D) (hu : u ∈ D) : (a u).tgt = G.obj u := (h.on hu).tgt

theorem mono (h : F.HomOn G a D) (he : E ⊆ D) : F.HomOn G a E :=
  ⟨fun hu => h.on (he hu), fun hu hv => h.natural (he hu) (he hv)⟩

theorem congr (h : F.HomOn G a D) (he : Set.EqOn a b D) : F.HomOn G b D where
  on hu := by rw [← he hu]; exact h.on hu
  natural hu hv hs := by rw [← he hu, ← he hv]; exact h.natural hu hv hs

theorem of_eqOn (h : F.HomOn G a D) (hf : F'.EqOn F D) (hg : G'.EqOn G D) :
    F'.HomOn G' a D where
  on hu := by rw [hf.obj hu, hg.obj hu]; exact h.on hu
  natural hu hv hs := by rw [hf.map hu hv hs, hg.map hu hv hs]; exact h.natural hu hv hs

theorem over (h : F.HomOn G a D) (E E') : (F.over E).HomOn (G.over E') a D :=
  ⟨h.on, h.natural⟩

theorem of_over {E E'} (h : (F.over E).HomOn (G.over E') a D) : F.HomOn G a D :=
  ⟨h.on, h.natural⟩

theorem refl (F : Pen T C) (D) : F.HomOn F F.id D where
  on _ := ⟨rfl, rfl⟩
  natural _ _ _ := by unfold Pen.id; rwₒ [comp_id, id_comp]

theorem comp (hb : G.HomOn H b D) (ha : F.HomOn G a D) :
    F.HomOn H (fun u => b u ⊚ a u) D where
  on hu := ⟨ha.src hu, hb.tgt hu⟩
  natural hu hv hs := by
    rw [← comp_assoc, hb.natural hu hv hs, comp_assoc, ha.natural hu hv hs, comp_assoc]

theorem zero (F G : Pen T C) (D) :
    F.HomOn G (fun u => (F.obj u).zero (G.obj u)) D where
  on _ := ⟨rfl, rfl⟩
  natural _ _ _ := by rw [comp_zero, zero_comp, src_map, tgt_map]

theorem par (ha : F.HomOn G a D) (hb : F.HomOn G b D) (hu : u ∈ D) : (a u).Par (b u) :=
  ⟨(ha.src hu).trans (hb.src hu).symm, (ha.tgt hu).trans (hb.tgt hu).symm⟩

theorem add (ha : F.HomOn G a D) (hb : F.HomOn G b D) :
    F.HomOn G (fun u => a u + b u) D where
  on hu := ⟨ha.src hu, ha.tgt hu⟩
  natural hu hv hs := by
    rw [comp_add _ (ha.par hb hu), add_comp (ha.par hb hv),
      ha.natural hu hv hs, hb.natural hu hv hs]

theorem neg (ha : F.HomOn G a D) : F.HomOn G (fun u => -a u) D where
  on hu := ⟨ha.src hu, ha.tgt hu⟩
  natural hu hv hs := by rw [comp_neg, neg_comp, ha.natural hu hv hs]

theorem subArr (ha : F.HomOn G a D) (hb : F.HomOn G b D) :
    F.HomOn G (fun u => a u - b u) D :=
  ha.add hb.neg

theorem smul {K : Type*} [Field K] [C.Linear K] (ha : F.HomOn G a D) (c : K) :
    F.HomOn G (fun u => c • a u) D where
  on hu := ⟨by rw [src_smul, ha.src hu], by rw [tgt_smul, ha.tgt hu]⟩
  natural hu hv hs := by rw [comp_smul, smul_comp, ha.natural hu hv hs]

end HomOn

namespace IsoOn

theorem mono (h : F.IsoOn G a D) (he : E ⊆ D) : F.IsoOn G a E :=
  ⟨h.toHomOn.mono he, fun hu => h.isIso (he hu)⟩

theorem congr (h : F.IsoOn G a D) (he : Set.EqOn a b D) : F.IsoOn G b D :=
  ⟨h.toHomOn.congr he, fun hu => (he hu) ▸ h.isIso hu⟩

theorem of_eqOn (h : F.IsoOn G a D) (hf : F'.EqOn F D) (hg : G'.EqOn G D) :
    F'.IsoOn G' a D :=
  ⟨h.toHomOn.of_eqOn hf hg, h.isIso⟩

theorem over (h : F.IsoOn G a D) (E E') : (F.over E).IsoOn (G.over E') a D :=
  ⟨h.toHomOn.over E E', h.isIso⟩

theorem of_over {E E'} (h : (F.over E).IsoOn (G.over E') a D) : F.IsoOn G a D :=
  ⟨h.toHomOn.of_over, h.isIso⟩

theorem refl (F : Pen T C) (D) : F.IsoOn F F.id D :=
  ⟨HomOn.refl .., fun _ => Ob.iso_id _⟩

theorem comp (hb : G.IsoOn H b D) (ha : F.IsoOn G a D) :
    F.IsoOn H (fun u => b u ⊚ a u) D :=
  ⟨hb.toHomOn.comp ha.toHomOn, fun hu =>
    (hb.isIso hu).comp (ha.isIso hu) ((ha.tgt hu).trans (hb.src hu).symm)⟩

theorem trans (ha : F.IsoOn G a D) (hb : G.IsoOn H b D) :
    F.IsoOn H (fun u => b u ⊚ a u) D :=
  hb.comp ha

theorem symm (h : F.IsoOn G a D) : G.IsoOn F (fun u => (a u).inv) D where
  on hu := by have := h.on hu; wt
  natural hu hv hs := by
    have := h.on hu
    have := h.on hv
    apply (h.isIso hu).epi.cancel (by wt) (by wt)
    rwₒ [comp_assoc, (h.isIso hu).inv_comp, comp_id,
      comp_assoc, h.natural hu hv hs, ← comp_assoc, (h.isIso hv).inv_comp, id_comp]
  isIso hu := (h.isIso hu).inv

theorem inv (h : F.IsoOn G a D) : G.IsoOn F (fun u => (a u).inv) D :=
  h.symm

theorem map_eq (h : F.IsoOn G a D) (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u)) :
    G.map u v s = a v ⊚ F.map u v s ⊚ (a u).inv := by
  rw [← comp_assoc, ← h.natural hu hv hs, comp_assoc,
    (h.isIso hu).comp_inv, h.tgt hu, comp_id (src_map ..)]

private theorem of_lexAt (h : F.IsoOn G a D)
    (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t)
    (hl : G.LexAt u d s t) : F.LexAt u d s t := by
  have := h.on hu
  have := h.on hv
  have := h.on hw
  constructor
  · have hm := hl.mono.comp (h.isIso hu).mono (by wt)
    rw [h.col hu hv hp] at hm
    exact hm.of_comp
  · exact hl.exact.of_epi_mono_mono (h.isIso hu).epi
      ((h.isIso hv).mono.plus (h.isIso hv).mono) (h.isIso hw).mono
      (h.col hu hv hp).symm (h.row hv hw hp).symm (by wt) (by wt) (by wt)

private theorem to_row_epi (h : F.IsoOn G a D)
    (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t)
    (he : (F.row u d s t).Epi) : (G.row u d s t).Epi := by
  have := h.on hw
  have he' := (h.isIso hw).epi.comp he (by wt)
  rw [← h.row hv hw hp] at he'
  exact he'.of_comp

theorem lexAt (h : F.IsoOn G a D) (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D)
    (hp : T.Pencil d s t) : F.LexAt u d s t ↔ G.LexAt u d s t :=
  ⟨h.symm.of_lexAt hu hv hw hp, h.of_lexAt hu hv hw hp⟩

theorem row_epi (h : F.IsoOn G a D) (hv : u+d ∈ D) (hw : u+d+d ∈ D)
    (hp : T.Pencil d s t) : (F.row u d s t).Epi ↔ (G.row u d s t).Epi :=
  ⟨h.to_row_epi hv hw hp, h.symm.to_row_epi hv hw hp⟩

theorem exAt (h : F.IsoOn G a D) (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D)
    (hp : T.Pencil d s t) : F.ExAt u d s t ↔ G.ExAt u d s t := by
  rw [exAt_iff, exAt_iff, h.lexAt hu hv hw hp, h.row_epi hv hw hp]

variable [T.BasicLaws]

theorem act (h : F.IsoOn G a F.dom) (hg : G.Act) (hd : F.dom ⊆ G.dom)
    (hw : Widths F.supp F.dom) : F.Act :=
  h.act_of_mono (fun _ hu => (h.isIso hu).mono) hw hd hg

theorem linear [C.Linear KB] (h : F.IsoOn G a F.dom) (hg : G.Linear)
    (hd : F.dom ⊆ G.dom) : F.Linear :=
  h.linear_of_mono (fun _ hu => (h.isIso hu).mono) hd hg

theorem lex (h : F.IsoOn G a F.dom) (hg : G.Lex) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Domain F.supp F.dom) : F.Lex :=
  { hw, h.act hg.toAct hd hw.toWidths with
    lexAt hu hon hd' hp := by
      have hv := hw.add_step hu hon hd'
      exact (h.lexAt hu hv (hw.add_step hv hon hd') hp).mpr
        (hg.lexAt (hd hu) (hon.mono hs) hd' hp) }

theorem ex (h : F.IsoOn G a F.dom) (hg : G.Ex) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Domain F.supp F.dom) : F.Ex :=
  { h.lex hg.toLex hs hd hw with
    epi hu hon hd' hp := by
      have hv := hw.add_step hu hon hd'
      rw [h.row_epi hv (hw.add_step hv hon hd') hp]
      exact hg.epi (hd hu) (hon.mono hs) hd' hp }

theorem rawLex (h : F.IsoOn G a F.dom) (hg : G.RawLex) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Grid F.supp F.dom) : F.RawLex :=
  { hw, h.act hg.toAct hd hw.toWidths with
    exists_lex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := hg.exists_lex (hs hi)
      refine ⟨q, s, t, hq, hp, fun u hu => ?_⟩
      have hv := hw.step hu hi hq.le
      exact (h.lexAt hu hv (hw.step hv hi hq.le) hp).mpr (hj u (hd hu)) }

theorem rawEx (h : F.IsoOn G a F.dom) (hg : G.RawEx) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Grid F.supp F.dom) : F.RawEx :=
  { hw, h.act hg.toAct hd hw.toWidths with
    exists_ex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := hg.exists_ex (hs hi)
      refine ⟨q, s, t, hq, hp, fun u hu => ?_⟩
      have hv := hw.step hu hi hq.le
      exact (h.exAt hu hv (hw.step hv hi hq.le) hp).mpr (hj u (hd hu)) }

theorem act_congr (h : F.IsoOn G a F.dom) (hg : G.Act) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.Act :=
  h.act hg (le_of_eq hd) (by rw [hs, hd]; exact hg.toWidths)

theorem lex_congr (h : F.IsoOn G a F.dom) (hg : G.Lex) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.Lex :=
  h.lex hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toDomain)

theorem ex_congr (h : F.IsoOn G a F.dom) (hg : G.Ex) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.Ex :=
  h.ex hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toDomain)

theorem rawLex_congr (h : F.IsoOn G a F.dom) (hg : G.RawLex) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.RawLex :=
  h.rawLex hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toGrid)

theorem rawEx_congr (h : F.IsoOn G a F.dom) (hg : G.RawEx) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.RawEx :=
  h.rawEx hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toGrid)

end IsoOn

theorem EqOn.isoOn (h : F.EqOn G D) : F.IsoOn G F.id D :=
  (IsoOn.refl F D).of_eqOn (.refl ..) h.symm

theorem eqOn_iff_isoOn : F.EqOn G D ↔ F.IsoOn G F.id D := by
  refine ⟨EqOn.isoOn, fun h => ?_⟩
  have he {u} (hu : u ∈ D) : F.obj u = G.obj u := h.tgt hu
  refine ⟨he, fun hu hv hs => ?_⟩
  have H := h.natural hu hv hs
  rwa [id, he hu, comp_id (src_map ..), id, id_comp (tgt_map ..), eq_comm] at H

theorem HomOn.hom (h : F.HomOn G a D) (hd : F.dom ∩ G.dom ⊆ D) : F.Hom G a :=
  h.mono hd

theorem IsoOn.iso (h : F.IsoOn G a D) (hd : F.dom ∩ G.dom ⊆ D) : F.Iso G a :=
  h.mono hd

theorem Iso.toHom (h : F.Iso G a) : F.Hom G a := h.toHomOn

theorem Hom.left (h : F.Hom G a) (hd : F.dom ⊆ G.dom) : F.HomOn G a F.dom :=
  h.mono fun _ hu => ⟨hu, hd hu⟩

theorem Hom.right (h : F.Hom G a) (hd : G.dom ⊆ F.dom) : F.HomOn G a G.dom :=
  h.mono fun _ hu => ⟨hd hu, hu⟩

theorem Iso.left (h : F.Iso G a) (hd : F.dom ⊆ G.dom) : F.IsoOn G a F.dom :=
  h.mono fun _ hu => ⟨hu, hd hu⟩

theorem Iso.right (h : F.Iso G a) (hd : G.dom ⊆ F.dom) : F.IsoOn G a G.dom :=
  h.mono fun _ hu => ⟨hd hu, hu⟩

theorem Hom.refl (F : Pen T C) : F.Hom F F.id := HomOn.refl ..
theorem Iso.refl (F : Pen T C) : F.Iso F F.id := IsoOn.refl ..

theorem Hom.comp (hb : G.Hom H b) (ha : F.Hom G a) (hd : F.dom ∩ H.dom ⊆ G.dom) :
    F.Hom H (fun u => b u ⊚ a u) :=
  (hb.mono (Set.subset_inter hd Set.inter_subset_right)).comp
    (ha.mono (Set.subset_inter Set.inter_subset_left hd))

theorem Iso.comp (hb : G.Iso H b) (ha : F.Iso G a) (hd : F.dom ∩ H.dom ⊆ G.dom) :
    F.Iso H (fun u => b u ⊚ a u) :=
  (hb.mono (Set.subset_inter hd Set.inter_subset_right)).comp
    (ha.mono (Set.subset_inter Set.inter_subset_left hd))

theorem Iso.trans (ha : F.Iso G a) (hb : G.Iso H b) (hd : F.dom ∩ H.dom ⊆ G.dom) :
    F.Iso H (fun u => b u ⊚ a u) :=
  hb.comp ha hd

theorem Iso.symm (h : F.Iso G a) : G.Iso F (fun u => (a u).inv) :=
  (IsoOn.symm h).mono (Set.inter_comm ..).subset

theorem Iso.inv (h : F.Iso G a) : G.Iso F (fun u => (a u).inv) :=
  h.symm

/-! ## Relabeling -/

section
variable (F)

/-- Transport along arrows, with new objects definitionally the targets. -/
def relabel (a : HMat ℕ → C.Arr) : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := (a u).tgt
  map u v s := a v ⊚ F.map u v s ⊚ (a u).inv
  map_on _ _ _ := by wt

@[simp] theorem relabel_supp (a) : (F.relabel a).supp = F.supp := rfl
@[simp] theorem relabel_dom (a) : (F.relabel a).dom = F.dom := rfl
@[simp, wt] theorem relabel_obj (a) (u) : (F.relabel a).obj u = (a u).tgt := rfl
theorem relabel_map (a) (u v s) :
    (F.relabel a).map u v s = a v ⊚ F.map u v s ⊚ (a u).inv := rfl

theorem isoOn_relabel (ha : ∀ u ∈ D, (a u).src = F.obj u)
    (hi : ∀ u ∈ D, (a u).Iso) : F.IsoOn (F.relabel a) a D where
  on hu := ⟨ha _ hu, rfl⟩
  isIso hu := hi _ hu
  natural hu _ _ := by
    rw [relabel_map, comp_assoc, comp_assoc, (hi _ hu).inv_comp, ha _ hu, comp_id (src_map ..)]

/-- Transport to prescribed labels. -/
def relabelTo (X : HMat ℕ → C.Ob) (a : HMat ℕ → C.Arr) : Pen T C :=
  of F.supp F.dom X (F.relabel a).map

@[simp] theorem relabelTo_supp (X : _) (a : _) : (F.relabelTo X a).supp = F.supp := rfl
@[simp] theorem relabelTo_dom (X : _) (a : _) : (F.relabelTo X a).dom = F.dom := rfl
@[simp, wt] theorem relabelTo_obj (X : _) (a : _) (u : _) :
    (F.relabelTo X a).obj u = X u := rfl

variable {X : HMat ℕ → C.Ob}

theorem relabelTo_map (hu : (a u).tgt = X u) (hv : (a v).tgt = X v) (s : T.A) :
    (F.relabelTo X a).map u v s = a v ⊚ F.map u v s ⊚ (a u).inv := by
  rw [relabelTo, of_map, relabel_map]
  rw [relabel_map]
  wt

theorem isoOn_relabelTo (ha : ∀ u ∈ D, a u :ₒ F.obj u ⟶ X u)
    (hi : ∀ u ∈ D, (a u).Iso) : F.IsoOn (F.relabelTo X a) a D where
  on hu := ha _ hu
  isIso hu := hi _ hu
  natural hu hv _ := by
    rw [F.relabelTo_map (ha _ hu).tgt (ha _ hv).tgt, comp_assoc, comp_assoc,
      (hi _ hu).inv_comp, (ha _ hu).src, comp_id (src_map ..)]

end

end OAI.NumberTheory.BSD.RADCOM.Pen
