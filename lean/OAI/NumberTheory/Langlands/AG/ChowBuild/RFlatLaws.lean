module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlat
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QDuality
public import OAI.NumberTheory.Langlands.AG.QPFlat

import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ChowBuild.PointRR
import OAI.NumberTheory.Langlands.AG.ChowBuild.QCompat

/-!
# Relative flat and smooth laws
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

lemma square_open {f : Y ⟶ X} {g : U ⟶ T}
    (hf : OpenImm f) (hg : OpenImm g)
    (p : X ⟶ T) (e : ptMap p ⁻¹' Set.range (ptMap g) = Set.range (ptMap f)) :
    ∃ q, IsPullback q f g p := by
  have := hf.mono
  have := hg.mono
  obtain ⟨q,hq⟩ := hg.exists_lift (f ≫ p) (by
    rintro _ ⟨x,rfl⟩; rw [ptMap_comp]; exact e.symm.subset ⟨x,rfl⟩)
  refine ⟨q,.mk' hq (fun _ _ _ _ h => (cancel_mono _).mp h) ?_⟩
  intro W a b h
  obtain ⟨c,rfl⟩ := hf.exists_lift b (by
    rintro _ ⟨x,rfl⟩
    rw [← e, Set.mem_preimage, ← ptMap_comp, ← h]
    exact ⟨_,(ptMap_comp ..).symm⟩)
  exact ⟨c,(cancel_mono g).mp (by rw [h,Category.assoc,hq,Category.assoc]),rfl⟩


variable {f : Y ⟶ X}

lemma quality_open (hf : OpenImm f) {b} : Quality b f 0 :=
  have := hf.mono
  ⟨hf.locally _,fibersPureDim_mono f,fun _ => hf.locally _⟩

variable [ChowField k]

lemma stage_open [OpenQP k] (t : Tower X) (hf : OpenImm f) :
    ∃ s : t.Stage f, OpenImm s.g := by
  obtain ⟨i⟩ := t.ne
  have h := (t.pe i).isHomeomorph
  let s := ptMap (t.proj i) '' Set.range (ptMap f)
  have hs : IsOpen s := h.isOpenMap _ hf.pt.isOpen_range
  have hg := openImm_onSet hs
  obtain ⟨q,sq⟩ := square_open hf hg (t.proj i) (by
    rw [range_ptMap_onSet]; exact Set.preimage_image_eq _ h.injective)
  have := OpenQP.qp hg
  exact ⟨⟨i,_,_,q,sq⟩,hg⟩

lemma RFlat.of_open [OpenQP k] (hf : OpenImm f) {b} : RFlat b f 0 := by
  refine ⟨hf.relZariski,?_⟩
  intro _ _ t _ _ _ sq
  obtain ⟨s,h⟩ := stage_open t (hf.base sq)
  exact ⟨s,quality_open h⟩

variable [ChowBM k] [BMLibrary k] [Biv (Space k)] [TowerAPI k]
variable [Refinement k] [QOps k] {d : ℕ}

lemma Quality.rflat_base [QP X] [QP Y] (h : Quality false f d)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g f u) :
    ChowBuild.rflat g = (qFlat f d).base sq := by
  have w : RFlat false f d := RFlat.qp_iff.mpr ⟨inferInstance,h⟩
  rw [← h.rflat,ChowBuild.rflat_base w]

lemma rflat_degree (h : RFlat false f d) : (rflat f).HasDegree (-d) := by
  apply approx_basis.degree h.rep
  rintro _ _ _ _ _ sq ⟨t⟩
  obtain ⟨s,q⟩ := h.staged t sq
  rw [rflat_base h,q.rflat_base s.sq]
  exact (qFlat_degree q.flat q.dim).base _

lemma rflat_strong [QDuality k] (h : RFlat true f d) :
    (rflat f).Strong (-d) := by
  apply approx_basis.strong h.rep
  rintro _ _ _ _ _ sq ⟨t⟩
  obtain ⟨s,q⟩ := h.staged t sq
  have w : Quality false s.g d := ⟨q.flat,q.dim,fun _ => q.smooth_if rfl⟩
  rw [rflat_base h.flat,w.rflat_base s.sq]
  exact (QDuality.strong (q.smooth_if rfl) q.dim).base _

variable [GBasic k]

lemma rflat_comp [SoberAPI k] {g : Z ⟶ Y} {e}
    (hg : RFlat false g e) (hf : RFlat false f d) :
    (rflat f).thenAs (rflat g) rfl = rflat (g ≫ f) := by
  apply approx_basis.ext (hg.comp hf).rep
  rintro _ _ u _ _ w ⟨t⟩
  obtain ⟨_,_,_,sq⟩ := obtain_pb f u
  obtain ⟨_,p,rfl⟩ := split_pb w sq
  obtain ⟨s,W,_,_,_,l,a,b⟩ :=
    (hg.staged.base p).pair (hf.staged.base sq) t
  rw [Op.thenAs_base _ _ hf.rep hg.rep sq p rfl, rflat_base hf,
    rflat_base hg,rflat_base (hg.comp hf),
    a.rflat_base s.sq,b.rflat_base l,(b.comp a).rflat_base (l.paste_vert s.sq),
    ← qFlat_comp a.flat a.dim b.flat b.dim rfl (b.comp a).dim,
    Op.thenAs_base _ _ (BMLaws.rep_good _) (BMLaws.rep_good _) s.sq l rfl]

omit [GBasic k] in
lemma rflat_id (X : Space k) : rflat (𝟙 X) = Op.unit X := by
  have h : Quality false (𝟙 (pt k)) 0 := quality_open (.of_isIso _)
  rw [h.rflat_base (.id_vert (toPt X)),qFlat_id h.flat h.dim,Op.unit_base]

variable [Orientation k] [MatchFlat k]

variable (k) in
lemma flatAPI [SoberAPI k] [OpenQP k] [QDuality k] : FlatAPI k where
  smooth_flat h := MatchFlat.flat.mpr (MatchFlat.smooth.mp h).flat
  flat_rep h := (MatchFlat.flat.mp h).rep
  smooth_iso f _ := MatchFlat.smooth.mpr (.of_open (.of_isIso f))
  smooth_open h := MatchFlat.smooth.mpr (.of_open h)
  smooth_comp f g := MatchFlat.smooth.mpr
    ((MatchFlat.smooth.mp f).comp (MatchFlat.smooth.mp g))
  smooth_base h s := MatchFlat.smooth.mpr ((MatchFlat.smooth.mp h).base s)
  flat_comp f g := MatchFlat.flat.mpr
    ((MatchFlat.flat.mp f).comp (MatchFlat.flat.mp g))
  flat_base h s := MatchFlat.flat.mpr ((MatchFlat.flat.mp h).base s)
  flatOp_degree h := by rw [MatchFlat.op]; exact rflat_degree (MatchFlat.flat.mp h)
  flatOp_id X := by rw [MatchFlat.op,rflat_id]
  flatOp_thenAs g f e := by
    subst_vars
    simp only [MatchFlat.op]
    exact rflat_comp (MatchFlat.flat.mp f) (MatchFlat.flat.mp g)
  flatOp_base h s := by simp only [MatchFlat.op,rflat_base (MatchFlat.flat.mp h)]
  strong h := by rw [MatchFlat.op]; exact rflat_strong (MatchFlat.smooth.mp h)

omit [QOps k] [GBasic k] in
variable (k) in
lemma qpFlatAPI : QPFlatAPI k := by
  have F {X Y : Space k} [QP Y] (f : X ⟶ Y) (d) :
      BFlat f d ↔ QP X ∧ Flat f ∧ FibersPureDim f d := by
    rw [MatchFlat.flat,RFlat.qp_iff]
    exact and_congr_right fun _ => ⟨fun h => ⟨h.flat,h.dim⟩,
      fun h => ⟨h.1,h.2,by simp⟩⟩
  have S {X Y : Space k} [QP Y] (f : X ⟶ Y) (d) :
      BSmooth f d ↔ QP X ∧ Smooth f ∧ FibersPureDim f d := by
    rw [MatchFlat.smooth,RFlat.qp_iff]
    exact and_congr_right fun _ => ⟨fun h => ⟨h.smooth_if rfl,h.dim⟩,
      fun h => ⟨h.1.flat,h.2,fun _ => h.1⟩⟩
  have h (X : Space k) [QP X] : LocallyFiniteExpansion (toPt X) :=
    (qfinite _).locallyFiniteType.locallyFiniteExpansion
  exact {
    flat := F
    smooth := S
    etale e := (S ..).mpr ⟨inferInstance,e.smooth,e.fibersPureDim⟩
    flat_pt X d := (F ..).trans (and_congr_right fun _ => by
      rw [and_iff_right (flat_base X),fibersPureDim_toPt_iff (h X)])
    smooth_pt X d := (S ..).trans (and_congr_right fun _ => by
      rw [fibersPureDim_toPt_iff (h X)])
  }

end ChowBuild
end OAI.NumberTheory.Langlands.AG
