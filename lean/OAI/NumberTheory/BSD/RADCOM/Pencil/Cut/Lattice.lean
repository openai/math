module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Images, intersections, sums
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet} {F G : Pen T C}
variable {X Y : HMat ℕ → C.Cut} {a : HMat ℕ → C.Arr}

lemma FlatCut.sup_of_lex (hx : F.FlatCut X) (hy : F.FlatCut Y)
    (h : F.LexCut (X ⊔ Y)) : F.FlatCut (X ⊔ Y) where
  toLexCut := h
  generate hu hv hw hd hp := (hx.generate hu hv hw hd hp).sup (hy.generate hu hv hw hd hp)

lemma FlatCut.map_of_lex (hx : F.FlatCut X) (ha : F.HomOn G a G.dom)
    (hd : G.dom ⊆ F.dom) (h : G.LexCut (fun u => (a u).map (X u))) :
    G.FlatCut (fun u => (a u).map (X u)) where
  toLexCut := h
  generate hu hv hw hs hp :=
    (hx.generate (hd hu) (hd hv) (hd hw) hs hp).map ha hv hw (hp.left_at _) (hp.right_at _)

/-! ## Epi carrying a cut above kernel -/

lemma LexCut.map_of_epi (hx : F.LexCut X) (ha : F.HomOn G a G.dom)
    (hd : G.dom ⊆ F.dom) (he : ∀ u ∈ G.dom, (a u).Epi)
    (hle : ∀ u ∈ G.dom, (a u).ker ≤ X u) :
    G.LexCut (fun u => (a u).map (X u)) where
  toStable := hx.toStable.map hd ha
  detect {u d s t} hu hv hs hp := by
    rw [detect_iff]
    intro y hy hs' ht'
    rw [← ha.tgt hu] at hy
    obtain ⟨x,hx',rfl⟩ := (he u hu).surj hy
    rw [ha.src hu] at hx'
    have lift {s : T.A} (h : s ∈ T.H (u+d-u))
        (h' : G.map u (u+d) s (a u x) ∈ (a (u+d)).map (X (u+d))) :
        F.map u (u+d) s x ∈ X (u+d) := by
      rw [ha.natural_apply hu hv h] at h'
      have hh := Arr.mem_comap.mpr
        ⟨by rw [ha.src hv]; exact (F.map_on ..).apply_mem _, h'⟩
      rwa [Arr.comap_map, ha.src hv, inf_eq_left.mpr (hx.le (hd hv)),
        sup_eq_right.mpr (hle _ hv)] at hh
    exact Arr.mem_map_of_mem _ ((detect_iff.mp (hx.detect (hd hu) (hd hv) hs hp))
      _ hx' (lift (hp.left_at _) hs') (lift (hp.right_at _) ht'))

lemma FlatCut.map_of_epi (hx : F.FlatCut X) (ha : F.HomOn G a G.dom)
    (hd : G.dom ⊆ F.dom) (he : ∀ u ∈ G.dom, (a u).Epi)
    (hle : ∀ u ∈ G.dom, (a u).ker ≤ X u) :
    G.FlatCut (fun u => (a u).map (X u)) :=
  hx.map_of_lex ha hd (hx.toLexCut.map_of_epi ha hd he hle)

lemma LexCut.map_proj [C.Coker] (hx : F.LexCut X) (hy : F.Stable Y)
    (hle : ∀ u ∈ F.dom, Y u ≤ X u) :
    (F.quot Y).LexCut (fun u => (F.proj Y u).map (X u)) :=
  hx.map_of_epi hy.proj (fun _ hu => hu) (fun _ _ => F.epi_proj ..)
    (fun _ hu => by rw [hy.ker_proj hu]; exact hle _ hu)

lemma FlatCut.map_proj [C.Coker] (hx : F.FlatCut X) (hy : F.Stable Y)
    (hle : ∀ u ∈ F.dom, Y u ≤ X u) :
    (F.quot Y).FlatCut (fun u => (F.proj Y u).map (X u)) :=
  hx.map_of_lex hy.proj (fun _ hu => hu) (hx.toLexCut.map_proj hy hle)

lemma FlatCut.comap_of_epi (hy : G.FlatCut Y) (ha : F.HomOn G a F.dom)
    (hd : F.dom ⊆ G.dom) (he : ∀ u ∈ F.dom, (a u).Epi)
    (hk : F.FlatCut (fun u => (a u).ker)) :
    F.FlatCut (fun u => (a u).comap (Y u)) where
  toLexCut := hy.toLexCut.comap hd ha
  generate {u d s t} hu hv hw hs hp := by
    let Z := (a (u+d)).comap (Y (u+d))
    let V := (F.map (u+d) (u+d+d) s).map Z ⊔ (F.map (u+d) (u+d+d) t).map Z
    have him : Y (u+d+d) ≤ (a (u+d+d)).map V := by
      unfold V Z
      rw [Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
        ← ha.natural hv hw (hp.left_at _), ← ha.natural hv hw (hp.right_at _),
        Arr.map_comp, Arr.map_comp, (he _ hv).map_comap]
      · exact hy.generate (hd hu) (hd hv) (hd hw) hs hp
      · rw [ha.tgt hv]; exact hy.le (hd hv)
    have hker : (a (u+d+d)).ker ≤ V := (hk.generate hu hv hw hs hp).trans
      (sup_le_sup (Arr.map_mono _ (Arr.comap_mono _ bot_le)) (Arr.map_mono _ (Arr.comap_mono _ bot_le)))
    apply le_trans (Arr.comap_mono _ him)
    rw [Arr.comap_map]
    exact sup_le hker inf_le_left

lemma FlatCut.comap_proj [C.Coker] (hx : (F.quot Y).FlatCut X) (hy : F.FlatCut Y) :
    F.FlatCut (fun u => (F.proj Y u).comap (X u)) :=
  hx.comap_of_epi hy.proj (fun _ hu => hu) (fun _ _ => F.epi_proj ..)
    (hy.congr fun _ hu => (hy.ker_proj hu).symm)

/-! ## Images into a lex module -/

section
variable [T.BasicLaws]

section
variable [C.Reg]

lemma LexCut.map_of_mono (hx : F.LexCut X) (ha : F.HomOn G a G.dom)
    (hf : F.Lex) (hg : G.Lex) (hd : G.dom ⊆ F.dom) (hm : ∀ u ∈ G.dom, (a u).Mono) :
    G.LexCut (fun u => (a u).map (X u)) :=
  ((ha.comp (hx.incl.mono hd)).lexCut_im_of_mono
    (fun _ hu => (hm _ hu).comp (F.mono_incl ..) (by rw [tgt_incl, ha.src hu]))
    (hx.sub hf) hg hd).congr fun _ hu => by dsimp only; rw [Arr.im_comp, hx.im_incl (hd hu)]

lemma FlatCut.map_of_mono (hx : F.FlatCut X) (ha : F.HomOn G a G.dom)
    (hf : F.Lex) (hg : G.Lex) (hd : G.dom ⊆ F.dom) (hm : ∀ u ∈ G.dom, (a u).Mono) :
    G.FlatCut (fun u => (a u).map (X u)) :=
  hx.map_of_lex ha hd (hx.toLexCut.map_of_mono ha hf hg hd hm)

lemma LexCut.map_incl (hx : (F.sub Y).LexCut X) (hy : F.LexCut Y) (hf : F.Lex) :
    F.LexCut (fun u => (F.incl Y u).map (X u)) :=
  hx.map_of_mono hy.incl (hy.sub hf) hf (fun _ hu => hu) (fun _ _ => F.mono_incl ..)

lemma FlatCut.map_incl (hx : (F.sub Y).FlatCut X) (hy : F.LexCut Y) (hf : F.Lex) :
    F.FlatCut (fun u => (F.incl Y u).map (X u)) :=
  hx.map_of_mono hy.incl (hy.sub hf) hf (fun _ hu => hu) (fun _ _ => F.mono_incl ..)

lemma FlatCut.inf_ker (hx : F.FlatCut X) (ha : F.HomOn G a F.dom)
    (hf : F.Lex) (hg : G.Lex) (hd : F.dom ⊆ G.dom)
    (hi : (G.over F.dom).LexCut (fun u => (a u).map (X u))) :
    F.FlatCut (fun u => X u ⊓ (a u).ker) := by
  refine (((ha.comp hx.incl).flatCut_ker (hx.sub hf) hg hd
    (hi.congr fun _ hu => by dsimp only; rw [Arr.im_comp, hx.im_incl hu])).map_incl
    hx.toLexCut hf).congr ?_
  intro u hu
  dsimp only
  rw [Arr.ker_comp (by rw [tgt_incl, ha.src hu]), Arr.map_comap, hx.im_incl hu]

lemma LexCut.map_of_inf_ker (hx : F.LexCut X) (ha : F.HomOn G a G.dom)
    (hf : F.Lex) (hg : G.Lex) (hd : G.dom ⊆ F.dom)
    (hk : (F.over G.dom).FlatCut (fun u => X u ⊓ (a u).ker)) :
    G.LexCut (fun u => (a u).map (X u)) := by
  refine ((ha.comp (hx.incl.mono hd)).lexCut_im (hx.sub hf) hg hd ?_).congr
    (fun _ hu => by dsimp only; rw [Arr.im_comp, hx.im_incl (hd hu)])
  refine (hk.comap_incl (hx.over hd).toStable (fun _ _ => inf_le_left)).congr ?_
  intro u hu
  change (F.incl X u).comap (X u ⊓ (a u).ker) = _
  dsimp only
  rw [Arr.ker_comp (by rw [tgt_incl, ha.src hu]), Arr.comap_inf,
    ← hx.im_incl (hd hu), Arr.comap_im, inf_eq_right.mpr (Arr.comap_le_full ..)]

lemma FlatCut.map_of_inf_ker (hx : F.FlatCut X) (ha : F.HomOn G a G.dom)
    (hf : F.Lex) (hg : G.Lex) (hd : G.dom ⊆ F.dom)
    (hk : (F.over G.dom).FlatCut (fun u => X u ⊓ (a u).ker)) :
    G.FlatCut (fun u => (a u).map (X u)) :=
  hx.map_of_lex ha hd (hx.toLexCut.map_of_inf_ker ha hf hg hd hk)

end

/-! ## Intersections and sums -/

variable [C.Ab]

lemma FlatCut.inf_of_sup (hx : F.FlatCut X) (hy : F.FlatCut Y)
    (hf : F.Lex) (h : F.LexCut (X ⊔ Y)) : F.FlatCut (X ⊓ Y) := by
  refine (hx.inf_ker hy.proj hf (hy.quot_lex hf) (fun _ hu => hu) ?_).congr
    (fun _ hu => by dsimp only; rw [hy.ker_proj hu]; rfl)
  refine (h.map_proj hy.toStable (fun _ _ => le_sup_right)).congr ?_
  intro u hu
  change (F.proj Y u).map (X u ⊔ Y u) = (F.proj Y u).map (X u)
  rw [Arr.map_sup, ← hy.ker_proj hu, Arr.map_ker, sup_bot_eq]

lemma LexCut.sup_of_inf (hx : F.LexCut X) (hy : F.FlatCut Y)
    (hf : F.Lex) (h : F.FlatCut (X ⊓ Y)) : F.LexCut (X ⊔ Y) := by
  have hi := hx.map_of_inf_ker hy.proj hf (hy.quot_lex hf) (fun _ hu => hu)
    (h.congr fun _ hu => by rw [hy.ker_proj hu]; rfl)
  refine (hi.comap (F := F) (fun _ hu => hu) hy.proj).congr ?_
  intro u hu
  dsimp only
  rw [Arr.comap_map, src_proj, hy.ker_proj hu, inf_eq_left.mpr (hx.le hu), sup_comm]
  rfl

lemma FlatCut.sup_of_inf (hx : F.FlatCut X) (hy : F.FlatCut Y)
    (hf : F.Lex) (h : F.FlatCut (X ⊓ Y)) : F.FlatCut (X ⊔ Y) :=
  hx.sup_of_lex hy (hx.toLexCut.sup_of_inf hy hf h)

end

/-! ## Factoring transformations -/

variable {H : Pen T C} {D : Set (HMat ℕ)} {b : HMat ℕ → C.Arr}

namespace HomOn

lemma of_mono_comp (hb : G.HomOn H b D) (hm : ∀ u ∈ D, (b u).Mono)
    (ha : ∀ u ∈ D, a u :ₒ F.obj u ⟶ G.obj u)
    (hc : F.HomOn H (fun u => b u ⊚ a u) D) : F.HomOn G a D where
  on hu := ha _ hu
  natural hu hv hs := by
    have := hb.on hu
    have := hb.on hv
    apply (hm _ hv).cancel (by wt) (by wt)
    rw [← Arr.comp_assoc, ← hb.natural hu hv hs, Arr.comp_assoc,
      ← Arr.comp_assoc _ _ (F.map _ _ _)]
    exact hc.natural hu hv hs

lemma of_comp_epi (ha : F.HomOn G a D) (he : ∀ u ∈ D, (a u).Epi)
    (hb : ∀ u ∈ D, b u :ₒ G.obj u ⟶ H.obj u)
    (hc : F.HomOn H (fun u => b u ⊚ a u) D) : G.HomOn H b D where
  on hu := hb _ hu
  natural hu hv hs := by
    have := ha.on hu
    apply (he _ hu).cancel (by wt) (by wt)
    rw [Arr.comp_assoc, Arr.comp_assoc, ha.natural hu hv hs,
      ← Arr.comp_assoc _ _ (F.map _ _ _)]
    exact hc.natural hu hv hs

lemma into (ha : F.HomOn H a D) (hb : G.HomOn H b D) (hm : ∀ u ∈ D, (b u).Mono)
    (hle : ∀ u ∈ D, (a u).im ≤ (b u).im) :
    F.HomOn G (fun u => (a u).into (b u)) D :=
  hb.of_mono_comp hm (fun _ hu => by simp [ha.src hu, hb.src hu]) (ha.congr fun u hu =>
    (Arr.comp_into (hm u hu) (by rw [ha.tgt hu, hb.tgt hu]) (hle u hu)).symm)

lemma outOf (hb : F.HomOn H b D) (ha : F.HomOn G a D) (he : ∀ u ∈ D, (a u).Epi)
    (hle : ∀ u ∈ D, (a u).ker ≤ (b u).ker) :
    G.HomOn H (fun u => (b u).outOf (a u)) D :=
  ha.of_comp_epi he (fun _ hu => by simp [ha.tgt hu, hb.tgt hu]) (hb.congr fun u hu =>
    (Arr.outOf_comp (he u hu) (by rw [ha.src hu, hb.src hu]) (hle u hu)).symm)

lemma iso_into (ha : F.HomOn H a D) (hb : G.HomOn H b D)
    (ma : ∀ u ∈ D, (a u).Mono) (mb : ∀ u ∈ D, (b u).Mono)
    (h : ∀ u ∈ D, (a u).im = (b u).im) :
    F.IsoOn G (fun u => (a u).into (b u)) D where
  toHomOn := ha.into hb mb (fun _ hu => (h _ hu).le)
  isIso hu := Arr.iso_into (ma _ hu) (mb _ hu) (by rw [ha.tgt hu, hb.tgt hu]) (h _ hu)

lemma iso_outOf (hb : F.HomOn H b D) (ha : F.HomOn G a D)
    (eb : ∀ u ∈ D, (b u).Epi) (ea : ∀ u ∈ D, (a u).Epi)
    (h : ∀ u ∈ D, (b u).ker = (a u).ker) :
    G.IsoOn H (fun u => (b u).outOf (a u)) D where
  toHomOn := hb.outOf ha ea (fun _ hu => (h _ hu).ge)
  isIso hu := Arr.iso_outOf (eb _ hu) (ea _ hu) (by rw [ha.src hu, hb.src hu]) (h _ hu)

end HomOn

/-! ## The two short exact sequences of a cell -/

variable [C.Ab] {u : HMat ℕ}

section
variable (F X Y)

@[expose] def subTo (u) := (F.incl X u).into (F.incl Y u)

@[expose] def quotTo (u) := (F.proj Y u).outOf (F.proj X u)

@[expose] def cellIncl (u) := (F.proj X u ⊚ F.incl Y u).outOf (F.cls X Y u)

end

namespace Stable

variable (hx : F.Stable X) (hy : F.Stable Y)

include hx in
lemma shortExact (hu : u ∈ F.dom) : ShortExact (F.incl X u) (F.proj X u) :=
  ⟨⟨by simp, by rw [hx.im_incl hu, hx.ker_proj hu]⟩, F.mono_incl .., F.epi_proj ..⟩

include hx hy

section
variable (hle : ∀ u ∈ F.dom, X u ≤ Y u)
include hle

private lemma iLe (hu : u ∈ F.dom) : (F.incl X u).im ≤ (F.incl Y u).im := by
  rw [hx.im_incl hu, hy.im_incl hu]
  exact hle _ hu

private lemma pLe (hu : u ∈ F.dom) : (F.proj X u).ker ≤ (F.proj Y u).ker := by
  rw [hx.ker_proj hu, hy.ker_proj hu]
  exact hle _ hu

lemma subTo : (F.sub X).HomOn (F.sub Y) (F.subTo X Y) F.dom :=
  hx.incl.into hy.incl (fun _ _ => F.mono_incl ..) (fun _ hu => hx.iLe hy hle hu)

lemma incl_subTo (hu : u ∈ F.dom) :
    F.incl Y u ⊚ F.subTo X Y u = F.incl X u :=
  Arr.comp_into (F.mono_incl ..) (by simp) (hx.iLe hy hle hu)

lemma mono_subTo (hu : u ∈ F.dom) : (F.subTo X Y u).Mono :=
  Arr.mono_into (F.mono_incl ..) (F.mono_incl ..) (by simp) (hx.iLe hy hle hu)

lemma im_subTo (hu : u ∈ F.dom) :
    (F.subTo X Y u).im = (F.incl Y u).comap (X u) := by
  rw [← hx.im_incl hu]
  exact Arr.im_into (F.mono_incl ..) (by simp) (hx.iLe hy hle hu)

lemma quotTo : (F.quot X).HomOn (F.quot Y) (F.quotTo X Y) F.dom :=
  hy.proj.outOf hx.proj (fun _ _ => F.epi_proj ..) (fun _ hu => hx.pLe hy hle hu)

lemma quotTo_proj (hu : u ∈ F.dom) :
    F.quotTo X Y u ⊚ F.proj X u = F.proj Y u :=
  Arr.outOf_comp (F.epi_proj ..) (by simp) (hx.pLe hy hle hu)

lemma epi_quotTo (hu : u ∈ F.dom) : (F.quotTo X Y u).Epi :=
  Arr.epi_outOf (F.epi_proj ..) (F.epi_proj ..) (by simp) (hx.pLe hy hle hu)

lemma ker_quotTo (hu : u ∈ F.dom) :
    (F.quotTo X Y u).ker = (F.proj X u).map (Y u) := by
  rw [← hy.ker_proj hu]
  exact Arr.ker_outOf (F.epi_proj ..) (by simp) (hx.pLe hy hle hu)

end

omit hy in
private lemma cellIncl_aux (hu : u ∈ F.dom) :
    (F.proj X u ⊚ F.incl Y u).ker = (F.cls X Y u).ker := by
  rw [Arr.ker_comp (by simp), hx.ker_proj hu, ker_cls]

lemma cellIncl : (F.cell X Y).HomOn (F.quot X) (F.cellIncl X Y) F.dom :=
  ((hx.proj.comp hy.incl).outOf (hx.cls hy))
    (fun _ _ => F.epi_cls ..) (fun _ hu => (hx.cellIncl_aux hu).ge)

omit hy in
lemma cellIncl_cls (Y) (hu : u ∈ F.dom) :
    F.cellIncl X Y u ⊚ F.cls X Y u = F.proj X u ⊚ F.incl Y u :=
  Arr.outOf_comp (F.epi_cls ..) (by simp) (hx.cellIncl_aux hu).ge

omit hy in
lemma mono_cellIncl (Y) (hu : u ∈ F.dom) : (F.cellIncl X Y u).Mono :=
  Arr.mono_outOf (F.epi_cls ..) (by simp) (hx.cellIncl_aux hu)

lemma im_cellIncl (hu : u ∈ F.dom) :
    (F.cellIncl X Y u).im = (F.proj X u).map (Y u) := by
  rw [← hy.im_incl hu, ← Arr.im_comp]
  exact Arr.im_outOf (F.epi_cls ..) (by simp) (hx.cellIncl_aux hu).ge

lemma ses_cls (hu : u ∈ F.dom) :
    ShortExact (F.subTo (X ⊓ Y) Y u) (F.cls X Y u) := by
  have hk := hx.inf hy
  have hle : ∀ u ∈ F.dom, (X ⊓ Y) u ≤ Y u := fun _ _ => inf_le_right
  refine ⟨⟨?_,?_⟩, hk.mono_subTo hy hle hu, F.epi_cls ..⟩
  · rw [(hk.subTo hy hle).tgt hu, src_cls]
  · rw [hk.im_subTo hy hle hu, ker_cls, Pi.inf_apply, Arr.comap_inf,
      ← hy.im_incl hu, Arr.comap_im, inf_eq_left.mpr (Arr.comap_le_full ..)]

lemma ses_cellIncl (hu : u ∈ F.dom) :
    ShortExact (F.cellIncl X Y u) (F.quotTo X (X ⊔ Y) u) := by
  have hk := hx.sup hy
  have hle : ∀ u ∈ F.dom, X u ≤ (X ⊔ Y) u := fun _ _ => le_sup_left
  refine ⟨⟨?_,?_⟩, hx.mono_cellIncl Y hu, hx.epi_quotTo hk hle hu⟩
  · rw [(hx.cellIncl hy).tgt hu, (hx.quotTo hk hle).src hu]
  · rw [hx.im_cellIncl hy hu, hx.ker_quotTo hk hle hu, Pi.sup_apply,
      Arr.map_sup, ← hx.ker_proj hu, Arr.map_ker, bot_sup_eq]

lemma ses_cls_of_le (hle : ∀ u ∈ F.dom, X u ≤ Y u) (hu : u ∈ F.dom) :
    ShortExact (F.subTo X Y u) (F.cls X Y u) :=
  ⟨⟨by rw [(hx.subTo hy hle).tgt hu, src_cls], by rw [hx.im_subTo hy hle hu, ker_cls]⟩,
    hx.mono_subTo hy hle hu, F.epi_cls ..⟩

lemma ses_cellIncl_of_le (hle : ∀ u ∈ F.dom, X u ≤ Y u) (hu : u ∈ F.dom) :
    ShortExact (F.cellIncl X Y u) (F.quotTo X Y u) :=
  ⟨⟨by rw [(hx.cellIncl hy).tgt hu, (hx.quotTo hy hle).src hu],
    by rw [hx.im_cellIncl hy hu, hx.ker_quotTo hy hle hu]⟩,
    hx.mono_cellIncl Y hu, hx.epi_quotTo hy hle hu⟩

omit hx in
lemma cell_inf (X : HMat ℕ → C.Cut) : (F.cell (X ⊓ Y) Y).EqOn (F.cell X Y) F.dom :=
  (EqOn.refl _ _).quot (fun u hu => by
    rw [Pi.inf_apply, Arr.comap_inf, ← hy.im_incl hu, Arr.comap_im,
      inf_eq_left.mpr (Arr.comap_le_full ..)])

lemma cell_sup :
    (F.cell X Y).IsoOn (F.cell X (X ⊔ Y))
      (fun u => (F.cellIncl X Y u).into (F.cellIncl X (X ⊔ Y) u)) F.dom :=
  (hx.cellIncl hy).iso_into (hx.cellIncl (hx.sup hy))
    (fun _ hu => hx.mono_cellIncl _ hu)
    (fun _ hu => hx.mono_cellIncl _ hu) (fun _ hu => by
      rw [hx.im_cellIncl hy hu, hx.im_cellIncl (hx.sup hy) hu, Pi.sup_apply,
        Arr.map_sup, ← hx.ker_proj hu, Arr.map_ker, bot_sup_eq])

end Stable
end OAI.NumberTheory.BSD.RADCOM.Pen
