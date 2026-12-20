module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Extension and propagation of pencil cuts

* A lex cut is determined from above. In particular the section-test
  definition of `closeCut` recovers a lex cut from cofinal values.
* A flat cut can be compared (for inclusion) to a lex cut at just
  one width.
* A lex cut on a grid extends uniquely (for nonempty grid). For
  flat cuts the extension is flat on the upper hull. For the empty
  grid `closeCut` chooses the ambient full cut.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F G : Pen T C} {X Y : HMat ℕ → C.Cut}
  {u v : HMat ℕ} {D : Set (HMat ℕ)}

/-! ## Propagation -/

section
variable [Steps] [T.Laws]

/-- Section test into a *single* higher width. -/
lemma LexCut.mem_of_maps (h : F.LexCut X) (hd : Domain F.supp F.dom) (ha : F.Act)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v) {x} (hx : x ∈ (F.obj u).full)
    (hm : ∀ s ∈ T.H (v-u), F.map u v s x ∈ X v) : x ∈ X u := by
  have p : F.map u u 1 x ∈ X u := by
    refine hd.walk_down (P := fun w => ∀ s ∈ T.H (w-u), F.map u w s x ∈ X w)
      hu hv hle hm ?_ 1 (T.one_at _)
    intro w hw d hon hs ih s hsw
    obtain ⟨a,b,hp⟩ := T.exists_pencil hs
    have hw' := hd.add_step hw hon hs
    refine detect_iff.mp (h.detect hw hw' hs hp) _ (F.map_mem ..) ?_ ?_
    · rw [ha.map_comp_apply hu hw hw' hsw (hp.left_at _)]
      exact ih _ (T.comp_mem (hp.left_at _) hsw)
    · rw [ha.map_comp_apply hu hw hw' hsw (hp.right_at _)]
      exact ih _ (T.comp_mem (hp.right_at _) hsw)
  rwa [ha.map_one hu, Ob.id_apply hx] at p

/-- Recover an extension from a cofinal set. -/
lemma LexCut.closeCut_eq (h : F.LexCut X) (hd : Domain F.supp F.dom) (ha : F.Act)
    (hD : D ⊆ F.dom) (hc : Cofinal F.supp D) (he : Set.EqOn Y X D) :
    Set.EqOn (F.closeCut D Y) X F.dom := by
  intro u hu
  apply closeCut_char
  intro x
  constructor
  · intro hx
    exact ⟨h.le hu hx, fun v hv s hs => by rw [he hv]; exact h.maps hu (hD hv) hs hx⟩
  · rintro ⟨hx, htest⟩
    obtain ⟨v,hv,_,hle⟩ := hc u (hd.width hu)
    exact h.mem_of_maps hd ha hu (hD hv) hle hx (by rw [← he hv]; exact htest v hv)

lemma Stable.le_down (hx : F.Stable X) (hy : F.LexCut Y)
    (hd : Domain F.supp F.dom) (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hle : u ≤ v) (h : X v ≤ Y v) : X u ≤ Y u := by
  refine hd.walk_down (P := fun w => X w ≤ Y w) hu hv hle h ?_
  intro w hw d hon hs ih
  obtain ⟨s,t,hp⟩ := T.exists_pencil hs
  have hw' := hd.add_step hw hon hs
  exact fun _ hm => Pen.detect_iff.mp (hy.detect hw hw' hs hp) _ (hx.le hw hm)
    (ih (hx.maps hw hw' (hp.left_at _) hm)) (ih (hx.maps hw hw' (hp.right_at _) hm))

lemma Stable.le_cofinal (hx : F.Stable X) (hy : F.LexCut Y)
    (hd : Domain F.supp F.dom) (hD : D ⊆ F.dom) (hc : Cofinal F.supp D)
    (h : ∀ w ∈ D, X w ≤ Y w) :
    ∀ w ∈ F.dom, X w ≤ Y w := by
  intro u hu
  obtain ⟨v,hv,_,hle⟩ := hc u (hd.width hu)
  exact hx.le_down hy hd hu (hD hv) hle (h _ hv)

lemma LexCut.eq_cofinal (hx : F.LexCut X) (hy : F.LexCut Y)
    (hd : Domain F.supp F.dom) (hD : D ⊆ F.dom) (hc : Cofinal F.supp D)
    (h : D.EqOn X Y) : Set.EqOn X Y F.dom :=
  fun _ hu => le_antisymm (hx.le_cofinal hy hd hD hc (fun _ hv => (h hv).le) _ hu)
    (hy.le_cofinal hx hd hD hc (fun _ hv => (h hv).ge) _ hu)

lemma FlatCut.le_up (hx : F.FlatCut X) (hy : F.Stable Y)
    (hd : Domain F.supp F.dom) (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hle : u ≤ v) (h : X u ≤ Y u) : X v ≤ Y v := by
  refine hd.walk (P := fun w => X w ≤ Y w) hu hv hle h ?_
  intro w hw d hon hs ih
  obtain ⟨s,t,hp⟩ := T.exists_pencil hs
  have hw' := hd.add_step hw hon hs
  have hw'' := hd.add_step hw' hon hs
  refine le_trans (generate_iff_row.mp (hx.generate hw hw' hw'' hs hp))
    (le_trans (Arr.map_mono _ (Ob.box_mono _ _ ih ih)) (hy.map_row hw' hw'' hp))

lemma FlatCut.le_all (hx : F.FlatCut X) (hy : F.LexCut Y)
    (hd : Domain F.supp F.dom) (hu : u ∈ F.dom) (h : X u ≤ Y u) :
    ∀ w ∈ F.dom, X w ≤ Y w := by
  intro v hv
  obtain ⟨w,hw,huw,hvw⟩ := hd.exists_upper hu hv
  exact hx.le_down hy hd hv hw hvw (hx.le_up hy.toStable hd hu hw huw h)

lemma FlatCut.eq_all (hx : F.FlatCut X) (hy : F.FlatCut Y)
    (hd : Domain F.supp F.dom) (hu : u ∈ F.dom) (h : X u = Y u) :
    Set.EqOn X Y F.dom :=
  fun _ hv => le_antisymm (hx.le_all hy.toLexCut hd hu h.le _ hv)
    (hy.le_all hx.toLexCut hd hu h.ge _ hv)

namespace HomOn

variable {a : HMat ℕ → C.Arr}

omit [Steps] [T.Laws] in
private lemma map_iff (ha : F.HomOn G a F.dom) (hx : F.Stable X) (hu : u ∈ F.dom) :
    (a u).map (X u) ≤ Y u ↔ X u ≤ (a u).comap (Y u) :=
  Arr.map_le_iff_le_comap (by rw [(ha.on hu).src]; exact hx.le hu)

lemma map_le_cofinal (ha : F.HomOn G a F.dom) (hx : F.Stable X) (hy : G.LexCut Y)
    (hd : Domain F.supp F.dom) (hs : F.dom ⊆ G.dom)
    (hD : D ⊆ F.dom) (hc : Cofinal F.supp D)
    (h : ∀ w ∈ D, (a w).map (X w) ≤ Y w) :
    ∀ w ∈ F.dom, (a w).map (X w) ≤ Y w :=
  fun _ hw => (ha.map_iff hx hw).mpr (hx.le_cofinal (hy.comap hs ha) hd hD hc
    (fun _ hv => (ha.map_iff hx (hD hv)).mp (h _ hv)) _ hw)

lemma map_le_all (ha : F.HomOn G a F.dom) (hx : F.FlatCut X) (hy : G.LexCut Y)
    (hd : Domain F.supp F.dom) (hs : F.dom ⊆ G.dom)
    (hu : u ∈ F.dom) (h : (a u).map (X u) ≤ Y u) :
    ∀ w ∈ F.dom, (a w).map (X w) ≤ Y w :=
  fun _ hw => (ha.map_iff hx.toStable hw).mpr
    (hx.le_all (hy.comap hs ha) hd hu ((ha.map_iff hx.toStable hu).mp h) _ hw)

end HomOn

end

/-! ## Grid tests -/

variable [T.Laws]

lemma LexCut.rawLexCut (h : F.LexCut X) (hg : Grid F.supp F.dom) : F.RawLexCut X where
  toStable := h.toStable
  axes {i} hi := by
    let d := (1 : ℚ) • HMat.diagId {i}
    have hd : d.Step := (HMat.Step.axis i).rat_smul zero_le_one
    obtain ⟨s,t,hp⟩ := T.exists_pencil hd
    exact ⟨1,s,t,one_pos,hp,fun _ hu => h.detect hu (hg.step hu hi zero_le_one) hd hp⟩

lemma FlatCut.rawFlatCut (h : F.FlatCut X) (hg : Grid F.supp F.dom) : F.RawFlatCut X where
  toStable := h.toStable
  axes {i} hi := by
    let d := (1 : ℚ) • HMat.diagId {i}
    have hd : d.Step := (HMat.Step.axis i).rat_smul zero_le_one
    obtain ⟨s,t,hp⟩ := T.exists_pencil hd
    refine ⟨1,s,t,one_pos,hp,fun _ hu => ?_⟩
    have hv := hg.step hu hi zero_le_one
    exact ⟨h.detect hu hv hd hp, h.generate hu hv (hg.step hv hi zero_le_one) hd hp⟩

variable [Laws] [C.Reg]

lemma RawLexCut.sub (h : F.RawLexCut X) (hf : F.RawLex) : (F.sub X).RawLex :=
  { hf.toGrid, hf.toAct.sub h.toStable with
    exists_lex {i} hi := by
      obtain ⟨q,s,t,hq,hp,hx⟩ := h.axes hi
      refine ⟨q,s,t,hq,hp,fun _ hu => ?_⟩
      have hv := hf.step hu hi hq.le
      have hw := hf.step hv hi hq.le
      exact (h.sub_lexAt_iff hu hv hw hp
        (hf.lexAt hu hv hw (hf.on_step hu hv) ((HMat.Step.axis i).rat_smul hq.le) hp)).mpr
        (hx _ hu) }

lemma RawFlatCut.sub (h : F.RawFlatCut X) (hf : F.RawLex) : (F.sub X).RawEx :=
  { hf.toGrid, hf.toAct.sub h.toStable with
    exists_ex {i} hi := by
      obtain ⟨q,s,t,hq,hp,hx⟩ := h.axes hi
      refine ⟨q,s,t,hq,hp,fun _ hu => exAt_iff.mpr ?_⟩
      have hv := hf.step hu hi hq.le
      have hw := hf.step hv hi hq.le
      rw [h.sub_lexAt_iff hu hv hw hp
          (hf.lexAt hu hv hw (hf.on_step hu hv) ((HMat.Step.axis i).rat_smul hq.le) hp),
        h.sub_epi_iff hv hw hp]
      exact hx _ hu }

/-! ## Extension -/

private lemma extend_aux (hf : F.Lex) (hD : D ⊆ F.dom) (hg : Grid F.supp D)
    (hx : (F.over D).RawLexCut X) :
    F.LexCut (F.closeCut D X) ∧
    ((F.over D).RawFlatCut X →
      (F.over (hull F.supp D)).FlatCut (F.closeCut D X)) := by
  by_cases hn : D.Nonempty
  case neg =>
    have he : Set.EqOn F.full (F.closeCut D X) F.dom := by
      intro u hu
      symm
      exact closeCut_char _ fun _ => (and_iff_left_of_imp
        (fun _ v hv => False.elim (hn ⟨v,hv⟩))).symm
    have hl := F.lexCut_full.congr he
    exact ⟨hl, fun _ =>
      { hl.over (hf.hull_subset hD) with
        generate := fun hu => False.elim (hn ⟨_, hu.2.choose_spec.1⟩) }⟩
  -- Extend the submodule to F's domain.
  let H := (F.over D).sub X
  have hr := hf.rawLex.over hD hg
  have hH : H.RawLex := hx.sub hr
  let G := H.fill.over F.dom
  have hG : G.Lex := hH.fill_lex.over hf.subset_all hf.toDomain
  have e : G.EqOn H D := ⟨hH.fill_eqOn.obj, hH.fill_eqOn.map⟩

  -- Extend the inclusion.
  have hc := hg.cofinal hn
  have hi : G.HomOn F (F.incl X) D :=
    ⟨fun hu => by rw [e.obj hu]; exact F.incl_on ..,
     fun hu hv hs => by rw [e.map hu hv hs]; exact hx.incl.natural hu hv hs⟩
  obtain ⟨a, ha', ea⟩ := Laws.hom hG.toAct hf hi (Set.subset_inter hD hD) hc
  have ha : G.HomOn F a F.dom := Set.inter_self F.dom ▸ ha'
  -- It stays mono: test the kernel from above.
  have hm : ∀ u ∈ F.dom, (a u).Mono :=
    fun u hu => bot_unique
      (ha.stable_ker.le_cofinal hG.toSeparated.lexCut_bot hG.toDomain hD hc
        (fun _ hw => by rw [ea hw]; exact (F.mono_incl ..).ker.le) u hu)
  -- Hence its image provides a lex extension.
  have hl := ha.lexCut_im_of_mono hm hG hf (fun _ hu => hu)
  have he := hl.closeCut_eq hf.toDomain hf.toAct hD hc
    (Y := X) (fun _ hu => by dsimp only; rw [ea hu]; exact (hx.im_incl hu).symm)
  refine ⟨hl.congr he.symm, fun hflat => ?_⟩

  -- For a raw flat cut the submodule extension is ex on the hull.
  have hs := hf.hull_subset hD
  have hg' : H.up.Ex := (hflat.sub hr).up_ex
  have ht : H.up.HomOn (F.over (hull F.supp D)) a (hull F.supp D) :=
    ⟨fun hw => ha.on (hs hw), fun hu hv => ha.natural (hs hu) (hs hv)⟩
  exact (ht.flatCut_im_of_lexCut hg' (fun _ hw => hw) (hl.over hs)).congr (he.symm.mono hs)

lemma RawLexCut.closeCut (h : (F.over D).RawLexCut X) (hf : F.Lex)
    (hD : D ⊆ F.dom) (hg : Grid F.supp D) : F.LexCut (F.closeCut D X) :=
  (extend_aux hf hD hg h).1

lemma RawFlatCut.closeCut (h : (F.over D).RawFlatCut X) (hf : F.Lex)
    (hD : D ⊆ F.dom) (hg : Grid F.supp D) :
    (F.over (hull F.supp D)).FlatCut (F.closeCut D X) :=
  (extend_aux hf hD hg h.toRawLexCut).2 h

lemma RawLex.rawLexCut_iff (hf : F.RawLex) (hx : F.Stable X) :
    F.RawLexCut X ↔ (F.sub X).RawLex := by
  refine ⟨fun h => h.sub hf, fun h => { hx with axes := ?_ }⟩
  intro i hi
  obtain ⟨q,s,t,hq,hp,he⟩ := h.exists_lex hi
  refine ⟨q,s,t,hq,hp,fun _ hu => ?_⟩
  have hv := hf.step hu hi hq.le
  have hw := hf.step hv hi hq.le
  exact (hx.sub_lexAt_iff hu hv hw hp
    (hf.lexAt hu hv hw (hf.on_step hu hv) ((HMat.Step.axis i).rat_smul hq.le) hp)).mp
    (he _ hu)

lemma RawLex.rawFlatCut_iff (hf : F.RawLex) (hx : F.Stable X) :
    F.RawFlatCut X ↔ (F.sub X).RawEx := by
  refine ⟨fun h => h.sub hf, fun h => { hx with axes := ?_ }⟩
  intro i hi
  obtain ⟨q,s,t,hq,hp,he⟩ := h.exists_ex hi
  refine ⟨q,s,t,hq,hp,fun _ hu => ?_⟩
  have hv := hf.step hu hi hq.le
  have hw := hf.step hv hi hq.le
  exact ⟨(hx.sub_lexAt_iff hu hv hw hp
      (hf.lexAt hu hv hw (hf.on_step hu hv) ((HMat.Step.axis i).rat_smul hq.le) hp)).mp
      (he _ hu).lexAt,
    (hx.sub_epi_iff hv hw hp).mp (he _ hu).epi⟩

private lemma extend_fill_aux (hf : F.RawLex) (hx : F.RawLexCut X) :
    let Y := F.fill.closeCut F.dom X
    Set.EqOn Y X F.dom ∧ F.fill.LexCut Y ∧ (F.RawFlatCut X → F.up.FlatCut Y) := by
  have hd : F.dom ⊆ F.fill.dom := hf.subset_all
  let G := F.fill.over F.dom
  have e : G.EqOn F G.dom := ⟨hf.fill_eqOn.obj, hf.fill_eqOn.map⟩
  have hg : G.RawLex := e.rawLex_congr hf rfl rfl
  have h : G.Stable X := hx.toStable.change (fun _ hu => hu) e.symm
  have es : (G.sub X).EqOn (F.sub X) (G.sub X).dom := e.sub (fun _ _ => rfl)
  have hl := (hg.rawLexCut_iff h).mpr (es.rawLex_congr (hx.sub hf) rfl rfl)
  obtain ⟨hl',hf'⟩ := extend_aux hf.fill_lex hd hf.toGrid hl
  exact ⟨fun _ => Stable.closeCut_apply h hf.fill_lex.toAct hd, hl',
    fun hx' => hf' ((hg.rawFlatCut_iff h).mpr (es.rawEx_congr (hx'.sub hf) rfl rfl))⟩

lemma RawLexCut.closeCut_eq (h : F.RawLexCut X) (hf : F.RawLex) :
    Set.EqOn (F.fill.closeCut F.dom X) X F.dom :=
  (extend_fill_aux hf h).1

lemma RawLexCut.closeCut_fill (h : F.RawLexCut X) (hf : F.RawLex) :
    F.fill.LexCut (F.fill.closeCut F.dom X) :=
  (extend_fill_aux hf h).2.1

lemma RawFlatCut.closeCut_up (h : F.RawFlatCut X) (hf : F.RawLex) :
    F.up.FlatCut (F.up.closeCut F.dom X) :=
  (extend_fill_aux hf h.toRawLexCut).2.2 h

/-- The raw pencil test suffices on a grid. -/
lemma RawLexCut.lexCut (h : F.RawLexCut X) (hf : F.RawLex) :
    F.LexCut X :=
  ((h.closeCut_fill hf).change hf.subset_all hf.fill_eqOn).congr (h.closeCut_eq hf)

/-- The raw pencil test suffices on a grid. -/
lemma RawFlatCut.flatCut (h : F.RawFlatCut X) (hf : F.RawLex) :
    F.FlatCut X :=
  ((h.closeCut_up hf).change hf.subset_up hf.up_eqOn).congr (h.toRawLexCut.closeCut_eq hf)

lemma RawLex.lexCut_iff (hf : F.RawLex) (hx : F.Stable X) :
    F.LexCut X ↔ (F.sub X).RawLex := by
  rw [← hf.rawLexCut_iff hx]
  exact ⟨fun h => h.rawLexCut hf.toGrid, fun h => h.lexCut hf⟩

lemma RawLex.flatCut_iff (hf : F.RawLex) (hx : F.Stable X) :
    F.FlatCut X ↔ (F.sub X).RawEx := by
  rw [← hf.rawFlatCut_iff hx]
  exact ⟨fun h => h.rawFlatCut hf.toGrid, fun h => h.flatCut hf⟩

/-- For a lex cut, flatness on the hull of a grid can be tested
on the grid. -/
lemma LexCut.flatCut_hull (hx : F.LexCut X) (hf : F.Lex) (hD : D ⊆ F.dom)
    (hg : Grid F.supp D) (h : (F.over D).RawFlatCut X) :
    (F.over (hull F.supp D)).FlatCut X := by
  apply (h.closeCut hf hD hg).congr
  intro u hu
  obtain ⟨v,hv,_⟩ := hu.2
  exact hx.closeCut_eq hf.toDomain hf.toAct hD (hg.cofinal ⟨v,hv⟩)
    (fun _ _ => rfl) (hf.hull_subset hD hu)

lemma LexCut.flatCut_of_grid (hx : F.LexCut X) (hf : F.Lex)
    (hg : Grid F.supp D) (hd : hull F.supp D = F.dom)
    (h : (F.over D).RawFlatCut X) : F.FlatCut X := by
  have hD : D ⊆ F.dom := hd ▸ hg.subset_hull
  have := hx.flatCut_hull hf hD hg h
  rw [hd] at this
  exact this

end OAI.NumberTheory.BSD.RADCOM.Pen
