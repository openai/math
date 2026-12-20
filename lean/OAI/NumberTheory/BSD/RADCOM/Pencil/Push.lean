module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Applying functors

* `Act.push`, `Linear.push`, `Lex.push`, `Ex.push`, ..., and
  total functor variants `.pushT`.
* Preservation of a pencil when the functor takes its column–row pair
  to a left exact or short exact pair, via the addator.
* Reflection: `push_act`, ..., `push_ex`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Sheet.Arr

theorem Iso.exact_slide {C : Sheet} {f a g : C.Arr}
    (h : a.Iso) (m : f.tgt = a.src) (n : a.tgt = g.src) :
    Exact (a ⊚ f) g ↔ Exact f (g ⊚ a) := by
  constructor
  · intro e
    refine ⟨m, ?_⟩
    rw [ker_comp n, ← e.eq, im_comp, h.mono.comap_map (by wt)]
  · intro e
    refine ⟨n, ?_⟩
    rw [im_comp, e.eq, ker_comp n, h.epi.map_comap (by wt)]

end Sheet.Arr

namespace Pen

open Sheet Arr

variable {T : Tower} {C D : Sheet}
variable {F G : Pen T C} (L : C.Map D)
variable {u d : HMat ℕ} {s t : T.A}
variable {a : HMat ℕ → C.Arr} {R : Set (HMat ℕ)}

section
variable (F)

theorem all_dom [L.Total] : F.All L.Dom :=
  fun _ _ => L.dom_all _

@[simp] theorem push_supp : (F.push L).supp = F.supp := rfl
@[simp] theorem push_dom : (F.push L).dom = F.dom := rfl
@[simp, wt] theorem push_obj (u) : (F.push L).obj u = L.ob (F.obj u) := rfl
@[simp] theorem push_map (u v : HMat ℕ) (s : T.A) : (F.push L).map u v s = L.arr (F.map u v s) := rfl

theorem push_over (R) : (F.push L).over R = (F.over R).push L := rfl

theorem push_slice (S b) : (F.push L).slice S b = (F.slice S b).push L := rfl

theorem push_shift (b) : (F.push L).shift b = (F.shift b).push L := rfl

theorem push_pull (S P b) : (F.push L).pull S P b = (F.pull S P b).push L := rfl

theorem push_push {E : Sheet} (K : D.Map E) :
    (F.push L).push K = F.push (K.comp L) := rfl

end

theorem EqOn.push (h : F.EqOn G R) : (F.push L).EqOn (G.push L) R where
  obj hu := congrArg L.ob (h.obj hu)
  map hu hv hs := congrArg L.arr (h.map hu hv hs)

theorem HomOn.push (h : F.HomOn G a R) (hf : ∀ u ∈ R, L.Dom (F.obj u))
    (hg : ∀ u ∈ R, L.Dom (G.obj u)) :
    (F.push L).HomOn (G.push L) (fun u => L.arr (a u)) R where
  on hu := L.arr_on (h.on hu)
  natural hu hv hs := by
    have := h.on hu
    have := h.on hv
    rwₒ [push_map, push_map, ← L.arr_comp, ← L.arr_comp, h.natural hu hv hs]

theorem IsoOn.push (h : F.IsoOn G a R) (hf : ∀ u ∈ R, L.Dom (F.obj u)) :
    (F.push L).IsoOn (G.push L) (fun u => L.arr (a u)) R := by
  have hs u (hu : u ∈ R) : L.Dom (a u).src := (h.src hu).symm ▸ hf _ hu
  have hg u (hu : u ∈ R) : L.Dom (G.obj u) := (h.tgt hu) ▸ L.dom_iso (h.isIso hu) (hs u hu)
  exact ⟨h.toHomOn.push L hf hg, fun hu => L.iso_arr (h.isIso hu) (hs _ hu)⟩

theorem Hom.push (h : F.Hom G a) (hf : F.All L.Dom) (hg : G.All L.Dom) :
    (F.push L).Hom (G.push L) (fun u => L.arr (a u)) :=
  HomOn.push L h (fun _ hu => hf hu.1) (fun _ hu => hg hu.2)

theorem Iso.push (h : F.Iso G a) (hf : F.All L.Dom) :
    (F.push L).Iso (G.push L) (fun u => L.arr (a u)) :=
  IsoOn.push L h (fun _ hu => hf hu.1)

theorem Act.push (h : F.Act) (hf : F.All L.Dom) : (F.push L).Act := by
  unfold All at hf
  exact {
    width := h.width
    map_one hu := by rwₒ [push_map, h.map_one hu, L.arr_id (hf hu), push_obj]
    map_add hu hv hs ht := by
      rw [push_dom] at hu hv
      rwₒ [push_map, push_map, push_map, h.map_add hu hv hs ht, L.arr_add]
    map_comp hu hv hw hs ht := by
      rw [push_dom] at hu hv hw
      rwₒ [push_map, push_map, push_map, ← h.map_comp hu hv hw hs ht, L.arr_comp] }

theorem Linear.push [C.Linear KB] [D.Linear KB] [L.Linear KB]
    (h : F.Linear) (hf : F.All L.Dom) : (F.push L).Linear where
  map_sca hu q := by
    rw [push_map, h.map_sca hu]
    exact Map.Linear.sca _ (hf hu) q

/-! ## Sliding the addator across a pencil -/

theorem push_col (hu : L.Dom (F.obj u)) (hv : L.Dom (F.obj (u+d))) :
    (F.push L).col u d s t = L.addator (F.obj (u+d)) (F.obj (u+d)) ⊚ L.arr (F.col u d s t) := by
  rwₒ [col, col, push_map, push_map, ← L.addator_pair, tgt_map, tgt_map]

theorem push_row_addator (hv : L.Dom (F.obj (u+d))) (hw : L.Dom (F.obj (u+d+d))) :
    (F.push L).row u d s t ⊚ L.addator (F.obj (u+d)) (F.obj (u+d)) = L.arr (F.row u d s t) := by
  rwₒ [row, row, push_map, push_map, ← L.copair_addator, L.arr_neg, src_neg, src_map, src_map]

section
variable (hu : L.Dom (F.obj u)) (hv : L.Dom (F.obj (u+d))) (hw : L.Dom (F.obj (u+d+d)))

include hu hv in
theorem push_col_mono_iff :
    ((F.push L).col u d s t).Mono ↔ (L.arr (F.col u d s t)).Mono := by
  rw [push_col L hu hv]
  exact ⟨Mono.of_comp, fun h => (L.iso_addator hv hv).mono.comp h (by wt)⟩

include hv hw in
theorem push_row_epi_iff :
    ((F.push L).row u d s t).Epi ↔ (L.arr (F.row u d s t)).Epi := by
  rw [← push_row_addator L hv hw]
  exact ⟨fun h => h.comp (L.iso_addator hv hv).epi (by wt), Epi.of_comp⟩

include hu hv hw

theorem push_exact_iff :
    Exact ((F.push L).col u d s t) ((F.push L).row u d s t) ↔
      Exact (L.arr (F.col u d s t)) (L.arr (F.row u d s t)) := by
  rw [push_col L hu hv, ← push_row_addator L hv hw]
  exact (L.iso_addator hv hv).exact_slide (by wt) (by wt)

theorem push_lexAt_iff :
    (F.push L).LexAt u d s t ↔
      (L.arr (F.col u d s t)).Mono ∧ Exact (L.arr (F.col u d s t)) (L.arr (F.row u d s t)) := by
  rw [lexAt_iff_and, push_col_mono_iff L hu hv, push_exact_iff L hu hv hw]

theorem push_exAt_iff :
    (F.push L).ExAt u d s t ↔ ShortExact (L.arr (F.col u d s t)) (L.arr (F.row u d s t)) := by
  rw [exAt_iff, push_lexAt_iff L hu hv hw, push_row_epi_iff L hv hw]
  exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.mono, h.toExact⟩, h.epi⟩⟩

theorem LexAt.push [L.MidExact] (h : F.LexAt u d s t) : (F.push L).LexAt u d s t := by
  rw [push_lexAt_iff L hu hv hw]
  exact ⟨L.mono_arr h.mono (by wt) (by wt), L.exact_arr h.exact (by wt) (by wt) (by wt)⟩

theorem ExAt.push [L.ExactOn] (h : F.ExAt u d s t) : (F.push L).ExAt u d s t := by
  rw [push_exAt_iff L hu hv hw]
  exact L.shortExact_arr h (by wt) (by wt) (by wt)

variable [L.PP] [L.Reflects]

theorem push_lexAt :
    (F.push L).LexAt u d s t ↔ F.LexAt u d s t := by
  rwₒ [push_lexAt_iff L hu hv hw, L.mono_arr_iff, L.exact_arr_iff, lexAt_iff_and]

theorem push_exAt : (F.push L).ExAt u d s t ↔ F.ExAt u d s t := by
  rwₒ [push_exAt_iff L hu hv hw, L.shortExact_arr_iff]

end

theorem Lex.push [L.MidExact] (h : F.Lex) (hf : F.All L.Dom) : (F.push L).Lex :=
  { h.toDomain, h.toAct.push L hf with
    lexAt hu hon hs hp := by
      have hv := h.add_step hu hon hs
      exact (h.lexAt hu hon hs hp).push L (hf hu) (hf hv) (hf (h.add_step hv hon hs)) }

theorem Ex.push [L.ExactOn] (h : F.Ex) (hf : F.All L.Dom) : (F.push L).Ex := by
  refine ex_iff.mpr ⟨h.toDomain, h.toAct.push L hf, ?_⟩
  intro u d s t hu hon hs hp
  have hv := h.add_step hu hon hs
  exact (h.exAt hu hon hs hp).push L (hf hu) (hf hv) (hf (h.add_step hv hon hs))

theorem RawLex.push [L.MidExact] (h : F.RawLex) (hf : F.All L.Dom) : (F.push L).RawLex :=
  { h.toGrid, h.toAct.push L hf with
    exists_lex hi := by
      obtain ⟨q,s,t,hq,hp,hj⟩ := h.exists_lex hi
      refine ⟨q,s,t,hq,hp,fun u hu => ?_⟩
      have hv := h.step hu hi hq.le
      exact (hj u hu).push L (hf hu) (hf hv) (hf (h.step hv hi hq.le)) }

theorem RawEx.push [L.ExactOn] (h : F.RawEx) (hf : F.All L.Dom) : (F.push L).RawEx :=
  { h.toGrid, h.toAct.push L hf with
    exists_ex hi := by
      obtain ⟨q,s,t,hq,hp,hj⟩ := h.exists_ex hi
      refine ⟨q,s,t,hq,hp,fun u hu => ?_⟩
      have hv := h.step hu hi hq.le
      exact (hj u hu).push L (hf hu) (hf hv) (hf (h.step hv hi hq.le)) }

section

variable [L.Total]

theorem Act.pushT (h : F.Act) : (F.push L).Act :=
  h.push L (F.all_dom L)

theorem Linear.pushT [C.Linear KB] [D.Linear KB] [L.Linear KB]
    (h : F.Linear) : (F.push L).Linear :=
  h.push L (F.all_dom L)

theorem Lex.pushT [L.MidExact] (h : F.Lex) : (F.push L).Lex :=
  h.push L (F.all_dom L)

theorem Ex.pushT [L.ExactOn] (h : F.Ex) : (F.push L).Ex :=
  h.push L (F.all_dom L)

theorem RawLex.pushT [L.MidExact] (h : F.RawLex) : (F.push L).RawLex :=
  h.push L (F.all_dom L)

theorem RawEx.pushT [L.ExactOn] (h : F.RawEx) : (F.push L).RawEx :=
  h.push L (F.all_dom L)

theorem HomOn.pushT (h : F.HomOn G a R) :
    (F.push L).HomOn (G.push L) (fun u => L.arr (a u)) R :=
  h.push L (fun _ _ => L.dom_all _) (fun _ _ => L.dom_all _)

theorem Hom.pushT (h : F.Hom G a) : (F.push L).Hom (G.push L) (fun u => L.arr (a u)) :=
  HomOn.pushT L h

theorem IsoOn.pushT (h : F.IsoOn G a R) :
    (F.push L).IsoOn (G.push L) (fun u => L.arr (a u)) R :=
  h.push L (fun _ _ => L.dom_all _)

theorem Iso.pushT (h : F.Iso G a) : (F.push L).Iso (G.push L) (fun u => L.arr (a u)) :=
  IsoOn.pushT L h

end

/-! ## Transformations of functors -/

section
variable {L} {K : C.Map D}

theorem push_homOn (η : L.Trans K) (hf : F.All L.Dom) :
    (F.push L).HomOn (F.push K) (fun u => η.app (F.obj u)) F.dom where
  on _ := η.on _
  natural {u v s} hu hv _ := by
    unfold All at hf
    have e := η.natural' (F.map u v s) (by wt) (by wt)
    rw [src_map, tgt_map] at e
    exact e

theorem push_isoOn (η : L.Trans K) (hi : η.IsIso) (hf : F.All L.Dom) :
    (F.push L).IsoOn (F.push K) (fun u => η.app (F.obj u)) F.dom :=
  ⟨push_homOn η hf, fun hu => hi _ (hf hu)⟩

end

/-! ## Reflection -/

theorem push_act [L.Faithful] (hf : F.All L.Dom) : (F.push L).Act ↔ F.Act := by
  refine ⟨fun h => ?_, fun h => h.push L hf⟩
  unfold All at hf
  exact {
    width := h.width
    map_one hu := by
      rwₒ [← L.arr_inj, L.arr_id]
      exact h.map_one hu
    map_add hu hv hs ht := by
      rwₒ [← L.arr_inj, L.arr_add]
      exact h.map_add hu hv hs ht
    map_comp hu hv hw hs ht := by
      rwₒ [← L.arr_inj, L.arr_comp]
      exact h.map_comp hu hv hw hs ht }

theorem push_linear [C.Linear KB] [D.Linear KB] [L.Linear KB] [L.Faithful]
    (hf : F.All L.Dom) : (F.push L).Linear ↔ F.Linear := by
  refine ⟨fun h => ⟨?_⟩, fun h => h.push L hf⟩
  intro u hu q
  have : (F.obj u).sca q :ₒ F.obj u ⟶ F.obj u := (Sheet.Linear.scalar q).on _
  unfold All at hf
  rwₒ [← L.arr_inj, Map.Linear.sca _ (hf hu)]
  exact h.map_sca hu q

variable [L.PP] [L.Reflects]

theorem push_lex (hf : F.All L.Dom) : (F.push L).Lex ↔ F.Lex := by
  refine ⟨fun h => ?_, fun h => h.push L hf⟩
  exact { h.toDomain, (push_act L hf).mp h.toAct with
    lexAt hu hon hs hp := by
      have hv := h.add_step hu hon hs
      rw [← push_lexAt L (hf hu) (hf hv) (hf (h.add_step hv hon hs))]
      exact h.lexAt hu hon hs hp }

theorem push_ex (hf : F.All L.Dom) : (F.push L).Ex ↔ F.Ex := by
  refine ⟨fun h => ?_, fun h => h.push L hf⟩
  refine ex_iff.mpr ⟨h.toDomain, (push_act L hf).mp h.toAct, ?_⟩
  intro u d s t hu hon hs hp
  have hv := h.add_step hu hon hs
  rw [← push_exAt L (hf hu) (hf hv) (hf (h.add_step hv hon hs))]
  exact h.exAt hu hon hs hp

theorem push_rawLex (hf : F.All L.Dom) : (F.push L).RawLex ↔ F.RawLex := by
  refine ⟨fun h => ?_, fun h => h.push L hf⟩
  exact { h.toGrid, (push_act L hf).mp h.toAct with
    exists_lex hi := by
      obtain ⟨q,s,t,hq,hp,hj⟩ := h.exists_lex hi
      refine ⟨q,s,t,hq,hp,fun u hu => ?_⟩
      have hv := h.step hu hi hq.le
      rw [← push_lexAt L (hf hu) (hf hv) (hf (h.step hv hi hq.le))]
      exact hj u hu }

theorem push_rawEx (hf : F.All L.Dom) : (F.push L).RawEx ↔ F.RawEx := by
  refine ⟨fun h => ?_, fun h => h.push L hf⟩
  exact { h.toGrid, (push_act L hf).mp h.toAct with
    exists_ex hi := by
      obtain ⟨q,s,t,hq,hp,hj⟩ := h.exists_ex hi
      refine ⟨q,s,t,hq,hp,fun u hu => ?_⟩
      have hv := h.step hu hi hq.le
      rw [← push_exAt L (hf hu) (hf hv) (hf (h.step hv hi hq.le))]
      exact hj u hu }

end Pen
end OAI.NumberTheory.BSD.RADCOM
