module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-!
# Basic pencil module API

* restriction (`over`)
* congruence (`EqOn`)
* accessing fills
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Tower

variable (T : Tower) [T.BasicLaws]

lemma one_at (u : HMat ℕ) : (1 : T.A) ∈ T.H (u-u) := by
  rw [sub_self]; exact T.one_mem

lemma scalar_at (u : HMat ℕ) (a : KB) : algebraMap KB T.A a ∈ T.H (u-u) := by
  rw [sub_self]; exact T.scalar_mem a

lemma comp_mem {u v w s t} (ht : t ∈ T.H (w-v)) (hs : s ∈ T.H (v-u)) :
    t*s ∈ T.H (w-u) := by
  simpa using T.mul_mem ht hs

lemma mul_at {u v w s t} (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (w-v)) :
    s*t ∈ T.H (w-u) := by
  rw [mul_comm]; exact T.comp_mem ht hs

end Tower

namespace Pen

open Sheet

variable {T : Tower} {C : Sheet} {F G K : Pen T C}
  {D E : Set (HMat ℕ)} {u d : HMat ℕ} {s t : T.A}

theorem lexAt_iff_and :
    F.LexAt u d s t ↔ (F.col u d s t).Mono ∧ Exact (F.col u d s t) (F.row u d s t) :=
  ⟨fun h => ⟨h.mono, h.exact⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] theorem over_lexAt : (F.over D).LexAt u d s t ↔ F.LexAt u d s t := by
  rw [lexAt_iff_and, lexAt_iff_and]; rfl

section
variable (F) (D)

@[simp] theorem over_supp : (F.over D).supp = F.supp := rfl
@[simp] theorem over_dom : (F.over D).dom = D := rfl
@[simp, wt] theorem over_obj (u) : (F.over D).obj u = F.obj u := rfl
@[simp] theorem over_map (u v s) : (F.over D).map u v s = F.map u v s := rfl
@[simp] theorem over_col (u d s t) : (F.over D).col u d s t = F.col u d s t := rfl
@[simp] theorem over_row (u d s t) : (F.over D).row u d s t = F.row u d s t := rfl

@[simp] theorem over_self : F.over F.dom = F := rfl
@[simp] theorem over_over : (F.over D).over E = F.over E := rfl

theorem eqOn_over : (F.over D).EqOn F E := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

end

theorem Act.over (h : F.Act) (hs : D ⊆ F.dom) : (F.over D).Act where
  width hu := h.width (hs hu)
  map_one hu := h.map_one (hs hu)
  map_add hu hv := h.map_add (hs hu) (hs hv)
  map_comp hu hv hw := h.map_comp (hs hu) (hs hv) (hs hw)

theorem Linear.over [C.Linear KB] (h : F.Linear) (hs : D ⊆ F.dom) : (F.over D).Linear :=
  ⟨fun hu => h.map_sca (hs hu)⟩

theorem Lex.over (h : F.Lex) (hs : D ⊆ F.dom) (hd : Domain F.supp D) :
    (F.over D).Lex :=
  { hd, h.toAct.over hs with lexAt := fun hu h₁ h₂ hp => over_lexAt.mpr (h.lexAt (hs hu) h₁ h₂ hp) }

theorem Ex.over (h : F.Ex) (hs : D ⊆ F.dom) (hd : Domain F.supp D) :
    (F.over D).Ex :=
  { h.toLex.over hs hd with epi := fun hu => h.epi (hs hu) }

theorem RawLex.over (h : F.RawLex) (hs : D ⊆ F.dom) (hd : Grid F.supp D) :
    (F.over D).RawLex :=
  { hd, h.toAct.over hs with
    exists_lex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := h.exists_lex hi
      exact ⟨q, s, t, hq, hp, fun u hu => over_lexAt.mpr (hj u (hs hu))⟩ }

theorem RawEx.over (h : F.RawEx) (hs : D ⊆ F.dom) (hd : Grid F.supp D) :
    (F.over D).RawEx :=
  { hd, h.toAct.over hs with
    exists_ex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := h.exists_ex hi
      exact ⟨q, s, t, hq, hp, fun u hu => hj u (hs hu)⟩ }

open HMat in
theorem Lex.rawLex [T.Laws] (h : F.Lex) : F.RawLex :=
  { h.toDomain.grid, h.toAct with
    exists_lex {i} hi := by
      refine ⟨1, ?_⟩
      rw [one_smul]
      obtain ⟨s,t,hp⟩ := T.exists_pencil (.axis i)
      exact ⟨s,t,one_pos,hp,fun _ hu =>
        h.lexAt hu ((on_diagId _).mono (Finset.singleton_subset_iff.mpr hi)) (.axis i) hp⟩ }

open HMat in
theorem Ex.rawEx [T.Laws] (h : F.Ex) : F.RawEx :=
  { h.toDomain.grid, h.toAct with
    exists_ex {i} hi := by
      refine ⟨1, ?_⟩
      rw [one_smul]
      obtain ⟨s,t,hp⟩ := T.exists_pencil (.axis i)
      exact ⟨s,t,one_pos,hp,fun _ hu =>
        h.exAt hu ((on_diagId _).mono (Finset.singleton_subset_iff.mpr hi)) (.axis i) hp⟩ }

/-! ## Congruence -/

namespace EqOn

theorem refl (F : Pen T C) (D) : F.EqOn F D :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem symm (h : F.EqOn G D) : G.EqOn F D :=
  ⟨fun hu => (h.obj hu).symm, fun hu hv hs => (h.map hu hv hs).symm⟩

theorem trans (h : F.EqOn G D) (k : G.EqOn K D) : F.EqOn K D :=
  ⟨fun hu => (h.obj hu).trans (k.obj hu),
   fun hu hv hs => (h.map hu hv hs).trans (k.map hu hv hs)⟩

theorem mono (h : F.EqOn G D) (he : E ⊆ D) : F.EqOn G E :=
  ⟨fun hu => h.obj (he hu), fun hu hv => h.map (he hu) (he hv)⟩

theorem col (h : F.EqOn G D) (hu : u ∈ D) (hv : u+d ∈ D) (hp : T.Pencil d s t) :
    F.col u d s t = G.col u d s t := by
  rw [Pen.col, Pen.col, h.map hu hv (hp.left_at _), h.map hu hv (hp.right_at _)]

theorem row (h : F.EqOn G D) (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t) :
    F.row u d s t = G.row u d s t := by
  rw [Pen.row, Pen.row, h.map hv hw (hp.left_at _), h.map hv hw (hp.right_at _)]

theorem lexAt (h : F.EqOn G D) (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D)
    (hp : T.Pencil d s t) : F.LexAt u d s t ↔ G.LexAt u d s t := by
  rw [lexAt_iff_and, lexAt_iff_and, h.col hu hv hp, h.row hv hw hp]

theorem exAt (h : F.EqOn G D) (hu : u ∈ D) (hv : u+d ∈ D) (hw : u+d+d ∈ D)
    (hp : T.Pencil d s t) : F.ExAt u d s t ↔ G.ExAt u d s t := by
  rw [ExAt, ExAt, h.col hu hv hp, h.row hv hw hp]

variable [T.BasicLaws]

theorem act (h : F.EqOn G F.dom) (hg : G.Act) (hd : F.dom ⊆ G.dom)
    (hw : Widths F.supp F.dom) : F.Act where
  width := hw.width
  map_one hu := by rw [h.map hu hu (T.one_at _), h.obj hu, hg.map_one (hd hu)]
  map_add hu hv hs ht := by
    rw [h.map hu hv hs, h.map hu hv ht, h.map hu hv ((T.H _).add_mem hs ht),
      hg.map_add (hd hu) (hd hv) hs ht]
  map_comp hu hv hw hs ht := by
    rw [h.map hu hv hs, h.map hv hw ht, h.map hu hw (T.comp_mem ht hs),
      hg.map_comp (hd hu) (hd hv) (hd hw) hs ht]

theorem linear [C.Linear KB] (h : F.EqOn G F.dom) (hg : G.Linear)
    (hd : F.dom ⊆ G.dom) : F.Linear where
  map_sca hu a := by rw [h.map hu hu (T.scalar_at _ a), h.obj hu, hg.map_sca (hd hu)]

theorem lex (h : F.EqOn G F.dom) (hg : G.Lex) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Domain F.supp F.dom) : F.Lex :=
  { hw, h.act hg.toAct hd hw.toWidths with
    lexAt hu hon hd' hp := by
      have hv := hw.add_step hu hon hd'
      exact (h.lexAt hu hv (hw.add_step hv hon hd') hp).mpr
        (hg.lexAt (hd hu) (hon.mono hs) hd' hp) }

theorem ex (h : F.EqOn G F.dom) (hg : G.Ex) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Domain F.supp F.dom) : F.Ex :=
  { h.lex hg.toLex hs hd hw with
    epi hu hon hd' hp := by
      have hv := hw.add_step hu hon hd'
      rw [h.row hv (hw.add_step hv hon hd') hp]
      exact hg.epi (hd hu) (hon.mono hs) hd' hp }

theorem rawLex (h : F.EqOn G F.dom) (hg : G.RawLex) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Grid F.supp F.dom) : F.RawLex :=
  { hw, h.act hg.toAct hd hw.toWidths with
    exists_lex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := hg.exists_lex (hs hi)
      refine ⟨q, s, t, hq, hp, fun u hu => ?_⟩
      have hv := hw.step hu hi hq.le
      exact (h.lexAt hu hv (hw.step hv hi hq.le) hp).mpr (hj u (hd hu)) }

theorem rawEx (h : F.EqOn G F.dom) (hg : G.RawEx) (hs : F.supp ⊆ G.supp)
    (hd : F.dom ⊆ G.dom) (hw : Grid F.supp F.dom) : F.RawEx :=
  { hw, h.act hg.toAct hd hw.toWidths with
    exists_ex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := hg.exists_ex (hs hi)
      refine ⟨q, s, t, hq, hp, fun u hu => ?_⟩
      have hv := hw.step hu hi hq.le
      exact (h.exAt hu hv (hw.step hv hi hq.le) hp).mpr (hj u (hd hu)) }

theorem act_congr (h : F.EqOn G F.dom) (hg : G.Act) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.Act :=
  h.act hg (le_of_eq hd) (by rw [hs, hd]; exact hg.toWidths)

theorem lex_congr (h : F.EqOn G F.dom) (hg : G.Lex) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.Lex :=
  h.lex hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toDomain)

theorem ex_congr (h : F.EqOn G F.dom) (hg : G.Ex) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.Ex :=
  h.ex hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toDomain)

theorem rawLex_congr (h : F.EqOn G F.dom) (hg : G.RawLex) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.RawLex :=
  h.rawLex hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toGrid)

theorem rawEx_congr (h : F.EqOn G F.dom) (hg : G.RawEx) (hs : F.supp = G.supp)
    (hd : F.dom = G.dom) : F.RawEx :=
  h.rawEx hg (le_of_eq hs) (le_of_eq hd) (by rw [hs, hd]; exact hg.toGrid)

end EqOn

/-! ## Fill to all widths or to domain hull -/

theorem Widths.subset_up (h : Widths F.supp F.dom) : F.dom ⊆ F.up.dom := h.subset_hull

variable [T.Laws] [Laws] [C.Reg]

theorem RawLex.fill_lex (h : F.RawLex) : F.fill.Lex := h.fills.toLex

theorem RawLex.fill_eqOn (h : F.RawLex) : F.fill.EqOn F F.dom := h.fills.toEqOn

theorem RawLex.up_lex (h : F.RawLex) : F.up.Lex :=
  h.fill_lex.over h.toGrid.hull.subset_all h.toGrid.hull

theorem RawEx.up_ex (h : F.RawEx) : F.up.Ex := h.rawLex.fills.ex h

theorem RawLex.up_eqOn (h : F.RawLex) : F.up.EqOn F F.dom :=
  (F.fill.eqOn_over _).trans h.fill_eqOn

theorem RawLex.lex (h : F.RawLex) (hd : Domain F.supp F.dom) : F.Lex :=
  h.up_eqOn.symm.lex h.up_lex (Finset.Subset.refl _) h.subset_up hd

theorem RawEx.ex (h : F.RawEx) (hd : Domain F.supp F.dom) : F.Ex :=
  h.rawLex.up_eqOn.symm.ex h.up_ex (Finset.Subset.refl _) h.subset_up hd

theorem RawLex.lexAt (h : F.RawLex) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hw : u+d+d ∈ F.dom) (hon : d.On F.supp) (hs : d.Step)
    (hp : T.Pencil d s t) : F.LexAt u d s t :=
  (h.up_eqOn.lexAt hu hv hw hp).mp (h.up_lex.lexAt (h.subset_up hu) hon hs hp)

theorem RawEx.exAt (h : F.RawEx) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hw : u+d+d ∈ F.dom) (hon : d.On F.supp) (hs : d.Step)
    (hp : T.Pencil d s t) : F.ExAt u d s t :=
  (h.rawLex.up_eqOn.exAt hu hv hw hp).mp (h.up_ex.exAt (h.subset_up hu) hon hs hp)

omit [Laws] [C.Reg] in
theorem RawLex.of_axis (hd : Grid F.supp F.dom) (ha : F.Act)
    (he : ∀ i ∈ F.supp, ∀ u ∈ F.dom, ∀ s t, T.Pencil (.diagId {i}) s t →
      F.LexAt u (.diagId {i}) s t) : F.RawLex :=
  { hd, ha with
    exists_lex {i} hi := by
      refine ⟨1, ?_⟩
      rw [one_smul]
      obtain ⟨s,t,hp⟩ := T.exists_pencil (.axis i)
      exact ⟨s,t,one_pos,hp,fun u hu => he i hi u hu s t hp⟩ }

omit [Laws] [C.Reg] in
theorem RawEx.of_axis (hd : Grid F.supp F.dom) (ha : F.Act)
    (he : ∀ i ∈ F.supp, ∀ u ∈ F.dom, ∀ s t, T.Pencil (.diagId {i}) s t →
      F.ExAt u (.diagId {i}) s t) : F.RawEx :=
  { hd, ha with
    exists_ex {i} hi := by
      refine ⟨1, ?_⟩
      rw [one_smul]
      obtain ⟨s,t,hp⟩ := T.exists_pencil (.axis i)
      exact ⟨s,t,one_pos,hp,fun u hu => he i hi u hu s t hp⟩ }

end Pen
end OAI.NumberTheory.BSD.RADCOM
