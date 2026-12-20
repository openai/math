module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Foundations
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.CompleteCongr
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Spec

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open scoped Classical

variable {k : Kinds} {T : Tower} {C : Sheet}

structure SectionsSpec [C.Linear KB] (W : Grid T C) (s : Shape k) (rw : Bool) : Prop where
  regular : (W.sections s).Regular (s.all rw)
  limit {F A} : s.IsFace F → s.Valid rw A →
    W.IsLimit (Star s.Node F) A ((W.sections s).X F A)
      (fun G => (W.sections s).res F G A)
  mono {F P A} : s.Large F P A → s.Valid rw A →
    ((W.sections s).res F P A).Mono

class SectionsTheory : Prop where
  spec {k : Kinds} {T : Tower} [T.Laws] {C : Sheet}
    [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]
    {W : Grid T C} {s : Shape k} {rw m} :
    W.IsGrid s rw m → W.SectionsSpec s rw

variable {W : Grid T C} {s : Shape k} {rw : Bool} {m : ℝ}
variable {F G P : Face} {A B : HMat ℕ}

section Nodes
variable (W)

/-- Agreement at nodes. -/
theorem agree_sections (s : Shape k) : (W.sections s).AgreeNodes s.Node W :=
  W.agreeNodes_complete _

theorem sections_X (hf : s.Node F) : (W.sections s).X F = W.X F :=
  (W.agree_sections s).X hf

theorem sections_wall (hf : s.Node F) : (W.sections s).wall F = W.wall F :=
  (W.agree_sections s).wall hf

theorem sections_d (hf : s.Node F) : (W.sections s).d F = W.d F :=
  (W.agree_sections s).d_eq hf

theorem sections_mark (hf : s.Node F) : (W.sections s).mark F = W.mark F :=
  (W.agree_sections s).mark hf

theorem sections_res (hf : s.Node F) : (W.sections s).res F = W.res F :=
  (W.agree_sections s).res hf

@[simp] theorem sections_idem (s : Shape k) : (W.sections s).sections s = W.sections s :=
  W.complete_idem _

@[simp] theorem vol_sections [C.Length] (s : Shape k) : (W.sections s).vol s = W.vol s := by
  unfold vol
  rw [sections_idem]

end Nodes

variable [C.Length]

theorem vol_nonneg (W : Grid T C) (s : Shape k) (F : Face) (A : HMat ℕ) :
    0 ≤ W.vol s F A := Ob.rk_nonneg _

theorem ratio_eq_one_iff (hm : 0 < m) (hp : 0 < s.cap F A) :
    W.ratio s m F A = 1 ↔ W.vol s F A = m * s.cap F A := by
  rw [ratio, div_eq_one_iff_eq (mul_pos hm hp).ne']

variable [T.Laws] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB] [SectionsTheory]

namespace IsGrid

variable (g : W.IsGrid s rw m)
include g

theorem sections_regular : (W.sections s).Regular (s.all rw) :=
  (SectionsTheory.spec g).regular

theorem sections : (W.sections s).IsGrid s rw m where
  toRegular := g.sections_regular.restrict
    ⟨le_refl (s.wall rw), id, fun h => h.face⟩
  cuts _ _ _ hf hg ha hs hw := by
    rw [W.sections_d hf, W.sections_res hf]
    exact g.cuts hf hg ha hs hw
  rk hf ha := g.full_node hf ha

theorem isLimit (hf : s.IsFace F) (ha : s.Valid rw A) :
    W.IsLimit (Star s.Node F) A ((W.sections s).X F A)
      (fun G => (W.sections s).res F G A) :=
  (SectionsTheory.spec g).limit hf ha

theorem sections_isLimit (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.sections s).IsLimit (Star s.Node F) A ((W.sections s).X F A)
      (fun G => (W.sections s).res F G A) := by
  simpa only [sections_idem] using g.sections.isLimit hf ha

theorem res_mono (large : s.Large F P A) (ha : s.Valid rw A) :
    ((W.sections s).res F P A).Mono :=
  (SectionsTheory.spec g).mono large ha

theorem vol_le_large (large : s.Large F P A) (ha : s.Valid rw A) :
    W.vol s F A ≤ m * s.cap P A := by
  have on := g.sections_regular.res_on large.face large.point.face large.refines ha
  have h := (g.res_mono large ha).rk_le
  rw [on.src, on.tgt, g.sections.rk large.point.node ha] at h
  exact h

end IsGrid

variable [HMat.RegionTheory]

namespace IsGrid

variable (g : W.IsGrid s rw m)
include g

/-- Volume bound. -/
theorem vol_le (hf : s.IsFace F) (ha : s.Valid rw A) :
    W.vol s F A ≤ m * s.cap F A := by
  rcases g.mass_nonneg.eq_or_lt with rfl | pos
  · obtain ⟨P, hp⟩ := hf.exists_large ha
    simpa only [zero_mul] using g.vol_le_large hp ha
  rw [mul_comm, ← div_le_iff₀ pos]
  by_contra! h
  obtain ⟨P, hp, lt⟩ := hf.exists_large_cap ha h
  apply lt.not_ge
  rw [div_le_iff₀ pos, mul_comm]
  exact g.vol_le_large hp ha

theorem profile (hf : s.IsFace F) : s.CapProfile rw (W.vol s F) m F where
  mid := (g.sections_regular.lex hf).midpoint (g.sections_regular.wall hf)
  face := hf
  mass := g.mass_nonneg
  nonneg _ _ := W.vol_nonneg ..
  le _ := g.vol_le hf

theorem vol_mono (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (hle : F.cost.TLe A B) : W.vol s F A ≤ W.vol s F B :=
  (g.profile hf).mono ha hb hle

theorem vol_congr (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (heq : F.cost.TEq A B) : W.vol s F A = W.vol s F B :=
  (g.profile hf).congr ha hb heq

theorem vol_continuousOn (hf : s.IsFace F) :
    ContinuousOn (W.vol s F) {A | s.Valid rw A} :=
  (g.profile hf).profile.continuousOn

theorem vol_eq_zero (hf : s.IsFace F) (ha : s.Valid rw A)
    (hz : s.cap F A = 0) : W.vol s F A = 0 :=
  (g.profile hf).eq_zero ha hz

theorem deficit_nonneg (hf : s.IsFace F) (ha : s.Valid rw A) :
    0 ≤ W.deficit s m F A := by
  rcases g.mass_nonneg.eq_or_lt with rfl | pos
  · simpa [deficit] using hf.cap_nonneg A
  rw [deficit, sub_nonneg, div_le_iff₀ pos, mul_comm]
  exact g.vol_le hf ha

omit [T.Laws] [C.Complete] [C.HonestMeets] [C.Ab] [SectionsTheory] in
theorem ratio_nonneg (hf : s.IsFace F) (A) : 0 ≤ W.ratio s m F A :=
  div_nonneg (W.vol_nonneg ..) (mul_nonneg g.mass_nonneg (hf.cap_nonneg A))

theorem ratio_le (hf : s.IsFace F) (ha : s.Valid rw A) :
    W.ratio s m F A ≤ 1 :=
  div_le_one_of_le₀ (g.vol_le hf ha) (mul_nonneg g.mass_nonneg (hf.cap_nonneg _))

theorem deficit_mono (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (hle : F.cost.TLe A B) : W.deficit s m F A ≤ W.deficit s m F B := by
  rcases g.mass_nonneg.eq_or_lt with rfl | pos
  · simpa [deficit] using hf.cap_mono_tle hle
  rw [← mul_le_mul_iff_right₀ pos, deficit, deficit, mul_sub, mul_sub,
    mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
  exact (g.profile hf).deficit_mono ha hb hle

theorem ratio_mono (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (hle : F.cost.TLe A B) : W.ratio s m F A ≤ W.ratio s m F B := by
  rw [ratio, ratio, mul_comm m, mul_comm m, ← div_div, ← div_div]
  exact div_le_div_of_nonneg_right ((g.profile hf).ratio_mono ha hb hle) g.mass_nonneg

/-- Fullness at one width of positive capacity implies fullness everywhere. -/
theorem full_of_eq (hf : s.IsFace F) (ha : s.Valid rw A)
    (hp : 0 < s.cap F A) (he : W.vol s F A = m * s.cap F A) :
    W.Full s rw m F := by
  intro B hb
  apply le_antisymm (g.vol_le hf hb)
  obtain ⟨D, hd, hda, hdb⟩ := ha.exists_common_steps hb
  have ad : F.cost.TLe A D := .of_le (sub_nonneg.mp hda.nonneg)
  have dp := hp.trans_le (hf.cap_mono_tle ad)
  have h := (g.profile hf).ratio_mono ha hd ad
  rw [he, mul_div_cancel_right₀ _ hp.ne', le_div_iff₀ dp] at h
  exact sub_nonpos.mp (((g.profile hf).deficit_mono hb hd
    (.of_le (sub_nonneg.mp hdb.nonneg))).trans (sub_nonpos.mpr h))

theorem res_iso (full : W.Full s rw m F) (crit : s.Critical F P A)
    (ha : s.Valid rw A) : ((W.sections s).res F P A).Iso := by
  apply (g.res_mono crit.large ha).iso_of_le
  have on := g.sections_regular.res_on crit.face crit.point.face crit.refines ha
  rw [on.tgt, on.src, g.sections.rk crit.point.node ha, ← crit.cap_eq A, ← full ha]
  exact le_rfl


omit [HMat.RegionTheory] in
theorem res_mono_sub (large : s.Large F P A) (ha : s.Valid rw A)
    (hg : s.IsFace G) (r : G.Refines F) (p : P.Refines G) :
    ((W.sections s).res F G A).Mono := by
  have h := g.res_mono large ha
  rw [← g.sections_regular.res_trans large.face hg large.point.face r p ha] at h
  exact h.of_comp

theorem res_iso_sub (full : W.Full s rw m F) (crit : s.Critical F P A)
    (ha : s.Valid rw A) (fg : F ⊆ G) (gp : G ⊆ P) :
    ((W.sections s).res F G A).Iso := by
  have cg := crit.mono fg gp
  apply (g.res_mono_sub crit.large ha cg.face (.of_subset fg) cg.refines).iso_of_le
  have on := g.sections_regular.res_on crit.face cg.face (.of_subset fg) ha
  rw [on.tgt, on.src]
  change W.vol s G A ≤ W.vol s F A
  rw [full ha, crit.cap_eq A, ← cg.cap_eq A]
  exact g.vol_le cg.face ha

theorem full_mono (full : W.Full s rw m F) (hg : s.IsFace G) (fg : F ⊆ G) :
    W.Full s rw m G := by
  obtain ⟨P, hp, gp⟩ := hg.exists_point
  have cg : s.Critical G P P.cost := ⟨hp, gp, .refl ..⟩
  have cf : s.Critical F P P.cost := ⟨hp, fg.trans gp, .refl ..⟩
  have ha := hp.face.valid_cost.ofRat rw
  apply g.full_of_eq hg ha cg.cap_pos
  rw [cg.cap_eq P.cost, ← cf.cap_eq P.cost, ← full ha]
  have on := g.sections_regular.res_on cf.face hg (.of_subset fg) ha
  have h := (g.res_iso_sub full cf ha fg gp).rk_eq
  rw [on.src, on.tgt] at h
  exact h.symm

theorem full_of_unit (unit : W.vol s ∅ s.I = m) (hf : s.IsFace F) :
    W.Full s rw m F :=
  g.full_mono (g.full_of_eq s.face_empty (s.valid_self rw)
    s.face_empty.cap_self_pos (by rw [s.cap_empty_self, mul_one, unit]))
    hf (Finset.empty_subset _)

end IsGrid

namespace IsAllGrid

/-- The original values of an all-face grid identify with the section values. -/
theorem sections_iso (g : W.IsAllGrid s rw m) (hf : s.IsFace F) (ha : s.Valid rw A) :
    ∃ f, (f :ₒ W.X F A ⟶ (W.sections s).X F A) ∧ f.Iso ∧
      ∀ ⦃N⦄, Star s.Node F N → (W.sections s).res F N A ⊚ f = W.res F N A := by
  obtain ⟨f, on, ev⟩ := (g.isGrid.isLimit hf ha).lift_arr (f := fun N => W.res F N A)
    (fun _ h => g.res_on hf h.1.face h.2 ha)
    (fun _ _ h i r => g.res_trans hf h.1.face i.1.face h.2 r ha)
  refine ⟨f, on, ?_, ev⟩
  obtain ⟨P, large⟩ := hf.exists_large ha
  have mono := g.res_mono large ha
  rw [← ev ⟨large.point.node, large.refines⟩] at mono
  apply mono.of_comp.iso_of_le
  rw [on.src, on.tgt, g.rk hf ha]
  exact g.isGrid.vol_le hf ha

theorem full (g : W.IsAllGrid s rw m) (hf : s.IsFace F) :
    W.Full s rw m F := by
  intro A ha
  obtain ⟨_, on, i, -⟩ := g.sections_iso hf ha
  rw [vol, ← g.rk hf ha, ← on.src, ← on.tgt, i.rk_eq]

end IsAllGrid
end OAI.NumberTheory.BSD.RADCOM.C05.Grid
