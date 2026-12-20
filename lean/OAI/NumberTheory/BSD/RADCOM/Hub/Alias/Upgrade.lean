module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Services
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Roof
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.IsoFib
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong.WeakTrim

open Sheet Arr Ob Alias

variable {U W V : Coh} [U.Core] [W.Core] [V.Core]
variable {F : Strong W V} (h : F.WeakTrim)

theorem of_equiv (F : Strong W V) [F.c.IsEquiv] [F.g.IsEquiv] : F.WeakTrim where
  ess {B} b := by
    obtain ⟨l,t⟩ := Map.EssSurj.ess_surj (F := F.c) B
    refine ⟨l.src,l.iso, F.bundle_iff.mp ((V.bundle_iso ?_ l.isIso).mpr b), ?_, l.isIso⟩ <;> wt
  liftCut _ v := by
    have u := v.le
    rw [F.eta_ob] at u
    exact F.g.cut_surjT u

include h

theorem precomp (G : Strong U W) [G.c.IsEquiv] [G.g.IsEquiv] :
    (F.comp G).WeakTrim where
  ess b := by
    obtain ⟨A, f, a, hf, i⟩ := h.ess b
    obtain ⟨_, g, p, hg, k⟩ := (of_equiv G).ess a
    exact ⟨_, f ⊚ F.c.arr g, p, by rw [comp_c_ob]; wt, by wt⟩
  liftCut a v := by
    rw [comp_c_ob] at v
    obtain ⟨_, u, rfl⟩ := h.liftCut (G.bundle a) v
    rw [G.eta_ob] at u
    obtain ⟨_, p, rfl⟩ := G.g.cut_surjT u
    exact ⟨_, p, rfl⟩

theorem twist (G : Strong W V) (α : F.g.Trans G.g) (i : α.IsIso)
    (iso : ∀ A, W.Bundle A → V.Isom (F.c.ob A) (G.c.ob A) (α.app (W.η.ob A))) :
    G.WeakTrim where
  ess b := by
    obtain ⟨A, f, a, hf, k⟩ := h.ess b
    have p := (iso A a).inv
    exact ⟨A, f ⊚ V.lift _ _ _, a, by wt, k.comp p.iso_lift (by wt)⟩
  liftCut a v := by
    have p := iso _ a
    obtain ⟨_, u, e⟩ := h.liftCut a (p.visible_comap v)
    refine ⟨_, u, ?_⟩
    rwₒ [← i.respects.map_cut (by wt) u, e, Epi.map_comap]

variable [F.g.IsoFib]

theorem bundle {B} (b : V.Bundle B) : ∃ A, W.Bundle A ∧ F.c.ob A = B := by
  obtain ⟨A, f, a, hf, i⟩ := h.ess b
  have k := V.isom_eta (F.bundle a) hf i
  obtain ⟨g, s, j, e⟩ := F.g.lift_iso (k.on.src.trans (F.eta_ob A)) k.iso
  have p := W.transport_isom a s j
  have q := F.isom p
  rw [e] at q
  exact ⟨_, p.right, q.tgt_unique k⟩

variable [Reflection]

omit [F.g.IsoFib] in
theorem lift_sat {A S} (a : W.Bundle A) (k : V.Saturated (F.c.ob A) S) :
    ∃ T, T ≤ A.full ∧ F.c.cut T = S := by
  have r : V.Reg (F.c.ob A) (V.η.cut S) := ⟨by wt, _, k.le, rfl⟩
  obtain ⟨_, u, e⟩ := h.liftCut a r.visible
  have t := Reflection.reg F ⟨a, u⟩ (e.symm ▸ r)
  refine ⟨_, t.sat_le, ?_⟩
  rw [F.cut_sat t, e, k.sat_eq rfl]

theorem lift_c_bun {A S} (a : W.Bundle A) (u : S ≤ (F.c.ob A).full) :
    ∃ T, T ≤ A.full ∧ F.c.cut T = S := by
  have v := F.bundle a
  obtain ⟨B, b, e⟩ := h.bundle (v.sub S)
  let f := (F.c.ob A).incl S
  have hf : f :ₒ F.c.ob B ⟶ F.c.ob A := by rw [e]; unfold f; wt
  have k := v.saturated_graph hf
  rwₒ [← Map.ob_plus] at k
  obtain ⟨T, t, p⟩ := h.lift_sat (b.plus a) k
  refine ⟨(B.snd A).map T, by wt, ?_⟩
  rwₒ [Map.cut_map, p, Map.arr_snd, ← hf.src, ← hf.tgt, ← f.im_via_graph]
  exact im_incl u

theorem cutSurj : F.c.CutSurj where
  cut_surj X _ U u := by
    obtain ⟨T, t, e⟩ := h.lift_c_bun (W.roof_src X)
      (S := (F.c.arr (W.roof X)).comap U) (by wt)
    refine ⟨(W.roof X).map T, by wt, ?_⟩
    rwₒ [Map.cut_map, e, Epi.map_comap]

theorem surj : Function.Surjective F.c.ob := by
  intro B
  by_cases b : V.Bundle B
  · obtain ⟨_, _, e⟩ := h.bundle b
    exact ⟨_, e⟩
  -- Lift roof domain and kernel.
  obtain ⟨X, x, s⟩ := h.bundle (V.roof_src B)
  obtain ⟨U, u, e⟩ := h.lift_c_bun x (S := (V.roof B).ker) (by wt)
  have k : (F.c.arr (X.proj U)).ker = (V.roof B).ker := by
    rwₒ [← Map.cut_ker, ker_proj u, e]
  obtain ⟨j, hj, i, q⟩ :
      ∃ j, (j :ₒ F.c.ob (X.quot U) ⟶ B) ∧ j.Iso ∧
        j ⊚ F.c.arr (X.proj U) = V.roof B :=
    ⟨(V.roof B).outOf (F.c.arr (X.proj U)), by wt,
      iso_outOf (by wt) (by wt) (by wt) k.symm,
      outOf_comp (by wt) (by wt) k.le⟩
  have nb : ¬ W.Bundle (X.quot U) :=
    fun a => b ((F.bundle a).of_iso hj i)
  -- Lift generic relabeling and adjust.
  have src : (V.η.arr j).src = F.g.ob (W.η.ob (X.quot U)) := by rw [← F.eta_ob]; wt
  obtain ⟨g, srcg, ig, eg⟩ := F.g.lift_iso src (by wt)
  obtain ⟨f, sf, iso, p, r⟩ := W.rename (f := X.proj U) (by wt) (by wt) x ig srcg
  have z : V.roof (F.c.ob f.tgt) = F.c.arr f ⊚ F.c.arr (X.proj U) := by
    rwₒ [← F.roof, ← r nb, Map.arr_comp]
  refine ⟨f.tgt, V.roof_detect ?_ ?_ ?_⟩
  · rw [z]; wt
  · rwₒ [z, Mono.ker_comp, k]
  · rwₒ [z, ← q, Map.arr_comp, Map.arr_comp, F.eta_arr, p, eg]

theorem upgrade [W.Dense] [W.Trimmed] : F.Trim where
  equiv := by
    have := h.cutSurj
    have : F.c.Embeds := {}
    exact { ess_surj := fun Y =>
      let ⟨X, e⟩ := h.surj Y
      ⟨F.c.link X, by wt⟩ }
  surj := h.surj
  liftCut := h.liftCut
  liftIso := F.g.lift_iso

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong.WeakTrim
