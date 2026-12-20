module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeDouble
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Ops
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Profile
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Basic grid results

`Grid.StableGrid` for a stable subobject that itself is a grid.
`Grid.IsAllGrid` for a diagram satisfying grid laws at all faces.

This file also proves midpoint convexity from pencil exactness
and that evaluation from a face of an all-face grid to any large
completion is monic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet
open scoped Classical

variable {C : Sheet} [C.Length]

theorem Sheet.IsPullback.rk_bound {f g h k : C.Arr} (p : IsPullback f g h k) :
    f.tgt.rk + g.tgt.rk ≤ f.src.rk + h.tgt.rk := by
  have r := p.exact.rk_eq.trans_le (add_le_add (f.pair g).len_le_src ((-h).copair k).len_le_tgt)
  simpa [p.left, p.right] using r

open C05

variable {k : Kinds} {s : Shape k} {rw : Bool}

theorem WallRep.Lex.midpoint {V : WallRep C ℤ} (h : V.Lex (s.wall rw))
    (g : V.Laws (s.wall rw)) : s.Midpoint rw (fun A => (V.X A).rk) := by
  intro A w ha hw
  obtain ⟨j, hj⟩ := exists_ne w.j
  have hle := (h ha hw (hw.retag j) ⟨rfl, hj.symm⟩).rk_bound
  rw [(g.on ha hw).tgt, (g.on ha (hw.retag j)).tgt, (g.on ha hw).src,
    (g.on (ha.add hw.valid_wt) (hw.retag j)).tgt] at hle
  exact hle


namespace C05.Grid

variable {T : Tower} [C.Linear KB]

/-- A stable cut diagram whose subdiagram is itself a grid of mass `m`.
This does not include the ambient grid hypothesis. -/
structure StableGrid [C.Reg] (W : Grid T C) (s : Shape k) (rw : Bool) (m : ℝ)
    (U : Face → HMat ℕ → C.Cut) : Prop extends W.Stable (s.dom rw) U where
  sub : (W.sub U).IsGrid s rw m

/-- Grid laws at all faces. -/
structure IsAllGrid (W : Grid T C) (s : Shape k) (rw : Bool) (m : ℝ) :
    Prop extends W.Regular (s.all rw) where
  cuts : W.Cuts (s.all rw)
  rk {F A} : s.IsFace F → s.Valid rw A → (W.X F A).rk = m * s.cap F A

variable {W : Grid T C} {m n : ℝ} {U : Face → HMat ℕ → C.Cut}
variable {F G P : Face} {A : HMat ℕ}

theorem IsAllGrid.isGrid (g : W.IsAllGrid s rw m) : W.IsGrid s rw m := by
  have h : s.dom rw ≤ s.all rw :=
    ⟨le_refl (s.wall rw), id, fun h => h.face⟩
  exact ⟨g.toRegular.restrict h, g.cuts.restrict h, fun hf => g.rk hf.face⟩

theorem IsGrid.rat (g : W.IsGrid s rw m) : W.IsGrid s false m := by
  have h : s.dom false ≤ s.dom rw := ⟨s.wall_rat_le rw, id, id⟩
  exact ⟨g.toRegular.restrict h, g.cuts.restrict h, fun hf ha => g.rk hf (ha.ofRat rw)⟩

theorem StableGrid.rat [C.Reg] (u : W.StableGrid s rw m U) :
    W.StableGrid s false m U where
  toStable := u.toStable.restrict ⟨s.wall_rat_le rw, id, id⟩
  sub := u.sub.rat

theorem IsAllGrid.rat (g : W.IsAllGrid s rw m) : W.IsAllGrid s false m := by
  have h : s.all false ≤ s.all rw := ⟨s.wall_rat_le rw, id, id⟩
  exact ⟨g.toRegular.restrict h, g.cuts.restrict h, fun hf ha => g.rk hf (ha.ofRat rw)⟩

omit [C.Linear KB] in
theorem Full.rat (h : W.Full s rw m F) : W.Full s false m F :=
  fun _ ha => h (ha.ofRat rw)

theorem IsGrid.full_node (g : W.IsGrid s rw m) (hf : s.Node F) :
    W.Full s rw m F := by
  intro A ha
  rw [vol, sections, W.complete_X hf, g.rk hf ha]

theorem StableGrid.len_eq [C.Reg] (u : W.StableGrid s rw m U) (hf : s.Node F) (ha : s.Valid rw A) :
    OAI.NumberTheory.HeckeWeil.AR.len (U F A) = m * s.cap F A := by
  have h := u.sub.rk hf ha
  rwa [sub_X, Ob.rk_sub (u.le hf ha)] at h

variable [HMat.RegionTheory]

theorem IsGrid.rk_std (g : W.IsGrid s rw m) (hp : s.Point P)
    (hc : P.cost = s.I) (ha : s.Valid rw A) :
    (W.X P A).rk = m := by
  rw [g.rk hp.node ha, ← (Shape.critical_empty.mpr ⟨hp, hc⟩).cap_eq A, s.cap_empty_self,
    mul_one]

theorem IsGrid.mass_nonneg (g : W.IsGrid s rw m) : 0 ≤ m := by
  obtain ⟨P, hp, hc⟩ := s.exists_point
  rw [← g.rk_std hp hc (s.valid_self rw)]
  exact Ob.rk_nonneg _

theorem IsGrid.mass_unique (g : W.IsGrid s rw m) (g' : W.IsGrid s rw n) : m = n := by
  obtain ⟨P, hp, hc⟩ := s.exists_point
  rw [← g.rk_std hp hc (s.valid_self rw), g'.rk_std hp hc (s.valid_self rw)]

theorem StableGrid.mass_le [C.Reg] (u : W.StableGrid s rw n U) (g : W.IsGrid s rw m) :
    n ≤ m := by
  obtain ⟨P, hp, hc⟩ := s.exists_point
  rw [← u.sub.rk_std hp hc (s.valid_self rw), ← g.rk_std hp hc (s.valid_self rw),
    sub_X, Ob.rk_sub (u.le hp.node (s.valid_self rw))]
  exact OAI.NumberTheory.HeckeWeil.AR.len_mono (u.le hp.node (s.valid_self rw))

/-! ## Cutting costs -/

variable {w : Wall ℤ}

omit [HMat.RegionTheory] in
theorem Cuts.len_ker {D : GridDom} (c : W.Cuts D) (h : W.Laws D)
    (hf : D.Node F) (hg : D.Node (insert w F)) (hw : w ∉ F)
    (hs : D.Step w) (ha : D.Valid A) (hb : D.Valid (A - w.wt)) :
    OAI.NumberTheory.HeckeWeil.AR.len (W.res F (insert w F) A).ker = (W.X F (A - w.wt)).rk := by
  obtain ⟨m, e⟩ := c hf hg ha hs hw
  rw [← e.eq]
  exact m.len_eq.trans (congrArg Ob.rk ((h.wall hf).on hb hs).src)

omit [HMat.RegionTheory] in
theorem IsGrid.len_ker (g : W.IsGrid s rw m) (hf : s.Node F) (hg : s.Node (insert w F))
    (hw : w ∉ F) (ha : s.Valid rw A) :
    OAI.NumberTheory.HeckeWeil.AR.len (W.res F (insert w F) A).ker = m * s.cap F (A - w.wt) := by
  have hs := (hg.face.step' (Finset.mem_insert_self ..)).ofRat rw
  have hb := ha.sub hs.valid_wt
  exact (g.cuts.len_ker g.toLaws hf hg hw hs ha hb).trans (g.rk hf hb)

/-! ## Projecting to a large completion -/

variable [C.Ranked]

private theorem mono_large {nodes : Face → Prop}
    (h : W.Laws {s.dom rw with Node := nodes})
    (c : W.Cuts {s.dom rw with Node := nodes})
    (hr : ∀ ⦃G B⦄, nodes G → s.Valid rw B → (W.X G B).rk = m * s.cap G B)
    (large : s.Large F P A) (ha : s.Valid rw A)
    (hn : ∀ ⦃G⦄, F ⊆ G → G ⊆ P → nodes G) : (W.res F P A).Mono := by
  suffices ∀ G, F ⊆ G → G ⊆ P → (W.res G P A).Mono from this F le_rfl large.subset
  intro G hfg hgp
  induction e : P.card - G.card using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    have hp := hn large.subset le_rfl
    by_cases eq : G = P
    · rw [eq, h.res_self hp ha]
      exact Ob.mono_id _
    obtain ⟨w, hw, wg⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hgp eq)
    have hs := (large.point.face.step' hw).ofRat rw
    have hb := ha.sub hs.valid_wt
    have sub : insert w G ⊆ P := Finset.insert_subset hw hgp
    have ins : G ⊆ insert w G := Finset.subset_insert ..
    have hg := hn hfg hgp
    have hi := hn (hfg.trans ins) sub
    rw [← h.res_trans hg hi hp (.of_subset ins) (.of_subset sub) ha]
    apply Arr.Mono.comp
    · refine ih _ ?_ _ (hfg.trans ins) sub rfl
      have := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem wg] at this ⊢
      omega
    · apply Cut.len_eq_zero.mp
      rw [c.len_ker h hg hi wg hs ha hb, hr hg hb, large.cap_cut hfg wg sub, mul_zero]
    · exact (h.res_on hg hi (.of_subset ins) ha).tgt.trans
        (h.res_on hi hp (.of_subset sub) ha).src.symm

theorem IsAllGrid.res_mono (g : W.IsAllGrid s rw m) (large : s.Large F P A)
    (ha : s.Valid rw A) : (W.res F P A).Mono :=
  mono_large (nodes := s.IsFace) g.toLaws g.cuts (fun _ _ => g.rk) large ha
    (fun _ _ h => large.point.face.subset h)

theorem IsGrid.res_mono_node (g : W.IsGrid s rw m) (large : s.Large F P A)
    (hf : s.Node F) (ha : s.Valid rw A) : (W.res F P A).Mono :=
  mono_large (nodes := s.Node) g.toLaws g.cuts (fun _ _ => g.rk) large ha
    (fun _ h p => ⟨large.point.face.subset p, hf.le.trans (by gcongr)⟩)

theorem IsAllGrid.res_iso (g : W.IsAllGrid s rw m) (crit : s.Critical F P A)
    (ha : s.Valid rw A) : (W.res F P A).Iso := by
  apply (g.res_mono crit.large ha).iso_of_le
  have on := g.res_on crit.face crit.point.face crit.refines ha
  rw [on.src, on.tgt, g.rk crit.face ha, g.rk crit.point.face ha, crit.cap_eq A]

theorem IsGrid.res_iso_node (g : W.IsGrid s rw m) (crit : s.Critical F P A)
    (hf : s.Node F) (ha : s.Valid rw A) : (W.res F P A).Iso := by
  apply (g.res_mono_node crit.large hf ha).iso_of_le
  have on := g.res_on hf crit.point.node crit.refines ha
  rw [on.src, on.tgt, g.rk hf ha, g.rk crit.point.node ha, crit.cap_eq A]

namespace IsGrid

/-- Cutting restriction epic at large enough curve capacity. -/
theorem res_epi (g : W.IsGrid s rw m) (hf : s.Node F) (hg : s.Node (insert w F))
    (hw : w ∉ F) (ha : s.Valid rw A) (h : s.cap (insert w F) A ≤ s.cap F A) :
    (W.res F (insert w F) A).Epi := by
  have on := g.res_on hf hg (.of_subset (Finset.subset_insert ..)) ha
  have e := (W.res F (insert w F) A).len_add_ker
  rw [g.len_ker hf hg hw ha, on.src, g.rk hf ha, hg.face.cap_cut hw,
    max_eq_left (sub_nonneg.mpr h), mul_sub] at e
  apply Arr.epi_iff_len.mpr
  rw [on.tgt, g.rk hg ha]
  linarith

private theorem ker_high (g : W.IsGrid s rw m)
    (hf : s.Node F) (hp : s.Node (insert w F)) (hq : s.Node (insert (w+w) F))
    (hr : (insert w F).Refines (insert (w+w) F))
    (hw : w ∉ F) (hww : w+w ∉ F) (ha : s.Valid rw A)
    (high : s.cap (insert (w+w) F) A ≤ s.cap F A) {x : C.El}
    (hx : x ∈ (W.X (insert (w+w) F) A).full) (hz : W.d (insert (w+w) F) w A x = 0) :
    W.res (insert (w+w) F) (insert w F) A x = 0 := by
  have r : (insert (w+w) F).Refines F := .of_subset (Finset.subset_insert ..)
  have hs := (hp.face.step' (Finset.mem_insert_self ..)).ofRat rw
  have hs' := (hq.face.step' (Finset.mem_insert_self ..)).ofRat rw
  have hb := ha.add hs.valid_wt
  obtain ⟨y, hy, rfl⟩ := Arr.epi_iff.mp (g.res_epi hf hq hww ha high)
    (by rw [(g.res_on hf hq r ha).tgt]; exact hx)
  have im : W.d F w A y ∈ (W.d F (w+w) ((A+w.wt) - (w+w).wt)).im := by
    rw [(g.cuts hf hq hb hs' hww).2.eq, Arr.mem_ker,
      ← Arr.comp_apply, g.res_d hf hq r ha hs, Arr.comp_apply, (g.res_on hf hq r hb).src]
    exact ⟨((g.wall hf).on ha hs).apply_mem _, hz⟩
  have comp : W.d F (w+w) (A-w.wt) = W.d F w A ⊚ W.d F w (A-w.wt) := by
    simpa using (g.wall hf).add (ha.sub hs.valid_wt) hs hs ⟨rfl, rfl⟩
  rw [show A+w.wt-(w+w).wt = A-w.wt by rw [Wall.wt_add rfl]; abel,
    comp, Arr.mem_im] at im
  obtain ⟨z, -, e⟩ := im
  have mono : (W.d F w A).Mono := by simpa using (g.cuts hf hp hb hs hw).1
  have ez : W.d F w (A-w.wt) z = y := by
    apply mono.inj _ _ e
    · rw [show (W.d F w A).src = W.X F A from ((g.wall hf).on ha hs).src]
      simpa using ((g.wall hf).on (ha.sub hs.valid_wt) hs).apply_mem z
    · rwa [show (W.d F w A).src = W.X F A from ((g.wall hf).on ha hs).src,
        ← (g.res_on hf hq r ha).src]
  rw [← Arr.comp_apply, g.res_trans hf hq hp r hr ha]
  apply (Arr.mem_ker.mp _).2
  rw [← (g.cuts hf hp ha hs hw).2.eq, ← ez]
  exact Arr.apply_mem_im _ _

private theorem ker_half (g : W.IsGrid s rw m)
    (hf : s.Node F) (hp : s.Node (insert w F)) (hq : s.Point (insert (w+w) F))
    (hr : (insert w F).Refines (insert (w+w) F))
    (hw : w ∉ F) (hww : w+w ∉ F) (ha : s.Valid rw A) :
    (W.d (insert (w+w) F) w A).ker ≤ (W.res (insert (w+w) F) (insert w F) A).ker := by
  have hs := (hp.face.step' (Finset.mem_insert_self ..)).ofRat rw
  have hs' := (hq.face.step' (Finset.mem_insert_self ..)).ofRat rw
  obtain ⟨c, h⟩ := hq.face.cap_line hww A
  obtain ⟨j, hj⟩ := exists_ne w.j
  obtain ⟨r, hr'⟩ := exists_rat_gt (max 0 (1-c))
  let u := (r • (w+w)).retag j
  have hu : s.Step rw u :=
    (hs'.rat_smul (by exact_mod_cast (le_max_left ..).trans hr'.le)).retag _
  have high : s.cap (insert (w+w) F) (A + u.wt) ≤ s.cap F (A + u.wt) := by
    rw [hq.cap_const _ A]
    have wt : u.wt = (r : ℝ) • (w+w).wt := by
      rw [Rat.cast_smul_eq_qsmul]
      simp [u]
    rw [wt, h]
    have := (le_max_right ..).trans hr'.le
    exact le_mul_of_one_le_right (hq.cap_pos _).le (le_max_of_le_left (by linarith))
  intro x hx
  obtain ⟨hx, hz⟩ := Arr.mem_ker.mp hx
  rw [Arr.mem_ker, (g.res_on hq.node hp hr ha).src]
  refine ⟨?_, ?_⟩
  · rwa [show (W.d _ w A).src = W.X _ _ from ((g.wall hq.node).on ha hs).src] at hx
  · have mono := (g.alt hp ha hs (Finset.mem_insert_self ..) hu ⟨rfl, hj.symm⟩).mono
    apply Arr.mono_iff.mp mono
    · rw [show (W.d _ u A).src = W.X _ _ from ((g.wall hp).on ha hu).src]
      exact (g.res_on hq.node hp hr ha).apply_mem _
    rw [← Arr.comp_apply, ← g.res_d hq.node hp hr ha hu, Arr.comp_apply]
    apply g.ker_high hf hp hq.node hr hw hww (ha.add hu.valid_wt) high
    · exact ((g.wall hq.node).on ha hu).apply_mem _
    have comm : W.d _ w _ ⊚ W.d _ u _ = W.d _ u _ ⊚ W.d _ w _ :=
      (g.wall hq.node).comm ha hu hs
    rw [← Arr.comp_apply, comm, Arr.comp_apply, hz, map_zero]

/-- Half-wall kernel inclusion for doubling a point wall. -/
theorem ker_double (g : W.IsGrid s rw m) (h : F.Double w G)
    (hf : s.Point F) (ha : s.Valid rw A) :
    (W.d G w A).ker ≤ (W.res G F A).ker := by
  have he : s.Node (F.erase w) := ⟨hf.face.subset (Finset.erase_subset ..), by
    rw [Finset.card_erase_add_one h.mem, hf.card]⟩
  simpa only [Finset.insert_erase h.mem, ← h.eq] using
    g.ker_half he
      (by rw [Finset.insert_erase h.mem]; exact hf.node)
      (by rw [← h.eq]; exact h.point hf)
      (by rw [Finset.insert_erase h.mem, ← h.eq]; exact h.refines)
      (Finset.notMem_erase _ _) h.fresh ha

end IsGrid

end C05.Grid
end OAI.NumberTheory.BSD.RADCOM
