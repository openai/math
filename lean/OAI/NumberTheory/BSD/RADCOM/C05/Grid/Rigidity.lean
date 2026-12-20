module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Kernel

/-!
# Quotient rigidity

For grids with rational widths, quotient by a stable subgrid is a grid.

First, the required monic first arrows always persist. From a
nonnegative tangent width on, the entire left exact chain in a
grid is short exact by capacity additivity. Thus it passes to
the quotient there. For negative tangent width the vanishing
of the middle kernel is tested by multiplying up to tangent
width zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {k : Kinds} {s : Shape k} {F : Face} {A B : HMat ℕ}
variable {C : Sheet} {T : Tower} {m n : ℝ}

namespace Shape

variable [HMat.RegionTheory]

theorem Curve.cap_add (hf : s.Curve F) {rw : Bool}
    (ha : s.Valid rw A) (hb : s.Valid rw B)
    (a : F.cost.TLe 0 A) (b : F.cost.TLe 0 B) :
    s.cap F (A+B) = s.cap F A + s.cap F B := by
  have h := hf.face.isCost
  obtain ⟨x, hx, hi, -⟩ := h.exists_curve_col hf.rank
  have z := (show s.Valid rw 0 from .zero).rowLE
  rw [h.tle_curve hf.rank z ha.rowLE hx hi, HMat.zero_quad] at a
  rw [h.tle_curve hf.rank z hb.rowLE hx hi, HMat.zero_quad] at b
  unfold cap
  rw [h.capacity_curve hf.rank (ha.add hb).rowLE hx hi,
    h.capacity_curve hf.rank ha.rowLE hx hi, h.capacity_curve hf.rank hb.rowLE hx hi,
    HMat.add_quad, max_eq_left (add_nonneg a b), max_eq_left a, max_eq_left b]
  ring


theorem Node.cap_cut {rw : Bool} (hf : s.Node F) {w : Wall ℤ}
    (hg : s.IsFace (insert w F)) (hw : w ∉ F)
    (ha : s.Valid rw A) (a : F.cost.TLe 0 A) :
    s.cap F (A+w.wt) = s.cap F A + s.cap (insert w F) (A+w.wt) := by
  have c : s.Curve F :=
    ⟨hf.face, le_antisymm (by simpa [hw] using hg.card_le) hf.le⟩
  have hm := Finset.mem_insert_self w F
  have hs := (hg.step' hm).ofRat rw
  rw [c.cap_add ha hs.valid_wt a (.of_le hs.steps.nonneg)]
  congr 1
  conv_rhs =>
    rw [cap, Face.cost_insert hw, add_comm w.wt]
  exact (hf.face.isCost.capacity_curve_ray_cost c.rank _ hs.ray.rowLE
    (hg.not_rowLE_of_insert hw) (hg.pos hm)).symm

theorem Node.cap_cross (hf : s.Node F) {rw : Bool} {D : HMat ℕ}
    (ha : s.Valid rw A) (hb : s.Valid rw B) (hd : s.Valid rw D)
    (a : F.cost.TLe 0 A) (b : F.cost.TLe 0 B) (d : F.cost.TLe 0 D) :
    s.cap F (A+B) + s.cap F (A+D) = s.cap F A + s.cap F (A+B+D) := by
  rcases hf.cases with p | c
  · simp only [p.cap_eq]
  · rw [c.cap_add ha hd a d, c.cap_add (ha.add hb) hd (by simpa using a.add b) d]
    ring

/-- At a node with negative tangent width, adding one transverse
wall can bring the tangent width to zero. -/
theorem Node.correct (hf : s.Node F) (ha : s.Valid false A) (bad : ¬ F.cost.TLe 0 A) :
    ∃ w : Wall ℤ, s.Step false w ∧ s.Node (insert w F) ∧ w ∉ F ∧
      F.cost.TLe 0 (w.wt+A) ∧ s.cap F (w.wt+A) = 0 := by
  have z : s.Valid false 0 := .zero
  rcases hf.cases with p | c
  · exact (bad (p.teq z ha).tle).elim
  have h := hf.face.isCost
  obtain ⟨x, hx, hi, -⟩ := h.exists_curve_col c.rank
  rw [h.tle_curve c.rank z.rowLE ha.rowLE hx hi, HMat.zero_quad, not_le] at bad
  have hp : 0 < s.cap F (-A) := by
    rw [cap, h.capacity_curve c.rank ha.neg.rowLE hx hi, HMat.neg_quad]
    exact div_pos (mul_pos hf.face.cap_self_pos (lt_max_of_lt_left (neg_pos.mpr bad))) hi
  obtain ⟨P, cp⟩ := hf.face.exists_critical ha.neg hp
  have ne : F ≠ P := by
    intro e
    have cf := c.card
    rw [e, cp.point.card] at cf
    omega
  obtain ⟨w, hm, hw⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne cp.subset ne)
  have eq : insert w F = P :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hm cp.subset)
      (by simp [hw, cp.point.card, c.card])
  have te : F.cost.TEq 0 (w.wt+A) := by
    have e := cp.teq
    rw [← eq, Face.cost_insert hw] at e
    have v : F.cost.TEq (-A) w.wt := by
      simpa using e.trans ((HMat.TEq.refl _ _).add F.cost.teq_self_zero)
    simpa using v.add (.refl _ A)
  refine ⟨w, cp.point.face.step' hm, eq.symm ▸ cp.point.node, hw, te.tle, ?_⟩
  rw [← hf.face.cap_congr te, cap, h.capacity_curve c.rank z.rowLE hx hi]
  simp

end Shape

namespace Grid

variable {W : Grid T C} {U : Face → HMat ℕ → C.Cut} {rw : Bool}

section Short

variable [HMat.RegionTheory] [C.Length] [C.Linear KB]

theorem IsGrid.mid_rk (g : W.IsGrid s rw m) (hf : s.Node F) (ha : s.Valid rw A)
    (a : F.cost.TLe 0 A) {p : Pattern T} (hp : p.Valid s rw F) :
    (p.mid W F A).rk = (W.X F A).rk + (W.X (p.tgtF F) (p.tgtA A)).rk := by
  rw [g.rk hf ha, g.rk (hp.target hf ha).1 (hp.target hf ha).2]
  cases hp with
  | cut hs hn hw =>
      simp only [Pattern.mid, Pattern.tgtF, Pattern.tgtA]
      rw [g.rk hf (ha.add hs.valid_wt), hf.cap_cut hn.face hw ha a, mul_add]
  | wall hs ht =>
      simp only [Pattern.mid, Pattern.tgtF, Pattern.tgtA]
      rw [Ob.rk_plus, g.rk hf (ha.add hs.valid_wt), g.rk hf (ha.add ht.valid_wt),
        ← mul_add, ← mul_add, hf.cap_cross ha hs.valid_wt ht.valid_wt a
          (.of_le hs.steps.nonneg) (.of_le ht.steps.nonneg)]
  | @mark H x y hs step =>
      simp only [Pattern.mid, Pattern.tgtF, Pattern.tgtA]
      have b : F.cost.TLe 0 H := by
        apply HMat.TLe.of_le
        obtain ⟨c, u, q, -, hq, rfl⟩ := step
        exact smul_nonneg hq.le u.sq_nonneg
      rw [Ob.rk_plus, g.rk hf (ha.add (hs.valid rw)),
        ← mul_add, ← mul_add, hf.cap_cross ha (hs.valid rw) (hs.valid rw) a b b]

/-- At a nonnegative tangent width, grid exactness is short exactness. -/
theorem IsGrid.short [C.Ranked] (g : W.IsGrid s rw m)
    (hf : s.Node F) (ha : s.Valid rw A) (a : F.cost.TLe 0 A)
    {p : Pattern T} (hp : p.Valid s rw F) :
    ShortExact (p.left W F A) (p.right W F A) := by
  obtain ⟨mono, ex⟩ := g.rigLex hf ha hp
  refine ⟨ex, mono, Arr.epi_iff_len.mpr ?_⟩
  have l := hp.left_on hf ha g.typed
  have r := hp.right_on hf ha g.typed
  have eq := ex.rk_eq
  rw [mono.len_eq, l.src, l.tgt, g.mid_rk hf ha a hp] at eq
  rw [r.tgt, add_left_cancel eq]

end Short

section Shift

variable [C.Linear KB]

theorem Laws.wall_shift {D : GridDom} (g : W.Laws D) {w : Wall ℤ} (hs : D.Step w) :
    W.Hom D (W.shift w.wt) (fun F A => W.d F w A) := by
  simpa using g.cross_d ((show D ≤ D from le_rfl).shift_zero) hs

end Shift

theorem KillsMembers.quot [C.Coker] {D : GridDom} (k : W.KillsMembers D)
    (t : W.Typed D) (u : W.Stable D U) : (W.quot U).KillsMembers D := by
  intro F A w hf ha hs hm
  have e := (u.proj t).d hf ha hs
  have on := (t.quot U).d hf ha hs
  intro x

  obtain ⟨y, -, eq⟩ := Arr.epi_iff.mp (proj_epi W U F A)
    (by rw [((u.proj t).on hf ha).tgt]; exact Ob.id_mem _ x)
  rw [← Arr.apply_id on.src x, ← eq, ← Arr.comp_apply, ← e, Arr.comp_apply,
    k hf ha hs hm, map_zero]

namespace StableGrid

variable [HMat.RegionTheory] [C.Length] [C.Ranked] [C.Ab] [C.Linear KB]

private theorem quot_pattern (u : W.StableGrid s rw n U) (g : W.IsGrid s rw m)
    (hf : s.Node F) (ha : s.Valid rw A) {p : Pattern T} (hp : p.Valid s rw F) :
    (p.left (W.quot U) F A).Mono ∧
    (∀ x ∈ (p.left (W.quot U) F A).src.full,
      p.right (W.quot U) F A (p.left (W.quot U) F A x) = 0) ∧
    (F.cost.TLe 0 A → Exact (p.left (W.quot U) F A) (p.right (W.quot U) F A)) := by
  have i := u.incl g.typed
  have j := u.proj g.typed
  have t := g.typed
  have s' := u.sub.typed
  have q := t.quot U
  obtain ⟨mono, ex⟩ := g.rigLex hf ha hp
  obtain ⟨-, exs⟩ := u.sub.rigLex hf ha hp
  have il := hp.left_comm hf ha s' t i
  have ir := hp.right_comm hf ha s' t i
  have jl := hp.left_comm hf ha t q j
  have jr := hp.right_comm hf ha t q j
  obtain ⟨hn, hb⟩ := hp.target hf ha
  have c (G B) : ShortExact (W.incl U G B) (W.proj U G B) := Ob.shortExact ..
  have cm := hp.middle_short ha (fun _ _ => c _ _)
  have im := hp.middle_on hf ha i
  have jm := hp.middle_on hf ha j
  have lm := hp.left_on hf ha t
  have rm := hp.right_on hf ha t
  have rs := hp.right_on hf ha s'
  have lq := hp.left_on hf ha q
  have rq := hp.right_on hf ha q
  constructor
  · rw [Arr.mono_iff]
    intro x hx hz
    obtain ⟨y, hy, rfl⟩ := Arr.epi_iff.mp (c F A).epi
      (y := x) (by rwa [(j.on hf ha).tgt, ← lq.src])
    have v : p.left W F A y ∈ (p.middle F A (W.proj U)).src.full := by
      rw [jm.src]
      exact lm.apply_mem _
    obtain ⟨b, hb', e⟩ := cm.toExact.lift v
      (by rw [← Arr.comp_apply, jl, Arr.comp_apply, hz])
    have bz : p.right (W.sub U) F A b = 0 := by
      apply Arr.mono_iff.mp (c (p.tgtF F) (p.tgtA A)).mono
      · rw [(i.on hn hb).src]
        exact rs.apply_mem _
      rw [← Arr.comp_apply, ir, Arr.comp_apply, e, ex.apply_apply]
    rw [im.src, ← rs.src] at hb'
    obtain ⟨a, -, rfl⟩ := exs.lift hb' bz
    rw [← Arr.comp_apply, il, Arr.comp_apply] at e
    rw [(j.on hf ha).src, ← lm.src] at hy
    rw [← mono.inj _ hy e, (c F A).toExact.apply_apply]
    rw [lm.src]
    exact (i.on hf ha).apply_mem _
  have zero : ∀ x ∈ (p.left (W.quot U) F A).src.full,
      p.right (W.quot U) F A (p.left (W.quot U) F A x) = 0 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Arr.epi_iff.mp (c F A).epi
      (y := x) (by rwa [(j.on hf ha).tgt, ← lq.src])
    rw [← Arr.comp_apply (p.left ..), ← jl, Arr.comp_apply,
      ← Arr.comp_apply (p.right ..), ← jr, Arr.comp_apply, ex.apply_apply, map_zero]
  refine ⟨zero, fun a => Exact.of_el (lq.tgt.trans rq.src.symm) zero ?_⟩
  intro x hx hz
  obtain ⟨y, hy, rfl⟩ := Arr.epi_iff.mp cm.epi (y := x) (by rwa [jm.tgt, ← rq.src])
  rw [← Arr.comp_apply, ← jr, Arr.comp_apply] at hz
  obtain ⟨b, hb', e⟩ := (c _ _).toExact.lift
    (by rw [(j.on hn hb).src]; exact rm.apply_mem _) hz
  rw [(i.on hn hb).src, ← rs.tgt] at hb'
  obtain ⟨z, -, rfl⟩ := Arr.epi_iff.mp (u.sub.short hf ha a hp).epi hb'
  rw [← Arr.comp_apply, ir, Arr.comp_apply] at e
  have w : y - p.middle F A (W.incl U) z ∈ (p.right W F A).src.full := by
    rw [jm.src] at hy
    rw [rm.src]
    exact Cut.sub_mem _ hy (im.apply_mem _)
  obtain ⟨a, -, e'⟩ := ex.lift w (by rw [map_sub, e, sub_self])
  refine ⟨W.proj U F A a, by rw [lq.src]; exact (j.on hf ha).apply_mem _, ?_⟩
  rw [← Arr.comp_apply, ← jl, Arr.comp_apply, e', map_sub, cm.toExact.apply_apply, sub_zero]

omit [HMat.RegionTheory] [C.Ranked] in
theorem quot_rk (u : W.StableGrid s rw n U) (g : W.IsGrid s rw m)
    (hf : s.Node F) (ha : s.Valid rw A) :
    ((W.quot U).X F A).rk = (m-n) * s.cap F A := by
  rw [quot_X, Ob.rk_quot (u.le hf ha), g.rk hf ha, u.len_eq hf ha, sub_mul]

variable [T.BasicLaws]

/-- Quotient by a stable subgrid is a grid. -/
theorem quot (u : W.StableGrid s false n U) (g : W.IsGrid s false m) :
    (W.quot U).IsGrid s false (m-n) := by
  have l := g.toLaws.quot (s.dom_closed _) u.toStable
  suffices e : (W.quot U).RigLex s false from
    ⟨e.regular l (g.killsMembers.quot g.typed u.toStable),
      e.cuts, fun hf ha => u.quot_rk g hf ha⟩
  intro F A p hf ha hp
  obtain ⟨mono, zero, good⟩ := u.quot_pattern g hf ha hp
  refine ⟨mono, ?_⟩
  by_cases a : F.cost.TLe 0 A
  · exact good a
  have t := l.typed
  have left := hp.left_on hf ha t
  have right := hp.right_on hf ha t
  apply Exact.of_el (left.tgt.trans right.src.symm) zero
  intro x hx hz
  obtain ⟨w, hs, hn, hw, b, cap⟩ := hf.correct ha a
  have h := l.wall_shift hs
  have bm := hp.middle_mono (f := fun G B => (W.quot U).d G w B) ha
    (fun _ hb => (u.quot_pattern g hf hb (.cut hs hn hw)).1)
  have bo := hp.middle_on hf ha h
  suffices x = 0 from ⟨0, Cut.zero_mem _, (map_zero _).trans this.symm⟩
  apply Arr.mono_iff.mp bm (by rwa [bo.src, ← right.src])
  have hb := hs.valid_wt.add ha
  have ex := (u.quot_pattern g hf hb hp).2.2 b
  have t' := t.shift hs.valid_wt.dom_shift
  rw [← Pattern.left_shift, ← Pattern.right_shift] at ex
  obtain ⟨y, hy, e⟩ := ex.lift
    (by rw [(hp.right_on hf ha t').src]; exact bo.apply_mem x)
    (by rw [← Arr.comp_apply, ← hp.right_comm hf ha t t' h, Arr.comp_apply, hz, map_zero])
  have r := u.quot_rk g hf hb
  rw [cap, mul_zero] at r
  rw [(hp.left_on hf ha t').src, shift_X, Ob.rk_eq_zero.mp r, Cut.mem_bot] at hy
  rw [← e, hy, map_zero]

end StableGrid
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05

/-!
## Consequences of grid rigidity

Operations of taking images and finite sums on stable subgrids.
One-point detection principles.
-/


namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open scoped Classical

variable [HMat.RegionTheory]
variable {T : Tower} [T.BasicLaws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Linear KB]
variable {k : Kinds} {s : Shape k}
variable {W Z : Grid T C} {U V : Face → HMat ℕ → C.Cut} {f : Face → HMat ℕ → C.Arr}
  {F P : Face} {A B : HMat ℕ} {m n l : ℝ}

theorem Hom.stableGrid_im (h : W.Hom (s.dom false) Z f)
    (g : W.IsGrid s false m) (z : Z.IsGrid s false n) :
    ∃ m', Z.StableGrid s false m' (fun F A => (f F A).im) := by
  let U := fun F A => (f F A).ker
  obtain ⟨m', u⟩ := h.stableGrid_ker g z
  have q := u.quot g
  have j := u.proj g.typed
  have ker : ∀ ⦃F A⦄, s.Node F → s.Valid false A →
      (W.proj U F A).ker = (f F A).ker := fun _ _ hf ha => Ob.ker_proj (u.le hf ha)
  have k := h.outOf j (s.dom_closed _) q.typed (fun _ _ _ _ => proj_epi ..)
    (fun _ _ hf ha => (ker hf ha).le)
  refine ⟨_, k.stableGrid q z.typed ?_ ?_⟩
  · intro F A hf ha
    exact Arr.mono_outOf (proj_epi ..)
      ((h.on hf ha).src.trans (j.on hf ha).src.symm) (ker hf ha).symm
  · intro F A hf ha
    exact Arr.im_outOf (proj_epi ..)
      ((h.on hf ha).src.trans (j.on hf ha).src.symm) (ker hf ha).le

theorem Hom.stableGrid_map (h : W.Hom (s.dom false) Z f)
    (g : W.IsGrid s false m) (z : Z.IsGrid s false n)
    (u : W.StableGrid s false l U) :
    ∃ m', Z.StableGrid s false m' (fun F A => (f F A).map (U F A)) := by
  obtain ⟨m', v⟩ := (h.comp (u.incl g.typed)).stableGrid_im u.sub z
  exact ⟨m', v.congr z.typed (fun _ _ hf ha => by
    rw [Arr.im_comp, incl, Ob.im_incl (u.le hf ha)])⟩

theorem IsGrid.stableGrid_sum (g : W.IsGrid s false m)
    {ι : Type*} [Fintype ι] {U : ι → Face → HMat ℕ → C.Cut} {n : ι → ℝ}
    (u : ∀ i, W.StableGrid s false (n i) (U i)) :
    ∃ m', W.StableGrid s false m' (fun F A => Finset.univ.sup fun i => U i F A) := by
  have a := stack_stacked .canon (fun i => (u i).sub.typed)
  have b := a.isGrid (fun i => (u i).sub)
  have c := a.desc g.typed (fun i => (u i).incl g.typed)
  obtain ⟨m', v⟩ := c.stableGrid_im b g
  refine ⟨m', v.congr g.typed ?_⟩
  intro F A hf ha
  rw [Sheet.Stack.im_desc _ (fun i => ((u i).incl g.typed).on hf ha)]
  exact Finset.sup_congr rfl (fun i _ => Ob.im_incl ((u i).le hf ha))

theorem StableGrid.sup (u : W.StableGrid s false n U)
    (v : W.StableGrid s false l V) (g : W.IsGrid s false m) :
    ∃ m', W.StableGrid s false m' (fun F A => U F A ⊔ V F A) := by
  have h : ∀ b : Bool, W.StableGrid s false (cond b n l) (cond b U V) := by
    intro b
    cases b
    · exact v
    · exact u
  simpa [sup_comm] using g.stableGrid_sum h

/-! ## Detection -/

namespace StableGrid

omit [T.BasicLaws] in
theorem bot_of_point (u : W.StableGrid s false n U)
    (hp : s.Point P) (hb : s.Valid false B)
    (hz : U P B = ⊥) (hf : s.Node F) (ha : s.Valid false A) :
    U F A = ⊥ := by
  rw [← Cut.len_eq_zero, u.len_eq hp.node hb, mul_eq_zero,
    or_iff_left (hp.cap_pos B).ne'] at hz
  rw [← Cut.len_eq_zero, u.len_eq hf ha, hz, zero_mul]

/-- Containment detected at one point and width. -/
theorem le_of_point (u : W.StableGrid s false n U)
    (v : W.StableGrid s false l V) (g : W.IsGrid s false m)
    (hp : s.Point P) (hb : s.Valid false B)
    (h : U P B ≤ V P B) (hf : s.Node F) (ha : s.Valid false A) :
    U F A ≤ V F A := by
  obtain ⟨_, w⟩ := (v.proj g.typed).stableGrid_map g (v.quot g) u
  have test : ∀ ⦃F A⦄, s.Node F → s.Valid false A →
      ((W.proj V F A).map (U F A) = ⊥ ↔ U F A ≤ V F A) := by
    intro F A hf ha
    rw [Arr.map_eq_bot_iff (by rw [proj, Ob.src_proj]; exact u.le hf ha),
      proj, Ob.ker_proj (v.le hf ha)]
  exact (test hf ha).mp (w.bot_of_point hp hb ((test hp.node hb).mpr h) hf ha)

theorem eq_of_point (u : W.StableGrid s false n U)
    (v : W.StableGrid s false l V) (g : W.IsGrid s false m)
    (hp : s.Point P) (hb : s.Valid false B)
    (h : U P B = V P B) (hf : s.Node F) (ha : s.Valid false A) :
    U F A = V F A :=
  le_antisymm (u.le_of_point v g hp hb h.le hf ha) (v.le_of_point u g hp hb h.ge hf ha)

end StableGrid

theorem Hom.map_le_of_point (h : W.Hom (s.dom false) Z f)
    (g : W.IsGrid s false m) (z : Z.IsGrid s false n) {l' : ℝ}
    (u : W.StableGrid s false l U) (v : Z.StableGrid s false l' V)
    (hp : s.Point P) (hb : s.Valid false B)
    (hle : (f P B).map (U P B) ≤ V P B)
    (hf : s.Node F) (ha : s.Valid false A) :
    (f F A).map (U F A) ≤ V F A := by
  obtain ⟨_, k⟩ := h.stableGrid_map g z u
  exact k.le_of_point v z hp hb hle hf ha

theorem Hom.map_eq_of_point (h : W.Hom (s.dom false) Z f)
    (g : W.IsGrid s false m) (z : Z.IsGrid s false n) {l' : ℝ}
    (u : W.StableGrid s false l U) (v : Z.StableGrid s false l' V)
    (hp : s.Point P) (hb : s.Valid false B)
    (he : (f P B).map (U P B) = V P B)
    (hf : s.Node F) (ha : s.Valid false A) :
    (f F A).map (U F A) = V F A := by
  obtain ⟨_, k⟩ := h.stableGrid_map g z u
  exact k.eq_of_point v z hp hb he hf ha

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
