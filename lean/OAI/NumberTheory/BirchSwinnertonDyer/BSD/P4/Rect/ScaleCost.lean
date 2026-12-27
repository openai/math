module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fork

/-!
# Costs and binary subdivisions through display lenses

The cost of a binary subdivision can be bounded in display terms alone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars



open Real
universe u

theorem le_spoke_delay {s t : Scene} (st : s ≤ t)
    (live : t.mask.Nonempty) {d} (hd : s.Delay d t) :
    d ≤ (s.uniform.connector t.uniform).lo := by
  by_cases e : s.root = t.root
  · rw [Aster.connector_same (show s.uniform.root = t.uniform.root from e)]
    obtain ⟨x,h⟩ := live
    simpa [e] using hd x h
  rw [Aster.connector_move (show s.uniform.root ≠ t.uniform.root from e)]
  have leaf : t.Leaf s.root := ⟨st.1 s.root_mem,e⟩
  apply le_csInf
  · obtain ⟨x,h⟩ := live
    exact ⟨_,1,t.positive h _ leaf⟩
  · rintro a ⟨g,p⟩
    obtain ⟨u,v,h,b,-⟩ := t.vary_leaf live leaf (k := ()) p
    obtain ⟨_,_,_,ok⟩ := t.edge_approach h
    obtain ⟨_,mem⟩ := ok.exists
    exact (hd _ mem).trans b.le

theorem span_uniform_lt {s : Scene} {R} (pos : 0 < R)
    (hs : base.Short R s) {i} (hi : s.Leaf i) :
    (s.uniform.spoke i).span < R := by
  rw [(s.uniform_valid i).span_lt_iff _ pos]
  obtain ⟨a,b,r,f⟩ := hs.2 i hi
  exact ⟨a,b,r, fun _ ↦ f ()⟩

theorem span_sq_T₀ : 200 * T₀ < T₀ ^ 2 := by nlinarith [T₀_large]


namespace Lens
variable (l : Lens) {s t : Scene}

theorem mask_star_nonempty (h : s.mask.Nonempty) : (l.star s).mask.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr ((l.mask_star_empty s).not.mpr h.ne_empty)

theorem delay_star {d} (hd : s.Delay d t) :
    (l.star s).Delay (l.drift s.root t.root d) (l.star t) := by
  intro x hx
  rw [mask_star] at hx
  apply (Aster.delay_scale s (log ∘ l.factor) t (l.drift s.root t.root d)).mpr _ x hx
  convert hd using 1; simp only [drift, Function.comp_apply]; ring

theorem span_small (hs : base.Short (200 * T₀) s) {i} (hi : s.Leaf i) :
    ((l.star s).uniform.spoke i).span ≤ T₀ ^ 2 :=
  (span_uniform_lt (mul_pos (by norm_num) T₀_pos) (l.short_star hs) hi).le.trans span_sq_T₀.le

theorem connector_lo (st : s ≤ t) (live : t.mask.Nonempty) {d} (hd : s.Delay d t) :
    l.drift s.root t.root d ≤
      ((l.star s).uniform.connector (l.star t).uniform).lo :=
  le_spoke_delay (l.star_le_star.mpr st) (l.mask_star_nonempty live) (l.delay_star hd)

theorem connector_span (st : s ≤ t) (h : base.Short (200 * T₀) t) :
    ((l.star s).uniform.connector (l.star t).uniform).span ≤ T₀ ^ 2 := by
  unfold Aster.connector; split
  · simpa [Spoke.span] using sq_nonneg T₀
  · exact l.span_small h ⟨st.1 s.root_mem,by assumption⟩


theorem height_scaled {i} (hi : i ∈ s.face) :
    ((l.star s).uniform.spoke i).height ≤
    l.factor s.root * (s.uniform.spoke i).height := by
  refine Spoke.height_le (fun g t ↦ ?_)
  obtain ⟨t,rfl⟩ := l.drift_surj i s.root t
  change _ * (l.star s).wind i () _ ≤ _
  rw [l.wind_star_drift hi, ← mul_assoc, l.exp_drift_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((s.uniform_valid i).le_height g t) (l.pos _).le

def atLeaf (i r) (w : Unit → Window) :=
  scaleWind w (log (l.factor i)) (log (l.factor r))

theorem star_setWind {i} (hi : i ∈ s.face) (w) :
    l.star (s.setWind i w) =
    (l.star s).setWind i (l.atLeaf i s.root w) := by
  refine Aster.ext rfl rfl ?_
  funext j
  by_cases e : j = i
  · subst j; simp [l.wind_star _ (show i ∈ (s.setWind i w).face from hi), atLeaf]
  rw [Aster.setWind_wind_of_ne _ e]
  by_cases hj : j ∈ s.face
  · rw [l.wind_star _ (show j ∈ (s.setWind i w).face from hj), l.wind_star _ hj,
      Aster.setWind_wind_of_ne _ e]
    rfl
  · exact (l.off_face (s.setWind i w) _ hj).trans
      ((Aster.setWind_wind_of_ne _ e _).trans (l.off_face _ _ hj).symm)


variable (c : BinaryCut ℝ Unit)

/-- Binary subdivision, physical. -/
def split : BinaryCut ℝ Unit where
  parent := l.star c.parent
  i := c.i
  leaf := c.leaf
  u := l.atLeaf c.i c.parent.root c.u
  v := l.atLeaf c.i c.parent.root c.v
  both := l.atLeaf c.i c.parent.root c.both
  hi g t := by
    simp only [atLeaf, l.wind_star _ c.leaf.1, scaleWind_apply, Window.scale_apply, c.hi]
    rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  lo g t := by
    simp only [atLeaf,scaleWind_apply,Window.scale_apply,c.lo]
    rw [mul_min_of_nonneg _ _ (exp_pos _).le]
  sep := c.sep.scale ..

@[simp] theorem split_parent : (l.split c).parent = l.star c.parent := rfl
@[simp] theorem split_left : (l.split c).left = l.star c.left :=
  (l.star_setWind c.leaf.1 _).symm
@[simp] theorem split_right : (l.split c).right = l.star c.right :=
  (l.star_setWind c.leaf.1 _).symm
@[simp] theorem split_meet : (l.split c).meet = l.star c.meet :=
  (l.star_setWind c.leaf.1 _).symm
@[simp] theorem split_i : (l.split c).i = c.i := rfl

theorem slit {δ} (h : c.Slit δ) : (l.split c).Slit δ := by
  intro g t s a b
  simp only [split, atLeaf, scaleWind_apply, Window.scale_apply,
    mul_lt_mul_iff_right₀ (exp_pos _)] at a b
  simpa using h _ _ _ a b

end Lens



variable (c : BinaryCut ℝ Unit)

/-- Pick a separation once in display coordinates. -/
def slit : ℝ := c.sep.choose

theorem slit_pos : 0 < slit c := c.sep.choose_spec.1

theorem slit_spec : c.Slit (slit c) := c.sep.choose_spec.2

/-- Binary subdivision payment, in display units. Pay at all punctures. -/
def jaw : ℝ :=
  (c.parent.uniform.spoke c.i).height *
    (2 * T₀ ^ 2 + log (1 + 2 * T₀ ^ 2 / slit c))

theorem jaw_nonneg : 0 ≤ jaw c :=
  mul_nonneg (c.parent.uniform_valid _).height_nonneg (add_nonneg (by positivity)
    (log_nonneg (le_add_of_nonneg_right (by have := slit_pos c; positivity))))

/-- Guard paid at all punctures together. -/
def bar (p : Site) (c : BinaryCut ℝ Unit) : PVec p.cfg :=
  Finsupp.equivFunOnFinite.symm fun _ ↦ jaw c

@[simp] theorem bar_eval (p : Site) (v) : bar p c v = jaw c :=
  Finsupp.equivFunOnFinite_symm_apply_apply ..

theorem bar_nonneg (p : Site) : 0 ≤ bar p c :=
  fun _ ↦ by simp [jaw_nonneg]


namespace Lens

@[simp] theorem pole_zero (l : Lens) (S : Finset Nat.Primes) (i) :
    l.pole i (0 : Wide.Pole (Common.SPlace ℚ S)) = 0 := by
  ext v
  by_cases hv : v ∈ Common.Splaces ℚ S
  · exact (l.pole_val i _ ⟨v,hv⟩).trans (l.depth_zero i)
  · exact l.pole_off i _ hv

/-- Binary subdivision with paid fence. -/
theorem fenced (l : Lens) (p : Site) (c : BinaryCut ℝ Unit)
    (hs : base.Short (200 * T₀) c.parent) (T : Ribbon) :
    Ribbon.Fenced (T.plain (l.star c.parent)) (T.plain (l.star c.left))
      (T.plain (l.star c.right)) (T.plain (l.star c.meet)) c.i
      (l.pole c.parent.root (bar p c)) := by
  let w := (l.star c.parent).uniform.spoke c.i
  have valid : w.Valid := (l.star c.parent).uniform_valid c.i
  rw [← l.split_left c, ← l.split_right c, ← l.split_meet c]
  have span := l.span_small hs c.leaf
  have cost : w.height * (2 * T₀ ^ 2 + log (1 + 2 * T₀ ^ 2 / Rect.slit c)) ≤
      l.factor c.parent.root * jaw c := by
    rw [jaw, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right (l.height_scaled c.leaf.1)
    exact add_nonneg (by positivity)
      (log_nonneg (le_add_of_nonneg_right (by have := slit_pos c; positivity)))

  apply (l.split c).fenced T (slit_pos c) (l.slit c (slit_spec c))
  · rw [← l.pole_zero p.S c.parent.root, l.pole_le_pole]
    exact bar_nonneg _ _
  · change w.wire _ ≤ l.pole _ (bar p c) (Common.SPlace.arch p.S)
    erw [l.pole_val, bar_eval, l.depth_eq]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ valid.height_nonneg) cost
    have := valid.span_nonneg
    have := slit_pos c
    refine add_le_add (span.trans (by linarith [sq_nonneg T₀])) ?_
    gcongr
  · intro q small
    have hq : q ∈ p.S := p.guard.spaced.mem (small.trans span)
    change w.height * _ ≤ l.pole _ (bar p c) (Common.SPlace.rat q hq)
    erw [l.pole_val, bar_eval, l.depth_eq]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ valid.height_nonneg) cost
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left span (by norm_num)) ?_
    exact log_nonneg (le_add_of_nonneg_right (by have := slit_pos c; positivity))

end Lens


namespace Backdrop

variable {C : Context}

/-- Change units on the indicated axes by a common positive factor. -/
structure Zoom (D E : Backdrop C) (A : Set ℝ) (z : ℝ) : Prop where
  pos : 0 < z
  scale (i) (hi : i ∈ A) : E.factor i = z * D.factor i
  width (i) (hi : i ∈ A) : E.width i = z * D.width i

namespace Zoom

variable {D E : Backdrop C} {A : Set ℝ} {z : ℝ} (h : D.Zoom E A z)
include h

theorem mono {A'} (sub : A' ⊆ A) : D.Zoom E A' z :=
  ⟨h.pos,fun _ hi ↦ h.scale _ (sub hi),fun _ hi ↦ h.width _ (sub hi)⟩

theorem symm : E.Zoom D A z⁻¹ :=
  ⟨inv_pos.mpr h.pos, fun i hi ↦ by rw [h.scale i hi, inv_mul_cancel_left₀ h.pos.ne'],
    fun i hi ↦ by rw [h.width i hi, inv_mul_cancel_left₀ h.pos.ne']⟩

theorem depth {i} (hi : i ∈ A) (x) : E.depth i x = z * D.depth i x := by
  rw [E.depth_eq, D.depth_eq, h.scale i hi, mul_assoc]

theorem cut {i} (hi : i ∈ A) (x) : E.cut i x = D.cut i x + log z := by
  rw [E.cut_eq, D.cut_eq, h.scale i hi, log_mul h.pos.ne' (D.pos i).ne']; ring

variable {s t : Scene}


theorem spoke (hs : ↑s.face ⊆ A) {i} (hi : i ∈ s.face) :
    Spoke.Zoom z ((D.star s).uniform.spoke i) ((E.star s).uniform.spoke i) := by
  refine ⟨h.pos, fun g t ↦ ?_⟩
  change (E.star s).wind i () t = _ * ((D.star s).wind i () t)
  rw [E.wind_star s hi, D.wind_star s hi,
    scaleWind_apply, scaleWind_apply, Window.scale_apply, Window.scale_apply,
    exp_log (D.pos _), exp_log (E.pos _),
    h.scale i (hs hi), h.scale _ (hs s.root_mem),
    log_mul h.pos.ne' (D.pos _).ne', log_mul h.pos.ne' (D.pos _).ne',
    add_sub_add_left_eq_sub, mul_assoc]

theorem connector (st : s ≤ t) (ht : ↑t.face ⊆ A) :
    Spoke.Zoom z ((D.star s).uniform.connector (D.star t).uniform)
      ((E.star s).uniform.connector (E.star t).uniform) := by
  simp only [Aster.connector, Aster.uniform_root, Lens.root_star]
  split
  · exact ⟨h.pos,by simp⟩
  exact h.spoke ht (st.1 s.root_mem)

end Zoom

theorem Standard.zoom {D E : Backdrop C} (d : D.Standard) (e : E.Standard)
    {A : Set ℝ} {z} (pos : 0 < z)
    (hz : ∀ i ∈ A, E.factor i = z * D.factor i) :
    D.Zoom E A z :=
  ⟨pos,hz,fun i hi ↦ by rw [e i, d i, hz i hi, mul_assoc]⟩

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
