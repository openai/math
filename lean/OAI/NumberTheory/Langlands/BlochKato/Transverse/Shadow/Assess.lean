module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Surcharge

/-! Cancellation of polygon, sending height to infinity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

namespace Shadow

variable (o : Shadow F) (Y : m.Index → ℝ → F) (C : FlagChain F.Generic n)

def tally := ∑ i, (ding o.g o.M (C.lo i) (C.hi i)).toReal

private def capital (k : F) (P : Curve m) (x) :=
  2 * (o.g (o.M.tip x) k).toReal + 2 * ⟪P,o.profile Y x⟫ - rk x * ‖P‖^2

private def center (i : Fin n) := (C.mass i)⁻¹ • o.slope Y C i

variable {o Y C} {P total : Curve m} {twice w : ℝ}

private lemma offset (P e : Curve m) {r : ℝ} (hr : r ≠ 0) :
    ‖e‖^2 / r = r * ‖P - r⁻¹ • e‖^2 + 2*⟪P,e⟫ - r*‖P‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp; ring

lemma eval_pos (pos : ∀ s, 0 < P.curv s) (s : m.Index) : 0 < P.eval s.val :=
  Finset.sum_pos (fun i _ => mul_pos (pos i) (lt_min i.pos s.pos)) ⟨s,Finset.mem_univ s⟩

private lemma ample (pos : ∀ s, 0 < P.curv s) (E : Curve m) (w : ℝ) :
    ∀ᶠ t : ℝ in atTop, Room w (t • P) (t • P - E) := by
  have each (s : m.Index) := ((eventually_ge_atTop (E.curv s / P.curv s)).and
    ((eventually_gt_atTop (E.eval s.val / P.eval s.val)).and
      ((eventually_ge_atTop (w/P.eval s.val)).and
        (eventually_ge_atTop ((w+2*E.eval s.val) / P.eval s.val)))))
  filter_upwards [eventually_all.mpr each] with t h
  constructor
  · intro s
    exact sub_nonneg.mpr ((div_le_iff₀ (pos s)).mp (h s).1)
  · intro s
    simpa using (div_lt_iff₀ (eval_pos pos s)).mp (h s).2.1
  · intro s
    simpa using (div_le_iff₀ (eval_pos pos s)).mp (h s).2.2.1
  · intro s
    simp
    linarith only [(div_le_iff₀ (eval_pos pos s)).mp (h s).2.2.2]

private lemma surcharge_limit (pos : ∀ s, 0 < P.curv s) (E : Curve m) (i : Fin n) :
    Tendsto (fun t : ℝ => o.surcharge Y C w i (t • P - E)) atTop
      (𝓝 (o.surcharge Y C w i P)) := by
  have aff (a b : ℝ) : Tendsto (fun t => a - b/t) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
  refine tendsto_finsetSum _ fun s _ => Tendsto.mul_const _ ?_
  refine ((aff _ (E.curv s)).div (aff _ (E.eval s.val)) (eval_pos pos s).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp
  field_simp

variable [F.Sound] [AxisAPI] [BasicAPI]

lemma Clean.boundaries (c : o.Clean C) (h : ∀ s, o.Floats s.val (Y s) (total.eval s.val)) :
    o.profile Y ⊥ = 0 ∧ o.profile Y ⊤ = total := by
  constructor
  · apply ReadsAt.bot (g := o.g) (M := o.M) (Y := Y)
    intro s
    simpa only [C.cut_zero,profile_eval] using c.read (h s) s.pos 0
  · refine Curve.eval_ext fun s => ?_
    have t := c.read (h s) s.pos (Fin.last n)
    rw [C.cut_last, Model.tip_top, F.basic.rk_top] at t
    rw [profile_eval]
    exact neg_injective (t.unique (h s).total)

private lemma assess (c : o.Clean C) (h : ∀ s, o.Floats s.val (Y s) (total.eval s.val))
    {Z : m.Index → ℝ → F} {k}
    (near : o.Near Y Z) (rolls : ∀ s, F.Rolls o.p s.val (Z s))
    (reach : Reaches o.g k Z P) (budget : Budgeted o.g o.M k P total twice)
    (hw : 0 ≤ w) (room : ∀ i, Room w P (P - center o Y C i)) :
    Radar.strain C (o.profile Y) +
      2 * ∑ i, o.surcharge Y C w i (P - center o Y C i) ≤
      2 * o.tally C + twice := by
  let cap := capital o Y k P
  have cap_le : cap ⊤ - cap ⊥ ≤ twice := by
    obtain ⟨bot,top⟩ := c.boundaries h
    simp [cap,capital,bot,top,F.basic.rk_top]
    linear_combination 2*budget.2
  refine le_trans ?_ (add_le_add le_rfl cap_le)
  rw [← C.sum_sub cap, tally, Radar.strain, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let src := fragment o.M (C.lo i) (C.hi i) k
  have ft x : o.g (o.M.tip x) k ≠ ⊤ :=
    ne_top_of_le_ne_top budget.1 (o.g.mono_left (o.M.tip_le _))
  have splice := fragment_split o.M o.g (C.le i) k
  have fk : o.g (o.space C i) src ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (splice ▸ ENNReal.add_ne_top.mpr ⟨c.intact i,ft _⟩)).1
  have eq := congrArg ENNReal.toReal splice
  rw [ENNReal.toReal_add (c.intact i) (ft _), ENNReal.toReal_add fk (ft _)] at eq
  have pos := (c.positive i).ne'
  have cost := c.surcharge_le h near rolls i
    (fun s => le_zero_iff.mp ((fragment_loss ..).trans_eq (reach s)))
    contained fk hw (room i) (by rw [smul_sub, center, smul_inv_smul₀ pos])
  rw [offset P _ pos, inner_sub_right]
  unfold cap capital
  unfold center slope FlagChain.mass at cost ⊢
  linear_combination 2*cost - 2*eq

lemma Clean.chunks (c : o.Clean C)
    (pos : ∀ s, 0 < P.curv s) (h : o.Paid Y total P twice) (hw : 0 ≤ w) :
    Radar.strain C (o.profile Y) + 2 * ∑ i, o.surcharge Y C w i P ≤
      2 * o.tally C + twice := by
  refine le_of_forall_pos_le_add fun ε he =>
    le_of_tendsto_of_frequently (tendsto_const_nhds.add
      ((tendsto_finsetSum _ fun i _ => surcharge_limit pos (center o Y C i) i).const_mul 2)) ?_
  refine ((h.witnesses ε he).and_eventually (eventually_all.mpr fun i =>
    ample pos (center o Y C i) w)).mono ?_
  rintro t ⟨⟨Z,rolls,near,k,reach,budget⟩,room⟩
  exact (assess c h.valid near rolls reach budget hw room).trans_eq (add_assoc ..).symm
