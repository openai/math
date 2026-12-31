module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene

/-!
# External coefficients: exact rank, saturation and zero free potential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet Mark

variable {D : DivSys} {F : Fam D} [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]

namespace External

open _root_.Filter _root_.Topology Fam
open scoped ENNReal

variable (e : External F E)

include e
theorem supported (h : F.Localized) (x : E) : Supported x := by
  obtain ⟨s,hs,hx⟩ := h (e.inc x)
  exact ⟨s,hs,fun g hg => e.injective ((e.inc_smul ..).trans (hx g hg))⟩

variable [CutOK E]
theorem ell_free {x : E} (hx : Supported x) (w) :
    (F.ell w (F.scalar 0 ⊓ e.inc x) ⊥).toReal = vol w * rk x := by
  obtain ⟨s,hs,hx⟩ := hx
  have d : Apart (F.scalar 0) x :=
    ⟨∅,s, Local.empty,hs,fun g _ => smul_scalar .., hx, (Set.disjoint_empty _).symm⟩
  rw [e.length w (F.small_scalar _) d, F.free_rank, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (rk_nonneg _), ENNReal.toReal_ofReal (vol_nonneg _), mul_comm]

variable [F.Sound] [BasicAPI]

theorem band_free {x : E} (hx : Supported x) (i a) :
    (F.band i a (F.scalar 0 ⊓ e.inc x) ⊥).toReal = max a 0 * rk x := by
  apply tendsto_nhds_unique (F.basic.tendsto_band i a
    ((F.small_scalar 0).mono inf_le_left) ⊥)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [e.ell_free hx, vol_wp, max_eq_left hb.le]
  exact (eq_div_iff hb.ne').mpr (by ring)

theorem rk_inc {x : E} (hx : Supported x) : rk (F.gen (e.inc x)) = rk x := by
  have h := F.basic.tendsto_gen false
    ((F.small_scalar 0).mono (show F.scalar 0 ⊓ e.inc x ≤ _ from inf_le_left)) ⊥
  rw [F.gen_inf, F.basic.gen_scalar, top_inf_eq, F.gen_bot, gap, inf_bot_eq, rk_bot, sub_zero] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [e.band_free hx, max_eq_left ha.le]
  exact (eq_div_iff ha.ne').mpr (mul_comm ..)

theorem exact (h : F.Localized) : e.Exact := fun x => e.rk_inc (e.supported h x)

omit [F.Sound] [BasicAPI] e [Scene F] in
private theorem reflect_real {x y : F} (hx : x ≤ y) (hy : F.Small y)
    (h : ∀ w, (F.ell w y ⊥).toReal ≤ (F.ell w x ⊥).toReal) : y ≤ x := by
  apply F.reflect
  intro w
  have t := (hy.finite w x).ne
  have e := h w
  rw [(F.ell w).split' hx, sup_bot_eq,
    ENNReal.toReal_add t ((hy.mono hx).finite w ⊥).ne, add_le_iff_nonpos_left] at e
  rw [← ENNReal.ofReal_toReal t, ENNReal.ofReal_of_nonpos e]

theorem rep_inc {x : E} (hx : Supported x) :
    F.rep (F.gen (e.inc x)) = e.inc x := by
  have h : F.scalar 0 ⊓ F.rep (F.gen (e.inc x)) ≤ F.scalar 0 ⊓ e.inc x := by
    apply reflect_real (inf_le_inf le_rfl (F.le_rep_gen _)) ((F.small_scalar _).mono inf_le_left)
    intro w
    refine (F.basic.ell_le_rk w inf_le_left).trans ?_
    rw [F.gen_inf, F.basic.gen_scalar, top_inf_eq,
      (F.actual_gen _).eq, e.rk_inc hx, e.ell_free hx]
  refine le_antisymm ?_ (F.le_rep_gen _)
  rw [← F.exhaust_inf (F.rep _)]
  refine iSup_le fun p => ?_
  have hp := (F.cut p).monotone (le_trans h inf_le_right)
  rwa [OrderIso.map_inf, F.basic.cut_rep, F.cut_scalar, add_zero, e.cut, inf_comm] at hp

variable [AxisAPI]

theorem charge_inc {x : E} (hx : Supported x) (i) :
    F.free.charge i (F.gen (e.inc x)) = 0 := by
  refine tendsto_nhds_unique (F.ax.charge_limit F.free i (F.actual_gen _))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with a ha
  rw [e.rep_inc hx, F.val_free, e.rk_inc hx]
  have t := F.basic.band_finite i a ((F.small_scalar 0).mono
    (show F.scalar 0 ⊓ e.inc x ≤ _ from inf_le_left)) ⊥
  rw [← EReal.coe_ennreal_toReal t.ne, e.band_free hx, max_eq_left ha, mul_comm,
    ← EReal.coe_sub, sub_self, EReal.coe_zero]

theorem axis_inc {x : E} (hx : Supported x) (i) :
    F.free.axis i (F.gen (e.inc x)) = 0 :=
  le_antisymm ((F.neutral i).1 _) ((e.charge_inc hx i).symm.trans_le
    (F.ax.charge_le_axis F.free i (F.actual_gen _)))

variable (he : e.Exact) (h : F.Localized)

include h in
theorem lovasz_zero (i) (z : Score E) :
    (F.free.axis i).lovasz ((e.rankHom he).mapScore z) = 0 := by
  have t := (F.neutral i).2
  simp [Degree.lovasz, eIntegral, Degree.layer, t, rankHom_apply,
    fun x => e.axis_inc (e.supported h x) i]

variable [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

include h in
theorem free_zero (i) (z : Score2 E) :
    F.free.pot i ((e.rankHom he).mapScore2 z) = 0 := by
  rw [(F.free.potentialFacts i).val, RankHom.toScore_mapScore2,
    e.lovasz_zero he h, EReal.toReal_zero]

include h in
theorem free_slope (i) (z : Score2 E) :
    (F.free.pot i).SlopeLe ((e.rankHom he).mapScore2 z) 0 where
  mem := by rw [(F.free.potentialFacts i).mem_dom, RankHom.toScore_mapScore2,
    e.lovasz_zero he h]; simp
  nonneg := le_rfl
  le _ hy := by rw [e.free_zero he h, sub_zero, zero_mul]; exact F.free_nonpos _ hy

end External

end OAI.NumberTheory.Langlands.BlochKato.Section
