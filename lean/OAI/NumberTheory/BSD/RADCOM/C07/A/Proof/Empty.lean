module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Stage
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import OAI.NumberTheory.BSD.RADCOM.C07.A.CellAnalysis

/-!
# Empty pair set: cell localization

Off atom boundaries, the truth value on a small cell determines
the lattice cut there. In particular if false, the event summed
(primal) with that band is above the box at the bottom of the cell.

Patch across cell splits for masked length and generation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Stage
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter Topology

variable {Λ L : Type*} [RankLat L] (S : Stage Λ L)
variable {d : Cell} {e f : Event}

def Good (e : Event) (d : Cell) : Prop :=
  (∀ r : Grant Λ, r.b = d.box → e.Allows r) ∨
  ((∀ x ∈ d.half, ∀ n, ¬ e.Holds x n) ∧
   S.box d.floor ≤ S.band d.band ⊔ S.event e)

def Local (e : Event) : Prop :=
  ∀ᵐ x ∂volume, x ∈ S.B.cell.closed →
    ∃ t ∈ 𝓝 x, ∀ ⦃d : Cell⦄, d.box ≤ S.B → d.closed ⊆ t → S.Good e d

theorem floor_of_avoid {b : Box} (hd : d.box ≤ S.B) (hb : b ≤ S.B)
    (h : Disjoint d.closed b.cell.closed) :
    S.box d.floor ≤ S.band d.band ⊔ S.box b := by
  refine S.law.grid.le_sup_box ⟨hd.1,le_rfl⟩ hb (by rw [S.hi]; exact le_top) ?_
  intro E he heb
  refine S.law.grid.anti ⟨he.1, ?_⟩ (Cell.floor_le.trans hd)
  by_contra! lt
  have hx : (E.hi,d.u) ∈ d.closed := ⟨Band.cc_mono he.1 Band.hi_mem_cc,le_rfl,d.u_le⟩
  exact disjoint_left.mp h hx
    ⟨Band.cc_mono heb.1 Band.hi_mem_cc,d.u_nonneg,lt.le.trans heb.2⟩

theorem ae_ne (a : ℝ) : ∀ᵐ x ∂volume, x ≠ a := by simp [ae_iff]

theorem local_box {b : Box} (hb : b ≤ S.B) : S.Local (.box b) := by
  unfold Local
  rw [Measure.volume_eq_prod]
  filter_upwards [
    Measure.quasiMeasurePreserving_fst.ae (ae_ne b.lo),
    Measure.quasiMeasurePreserving_fst.ae (ae_ne b.hi),
    Measure.quasiMeasurePreserving_snd.ae (ae_ne 0),
    Measure.quasiMeasurePreserving_snd.ae (ae_ne b.h)] with x h₁ h₂ h₃ h₄ _
  by_cases hx : x ∈ b.cell.closed
  · have ht : b.cell.closed ∈ 𝓝 x :=
      prod_mem_nhds (Icc_mem_nhds (hx.1.1.lt_of_ne h₁.symm) (hx.1.2.lt_of_ne h₂))
        (Icc_mem_nhds (hx.2.1.lt_of_ne h₃.symm) (hx.2.2.lt_of_ne h₄))
    refine ⟨_,ht,fun d _ sub => Or.inl ?_⟩
    intro r hr
    rw [Event.allows_box, hr]
    have lo : (d.lo,d.h) ∈ d.closed := ⟨Band.lo_mem_cc,d.u_le,le_rfl⟩
    have hi : (d.hi,d.h) ∈ d.closed := ⟨Band.hi_mem_cc,d.u_le,le_rfl⟩
    exact ⟨⟨(sub lo).1.1,(sub hi).1.2⟩,(sub hi).2.2⟩
  · refine ⟨_,Cell.compact_closed.isClosed.isOpen_compl.mem_nhds hx,
      fun d hd sub => Or.inr ⟨fun y hy _ hb =>
        sub (Cell.half_subset hy) (Cell.half_subset (Event.holds_box.mp hb)),
        S.floor_of_avoid hd hb (disjoint_left.mpr (fun _ hy => sub hy))⟩⟩

theorem local_cone {P : Price} (hP : P.Valid S.B.band) :
    S.Local (.cone ⟨∅,P⟩) := by
  have hv : ∀ᵐ x : ℝ × ℝ ∂volume, x.2 ≠ P.level x.1 / P.slope x.1 := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
    · exact Eventually.of_forall (fun t => ae_ne (P.level t / P.slope t))
    · exact (measurableSet_eq_fun measurable_snd
        ((hP.level.measurable.div hP.slope.measurable).comp measurable_fst)).compl
  filter_upwards [hv] with x ne hx
  have nz : P.surplus x ≠ 0 := by
    intro hz
    have hs := ((Real.exp_pos x.1).trans_le (hP.le _ hx.1)).ne'
    exact ne ((eq_div_iff hs).mpr (by rw [mul_comm]; exact (sub_eq_zero.mp hz).symm))
  rcases lt_or_gt_of_ne nz.symm with pos | neg
  · refine ⟨_, hP.surplus.continuousAt (Ioi_mem_nhds pos), ?_⟩
    intro d hd sub
    left
    rintro r hr ⟨t,u⟩ hy
    rw [hr] at hy
    simp only [Grant.cost, Finset.sum_empty]
    have p : 0 < P.surplus (t,d.h) := sub ⟨hy.1,d.u_le,le_rfl⟩
    exact p.le.trans (hP.anti (Band.cc_mono hd.1 hy.1) hy.2.2)
  · refine ⟨_, hP.surplus.continuousAt (Iio_mem_nhds neg), ?_⟩
    intro d hd sub
    have nn {x} (hx : x ∈ d.closed) : ¬ 0 ≤ P.surplus x := not_le.mpr (sub hx)
    right
    constructor
    · intro x hx n
      simpa [Test.Holds] using nn (Cell.half_subset hx)
    · refine (S.split_band hd.1).le_cone S (s := ∅) (P := P) ?_
      intro r hr hp
      refine ⟨S.law.grid.band_box hr.sub, S.floor_of_avoid hd hr.sub ?_⟩
      exact disjoint_left.mpr (fun _ hx hx' => nn hx (by simpa [Grant.cost] using hp _ hx'))

theorem good_inf (he : S.Good e d) (hf : S.Good f d) : S.Good (.inf e f) d := by
  rcases he with he|⟨ne,le⟩
  · rcases hf with hf|⟨nf,lf⟩
    · exact .inl (fun r hr => ⟨he r hr,hf r hr⟩)
    · exact .inr ⟨fun x hx n h => nf x hx n h.2, lf.trans (sup_le_sup le_rfl le_sup_right)⟩
  · exact .inr ⟨fun x hx n h => ne x hx n h.1, le.trans (sup_le_sup le_rfl le_sup_left)⟩


theorem good_sup (hd : d.box ≤ S.B)
    (se : S.Stable (S.event e)) (sf : S.Stable (S.event f))
    (he : S.Good e d) (hf : S.Good f d) : S.Good (.sup e f) d := by
  rcases he with he|⟨ne,le⟩
  · exact .inl (fun r hr => Or.inl (he r hr))
  rcases hf with hf|⟨nf,lf⟩
  · exact .inl (fun r hr => Or.inr (hf r hr))
  exact .inr ⟨fun x hx n h => (Event.holds_sup.mp h).elim (ne x hx n) (nf x hx n),
    (le_inf le lf).trans ((S.split_band hd.1).inf se sf).ge⟩

theorem combine_local {g : Event} (he : S.Local e) (hf : S.Local f)
    (step : ∀ ⦃d : Cell⦄, d.box ≤ S.B → S.Good e d → S.Good f d → S.Good g d) :
    S.Local g := by
  filter_upwards [he,hf] with x he hf hx
  obtain ⟨_,mt,t⟩ := he hx
  obtain ⟨_,mu,u⟩ := hf hx
  exact ⟨_, inter_mem mt mu, fun _ hd sub =>
    step hd (t hd (sub.trans inter_subset_left)) (u hd (sub.trans inter_subset_right))⟩

theorem local_event [Infinite Λ] (he : e.Valid S.B ∅) : S.Local e := by
  induction e with
  | var a =>
    cases a with
    | box => exact S.local_box (Event.valid_box.mp he)
    | cone t =>
      obtain ⟨s,P⟩ := t
      have hs : s = ∅ := by simpa using (Event.valid_cone.mp he).sub
      subst s
      exact S.local_cone (Event.valid_cone.mp he).price
  | top =>
    exact Eventually.of_forall fun _ _ => ⟨_,univ_mem,
      fun _ _ _ => .inl (fun _ _ => trivial)⟩
  | bot =>
    exact Eventually.of_forall fun _ _ => ⟨_,univ_mem,
      fun _ _ _ => .inr ⟨fun _ _ _ => Event.holds_bot,
        le_sup_of_le_right (le_top.trans S.hi.ge)⟩⟩
  | sup _ _ ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_sup.mp he
    exact S.combine_local (ih he) (jh hf) (fun _ hd =>
      S.good_sup hd
        (S.law.band_event (he.mono (Finset.empty_subset _)))
        (S.law.band_event (hf.mono (Finset.empty_subset _))))
  | inf _ _ ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_inf.mp he
    exact S.combine_local (ih he) (jh hf) (fun _ _ => S.good_inf)

/-! ### Patching zero discrepancy -/

theorem patch_zero {c : Cell} {k : ℝ} (hk : 0 ≤ k) {f : Cell → ℝ}
    (add : ∀ ⦃d a b⦄, d ≤ c → d.Split a b → f d = f a + f b)
    (bd : ∀ ⦃d⦄, d ≤ c → |f d| ≤ k * volume.real d.half)
    (loc : ∀ᵐ x ∂volume, x ∈ c.closed →
      ∃ t ∈ 𝓝 x, ∀ ⦃d⦄, d ≤ c → d.closed ⊆ t → f d = 0) :
    f c = 0 := by
  have lim : Tendsto (fun ε => k * ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_mul k
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  obtain ⟨U,sub,op,le⟩ :=
    exists_isOpen_le_add volume (ENNReal.ofReal_pos.mpr he).ne'
      (A := {x | ¬ (x ∈ c.closed →
        ∃ t ∈ 𝓝 x, ∀ ⦃d⦄, d ≤ c → d.closed ⊆ t → f d = 0)})
  rw [ae_iff.mp loc, zero_add] at le
  refine le_trans (b := k * volume.real (c.half ∩ U)) ?_ (mul_le_mul_of_nonneg_left ?_ hk)
  · apply Cell.patch (P := fun d => |f d| ≤ k * volume.real (d.half ∩ U))
    · intro d a b hd s ha hb
      have fin (e : Cell) : volume (e.half ∩ U) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt (e.measure_half_lt_top volume)).ne
      rw [add hd s, ← s.union, union_inter_distrib_right,
        measureReal_union (s.disj.mono inter_subset_left inter_subset_left)
          (Cell.measurableSet_half.inter op.measurableSet) (fin a) (fin b), mul_add]
      exact (abs_add_le ..).trans (add_le_add ha hb)
    · intro x hx
      by_cases h : x ∈ U
      · refine ⟨_,op.mem_nhds h,?_⟩
        intro d hd _ s
        rw [inter_eq_left.mpr (Cell.half_subset.trans s)]
        exact bd hd
      obtain ⟨_,mt,t⟩ := (not_not.mp (mt (@sub x) h)) hx
      refine ⟨_,mt,?_⟩
      intro d hd _ s
      rw [t hd s, abs_zero]
      exact mul_nonneg hk measureReal_nonneg
  · rw [Measure.real, ← ENNReal.toReal_ofReal he.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono inter_subset_right).trans le)

/-! ### Masked length -/

/-- Weight on a cell. -/
def charge (v : L) (d : Cell) : ℝ :=
  wt (v ⊔ S.box d.box) - wt (v ⊔ S.box d.floor)

variable {v w : L} {μ : Measure (ℝ × ℝ)} {k : ℝ}

theorem charge_root (v : L) : S.charge v S.B.cell = wt v := by
  unfold charge
  have eq : S.box S.B.cell.floor = ⊤ :=
    (S.law.grid.zero Cell.floor_le rfl).trans S.hi
  rw [eq, Box.box_cell, S.box_root, sup_top_eq, sup_bot_eq, wt_top, sub_zero]

theorem charge_add (hv : S.Stable v) {a b : Cell} (hd : d ≤ S.B.cell) (s : d.Split a b) :
    S.charge v d = S.charge v a + S.charge v b := by
  unfold charge
  rcases s with s|s
  · rw [S.wt_box_add hv hd.1 s.box, S.wt_box_add hv (Cell.floor_le.trans hd.1) s.floor]
    ring
  · rw [s.bottom, s.top, s.middle]
    ring

theorem mass_fin (hm : S.MaskMass w μ k) (hd : d ≤ S.B.cell) :
    μ d.half < ⊤ :=
  (measure_mono (Cell.half_mono hd)).trans_lt (S.mass_finite hm)


theorem mass_charge (hm : S.MaskMass w μ k) (hd : d ≤ S.B.cell) :
    S.charge w d = k * μ.real d.half := by
  have s : d.box.cell.Split d.floor.cell d := Or.inr ⟨rfl,rfl,rfl⟩
  have hf := Cell.floor_le.trans hd.1
  rw [charge, S.mass_box hm hd.1, S.mass_box hm hf, ← s.union,
    measureReal_union s.disj Cell.measurableSet_half
      (S.mass_fin hm (Box.le_cell.mpr hf)).ne (S.mass_fin hm hd).ne]
  ring

theorem charge_bounds (hm : S.MaskMass w μ k) (hd : d ≤ S.B.cell) (v : L) :
    S.charge (v ⊔ w) d ∈ Icc 0 (k * μ.real d.half) := by
  rw [← S.mass_charge hm hd]
  have le := S.box_anti Cell.floor_le hd.1
  constructor
  · exact sub_nonneg.mpr (wt_anti (sup_le_sup le_rfl le))
  · unfold charge
    rw [sup_assoc, sup_assoc, sup_comm v, sup_comm v]
    exact wt_sub_sup_le (sup_le_sup le_rfl le) v

theorem good_charge [Infinite Λ] (hm : S.MaskMass w μ k) (he : e.Valid S.B ∅)
    (lev : S.event e ≤ v) (gen : ∀ r : Grant Λ, e.Generator S.B ∅ r → v ≤ S.box r.b)
    (hd : d ≤ S.B.cell) (good : S.Good e d) :
    S.charge (v ⊔ w) d = k * ∫ x in d.half, e.frac S.H x ∂μ := by
  rcases good with g|⟨n,le⟩
  · let r : Grant Λ := ⟨d.box,fun _ => Classical.ofNonempty,0,0⟩
    have hr := g r rfl
    have vb : v ≤ S.box d.box := gen r ⟨⟨hd.1,by simp,by simp⟩,hr⟩
    have vf := vb.trans (S.box_anti Cell.floor_le hd.1)
    have eq : EqOn (e.frac S.H) (fun _ => 1) d.half := by
      intro x hx
      have hx' : x ∈ r.b.cell.half := Cell.half_mono (Box.le_cell.mpr le_rfl) hx
      exact Event.share_one (fun _ _ =>
        (he.holds_congr (by simp)).mp (hr.holds hx'))
    rw [setIntegral_congr_fun Cell.measurableSet_half eq, setIntegral_const, smul_eq_mul,
      mul_one, ← S.mass_charge hm hd]
    unfold charge
    rw [sup_comm v w, sup_assoc, sup_assoc, sup_eq_right.mpr vb, sup_eq_right.mpr vf]
  · have eq : EqOn (e.frac S.H) (fun _ => 0) d.half :=
      fun x hx => Event.share_zero (fun _ _ => n x hx _)
    rw [setIntegral_congr_fun Cell.measurableSet_half eq, setIntegral_const, smul_zero, mul_zero]
    apply sub_eq_zero.mpr
    apply congrArg wt
    refine (sup_le_sup le_rfl (S.box_anti Cell.floor_le hd.1)).antisymm
      (sup_le le_sup_left (le.trans (sup_le ?_ ?_)))
    · exact (S.band_mono hd.1).trans le_sup_right
    · exact lev.trans (le_sup_of_le_left le_sup_left)


variable [Infinite Λ]

theorem mask_empty_aux (hm : S.MaskMass w μ k) (hw : S.Stable w)
    (he : e.Valid S.B ∅) (hv : S.Stable v)
    (lev : S.event e ≤ v) (gen : ∀ r : Grant Λ, e.Generator S.B ∅ r → v ≤ S.box r.b) :
    wt (v ⊔ w) = k * ∫ x in S.B.cell.half, e.frac S.H x ∂μ := by
  have int {d : Cell} (hd : d ≤ S.B.cell) : IntegrableOn (e.frac S.H) d.half μ :=
    he.integrableOn_frac (by simp) (S.mass_fin hm hd)
  rw [← S.charge_root]
  apply sub_eq_zero.mp
  refine patch_zero hm.nonneg
    (f := fun d => S.charge (v ⊔ w) d - k * ∫ x in d.half, e.frac S.H x ∂μ) ?_ ?_ ?_
  · intro d a b hd s
    rw [S.charge_add (hv.sup hw) hd s, ← s.union,
      setIntegral_union s.disj Cell.measurableSet_half
        (int (s.left.trans hd)) (int (s.right.trans hd))]
    ring
  · intro d hd
    have hi : (∫ x in d.half, e.frac S.H x ∂μ) ≤ μ.real d.half := by
      simpa using setIntegral_mono_on (int hd)
        (integrableOn_const (S.mass_fin hm hd).ne) Cell.measurableSet_half
        (fun _ _ => Event.frac_le_one)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (d.measure_half_lt_top volume).ne
        (S.mass_le hm (Cell.half_mono hd))) hm.nonneg)
    change _ ≤ k * μ.real d.half
    obtain ⟨c₁,c₂⟩ := S.charge_bounds hm hd v
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (c₂.trans
        (le_add_of_nonneg_right (mul_nonneg hm.nonneg
          (integral_nonneg fun _ => Event.frac_nonneg)))),
      (sub_le_self _ c₁).trans (mul_le_mul_of_nonneg_left hi hm.nonneg)⟩
  · filter_upwards [S.local_event he] with x h hx
    obtain ⟨_,mt,g⟩ := h hx
    exact ⟨_,mt,fun _ hd sub => sub_eq_zero.mpr
      (S.good_charge hm he lev gen hd (g hd.1 sub))⟩

public theorem events_empty : S.Events ∅ := by
  have hs := Finset.empty_subset S.p.s
  have mask {w μ k} {e : Event} (he : e.Valid S.B ∅) (hw : S.Spec ∅ w)
      (hm : S.MaskMass w μ k) :=
    S.mask_empty_aux hm hw.band he (S.law.band_event (he.mono hs)) le_rfl
      (fun _ => S.law.event_le_rect hs he)
  refine ⟨hs,fun _ he _ hw _ _ hm => mask he hw hm, ?_⟩
  intro e he U _
  have hv : S.Stable (S.gens ∅ e U) :=
    (S.law.invariant_span hs hs (by simp) (fun _ hr => hr.1.1)).band
  have le := S.event_le_gens (U := U) hs he
  apply eq_of_wt le
  have hw := S.spec_bot hs
  rw [← sup_bot_eq (S.event e), ← sup_bot_eq (S.gens ..), mask he hw S.mass_bot]
  exact (S.mask_empty_aux S.mass_bot hw.band he hv le
    (fun _ hr => S.gens_le hr (by simp))).ge

end OAI.NumberTheory.BSD.RADCOM.Cones.Stage
