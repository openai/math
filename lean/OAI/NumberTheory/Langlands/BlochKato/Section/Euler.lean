module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Ribbon
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Strip
public import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeSuper
public import Mathlib.Algebra.Order.Pi

/-!
# Whole-model Hilbert function and residual

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

namespace Model

variable {M : F.Model} {d : D}

theorem ribbon_full (h : F.line d ≤ M) (i) {a} (ha : -D.deg d i ≤ a) :
    M.ribbon i ⊤ a = a + M.charges i := by
  apply le_antisymm
  · have k := ENNReal.toReal_mono (F.beta_finite i M.small (F.line d).large).ne
      (band_le_beta M.small (F.line d).large (F.line d).closed i a)
    rw [← charges_sub h, charges_line] at k
    rw [← ribbon_add h, ribbon_line, max_eq_left (by linarith), rep_top, inf_top_eq]
    linarith
  · have k := M.charge_le i ⊤ a
    rw [← charge_top, F.rk_top, EReal.coe_le_coe_iff] at k
    linarith

omit [F.Sound] in
theorem poly_all (M : F.Model) (w) :
    M.poly ⊥ ⊤ w = quad w + polar M.charges w := by
  have e : M.chargesOn ⊥ ⊤ = M.charges := by ext; simp [chargesOn,charges,M.charge_bot]
  rw [poly, F.rk_top, rk_bot, sub_zero, one_mul, e]

omit [F.Sound] in
theorem resid_all (M : F.Model) (w) :
    M.resid ⊥ ⊤ w = ↑((F.ell w M.val ⊥).toReal - (quad w + polar M.charges w)) := by
  rw [resid, hilb_all, poly_all, EReal.coe_sub,
    EReal.coe_ennreal_toReal (M.small.finite _ _).ne]

theorem ell_step (M : F.Model) (i : Bool) {a b c} (hb : b ≤ c) :
    (F.ell (wp i a c) M.val ⊥).toReal - (F.ell (wp i a b) M.val ⊥).toReal ≤
      (c-b) * M.ribbon i ⊤ a := by
  obtain ⟨p,hp,e⟩ := D.axis (!i) (sub_nonneg.mpr hb)
  rw [wp_flip] at e
  have closed : F.bd (F.cut p M.val) = F.cut p M.val := by rw [← cut_bd,M.closed]
  rw [← Gap.add _ (F.cut_le hp M.val) bot_le, ENNReal.toReal_add
      (M.small.finite _ _).ne ((M.small.cut p).finite _ _).ne]
  have l := loss M.small (M.large.cut p) closed (x := ⊥) (by rw [F.rep_bot]; exact bot_le)
    hp e le_rfl (wp i a c)
  rw [wp_self, F.rep_bot] at l
  have v := F.ell_cut (wp i a c) p M.val ⊥
  rw [OrderIso.map_bot, e, wp_sub, sub_zero, sub_sub_cancel] at v
  rwa [v, add_sub_cancel_right, ribbon, rep_top, inf_top_eq]

private theorem resid_step (h : F.line d ≤ M) (i) {a b c} (ha : -D.deg d i ≤ a)
    (hb : b ≤ c) :
    M.resid ⊥ ⊤ (wp i a c) ≤ M.resid ⊥ ⊤ (wp i a b) := by
  rw [resid_all, resid_all, EReal.coe_le_coe_iff, show ∀ x y z t : ℝ, x-y ≤ z-t ↔ x-z ≤ y-t by intros; constructor <;> intro <;> linarith]
  refine (M.ell_step i hb).trans ?_
  rw [ribbon_full h i ha]
  apply le_of_eq
  cases i <;> simp [wp, quad, polar] <;> ring

theorem resid_anti (h : F.line d ≤ M) {u v} (hu : -D.deg d ≤ u) (hv : u ≤ v) :
    M.resid ⊥ ⊤ v ≤ M.resid ⊥ ⊤ u := by
  rw [← wp_eta true v, ← wp_eta false u]
  refine (resid_step h true ((hu.trans hv) true) (hv false)).trans ?_
  rw [show true = !false from rfl, wp_flip]
  exact resid_step h false (hu false) (hv true)

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

/-!
## Euler term of a model

-/

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

theorem tendsto_diagonal : Tendsto (fun t : ℝ => (fun _ => t : Width)) atTop atTop :=
  tendsto_atTop.2 fun w => (eventually_ge_atTop (max (w false) (w true))).mono
    fun _ h i => by cases i; exact (max_le_iff.mp h).1; exact (max_le_iff.mp h).2

theorem vol_quad {w : Width} (hw : 0 ≤ w) : vol w = quad w := by
  change ∀ i, 0 ≤ w i at hw
  rw [vol, max_eq_left (hw false), max_eq_left (hw true), quad]

theorem limit_add {ι : Type*} {l : Filter ι} {f g : ι → EReal} {x y : EReal}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    Tendsto (fun i => f i + g i) l (𝓝 (x+y)) :=
  (EReal.continuousAt_add (p := (x,y)) (.inl hx) (.inr hy)).tendsto.comp (hf.prodMk_nhds hg)

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

namespace Model

variable {M : F.Model} {d : D}

theorem chi_le (h : F.line d ≤ M) {w} (hw : -D.deg d ≤ w) :
    M.chi ≤ M.resid ⊥ ⊤ w := by
  unfold chi chiOn
  refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
  filter_upwards [tendsto_diagonal.eventually (eventually_ge_atTop w)] with t ht
  exact resid_anti h hw ht

variable (M)

theorem chi_ne_top : M.chi ≠ ⊤ := by
  obtain ⟨d,-,lo,-⟩ := M.bounds
  exact ne_top_of_le_ne_top (by rw [resid_all]; exact EReal.coe_ne_top _) (chi_le lo le_rfl)

theorem chi_limit : Tendsto (M.resid ⊥ ⊤) atTop (𝓝 M.chi) := by
  obtain ⟨p,-,lo,-⟩ := M.bounds
  refine tendsto_order.mpr ⟨fun _ h => (eventually_ge_atTop _).mono
    (fun _ hw => h.trans_le (chi_le lo hw)), fun a ha => ?_⟩
  unfold chi chiOn at ha
  obtain ⟨t, ht, h⟩ := ((frequently_lt_of_liminf_lt (h := ha)).and_eventually
    (tendsto_diagonal.eventually (eventually_ge_atTop (-D.deg (-(p:D)))))).exists
  exact (eventually_ge_atTop _).mono fun _ hv => (resid_anti lo h hv).trans_lt ht

theorem chi_free : F.free.chi = 0 := by
  apply tendsto_nhds_unique F.free.chi_limit
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [resid_all, val_free, F.free_rank, ENNReal.toReal_ofReal (vol_nonneg _),
     charges_free, vol_quad hw]
  simp [polar]

theorem chi_twist_pr (p : D.pr) :
    (twist (p : D) M).chi = M.chi + ↑(quad (D.deg p) + polar (D.deg p) M.charges) := by
  apply tendsto_nhds_unique (chi_limit _)
  let c := quad (D.deg p) + polar (D.deg p) M.charges
  have t := M.chi_limit.comp (tendsto_atTop_add_const_right _ (D.deg p) tendsto_id)
  have l : Tendsto (fun w => M.resid ⊥ ⊤ (w + D.deg p) + ↑c) atTop (𝓝 (M.chi + ↑c)) :=
    limit_add t tendsto_const_nhds M.chi_ne_top (EReal.coe_ne_top _)
  refine l.congr fun w => ?_
  rw [resid_all, resid_all, ← EReal.coe_add, charges_twist,
     ← hilb_all, ← hilb_all, hilb_twist_pr, EReal.coe_eq_coe_iff]
  simp only [c, quad, polar, Pi.add_apply]
  ring

private theorem add_limit' (N : F.Model) :
    Tendsto (fun w => M.resid ⊥ ⊤ w + N.resid ⊥ ⊤ w) atTop (𝓝 (M.chi + N.chi)) :=
  limit_add M.chi_limit N.chi_limit M.chi_ne_top N.chi_ne_top

theorem chi_super (N : F.Model) : M.chi + N.chi ≤ (M ⊔ N).chi + (M ⊓ N).chi := by
  refine le_of_tendsto_of_tendsto' (add_limit' M N) (add_limit' (M ⊔ N) (M ⊓ N)) fun w => ?_
  have e (X Y : F.Model) :
      quad w + polar X.charges w + (quad w + polar Y.charges w) =
        2 * quad w + polar (X.charges + Y.charges) w := by
    simp only [polar,Pi.add_apply]
    ring
  rw [resid_all, resid_all, resid_all, resid_all, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, sub_add_sub_comm, e, sub_add_sub_comm, e, charges_modular]
  exact sub_le_sub_right (Gap.rank_super _
    ((M ⊔ N).small.finite _ _).ne ((M ⊓ N).small.finite _ _).ne (F.le_bd _) le_rfl) _

private theorem line_neg {d : D} (hd : d ≤ 0) : (F.line d).chi ≠ ⊥ := by
  obtain ⟨C,h⟩ := F.valid.cost (neg_nonneg.mpr hd)
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (quad (D.deg d) - C))
    (ge_of_tendsto (F.line d).chi_limit ?_)
  filter_upwards [eventually_ge_atTop (-D.deg d)] with w hw
  have k := (h w).1
  rw [map_neg, sub_neg_eq_add, vol_quad (by exact neg_le_iff_add_nonneg.mp hw)] at k
  rw [resid_all, charges_line, EReal.coe_le_coe_iff, le_sub_iff_add_le]
  have b : quad (w + D.deg d) - C ≤ (F.ell w (F.line d).val ⊥).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal ((F.line d).small.finite w _).ne).mp k
  refine le_trans ?_ b
  apply le_of_eq
  simp only [quad, polar, Pi.add_apply]
  ring

theorem finiteChi_line (d) : (F.line d).FiniteChi := by
  obtain ⟨p,hp⟩ := D.exists_ge d
  have e : twist (p:D) (F.line (d-p)) = F.line d := by rw [F.basic.twist_line, add_sub_cancel]
  rw [FiniteChi, ← e, chi_twist_pr]
  exact EReal.add_ne_bot_iff.mpr ⟨line_neg (sub_nonpos.mpr hp), EReal.coe_ne_bot _⟩

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
