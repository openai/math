module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP.Sounding

/-!
# Actual-packet estimates: assembling the core estimates

Apply the high-token core estimates of ADS `xflat` via `Sounding`,
and derive estimates on the *actual* (nonlinearly corrected)
field. Then return to the physical metric. See the overview of
`ContextQP` and the maps of the escape argument.

* Gains: use linear splitting in one argument and the smallness
  either from the normalization itself (in cold windows) or from
  dispersion.
* Ordinary bands: the breach price (for over-high output) or
  single token price.
* Tied bands: cost from locality of the tile or pair token price.
* Use `Rings` for all summation, then the actual-packet comparison
  away from the wall (`Drilling`).
* In a nonquiet core cabin, we're post-launch and on shell; we get
  the Ricci identity for the normalized physical metric, including
  in the reflected case.
* Use normalization of the pump at marks, and transfer the undifferentiated
  bounds to that metric.
* Differentiate the physical metric. Smooth its gradient using the
  all-orders interior approximant and show this smooth approximation
  also serves as frequency clip. This gives the license for the
  phase correction.
* Finish `PacketAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Grow

open Years Ultra Set Filter Action RM Micro MeasureTheory
open Gauge (L2)
open scoped Years.TimePrice
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Front.Epoch

section
open Null

variable [Lab]

/-! ## Affording the gain -/

abbrev discount [UIdx] := toll (Hot pan)

theorem stellar [Light] : Stellar pan current discount := by
  by_cases h : Hot pan
  · simpa only [discount, toll, ite_eq_left h] using hot h
  · simpa only [discount, toll, ite_eq_right h] using light

/-- Cost improvement in all cases: either hot, so discounted via
actual dispersion, or cold with the improvement built into the
normalization. -/
theorem first_fee : wake * (discount * pitch) ≲[faint] win := by
  by_cases h : Hot pan
  · have d : Ev (discount = N ^ (-eps)) := .of_forall (ite_eq_left h)
    unfold win
    have v := drags
    unfold drag at v
    price [v, d, pays]
  · have d : Ev (discount = 1) := .of_forall (ite_eq_right h)
    unfold win
    have v := drags
    unfold drag at v
    price [v, d, cold h]

theorem second_fee : wake * (wake * (freq * (discount * pitch))) ≲[faint] win := by
  unfold win
  have v := drags
  unfold drag at v
  have p : Ev (pay = freq * wake) := .of_forall rfl
  by_cases h : Hot pan
  · have d : Ev (discount = N ^ (-eps)) := .of_forall (ite_eq_left h)
    price [v, p, d, pays]
  · have d : Ev (discount = 1) := .of_forall (ite_eq_right h)
    price [v, p, d, cold h]

/-- To afford a discount on linear costs, apply the stellar
decomposition (soft, dispersed, tail). -/
theorem split_current [Light] (T : Hy (RunField →ₗ[ℂ] RawField))
    (h : ∀ x : Hy RunField, Tested pan x → ∀ g : Prop,
      (g → Lively pan x) → Rings (toll g * pitch) (T x)) :
    Rings (discount * pitch) (T current) := by
  obtain ⟨s, d, e, hs, hd, he, fs, dd, de, eqn⟩ := stellar.split
  have p := h s hs (Hot pan) fun _ => ⟨hs, Or.inl fs⟩
  have q := h d hd (Hot pan) fun _ => ⟨hd, Or.inr ⟨dd, de⟩⟩
  have r := h e he False False.elim
  refine ((p.add q).add ((r.smul discount).mono ?_)).congr ?_
  · change _ ≲[faint] discount * pitch
    ugrow [toll_high False]
  · filter_upwards [eqn] with i a
    rw [a, map_add, map_add, LinearMap.map_smul_of_tower]

/-! ## Ordinary dyadic pieces -/

variable {p : Hy ℝ}

abbrev Placed (p : Hy ℝ) := Ev (p ∈ dyads)

theorem Placed.one (m : Placed p) : Ev (1 ≤ p) :=
  m.mono fun g => (dyads_size g).1

theorem Placed.finite (m : Placed p) (x : Hy RunField) :
    Ev (FinSupp (band p x)) :=
  m.mono fun g => by
    rw [band, cutTop_eq g]
    exact (cut_laws (dyads_size g).1).finite.ap _

private theorem top_assoc [UIdx] {p : ℝ} (m : p ∈ allBands) (z : RawField) :
    (projectConn ⊚ cutTop p) z = projectConn (cutTop p z) := by
  have f (p) (h : p ∈ dyads) :
      (projectConn ⊚ cutTop p) z = projectConn (cutTop p z) := by
    rw [cutTop_eq h]
    exact (cut_laws (dyads_size h).1).finite.mul_ap ..
  rcases Finset.mem_insert.mp m with rfl|h
  · have e : cutTop overflow = 1 - ∑ k ∈ dyads, cutTop k :=
      eq_sub_of_add_eq (by
        rw [← Finset.sum_insert overflow_not_mem]
        exact cutTop_sum)
    rw [e, MatOp.mul_sub, MatOp.mul_one, MatOp.mul_sum, MatOp.sub_ap, MatOp.sum_ap,
      MatOp.sub_ap, MatOp.sum_ap, MatOp.one_ap, map_sub, map_sum,
      Finset.sum_congr rfl f]
  · exact f p h

private theorem tone [UIdx] {p : ℝ} (m : p ∈ allBands) (x : RunField) (y : V 4) :
    ‖toFn ((p • (projectConn ⊚ cutTop p)) (Turn.plain.field x)) (post y)‖ =
      |p| * drum false (band p x) y := by
  rw [MatOp.smul_ap, top_assoc m, LinearMap.map_smul_of_tower, Pi.smul_apply, norm_smul]
  rfl

private theorem ordinary_far [Light] (h : Inlet) (m : Ev (p ∈ allBands))
    (u : freq ≲[faint] p) : Rings (discount * pitch) (band p current) := by
  apply sound_zero
  intro v y my
  have p1 : Ev (1 ≤ p) := m.mono fun g => (allBands_size g).1
  have br := stellar.breach .plain
  have width : ∃ l q : Hy ℝ, (q ≺[faint] freq) ∧ Leak.Bw l q current :=
    let ⟨_, _, w⟩ := stellar.width; ⟨_, _, w⟩
  have z : Ev (0.1 ≤ |ESU.z (post y)|) := by price [post_pole h my]
  have top := BandsAPI.top p1
  cases v
  · have a := br.interior top.top_conn u width _ z
    have b := m.mono fun g => tone g current y
    ugrow [a, b, p1]
  · have a := br.interior top u width _ z
    change drum true (band p current) y ≺₀[coarse] 1 at a
    ugrow [a]

variable {x : Hy RunField}

private theorem ordinary_low (m : Placed p)
    (hx : Tested pan x) (l : Low p) (g : Prop) :
    Rings (toll g * pitch) (band p x) := by
  have b : p ≲[coarse] 1 := by
    have w := m.mono fun v => dyads_size v
    price [w, mc]
  have cut := BandsAPI.cut m.one
  refine sound_low l (fun y _ => ?_) (fun y _ => ?_) _
  · refine Budget.Bound.trans (.of_ev_eq ?_) ((hx.modest.price cut b .plain).point (post y))
    filter_upwards [m] with i v
    rw [band, cutTop_eq v]; rfl
  · have a := (hx.modest.price cut.conn b .plain).point (post y)
    have e := m.mono fun v => (cutTop_eq v) ▸ tone (Finset.mem_insert_of_mem v) x y
    ugrow [a, e, m.one]

private theorem ordinary_inner [Light] (h : Inlet) (m : Placed p)
    (u : p ≲[faint] pitch) :
    Rings (discount * pitch) (band p current) := by
  apply split_current ((cutTop p).run.comp injectPair.run)
  intro x hx g hg
  change Rings _ (band p x)
  by_cases l : Low p
  · exact ordinary_low m hx l _
  obtain ⟨_, cell⟩ := main_cell h
  have high := cell.high m.one l u
  exact sound_token cell high (.single ⟨high, m⟩ hx hg) (m.finite x)

private theorem ordinary_piece [Light] (h : Inlet) (mem : Ev (p ∈ allBands)) :
    Rings (discount * pitch) (band p current) := by
  by_cases u : freq ≲[faint] p
  · exact ordinary_far h mem u
  rcases ev_or.mp (mem.mono fun v => Finset.mem_insert.mp v) with t|d
  · have b : Ev (m ^ (-10 : ℝ) < p) := t.mono fun g => g.symm ▸ overflow_size.1
    apply False.elim
    apply u
    change P instant ≲[faint] p
    price [b, Timing.P_upper instant]
  · exact ordinary_inner h d (by ugrow [u, clocks])

theorem ordinary [Light] (h : Inlet) :
    Rings (discount * pitch) (injectPair current) :=
  (Rings.sum allBands_card (fun p => band p current) (fun _ => ordinary_piece h)).congr
    (.of_forall (by
      intro
      unfold band
      rw [← MatOp.sum_ap, cutTop_sum, MatOp.one_ap]))

/-! ## Tied dyadic pieces -/

private theorem tile_count (pl : Placed p) : ↑(tiles p).card ≲[faint] 1 := by
  have a := (MosaicOK.count.and pl.one).mono fun g => g.1 _ g.2
  refine Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) a) ?_
  refine (Budget.bound_one _).mpr (large.subpow_ok_iff.mpr fun e he pe => ?_)
  obtain ⟨k, hk⟩ := std_zero_iff.mp he
  price [hk, pe, Yperiod_bounds]

private theorem sleeping [UIdx] (e : Event) (p q : ℝ) (x y : RunField)
    (h : ¬ e.tile.Ties e.k p q) : e.token freq p q x y = 0 := by
  rw [Event.token, Event.correction]
  split
  · rw [tieBlock, ite_eq_right h, Event.turnRaw]
    split <;> simp only [map_zero, smul_zero]
  · rw [smul_zero]

private theorem dry [UIdx] (e : Event) (o : 1 ≤ e.k) (f : e.flip = false)
    (p q : ℝ) (x y : RunField) : FinSupp (e.token freq p q x y) := by
  rw [Event.token, ← Complex.coe_smul, Event.correction]
  apply FinSupp.smul
  split
  · rw [Event.turnRaw, f, ite_eq_right Bool.false_ne_true, tieBlock]
    split
    · exact FinSupp.smul (FinSupp.add ((cut_laws o).finite.ap _) ((cut_laws o).finite.ap _)) _
    · exact FinSupp.zero
  · exact FinSupp.zero

variable {q : Hy ℝ} {y : Hy RunField} {gain : Prop}

private theorem sounded (h : Inlet)
    (hx : Tested pan x) (hy : Tested pan y) (live : gain → Lively pan x)
    (e : Hy Event) (mem : Ev (e ∈ events)) (b : Placed e.k)
    (bp : Placed p) (bq : Placed q) :
    Rings (toll gain * pitch) (e.token freq p q x y) := by
  have s := ScoreAPI.score hx hy mem p q
  by_cases l : Low e.k
  · exact sound_low_loud l (by ugrow [b.one]) (fun _ _ => s.point _) _
  by_cases play : Playing pan e
  · by_cases near : NearPort e
    · have d : Docked e := ⟨play, h, near, b.one, l⟩
      by_cases t : Ev (e.tile.Ties e.k p q)
      · have lows : Ev (e.k ≤ p ∧ e.k ≤ q) := by
          filter_upwards [b.one, t] with i o a
          exact le_min_iff.mp ((show e.k ≤ 2 ^ 20 * e.k by price [o]).trans a.2.1)
        have ups := t.mono fun g => max_le_iff.mp g.2.2.1
        obtain ⟨lp, lq⟩ := ev_and.mp lows
        obtain ⟨up, uq⟩ := ev_and.mp ups
        have high := d.high (p := e.k) (.of_forall le_rfl)
          ((lp.and up).mono fun g => g.1.trans g.2)
        exact sound_token d.inlet_cell high
          (.pair d.home ⟨high, b⟩ ⟨d.high lp up, bp⟩ ⟨d.high lq uq, bq⟩ hx hy
            (fun g => Or.inl (live g)))
          ((b.one.and d.unflipped).mono fun g => dry _ g.1 g.2 _ _ _ _)
      · exact Rings.zero.congr ((ev_not.mpr t).mono fun g => (sleeping _ _ _ _ _ g).symm)
    · refine sound_zero_loud b.one (fun z m => ?_) _
      obtain ⟨a, b⟩ := distant h l near m
      exact s.remote _ a b
  · exact sound_zero_loud b.one (fun _ _ => s.sleep (fun g => play g.1) _) _

private theorem both_sounded (h : Inlet)
    (hx : Tested pan x) (hy : Tested pan y) (live : gain → Lively pan x)
    (k : Hy ℝ) (b : Placed k) (bp : Placed p) (bq : Placed q)
    (s : Hy Tile) (m : Ev (s ∈ tiles k)) :
    Rings (toll gain * pitch) (freq⁻¹ •
      (tieBlock s k p q (injectPair x) (injectPair y) +
        reflectState .wall (tieBlock s k p q
          (reflectState .wall (injectPair x)) (reflectState .wall (injectPair y))))) := by
  have mem (f : Bool) : Ev ((⟨k, s, f⟩ : Event) ∈ events) := by
    classical
    filter_upwards [b, m] with i a t
    exact Finset.mem_biUnion.mpr ⟨_, a, Finset.mem_image.mpr
      ⟨(s, f), Finset.mem_product.mpr ⟨t, Finset.mem_univ _⟩, rfl⟩⟩
  have u (f) := sounded h hx hy live _ (mem f) b bp bq
  refine ((u false).add (u true)).congr ?_
  filter_upwards [b, bp, bq] with i a ap aq
  rw [Event.token, Event.token, ← smul_add,
    Event.correction, ite_eq_left ⟨a, ap, aq⟩, Event.correction, ite_eq_left ⟨a, ap, aq⟩]
  rfl

private def block [UIdx] (x y : RunField) (k p q : ℝ) (s : Tile) : RawField :=
  freq⁻¹ • (tieBlock s k p q (injectPair x) (injectPair y) +
    reflectState .wall (tieBlock s k p q
      (reflectState .wall (injectPair x)) (reflectState .wall (injectPair y))))

private theorem pairs (h : Inlet)
    (hx : Tested pan x) (hy : Tested pan y) (live : gain → Lively pan x) :
    Rings (toll gain * pitch) (freq⁻¹ • tie (injectPair x) (injectPair y)) := by
  have : Nonempty Tile := ⟨⟨(0, 1), ⟨⟨false⟩, 0⟩, 0, 0, 0, 0, 0⟩⟩
  have u : Rings (toll gain * pitch) (∑ k ∈ dyads, ∑ p ∈ dyads,
      ∑ q ∈ dyads, ∑ s ∈ tiles k, block x y k p q s) :=
    Rings.sum dyads_card _ fun _ b =>
      Rings.sum dyads_card _ fun _ bp =>
        Rings.sum dyads_card _ fun _ bq =>
          Rings.sum (tile_count b) _ (both_sounded h hx hy live _ b bp bq)
  apply u.congr
  filter_upwards [TieFormula.tie_eq] with i e
  rw [e]
  simp only [block, Finset.smul_sum]

theorem paired [Light] (h : Inlet) :
    Rings (freq * (discount * pitch)) (tie (injectPair current) (injectPair current)) := by
  have u : Rings (discount * pitch) (freq⁻¹ • tie (injectPair current) (injectPair current)) :=
    split_current (freq⁻¹ • (tie.flip (injectPair current)).comp injectPair.run)
      (fun _ hx _ live => pairs h hx stellar.toTested live)
  exact (u.smul freq).congr (freq_p.mono fun g => smul_inv_smul₀ g.ne' _)

theorem wire_rings [Light] (h : Inlet) : Rings win wire := by
  have u := ((ordinary h).smul wake).mono first_fee
  have v := (((paired h).smul wake).smul wake).mono second_fee
  refine (u.add v).congr (.of_forall ?_)
  intro
  rw [wired, surge, smul_add]

/-! ## Returning to the physical fields -/

theorem direction : ∃ b : Bool, Ev (hat = b) := by
  by_cases h : Ev (hat = true)
  · exact ⟨_, h⟩
  · exact ⟨_, (ev_not.mpr h).mono fun g => Bool.eq_false_iff.mpr g⟩

/-- Which side are we on? -/
def bow : Bool := direction.choose

theorem bearing : Ev (hat = bow) := direction.choose_spec

section
variable {w : Hy (V 4)}

theorem plot_side (h : Inlet) (m : Ev (w ∈ FL.box)) :
    Ev (side bow (car.plot w)) := by
  filter_upwards [bearing, cabin_dist h m, hub_pole h, rs] with i e d z s
  rw [← e, hat, face, side]
  split
  · next e => price [of_decide_eq_true e, d, z, s, z_lip (car.plot w) hub]
  · next e => price [of_decide_eq_false (Bool.eq_false_iff.mpr e), d, z, s, z_lip (car.plot w) hub]

theorem plot_booth (h : Inlet) (m : Ev (w ∈ FL.box)) :
    Ev (Booth (car.plot w)) :=
  booth_of_small (by price [radius_f h]) (by price [cabin_dist h m, rs])

theorem post_side (h : Inlet) (m : Ev (w ∈ FL.box)) : Ev (side true (post w)) :=
  (post_pole h m).mono fun g => le_trans (by norm_num) g.le

theorem post_booth (h : Inlet) (m : Ev (w ∈ FL.box)) : Ev (Booth (post w)) :=
  ((plot_booth h m).and (post_pole h m)).mono fun g =>
    ⟨g.1.1, le_trans (le_trans (by norm_num) g.2.le) (le_abs_self _)⟩

private def injectA : Ax →L[ℝ] State :=
  Pack.asCLM {
    toFun := fun x => ((x, 0), 0)
    map_add' := fun _ _ => Prod.ext (Prod.ext rfl (add_zero _).symm) (add_zero _).symm
    map_smul' := fun a _ => Prod.ext (Prod.ext rfl (smul_zero a).symm) (smul_zero a).symm }

private theorem around_v (x : Hy State) (T : Hy (State →L[ℝ] State)) (r : ‖T‖ ≲[.base] 1) :
    ‖T x‖ ≲[faint] ‖x‖ := by vgrow [r]

private theorem around_a (x : Hy Ax) (T : Hy (State →L[ℝ] State)) (r : ‖T‖ ≲[.base] 1) :
    ‖takeA (T (injectA x))‖ ≲[faint] ‖x‖ := by vgrow [r]

private theorem flipV [UIdx] (p : ESU) :
    sigV false p = gear p.2 (sigV true (Reflection.wall.map p)) := rfl

private theorem gear_cog (p) (x : State) :
    takeA (gear p x) = viaConn .wall p x.vals.a := rfl

private theorem flipA [UIdx] (p : ESU) :
    sigA false p = takeA (gear p.2 (injectA (sigA true (Reflection.wall.map p)))) := by
  rw [sigA, flipV]
  change takeA (gear p.2 (sigV true (Reflection.wall.map p))) = _
  rw [gear_cog, gear_cog]; rfl

theorem around (w : Hy (V 4)) :
    ‖sigV bow (car.plot w)‖ ≲[faint] ‖sigV true (post w)‖ ∧
    ‖sigA bow (car.plot w)‖ ≲[faint] ‖sigA true (post w)‖ := by
  generalize hb : bow = b
  have m := bearing.mono fun g => g.trans hb
  cases b
  · have v : Ev (‖sigV false (car.plot w)‖ =
        ‖gear (car.plot w).2 (sigV true (post w))‖) :=
      m.mono fun g => by rw [flipV, post, inlet, send, g]; rfl
    have a : Ev (‖sigA false (car.plot w)‖ =
        ‖takeA (gear (car.plot w).2 (injectA (sigA true (post w))))‖) :=
      m.mono fun g => by rw [flipA, post, inlet, send, g]; rfl
    have r := gear_k.val (car.plot w)
    constructor
    · exact Budget.Bound.trans (.of_ev_eq v) (around_v _ _ r)
    · exact Budget.Bound.trans (.of_ev_eq a) (around_a _ _ r)
  · have e : Ev (post w = car.plot w) := m.mono fun g => by rw [post, inlet, send, g]; rfl
    constructor <;> exact .of_ev_eq (e.mono fun g => by rw [g])

private theorem off {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : E →L[ℝ] F) (T : F →L[ℝ] E)
    (idn : ∀ x, T (S x) = x)
    {x : Hy E} {f : Hy F}
    (gap : ‖f - S x‖ ≺[coarse] 1) :
    ‖x‖ ≲[faint] ‖f‖ + Λ⁻¹ := by
  have n : ‖f - S x‖ ≲[faint] Λ⁻¹ := by ugrow [gap, lc, fc]
  have e : Ev (‖S x‖ ≤ ‖f‖ + ‖f - S x‖) :=
    .of_forall (by intro; rw [add_comm, norm_sub_rev]; exact norm_le_norm_sub_add ..)
  refine Budget.Bound.trans (.of_ev_eq (.of_forall (congrArg norm (idn x).symm))) ?_
  vgrow [n, e, lp]

private theorem plot_raw (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖sigV bow (car.plot w)‖ ≲[faint] drum true wire w + Λ⁻¹ :=
  (around w).1.trans (off _ _ readV (wire_diff (post_booth h m) (post_side h m)))

private theorem plot_conn (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖sigA bow (car.plot w)‖ ≲[faint] drum false wire w + Λ⁻¹ :=
  (around w).2.trans (off _ _ readA (wireA_diff (post_booth h m) (post_side h m)))

variable [Light]

private theorem padded (h : Inlet) (v) :
    Rates v (fee v win) (fun w => drum v wire w + Λ⁻¹) := by
  have e : Rates v win (fun _ => Λ⁻¹) := tiny_rate (fun _ _ => by ugrow [lp, lf])
  exact (wire_rings h v).add (e.mono (by
    cases v
    · exact .rfl
    · change _ ≲[faint] win / R
      ugrow [rp, rs]))

theorem conn_rates (h : Inlet) :
    Rates false win (fun y => ‖sigA bow (car.plot y)‖) :=
  (padded h false).dom fun _ m => plot_conn h m

theorem raw_rates (h : Inlet) :
    Rates true win (fun y => R * ‖sigV bow (car.plot y)‖) :=
  ((padded h true).scale (a' := R)
    (fun _ m => Budget.Bound.mul .rfl (plot_raw h m))).mono
    (by change R * (win / R) ≲[faint] _; ugrow [rp])

theorem conn_point (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖sigA bow (car.plot w)‖ ≲[faint] win :=
  ((conn_rates h).point m).trans (by
    simp only [pointRate, Bool.false_eq_true, ↓reduceIte, mul_one]; exact .rfl)

theorem raw_point (h : Inlet) (m : Ev (w ∈ FL.box)) :
    R * ‖sigV bow (car.plot w)‖ ≲[faint] win * Λ :=
  (raw_rates h).point m

omit [Light] in
theorem covers (h : Inlet) {p : Hy ESU} (m : Ev (p ∈ car.spot)) :
    ∃ y : Hy (V 4), Ev (y ∈ FL.box) ∧ Ev (car.plot y = p) := by
  obtain ⟨y, e⟩ := ev_exists.mp (((sharp h).and m).mono fun g => g.1.spot _ g.2)
  exact ⟨y, e.mono (fun g => g.1.trans (by norm_num)), e.mono (fun g => g.2)⟩

theorem inlet_gain (h : Inlet) : Ev car.Gain := by
  refine gain_of_small fun p m => ?_
  obtain ⟨y, u, e⟩ := covers h m.inside
  have b : bow = true := by
    by_contra n
    have f : bow = false := Bool.eq_false_iff.mpr n
    have s := plot_side h u
    rw [f] at s
    have : Ev False := by
      filter_upwards [s, m.face, plot_booth h u, e] with i a z g q
      rw [← q] at z
      have k := g.2
      rw [le_antisymm a z] at k
      norm_num at k
    exact this.exists.choose_spec
  rw [← b]
  have eqn := e.mono fun v =>
    And.intro (congrArg (fun q => ‖sigA bow q‖) v) (congrArg (fun q => ‖sigV bow q‖) v)
  ugrow [conn_point h u, raw_point h u, eqn, win_kap, lp]

end

/-! ## Centering on the nearest mark -/

open Leak.Rays
open scoped Real

def index [UIdx] : ℤ := (Stripe.nearest hub).choose

abbrev epoch [UIdx] : ℝ := index * π

def vertex [UIdx] : ESU := (epoch, if 0 ≤ ESU.z hub then 1 else -1)

theorem marked_vertex [UIdx] : Mark vertex :=
  ⟨Real.sin_int_mul_pi index, by
    unfold vertex; split
    · left; rfl
    · right; rfl⟩

theorem vertex_near : Ev (dist hub vertex ≤ 20 * R) :=
  beam_le.mono fun b => le_trans (Stripe.nearest hub).choose_spec
    (by change 5 * beam ≤ _; price [b])

theorem tick_near : Ev (|tick - epoch| ≤ 20 * R) :=
  vertex_near.mono fun v => (clock_lip hub vertex).trans v

theorem vertex_eta : Ev (splitMetric bow vertex = ESU.eta) := by
  have t : Ev (|epoch| ≤ M ^ (-1.005 : ℝ)) := by price [tick_near, hub_abs, rs]
  filter_upwards [bearing, t, RayShape.align] with i e t a
  refine (splitMetric_eq ?_).trans (a.vertex vertex marked_vertex t)
  rw [←e, hat, face, vertex]
  by_cases h : 0 ≤ ESU.z hub
  · rw [decide_eq_true h, ite_eq_left h]; exact zero_le_one
  · rw [decide_eq_false h, ite_eq_right h]; exact neg_neg_of_pos zero_lt_one

variable {w : Hy (V 4)}

theorem plot_near (h : Inlet) (m : Ev (w ∈ FL.box)) :
    Ev (dist (car.plot w) vertex ≤ 21 * R) := by
  filter_upwards [cabin_dist h m, vertex_near, rp] with i d v p
  apply (dist_triangle _ hub _).trans
  price [d, v, p]

/-! ## If the cabin isn't quiet then the physical field is on-shell -/

open Action.Strip

private theorem old (h : Inlet) :
    Ev (EqOn actual pump (iSlab (Iic (21 * R)))) := by
  have l : Ev (21 * R ≤ time (-9) ∧ 21 * R ≤ time 6) := by
    unfold time r0 r2
    price [narrow h, rp]
  filter_upwards [l, spine_actual, Basic.valid, wet_control] with i l a b c p m
  exact (a.2.agrees (show p ∈ _ from ⟨le_trans m.1 l.2, m.2⟩)).trans
    ((b _ c.1).old ⟨le_trans m.1 l.1, m.2⟩)

private theorem feels [UIdx] (p) (e : actual (inlet p) = pump (inlet p)) :
    legGap hat p = 0 := by
  apply sub_eq_zero.mpr
  by_cases h : hat
  · rw [h]; change (actual p).solder = _
    rw [inlet, send, ite_eq_left h] at e
    change actual p = _ at e
    rw [e]; rfl
  · rw [Bool.eq_false_iff.mpr h]
    change otherSolder actual p = otherSolder pump p
    rw [inlet, send, ite_eq_right h] at e
    change actual (Reflection.wall.map p) = pump (Reflection.wall.map p) at e
    rw [CovarianceAPI.otherSolder_eq, CovarianceAPI.otherSolder_eq, e]

abbrev Loud := Ev (¬car.Quiet)

theorem plot_tick (h : Inlet) (m : Ev (w ∈ FL.box)) :
    Ev (|clock (post w) - epoch| ≤ 21 * R) :=
  (plot_near h m).mono fun d => (clock_lip _ _).trans d

private theorem past (h : Inlet) (b : Ev (epoch ≤ 0)) : Ev car.Quiet := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun m => ?_
  obtain ⟨y, u, e⟩ := covers h m
  filter_upwards [old h, e, post_pole h u, plot_tick h u, b] with i old e z t b
  have a : clock (post y) ≤ 21 * R := by price [t, b]
  rw [←e]
  exact feels _ (old (show post y ∈ _ from ⟨a, (le_trans (by norm_num) z.le)⟩))

private theorem future (h : Inlet) (v : Loud) : Ev (1 ≤ epoch) := by
  have n : ¬ Ev (epoch ≤ 0) := fun b => ((ev_not.mp v) (past h b))
  filter_upwards [ev_not.mpr n] with i n
  rw [epoch] at n ⊢
  have j : 0 < (index : ℝ) := pos_of_mul_pos_left (not_le.mp n) Real.pi_pos.le
  have pos : (0 : ℤ) < index := by exact_mod_cast j
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Int.add_one_le_of_lt pos)
    (by linarith [Real.two_le_pi])

private theorem on_shell_time (h : Inlet) (v : Loud) (m : Ev (w ∈ FL.box)) :
    Ev (clock (post w) ∈ Ioo (time (-1)) (tT + 2 * L)) := by
  have a : Ev (time (-1) ≤ 1 / 2) := by unfold time r0 r2; price []
  apply Ev.and
  · price [plot_tick h m, future h v, a, radius_f h]
  · price [plot_tick h m, tick_near, hub_time, rs, Lbig]

section Inversion
variable [UIdx]

private theorem post_n (h : hat) : post = car.plot :=
  funext fun _ => by rw [post, inlet, send, ite_eq_left h]; rfl

private theorem post_s (h : ¬hat) : post = ESU.mirror ∘ car.plot :=
  funext fun _ => by rw [post, inlet, send, ite_eq_right h]; rfl

private theorem cd_post : Cd (flat 4) ESU ∞ post := by
  by_cases h : hat
  · rw [post_n h]; exact CabinAPI.cd_plot _
  · rw [post_s h]; exact ESU.cd_mirror.comp (CabinAPI.cd_plot _)

private theorem reflected (p : ESU) :
    trueG false p = pull (actual (ESU.mirror p)).metric (ESU.mirrorRot p) := by
  change solderMetric (otherSolder _ _) = _
  rw [CovarianceAPI.otherSolder_eq, CovarianceAPI.metric_turn]
  rfl

omit [Lab] [UIdx] in
private theorem mirror_chain (p : ESU) :
    ESU.coframe (ESU.mirror p) * jac ESU ESU ESU.mirror p =
      ESU.mirrorRot p * ESU.coframe p := by
  calc
    _ = ESU.coframe (ESU.mirror p) * (jac ESU ESU ESU.mirror p * ESU.frame p * ESU.coframe p) := by
      rw [Matrix.mul_assoc _ (ESU.frame p), ESU.frame_mul_coframe, Matrix.mul_one]
    _ = _ := by
      rw [ESU.jac_mirror, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ESU.coframe_mul_frame,
        Matrix.one_mul]

private theorem post_unframe (y) :
    unframe post actual y = pull (trueG hat (car.plot y)) (R • car.J y) := by
  by_cases h : hat
  · rw [h, post_n h, unframe, CabinAPI.jac_plot]; rfl
  · rw [Bool.eq_false_iff.mpr h, reflected, post_s h, unframe, Function.comp_apply,
      jac_comp y (ESU.cd_mirror _) (((CabinAPI.cd_plot _).of_le (by decide)) _),
      ← Matrix.mul_assoc, mirror_chain, Matrix.mul_assoc, CabinAPI.jac_plot]
    change pull _ (_ * (R • _)) = _
    simp only [pull, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem post_z (y) : ESU.z (post y) ^2 = ESU.z (car.plot y) ^2 := by
  by_cases h : hat
  · rw [post_n h]
  · rw [post_s h]
    exact neg_sq _

private theorem post_metric :
    throat post actual = R ^ 2 • car.metric := by
  funext y
  rw [throat, post_unframe, post_z, Pi.smul_apply, Cabin.metric]
  unfold pull
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul R R,
    ←sq, smul_comm]

private theorem unframe_det {y} (n : 0 < R) (hy : (car.metric y).det ≠ 0) :
    (unframe post actual y).det ≠ 0 := by
  have d : (throat post actual y).det ≠ 0 := by
    rw [post_metric, Pi.smul_apply, Matrix.det_smul]
    exact mul_ne_zero (by positivity) hy
  rw [throat, Matrix.det_smul, mul_ne_zero_iff] at d
  exact d.2
end Inversion

theorem ricci_eq (h : Inlet) (v : Loud) (m : Ev (w ∈ FL.box))
    (ne : Ev ((car.metric w).det ≠ 0)) :
    Ev (Coord.ricci car.metric w = -(3 * R ^ 2) • car.metric w) := by
  filter_upwards [spine_actual, on_shell_time h v m, post_pole h m, rp, ne] with i s t z p d
  have e := s.2.vacuum (cd_post w) t (lt_trans (by norm_num) z) (unframe_det p d)
  rw [post_metric, Coord.ricci_smul (by positivity), Pi.smul_apply, smul_smul] at e
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left e

/-! ## The metric itself -/

theorem needle (h : Inlet) : R ≺[faint] Λ ^ (-100 : ℝ) := by
  have u := narrow h
  change Ev (Λ ≤ N ^ (Bcore + 1)) at h
  unfold Bcore at h
  price [u, h, rp, lp, mf]

private theorem split_deriv :
    Ev (∀ i p, ‖Ederiv i (splitSolder bow) p‖ ≤ Λ) :=
  allFin fun i => ev_forall.mpr fun p => by ugrow [dsplit_le bow p i, lp, lf]

def foot [UIdx] := splitSolder bow vertex

theorem foot_eta : Ev (dyad foot foot = ESU.eta) := vertex_eta

theorem foot_bound : ‖foot‖ ≲[faint] 1 := split_le bow vertex

/-- Reserve for subleading errors on a core patch. -/
def crumb [UIdx] := Λ ^ (-10 : ℝ)

theorem crumb_p : Ev (0 < crumb) := by unfold crumb; ugrow [lp]

theorem crumb_wins : crumb ≲[faint] win * (√Λ)⁻¹ := by
  unfold crumb
  ugrow [low_wins, lf, lp]

theorem radius_crumb (h : Inlet) : R ≲[faint] crumb / Λ := by
  unfold crumb; ugrow [needle h, lp, lf]

theorem foot_near (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖splitSolder bow (car.plot w) - foot‖ ≲[faint] crumb / Λ := by
  have b : Ev (‖splitSolder bow (car.plot w) - foot‖ ≤ 9 * Λ * dist (car.plot w) vertex) := by
    filter_upwards [split_one bow, split_deriv] with i s d
    rw [←dist_eq_norm]
    exact ESU.dist_le_of_Ederiv s d _ _
  unfold crumb
  ugrow [needle h, lp, lf, b, plot_near h m,
    show Ev (0 ≤ dist (car.plot w) vertex) from .of_forall dist_nonneg]

def plank [UIdx] (y) := trueLeg bow (car.plot y)
def rootLeg [UIdx] (y) := plank y * car.J y
def coat [UIdx] (y) := (ESU.z (car.plot y) ^ 2)⁻¹

theorem as_metric : Ev (car.metric = fun y =>
    coat y • dyad (rootLeg y) (rootLeg y)) := by
  filter_upwards [bearing] with i d
  funext y
  change coat y • ((car.J y)ᵀ * trueG hat (car.plot y) * car.J y) =
    coat y • ((rootLeg y)ᵀ * ESU.eta * rootLeg y)
  rw [d]
  simp only [trueG, rootLeg, plank, Matrix.transpose_mul, Matrix.mul_assoc]

theorem coat_diff (h : Inlet) (m : Ev (w ∈ FL.box)) :
    coat w - 1 ≲[faint] R := by
  let z : Hy ℝ := ESU.z (car.plot w)
  let k : Hy ℝ := ESU.z hub
  have e : Ev (|k ^ 2 - 1| ≤ 48 * R ^ 2) := hub_z
  have d : Ev (|z - k| ≤ 0.00004 * R) :=
    (cabin_dist h m).mono fun g => (z_lip ..).trans g
  have p : Ev (0.2 ≤ |z|) := (plot_booth h m).mono fun g => g.2
  have f : z ^ 2 - k ^ 2 ≲[faint] R := by
    simp only [sq_sub_sq]
    ugrow [d, e, rp, rs]
  have g : z ^ 2 - 1 ≲[faint] R := by
    refine Budget.Bound.trans
      (.of_ev_eq (.of_forall (sub_add_sub_cancel (z ^ 2) (k ^ 2) 1).symm)) ?_
    ugrow [f, e, rp, rs]
  change (z ^ 2)⁻¹ - 1 ≲[faint] R
  have l : Ev ((z ^ 2)⁻¹ - 1 = -(z ^ 2 - 1) / z ^ 2) :=
    p.mono fun v => by
      have : z ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) v)
      field_simp
      ring
  ugrow [l, p, g]

theorem coat_small (h : Inlet) (m : Ev (w ∈ FL.box)) :
    coat w ≲[faint] 1 := by ugrow [coat_diff h m, rp, rs]

theorem j_diff (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖car.J w - 1‖ ≲[faint] R := by
  have d := (CabinAPI.jet valid h w (m.mono fun g => box_lite g) 0).val
  ugrow [d]

theorem j_small (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖car.J w‖ ≲[faint] 1 := by
  have e : Ev (car.J w = car.J w - 1 + 1) := .of_forall (sub_add_cancel ..).symm
  exact Budget.Bound.trans (.of_ev_eq (e.mono fun g => congrArg norm g))
    (by vgrow [j_diff h m, rp, rs])

def mult : FM →L[ℝ] FM →L[ℝ] FM :=
  Pack.asCLM (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (LinearMap.mul ℝ FM))

def pen [UIdx] (y : V 4) := crumb + ‖sigA bow (car.plot y)‖

theorem crumb_small : crumb ≲[faint] 1 := by unfold crumb; ugrow [lp, lf]

theorem crumb_pen (w : Hy (V 4)) : crumb ≲[faint] pen w := by
  unfold pen
  ugrow [crumb_p]

theorem plank_near (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖plank w - foot‖ ≲[faint] pen w := by
  have id : Ev (‖plank w - foot‖ =
      ‖legGap bow (car.plot w) + (splitSolder bow (car.plot w) - foot)‖) :=
    .of_forall (congrArg norm (sub_add_sub_cancel ..).symm)
  unfold pen
  vgrow [id, foot_near h m, leg_small bow (car.plot w), crumb_p, lp, lf]

theorem plus {F : Type} [NormedAddCommGroup F] {x y : Hy F} {a : Hy ℝ}
    (d : ‖x - y‖ ≲[faint] a) (k : ‖y‖ ≲[faint] a) : ‖x‖ ≲[faint] a :=
  Budget.Bound.trans (.of_ev_eq (.of_forall (congrArg norm (sub_add_cancel x y).symm)))
    (by vgrow [d, k])

variable [Light]

theorem pen_rates (h : Inlet) : Rates false win pen :=
  (easy (fun _ _ => crumb_wins)).add (conn_rates h)

theorem pen_small (h : Inlet) (m : Ev (w ∈ FL.box)) :
    pen w ≲[faint] 1 := by
  unfold pen
  ugrow [crumb_small, conn_point h m, win_f]

theorem plank_small (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖plank w‖ ≲[faint] 1 :=
  plus ((plank_near h m).trans (pen_small h m)) foot_bound

theorem rootLeg_diff (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖rootLeg w - plank w‖ ≲[faint] R := by
  simp only [rootLeg, ← mul_sub_one]
  change ‖mult (plank w) _‖ ≲[faint] R
  vgrow [plank_small h m, j_diff h m]

theorem rootLeg_small (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖rootLeg w‖ ≲[faint] 1 :=
  plus ((rootLeg_diff h m).trans (by ugrow [rp, rs])) (plank_small h m)

theorem rootLeg_near (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖rootLeg w - foot‖ ≲[faint] pen w := by
  refine plus ?_ (plank_near h m)
  simp only [sub_sub_sub_cancel_right]
  ugrow [rootLeg_diff h m, radius_crumb h, crumb_pen w, lp, lf]

theorem metric_near (h : Inlet) (m : Ev (w ∈ FL.box)) :
    ‖car.metric w - ESU.eta‖ ≲[faint] pen w := by
  have e : Ev (‖car.metric w - ESU.eta‖ =
      ‖(coat w - 1) • dyad (rootLeg w) (rootLeg w) +
        (dyad (rootLeg w - foot) (rootLeg w) + dyad foot (rootLeg w - foot))‖) := by
    filter_upwards [as_metric, foot_eta] with i a b
    rw [a, sub_smul, one_smul, map_sub, sub_apply, map_sub, b,
      sub_add_sub_cancel, sub_add_sub_cancel]
  vgrow [e, coat_diff h m, radius_crumb h, crumb_pen w, lp, lf, rootLeg_small h m,
    rootLeg_near h m, foot_bound]

theorem metric_rates (h : Inlet) :
    Rates false win (fun y => ‖car.metric y - ESU.eta‖) :=
  (pen_rates h).dom fun _ m => metric_near h m

theorem metric_det (h : Inlet) (m : Ev (w ∈ FL.box)) :
    Ev ((car.metric w).det ≠ 0) := by
  have e : ESU.eta.det ≠ 0 := by
    rw [ESU.eta, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [vecT_zero, vecT_succ, Finset.prod_const_one]
    norm_num
  obtain ⟨d, p, k⟩ := Metric.eventually_nhds_iff.mp
    (continuous_id'.matrix_det.continuousAt.eventually_ne e)
  have a := (metric_rates h).point m
  change _ ≲[faint] win * 1 at a
  have b : Ev (dist (car.metric w) ESU.eta < d) := by
    simp only [dist_eq_norm]; ugrow [a, win_f, p]
  exact b.mono fun v => k v

theorem ricci_small (h : Inlet) (v : Loud) :
    Ev (∀ y ∈ FL.box, ‖Coord.ricci car.metric y‖ ≤ FL.tolerance) := by
  refine ev_forall.mpr fun w => ev_imp.mpr fun m => ?_
  have b : ‖car.metric w‖ ≲[faint] 1 :=
    plus ((metric_near h m).trans (pen_small h m)) (by ugrow [])
  have e := (ricci_eq h v m (metric_det h m)).mono fun k => congrArg norm k
  vgrow [e, b, rp, rs, radius_crumb h, crumb_wins, lp, lf, win_small, tolerance_p]

end

section
variable [Lab]

/-! ## Smoothness -/

theorem leg_smooth (b) : Ev (Cm ESU ∞ (trueLeg b)) :=
  spine_actual.mono fun g => by
    have t : Cm ESU ∞ (trueLeg true) :=
      (cm_const.add g.2.smooth.fst).postcomp legMap.contDiff
    cases b
    · have e : trueLeg false = fun p =>
          (ESU.mirrorRot p)ᵀ * trueLeg true (ESU.mirror p) * ESU.mirrorRot p :=
        funext (CovarianceAPI.otherSolder_eq actual)
      rw [e]
      exact (ESU.cm_mirrorRot.matrix_transpose.matrix_mul (t.comp ESU.cd_mirror)).matrix_mul
        ESU.cm_mirrorRot
    · exact t

theorem plank_smooth : Ev (ContDiff ℝ ∞ plank) :=
  (leg_smooth bow).mono fun g => cm_flat_iff.mp (g.comp (CabinAPI.cd_plot _))

theorem root_smooth : Ev (ContDiff ℝ ∞ rootLeg) :=
  plank_smooth.mono fun g => (mult.contDiff.comp g).clm_apply (CabinAPI.smooth car)

def ice [UIdx] := ESU.z ∘ car.plot

theorem ice_smooth [UIdx] : ContDiff ℝ ∞ ice :=
  cm_flat_iff.mp (ESU.cm_z.comp (CabinAPI.cd_plot car))

variable {w : Hy (V 4)}

theorem ice_low (h : Inlet) (p : Ev (w ∈ FL.box)) : Ev (0.2 ≤ |ice w|) :=
  (plot_booth h p).mono fun g => g.2

theorem ice_ne (h : Inlet) (p : Ev (w ∈ FL.box)) : Ev (ice w ≠ 0) :=
  (ice_low h p).mono fun g => abs_pos.mp (lt_of_lt_of_le (by norm_num) g)

theorem coat_smooth (h : Inlet) (p : Ev (w ∈ FL.box)) :
    Ev (ContDiffAt ℝ ∞ coat w) :=
  (ice_ne h p).mono fun g => (ice_smooth.contDiffAt.pow 2).inv (pow_ne_zero _ g)

theorem metric_smooth (h : Inlet) :
    Ev (∀ y ∈ FL.box, ContDiffAt ℝ ∞ car.metric y) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun p => ?_
  filter_upwards [coat_smooth h p, root_smooth, as_metric] with i c r e
  rw [e]
  exact c.smul ((dyad.contDiff.comp r).clm_apply r).contDiffAt

theorem metric_symm : Ev (∀ y, (car.metric y)ᵀ = car.metric y) :=
  as_metric.mono fun e y => by
    rw [e, Matrix.transpose_smul]
    congr 1
    change ((rootLeg y)ᵀ * ESU.eta * rootLeg y)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ESU.eta, Matrix.diagonal_transpose, ← Matrix.mul_assoc]
    rfl

/-! ## Differentiating the metric -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pd_plot [UIdx] {f : ESU → F} (g : Cm ESU 1 f) i y :
    pd i (f ∘ car.plot) y =
      ∑ j, car.J y j i • R • Ederiv j f (car.plot y) := by
  rw [pd, ← mderiv_flat, mderiv_comp y g.cmAt
    (((CabinAPI.cd_plot _).of_le (by decide)) _)]
  have e : jac (flat 4) ESU car.plot y = ESU.frame (car.plot y) * (R • car.J y) := by
    rw [← CabinAPI.jac_plot, ← Matrix.mul_assoc, ESU.frame_mul_coframe, Matrix.one_mul]
  rw [e, ← Matrix.mulVec_mulVec, mderiv_mulVec_fr, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm, smul_smul]; rfl

omit [Lab] [NormedSpace ℝ F] in
theorem faint_sum {b : Budget} {f : Hy (Fin 4 → F)} {a : Hy ℝ}
    (h : ∀ i, ‖f i‖ ≲[b] a) : ‖∑ i, f i‖ ≲[b] a :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sum_le ..)))
    (bsum (f := fun i => ‖f i‖) fun i _ => h i)

theorem card {x : Hy FM} {a : Hy ℝ} (k : ‖x‖ ≲[faint] a) i j :
    x i j ≲[faint] a :=
  Budget.Bound.trans (.of_abs_le (.of_forall (le_trans x.norm_entry_le_entrywise_sup_norm
    (le_abs_self _)))) k

theorem pd_j (h : Inlet) (p : Ev (w ∈ FL.box)) i :
    ‖pd i car.J w‖ ≲[faint] R := by
  have d := (JetAt.pd (k := 0) i
    (CabinAPI.jet valid h w (p.mono fun g => box_lite g) 1)).val
  simp only [pd_sub_const] at d
  ugrow [d]

theorem pd_ice (h : Inlet) (p : Ev (w ∈ FL.box)) i :
    ‖pd i ice w‖ ≲[faint] R := by
  have k : Coeff faint 1 ESU.z := Coeff.of_spatial S3.cm_z
  refine Budget.Bound.trans (.of_ev_eq (.of_forall (congrArg norm (pd_plot ESU.cm_z _ _)))) ?_
  refine faint_sum (f := fun j => car.J w j i • R • Ederiv j ESU.z (car.plot w)) fun j => ?_
  have a : ‖Ederiv j ESU.z (car.plot w)‖ ≲[faint] 1 := k.bound [j] _
  simp only [smul_eq_mul, Real.norm_eq_abs] at a ⊢
  ugrow [a, card (j_small h p) j i]

theorem pd_coat (h : Inlet) (p : Ev (w ∈ FL.box)) i :
    pd i coat w ≲[faint] R := by
  let g (x : ℝ) := (x ^ 2)⁻¹
  have e : Ev (pd i coat w = pd i ice w * (-(2 * ice w) / (ice w ^ 2) ^ 2)) :=
    (ice_ne h p).mono fun n => by
      have a : HasDerivAt g (-(2 * ice w) / (ice w ^ 2) ^ 2) (ice w) := by
        simpa using! (hasDerivAt_pow 2 (ice w)).inv (pow_ne_zero _ n)
      change pd i (g ∘ ice) w = _
      rw [pd_comp a.differentiableAt (ice_smooth.contDiffAt.differentiableAt (by decide)),
        a.hasFDerivAt.fderiv]
      rfl
  have d := pd_ice h p i
  simp only [Real.norm_eq_abs] at d
  ugrow [d, e, ice_low h p]

/-! ## A very smooth shape for the gradient

Approximate each factor of the leading term separately. We'll
use these same estimates to transfer both tube control and the
smooth approximant. -/

def clone [UIdx] (y) := rV (signal (car.plot y))

def part : State →L[ℝ] FM := sign bow • (legMap.comp takeA)

def rock (i : Fin 4) : State →L[ℝ] FM := sign bow • (legMap.comp (grad i))

def rail [UIdx] (y) := foot + part (clone y)

def curl [UIdx] (y) (i) := R • rock i (clone y)

def shape [UIdx] (y : V 4) : FL.Gradient := fun i => swing (rail y) (curl y i)

abbrev stock [UIdx] (y) := sigV bow (car.plot y)

def tabCost [UIdx] (y) := crumb + R * ‖stock y‖

theorem clone_near (h : Inlet) (p : Ev (w ∈ FL.box)) :
    ‖stock w - clone w‖ ≲[faint] crumb / Λ := by
  have d : ‖signal (car.plot w) - eV (stock w)‖ ≲[faint] crumb / Λ := by
    unfold crumb stock
    ugrow [signal_diff (plot_booth h p) (plot_side h p), fc, lc, lp]
  have e : Ev (‖stock w - clone w‖ =
      ‖rV (signal (car.plot w) - eV (stock w))‖) :=
    .of_forall (by intro; rw [map_sub, readV, norm_sub_rev]; rfl)
  vgrow [d, e]

theorem crumb_tab (y : Hy (V 4)) : crumb ≲[faint] tabCost y := by
  unfold tabCost
  ugrow [crumb_p, rp]

theorem part_eq [UIdx] (y) : legGap bow (car.plot y) = part (stock y) := by
  rw [leg_eq, Function.comp_apply, neck, map_smul]
  rfl

section
variable (h : Inlet) (p : Ev (w ∈ FL.box))
include h p

theorem curl_tab (i) : ‖curl w i‖ ≲[faint] tabCost w := by
  have e : Ev (‖clone w‖ ≤ ‖stock w - clone w‖ + ‖stock w‖) :=
    .of_forall (by intro; rw [norm_sub_rev]; exact norm_le_norm_sub_add ..)
  unfold curl tabCost
  vgrow [e, clone_near h p, crumb_p, rp, rs, lp, lf]

theorem plank_rail : ‖plank w - rail w‖ ≲[faint] crumb / Λ := by
  have e : Ev (‖plank w - rail w‖ =
      ‖(splitSolder bow (car.plot w) - foot) + part (stock w - clone w)‖) :=
    .of_forall (by
      intro
      rw [plank, true_eq, Pi.add_apply, part_eq, rail, map_sub part, add_sub_add_comm])
  vgrow [e, foot_near h p, clone_near h p]

variable [Light]

theorem tab_high : tabCost w ≲[faint] Λ := by
  unfold tabCost stock
  ugrow [crumb_small, raw_point h p, lp, lf, win_f]

theorem curl_high (i) : ‖curl w i‖ ≲[faint] Λ :=
  (curl_tab h p i).trans (tab_high h p)

theorem leg_rail : ‖rootLeg w - rail w‖ ≲[faint] crumb / Λ := by
  refine plus ?_ (plank_rail h p)
  simp only [sub_sub_sub_cancel_right]
  exact (rootLeg_diff h p).trans (radius_crumb h)

theorem rail_small : ‖rail w‖ ≲[faint] 1 := by
  refine plus ?_ (rootLeg_small h p)
  refine Budget.Bound.trans (.of_ev_eq (.of_forall (norm_sub_rev ..))) ?_
  ugrow [leg_rail h p, lp, lf, crumb_small]

def skid [UIdx] (y) (i) := R • Ederiv i (trueLeg bow) (car.plot y)

theorem skid_err (i) : ‖skid w i - curl w i‖ ≲[faint] crumb := by
  have e : Ev (‖skid w i - curl w i‖ =
      ‖R • (Ederiv i (splitSolder bow) (car.plot w) +
        (rock i (stock w - clone w) + lowerLeg i (neck bow (car.plot w))))‖) := by
    filter_upwards [d_true bow, dgap_split] with j a g
    rw [skid, curl, ← smul_sub, a, g, map_sub (rock i), add_sub_assoc, add_sub_right_comm]
    rfl
  have k : ‖neck bow (car.plot w)‖ ≲[faint] 1 := by
    simp only [norm_neck]
    ugrow [conn_point h p, win_f]
  vgrow [e, dsplit_le bow (car.plot w) i, clone_near h p, k, crumb_small,
    lp, lf, radius_crumb h]

theorem plank_err (i) : ‖pd i plank w - curl w i‖ ≲[faint] crumb := by
  have e : Ev (pd i plank w - curl w i =
      ∑ j, (car.J w j i • (skid w j - curl w j) +
        (car.J w - 1) j i • curl w j)) := by
    filter_upwards [true_one bow] with a g
    change pd i (trueLeg bow ∘ car.plot) _ - _ = _
    rw [pd_plot g]
    simp only [Matrix.sub_apply, smul_sub, sub_smul, sub_add_sub_cancel]
    rw [Finset.sum_sub_distrib]
    simp [Matrix.one_apply, skid]
  refine Budget.Bound.trans (.of_ev_eq (e.mono fun g => congrArg norm g))
    (faint_sum (f := fun j => car.J w j i • (skid w j - curl w j) +
      (car.J w - 1) j i • curl w j) fun j => ?_)
  vgrow [skid_err h p j, curl_high h p j, card (j_small h p) j i, card (j_diff h p) j i,
    radius_crumb h, lp]

omit [Lab] h p [Light] in
private theorem product {f g : V 4 → FM} {y}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (b : FM →L[ℝ] FM →L[ℝ] FM) i :
    pd i (fun x => b (f x) (g x)) y =
      b (pd i f y) (g y) + b (f y) (pd i g y) := by
  change pd i (fun x => (b ∘ f) x (g x)) y = _
  rw [pd_clm_apply ((b.contDiff.comp hf).contDiffAt.differentiableAt (by decide))
    (hg.contDiffAt.differentiableAt (by decide)), Function.comp_def,
    pd_clm_comp b (hf.contDiffAt.differentiableAt (by decide))]

theorem root_err (i) : ‖pd i rootLeg w - curl w i‖ ≲[faint] crumb := by
  have e : Ev (‖pd i rootLeg w - curl w i‖ =
      ‖mult (pd i plank w - curl w i) (car.J w) +
        mult (curl w i) (car.J w - 1) + mult (plank w) (pd i car.J w)‖) :=
    plank_smooth.mono fun g => by
      have prod : pd i rootLeg w =
          mult (pd i plank w) (car.J w) + mult (plank w) (pd i car.J w) :=
        product g (CabinAPI.smooth _) mult _
      have s : mult (curl w i) 1 = curl w i := mul_one _
      rw [prod, map_sub mult, sub_apply, map_sub, s, sub_add_sub_cancel,
        add_sub_right_comm]
  vgrow [e, plank_err h p i, curl_high h p i, j_small h p, j_diff h p, pd_j h p i,
    plank_small h p, radius_crumb h, lp, lf]

omit [Light] in
theorem metric_first (i) : Ev (FL.grad car.metric w i =
    pd i coat w • dyad (rootLeg w) (rootLeg w) +
      coat w • swing (rootLeg w) (pd i rootLeg w)) := by
  filter_upwards [as_metric, coat_smooth h p, root_smooth] with j e c r
  rw [e, FL.grad]
  refine (pd_smul (c.differentiableAt (by decide))
    (((dyad.contDiff.comp r).clm_apply r).contDiffAt.differentiableAt (by decide))).trans ?_
  rw [Function.comp_def, product r r]; rfl

theorem derivative_err : ‖FL.grad car.metric w - shape w‖ ≲[faint] crumb := by
  refine barray fun i => ?_
  have e : Ev (‖(FL.grad car.metric w - shape w) i‖ =
      ‖pd i coat w • dyad (rootLeg w) (rootLeg w) +
        (coat w • swing (rootLeg w) (pd i rootLeg w - curl w i) +
          (coat w - 1) • swing (rootLeg w) (curl w i) +
          swing (rootLeg w - rail w) (curl w i))‖) :=
    (metric_first h p i).mono fun g => by
      rw [Pi.sub_apply, g, shape, map_sub swing, sub_apply, map_sub, sub_smul, one_smul,
        smul_sub, sub_add_sub_cancel, sub_add_sub_cancel, add_sub_assoc]
  vgrow [e, pd_coat h p i, rootLeg_small h p, coat_small h p, root_err h p i, coat_diff h p,
    leg_rail h p, curl_high h p i, radius_crumb h, lp, lf]

theorem tab_covers : ‖FL.grad car.metric w‖ ≲[faint] tabCost w := by
  refine plus ((derivative_err h p).trans (crumb_tab w)) (barray fun i => ?_)
  unfold shape
  vgrow [rail_small h p, curl_tab h p i]

end

theorem licensed_data [Light] (h : Inlet) (v : Loud) :
    Ev (FL.Input Λ car.metric) := by
  have k : Rates true win tabCost :=
    (easy (fun _ _ => crumb_wins)).add (raw_rates h)
  have data := metered (metric_rates h) (k.dom (fun _ p => tab_covers h p))
  filter_upwards [data, metric_smooth h, metric_symm, ricci_small h v] with i f s e r
  exact ⟨s, fun y _ => e y, f.1, r, f.2⟩

/-! ## All-orders cost of the approximant -/

abbrev Axis := V 4 →L[ℝ] V 4

def bend : FM →L[ℝ] Axis :=
  Pack.asCLM {
    toFun := fun x => Pack.asCLM (Matrix.toLin' xᵀ)
    map_add' := fun x y => ContinuousLinearMap.ext fun z => by
      change (x + y)ᵀ *ᵥ z = xᵀ *ᵥ z + yᵀ *ᵥ z
      rw [Matrix.transpose_add, Matrix.add_mulVec]
    map_smul' := fun a x => ContinuousLinearMap.ext fun z => by
      change (a • x)ᵀ *ᵥ z = a • (xᵀ *ᵥ z)
      rw [Matrix.transpose_smul, Matrix.smul_mulVec] }

def brake [UIdx] := (R * Λ⁻¹) • bend (car.s.freq car.seat)

theorem brake_coord [UIdx] (y) :
    car.seat + brake y = car.coord (Λ⁻¹ • y) := by
  rw [brake, smul_apply, Cabin.coord, Matrix.mulVec_smul, mul_smul]
  rfl

theorem brake_small : ‖brake‖ ≲[faint] pitch⁻¹ := by
  have g := (Patch.jet_freq car.s faint
    (valid.shape.mono fun s => s.seat.trans (by norm_num)) 0).val
  unfold brake
  vgrow [g, lam, lp]

omit [Lab] in
private theorem infi (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

theorem affine_bill {f : Hy (V 4 → F)} (s : Ev (ContDiff ℝ ∞ f))
    {x : Hy (V 4)} {D : Hy Axis} {a b : Hy ℝ} {j : ℕ}
    (hf : ‖iteratedFDeriv ℝ j f (x + D w)‖ ≲[faint] a)
    (d : ‖D‖ ≲[faint] b) :
    ‖iteratedFDeriv ℝ j (fun y => f (x + D y)) w‖ ≲[faint] a * b ^ j := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hf.mul (d.pow j))
  filter_upwards [s] with i g
  have c : ContDiff ℝ ∞ (fun z => f (x + z)) := g.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ j ((fun z => f (x + z)) ∘ D) w‖ ≤ _
  rw [D.iteratedFDeriv_comp_right c _ (infi j), iteratedFDeriv_comp_add_left]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans_eq (by simp)

def drip [UIdx] (y) := signal (car.s.pt y)

theorem drip_smooth : Ev (ContDiff ℝ ∞ drip) :=
  signal_ok.smooth.mono fun s => contDiff_iff_contDiffAt.mpr fun _ =>
    (car.s.cmAt_pt le_rfl).mp s.cmAt

abbrev tab₁ [UIdx] := m ^ (-60 : ℝ)

theorem clone_jet (h : Inlet) (p : Ev (w ∈ FL.box)) (k : ℕ) :
    JetAt faint k tab₁ (fun y => clone (Λ⁻¹ • y)) (Λ • w) := by
  have d : Ev (‖car.seat + brake (Λ • w)‖ ≤ 25 / 64) := by
    filter_upwards [sharp h, p, lp] with i g p l
    rw [brake_coord, inv_smul_smul₀ l.ne']
    exact (g.coord w (box_lite p)).trans (by norm_num)
  have t : JetAt faint k tab₁ (fun y => drip (car.seat + brake y)) (Λ • w) := by
    refine JetAt.of_iter (drip_smooth.mono fun c =>
      ((c.of_le (infi k)).comp (contDiff_const.add brake.contDiff)).contDiffAt)
      fun n hn => ?_
    obtain ⟨j, ej⟩ := std_zero_iff.mp ((Std.const k).of_le hn)
    have q := signal_ok.jet (s := car.s) d j
    refine Budget.Bound.trans (.of_ev_eq (ej.mono fun g => by rw [g]))
      ((affine_bill drip_smooth (q.iter (.of_forall le_rfl)) brake_small).trans ?_)
    refine .of_ev_eq (pp.mono fun g => ?_)
    rw [mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ g.ne'), mul_one]
  refine (t.map rV).congr (.of_forall ?_)
  intro
  exact .of_forall fun y => by dsimp only; rw [brake_coord]; rfl

theorem shape_smooth : Ev (ContDiff ℝ ∞ shape) := by
  filter_upwards [signal_ok.smooth] with i s
  have c : ContDiff ℝ ∞ clone :=
    rV.contDiff.comp (cm_flat_iff.mp (s.comp (CabinAPI.cd_plot _)))
  have r : ContDiff ℝ ∞ rail := contDiff_const.add (part.contDiff.comp c)
  refine contDiff_pi.mpr fun j =>
    (swing.contDiff.comp r).clm_apply (((rock j).contDiff.comp c).const_smul R)

abbrev slow [UIdx] (y : V 4) := shape (Λ⁻¹ • y)

theorem slow_jet (h : Inlet) (p : Ev (w ∈ FL.box)) (k : ℕ) :
    JetAt faint k (tab₁ * tab₁) slow (Λ • w) := by
  have c := clone_jet h p k
  have f : ‖foot‖ ≲[faint] tab₁ := by unfold tab₁; ugrow [foot_bound, mp, mf]
  have r : JetAt faint k tab₁ (fun y => rail (Λ⁻¹ • y)) (Λ • w) :=
    (JetAt.const f).add (c.map part)
  refine JetAt.pi fun j => JetAt.bilinear swing r ?_ (.const _)
  refine ((c.map (rock j)).const_smul (c := R) .rfl).mono ?_
  ugrow [rp, rs]

abbrev accel [UIdx] : Axis := Λ • ContinuousLinearMap.id ℝ (V 4)

theorem accel_fast : ‖accel‖ ≲[faint] Λ := by unfold accel; vgrow []

theorem speed : Ev ((fun y => slow (0 + accel y)) = shape) :=
  lp.mono fun l => funext fun y => by
    change shape (Λ⁻¹ • (0 + Λ • y)) = _
    rw [zero_add, inv_smul_smul₀ l.ne']

theorem shape_bill (h : Inlet) (p : Ev (w ∈ FL.box)) (k : ℕ) :
    Ev (‖iteratedFDeriv ℝ k shape w‖ ≤
      m ^ (-1000000 : ℝ) * (Λ * N ^ kap) ^ k) := by
  have b : ‖iteratedFDeriv ℝ k shape w‖ ≲[faint] (tab₁ * tab₁) * Λ ^ k := by
    have s : Ev (ContDiff ℝ ∞ slow) :=
      shape_smooth.mono fun g => g.comp (contDiff_id.const_smul _)
    refine Budget.Bound.trans (.of_ev_eq (speed.mono fun g => by rw [g]))
      (affine_bill (x := 0) s ?_ accel_fast)
    simp only [zero_add]
    exact (slow_jet h p k).iter (.of_forall le_rfl)
  have bigger : Ev (0 < Λ ^ k ∧ Λ ^ k ≤ (Λ * N ^ kap) ^ k) := by
    have e : Ev (Λ ≤ Λ * N ^ kap) := by price [lp]
    exact (lp.and e).mono fun g => ⟨pow_pos g.1 _, pow_le_pow_left₀ g.1.le g.2 _⟩
  unfold tab₁ at b
  ugrow [b, bigger, mp, mf]

theorem clipped [Light] (h : Inlet) : FL.Clip Λ car.metric shape where
  smooth := shape_smooth.mono fun g _ _ => g.contDiffAt
  close := ev_forall.mpr fun w => ev_imp.mpr fun p => by
    ugrow [derivative_err h p, crumb_wins, lp, lf, win_small, tolerance_p]
  jet j := ev_forall.mpr fun _ => ev_imp.mpr fun p => shape_bill h p j

/-! ## Assembly -/

theorem finish [Light] : Packed car where
  gain := by
    by_cases h : Inlet
    · exact inlet_gain h
    · have : Shoal := ⟨ev_not.mpr h⟩
      exact exterior_gain
  edge d := by
    have : Shoal := ⟨d⟩
    exact exterior_edge
  core h v := {
    lower := by price [valid.floor, lp, mf]
    upper := lc.1
    input := licensed_data h v
    clipped := ⟨_, clipped h⟩ }

end

theorem signed_packet [Request] [Design] [Scene] [Pace] [Dial] [Years.Fleet] [Vessel] [Stage]
    [Bench] [Primitive] [Strip.Seed] [Cargo] [Tow] [Kit] [RawKit] [KitSym] [Null.Mosaic]
    [Null.TieSym] [Null.Tie] [Front.RakeData] [Sparse] [Escape.CabinAPI] [Escape.Bounds]
    [Action.Spine] [Action.CargoOK] [Action.StageCost] [Action.ReflectionAPI]
    [Action.CovarianceAPI] [Action.Strip.Basic] [Action.RecoverAPI] [Action.ExtractionCost]
    [GeoExterior] [Leak.BandAPI] [Leak.Rays.RayShape] [Leak.Rays.Stripe] [Years.FloorAPI]
    [Years.Timing] [Years.RunAPI] [Null.BandsAPI] [Null.ExtractionBandsAPI] [Null.CutAPI]
    [Null.DyadAPI] [Null.SlotAPI] [Null.BreachAPI] [Null.TieFormula] [Null.TieTransferAPI]
    [Null.Core.SessionAPI] [Null.ScoreAPI] [Null.MosaicOK] [Null.Edge.RMSAPI] [RM.BaseAPI]
    [RM.GalaxyAPI] [RM.PaneAPI] [RM.RoughAPI] [RM.ConAPI] [RM.LocalGeoAPI] [Action.StageOK]
    [RM.BrightSky] [Action.PairingAPI] [Front.Epoch.Light] :
    PacketAPI where
  ready := by
    intro _ _ _ _ _ _ _ _ c h
    let : Lab := { car := c, valid := h }
    exact finish

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.QP.signed_packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP
