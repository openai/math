module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.SlotsWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame

/-!
# Forecasts for ordinary slots

For the ADS Xflat and Xray estimates. We give a common two-component
model (wave plus elliptic) for a family of operators.

Write the injected field as
`v = U ψ + ellLift e` (injecting wave ψ and elliptic component e).
The selector O is applied to `pass v` where `pass` is the identity
or Hessian. We work at scale p, and use frequency masks `m L` (ratio
up to 2L, plateau through ratio L). Then the model is

* `B = O pass (m 32)`: kernel at scale p, cost order one,
* `A = B (m 64) U (m 256)`: kernel with cost like √p,
* `g = (m 64) (v - U (m 256) ψ)`: common elliptic input,
* `O pass v ≈ A ψ + B g`: with error `O pass (1 - m 32) v`.

The error estimate uses leakage for the Hessian off-band; U leakage
has been put into g. For the slot price of the wave term, we may apply
A to the wave with an extra outer cutoff so that we can use endpoint
estimates. The model also gives improvements, e.g. when there isn't
appreciable wave spectrum in the band.

See the slot interface `Slots.Player` (`SlotAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Prediction

set_option autoImplicit false

noncomputable section
section
open scoped Ultra.Auction

open Micro Ultra RM Years Action Front
open scoped ContDiff Matrix

variable {I : Type}

/-! ## Nested masks -/

@[expose] public def profile (L t : ℝ) :=
  Real.smoothTransition (2 * L * t - 1) * Real.smoothTransition (2 - t / L)

section
variable {L p : ℝ}

@[expose] public def zone (p L : ℝ) := Set.Icc (p / L) (L * p)

public theorem profile_support (hL : 0 < L) {t} (hne : profile L t ≠ 0) :
    (2 * L)⁻¹ ≤ t ∧ t ≤ 2 * L := by
  obtain ⟨lo, hi⟩ := mul_ne_zero_iff.mp hne
  constructor
  · rw [inv_le_iff_one_le_mul₀' (by positivity)]
    by_contra! e
    exact lo (Real.smoothTransition.zero_of_nonpos (by linarith only [e]))
  · rw [← div_le_iff₀ hL]
    by_contra! e
    exact hi (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e.le))

public theorem profile_ring (hL : 1 ≤ L) : RingCut (profile L) where
  smooth := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  supp := ⟨_, by linarith, fun _ => profile_support (by positivity)⟩

theorem profile_zone (hp : 0 < p) (hL : 0 < L) {r}
    (hne : profile L (r / p) ≠ 0) : r ∈ zone p (2 * L) := by
  obtain ⟨lo, hi⟩ := profile_support hL hne
  exact ⟨by simpa [div_eq_inv_mul] using (le_div_iff₀ hp).mp lo, (div_le_iff₀ hp).mp hi⟩

public theorem plateau (hp : 0 < p) (hL : 0 < L) {r}
    (h : r ∈ zone p L) : profile L (r / p) = 1 := by
  rw [profile, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, one_mul]
  · linarith only [(div_le_one hL).mpr ((div_le_iff₀ hp).mpr h.2)]
  field_simp
  linarith only [(div_le_iff₀ hL).mp h.1]

def glyph [DecidableEq I] (p L : ℝ) : FSym I I := fun _ ξ =>
  profile L (rad ξ / p) • 1

theorem glyph_one [DecidableEq I] (hp : 0 < p) (hL : 2 ≤ L)
    {ξ} (h : rad ξ ∈ Set.Icc (p / 2) (2 * p)) (y) :
    glyph (I := I) p L y ξ = 1 := by
  rw [glyph, plateau hp (by linarith), one_smul]
  exact ⟨le_trans (by gcongr) h.1, le_trans h.2 (by gcongr)⟩

variable [Period]

def mask (p L : ℝ) : COp I I := MatOp.diag fun i => profile L (lam i.1 / p)

theorem ap (x : CField I) (i) :
    mask p L x i = (profile L (lam i.1 / p) : ℂ) * x i :=
  MatOp.diag_ap ..

theorem same (hp : 0 < p) (hL : 0 < L) {x y : CField I}
    (h : ∀ i, lam i.1 ∈ zone p (2 * L) → x i = y i) :
    mask p L x = mask p L y := by
  funext i
  rw [ap, ap]
  by_cases e : profile L (lam i.1 / p) = 0
  · simp [e]
  rw [h i (profile_zone hp hL e)]

theorem nesting (hp : 0 < p) (hL : 0 < L) (x : CField I) :
    mask p L (mask p (2 * L) x) = mask p L x :=
  same hp hL (fun i hi => by
    rw [ap, plateau hp (by positivity) hi, Complex.ofReal_one, one_mul])

theorem zone_upper (hp : 0 < p) (hL : 0 < L) {x : CField I} {i}
    (hi : mask p L x i ≠ 0) : lam i.1 ≤ 2 * L * p := by
  rw [ap] at hi
  exact (profile_zone hp hL (Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp hi).1)).2

theorem finite [Fintype I] [BaseAPI] (hp : 0 < p) (hL : 0 < L) (x : CField I) :
    FinSupp (mask p L x) :=
  (finite_full_le _).subset fun _ => zone_upper hp hL

theorem fork (hp : 1 ≤ p) (hL : 1 ≤ L) (x : CField I) :
    Fork (p / (2 * L)) (L * p) (zone p L) (x - mask p (2 * L) x) := by
  refine ⟨fun r hr => ?_, fun i hi => ?_⟩
  · change 2 * _ ≤ r
    exact le_trans (le_of_eq (by field_simp)) hr.1
  · rcases le_or_gt (lam i.1) (p / (2 * L)) with lo | lo
    · exact .inl lo
    refine .inr ⟨one_le_mul_of_one_le_of_one_le hL hp, fun _ hr => hr.2, ?_⟩
    rw [← mul_assoc]
    by_contra! e
    apply hi
    rw [Pi.sub_apply, ap, plateau (by positivity) (by positivity) ⟨lo.le, e.le⟩]
    simp

theorem mbd_mask (w) :
    MBd w w (mask (I := I) p L) 1 := by
  refine .diag zero_le_one fun i => ?_
  rw [one_mul, Complex.norm_real, profile, Real.norm_of_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact mul_le_of_le_one_right (w.pos i).le ((mul_le_of_le_one_left
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _))

end

section
variable [HPeriod] {p : Hy ℝ}

theorem focus [GlideAPI] [Fintype I] [DecidableEq I]
    {L : ℝ} (hp : Ev (1 ≤ p)) (hL : 1 ≤ L) :
    Focus .base 1 p (mask (I := I) p L) (glyph p L) :=
  focus_lam (profile_ring hL) hp

theorem shed (L : ℝ) {b : Budget} {w : Hy (Wt (CIdx × I))}
    {x : Hy (CField I)} (hx : OBall b w x 1) :
    OBall b w (x - mask p L x) 1 :=
  hx.sub ((RMB.of_mbd (.of_forall (mbd_mask _))).ap₁ hx)

end

/-! ## Model -/

section
variable [Period] [KitPt]

def B (p : ℝ) (w : Turn) (O : COp RawIx I) :=
  O ⊚ w.pass ⊚ mask p 32

def A (p : ℝ) (w : Turn) (O : COp RawIx I) :=
  B p w O ⊚ (mask p 64 ⊚ injectU ⊚ mask p 256)

def g (p : ℝ) (x : RunField) :=
  mask p 64 (injectPair x - injectU (mask p 256 (wavePart x)))

variable {p : ℝ} {O : COp RawIx I} (w : Turn)

theorem B_ap (row : O.RowFin) (x) :
    B p w O x = O (w.pass (mask p 32 x)) := by
  rw [B, row.mul_ap, mask, MatOp.mul_diag_ap]

variable [BaseAPI]

omit [KitPt] in
theorem row_of_bound {r : ℝ}
    (h : ∀ j i, O.get j i ≠ 0 → lam i.1 ≤ r) : O.RowFin := by
  intro j
  refine (finite_full_le r).subset fun i hi => h j i ?_
  intro e
  apply hi
  change O†.get i j = 0
  simp [MatOp.dag_get, e]

theorem B_row (row : O.RowFin) (hp : 0 < p) : (B p w O).RowFin := by
  refine row.mul (row_of_bound (r := 2 * 32 * p) ?_)
  intro j i hi
  rw [mask, MatOp.mul_diag_get] at hi
  exact (profile_zone hp (by norm_num)
    (Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp hi).2)).2

theorem A_ap (row : O.RowFin) (hp : 0 < p) (x) :
    A p w O x = B p w O (mask p 64 (injectU (mask p 256 x))) := by
  rw [A, (B_row w row hp).mul_ap]
  unfold mask
  rw [MatOp.diag_mul_ap, MatOp.mul_diag_ap]

/-- Forecast error identity. -/
theorem error (row : O.RowFin) (hp : 0 < p) (x : RunField) :
    O (w.field x) - (A p w O (wavePart x) + B p w O (g p x)) =
      O (w.pass (injectPair x - mask p 32 (injectPair x))) := by
  rw [Turn.field_eq, A_ap w row hp, g, ← map_add,
    ← map_add, add_sub_cancel, B_ap w row]
  have nest := nesting hp (L := 32) (by norm_num) (injectPair x)
  norm_num at nest
  rw [nest, map_sub, map_sub]

theorem narrow [JointAPI] (hp : 0 < p) (row : O.RowFin) {x y : Wave}
    (hx : InCone 0.3 x)
    (h : ∀ i, slam i.1.2 ∈ Set.Icc (p / 65536) (65536 * p) → y i = x i)
    (hsupp : Function.support y ⊆ Function.support x) :
    A p w O y = A p w O x := by
  suffices mask p 256 y = mask p 256 x by
    rw [A_ap w row hp, A_ap w row hp, this]
  apply same hp (by norm_num)
  intro i hi
  by_cases e : x i = 0
  · simpa [e] using not_ne_iff.mp (fun g : y i ≠ 0 => hsupp g e)
  have hi' := (hx.support_lam (by norm_num) e).2
  exact h i ⟨by linarith only [hp, hi', hi.1],
    by linarith only [hp, hi.2, slam_le_lam i.1]⟩

theorem square [JointAPI] (hp : 0 < p) (row : O.RowFin) {x : Wave}
    (hx : InCone 0.3 x) :
    A p w O (rakeSquare p x) = A p w O x := by
  apply narrow w hp row hx
  · intro i hi
    rw [rakeSquare_ap, Rake.rakeDiag_one hp, one_mul]
    exact ⟨by linarith only [hp, hi.1], by linarith only [hp, hi.2]⟩
  · exact fun _ hi => (rakeSquare_band hx hi).1

theorem pad (hp : 0 < p) (row : O.RowFin) (x : Wave) :
    A p w O (mask p 512 x) = A p w O x := by
  have nest := nesting hp (L := 256) (by norm_num) x
  norm_num at nest
  rw [A_ap w row hp, A_ap w row hp, nest]

end

variable [Request] [Design] [Scene] [Fintype I]
  {p : Hy ℝ} {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}

theorem row [BaseAPI] (sel : Selector p O a) : Ev O.RowFin :=
  sel.upper.mono (fun h => row_of_bound h)

/-! ## Kernel estimates -/

variable [Kit]
section
variable [Stage] [KitSym] [RawKit] [ThroughAPI] [GlideAPI] [SnapAPI]

theorem ell (sel : Selector p O a) (w : Turn) (n : ℕ) :
    Snap .cyl .base 1 p 1 n 1 (B p w O) (expand p (w.baseSym a)) := by
  have hp := sel.one_le
  have f := focus (I := RawIx) (L := 32) hp (by norm_num)
  cases w with
  | plain =>
    have k := (sel.focus.mul f hp).snap hp n 1
    simp only [one_mul] at k
    apply k.congr (.of_forall (by intro; simp [B, Turn.pass, MatOp.one_mul]))
    filter_upwards [hp, sel.support] with _ h ha
    funext y ζ
    dsimp only [expand, Turn.baseSym]
    by_cases e : a y (p • ζ) = 0
    · rw [e, Matrix.zero_mul]
    rw [glyph_one (by positivity) (by norm_num) (ha _ _ e), Matrix.mul_one]
  | struck =>
    have k := ThroughAPI.actual.snap hp sel.focus f n
    apply k.congr (.of_forall rfl)
    filter_upwards [hp, sel.support] with _ h ha
    funext y ζ
    dsimp only [expand, Turn.baseSym]
    by_cases e : a y (p • ζ) = 0
    · rw [e, Matrix.zero_mul, Matrix.zero_mul]
    rw [glyph_one (by positivity) (by norm_num) (ha _ _ e), Matrix.mul_one]

theorem wave (sel : Selector p O a) (w : Turn) (n : ℕ) :
    Snap .cyl .base (p ^ (0.5 : ℝ)) p 1 n 1 (A p w O) (expand p (w.waveSym a)) := by
  have hp := sel.one_le
  have k := (ell sel w (n + 64)).mul
    (ThroughAPI.u_snap hp (focus (L := 64) hp (by norm_num))
      (focus (L := 256) hp (by norm_num)) _) ⟨hp, .of_forall le_rfl, by aprice [hp]⟩
  simp only [one_mul] at k
  apply k.congr (.of_forall rfl)
  filter_upwards [hp, sel.support] with _ h ha
  funext y ζ
  dsimp only [expand, Turn.waveSym]
  by_cases e : a y (p • ζ) = 0
  · have zero : w.baseSym a y (p • ζ) = 0 := by
      cases w
      · exact e
      · simp only [Turn.baseSym, e, Matrix.zero_mul]
    rw [zero, Matrix.zero_mul, Matrix.zero_mul]
  rw [glyph_one (by positivity) (by norm_num) (ha _ _ e),
    glyph_one (by positivity) (by norm_num) (ha _ _ e), Matrix.one_mul, Matrix.mul_one]

end

/-! ## Error and elliptic bounds -/

open Ledger
variable {x : Hy RunField}
section
variable [RunAPI] [KitCost] [RoughAPI] [LampAPI]
variable [Stage] [KitSym] [RawKit] [ThroughAPI]

theorem residual [BaseAPI] (hx : Modest x) (sel : Selector p O a) (w : Turn) :
    EllPrice p p⁻¹ (O (w.field x) - (A p w O (wavePart x) + B p w O (g p x))) := by
  have hp := sel.one_le
  let v : Hy RawField := injectPair x
  let z : Hy RawField := v - mask p 32 v
  have hf : Ev (Fork (p / 32) (16 * p) (cage p) z) := by
    filter_upwards [hp] with _ h
    have t := fork h (L := 16) (by norm_num) v
    norm_num at t
    exact t
  have k := turn_gap w hf (shed 32 (hx.field_neg .plain))
  have he : OBall faint 1 (lamSlice (cage p) (w.pass z)) p⁻¹ := by
    have h := (charge_deriv (S := cage p) hp (d := p / 16) (by aprice [hp]) (by aprice [hp])
      (.of_forall (fun b => b.1))).ap k
    simp only [mul_one] at h
    exact h.congr (.of_forall (slice_idem ..))
  exact (sel.fare he).congr ((hp.and (row sel)).mono fun ⟨h, r⟩ =>
    (error w r (by positivity) x).symm)

variable [GlideAPI]

omit [RoughAPI] in
/-- Transfer a price from the band portion of the lifted elliptic input. -/
theorem price_g (hx : Modest x) (hp : Ev (1 ≤ p)) {Z : Hy ℝ}
    (hz : p ^ (-0.5 : ℝ) ≲[faint] Z)
    (he : OBall faint 1 (lamSlice (zone p 128) (ellLift (ellPart x))) Z) :
    EllPrice p Z (g p x) := by
  let w : Hy Wave := wavePart x - mask p 256 (wavePart x)
  have hf : Ev (Fork (p / 256) (128 * p) (zone p 128) w) := by
    filter_upwards [hp] with _ h
    have t := fork h (L := 128) (by norm_num) (wavePart x)
    norm_num at t
    exact t
  have k := u_leak (S := zone p 128) (d := p / 128) hp (by aprice [hp]) (by aprice [hp])
    (.of_forall (fun b => b.1)) hf (shed _ hx.wave_l2)
  have f := lamp_faint ((focus (I := RawIx) (L := 64) hp (by norm_num)).snap hp 8 1).swift hp
  have h := lamp_ell f ((k.trans hz).add he)
  simp only [one_mul] at h
  apply h.congr
  filter_upwards [hp, inject_formula hx.motif.conorm] with _ hp₀ hi
  rw [g, ← map_add, hi, add_sub_right_comm, ← map_sub]
  apply same (by positivity) (by norm_num)
  intro i hi
  norm_num at hi
  rw [lamSlice_ap, ite_eq_left hi]

end

/-! ## Wave component -/

section
variable [GlideAPI] [GraphAPI]

theorem padded_steady (hp : Ev (1 ≤ p)) : Steady .base 1 (mask p 512) := by
  have k := (focus (I := WaveIx) (L := 512) hp (by norm_num)).zoom 0
  simp only [Real.rpow_zero, div_one] at k
  refine .of_principal k (.of_forall ?_)
  intro _ q ζ _ i j hij
  have hn : i ≠ j := fun e => hij (congrArg Prod.fst e)
  rw [glyph, Matrix.smul_apply, Matrix.one_apply_ne hn, smul_zero]

variable [FrameEndpoint] [BaseAPI] [TimeAPI]

theorem padded_edge (hx : Modest x) (hp : Ev (1 ≤ p)) (hp' : p ≲[coarse] 1) :
    edgeNorm (mask p 512 (wavePart x)) ≲[faint] p := by
  let y : Hy Wave := mask p 512 (wavePart x)
  have ky : X opPath y ≲[faint] 1 :=
    (((padded_steady hp).bound 1 (hx.drawable.mono fun h => h.1)).mono
      (Budget.base_le _)).trans (by simpa only [one_mul] using hx.wave_cost)
  have below : Ev (Below (2 * 512 * p) y) :=
    hp.mono fun h i hi => (slam_le_lam _).trans
      (zone_upper (by positivity) (by norm_num) hi)
  have fin : Ev (FinSupp y) :=
    hp.mono fun h => finite (by positivity) (by norm_num) _
  have k := FrameEndpoint.bound (by aprice [hp]) (by aprice [hp'])
    (fin.mono fun f => f.fits _) below
  refine .trans (.of_ev_eq ?_) (k.trans (by aprice [ky]))
  filter_upwards [fin] with _ f
  have e : slicePeak y = brink y :=
    funext fun t => by simp only [slicePeak, (Lit.of_fin f).slice_eq, brink]
  rw [e]
  rfl

variable [LampAPI] [EnergyAPI] [JointAPI]
variable [Stage] [KitSym] [RawKit] [ThroughAPI] [SnapAPI]

theorem wave_price (hx : Modest x) (sel : Selector p O a)
    (hp' : p ≲[coarse] 1) (w : Turn) :
    SlotPrice p (A p w O (wavePart x)) := by
  have hp := sel.one_le
  have l := lamp_faint (wave sel w 8).swift hp
  let r : Hy Wave := rakeSquare p (wavePart x)
  have lit : Ev (Lit r) := (hx.toAcceptable.square_fin p).mono Lit.of_fin
  have k := l.of_l2 (lit.mono Lit.fits) (hx.resolution_l2 p).norm
  have s := fun (t : Hy ℝ) => (hx.resolution_slice p t).norm
  have sq : Ev (A p w O r = A p w O (wavePart x)) := by
    filter_upwards [hp, row sel, hx.cone] with _ h r c
    exact square w (by positivity) r c
  suffices SlotPrice p (A p w O r) from this.congr sq
  refine ⟨k.lit, k.l2.trans (by aprice []),
    fun t => (l.slice lit s t).trans (by aprice []), ?_,
    fun y => (l.point_of_slice lit s y).trans (by aprice [hp])⟩

  have k' := l.edge (hp.mono fun h =>
    Lit.of_fin (finite (by positivity) (by norm_num) _)) (padded_edge hx hp hp')
  refine .trans (.of_ev_eq ?_) (k'.trans (by aprice [hp]))
  filter_upwards [hp, row sel, sq] with _ h row e
  rw [e, pad w (by positivity) row]

end

/-! ## Forecasts -/

variable [Stage] [KitSym]
variable [LampAPI] [BaseAPI] [TimeAPI]

/-- If g has L² price Z (at least p⁻¹), the error from just using
the wave term has elliptic price Z. -/
public theorem omit_ell {g : Hy RawField} {w : Turn}
    {A : Hy (COp WaveIx I)} {B : Hy (COp RawIx I)}
    (pr : Predict p x g w O a A B) (hp : Ev (1 ≤ p))
    {Z : Hy ℝ} (hg : Ev (Fits 1 g)) (hz : wnorm 1 g ≲[faint] Z)
    (hm : p⁻¹ ≲[faint] Z) :
    EllPrice p Z (O (w.field x) - A (wavePart x)) := by
  have b := (lamp_faint (pr.ell 8).swift hp).of_l2 hg hz
  simp only [one_mul, mul_one] at b
  exact ((lift_ell pr.error hm).add b).congr (.of_forall (by intro; abel))

variable [RawKit] [ThroughAPI] [SnapAPI] [GlideAPI] [JointAPI]
variable [RunAPI] [KitCost] [RoughAPI] [GraphAPI] [EnergyAPI] [FrameEndpoint]

theorem forecast (hx : Modest x) (hp : Ev (1 ≤ p)) (hp' : p ≲[coarse] 1) :
    ∃ g, Forecast p x g :=
  ⟨g p x, {
    price := price_g hx hp (by aprice [hp]) ((slice faint _).ap₁ hx.ell_l2)
    discounted dsc := (price_g hx hp .rfl (discounted_lift hx dsc hp hp'
      (d := p / 128) (by aprice [hp]) (by aprice []) (.of_forall (fun h => h.1)))).l2
    finite := hp.mono fun h => finite (by positivity) (by norm_num) _
    predict sel w := ⟨_, _, wave sel w, ell sel w, residual hx sel w,
      wave_price hx sel hp' w, by
        filter_upwards [hp, row sel, hx.cone] with _ h r c
        exact fun _ => narrow w (by positivity) r c, by
        filter_upwards [hp, row sel, hx.cone] with _ h r c
        exact square w (by positivity) r c⟩ }⟩

theorem price (hx : Modest x) (sel : Selector p O a)
    (hp : p ≲[coarse] 1) (w : Turn) :
    SlotPrice p (O (w.field x)) := by
  obtain ⟨g, f⟩ := forecast hx sel.one_le hp
  obtain ⟨A, B, pr⟩ := f.predict sel w
  have k := omit_ell pr sel.one_le (f.price.lit.mono Lit.fits) f.price.l2 (by aprice [sel.one_le])
  exact ((lift_slot k sel.one_le).add pr.price).congr (.of_forall (sub_add_cancel ..))

open scoped Front.Epoch.Rates

theorem off_band (hx : Modest x) (sel : Selector p O a)
    (poly : p ≲[coarse] 1) (dsc : Discount p x)
    (m : Moot (rakeSquare p (wavePart x))) (w : Turn) :
    EllPrice p (p ^ (-0.5 : ℝ)) (O (w.field x)) := by
  have hp := sel.one_le
  obtain ⟨g, f⟩ := forecast hx hp poly
  obtain ⟨A, B, pr⟩ := f.predict sel w
  have k := omit_ell pr hp (f.price.lit.mono Lit.fits) (f.discounted dsc) (by aprice [hp])

  have r := (lamp_ell (lamp_faint (pr.wave 8).swift hp)
    (erase p⁻¹ m (by aprice [hp, poly]))).congr pr.square
  exact (k.add (lift_ell r (by aprice [hp]))).congr (.of_forall (sub_add_cancel ..))

public theorem provideSlot [KitBasic] : SlotAPI where
  forecast h := forecast h
  price h := price h
  square_finite h := h.toAcceptable.square_fin
  square_lit h p := (h.toAcceptable.square_fin p).mono Lit.of_fin
  square_slice h p t := (h.resolution_slice p t).norm
  square_soft h _ _ hp lo hf := square_low h.cone hp lo hf
  square_soft_pair h _ _ hp lo hf := square_low h.cone hp lo hf.fst
  price_soft h _ _ _ _ sel hp hp' lo hf :=
    off_band h sel hp (.inr ⟨_, lo, hf⟩)
      (square_low h.cone sel.one_le (by aprice [hp', sel.one_le, lo]) hf.fst)
  half h := h.field_full
  time_half h := h.field_time
  fast h _ hq poly hf := h.field_fast hq poly hf.fst hf.snd
  price_fast h _ _ _ _ sel hq poly hf w :=
    sel.fare_neg (h.field_fast hq poly hf.fst hf.snd w)
  fast_wave := by
    intro I _ x h p q O a sel hq poly lo hf he w
    have hp := sel.one_le
    by_cases hl : Ev (p ≤ q ^ (1 / 3 : ℝ))
    · exact lift_ell (sel.fare_neg (h.field_fast hq poly hf (.of_moot he) w))
        (by aprice [hp, hq, hl])
    have hl := ev_not.mpr hl
    have poly₁ : p ≲[coarse] 1 := by aprice [lo, hp, hq, poly]
    exact lift_ell (off_band h sel poly₁ (.inl he) (square_high h.cone hq lo hf) w)
      (by aprice [hp, hq, hl])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Prediction.provideSlot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Prediction
