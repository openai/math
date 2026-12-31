module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLinkBreeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerRims
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Tile-axis compilation

Here we prove both parts of the contract `Kiln.Theory`.

* At a prepared snapshot, we calibrate the oscillator. The local tile
  covector, rescaled by pitch, has reliable spacelike square; the inverse
  for the principal part is the virtual symbol inverse.
  The windows use any local tile phase. We check compatibility with
  weather, recovery and optical flash requirements. See `primed`.
* For batches with given grammar structure, we verify grammar closure.
  Here we use both a Fourier mode calculation with joint liftability
  and a stock calculation on the region afloat. They share an elementary
  algebra calculation for the pixel multipliers. See `Batch.works`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln

set_option autoImplicit false

noncomputable section

section

open ZoomCalc
open scoped Matrix

variable [Zoom] {s : Staff} {a : Key} {p : Snap s K} {x z : K4}

theorem q_eq (p : Snap s K) (z : K4) :
    q p z = p.mill.τ ^ 2 * p.stave.sail.symbol p.nom z := by
  unfold q raised momentum Sail.symbol
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq]

/-! ## Pointwise prices & algebra -/

/-- Foundational data of the symbol at a point (where flagged). -/
structure Charge (a : Key) (p : Snap s K) (z : K4) : Prop where
  ready : p.Ready a
  symm : (p.nom z).IsSymm
  negative : (p.nom z).det < 0
  det : Low (a.w 0) (p.nom z).det
  nom : Price (-a.w 0) (p.nom z)
  inv : Price (-a.w 0) (p.nom z)⁻¹
  mom : Price (-a.w 0) (momentum p z)
  low : Low (a.w 0) (q p z)

theorem charge (hr : p.Ready a) (hz : Stave.Bright (p.stave.sail.flag z)) :
    Charge a p z := by
  rcases hr with ⟨_, _, _, _, _, _, v, h, rfl⟩
  have hl := h.good.stave.legal v
  have hn := hl.nominal
  have hb := (h.at v).entry
  have hb' := neg_le_neg hb
  refine ⟨h.ready v, hn.symm z, hn.det_neg z, (hn.det_low z).mono hb,
    (hn.price z).mono hb', (hn.inv_price z).mono hb', ?_, ?_⟩
  · exact ((h.at v).fine.dials.τ.price.smul (hl.sail.freq hz)).mono
      (by penfee [hb, (h.at v).pitch])
  · rw [q_eq]
    refine (((h.at v).fine.dials.τ.low.pow 2).mul (hl.sail.symbol_low hz)).mono ?_
    rw [Nat.cast_ofNat]
    penfee [hb, (h.at v).pitch]

namespace Charge

variable (h : Charge a p z)
include h

theorem iq_eq : iq p z = (q p z)⁻¹ :=
  clipInv_of_le ((h.ready.fine.dials.clip.price.high (by penfee [])).abs_lt h.low).le

theorem vector : Price (-a.w 1) (v p z) := by
  rw [v, h.iq_eq]
  exact (h.low.inv.smul (h.inv.mulVec h.mom)).mono (by penfee [])

theorem low_vol : Low (a.w 0) (Stave.volume (p.nom z)) :=
  (h.det.neg.sqrt (neg_nonneg.mpr h.negative.le)).mono (by penfee [])

theorem vol_eq : (Stave.volume (p.nom z) : KC) = Raw.vol p.nominal z := by
  have he : (p.nominal z).det = KC.ofK (p.nom z).det :=
    ((algebraMap K KC).map_det _).symm
  rw [Raw.vol, he, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr h.negative)]
  rfl

theorem vol : Price (-a.w 1) (Stave.volume (p.nom z) : KC) := by
  rw [h.vol_eq]
  exact ((h.ready.background_nominal z).price_root (a.pos _).le).mono (by penfee [])

theorem dot : momentum p z ⬝ᵥ v p z = 1 := by
  rw [v, dotProduct_smul, smul_eq_mul, h.iq_eq]
  exact inv_mul_cancel₀ h.low.ne_zero

theorem setup :
    SW.Setup (pixel p z).m (pixel p z).u (pixel p z).p (pixel p z).v := by
  refine ⟨h.symm.map _, ?_, ?_⟩
  · let f := (algebraMap K KC).mapMatrix (m := Fin 4)
    change f _ * f _ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det.ne_zero), map_one]
  · have hd := (algebraMap K KC).map_dotProduct (momentum p z) (v p z)
    rw [h.dot, map_one] at hd
    exact hd.symm

end Charge

theorem pixel_sq (p : Snap s K) (z : K4) :
    SW.sq (pixel p z).u (pixel p z).p = q p z := by
  let f := algebraMap K KC
  have hu : ⇑f ∘ raised p z = ((pixel p z).u *ᵥ (pixel p z).p) :=
    funext fun i => f.map_mulVec _ _ i
  rw [SW.sq, ← hu]
  exact (f.map_dotProduct _ _).symm

/-! ## Regularity and phase -/

structure Shape (b : ℝ) (p : Snap s K) (z : K4) : Prop where
  m : Hol (fun z => (pixel p z).m) (disc b z)
  u : Hol (fun z => (pixel p z).u) (disc b z)
  k : Hol (fun z => (pixel p z).p) (disc b z)

theorem shape (hr : p.Ready a) {b} (hb : a.w 0 ≤ b) (z : K4) : Shape b p z := by
  rcases hr with ⟨_, _, r, _, P, _, v, h, rfl⟩
  have hg := h.good.stave
  have hv : Hol (fun x => (v, x)) (disc b z) := .pair (.const _) .id
  have hm : Set.MapsTo (fun x => (v, x)) (disc b z) (disc r.b (v, z)) := by
    have hb := h.aligned.entry.trans hb
    intro x hx
    exact (show High r.b (v - v) by rw [sub_self]; exact High.zero).pair (High.mono hx hb)
  let f := Algebra.linearMap K KC
  have hf : Hol (P v).stave.sail.freq (disc b z) := (hg.freq.hol _).comp hv hm
  exact ⟨((hg.nominal.hol _).comp hv hm).linear f.mapMatrix,
    ((hg.nominal_inv.hol _).comp hv hm).linear f.mapMatrix,
    ((Hol.const (P v).mill.τ).smul hf).linear (f.compLeft _)⟩

theorem nominal (hr : p.Ready a) : UniformZ (a.w 0) p.nominal where
  hol z := (shape hr le_rfl z).m
  lifts := by
    rcases hr with ⟨_, _, _, _, _, _, v, h, rfl⟩
    have hl := LiftsOn.post (.pair (.const v) .id) h.good.stave.nominal.lifts
      (U := Set.univ)
    exact .matrix fun i j => (hl.entry i j).ofK

variable {φ : K4 → K}

theorem Patch.center {sail : Sail K} (h : Patch a sail x φ) (hz : z ∈ disc (a.w 0) x) :
    Patch a sail z φ := by
  constructor <;> rw [disc_eq hz]
  exacts [h.flag, h.hol, h.dif]

theorem Patch.bright {sail : Sail K} (h : Patch a sail x φ) (hz : z ∈ disc (a.w 0) x) :
    Stave.Bright (sail.flag z) := by
  rw [h.flag z hz]
  exact ⟨1, zero_lt_one, (map_one _).le⟩

variable {j : K} {r : ℝ}
local notation "W" => window a p j x φ r

section

variable (a p j x φ r)

theorem exact_e (z : K4) : ExactPrice 0 ((W).e z) := .wave _

theorem window_wide : (W).Wide (W).S := by
  intro z hz
  exact (disc_anti (a.mono (by decide : 0 ≤ 1000))).trans (disc_eq hz).subset

variable {a p x φ}
variable [ArcTheory]

theorem lifts_inv_e (h : Patch a p.stave.sail x φ) :
    LiftsOn (fun z => ((W).e z)⁻¹) (W).S :=
  ((LiftsOn.const j).mul h.hol.lifts_disc).neg.wave.congr fun _ _ => KC.wave_neg _

variable [ElemTheory]

theorem hol_e (h : Patch a p.stave.sail x φ) (hz : z ∈ (W).S) :
    ∃ t, Hol (W).e (disc t z) :=
  ((hol_wave _).at_disc mem_disc_self).comp ((Hol.const j).mul h.hol |>.at_disc hz)

theorem D_e (h : Patch a p.stave.sail x φ) (hz : z ∈ (W).S) (i : Fin 4) :
    Cal.D i (W).e z = (W).e z * KC.I * (2 * K.pi) * (j * p.stave.sail.freq z i : K) := by
  have hd := ((HasDifZ.const j).mul
    ((h.hol.at_disc hz).hasDifZ (Pi.single i 1))).wave.difZ
  rw [zero_mul, zero_add, h.dif z hz, dotProduct_single, mul_one] at hd
  exact hd

theorem D_e' (hr : p.Ready a) (h : Patch a p.stave.sail x φ)
    (hz : z ∈ (W).S) (i : Fin 4) :
    Cal.D i (W).e z = KC.I * (W).n * (W).k z i * (W).e z := by
  have hn : (W).n * (W).k z i =
      (2 * K.pi * (j * p.stave.sail.freq z i) : K) := by
    rw [show (W).k z i = ((p.mill.τ * p.stave.sail.freq z i : K) : KC) from rfl,
      show (W).n = ((2 * K.pi * j / p.mill.τ : K) : KC) from rfl,
      ← KC.ofK_mul, ← mul_assoc,
      div_mul_cancel₀ _ hr.fine.dials.τ.pos.ne', mul_assoc]
  rw [D_e j r h hz, mul_assoc KC.I, hn, KC.ofK_mul (2 * _), KC.ofK_mul 2, KC.ofK_ofNat]
  rw [mul_assoc _ KC.I, mul_assoc, mul_comm ((W).e z)]
  rw [mul_assoc KC.I]

end

/-! ## Window geometry and prices -/

theorem two_pi : ExactPrice 0 (2 * K.pi) := by
  have h := ExactPrice.real (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne')
  rw [map_mul, map_ofNat] at h
  exact h

theorem exact_n (x φ) (hr : p.Ready a) (hj : ExactPrice r j) :
    ExactPrice (-(window a p j x φ r).speed) (window a p j x φ r).n := by
  have h := ((two_pi.mul hj).div hr.fine.dials.τ.toExactPrice).ofK
  rw [zero_add, ← neg_sub] at h
  exact h

section
variable (a p x φ j r)

theorem jac : (W).jac = fun _ => 1 := by
  funext z
  ext i k : 1
  have hd : EE.Spot.dv (W).chart z k i = (Pi.single k 1 : K4) i :=
    ((HasDifZ.id (x := z) (v := Pi.single k 1)).apply i).difZ
  rw [Axis.Window.jac, Matrix.of_apply, hd, Pi.single_apply, Matrix.one_apply]
  split
  · exact KC.ofK_one
  · exact KC.ofK_zero

theorem metric (g : MF) : (W).metric g = g := by
  funext z
  rw [Axis.Window.metric, jac, Matrix.transpose_one, one_mul, mul_one,
    show (W).scale = 1 from rfl, one_smul]
  rfl

theorem volume (g : MF) : (W).volume g = Raw.vol g := by
  funext z
  rw [Axis.Window.volume, jac, Matrix.det_one, show (W).scale = 1 from rfl,
    one_pow, one_mul, one_mul]
  rfl

theorem q_window (z : K4) : (W).q z = q p z := pixel_sq p z

end

theorem good_window [ArcTheory] [ElemTheory] (hr : p.Ready a)
    (h : Patch a p.stave.sail x φ) (hj : ExactPrice r j) (hr' : r ≤ 0) : (W).Good := by
  have hf : 0 < (W).fee := a.pos _
  have h₀ : -(W).fee ≤ -a.w 0 := neg_le_neg (a.mono (by decide))
  have h₁ : -(W).fee ≤ -a.w 1 := neg_le_neg (a.mono (by decide))
  have hc (z) (hz : z ∈ (W).S) := charge hr (h.bright hz)
  have he := exact_e a p x φ j r
  have hs := shape hr (a.mono (show 0 ≤ 1000 by decide))
  have hn := exact_n x φ hr hj
  refine' {
    fee := hf
    rate := hf.le
    speed := by
      change a.w 1000 + 10 ^ 9 * a.w 1000 ≤ a.w 20000 - r
      penfee [hr']
    wide := window_wide a p x φ j r
    chart := ⟨fun _ _ => .id, .id⟩
    jac_good := by rw [jac]; intro z _; rw [Matrix.det_one]; exact one_ne_zero
    jac := by rw [jac]; exact ⟨fun _ _ => .const _, .const _⟩
    jac_inv := by rw [jac]; exact ⟨fun _ _ => .const _, .const _⟩
    scale := one_ne_zero
    n := hn.ne_zero
    price_n := hn.price
    price_inv_n := by simpa only [neg_neg] using hn.low.inv
    e := fun z _ => (he z).ne_zero
    lifts_inv_e := lifts_inv_e j r h
    hol_e := fun _ => hol_e j r h
    d_e := fun _ => D_e' j r hr h
    k := fun z _ => (hs z).k
    close_k := by
      rw [show (W).k = (W).p from rfl, sub_self]
      exact fun _ _ => Price.zero
    setup := fun z hz => (hc z hz).setup
    m := fun z _ => (hs z).m
    u := fun z _ => (hs z).u
    p := fun z _ => (hs z).k
    light_m := fun z hz i k => ((hc z hz).nom.entry i k).ofK.mono h₀
    light_u := fun z hz i k => ((hc z hz).inv.entry i k).ofK.mono h₀
    light_p := fun z hz i => ((hc z hz).mom.apply i).ofK.mono h₀
    light_v := fun z hz i => ((hc z hz).vector.apply i).ofK.mono h₁
    vol := fun z hz => (hc z hz).low_vol.ofK.ne_zero
    light_vol := fun z hz => (hc z hz).vol.mono h₁
    light_inv_vol := fun z hz => (hc z hz).low_vol.ofK.inv.mono h₀
    fine := by
      intro z _
      change Price _ ((1 : KC) - 1)
      rw [sub_self]
      exact Price.zero
    light_taper := fun _ _ => Price.one.mono (neg_nonpos.mpr hf.le)
    virtual := by intro _ z hz; rw [q_window]; exact (hc z hz).low.ofK.ne_zero
    light_inv_q := by
      intro _ z hz
      change Price _ ((W).q z)⁻¹
      rw [q_window]
      exact (hc z hz).low.ofK.inv.mono h₀
    ..
  }
  -- Remaining fields are for secular windows.
  all_goals exact fun h => (Bool.false_ne_true h).elim

theorem bounds_window (p : Snap s K) (j x φ) {c : ℝ}
    (hr : -a.w 0 ≤ r) (hc : a.w 20001 ≤ c) : (window a p j x φ r).Bounds c := by
  have hc' : -c ≤ 0 := by penfee [hc]
  have he := exact_e a p x φ j r
  exact {
    speed := by change a.w 20000 - r ≤ c; penfee [hc, hr]
    scale := Price.one.mono hc'
    scale_inv := by
      change Price _ (1 : KC)⁻¹
      rw [inv_one]
      exact Price.one.mono hc'
    e := fun z _ => (he z).price.mono hc'
    e_inv := fun z _ => (he z).low.inv.mono (by rwa [neg_zero])
    jac := by rw [jac]; exact fun _ _ => Price.one.mono hc'
    jac_inv := by
      rw [jac]
      intro z _
      change Price _ (1 : KM)⁻¹
      rw [inv_one]
      exact Price.one.mono hc'
  }

/-! ## Calibration of pulses -/

section

open Axis
variable (p z)

theorem pixel_slice (y : KM) :
    (pixel p z).slice y = SW.cut (pixel p z).p (pixel p z).v y := by
  simp only [Pixel.slice, Pixel.back, Pixel.Y, pixel, Matrix.transpose_one, one_mul, mul_one,
    one_smul]

theorem pixel_invert (f : KM) :
    (pixel p z).invert f = (pixel p z).n2 • (pixel p z).factor •
      SW.virtual (pixel p z).m (pixel p z).p (pixel p z).v (pixel p z).iq f := by
  rw [← (SW.lin_virtual _ _ _ _).map_smul]
  simp only [Pixel.invert, Pixel.back, Pixel.load, pixel, Matrix.transpose_one, one_mul, mul_one,
    one_smul]

variable (a j x φ r)

theorem Y (y : MF) :
    (W).Y y z = ((W).e z)⁻¹ • y z := by
  rw [Window.Y, metric]

theorem F (f : MF) :
    (W).F f z = ((W).e z)⁻¹ • f z := by
  rw [Window.F, jac, inv_one, Matrix.transpose_one, one_mul, mul_one, Matrix.det_one,
    mul_one]
  rfl

theorem slice (y : MF) :
    (W).slice y z = ((W).e z)⁻¹ • (pixel p z).slice (y z) := by
  rw [Window.slice, Y, (SW.lin_cut _ _).map_smul, pixel_slice]
  rfl

theorem n_inv :
    ((W).n ^ 2)⁻¹ = (j : KC)⁻¹ ^ 2 * (pixel p z).n2 := by
  simp only [window, pixel, KC.ofK_pow, KC.ofK_div, KC.ofK_mul]
  rw [← inv_pow, inv_div, ← mul_pow, div_mul_eq_div_div, div_eq_mul_inv, mul_comm _ (j : KC)⁻¹]

theorem factor :
    (pixel p z).factor = ((W).vol z)⁻¹ := KC.ofK_inv _

variable {a p z}

theorem principal (h : Charge a p z) (f : MF) :
    (W).principal f z = ((W).e z)⁻¹ • ((j : KC)⁻¹ ^ 2) • (pixel p z).invert (f z) := by
  have hiq : ((W).q z)⁻¹ = (pixel p z).iq := by
    change _ = (iq p z : KC)
    rw [q_window, h.iq_eq, KC.ofK_inv]
  rw [Window.principal, show (W).fine z = 1 from rfl, one_mul,
    ite_eq_right (show ¬ (W).secular = true from Bool.false_ne_true),
    F, hiq, (SW.lin_virtual _ _ _ _).map_smul, smul_comm _ ((W).e z)⁻¹,
    mul_inv, n_inv a p x z, ← factor, mul_smul, mul_smul, pixel_invert]
  rfl

end

variable {k : Clock (Fin 1)} {w : Axis.Window}

theorem answers (hr : p.Ready a) (hw : w ∈ (plan a p).windows k) (y f : MF) :
    w.Answers y f ((horn p).C k y - (horn p).T k f) := by
  rcases hw with ⟨x, φ, r, h, _, rfl⟩
  refine ⟨fun _ z hz => ?_, fun he => (Bool.false_ne_true he).elim,
    fun he => (Bool.false_ne_true he).elim⟩
  rw [Y, show (window a p (k 0) x φ r).taper z = 1 from rfl, one_smul,
    Axis.Window.algebraic, slice, principal _ _ _ _ (charge hr (h.bright hz)),
    ← smul_sub]
  rfl

/-! ## Background calibration -/

variable {g : MF}

section
variable [ArcTheory] {t : ℝ}

theorem dm_hol (hg : HolAt g z) (i) :
    EE.Spot.dm g z i = Snap.partialMetric i g z := by
  have hd := hg.hasDifZ (Pi.single i 1)
  ext j k : 1
  exact ((hd.apply j).apply k).difZ

theorem dm (hg : ∀ z, Hol g (disc t z)) (i) :
    EE.Spot.dm g z i = Snap.partialMetric i g z :=
  dm_hol ((hg z).at_disc mem_disc_self) i

theorem ddm (hg : ∀ z, Hol g (disc t z)) (i j) :
    EE.Spot.ddm g z i j = Snap.partialMetric i (Snap.partialMetric j g) z := by
  have hh := (hg z).hol_difZ_const (.disc _ _) (Pi.single j 1)
  rw [EE.Spot.ddm, show (fun z => EE.Spot.dm g z j) = Snap.partialMetric j g from
    funext fun _ => dm hg j]
  exact dm_hol (hh.at_disc mem_disc_self) i

theorem fits_window (hr : p.Ready a)
    (hg : UniformZ t g) (hs : ∀ z, (g z).IsSymm) (hw : p.Weather a g)
    (h : Patch a p.stave.sail x φ) {Λ : KC} (hΛ : Price (-a.w 0) Λ) :
    (W).Fits Λ g := by
  have ha {z} (hz : z ∈ (W).S) : z ∈ p.area := Or.inr (h.bright hz)
  have ht : (W).target = 10 ^ 9 * a.w 1000 := by
    rw [Axis.Window.target, ite_eq_right (show ¬ (W).secular = true from Bool.false_ne_true)]
    rfl
  constructor
  · rw [metric, ht]
    exact fun z hz => (hw.value z (ha hz)).mono (by penfee [])
  · rw [volume, ht]
    intro z hz
    change Price _ (Raw.vol g z - (Stave.volume (p.nom z) : KC))
    rw [(charge hr (h.bright hz)).vol_eq]
    exact (hr.breeze hw (ha hz) (hs z)).vol.diff.mono (by penfee [])
  · rw [metric]
    intro z hz
    change Price (-a.w 1000 - a.w 1000) (EE.Spot.dm g z)
    refine price_pi_iff.mpr fun i => ?_
    rw [dm hg.hol]
    exact ((hr.wind (nominal hr) hw (ha hz)).first i).left.mono (by penfee [])
  · rw [metric]
    intro z hz
    change Price (-2 * a.w 1000 - a.w 1000) (EE.Spot.ddm g z)
    refine price_pi_iff.mpr fun i => price_pi_iff.mpr fun l => ?_
    rw [ddm hg.hol]
    exact ((hr.wind (nominal hr) hw (ha hz)).second i l).left.mono (by penfee [])
  · change Price (-2 * a.w 1000 - a.w 1000) (Λ / 1)
    rw [div_one]
    exact hΛ.mono (by penfee [])
  · exact fun he => (Bool.false_ne_true he).elim

end

/-! ## Plan facts -/

theorem abs_int (hj : IntK j) (hne : j ≠ 0) : |(1 : K)| ≤ |j| := by
  have ha : IntK |j| := by
    rcases le_total 0 j with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact hj.neg
  simpa only [zero_add, abs_one] using IntK.zero.add_one_le ha (abs_pos.mpr hne)

theorem low_int (hj : IntK j) (hne : j ≠ 0) : Low 0 j :=
  ExactPrice.one.low.of_abs_le (abs_int hj hne)

theorem int (hk : CartInt k) : IntK (k 0) := hk ⟨0, ()⟩

theorem prices (hk : (plan a p).Has k) (hr : ExactPrice r (k 0)) :
    -a.w 0 ≤ r ∧ r ≤ 0 :=
  ⟨hr.price_iff.mp hk.2.2, hr.low_iff.mp (low_int (int hk.1) hk.2.1)⟩

theorem price_range (hk : k ∈ (plan a p).range) : Price (-a.w 0) k := by
  intro i
  rw [Subsingleton.elim i 0]
  exact hk.2

theorem bounded (a : Key) (p : Snap s K) : Clock.Bounded (plan a p).range :=
  ⟨_, fun _ hk _ => price_range hk⟩

theorem weight [ClockTheory] (a : Key) (p : Snap s K) :
    Clock.Weight (plan a p).range (a.w 0) := by
  have h := Clock.weight_price (i := Fin 1) (a.w 0)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_one, one_mul,
    max_eq_left (a.pos _).le] at h
  exact h.of_subset fun _ => price_range

theorem good [ArcTheory] [ElemTheory] (hr : p.Ready a) (hk : (plan a p).Has k)
    (hw : w ∈ (plan a p).windows k) : w.Good := by
  rcases hw with ⟨_, _, _, h, hj, rfl⟩
  exact good_window hr h hj (prices hk hj).2

theorem bounds (hk : (plan a p).Has k) (hw : w ∈ (plan a p).windows k)
    {c : ℝ} (hc : a.w 20001 ≤ c) : w.Bounds c := by
  rcases hw with ⟨_, _, _, _, hj, rfl⟩
  exact bounds_window _ _ _ _ (prices hk hj).1 hc

theorem cover (hk : (plan a p).Has k) (hx : x ∈ (plan a p).face k) :
    ∃ w ∈ (plan a p).windows k, ∃ z ∈ w.S, w.chart z = x := by
  rcases hx with ⟨φ, h⟩
  obtain ⟨r, hj⟩ := exists_exact hk.2.1
  exact ⟨_, ⟨_, φ, r, h, hj, rfl⟩, x, mem_disc_self, rfl⟩

theorem background [ArcTheory] (hr : p.Ready a)
    (hg : ∃ t, UniformZ t g) (hs : ∀ z, (g z).IsSymm) (hd : ∀ z, (g z).det.re < 0)
    (hw : p.Weather a g) : (plan a p).Background g where
  regular := hg
  symm := hs
  negative := hd
  fits := by
    rintro _ _ _ ⟨_, _, _, h, _, rfl⟩ _ hΛ
    rcases hg with ⟨_, hg⟩
    exact fits_window hr hg hs hw h hΛ

theorem read (p : Snap s K) (k) {y : MF} (hz : y z = 0) :
    (horn p).C k y z = 0 ∧ (horn p).T k y z = 0 := by
  simp only [horn, hz, (pixel p z).linear_slice.map_zero,
    (pixel p z).linear_invert.map_zero, smul_zero, and_self]

theorem respects (k) {y} (hy : (plan a p).OnFace k y) :
    (plan a p).OnFace k ((horn p).C k y) ∧ (plan a p).OnFace k ((horn p).T k y) := by
  exact ⟨fun x hx => (hy x hx).mono fun _ hz => (read p k hz).1,
    fun x hx => (hy x hx).mono fun _ hz => (read p k hz).2⟩

theorem calibrate [ArcTheory] [ElemTheory] [Axis.Theory]
    (hr : p.Ready a) (hc : (horn p).C.Good) (ht : (horn p).T.Good) :
    (plan a p).Calibrated (horn p) where
  nonempty := ⟨0, show Price (-a.w 0) (0 : KC) from Price.zero⟩
  bounded := bounded ..
  good _ hk _ := good hr hk
  cover _ hk _ := cover hk
  C_safe := Axis.Theory.good_safe hc
  T_safe := Axis.Theory.good_safe ht
  respects k _ _ hy _ := respects k hy
  answers _ _ _ _ _ _ _ _ _ hw := answers hr hw ..
  extra_zero := trivial
  extra_sub _ _ := trivial

end

section

open ZoomCalc
open scoped Matrix

/-! ## Gilding

To prove that response multipliers are available in a coefficient algebra,
we reduce to stocking that algebra with nominal and tile ingredients of the
pixel. We will also use the same recipe for the joint lifts.
-/

variable [Zoom] {s : Staff} {a : Key} {α : Type}

/-- Stock to glaze the tile pixel in a coefficient algebra. -/
structure Glaze (F : Filigree α) (p : α → Snap s K) (x : α → K4) : Prop where
  tau : F.Ore fun t => (p t).mill.τ
  nom (i j) : F.Ore fun t => (p t).nom (x t) i j
  inv (i j) : F.Ore fun t => ((p t).nom (x t))⁻¹ i j
  freq (i) : F.Ore fun t => (p t).stave.sail.freq (x t) i
  volume : F.Ore fun t => (Stave.volume ((p t).nom (x t)))⁻¹
  iq : F.Ore fun t => iq (p t) (x t)

namespace Glaze
variable {F : Filigree α} {p : α → Snap s K} {x : α → K4} (h : Glaze F p x)
include h

theorem mom (i) : F.Ore (fun t => momentum (p t) (x t) i) :=
  h.tau.mul (h.freq i)

theorem vector (i) : F.Ore (fun t => v (p t) (x t) i) :=
  h.iq.mul (.sum (u := Finset.univ) fun j _ => (h.inv i j).mul (h.mom j))

theorem n2 : F.Gold (fun t => (pixel (p t) (x t)).n2) :=
  Filigree.Ore.cast <| ((h.tau.mul (.const (2 * K.pi)⁻¹)).pow 2).congr
    fun _ => congrArg (· ^ 2) (div_eq_mul_inv ..).symm

theorem enamel : F.Enamel False (fun t => pixel (p t) (x t)) where
  jac := .const 1
  ijac := .const 1
  scale := .const 1
  iscale := .const 1
  m i j := (h.nom i j).cast
  p i := (h.mom i).cast
  v i := (h.vector i).cast
  factor := h.volume.cast
  n2 := h.n2
  iq _ := h.iq.cast
  u := False.elim
  h := False.elim
  amp := False.elim
  iamp := False.elim
  b := False.elim
  n1 := False.elim

end Glaze

/-! ## Joint lifts -/

variable {R : Type} [Reps α R]

def lifting (S : Set α) : Filigree α where
  Gold f := LiftsOn f S
  const c := .const c
  add := LiftsOn.add
  mul := LiftsOn.mul

variable {S : Set α}

theorem lifts_det {g : α → Wing.M4} (hg : LiftsOn g S) :
    LiftsOn (fun t => (g t).det) S := by
  have hd : (lifting S).Ore (fun t => (g t).det) := by
    simp only [Matrix.det_apply']
    exact .sum fun _ _ => .mul (.const _) (.prod fun _ _ => (hg.entry _ _).ofK)
  exact (LiftsOn.re hd.cast).congr fun _ _ => KC.ofK_re _

theorem lifts_clip {c f : α → K} (hc : LiftsOn c S) (hf : LiftsOn f S)
    (hn : ∀ t ∈ S, 0 < c t) : LiftsOn (fun t => clipInv (c t) (f t)) S :=
  hf.div ((hf.pow 2).max (hc.pow 2)) (fun t ht =>
    ((pow_pos (hn t ht) 2).trans_le (le_max_right _ _)).ne')

theorem lifts_harmonic {k : α → Clock (Fin 1)} (hk : LiftsOn k S)
    (hi : ∀ t ∈ S, CartInt (k t)) : LiftsOn (fun t => (k t 0 : KC)⁻¹) S := by
  simp only [← KC.ofK_inv]
  refine LiftsOn.ofK ((lifts_clip (.const 1) (hk.apply 0)
    (fun _ _ => zero_lt_one)).congr fun t ht => ?_)
  change clipInv 1 (k t 0) = (k t 0)⁻¹
  by_cases h : k t 0 = 0
  · rw [h, inv_zero, clipInv, zero_div]
  exact clipInv_of_le (abs_int (int (hi t ht)) h)

theorem glaze_lifts {ρ : Type}
    {r : Stave.Gear} {m : Mill s K} {P : (ρ → K) → Snap s K} {mast : (ρ → K) → Mast}
    (h : Prepared a r m P mast) {v : α → ρ → K} {x : α → K4}
    (hv : LiftsOn v S) (hx : LiftsOn x S) :
    Glaze (lifting S) (fun t => P (v t)) x := by
  have hg := h.good.stave
  let p (t) := P (v t)
  have hc : LiftsOn (fun t => (p t).mill.clip) S := by
    simp only [p, h.mill]
    exact .const _
  have ht : LiftsOn (fun t => (p t).mill.τ) S := by
    simp only [p, h.mill]
    exact .const _
  have hn : LiftsOn (fun t => (p t).nom (x t)) S :=
    (hv.pair hx).post hg.nominal.lifts
  have hi : LiftsOn (fun t => ((p t).nom (x t))⁻¹) S :=
    (hv.pair hx).post hg.nominal_inv.lifts
  have hf : LiftsOn (fun t => (p t).stave.sail.freq (x t)) S :=
    (hv.pair hx).post hg.freq.lifts
  have hm := ht.smul hf
  have hq : LiftsOn (fun t => q (p t) (x t)) S :=
    .sum (s := Finset.univ) fun i _ => (hm.apply i).mul ((hi.mulVec hm).apply i)
  have hd := (lifts_det hn).neg.sqrt
  refine ⟨ht.ofK, fun i j => (hn.entry i j).ofK, fun i j => (hi.entry i j).ofK,
    fun i => (hf.apply i).ofK, (hd.inv ?_).ofK,
    (lifts_clip hc hq (fun _ _ => (h.at _).fine.dials.clip.pos)).ofK⟩
  intro t _
  have hl := (hg.legal (v t)).nominal
  exact ((hl.det_low _).neg.sqrt (neg_nonneg.mpr (hl.det_neg _).le)).ne_zero

/-! ## Kernel calibration -/

open Axis
variable {p : Snap s K}

theorem freeze_glaze (hr : p.Ready a) {x : α → K4} (hx : LiftsOn x S) :
    Glaze (lifting S) (fun _ => p) x := by
  rcases hr with ⟨_, _, _, _, _, _, _, h, rfl⟩
  exact glaze_lifts h (.const _) hx

theorem kernel_good [Axis.Theory] (hr : p.Ready a) :
    (horn p).C.Good ∧ (horn p).T.Good := by
  let D : Set (Clock (Fin 1) × K4 × KM) := Prod.fst ⁻¹' Clock.lattice _
  have he := (freeze_glaze (S := D) hr (.fst (.snd .id))).enamel
  have hf : (lifting D).Plate (fun z => z.2.2) :=
    fun i j => LiftsOn.entry (.snd (.snd .id)) i j
  constructor
  · exact Axis.Theory.kernel_localOp (b := fun _ x => (pixel p x).slice)
      (.matrix (he.slice hf)) (fun _ _ x => (pixel p x).linear_slice)
  · have hk := lifts_harmonic (S := D) (.fst .id) (fun _ hz => hz)
    exact Axis.Theory.kernel_localOp
      (b := fun k x f => ((k 0 : KC)⁻¹ ^ 2) • (pixel p x).invert f)
      ((hk.pow 2).smul (.matrix (he.invert id hf))) (fun _ _ x =>
        linear_smul (pixel p x).linear_invert _)

theorem calibrated [ArcTheory] [ElemTheory] [Axis.Theory] (hr : p.Ready a) :
    (plan a p).Calibrated (horn p) :=
  calibrate hr (kernel_good hr).1 (kernel_good hr).2

end

section

/-! ## Optical calibration -/

open ZoomCalc

variable [Zoom] {s : Staff} {p : Snap s K} {a : Key}
variable {k : Clock (Fin 1)}

theorem dc (e : Bool) : mu e 0 = 0 := by
  cases e
  · simp [mu]
  · rfl

theorem gold_mu {α : Type} {F : Filigree α} {k : α → Clock (Fin 1)}
    (hk : F.Gold fun t => (k t 0 : KC)⁻¹) (e : Bool) :
    F.Gold (fun t => mu e (k t)) := by
  cases e
  · exact .mul (.const _) hk
  · exact .const _

theorem lifts_mu {α R : Type} [Reps α R] (e : Bool) :
    Clock.LiftsSeq (fun k (_ : α) => mu e k) :=
  gold_mu (F := lifting _) (lifts_harmonic (.fst .id) (fun _ h => h)) e

theorem four_pi : ExactPrice 0 (4 * (K.pi : KC)) := by
  have h := (ExactPrice.real (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_pos.ne')).ofK
  rw [map_mul, map_ofNat, KC.ofK_mul, KC.ofK_ofNat] at h
  exact h

theorem mu_price (hk : (plan a p).Has k) :
    Price (-a.w 10) (mu false k) := by
  have hj := low_int (int hk.1) hk.2.1
  exact ((ExactPrice.I.neg.div four_pi).price.mul hj.ofK.inv).mono (by penfee [])

theorem normalize (t j f : KC) (ht : t ≠ 0) (hj : j ≠ 0) :
    2 * (-KC.I / (4 * (K.pi : KC)) * j⁻¹) *
      (KC.I * (2 * (K.pi : KC) * j / t) * (t * f)) = f := by
  calc
    _ = (-(KC.I * KC.I)) * ((4 * (K.pi : KC)) / (4 * (K.pi : KC))) *
        (j⁻¹ * j) * (t / t) * f := by ring
    _ = f := by
      rw [KC.I_mul_I, neg_neg, one_mul, div_self four_pi.ne_zero,
        inv_mul_cancel₀ hj, div_self ht, one_mul, one_mul, one_mul]

theorem direction (hr : p.Ready a) (hk : (plan a p).Has k) (x φ r i) :
    2 * mu false k * Focus.tone (window a p (k 0) x φ r) x i =
      p.stave.sail.freq x i := by
  simp only [Focus.tone, window, pixel, momentum, Pi.smul_apply, smul_eq_mul,
    KC.ofK_mul, KC.ofK_div, KC.ofK_ofNat]
  exact normalize _ _ _ hr.fine.dials.τ.low.ofK.ne_zero
    (low_int (int hk.1) hk.2.1).ofK.ne_zero

theorem align [ArcTheory] [ElemTheory] [ClockTheory] (hr : p.Ready a) :
    (hornet a p).Align a p .tile 0 where
  entropy := ((weight a p).mono (by penfee [])).of_subset (fun _ h => h.2)
  lifts e := lifts_mu e
  dc e := funext fun _ => dc e
  flash {k} _ hk x hx := by
    rcases hx with ⟨φ, h⟩
    change (plan a p).Has k at hk
    obtain ⟨r, hj⟩ := exists_exact hk.2.1
    have he := exact_e a p x φ (k 0) r
    refine ⟨_, ⟨x, φ, r, h, hj, rfl⟩, x, ?_⟩
    exact {
      good := good_window hr h hj (prices hk hj).2
      mem := mem_disc_self
      center := rfl
      rep := fun z _ => (he z).price
      rep_inv := fun z _ => by simpa only [neg_zero] using (he z).low.inv
      hm := fun h => (h rfl).elim
      tile := fun _ => {
        flag := by rw [h.flag x mem_disc_self]; norm_num
        other := rfl
        coeff := mu_price hk
        rate := a.mono (by decide)
        chart := rfl
        direction := direction hr hk x φ r
      }
    }

/-! ## Static compatibility -/

theorem primed [ArcTheory] [ElemTheory] [Axis.Theory] [ClockTheory]
    (hr : p.Ready a) : (hornet a p).Primed a p .tile 0 where
  align := align hr
  cal := calibrated hr
  lam _ h := h
  extra_smul _ _ _ := trivial
  weather _ := background hr
  range k hk := by
    change (plan a p).Has k at hk
    exact ⟨fun e => hk.2.1 (congrFun e 0), (price_range hk.2).mono (by penfee [])⟩
  in_area := by
    rintro _ _ _ ⟨_, h⟩
    exact Or.inr (h.bright mem_disc_self)
  maps := by
    rintro _ _ _ ⟨_, φ, _, h, _, rfl⟩ _ hz
    exact ⟨φ, h.center hz⟩
  read k _ _ _ _ _ _ hx _ := read p k hx
  bounds k hk _ hw := by
    change (plan a p).Has k at hk
    refine ⟨bounds hk hw (by penfee []), ?_⟩
    rcases hw with ⟨_, _, _, _, _, rfl⟩
    exact a.mono (by decide)
  wide := by
    rintro U hU k _ _ ⟨x, φ, r, _, _, rfl⟩ z hz y hy
    exact ⟨window_wide a p x φ _ r z hz.1 hy,
      hU z hz.2 (disc_anti (a.mono (by decide)) hy)⟩
  closed := by
    rintro _ _ _ _ _ _ ⟨_, _, _, _, _, rfl⟩ h
    exact (Bool.false_ne_true h).elim
  driver := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, rfl⟩ _ _
    exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩
  clean := by
    rintro _ _ _ ⟨_, _, _, _, _, rfl⟩ _ _ _
    refine ⟨rfl, ?_, fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩
    rw [(Axis.Window.lin_rest _).map_zero, Pi.zero_apply]

/-! ## Each spore is a scalar multiplier -/

def dust (p : Snap s K) (k : Clock (Fin 1)) (x : K4) : Spore → KC
  | .op .C i j c d => (pixel p x).slice (Matrix.single c d 1) i j
  | .op .T i j c d => (k 0 : KC)⁻¹ ^ 2 * (pixel p x).invert (Matrix.single c d 1) i j
  | .μ e => mu e k

theorem single_smul (c d : Fin 4) (u : KC) :
    Matrix.single c d u = u • Matrix.single c d 1 := by simp

theorem kernel (a : Key) (p : Snap s K) (s : Spore) (k) (f) (x) :
    s.kernel (hornet a p) k f x = dust p k x s * f x := by
  cases s with
  | μ => rfl
  | op o i j c d =>
    cases o
    · change (pixel p x).slice (Matrix.single c d (f x)) i j = _
      rw [single_smul c d (f x), (pixel p x).linear_slice.map_smul,
        Matrix.smul_apply, smul_eq_mul, mul_comm (f x)]
      rfl
    · change (k 0 : KC)⁻¹ ^ 2 * (pixel p x).invert (Matrix.single c d (f x)) i j = _
      rw [single_smul c d (f x), (pixel p x).linear_invert.map_smul,
        Matrix.smul_apply, smul_eq_mul, mul_comm (f x), ← mul_assoc]
      rfl

theorem Glaze.gold {α : Type} {F : Filigree α} {p : α → Snap s K} {x : α → K4}
    (h : Glaze F p x) {k : α → Clock (Fin 1)} (hk : F.Gold fun t => (k t 0 : KC)⁻¹)
    (s : Spore) : F.Gold (fun t => dust (p t) (k t) (x t) s) := by
  cases s with
  | μ e => exact gold_mu hk e
  | op o i j c d =>
    have hf := Filigree.Plate.const (P := F) (Matrix.single c d 1)
    cases o
    · exact h.enamel.slice hf i j
    · exact (hk.pow 2).mul (h.enamel.invert id hf i j)

end

section
namespace Batch

/-! ## Opening

We take an eligible tile-layer profile, of mean zero. By frame decoding
it is fine at every single-clock focus: frequency and footprint come
from the mode condition, and the frame ensures softness.

For any spore we prove its cast (operator response across cases,
parameters, and clocks) lies in the thermal layer as well. The plan
is to work directly on modes, via scalar multipliers. We have
joint liftability of the multiplier, hence can repeat the painting
in family for overall liftability. And we have a separate stock
calculation: for a fixed harmonic, on the footprint, the multiplier
belongs to the input algebra (degree zero).
-/

open ZoomCalc DSL Score Tile

variable [Zoom] {s : Staff} {t : Tune} {σ β ρ : Type} {B : Batch s t σ β ρ}
variable {d : MI σ} {u L : ℝ}

theorem Frame.face (h : B.Frame d u L) (k : Dial) {b : Cases β ρ} {x}
    (hx : (B.mast b).Afloat x) : x ∈ (plan B.key (B.snap b)).face k := by
  change (B.scene.mast b.1 b.2).Afloat x at hx
  rcases h.frame.sail hx with ⟨_, f, hf⟩
  have hs := disc_anti (x := x) h.cost
  exact ⟨f, fun y hy => (h.frame.sail ((h.frame.afloat (hs hy)).mpr hx)).1,
    hf.hol.mono hs, fun y hy => hf.dif y (hs hy)⟩

theorem mean_zero {Y : Sheet β t.key ρ} (ho : ∀ b, Clocks.Only B.seat.tile (Y b)) :
    mean B.seat Y = 0 :=
  funext fun b => (ho b).mean_zero

/-- A thermal profile isolated at this note. -/
structure Test (B : Batch s t σ β ρ) (d : MI σ) (u L : ℝ) (Y : Sheet β t.key ρ) : Prop where
  frame : B.Frame d u L
  thermal : B.scene.thermal B.seat L (B.J d) Y
  only : ∀ b, Clocks.Only B.seat.tile (Y b)

variable {Y : Sheet β t.key ρ}

theorem Frame.test (h : B.Frame d u L) (hy : B.G d Y)
    (ho : ∀ b, Clocks.Only B.seat.tile (Y b)) : B.Test d u L Y :=
  ⟨h, (h.thermal Y).mpr ⟨hy, fun b => (ho b).free⟩, ho⟩

namespace Test

variable (h : B.Test d u L Y)
include h

theorem modes : B.scene.Modes B.seat L (B.J d) Y :=
  ((h.frame.frame.decode Y).mp h.thermal).2.2.2

theorem cyclic : Cyclic B.seat Y :=
  ((h.frame.frame.decode Y).mp h.thermal).2.1

theorem uniform (b) : UniformZ (2 * B.scene.gear.pitch) (Y b) := by
  have hu := h.frame.frame.uniform h.thermal b
  rwa [mean_zero h.only, sub_zero] at hu

theorem live {b : Cases β ρ} {θ} {k : Dial} {x}
    (hk : CartInt k)
    (hne : Clock.mode (Clocks.focus B.seat.tile (Y.slice b) θ) k x ≠ 0) :
    k ∈ (plan B.key (B.snap b)).range ∧ (B.mast b).Afloat x := by
  change coeff B.seat Y k b.1 (θ,b.2,x) ≠ 0 at hne
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [coeff_zero, mean_zero h.only] at hne
    exact hne rfl
  have hc : coeff B.seat Y k ≠ 0 := by
    intro he
    rw [he] at hne
    exact hne rfl
  rcases h.modes hk hk0 hc with ⟨hp, C, _, hf, he⟩
  rw [he] at hne
  refine ⟨⟨?_, (hp.apply 0).mono (neg_le_neg h.frame.band)⟩, hf (left_ne_zero_of_mul hne)⟩
  intro he
  apply hk0
  funext i
  rw [Subsingleton.elim i 0]
  exact he

theorem fine [Finite ρ] (b : Cases β ρ) (θ) :
    (B.family b θ).plan.Fine (Clocks.focus B.seat.tile (Y.slice b) θ) := by
  have hu := UniformZ.focus_slice (b := b) (h.uniform _) B.seat.tile θ
  refine {
    regular := ⟨_, hu⟩
    band := {
      lifts := hu.lifts
      periodic := fun x => h.cyclic b.1 (θ,b.2,x)
      spectrum := fun _ hk hn => funext fun _ =>
        not_ne_iff.mp fun he => hn (h.live hk he).1
    }
    face := ?_
    soft := ?_
    extra := trivial
  }
  · intro k hk x hx
    refine ⟨u, fun y hy => not_ne_iff.mp fun he => ?_⟩
    have ha := (h.live hk.1 he).2
    exact hx (h.frame.face k ((h.frame.frame.afloat hy).mp ha))
  · rintro k hk _ ⟨x, φ, _, hp, _, rfl⟩ z hz
    change (plan B.key (B.snap b)).Has k at hk
    have hn : k ≠ 0 := fun e => hk.2.1 (congrFun e 0)
    have hp' : B.scene.Phase b.1 b.2 x (B.key.w 0) φ := ⟨hp.hol, hp.dif⟩
    have hh := h.frame.frame.peel h.thermal hk.1 hn h.frame.cost hp' θ
    simp only [neg_mul, KC.wave_neg] at hh
    exact (hh.center hz).mono (disc_anti (B.key.mono (by decide)))

end Test

/-! ### Stock calculation -/

namespace Full

variable (h : B.Full)

/-- Gilding: as the parameters range, on the area afloat. -/
def gilt : Filigree (Cases β ρ × K4) where
  Gold f := ∃ G, B.J 0 G ∧
    ∀ b θ v x, (B.mast (b,v)).Afloat x → G b (θ,v,x) = f ((b,v), x)
  const c := ⟨_, h.alg.coeffs.const c, fun _ _ _ _ _ => rfl⟩
  add := by
    rintro f g ⟨_, hx, he⟩ ⟨_, hy, he'⟩
    exact ⟨_, h.alg.coeffs.add hx hy, fun b θ v x ha =>
      congrArg₂ (· + ·) (he b θ v x ha) (he' b θ v x ha)⟩
  mul := by
    rintro f g ⟨_, hx, he⟩ ⟨_, hy, he'⟩
    exact ⟨_, h.alg.coeffs.mul hx hy, fun b θ v x ha =>
      congrArg₂ (· * ·) (he b θ v x ha) (he' b θ v x ha)⟩

theorem ground {f g} (hf : B.A f) (he : ∀ b v x, (B.mast (b,v)).Afloat x →
    f b (v,x) = (g ((b,v), x) : K)) : h.gilt.Ore g :=
  ⟨_, h.base hf, fun b _ v x => he b v x⟩

theorem flare_eq {m : Mast} {x} (ha : m.Afloat x) : flare 1 (m.mark x) = 1 := by
  have hh := ha (1/2) (by norm_num)
  rw [map_div₀, map_one, map_ofNat] at hh
  rw [flare, K.smoothTransition.one_of_one_le, KC.ofK_one]
  change (1 : K) ≤ 2 ^ 2 * m.mark x - 1
  linarith only [hh]

include h

theorem mill (b : Cases β ρ) : (B.snap b).mill = B.mill :=
  (h.prepared b.1).mill b.2

variable [Finite ρ]

theorem ready (b : Cases β ρ) : (B.snap b).Ready B.key :=
  (h.prepared b.1).ready b.2

theorem iq_gold (H : B.Frame d u L) :
    h.gilt.Ore (fun z => iq (B.snap z.1) z.2) := by
  let c := ((B.mill.τ ^ 2)⁻¹ : K)
  let F : Ground β ρ := fun b z =>
    flare 1 ((B.mast (b,z.1)).mark z.2) *
      ((B.snap (b,z.1)).stave.sail.symbol (B.snap (b,z.1)).nom z.2)⁻¹
  have hf : B.A F := h.stock.symbol_inv 1
  refine ⟨_, h.alg.coeffs.smul (c : KC) (h.base hf), ?_⟩
  intro b θ v x ha
  change (c : KC) * F b (v,x) = (iq (B.snap (b,v)) x : KC)
  have hface := H.face 0 ha
  rcases hface with ⟨_, hp⟩
  have hc := charge (h.ready _) (hp.bright mem_disc_self)
  dsimp only [F]
  rw [flare_eq ha, one_mul, hc.iq_eq, q_eq, mul_inv, h.mill, KC.ofK_mul]

theorem glaze (H : B.Frame d u L) : Glaze h.gilt (fun z => B.snap z.1) Prod.snd where
  tau := by
    simp only [h.mill]
    exact .const _
  nom i j := h.ground (h.stock.nominal i j) (fun _ _ _ _ => rfl)
  inv i j := h.ground (h.stock.nominal_inv i j) (fun _ _ _ _ => rfl)
  freq i := h.ground (h.stock.freq 1 i) (by
    intro b v x ha
    change flare 1 ((B.mast (b,v)).mark x) * _ = _
    rw [flare_eq ha, one_mul]
    rfl)
  volume := h.ground h.stock.vol_inv (fun _ _ _ _ => rfl)
  iq := h.iq_gold H

theorem gold (H : B.Frame d u L) (k) (r : Spore) :
    h.gilt.Gold (fun z => dust (B.snap z.1) k z.2 r) :=
  (h.glaze H).gold (.const _) r

end Full

/-! ### Joint painting -/

def pigment (B : Batch s t σ β ρ) (r : Spore) (Y : Sheet β t.key ρ) (b : β)
    (k : Dial) (z : Site t.key ρ) : KC :=
  r.kernel (B.family (b,z.2.1) z.1) k
    (Clock.mode (Clocks.focus B.seat.tile (Y.slice (b,z.2.1)) z.1) k) z.2.2

theorem pigment_eq (r b k z) : B.pigment r Y b k z =
    dust (B.snap (b,z.2.1)) k z.2.2 r * coeff B.seat Y k b z :=
  kernel B.key _ r k _ _

namespace Test

variable (h : B.Test d u L Y) (hb : B.Full)

include h in
theorem supported (r b) :
    Clock.Supported {k | Price (-B.key.w 0) k} (B.pigment r Y b) := by
  intro k hk hn
  funext z
  rw [pigment_eq, Pi.zero_apply]
  refine mul_eq_zero_of_right _ (not_ne_iff.mp fun he => ?_)
  have hl := h.live (b := (b,z.2.1)) (θ := z.1) (x := z.2.2) hk he
  exact hn (price_range hl.1)

variable [ClockTheory]
include h

set_option backward.isDefEq.respectTransparency.types false in
theorem lifts_coeff (b) : Clock.LiftsSeq (fun k => coeff B.seat Y k b) := by
  have hf : Lifts (fun z : Dial × Site t.key ρ => focus B.seat Y b z.2 z.1) := by
    unfold focus
    refine LiftsOn.post (.pair (.pi fun i => ?_) (.snd (.snd .id))) (h.uniform b).lifts
    by_cases hi : i = B.seat.tile
    · subst i
      simp only [Function.update_self]
      exact .fst .id
    simp only [Function.update_of_ne hi]
    exact .apply (.fst (.snd .id)) i
  exact ClockTheory.lifts_mode_seq hf

include hb

theorem lifts (r b) : Clock.LiftsSeq (B.pigment r Y b) := by
  have hd : Clock.LiftsSeq (fun k (z : Site t.key ρ) =>
      dust (B.snap (b,z.2.1)) k z.2.2 r) :=
    (glaze_lifts (hb.prepared b)
        (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id))))
      |>.gold (lifts_harmonic (.fst .id) (fun _ h => h)) r
  exact (hd.mul (h.lifts_coeff b)).congr fun _ _ => (pigment_eq ..).symm

theorem good (r : Spore) : Hull.Good (r.cast B.seat.tile B.family Y) := by
  intro b
  have hp := ClockTheory.band_paint (h.lifts hb r b) (Clock.bounded_price _) (h.supported _ _)
  have hd : Lifts (fun z : Site t.key ρ => (z.1 B.seat.tile, z)) :=
    .pair (.apply (.fst .id) _) .id
  exact hd.post hp.lifts

end Test

/-! ### Returning to the thermal layer -/

variable [Finite ρ] [ClockTheory]

namespace Test

variable (h : B.Test d u L Y) (ha : Hornet.Awake B.seat.tile B.family) (r : Spore)
include h ha

theorem cast_only : ∀ b, Clocks.Only B.seat.tile (r.cast B.seat.tile B.family Y b) :=
  ha.cast_only r h.only h.fine

theorem cast_cyclic : Cyclic B.seat (r.cast B.seat.tile B.family Y) := by
  rintro b ⟨θ,v,x⟩
  change PeriodicZ (fun t =>
    Clocks.focus B.seat.tile ((r.cast B.seat.tile B.family Y).slice (b,v)) θ (t,x))
  rw [ha.focus_cast]
  exact ((ha.armed _ _).play_band r (h.fine _ _)).periodic x

theorem cast_coeff {k : Dial} (hk : CartInt k) (b θ v x) :
    coeff B.seat (r.cast B.seat.tile B.family Y) k b (θ,v,x) =
    dust (B.snap (b,v)) k x r * coeff B.seat Y k b (θ,v,x) := by
  change Clock.mode (Clocks.focus B.seat.tile ((r.cast B.seat.tile B.family Y).slice (b,v)) θ)
    k x = _
  rw [ha.focus_cast, (ha.armed _ _).mode_play r (h.fine _ _) hk]
  exact pigment_eq r b k (θ,v,x)

variable (hb : B.Full) (hd : d ∈ B.D)
include hb hd

theorem cast_modes : B.scene.Modes B.seat L (B.J d) (r.cast B.seat.tile B.family Y) := by
  intro k hk hn hm
  have hc : coeff B.seat Y k ≠ 0 := by
    intro he
    apply hm
    funext b z
    rcases z with ⟨_, _, _⟩
    rw [h.cast_coeff ha r hk, he, Pi.zero_apply, Pi.zero_apply, mul_zero]
  rcases h.modes hk hn hc with ⟨hp, C, hc, hf, he⟩
  rcases hb.gold h.frame k r with ⟨G, hg, he'⟩
  refine ⟨hp, G * C, hb.alg.coeff_mul hd hg hc, ?_, ?_⟩
  · exact fun b z hne => hf (right_ne_zero_of_mul hne)
  rintro b ⟨θ,v,x⟩
  rw [h.cast_coeff ha r hk, he, Pi.mul_apply, Pi.mul_apply, ← mul_assoc]
  by_cases hz : C b (θ,v,x) = 0
  · rw [hz, mul_zero, mul_zero]
  rw [he' b θ v x (hf hz)]

theorem closure : B.G d (r.cast B.seat.tile B.family Y) := by
  suffices ht : B.scene.thermal B.seat L (B.J d) (r.cast B.seat.tile B.family Y) from
    ((h.frame.thermal _).mp ht).1
  refine (h.frame.frame.decode _).mpr
    ⟨h.good hb _, h.cast_cyclic ha _, ?_, h.cast_modes ha r hb hd⟩
  rw [mean_zero (h.cast_only ha _)]
  exact (hb.alg.stable hd).zero

end Test

variable [ArcTheory] [ElemTheory] [Axis.Theory]

theorem Full.awake (hb : B.Full) : Hornet.Awake B.seat.tile B.family where
  armed b _ := (primed (hb.ready b)).armed
  stable _ _ _ _ := rfl

theorem works (hb : B.Full) : Hornet.Open B.seat.tile B.family B.D B.G where
  μ_lifts _ e := lifts_mu e
  fine hd hy ho := by
    rcases hb.frame hd with ⟨_, _, h⟩
    exact (h.test hy ho).fine
  spore hd hy ho r := by
    rcases hb.frame hd with ⟨_, _, h⟩
    exact (h.test hy ho).closure hb.awake r hb hd

end Batch
end

section

open ZoomCalc

public theorem provider [ArcTheory] [ElemTheory] [Axis.Theory] [ClockTheory] :
    Theory where
  primed := primed
  works _ := Batch.works

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.Kiln.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln
