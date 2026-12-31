module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverPress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Covariance

/-!
# Infinitesimal gauge motion

Gauge here uses vector fields which vanish near the wall, and respects
spatial inversion and deck symmetry. See `Plan.Gauge`. We show that at
**any** solution the shift is a Jacobi field with stationary drive and
momentum; this uses the local motion law for the compact Einstein density.
We need the actual price estimates and preservation of palettes. These
use ordinary palette rules, including a smooth division near the wall
(to avoid relying on multiplying by singular coefficients there).

* `Family.Bulk.shift`: palette estimate.
* `Plan.Gauge.tangent`: allowed shift (at a solution).
* `Plan.Ghost.pure_gauge`: reduction to a step estimate (kernel part of
  the regular solver; ADS qecho).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Cal ZoomCalc Ext Ext.EE.Spot Filter Wave Wave.Lab
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## Collar -/

section

variable [KmanTheory] {P : Plan} {k : ℝ} {x : KV 4}

-- The set on which radial gauge is exact, and the generating vector
-- field zero, is a neighborhood of each of its points.

theorem Plan.Valid.collar_near (hp : P.Valid k) (hx : x ∈ kTube) (hc : P.s.Collar x) :
    ∀ᶠ y in hood x, P.s.Collar y := by
  refine mem_nhdsZ.mpr ⟨k + 1.2, fun y hy => ?_⟩
  let t := x 0 - K.pi / 2
  let u := y 0 - K.pi / 2
  let s := P.s
  have h₀ : 0 ≤ k + 1.2 := by linarith only [echo_cost hp.lower]
  have h₁ : Price k (u - t) := by
    rw [show u - t = y 0 - x 0 from sub_sub_sub_cancel_right ..]
    exact ((show High _ (y-x) from hy).price 0).mono (by linarith only)
  have h₂ : Price k (s.L t - s.L u) := by
    have h₁' : Price k (t-u) := neg_sub u t ▸ h₁.neg
    apply Price.of_abs_le _ ((hp.strip.lip t u).trans (le_abs_self _))
    simpa only [zero_add] using (Price.ofNat 2).mul h₁'.sin_of.abs
  have h₃ : Price 0 (s.L t / s.L u) := by
    rw [← add_sub_cancel 1 (s.L t / s.L u)]
    rw [div_sub_one (hp.strip.pos u).ne']
    apply Price.one.add
    rw [div_eq_mul_inv]
    simpa only [add_neg_cancel] using h₂.mul (hp.strip.floor u)
  have h₄ : High 1.2 (kZ x / s.L u) := by
    change High _ (kZ x / s.L t) at hc
    have h := hc.mul_price h₃
    rwa [add_zero, div_mul_div_cancel₀ (hp.strip.pos t).ne'] at h
  have h₅ : High (k + 1.2) (kZ y - kZ x) :=
    tightZ_kZ.mapsTo_thick h₀ x (subset_kThick hx) hy
  have h₆ : High 1.2 ((kZ y - kZ x) / s.L u) := by
    rw [div_eq_mul_inv]
    exact (h₅.mul_price (hp.strip.floor u)).mono (by linarith only)
  exact (show High 1.2 (kZ y / s.L u) from by
    simpa only [sub_div, sub_add_cancel] using h₆.add h₄)

end

section

variable {A : Type} [Zero A]

def Halt (s : Strip) (Y : TField A) : Prop :=
  ∀ θ x, x ∈ kTube → s.Collar x → Y θ x = 0

theorem Halt.wall {s} {Y : TField A} (h : Halt s Y) {x} (hx : kZ x = 0) (θ) :
    Y θ x = 0 :=
  h _ _ ((kTube_iff _).mpr hx.ge) (s.collar_of_kZ_zero hx)

end

/-! ## Gauges -/

variable {P : Plan} {k p q : ℝ} {x : KV 4}
    {σ : Speed} {ν : Phase} {Y Z : TField (KV 4)} {g h : LabTen}

namespace Plan.Gauge

theorem halt (hy : P.Gauge k p Y) : Halt P.s Y := hy.collar

theorem mono (hy : P.Gauge k p Y) (e : q ≤ p) : P.Gauge k q Y :=
  { hy with price := hy.price.mono e }

variable [PhasePaletteTheory]

theorem zero : P.Gauge k p 0 where
  bulk := .zero
  price := .zero
  collar _ _ _ _ := rfl
  deck _ _ _ _ := rfl
  invt _ _ _ _ := (Matrix.mulVec_zero _).symm

theorem sub (hy : P.Gauge k p Y) (hz : P.Gauge k p Z) : P.Gauge k p (Y-Z) where
  bulk := hy.bulk.sub hz.bulk
  price := hy.price.sub hz.price
  collar _ _ hx hc := by
    rw [Pi.sub_apply, Pi.sub_apply, hy.collar _ _ hx hc, hz.collar _ _ hx hc, sub_self]
  deck _ _ _ hx := congrArg₂ (· - ·) (hy.deck _ _ _ hx) (hz.deck _ _ _ hx)
  invt _ _ _ hx := by simp only [Pi.sub_apply, hy.invt _ _ _ hx, hz.invt _ _ _ hx, Matrix.mulVec_sub]

theorem add (hy : P.Gauge k p Y) (hz : P.Gauge k p Z) : P.Gauge k p (Y+Z) := by
  simpa only [zero_sub, sub_neg_eq_add] using hy.sub (zero.sub hz)

end Plan.Gauge

/-! ## Lie derivative rules -/

theorem shift_sample (ν) (g Y) (θ x) :
    shift ν g Y θ x = kZ x ^ 2 • lieCov (sample ν Y θ x)
      (WAction.phys kZ (sample ν g θ x)) x :=
  rfl

theorem shift_wall (ν) (g Y) (θ) (hx : kZ x = 0) : shift ν g Y θ x = 0 := by
  rw [shift_sample,hx,sq,zero_mul,zero_smul]

variable [ZoomTheory]

omit [ZoomTheory] in
theorem nice_sample_vec (hv : Price 0 ν) (hy : SmoothT Y kTube)
    (hx : x ∈ kTube) (θ) : niceV (sample ν Y θ x) x :=
  niceV_zoom.mpr (hol_stamp hy hv _ hx)

theorem shift_sub (hv : Price 0 ν) (g)
    (hy : SmoothT Y kTube) (hz : SmoothT Z kTube) :
    SameT (shift ν g (Y-Z)) (shift ν g Y - shift ν g Z) := by
  intro θ x hx
  have e : sample ν (Y - Z) θ x = fun t => sample ν Y θ x t - sample ν Z θ x t := rfl
  rw [Pi.sub_apply, Pi.sub_apply, shift_sample, shift_sample, shift_sample,
    e, ← smul_sub, lieCov, lieCov, lieCov,
    dv_sub (nice_sample_vec hv hy hx θ) (nice_sample_vec hv hz hx θ)]
  apply congrArg
  ext i j
  simp only [EE.lieCov, Matrix.of_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Pi.sub_apply, sub_mul]
  abel

variable [Collar.Theory]

omit [Loom] [ZoomTheory] [Collar.Theory] in
theorem inside (hx : 0 < kZ x) : x ∈ kTube := (kTube_iff x).mpr hx.le

omit [Loom] in
theorem eventually_inside (hx : 0 < kZ x) : ∀ᶠ y in hood x, y ∈ kTube :=
  ((Collar.nice_z x).eventually_pos hx).mono fun _ => inside

theorem Halt.shift [KmanTheory] (hY : Halt P.s Y) (hp : P.Valid k) (hv : Price 0 ν)
    (hy : SmoothT Y kTube) (g) : Halt P.s (Lab.shift ν g Y) := by
  intro θ x hx hc
  rcases ((kTube_iff _).mp hx).lt_or_eq with hs|hs
  · have e : sample ν Y θ x =ᶠ[hood x] (fun _ => 0) :=
      ((eventually_inside hs).and (hp.collar_near hx hc)).mono fun _ h => hY _ _ h.1 h.2
    rw [shift_sample, lieCov, dv_congr (nice_sample_vec hv hy hx θ) e, dv_const,
      sample_self, hY θ x hx hc]
    ext; simp [EE.lieCov]
  · exact shift_wall _ _ _ _ hs.symm

/-! ## Compact formula

We can supply an arbitrary rate satisfying the scalar equation.
-/

omit [Loom] in
theorem shift_phys {j : FG.Disk K K} (hj : niceM j x)
    {V : KV 4 → KV 4} {r : KV 4 → K}
    (hr : V x ⬝ᵥ WAction.dz K kZ x = kZ x * r x) (hx : kZ x ≠ 0) :
    kZ x ^ 2 • lieCov V (WAction.phys kZ j) x = WAction.wLie .ric V r j x := by
  have hz : nice kZ x := Collar.nice_z x
  have e : r x = ∑ i, (kZ x)⁻¹ * (V x i * Cal.D i kZ x) := by
    change _ = ∑ i, (kZ x)⁻¹ * (V x i * WAction.dz K kZ x i)
    rw [← Finset.mul_sum, ← dotProduct, hr, inv_mul_cancel_left₀ hx]
  ext i k
  simp only [WAction.wLie, lieCov, EE.lieCov, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold WAction.phys
  rw [dm_smul ((hz.pow 2).inv (pow_ne_zero _ hx)) hj, D_inv (hz.pow 2) (pow_ne_zero _ hx),
    D_pow hz]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Smooth model for required rate. -/
def load (Y : TField (KV 4)) (θ : Phase) : KV 4 → K :=
  FG.strip 1 (fun x => Y θ x ⬝ᵥ WAction.dz K kZ x)

omit [ZoomTheory] [Collar.Theory] in
theorem load_mul (Y) (θ) (hx : kZ x ≠ 0) :
    Y θ x ⬝ᵥ WAction.dz K kZ x = kZ x * load Y θ x := by
  rw [load, FG.strip_of_ne hx]
  change _ = kZ x * (((kZ x) ^ 1)⁻¹ * _)
  rw [pow_one, mul_inv_cancel_left₀ hx]

def compactShift (ν : Phase) (g : LabTen) (Y : TField (KV 4)) : LabTen :=
  fun θ x => WAction.wLie .ric (sample ν Y θ x) (load Y θ) (sample ν g θ x) x

theorem shift_eq_compact (Y) (θ) (hg : niceM (sample ν g θ x) x) (hx : kZ x ≠ 0) :
    shift ν g Y θ x = compactShift ν g Y θ x := by
  rw [shift_sample]
  exact shift_phys hg (by rw [sample_self]; exact load_mul Y θ hx) hx

/-! ## Estimates -/

section

variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]

namespace Family

variable {X R : Type} [Reps X R] {F : Family X}
variable {ν : X → Phase} {g : X → LabTen} {Y : X → TField (KV 4)}

omit [ZoomTheory] [Collar.Theory] in
theorem Bulk.load (hy : F.Bulk p Y) (hp : F.Valid) (hc : ∀ a ∈ F.dom, Halt (F.strip a) (Y a)) :
    F.Bulk (p - 2*F.k) (fun a => Echo.load (Y a)) := by
  have h : F.Bulk p (fun a θ x => Y a θ x ⬝ᵥ WAction.dz K kZ x) :=
    sum (fun i _ => (hy.apply i).rmul (hp.bulk_dz.apply i) hp)
  unfold Echo.load
  rw [show 2*F.k = 2*(1:ℕ)*F.k by norm_num]
  apply h.strip hp
  intro a ha θ t w j hj
  rw [show j = 0 by omega, FG.rayCoef_zero]
  rw [(hc a ha).wall (FG.z_put w.2), zero_dotProduct]

omit [ZoomTheory] [Collar.Theory] in
theorem Bulk.compactShift (hy : F.Bulk p Y) (hp : F.Valid) (hv : F.Item 0 ν)
    (hg : F.Bulk 0 g) (hc : ∀ a ∈ F.dom, Halt (F.strip a) (Y a)) :
    F.Bulk (p - 2*F.k) (fun a => Echo.compactShift (ν a) (g a) (Y a)) := by
  unfold Echo.compactShift
  simp only [WAction.wLie, lieCov, sample_self]
  refine sub (matrix fun i j => ?_)
    (((const hp (Price.ofNat 2)).lmul (hy.load hp hc) hp).rsmul hg hp)
  simp only [EE.lieCov, Matrix.of_apply]
  refine sum fun l _ => ?_
  exact ((((hy.apply l).mul ((hg.dm hp hv l).entry i j) hp).mono (by linarith only)).add
    (((hy.apply l).D hp hv i).rmul (hg.entry l j) hp)).add
      (((hy.apply l).D hp hv j).rmul (hg.entry i l) hp)

theorem Bulk.shift (hy : F.Bulk p Y) (hp : F.Valid) (hv : F.Item 0 ν)
    (hg : F.Bulk 0 g) (hc : ∀ a ∈ F.dom, Halt (F.strip a) (Y a)) :
    F.Bulk (p - 2*F.k) (fun a => Lab.shift (ν a) (g a) (Y a)) := by
  have h := hy.compactShift hp hv hg hc
  refine h.congr hp ?_
  intro a ha θ x hx
  have hv := hv.price a ha
  have e (x : KV 4) (hx : x ∈ kThick (2*F.k) kTube) (hne : kZ x ≠ 0) :
      Echo.compactShift (ν a) (g a) (Y a) θ x = Lab.shift (ν a) (g a) (Y a) θ x := by
    refine (shift_eq_compact _ _ ?_ hne).symm
    rw [sample]
    apply niceM_zoom.mpr
    let θ' := θ - x 0 • ν a
    obtain ⟨r,hr⟩ := (hg.bulk a ha).hol_thick (θ' + x 0 • ν a) x hx
    refine ⟨max r (r-0), fun _ hd hm =>
      hr ((ArcModule.add (.const θ') (ArcModule.smul (hd.apply 0) (.const (ν a)))).pair hd)
        (fun _ ht => ?_)⟩
    have v : High _ (_ - x) := hm ht
    exact mem_kBall_prod.mpr ⟨shift_phase_close _ hv v, v.mono (le_max_left ..)⟩
  by_cases hs : kZ x = 0
  · rw [shift_wall _ _ _ _ hs]
    have ht := (kTube_iff _).mpr hs.ge
    refine FG.side_eqM (niceM_zoom.mpr (hol_of_smoothT (h.bulk a ha).smoothT θ ht))
      (niceM.const 0) hs.ge ?_
    have j := hp.plan a ha
    have hvv := (hc a ha).shift j hv (hy.bulk a ha).smoothT (g a)
    exact (FG.side_pos.and ((j.collar_near ht (Strip.collar_of_kZ_zero _ hs)).filter_mono
      FG.side_le)).mono fun y hy =>
        (e y (subset_kThick (inside hy.1)) hy.1.ne').trans (hvv θ y (inside hy.1) hy.2)
  · exact e x hx hs

end Family

namespace Plan

theorem Gauge.shift (hy : P.Gauge k p Y) (hp : P.Valid k) (hv : Price 0 ν)
    (hg : P.Bulk k g) (hw : PriceT 0 g) :
    P.Bulk k (Lab.shift ν g Y) ∧ PriceT (p - 2*k) (Lab.shift ν g Y) :=
  Family.bulk_singleton.mp
    ((Family.bulk_singleton.mpr ⟨hy.bulk,hy.price⟩).shift (Family.valid_singleton.mpr hp)
      (.const hv) (Family.bulk_singleton.mpr ⟨hg,hw⟩) (fun _ _ => hy.halt))

theorem Gauge.shift_lip [Box.StepTheory] (hy : P.Gauge k p Y) (hp : P.Valid k)
    {μ} (hv : Price 0 ν) (hm : Price 0 μ)
    (hg : P.Bulk k g) (hh : P.Bulk k h) (hw : PriceT 0 g) (hu : PriceT 0 h)
    (hd : Price q (ν - μ)) (hc : PriceT q (g - h)) :
    PriceT (p + q - 2*k) (Lab.shift ν g Y - Lab.shift μ h Y) := by
  have e : (P.reel k q).Bulk 0 (chord g h) :=
    .chord (hg.fixed hw _) (hh.fixed hu _) hp (by rwa [zero_add])
  have j : (P.reel k q).Item 0 (chord ν μ) := .chord hv hm (by rwa [zero_add])
  have d := ((hy.bulk.fixed hy.price _).shift (hp.reel q) j e (fun _ _ => hy.halt)).lip
  rw [show p + q - 2*k = p - 2*k + q by ring]
  rwa [chord_one, chord_one, chord_zero, chord_zero] at d

end Plan

end

/-! ## Symmetry

A general covariance lemma: at a pair of points related by `b`, if
the metric and gauge generator match by `b` on matched samples,
so does the shift. This is also useful if one is *constructing*
a gauge generator and needs to project it.
-/

namespace Bounce

variable (b : Bounce K)

omit [Loom] [ZoomTheory] [Collar.Theory] in
theorem pos_tube (hx : x ∈ kTube) : b.pos x ∈ kTube :=
  (kTube_iff _).mpr (show 0 ≤ Collar.z (b.pos x) by rw [b.z_pos]; exact (kTube_iff _).mp hx)

omit [Loom] [ZoomTheory] [Collar.Theory] in
theorem phys_ten (g : FG.Disk K K) :
    WAction.phys kZ (b.ten g) = b.ten (WAction.phys kZ g) := by
  funext y
  simp only [ten, WAction.phys, Matrix.mul_smul, Matrix.smul_mul,
    show kZ (b.pos y) = kZ y from b.z_pos _]

theorem shift_match (hv : Price 0 ν) (d : Phase) (hh : SmoothT h kTube)
    (hz : SmoothT Z kTube)
    (e : ∀ θ y, y ∈ kTube → g θ y = b.ten (h (θ + d)) y)
    (f : ∀ θ y, y ∈ kTube → Y θ y = b.vec (Z (θ + d)) y) (hx : x ∈ kTube) (θ) :
    shift ν g Y θ x = b.ten (shift ν h Z (θ + d)) x := by
  have hb : kZ (b.pos x) = kZ x := b.z_pos _
  rw [ten, shift_sample, shift_sample, hb, Matrix.mul_smul, Matrix.smul_mul]
  rcases ((kTube_iff _).mp hx).eq_or_lt with hs|hs
  · rw [← hs, sq, zero_mul, zero_smul, zero_smul]
  apply congrArg
  let A := WAction.phys kZ (sample ν h (θ + d) (b.pos x))
  let B := sample ν Z (θ + d) (b.pos x)
  have ep (y) : θ + d - b.pos x 0 • ν + b.pos y 0 • ν = θ - x 0 • ν + y 0 • ν + d := by
    simp only [pos, Collar.put_zero, add_smul]
    abel
  have ea : b.ten A =ᶠ[hood x] WAction.phys kZ (sample ν g θ x) := by
    unfold A
    rw [← phys_ten]
    refine (eventually_inside hs).mono fun y hy => ?_
    simp only [WAction.phys, ten, sample, stamp_apply, ep, e _ y hy]
  have eb : b.vec B =ᶠ[hood x] sample ν Y θ x := by
    refine (eventually_inside hs).mono fun y hy => ?_
    simp only [B, vec, sample, stamp_apply, ep, f _ y hy]
  have ha : niceM A (b.pos x) := WAction.nice_phys (Collar.nice_z _)
    (hb.symm ▸ hs.ne') (nice_stamp hh hv _ (b.pos_tube hx))
  have hc : niceV B (b.pos x) := nice_sample_vec hv hz (b.pos_tube hx) _
  refine Eq.trans ?_ (b.lieCov_ten hc ha)
  rw [lieCov, lieCov, hood_self ea, hood_self eb, dm_congr (b.nice_ten ha) ea,
    dv_congr (b.nice_vec hc) eb]

end Bounce

variable {s : Strip}

namespace Bounce

omit [ZoomTheory] [Collar.Theory]

def tick : Bounce K := ⟨K.pi, false⟩

def flipSpace : Bounce K := ⟨0, true⟩

omit [Loom] in
theorem tick_pos (t v) : tick.pos (ktx t v) = ktx (t + K.pi) v := by
  change tick.pos (Collar.put _ _) = Collar.put _ _
  rw [pos_put]; simp [tick, space, parity]

omit [Loom] in
theorem flip_pos (t v) : flipSpace.pos (ktx t v) = ktx t (-v) := by
  change flipSpace.pos (Collar.put _ _) = Collar.put _ _
  rw [pos_put]; simp [flipSpace, space, parity]

omit [Loom] in
theorem tick_mat : tick.mat K = 1 := mat_false ..

omit [Loom] in
theorem flip_mat : flipSpace.mat K = mirDisk := rfl

theorem tick_iff : DeckT g kTube ↔
    ∀ θ y, y ∈ kTube → g θ y = tick.ten (g (θ + Phase.deck)) y := by
  simp only [ten, tick_mat, one_mul, mul_one]
  constructor
  · intro e θ y; rw [← ktx_ksp y, tick_pos]; exact fun hy => (e _ _ _ hy).symm
  · intro e θ t v hx; rw [e θ _ hx, tick_pos]

theorem tick_vec_iff : DeckT Y kTube ↔
    ∀ θ y, y ∈ kTube → Y θ y = tick.vec (Y (θ + Phase.deck)) y := by
  simp only [vec, tick_mat, Matrix.one_mulVec]
  constructor
  · intro e θ y; rw [← ktx_ksp y, tick_pos]; exact fun hy => (e _ _ _ hy).symm
  · intro e θ t v hx; rw [e θ _ hx, tick_pos]

omit [Loom] in
theorem neg_tube {t v} (hx : ktx t v ∈ kTube) : ktx t (-v) ∈ kTube :=
  flip_pos t v ▸ flipSpace.pos_tube hx

theorem flip_iff : InvtT g kTube ↔
    ∀ θ y, y ∈ kTube → g θ y = flipSpace.ten (g (θ + 0)) y := by
  simp only [add_zero, ten, flip_mat]
  constructor
  · intro e θ y; rw [← ktx_ksp y, flip_pos]
    intro hy; simpa only [neg_neg] using e θ _ _ (neg_tube hy)
  · intro e θ t v hx; rw [e θ _ (neg_tube hx), flip_pos, neg_neg]

theorem flip_vec_iff :
    (∀ θ t v, ktx t v ∈ kTube → Y θ (ktx t (-v)) = mirDisk *ᵥ Y θ (ktx t v)) ↔
    ∀ θ y, y ∈ kTube → Y θ y = flipSpace.vec (Y (θ + 0)) y := by
  simp only [add_zero, vec, flip_mat]
  constructor
  · intro e θ y; rw [← ktx_ksp y, flip_pos]
    intro hy; simpa only [neg_neg] using e θ _ _ (neg_tube hy)
  · intro e θ t v hx; rw [e θ _ (neg_tube hx), flip_pos, neg_neg]

end Bounce

/-! ## Squarely inside the wall

General book-keeping for a perturbation staying off the collar.
-/

namespace Halt

variable [KmanTheory] [LinearTheory]

theorem coef (h₀ : Halt P.s h) (hp : P.Valid k) (hh : SmoothT h kTube) (n) :
    Lab.coef n h = 0 := by
  rw [← (coef_linear n).zero]
  funext θ x
  have he := FG.z_put (t := x.1) x.2.2
  have hx := (kTube_iff _).mpr he.ge
  have hc := hp.collar_near hx (Strip.collar_of_kZ_zero _ he)
  exact FG.coef_side x.2.2 (niceM_zoom.mpr (hol_of_smoothT hh θ hx)) (niceM.const 0)
    ((FG.side_pos.and (hc.filter_mono FG.side_le)).mono
      fun y hy => h₀ θ y (inside hy.1) hy.2) n

theorem drive (h₀ : Halt P.s h) (hp : P.Valid k) (hh : SmoothT h kTube) (σ) :
    dDrive σ h = 0 := by
  rw [dDrive,h₀.coef hp hh]
  funext θ x; simp [inert]

theorem mom (h₀ : Halt P.s h) (hp : P.Valid k) (hh : SmoothT h kTube) (σ g) :
    dmom σ g h = 0 := by
  rw [← (dmom_linear σ g).zero, dmom, dmom, h₀.drive hp hh, h₀.coef hp hh,
    dDrive_zero, (coef_linear _).zero]

theorem clean (h₀ : Halt P.s h) (hp : P.Valid k) (hh : SmoothT h kTube)
    (hg : SmoothT g kTube) (hv : Price 0 ν) :
    CleanVar ν g h := by
  intro θ t w
  have he := FG.z_put (t := t) w.2
  have hx := (kTube_iff _).mpr he.ge
  have hj := nice_stamp hg hv θ hx
  have hc := hp.collar_near hx (Strip.collar_of_kZ_zero _ he)
  exact (clean_zero ν g θ t w).congr_side w.2 hj (niceM.const 0) hj
    (nice_stamp hh hv θ hx) .rfl
    ((FG.side_pos.and (hc.filter_mono FG.side_le)).mono
      fun y hy => (h₀ _ y (inside hy.1) hy.2).symm)

theorem ready (h₀ : Halt P.s h) (hp : P.Valid k) (hh : SmoothT h kTube)
    (hs : 0 < 1 + σ.d0) (hr : ReadyF h) : ReadyH P.s σ h := by
  have e (θ x) (hx : x ∈ kTube) (hc : P.s.Collar x) : FG.RadialVar (h θ) x := by
    rw [FG.RadialVar, h₀ _ _ hx hc, Matrix.zero_mulVec]
  exact
    { toSmoothT := Trim.shell_full.symm ▸ hh
      radialCollar := e
      radial := ⟨_, lipRadius_range (echo_cost hp.lower).le, fun θ x hx =>
        e _ _ (lip_shell_tube hx) (hp.strip.lip_collar hx)⟩
      pos := hs
      radii := ⟨le_rfl,zero_lt_one⟩
      symm := Trim.shell_full.symm ▸ hr.symm
      deck := Trim.shell_full.symm ▸ hr.deck
      invt := Trim.shell_full.symm ▸ hr.invt
      coef1 := h₀.coef hp hh 1
      atf := by rw [h₀.drive hp hh]; exact SignalW.zero.atf
      odd := by rw [h₀.drive hp hh]; exact SignalW.zero.odd }

end Halt

/-! ## Gauge invariance -/

omit [Loom] [ZoomTheory] [Collar.Theory] in
def rate (V : KV 4 → KV 4) (x : KV 4) : K :=
  (V x ⬝ᵥ WAction.dz K kZ x) / kZ x

omit [Loom] in
theorem nice_rate {V : KV 4 → KV 4} (hv : niceV V x) (hx : 0 < kZ x) :
    nice (rate V) x :=
  (hv.dot (WAction.nice_dz (Collar.nice_z x))).div (Collar.nice_z x) hx.ne'

omit [Loom] [ZoomTheory] [Collar.Theory] in
theorem rate_mul (V) (hx : 0 < kZ x) :
    V x ⬝ᵥ WAction.dz K kZ x = kZ x * rate V x := by
  rw [rate, mul_div_cancel₀ _ hx.ne']

theorem ReadyG.stamp_metric (hg : ReadyG s σ g)
    (hv : Price 0 ν) (hx : 0 < kZ x) (θ) :
    IsMetricAt (Lab.stamp ν g θ) x :=
  ⟨nice_stamp hg.smoothTube hv θ (inside hx),
    (eventually_inside hx).mono fun _ hy => hg.symm _ _ (Trim.shell_full.symm ▸ hy),
    hg.det _ _ (Trim.shell_full.symm ▸ inside hx)⟩

theorem ReadyG.symm_shift (hg : ReadyG s σ g) (hv : Price 0 ν)
    (hy : SmoothT Y kTube) (hx : x ∈ kTube) (θ) :
    (shift ν g Y θ x).IsSymm := by
  rcases ((kTube_iff _).mp hx).eq_or_lt with e|e
  · rw [shift_wall _ _ _ _ e.symm]
    exact Matrix.isSymm_zero
  have hj : IsMetricAt (sample ν g θ x) x := hg.stamp_metric hv e (θ - x 0 • ν)
  have hV := nice_sample_vec hv hy hx θ
  rw [shift_sample, shift_phys hj.nice (rate_mul _ e) e.ne']
  exact ((WAction.SymAt.of_metric hj).wLie _ hV (nice_rate hV e)).isSymm

open Bounce in
theorem ReadyG.readyF_shift (hg : ReadyG s σ g) (hv : Price 0 ν)
    (hy : P.Gauge k p Y) : ReadyF (shift ν g Y) where
  symm θ _ hx := hg.symm_shift hv hy.bulk.smoothT hx θ
  deck := tick_iff.mpr (fun θ _ hx =>
    tick.shift_match hv Phase.deck hg.smoothTube hy.bulk.smoothT
      (tick_iff.mp (Trim.shell_full ▸ hg.deck)) (tick_vec_iff.mp hy.deck) hx θ)
  invt := flip_iff.mpr (fun θ _ hx =>
    flipSpace.shift_match hv 0 hg.smoothTube hy.bulk.smoothT
      (flip_iff.mp (Trim.shell_full ▸ hg.invt)) (flip_vec_iff.mp hy.invt) hx θ)

omit [ZoomTheory] [Collar.Theory] in
theorem Vac.vac_stamp (h : Vac σ g) (hx : 0 < kZ x) (θ) :
    WAction.S kZ (vol (Lab.stamp σ.ν g θ)) (Lab.stamp σ.ν g θ) x = 0 := by
  have e : Lab.stamp σ.ν (Lab.res σ.ν g) θ x = 0 := h.res _ _ (inside hx)
  rw [Lab.res, stamp_stamped, FG.res, FG.stripM_of_ne hx.ne'] at e
  exact (smul_eq_zero.mp e).resolve_left (inv_ne_zero (pow_ne_zero _ hx.ne'))

omit [Loom] [Collar.Theory] in
theorem lieDen_eq_zero (V) {j : FG.Disk K K} (h : j =ᶠ[hood x] (fun _ => 0)) :
    lieDen V j x = 0 := by
  rw [lieDen, hood_self h, ← dm_congr (niceM.const _) h.symm, dm_const]
  ext; simp [EE.lieDen]

-- Calculus fact (for the standard real volume here) supplied as a
-- hypothesis so the proof doesn't otherwise depend on an EE calculus
-- assembly.

def VolumeFact : Prop :=
  ∀ {x} {j : FG.Disk K K}, IsMetricAt j x → IsVolumeAt j (vol j) x

theorem ReadyG.linRes_shift_pos [WAction.Theory]
    (hg : ReadyG s σ g) (hv : Price 0 σ.ν) (hy : SmoothT Y kTube)
    (h : Vac σ g) (volume : VolumeFact) (hx : 0 < kZ x) (θ) :
    linRes σ.ν g (shift σ.ν g Y) θ x = 0 := by
  let t := θ - x 0 • σ.ν
  let j := Lab.stamp σ.ν g t
  let V := Lab.stamp σ.ν Y t
  have hj := hg.stamp_metric hv hx t
  have hk : niceV V x := nice_sample_vec hv hy (inside hx) θ
  have ha := nice_rate hk hx
  have hz : ∀ᶠ y in hood x, 0 < kZ y := (Collar.nice_z x).eventually_pos hx
  let M := (WAction.Theory.interior (Fintype.card_fin 4) (Collar.nice_z x) hj hx.ne').motion
    (volume hj) hk ha (hz.mono fun _ e => rate_mul V e)
  have e : WAction.wLie .ric V (rate V) j =ᶠ[hood x] Lab.stamp σ.ν (shift σ.ν g Y) t := by
    refine hz.mono fun y hy => ?_
    rw [stamp_apply, shift_sample, sample, sample, add_sub_cancel_right]
    exact (shift_phys (hg.stamp_metric hv hy t).nice (rate_mul V hy) hy.ne').symm
  change FG.dres (vol j) j (Lab.stamp σ.ν _ t) x = _
  rw [FG.dres, FG.stripM_of_ne hx.ne']
  apply smul_eq_zero.mpr
  right
  refine ((WAction.dS_slot _ _ _ x).congr (WAction.nice_wLie _ hk ha hj.nice) e).symm.trans ?_
  refine (M.lie_T .den).symm.trans ?_
  have e0 := hz.mono fun _ hy => h.vac_stamp hy t
  exact sub_eq_zero.mpr ((lieDen_eq_zero V e0).trans
    (show 0 = (2 * rate V x) • WAction.S kZ (vol j) j x from by
      rw [show WAction.S kZ (vol j) j x = 0 from h.vac_stamp hx t, smul_zero]))

variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
variable [LinearTheory] [DetuneTheory] [WAction.Theory]

/-- Shift under a gauge generator at a solution. -/
theorem Plan.Gauge.tangent (hy : P.Gauge k p Y)
    (hg : P.Metric k σ 0 g) (hr : P.Run k σ) (h : Vac σ g) (volume : VolumeFact) :
    let v := Lab.shift σ.ν g Y
    P.Variation k σ (p - 2*k) v ∧ Jacobi σ g v ∧ dDrive σ v = 0 ∧ dmom σ g v = 0 := by
  have hp := hr.valid
  have hv : Price 0 σ.ν := hr.high.price.2.2
  obtain ⟨bulk,price⟩ := hy.shift hp hv (hg.whole hr)
    (by simpa only [min_self] using hg.whole_price hr)
  have hh := hy.halt.shift hp hv hy.bulk.smoothT g
  have clean := hh.clean hp bulk.smoothT hg.ready.smoothTube hv
  have ready := hh.ready hp bulk.smoothT hg.ready.pos (hg.ready.readyF_shift hv hy)
  refine ⟨⟨ready,bulk,price⟩, ⟨clean,fun θ x hx => ?_⟩,
    hh.drive hp bulk.smoothT σ, hh.mom hp bulk.smoothT σ g⟩
  have smooth := (DetuneTheory.output_linRes hg.ready.toFitG ready.toFitH
    h.clean clean).toSmoothT
  exact FG.side_eqM
    (niceM_zoom.mpr (hol_of_smoothT smooth θ (Trim.shell_full.symm ▸ hx)))
    (niceM.const 0) ((kTube_iff _).mp hx)
    (FG.side_pos.mono fun _ hy' =>
      hg.ready.linRes_shift_pos hv hy.bulk.smoothT h volume hy' θ)

end

open ZoomCalc Wave Wave.Lab
open scoped Matrix

/-! ## A reduction of the gauge conclusion to one step

Eventually, this will be how we prove that fields in the Jacobi kernel are
pure gauge: at each step improve an approximation by constructing a new
gauge generator. Here we do the iteration, including passage to the limit.
The gain is taken simply to be 1 (the step we use can afford much more).
-/

section

variable {A : Type} [AddCommGroup A] [Prices A]

/-- Choice of a limit when it exists. -/
def dock (y : ℕ → A) : A := Classical.epsilon (Convs y)

theorem dock_steps [PriceGroup A] [PriceComplete A] {v : ℕ → ℝ} (h : Monotone v)
    (u : ∀ p, ∃ n, p ≤ v n) {y : ℕ → A} (e : ∀ n, Price (v n) (y (n+1) - y n)) (n) :
    Price (v n) (dock y - y n) := by
  have d (i j) (hij : i ≤ j) : Price (v i) (y j - y i) := by
    induction j, hij using Nat.le_induction with
    | base => rw [sub_self]; exact Price.zero
    | succ j hj ih => exact ((e j).mono (h hj)).sub_trans ih
  have hc : PriceCauchy y := fun p =>
    let ⟨i, hi⟩ := u p
    ⟨i, fun _ ha _ hb => ((d _ _ ha).sub_trans (d _ _ hb).sub_symm).mono hi⟩
  have hm : Convs y (dock y) := Classical.epsilon_spec hc.complete
  exact hm.sub_price (Filter.eventually_atTop.mpr ⟨n, d n⟩)

end

variable [Request] [Design] [Block] [Loom] {P : Plan} {k p q : ℝ}

omit [Loom] in
theorem mirDisk_price : Price 0 mirDisk := by
  intro i j
  rw [mirDisk, Matrix.diagonal_apply]
  split
  · cases i using Fin.cases
    · exact Price.one
    · rw [Fin.cons_succ]
      exact Price.one.neg
  · exact Price.zero

namespace Plan

theorem Gauge.complete [PhasePaletteTheory] (hp : P.Valid k)
    {v : ℕ → ℝ} (h : Monotone v) (u : ∀ p, ∃ n, p ≤ v n)
    {y : ℕ → TField (KV 4)} (hy : ∀ n, P.Gauge k p (y n)) (e : ∀ n, PriceT (v n) (y (n+1) - y n)) :
    ∃ Y, P.Gauge k p Y ∧ ∀ n, PriceT (v n) (Y - y n) := by
  let Y := fun θ x => dock (fun n => y n θ x)
  have d (θ x) (hx : x ∈ kThick (2*k) kTube) (n) : Price (v n) (Y θ x - y n θ x) :=
    dock_steps h u (fun m => ((hy (m+1)).bulk.sub (hy m).bulk).price_thick
      hp (e m) θ x hx) n
  have c (n) : PriceT (v n) (Y - y n) := fun θ x hx => d θ x (subset_kThick hx) n
  refine ⟨Y, ⟨?_,?_,?_,?_,?_⟩, c⟩
  · exact Bulk.limit hp fun w =>
      let ⟨n,hn⟩ := u w
      ⟨_, (hy n).bulk, fun θ x hx => (d θ x hx n).sub_symm.mono hn⟩
  · obtain ⟨n,hn⟩ := u p
    simpa only [sub_add_cancel] using ((c n).mono hn).add (hy n).price
  · intro θ x hx hc
    refine eq_of_price fun w => ?_
    obtain ⟨n,hn⟩ := u w
    rw [← (hy n).collar θ x hx hc]
    exact (c n θ x hx).mono hn
  · intro θ t a hx
    refine eq_of_price fun w => ?_
    obtain ⟨n,hn⟩ := u w
    have hx' := Bounce.tick.pos_tube hx
    rw [Bounce.tick_pos] at hx'
    have cc := d (θ + Phase.deck) _ (subset_kThick hx') n
    rw [(hy n).deck _ _ _ hx] at cc
    exact (cc.sub_trans (c n θ _ hx).sub_symm).mono hn
  · intro θ t a hx
    refine eq_of_price fun w => ?_
    obtain ⟨n,hn⟩ := u w
    have cc := d θ _ (subset_kThick (Bounce.neg_tube hx)) n
    rw [(hy n).invt _ _ _ hx] at cc
    have ee := mirDisk_price.mulVec (d θ _ (subset_kThick hx) n)
    rw [zero_add, Matrix.mulVec_sub] at ee
    exact (cc.sub_trans ee.sub_symm).mono hn

/-- A field in the linearized fill kernel. -/
structure Ghost (P : Plan) (k : ℝ) (σ : Speed) (g : LabTen) (p : ℝ)
    (h : LabTen) : Prop where
  var : P.Variation k σ p h
  jac : Jacobi σ g h
  zero : dmom σ g h = 0

variable {σ : Speed} {g h j : LabTen} {w : ℝ}
variable [PhasePaletteTheory] [LinearTheory]

theorem Ghost.sub_reprice (a : P.Ghost k σ g p h) (b : P.Ghost k σ g q j)
    (hg : ReadyG P.s σ g) (hw : PriceT w (h - j)) :
    P.Ghost k σ g w (h - j) where
  var := ⟨a.var.ready.sub b.var.ready, a.var.bulk.sub b.var.bulk, hw⟩
  jac := {
    clean := a.jac.clean.sub b.jac.clean a.var.ready.toFitH b.var.ready.toFitH
    linRes := by
      intro θ x hx
      have l := linRes_linear hg.toFitG θ (Trim.shell_full.symm ▸ hx)
      exact (l.sub a.var.ready.toSmoothT b.var.ready.toSmoothT).trans (sub_eq_zero.mpr
        ((a.jac.linRes θ x hx).trans (b.jac.linRes θ x hx).symm))
  }
  zero := ((dmom_linear σ g).sub
    a.var.ready.toFitH.wall_smooth b.var.ready.toFitH.wall_smooth).trans
      (sub_eq_zero.mpr (a.zero.trans b.zero.symm))

omit [Request] [Design] [Block] [Loom] [PhasePaletteTheory] [LinearTheory] in
private theorem procession {A : Type*} (F : ℕ → A → Prop) (R : ℕ → A → A → Prop)
    (e : ∃ x, F 0 x) (step : ∀ n x, F n x → ∃ y, F (n+1) y ∧ R n y x) :
    ∃ f : ℕ → A, (∀ n, F n (f n)) ∧ ∀ n, R n (f (n+1)) (f n) := by
  have w (n) (x : {a // F n a}) : ∃ y : {a // F (n+1) a}, R n y x :=
    let ⟨_,ha,h⟩ := step n x x.2
    ⟨⟨_,ha⟩, h⟩
  choose s hs using w
  obtain ⟨x,hx⟩ := e
  let f : (n : ℕ) → {a // F n a} := Nat.rec ⟨x,hx⟩ s
  exact ⟨fun n => (f n).val, fun n => (f n).property, fun n => hs n (f n)⟩

variable [Cal.ZoomTheory] [Collar.Theory] [PaletteTheory] [ArcTheory] [KmanTheory]
variable [DetuneTheory] [WAction.Theory]

/-- A single gauge correction on the kernel with strictly improving error
suffices to solve gauge exactly. -/
theorem Ghost.pure_gauge (a : P.Ghost k σ g p h) (hg : P.Metric k σ 0 g)
    (hr : P.Run k σ) (h0 : Vac σ g) (volume : VolumeFact) {loss : ℝ}
    (step : ∀ r j, P.Ghost k σ g r j →
      ∃ Y, P.Gauge k (r - loss) Y ∧ PriceT (r + 1) (j - shift σ.ν g Y)) :
    dDrive σ h = 0 ∧ ∃ Y, P.Gauge k (p - loss) Y ∧ SameT (shift σ.ν g Y) h := by
  let r := fun n : ℕ => p + n
  let v := fun n => r n - loss
  let S := shift σ.ν g
  let F := fun n Y => P.Gauge k (p-loss) Y ∧ PriceT (r n) (h - S Y)
  have hp := hr.valid
  have hv : Price 0 σ.ν := hr.high.price.2.2
  have u (b) : ∃ n, b ≤ v n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (b + loss - p)
    exact ⟨n, by dsimp [v,r]; linarith only [hn]⟩
  have vz (n) : p-loss ≤ v n := by dsimp [v,r]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have gh {q Y} (hY : P.Gauge k q Y) : P.Ghost k σ g (q - 2*k) (S Y) :=
    let ⟨m,e,_,z⟩ := hY.tangent hg hr h0 volume
    ⟨m,e,z⟩
  have start : F 0 0 := by
    refine ⟨.zero, ?_⟩
    have e : SameT (S 0) 0 := by
      simpa only [sub_self] using shift_sub hv g SmoothT.zero SmoothT.zero
    simpa only [r, Nat.cast_zero, add_zero] using a.var.price.sub (PriceT.zero.congr e.symm)
  have cont (n Y) (hy : F n Y) : ∃ Z, F (n+1) Z ∧ PriceT (v n) (Z-Y) := by
    obtain ⟨m,e⟩ := hy
    obtain ⟨U,hu,c⟩ := step _ _ (a.sub_reprice (gh m) hg.ready e)
    have hm := m.add (hu.mono (vz n))
    refine ⟨_, ⟨hm, ?_⟩, by rw [add_sub_cancel_left]; exact hu.price⟩
    have d : SameT (S U) (S (Y + U) - S Y) := by
      simpa only [add_sub_cancel_left] using
        shift_sub hv g hm.bulk.smoothT m.bulk.smoothT
    rw [show r (n+1) = r n + 1 by simp only [r, Nat.cast_add, Nat.cast_one, add_assoc]]
    simpa only [sub_sub_sub_cancel_right] using c.congr ((SameT.refl _).sub d)
  obtain ⟨y,hy,dy⟩ := procession F (fun n Z Y => PriceT (v n) (Z-Y)) ⟨_, start⟩ cont
  have mv : Monotone v := by
    intro i j hij
    dsimp [v,r]
    gcongr
  obtain ⟨Y,hY,d⟩ := Gauge.complete hp mv u (fun n => (hy n).1) dy
  have E : SameT (S Y) h := by
    refine PriceT.same fun q => ?_
    obtain ⟨n,hn⟩ := u (max (q + 2*k) (q - loss))
    obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
    obtain ⟨m,e⟩ := hy n
    have t : P.Gauge k (v n) (Y-y n) := {hY.sub m with price := d n}
    have c := (gh t).var.price.congr (shift_sub hv g hY.bulk.smoothT m.bulk.smoothT)
    exact (c.mono (by linarith only [hn])).sub_trans
      (e.sub_symm.mono (by dsimp [v] at hn'; linarith only [hn']))
  have hh : Halt P.s h :=
    fun θ x hx hc => (E θ x hx).symm.trans (hY.halt.shift hp hv hY.bulk.smoothT g θ x hx hc)
  exact ⟨hh.drive hp a.var.bulk.smoothT σ, Y, hY, E⟩

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
