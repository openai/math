module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneSync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CanvasDeliver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.CabinTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph.Dispatch

/-!
# Compatibility estimates

## Bulk sorting charge

Checking the divergence condition on re-shelving a residual.

This is the bulk part of `ReliablePost`, ADS qpre. The filter commutes
with every stamped partial, even on closed boundaries: our shell
identity extends through first (width uniqueness), then we differentiate
under the temporal filter after a translation.

Thus all the commutator error is in the `toll`: the order-zero
coefficient of compact divergence, divided by the radial fee.
As a combination of ρ-scaled derivatives and other slow factors, this
is slow and has good price. On disjoint (or low) inputs we can use
slowness to kill the projection exactly. For touching packets, we
don't need a price gain from changing the weight: it's the small
oscillation of the toll within the filter width that gives us the gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd

open Filter
section

variable [Request] [Design] [Block] [Loom]

/-! ### Filtering commutes with stamped partials -/

abbrev field := shell gate 1

omit [Loom] in
lemma pad_gate : 0 < gate ∧ gate < 1 := by constructor <;> zprice +sign []

section
variable {A B : Type} [Reps A B] [Arcs A] {ν : Phase}

lemma stamp_regular {p} {V} {f : TField A}
    (h : RegularZ p (Function.uncurry f) (Set.univ ×ˢ V)) (hv : Price 0 ν) (θ) :
    RegularZ p (stamp ν f θ) V := by
  let φ (x : KV 4) := (θ + x 0 • ν, x)
  have move {x y} (e : y ∈ kBall p x) : φ y ∈ kBall p (φ x) := by
    refine mem_kBall_prod.mpr ⟨?_, e⟩
    change High p ((θ + y 0 • ν) - (θ + x 0 • ν))
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    simpa only [add_zero, Pi.sub_apply] using (High.apply e 0).smul_price hv
  constructor
  · refine h.lifts.comp (f := φ)
      (.pair (.add (.const θ) (.smul (.apply .id 0) (.const ν))) .id) ?_
    rintro _ ⟨x, hx, e⟩; exact ⟨φ x, ⟨trivial, hx⟩, move e⟩
  · intro x hx y ha hm
    refine h.hol (φ x) ⟨trivial, hx⟩ (g := fun t => φ (y t))
      ⟨?_, ha⟩ (fun _ ht => move (hm ht))
    exact fun i => .add (.const _) (.smul (ha.apply 0) (.const _))

lemma stamp_hol {f : TField A} (hf : SmoothT f field)
    (hv : Price 0 ν) (θ) {x} (hx : x ∈ field) : HolAt (stamp ν f θ) x :=
  let ⟨_, h⟩ := hf.smooth
  ⟨_, (stamp_regular h hv θ).hol x hx⟩

end

section
omit [Loom]
variable {A B : Type} [Arcs A]

def run (f : KV 4 → A) (x : KV 4) (t : K) : A := f (x + ktx t 0)

variable [Reps A B] {p : ℝ} {x : KV 4} {f g : KV 4 → A}

lemma run_lifts (hf : RegularZ p f field)
    (hx : x ∈ kThick p field) : Lifts (run f x) :=
  hf.lifts.comp
    (.add (.const x) (.post (.pair .id (.const _)) (lifts_ktx _)))
    (fun u _ => thick_move u hx)

lemma run_hol (hf : RegularZ p f field)
    (hx : x ∈ field) (t) : Hol (fun y => run f y t) (kBall p x) :=
  (hf.hol _ (shell_move t hx)).comp (.add .id (.const _)) (fun _ => ball_add _)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  [AddCommGroup B] [Module ℝ B] [RepsCart A B]
  [IntegrationTheory] [TimeTheory]

lemma hol_filter (hf : RegularZ p f field) (hx : x ∈ field) (a : Comb) (t) :
    Hol (fun y => a.run (run f y) t) (kBall p x) :=
  fun {_} ha hm => a.arc (fun _ hu => run_lifts hf ⟨x, hx, hm hu⟩)
    (fun u => run_hol hf hx u ha hm) t

variable [ArcTheory] [KShellTheory]

lemma shift_deriv (hf : RegularZ p f field) (hg : RegularZ p g field)
    (w : ShellWidth p gate 1) (a : Comb)
    (e : ∀ y ∈ field, run g y = a.run (run f y))
    (hx : x ∈ field) (i : Fin 4) :
    run (kDderiv i g) x = a.run (run (kDderiv i f) x) := by
  let v : KV 4 := Pi.single i 1
  have pv : Price 0 v := by
    intro j; unfold v; rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  let path (z : K) := x + z • v
  have near {z} (h : z ∈ kBall p 0) : path z ∈ kBall p x := by
    change High _ (z - 0) at h
    change High _ (x + z • v - x)
    rw [add_sub_cancel_left]
    simpa using h.smul_price pv
  have d (h : KV 4 → A) u :
      run (kDderiv i h) x u = difZ (fun z => run h (path z) u) 0 1 := by
    unfold run path
    simp_rw [add_right_comm x _ (ktx u 0), difZ_line]; rfl
  rw [funext (d f)]
  funext t
  rw [d]
  have thick := w.eqOn (fun _ hy => hol_filter hf hy a t) (fun _ hy => run_hol hg hy t)
    (fun _ hy => congrFun (e _ hy).symm t)
  refine ((a.param (fun z h => run_lifts hf ⟨x, hx, near h⟩)
    (fun u => (run_hol hf hx u).comp (.add (.const _) (.smul .id (.const _))) (fun _ => near))
    1 t).congr ?_).difZ
  exact (eventually_high_nhdsZ p).mono fun _ h => thick ⟨x, hx, near h⟩
end

section
variable {ν : Phase} {f g : Burden} {a : Comb}

lemma project_line (e : SameB ftn g (a.project ν f)) (θ) {y} (hy : Pad y) :
    line ν g.1 θ y = a.run (line ν f.1 θ y) := by
  rw [← a.bulk_line]; exact funext fun t => e.1 _ _ (hy.mem t)

lemma line_run (h : LabTen) (θ) (x : KV 4) :
    run (stamp ν h θ) x = fun t => line ν h θ (ksp x) (t+x 0) := by
  funext t
  unfold run line
  rw [add_comm t (x 0), ← ktx_add_time, ktx_ksp]

lemma project_run (e : SameB ftn g (a.project ν f)) (θ)
    {x} (hx : x ∈ field) :
    run (stamp ν g.1 θ) x = a.run (run (stamp ν f.1 θ) x) := by
  change Pad (ksp x) at hx
  rw [line_run, line_run, a.shift, project_line e _ hx]

lemma project_D [ArcTheory] [KShellTheory] [IntegrationTheory] [TimeTheory]
    (e : SameB ftn g (a.project ν f))
    (hf : NeatB ftn f) (hg : NeatB ftn g) (hv : Price 0 ν)
    (θ) {y} (hy : Pad y) (i) :
    line ν (D ν i g.1) θ y = a.run (line ν (D ν i f.1) θ y) := by
  obtain ⟨_, w, h, k⟩ := ((eventually_shellWidth pad_gate.1.le pad_gate.2).and
    (hf.smooth.eventually_regular.and hg.smooth.eventually_regular)).exists
  have d := shift_deriv (stamp_regular h hv θ) (stamp_regular k hv θ) w a
    (fun _ => project_run e θ) (hy.mem 0) i
  simpa only [← stamp_D, line_run, ksp_ktx, ktx_zero, add_zero] using d

end

/-! ### Slowness and oscillation -/

variable {R : Radio} {T U : BandSpec} {f g : Burden} {y : KV 3} {v v' : ℝ}

structure Slow (p : ℝ) (a : K → K) : Prop where
  hol : TimeHol (s 410) a
  lifts : Lifts a
  price (t) : Price p (a t)

abbrev loss : ℝ := -(s 409 : ℝ)

namespace Slow
omit [Loom]
variable {a b : K → K}

lemma const {c : K} (hc : Price v c) : Slow v (fun _ => c) :=
  ⟨.const _, .const _, fun _ => hc⟩

lemma mono (ha : Slow v a) (e : v' ≤ v) : Slow v' a :=
  ⟨ha.hol, ha.lifts, fun t => (ha.price t).mono e⟩

lemma add (ha : Slow v a) (hb : Slow v b) : Slow v (fun t => a t + b t) :=
  ⟨ha.hol.add hb.hol, ha.lifts.add hb.lifts, fun t => (ha.price t).add (hb.price t)⟩

lemma sub (ha : Slow v a) (hb : Slow v b) : Slow v (fun t => a t - b t) :=
  ⟨ha.hol.sub hb.hol, ha.lifts.sub hb.lifts, fun t => (ha.price t).sub (hb.price t)⟩

lemma mul (ha : Slow 0 a) (hb : Slow v b) : Slow v (fun t => a t * b t) :=
  ⟨ha.hol.mul hb.hol, ha.lifts.mul hb.lifts, fun t => by simpa using (ha.price t).mul (hb.price t)⟩

lemma sum {ι : Type} [Fintype ι] {a : ι → K → K} (h : ∀ i, Slow v (a i)) :
    Slow v (fun t => ∑ i, a i t) := by
  constructor
  · exact .sum fun i _ => (h i).hol
  · exact LiftsOn.sum fun i _ => (h i).lifts
  · exact fun t => .sum fun i _ => (h i).price t

lemma osc [ArcTheory] (ha : Slow loss a) (hu : U.OK) {t u} (d : |u-t| ≤ mon U.l) :
    Price (s 451) (a t - a u) := by
  have d : Price U.l (t-u) := (Price.mon _).of_abs_le
    (by rw [abs_sub_comm]; exact d.trans (le_abs_self _))
  have near : t ∈ disc (s 410) u := d.high (by zprice [hu.high, hu.narrow])
  refine ((ha.hol u).price_sub_disc (fun _ _ => ha.price _) near mem_kBall d).mono ?_
  unfold loss; zprice [hu.high, hu.narrow]

end Slow

lemma field_set [HearTheory] : field = Hear.fieldSet ftn := Hear.fieldSet_ftn.symm

lemma field_thru [HearTheory] (E : Range) : field ⊆ E.thru ftn := by
  rw [field_set]; exact E.field_subset _

abbrev Idx := Fin 4
abbrev cell (i j : Idx) := Matrix.entryLinearMap K K i j

lemma slow_line [Tidy] [Solo] [Kiosk.Feedback] [BoxTheory]
    [ParcelTheory] [HearTheory] [Portal] [PayloadTheory]
    (hr : R.OK) {f : LabTen} (hf : R.range.Full 13 v f)
    (θ) (hy : Pad y) (i j : Idx) : Slow v (fun t => line R.σ.ν f θ y t i j) := by
  have h := hf.linseed hr.tested.valid hr.ceiling hr.tested.stage
  have k : TimeHol (c 160) (line R.σ.ν f θ y) :=
    fun t => h.time θ t y (gate_sub_sea (hy.mem t))
  refine ⟨(k.mono (by zprice [])).linear (cell i j), ?_, ?_⟩
  · simp only [line, stamp_apply, ktx_zero]
    exact ((hf.lifts hr.tested.valid mass).comp
      (.pair (.add (.const θ) (.smul .id (.const R.σ.ν))) (.post (.pair .id (.const y)) (lifts_ktx _)))
      (fun t _ => ⟨trivial, field_thru _ (hy.mem t)⟩)).entry i j
  · intro t
    exact (hf.price _ (ktx t y) (field_set ▸ hy.mem t)).entry i j

/-! ### Toll

`toll` is the coefficient in the order zero part of the divergence,
after paying the fee. We scale the Christoffel by radius.
-/

open Ext

section
omit [Loom]

lemma rho_static (y t) : rhoDisk (ktx t y) = rhoDisk (ktx 0 y) := by
  have e (u) : space (ktx u y) = y := ksp_ktx ..
  simp only [rhoDisk, e]

lemma depths (y t) :
    kZ (ktx t y) = kZ (ktx 0 y) := by
  have e (u) : space (ktx u y) = y := ksp_ktx ..
  simp only [kZ, e]

lemma fee_line (U : BandSpec) (y t) :
    U.fee (ktx t y) = U.fee (ktx 0 y) := by
  unfold BandSpec.fee BandSpec.sx; rw [rho_static, depths]

lemma christ_scale (A : KMat 4 4) (H : Idx → KMat 4 4) (ρ : K) (i j k) :
    EE.christ A (fun l => ρ • H l) i j k = ρ * EE.christ A H i j k := by
  simp only [EE.christ, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm ρ, Finset.mul_sum _ _ ρ]
  congr 1; apply Finset.sum_congr rfl; intros; ring

lemma dz_fixture [ArcTheory] [KmanTheory] (i : Idx) :
    Echo.Fixture (fun x => WAction.dz K kZ x i) :=
  Echo.Fixture.depth.D i

lemma dz_static [ArcTheory] [KmanTheory] (y t) :
    WAction.dz K kZ (ktx t y) = WAction.dz K kZ (ktx 0 y) :=
  funext fun i => (dz_fixture i).station ((ksp_ktx ..).trans (ksp_ktx ..).symm)

end

lemma dm_line [ArcTheory] {G : LabTen} {ν : Phase} (hg : SmoothT G field)
    (hv : Price 0 ν) (θ) (hy : Pad y) (t) :
    EE.Spot.dm (stamp ν G θ) (ktx t y) = fun i => line ν (D ν i G) θ y t := by
  funext i
  rw [line, stamp_D]
  ext j k
  exact (stamp_hol hg hv _ (hy.mem t)).difZ_linear (cell j k) _

variable [Tidy] [Solo]

def toll (R : Radio) (U : BandSpec) (θ : Phase) (y : KV 3) (i j k : Idx) (t : K) : K :=
  let x := ktx 0 y
  let G := line R.σ.ν R.g θ y t
  kZ x / rhoDisk x / U.fee x * EE.christ G⁻¹
    (fun l => rhoDisk x • line R.σ.ν (D R.σ.ν l R.g) θ y t) i j k +
    (U.fee x)⁻¹ * (G j k * (G⁻¹ *ᵥ WAction.dz K kZ x) i)

variable [ArcTheory] [KmanTheory] [HearTheory] [Kiosk.Feedback] [BoxTheory]

lemma toll_slow [ParcelTheory] [Portal] [PayloadTheory]
    (hr : R.OK) (hu : U.OK) (θ) (hy : Pad y) (i j k) :
    Slow loss (toll R U θ y i j k) := by
  let x := ktx 0 y
  obtain ⟨_, p, q⟩ := hu.weighing.fee (hy.mem 0)
  have inv (i j : Idx) : Slow 0 (fun t => (line R.σ.ν R.g θ y t)⁻¹ i j) :=
    slow_line hr hr.tested.inv θ hy i j
  have d (l i j : Idx) : Slow loss (fun t =>
      (rhoDisk x • line R.σ.ν (D R.σ.ν l R.g) θ y t) i j) := by
    have e := slow_line hr (hr.tested.rhoD l) θ hy i j
    simp only [line, stamp_apply] at e ⊢
    simpa only [show ∀ t, rhoDisk (ktx t y) = rhoDisk x from rho_static y] using e
  unfold toll EE.christ
  apply Slow.add
  · refine (Slow.const q).mul ((Slow.const ?_).mul (.sum fun l =>
      (inv i l).mul (((d _ _ _).add (d _ _ _)).sub (d _ _ _))))
    rw [EE.half, map_inv₀, map_ofNat]
    zprice []
  · have hx : x ∈ kTube := (show x ∈ Hear.fieldSet ftn from field_set ▸ hy.mem 0).2.2
    exact ((Slow.const p).mul ((slow_line hr hr.tested.full θ hy _ _).mul
      (.sum fun l => (inv i l).mul (.const ((dz_fixture l).tube_price x hx))))).mono
      (by unfold loss; zprice [])

lemma div_formula (hr : R.OK) (nf : NeatB ftn f)
    (U : BandSpec) (θ) (hy : Pad y) (t i) :
    (U.fee (ktx 0 y))⁻¹ * line R.σ.ν (divB R.σ.ν R.g f.1) θ y t i =
    kZ (ktx 0 y) / U.fee (ktx 0 y) * (∑ j, line R.σ.ν (D R.σ.ν j f.1) θ y t j i) +
    ∑ j, ∑ k, toll R U θ y i j k t * line R.σ.ν f.1 θ y t j k := by
  have hv : Price 0 R.σ.ν := hr.tested.stage.rate
  have hg : SmoothT R.g field := hr.tested.quiet.neat.smooth
  have hρ := (show ktx 0 y ∈ Hear.fieldSet ftn from field_set ▸ hy.mem 0).1.ne'
  rw [line, stamp_divB, WAction.divB, EE.Spot.divDen, EE.Spot.christ, dm_line hg hv θ hy,
    dm_line nf.smooth hv θ hy, dz_static, depths]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, EE.divDen, EE.pair,
    toll, line, christ_scale, div_eq_mul_inv]
  rw [mul_add, mul_add, mul_add, add_assoc]
  congr 1
  · ring
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _
  field_simp
end

/-! ### Estimating the commutator -/

section
variable [Zoom] (a : Comb)

lemma Comb.mul (c : K) (f : K → K) :
    a.run (fun u => c * f u) = fun u => c * a.run f u :=
  a.smul ..

lemma Comb.sum {ι : Type} [Fintype ι] (f : ι → K → K) :
    a.run (fun u => ∑ i, f i u) = fun u => ∑ i, a.run (f i) u := by
  simpa only [← Finset.sum_apply] using map_sum a.run f Finset.univ

lemma Comb.entry (f : K → KMat 4 4) (i j) :
    a.run (fun u => f u i j) = fun u => a.run f u i j :=
  a.map (Matrix.entryLinearMap K K i j) f

def gap (b f : K → K) (t : K) :=
  a.run (fun u => (b t - b u)*f u) t

lemma gap_eq (b f : K → K) (t) :
    gap a b f t = b t * a.run f t - a.run (fun u => b u * f u) t := by
  rw [gap, ← congrFun (a.mul ..) t, ← Pi.sub_apply, ← map_sub]
  simp only [sub_mul]; rfl

lemma gap_add (b f g : K → K) (t) :
    gap a b (f+g) t = gap a b f t + gap a b g t := by
  simp only [gap, Pi.add_apply, mul_add, a.add]

end

open Echo

variable [Request] [Design] [Block] [Loom] [Tidy]
variable {R : Radio} {X : Plan} {T U : BandSpec} {f g : Burden} {n : ℕ} {v v' : ℝ}

variable {y : KV 3}

section
omit [Loom] [Tidy]
variable {b F : K → K} (h : Slow loss b) (hu : U.OK) (lf : Lifts F)
include h hu lf

lemma gap_bound [ArcTheory] [GenericTheory] [IntegrationTheory] [TimeTheory]
    {w : K} (p : ∀ t, Price v (w * F t)) (t) :
    Price (v + s 451) (w * gap (slice U) b F t) := by
  rw [gap, ← congrFun ((slice U).mul ..) t]
  apply (slice_thin hu).price (.mul (.const _) (.mul (.sub (.const _) h.lifts) lf))
  intro u d
  rw [mul_left_comm, add_comm]
  exact (h.osc hu d).mul (p u)

lemma gap_slow [TimeTheory] (high : U.lower)
    (hf : TimeHol (base n) F) (e : base n < U.l) (t) :
    gap (slice U) b F t = 0 := by
  rw [gap, ← Comb.offset_zero (slice U)]
  exact congrFun (slice_slow hu high (.mul (.sub (.const _) h.lifts) lf)
    ((TimeHol.sub (.const _) (h.hol.mono (by zprice [base_min n]))).mul hf)
    (by simpa)) t

lemma gap_miss [TimeTheory] [TimeTestTheory]
    (ht : T.OK) (high : T.lower) (miss : ¬ Touch T U)
    (hf : TimeBand T.lower T.l T.h F) (t) :
    gap (slice U) b F t = 0 := by
  rw [gap, ← Comb.offset_zero (slice U)]
  have e : (s 410 : ℝ) < T.l := by zprice [ht.narrow, ht.high]
  refine congrFun (slice_miss ht high hu miss (.mul (.sub (.const _) h.lifts) lf) ?_) t
  rw [sub_zero, sub_zero]
  exact hf.slow_smul lf (.sub (.const _) h.hol) (.sub (.const _) h.lifts)
    (e.le.trans ht.span) (fun _ => e)

end

variable [ArcTheory] [TimeTheory] [IntegrationTheory] [Solo] [Kiosk.Feedback] [BoxTheory]

lemma gap_residual [TimeTestTheory] [GenericTheory] [ParcelTheory]
    {b : K → K} (h : Slow loss b) {l d}
    (hl : Hush R X n v' l) (hd : Hash R n v d)
    (hu : Shelf (n+1) U) (high : U.lower) (θ) (hy : Pad y) (i j t) :
    Price (v + s 451)
      (U.weight (ktx 0 y) * gap (slice U) b (fun u => line R.σ.ν (l+d).1 θ y u i j) t) := by
  let row (f : Burden) (u) := line R.σ.ν f.1 θ y u i j
  have lf (f : Burden) (nf : NeatB ftn f) : Lifts (row f) :=
    (line_lifts nf.smooth R.σ.ν θ hy).entry i j
  have quiet := gap_slow h hu.ok (lf l hl.neat) high ((hl.rates.bulk θ hy).linear (cell i j))
    ((base_step n).trans_le hu.low) t
  change Price _ (_ * gap _ _ (row l + row d) t)
  rw [gap_add, quiet, zero_add]
  induction hd with
  | zero =>
    have z : row 0 = 0 := rfl
    simp [z, gap, Comb.zero, Price.zero]
  | @add f g _ _ ih jh =>
    rw [show row (f+g) = row f + row g from rfl, gap_add, mul_add]
    exact ih.add jh
  | @packet T f c r hi =>
    by_cases meet : Touch T U
    · apply gap_bound h hu.ok (lf _ c.neat)
      have s := c.ok.weighing.relax hu.ok (hu.allows r meet).freq c.size
      exact fun u => (((size_iff R.σ.ν).mp s).1 θ hy u).entry i j
    · rw [gap_miss h hu.ok (lf _ c.neat) c.ok hi meet ((c.band θ hy).linear (cell i j)), mul_zero]
      exact .zero

variable [HearTheory] [KShellTheory] [KmanTheory]

lemma sort_div (hr : R.OK)
    (w : Warrant R f) (ng : NeatB ftn g) {a : Comb}
    (e : SameB ftn g (a.project R.σ.ν f)) (U : BandSpec)
    (θ) (hy : Pad y) (i t) :
    (U.fee (ktx 0 y))⁻¹ * line R.σ.ν (divB R.σ.ν R.g g.1) θ y t i =
    ∑ j, ∑ k, gap a (toll R U θ y i j k) (fun u => line R.σ.ν f.1 θ y u j k) t := by
  -- Filter the zero divergence
  have h := congrFun (congrArg a.run (funext fun t => div_formula hr w.neat U θ hy t i)) t
  have z (t) : line R.σ.ν (divB R.σ.ν R.g f.1) θ y t i = 0 :=
    congrFun (w.aligned.div _ _ (hy.mem t)) i
  simp only [z, mul_zero, a.zero, Pi.zero_apply, a.add, a.sum, a.mul, a.entry] at h
  rw [div_formula hr ng U _ hy]
  simp only [gap_eq, a.entry, project_line e _ hy, Finset.sum_sub_distrib,
    project_D e w.neat ng hr.tested.stage.rate θ hy]
  rw [eq_sub_iff_add_eq, add_right_comm, ← h, zero_add]

variable [TimeTestTheory] [GenericTheory] [ParcelTheory] [Portal] [PayloadTheory]

theorem sorted_bulk {l d}
    (hl : Hush R X n v' l) (hd : Hash R n v d) (w : Warrant R (l+d))
    (hu : Shelf (n+1) U) (high : U.lower) (ng : NeatB ftn g)
    (e : SameB ftn g ((slice U).project R.σ.ν (l+d)))
    (θ x) (hx : x ∈ field) :
    Price (v+s 451) ((U.weight x / U.fee x) • divB R.σ.ν R.g g.1 θ x) := by
  have hr := hl.setup.radio
  have p := weight_line U (ksp x) (x 0)
  have q := fee_line U (ksp x) (x 0)
  rw [ktx_ksp] at p q
  intro i
  have hx : Pad (ksp x) := hx
  rw [p, q, ← line_back R.σ.ν (divB R.σ.ν R.g g.1) θ x,
    div_eq_mul_inv, Pi.smul_apply, smul_eq_mul, mul_assoc,
    sort_div hr w ng e _ _ hx]
  simp only [Finset.mul_sum]
  exact Price.sum fun j _ => Price.sum fun k _ =>
    gap_residual (toll_slow hr hu.ok _ hx i j k) hl hd hu high _ hx _ _ _

end

/-!
## Sorting the screen charges

This finishes `ReliablePost`, ADS qpre. There are two charges (here
indexed by `Dial`, the choice of time or axis). Around the resting
station, charge passes exactly through filters. To take the charge of
a shelf, we are thus left with a difference charge at the shelf input
and another one before filtering; both are small in the right units.
-/

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd

inductive Dial | time | axis

namespace Dial
variable [Zoom]

def probe : Dial → KV 4 → KV 4
  | .time => fun _ => AxK.dt
  | .axis => AxK.axis

def slot : Dial → (K × K) →ₗ[K] K
  | .time => LinearMap.fst ..
  | .axis => LinearMap.snd ..

def charge : Dial → Pair → Pair → K → K
  | .time => timeCharge
  | .axis => axisCharge

variable (d : Dial)

lemma rest (q : Pilot) (F : Pair) :
    d.charge (restPair q) F =
      flux q.g F.1 d.probe - (fun t => difZ (fun u => d.slot (F.2 u).2) t 1) := by
  have z (a) : pair a 0 = 0 := (pair_comm ..).trans (pair_zero a)
  funext t
  cases d with
  | time =>
    have e : dTime (fun _ => stand) t = 0 := by simp only [dTime, difZ_const]; rfl
    simp only [charge, restPair, timeCharge, e, z, add_zero, pair_lev]
    simp only [stand, mul_one, mul_zero, add_zero]; rfl
  | axis =>
    have e : angular stand = 0 := by
      simp only [angular, stand, Pi.zero_apply, difZ_const]; rfl
    simp only [charge, restPair, axisCharge, e, z, add_zero]; rfl

lemma probe_static (n t) : d.probe (face t n) = d.probe (face 0 n) := by
  cases d <;> rfl

lemma probe_lifts : Lifts d.probe := by
  cases d
  · exact .const _
  · apply LiftsOn.pi; intro i; fin_cases i
    · exact .const 0
    · exact .neg (.apply .id 2)
    · exact .apply .id 1
    · exact .const 0

end Dial

section
variable [Zoom]

lemma face_lifts : Lifts (fun z : KS2 × K => face z.2 z.1) :=
  let v : Lifts (fun n : KS2 => n.1) := ⟨fun n => n.1, fun _ _ _ h => h.ksph_val⟩
  LiftsOn.post (.pair (.snd .id) (.smul (.const _) (.post (.fst .id) v))) (lifts_ktx _)

lemma normal_lifts : LiftsOn Kin.conormal cabin := by
  have k : LiftsOn ksp cabin := .pi (fun i => .apply .id i.succ)
  have r : LiftsOn AxK.srad cabin := .sqrt (.sum (fun i _ => (k.apply i).mul (k.apply i)))
  have s := r.inv (fun _ hx => ((by norm_num : (0:K)<3).trans_le hx.1).ne')
  have g := ((LiftsOn.const (0:K)).pair (s.smul k)).post (lifts_ktx _)
  exact g.neg

def facet (d : Dial) (q : Pilot) (F : Inn) (n : KS2) (t : K) :=
  let x := face t n
  Kin.conormal x ⬝ᵥ F x *ᵥ q.g x *ᵥ d.probe x

lemma facet_lifts (d : Dial) (q : Pilot) {F : Inn}
    (hq : LiftsOn q.g cabin) (hf : LiftsOn F cabin) :
    Lifts (Function.uncurry (facet d q F)) := by
  have h := hf.mulVec (hq.mulVec (d.probe_lifts.restrict cabin))
  have k := LiftsOn.sum (s := Finset.univ)
    (fun i _ => (normal_lifts.apply i).mul (h.apply i))
  exact k.comp face_lifts (fun _ _ => face_mem_cabin ..)

lemma stationary {q : Pilot} (hq : q.Shape)
    {t y} (hy : ktx t y ∈ cabin) (u) : q.g (ktx u y) = q.g (ktx t y) := by
  simpa only [AxK.shiftT, ksp_ktx, ktx_zero, add_sub_cancel] using
    (hq.toric (ktx t y) (.inl hy.1)).time (u-t)

lemma facet_row (d : Dial) {q : Pilot} (hq : q.Shape) (n : KS2) :
    ∃ L : KMat 4 4 →ₗ[K] K, ∀ F, facet d q F n = (fun t => L (F (face t n))) := by
  let x := face 0 n
  let L : KMat 4 4 →ₗ[K] K :=
    { toFun := fun M => Kin.conormal x ⬝ᵥ M *ᵥ q.g x *ᵥ d.probe x
      map_add' := by intros; rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by intros; rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }
  refine ⟨L, fun F => ?_⟩
  funext t
  have s : q.g (face t n) = q.g x := stationary hq (face_mem_cabin _ n) t
  simp only [facet]
  rw [s, d.probe_static]
  rfl

end

section
variable [Request] [Design] [Block]

/-- Filtered values in the cabin. We only need face values for the bulk. -/
structure Tuned (a : Comb) (F G : Pair) : Prop where
  face (n) : (fun t => G.1 (Kin.face t n)) = a.run (fun t => F.1 (Kin.face t n))
  screen : G.2 = a.dials F.2

variable {q : Pilot} {P : K} {w : ℝ} {a : Comb} {F G : Pair}

lemma Tuned.facet_eq (e : Tuned a F G) (d : Dial) (hq : q.Shape) (n) :
    facet d q G.1 n = a.run (facet d q F.1 n) := by
  obtain ⟨L, h⟩ := facet_row d hq n
  rw [h, h, a.map, ← e.face]

variable [ArcTheory] [IntegrationTheory] [TimeTheory]

lemma Tuned.energy (e : Tuned a F G) (d : Dial) (hf : Kiosk.Wide P w F) :
    (fun t => difZ (fun u => d.slot (G.2 u).2) t 1) =
      a.run (fun t => difZ (fun u => d.slot (F.2 u).2) t 1) := by
  let n : KS2 := KSph.toSph 0
  have h : TimeHol 0 (stepper F.2 n) := fun t => hf.screen.scan t n
  have h := (h.linear (LinearMap.snd ..)).linear d.slot
  have k : Lifts (fun u => d.slot (F.2 u).2) := (stepper_lifts hf.screen n).snd.linear d.slot
  funext t
  rw [e.screen, ← a.dif k h, a.map]
  rfl

variable [GenericTheory] [KBridgeTheory]

/-- Charge at the rest station passes through the filter exactly. -/
lemma Tuned.rest (e : Tuned a F G) (d : Dial) (hf : Kiosk.Wide P w F)
    (hq : q.Shape) (hr : Reliable q P (restPair q)) :
    d.charge (restPair q) G = a.run (d.charge (restPair q) F) := by
  rw [d.rest, d.rest, map_sub, e.energy d hf]
  congr 1
  change (fun t => 18 * ∫ᶻ n, facet d q G.1 n t ∂kArea2) =
    a.run (fun t => 18 * ∫ᶻ n, facet d q F.1 n t ∂kArea2)
  rw [a.mul, a.through]
  · simp only [e.facet_eq d hq]
  · exact (facet_lifts d q
      (hr.wide.bulk.reg.lifts.mono (subset_kThick ..))
      (hf.bulk.reg.lifts.mono (subset_kThick ..))).restrict _

end

section
variable [Request] [Design] [Block] [Loom] {Q : KMat 3 3}
  {ν : Phase} {f g : Burden} {y : KV 3}

/-- On a cabin spatial fiber, the fixed conversion from the lab's
burden line. -/
lemma cabin_line (tr : Transfer ftn Q) (ν : Phase) {t}
    (hy : ktx t y ∈ cabin) :
    ∃ z, Pad z ∧ ∃ L : KMat 4 4 →ₗ[K] KMat 4 4,
      ∀ f : Burden, NeatB ftn f → ∀ u,
        (innerB ftn Q f).1 (ktx u y) = L (line ν f.1 0 z (ftn*u)) := by
  let z := (ftn/2) • (Q *ᵥ y)
  have lab u : toLab ftn Q (ktx u y) = ktx (ftn*u) z := by
    rw [tr.toLab_eq, ksp_ktx, ktx_zero]
  have loc := (tr.lab_mem _).mpr hy
  rw [lab] at loc
  have shell u : ktx u z ∈ cabinShell ftn := by
    change krad (ksp _) ∈ Set.Icc gate _ at loc ⊢
    rwa [ksp_ktx] at loc ⊢
  let C := (cabinMat Q)⁻¹
  let L := (ftn^2/8 * kZ (ktx 0 z)^2) •
    (LinearMap.mulRight K Cᵀ).comp (LinearMap.mulLeft K C)
  change krad (ksp _) ∈ Set.Icc gate _ at loc
  rw [ksp_ktx] at loc
  refine ⟨z, ⟨loc.1, loc.2.trans room.le⟩, L, fun f hf u => ?_⟩
  simp only [innerB, innerF, lab, line, stamp_apply]
  rw [depths, hf.neutral (0+_) _ (shell _)]
  rfl

lemma Rates.scan (tr : Transfer ftn Q)
    (nf : NeatB ftn f) {p} (hf : Rates ν p f) (t) :
    Kiosk.Scan t (p-life) (innerB ftn Q f) := by
  refine ⟨?_, fun n => hf.knobs n t⟩
  intro y hy
  obtain ⟨z, hz, L, e⟩ := cabin_line tr ν hy
  rw [funext (e f nf)]
  exact (((hf.bulk 0 hz).rebase life).linear L) t

lemma tuned (tr : Transfer ftn Q) (nf : NeatB ftn f) (ng : NeatB ftn g) {a : Comb}
    (e : SameB ftn g (a.project ν f)) :
    Tuned (a.offset life) (innerB ftn Q f) (innerB ftn Q g) := by
  refine ⟨?_, e.2⟩
  intro n
  unfold Kin.face
  obtain ⟨z, hz, L, h⟩ := cabin_line tr ν (face_mem_cabin 0 n)
  rw [funext (h f nf), funext (h g ng), Comb.map, a.rebase, project_line e _ hz]

end

/-! ### Difference charges -/
open Echo

variable [Request] [Design] [Block] [Loom] [Tidy]
variable {R : Radio} {X : Plan} {T U : BandSpec} {f g : Burden} {n : ℕ} {v v' : ℝ}

abbrev Cabinet (R : Radio) (f : Burden) :=
  Kiosk.Wide Kiosk.cycle R.q.width (innerB ftn R.Q f)

variable [Solo]

def sway (R : Radio) (d : Dial) (f : Burden) : K → K :=
  d.charge R.station (innerB ftn R.Q f) - d.charge (restPair R.q) (innerB ftn R.Q f)

variable [Kiosk.Feedback] [BoxTheory]

lemma Courier.wide (hf : Courier R T v f) : Cabinet R f :=
  hf.handle.wideF hf.box

lemma sway_band (hf : Courier R T v f) (high : T.lower) (d) :
    TimeBand T.lower (T.l-life) (T.h-life) (sway R d f) := by
  have s := hf.radio.service hf.ok high
  have k := s.charge hf.box
  have h := s.charge_rest hf.box
  cases d
  · exact k.1.band.sub h.1.band
  · exact k.2.band.sub h.2.band

namespace Setup

variable (cfg : Setup R X)
include cfg

omit [Solo] [Kiosk.Feedback] [BoxTheory] in
lemma worthy : R.q.Worthy := cfg.radio.enabled.worthy

omit [Solo] [Kiosk.Feedback] [BoxTheory] in
lemma shape : R.q.Shape := cfg.worthy.toShape

lemma reliable : Reliable R.q Kiosk.cycle R.station :=
  cfg.tested.reliable

variable [BraceTheory]

omit [Solo] [Kiosk.Feedback] [BoxTheory] in
lemma brace : BraceOps R.q Kiosk.cycle :=
  BraceTheory.ops cfg.shape (div_pos K.pi_pos (mon_pos _))

omit [Solo] [Kiosk.Feedback] [BoxTheory] in
lemma rest : Reliable R.q Kiosk.cycle (restPair R.q) :=
  cfg.brace.rest

omit [Solo] [Kiosk.Feedback] [BoxTheory] [BraceTheory] in
lemma rest_scan (t p) : Kiosk.Scan t p (restPair R.q) := by
  refine ⟨fun y hy => ?_, fun n => .const (Knob.point n stand)⟩
  exact (Hol.const _).congr fun u _ => (stationary cfg.shape hy u).symm

lemma sway_lifts (hf : Cabinet R f) (d) : Lifts (sway R d f) := by
  have h := (cfg.brace.lin cfg.reliable hf).lifts_charge
  have k := (cfg.brace.lin cfg.rest hf).lifts_charge
  cases d
  · exact h.1.sub k.1
  · exact h.2.sub k.2

lemma sway_price (hf : Cabinet R f)
    (cf : Kiosk.Cost v (innerB ftn R.Q f)) (d t) :
    Price (v+s 451) (sway R d f t) := by
  have h := (cfg.brace.lin cfg.reliable hf).lip cfg.rest hf (by zprice [])
    (.of_cost cfg.tested.near t) (.of_cost cf t)
    (by rw [sub_self]; exact .of_cost .zero t)
  have e : v + s 451 ≤ v + lumen/4 - braceFee R.q := by
    unfold braceFee; zprice [cfg.worthy.width_hi]
  cases d
  · exact h.2.1.mono e
  · exact h.2.2.mono e

lemma sway_low [BridgeTheory] [HearTheory] [HearReelTheory]
    (hf : Hush R X n v f) (d) :
    TimeHol (base n-life) (sway R d f) := by
  intro t
  have scan := hf.rates.scan cfg.transfer hf.neat t
  have h := (cfg.brace.lin cfg.reliable hf.wide).scan_charge
    ((cfg.tested.clear t).scan.mono (by zprice [base_min n])) scan
  have k := (cfg.brace.lin cfg.rest hf.wide).scan_charge (cfg.rest_scan ..) scan
  cases d
  · exact h.1.sub k.1
  · exact h.2.sub k.2

variable [ArcTheory]

lemma sway_add (hf : Cabinet R f) (hg : Cabinet R g) (d) :
    sway R d (f+g) = sway R d f + sway R d g := by
  have h := charges cfg.reliable.wide.neat
  have k := charges cfg.rest.wide.neat
  rw [sway, sway, sway, innerB_add]
  cases d <;> simp only [Dial.charge]
  · rw [h.time_add hf.neat hg.neat, k.time_add hf.neat hg.neat, add_sub_add_comm]
  · rw [h.axis_add hf.neat hg.neat, k.axis_add hf.neat hg.neat, add_sub_add_comm]

lemma sway_zero (d) : sway R d 0 = 0 := by
  have z : Cabinet R 0 := by unfold Cabinet; rw [innerB_zero]; exact .zero
  simpa using (cfg.sway_add z z d).symm

variable [IntegrationTheory] [GenericTheory] [TimeTheory]

lemma sway_filter (hd : Hash R n v f)
    (hu : Shelf (n+1) U) (d t) :
    Price (v-U.r+s 451) (((slice U).offset life).run (sway R d f) t) := by
  induction hd with
  | zero => rw [cfg.sway_zero, map_zero]; exact .zero
  | add h k ih jh =>
    rw [cfg.sway_add h.wide k.wide, map_add]
    exact ih.add jh
  | @packet T f c r hi =>
    have lf := cfg.sway_lifts c.wide d
    by_cases meet : Touch T U
    · have fee := (cfg.radio.handling hu.ok).cabin
        (c.ok.weighing.relax hu.ok (hu.allows r meet).freq c.size)
      exact ((slice_thin hu.ok).offset _).price lf (fun u _ => cfg.sway_price c.wide fee d u)
    · rw [slice_miss c.ok hi hu.ok meet lf (sway_band c hi d)]
      exact .zero

variable [KBridgeTheory] [BridgeTheory] [HearTheory] [HearReelTheory]

theorem sorted_charge {l}
    (hl : Hush R X n v' l) (hd : Hash R n v f) (w : Warrant R (l+f))
    (hu : Shelf (n+1) U) (high : U.lower) (cg : Courier R U v g)
    (e : SameB ftn g ((slice U).project R.σ.ν (l+f)))
    (d : Dial) (t) :
    Price (v+s 451) (d.charge R.station (innerB ftn R.Q g) t / U.N) := by
  let a := (slice U).offset life
  have z : d.charge R.station (innerB ftn R.Q (l+f)) = 0 := by
    cases d
    · exact funext w.aligned.compat.time
    · exact funext w.aligned.compat.axis
  have wide : Cabinet R (l+f) := by
    unfold Cabinet; rw [innerB_add]; exact hl.wide.add hd.wide
  have err : d.charge R.station (innerB ftn R.Q g) =
      sway R d g - a.run (sway R d (l+f)) := by
    rw [sway, sway, z, map_sub, map_zero,
      ← (tuned cfg.transfer w.neat cg.neat e).rest d wide cfg.shape cfg.rest]
    abel
  have miss : a.run (sway R d l) = 0 :=
    slice_slow hu.ok high (cfg.sway_lifts hl.wide d) (cfg.sway_low hl d)
      (sub_lt_sub_right ((base_step n).trans_le hu.low) _)
  rw [err, cfg.sway_add hl.wide hd.wide, map_add, miss, zero_add, Pi.sub_apply]
  have p := (cfg.sway_price cg.wide (cg.handle.cabin cg.size) d t).sub
    (cfg.sway_filter hd hu d t)
  dsimp only [a, BandSpec.N]
  zprice [p]

end Setup

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [TimeTestTheory]
  [KBridgeTheory] [KmanTheory] [KShellTheory]
  [BraceTheory] [BridgeTheory] [HearTheory] [HearReelTheory]
  [ParcelTheory] [Portal] [PayloadTheory]

theorem reliable_post : ReliablePost R X :=
  fun hl hd w hu high cg e =>
    ⟨sorted_bulk hl hd w hu high cg.neat e,
      hl.setup.sorted_charge hl hd w hu high cg e .time,
      hl.setup.sorted_charge hl hd w hu high cg e .axis⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph
