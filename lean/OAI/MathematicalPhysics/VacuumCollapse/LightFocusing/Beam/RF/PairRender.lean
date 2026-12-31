module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.PairModel
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Forecast
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.Window
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairVenue
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.PairKiosk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairHoist
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairTarget

/-!
# Packed covariance calculation for the renderer

* The basis of smooth pairs for transport (`covBasisAPI`).
* The stress test on target pairs (`targetStressAPI`).
* Encoding and the short-line window hypothesis (`exists_played`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Stat.Freq (N)

variable {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]

open PairPacking SmoothBranching.Stat.Rf.Hoist

variable {X : Indices} [Freq]

local notation "P" => paint Y Rad.wide
local notation "Top" => FTop Y Rad.wide sharp
local notation "χ" => pcut Y
local notation "good" => Set.Icc (0:ℝ) 1

/-! ## Shared -/

namespace PairModel

variable {p : StageSetup Y I X} {q : Hy (Spectrum I)}
  (h : PairModel p q)
include h

theorem sum : TRapidSym 0 (qsum q) :=
  (TRapidSym.sum (s := Finset.univ) fun i _ => h.rapid i).congr
    (.of_forall (funext fun _ => Finset.sum_apply ..))

theorem intrinsic (t : Hy ℝ) (ht : Ev (t ∈ good)) :
    Intrinsic p.cell (qsum q t) :=
  ⟨h.sum.at_time t, (h.sync.and ht).mono fun ⟨s,t⟩ =>
    (s _ t).mono Rad.wide_lt_buffer.le⟩

theorem low : Ev (∀ i t z, eucl z.2 ≤ 3 → q i t z = 0) := by
  obtain ⟨a, b, ha, g⟩ := h.band
  filter_upwards [g, Freq.huge (3/a) (.const _)] with _ g hn
  exact fun i t z hz => not_ne_iff.mp fun e =>
    ((div_lt_iff₀' ha).mp hn).not_ge ((g i t z e).1.trans hz)

theorem sum_low (t : Hy ℝ) : Ev (∀ z, eucl z.2 ≤ 3 → qsum q t z = 0) :=
  h.low.mono fun g z hz => by
    rw [qsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => g i _ z hz

end PairModel

theorem Played.target_eq {p : StageSetup Y I X} {q q' : Hy (Spectrum I)}
    (e : Played p q q') (t : Hy ℝ) (ht : Ev (t ∈ good)) :
    Ev (target N (qsum q' t) = toPair (galCut N (packed p.cell (qsum q t)))) :=
  (e.eq.and ht).mono fun ⟨e,h⟩ => by rw [target_def, e _ h]; rfl

/-! ## Stress

We must evaluate the two-slot loads on the target pair,
a clipped packed quantization, and see the original slots
acting on the symbol times one copy of χ. Connect each
slot to a base slot and a mask (`Leg`). If their masks
multiply to χ, `sample` gives the principal approximation
for the crossed pair as seen through split windows; by
the diagonal estimate and Riemann sum comparison we can
thus evaluate the load. Apply to the combinations of one
weighted slot with one bare.
-/

namespace PairStress
open SmoothBranching.Stat.Rf.MeanCancel

local notation "ρ" => pad Y Rad.reach Rad.wide

/-- Actual input slot R, base slot A. On packed inputs the
actual one agrees to principal order with the base one applied
to the field with repacking mask p. -/
structure Leg (F : PBun Y I) (p : PM Y) (m : ℝ) (t : Hy ℝ)
    (R A : Slot I J) : Prop where
  mask : PMask Rad.wide p
  front : Top m (A.op t) (homCut (A.top t))
  parity : ∀ s x ξ, ξ ≠ 0 → A.top s (x,-ξ) = (A.top s (x,ξ)).map conj
  real : Ev (RealOp (R.op t))
  ink : InkOp P sharp m (R.op t)
  approx : InkOp P sharp (m-1) (R.op t ∘ₗ F.proj - A.op t ∘ₗ F.glue p χ)

variable {F : PBun Y I} {G : PBun Y J} {p : PM Y} {m : ℝ} {t : Hy ℝ} {R A : Slot I J}

omit [Freq] in
theorem weighted [FIO.API] (h : Layer Y m A.op A.top) : Leg F χ m t A A := by
  have g := (h.front t).mono_rad Rad.core_lt_wide.le
  exact ⟨pmask_pcut_wide Y, g, h.parity, .of_forall (h.real t), g.fio, by
    simp only [PBun.proj, sub_self]; exact FIO.zero⟩

abbrev unpack (G : PBun Y J) (A : Slot I J) : Slot I J :=
  ⟨fun t => G.unpack ∘ₗ A.op t, A.top⟩

variable [FIO.API] [DeliveryAPI]

omit [Freq] in
theorem bare (h : BlockedLayer F G m A.op A.top) : Leg F ρ m t (unpack G A) A := by
  have g := (h.front t).mono_rad Rad.core_lt_wide.le
  refine ⟨pmask_unpack Y, g, h.parity, .of_forall (G.real_unpack.comp (h.real t)),
    ((FIO.unpack G).comp g.fio).cong_order (zero_add _), ?_⟩
  refine (((h.comm_unpack t).sub_symm.comp (PairPacking.proj F)).cong_order (add_zero _)).congr_fits
    (fun _ => .of_forall (fun x hx => ?_))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, F.unpack_proj hx]
  rfl

variable [QTAPI]

omit [Freq] in
theorem Leg.reverse (h : Leg F p m t R A) :
    InkOp P sharp (m-1) (F.proj ∘ₗ adj (R.op t) - F.glue χ p ∘ₗ adj (A.op t)) :=
  (((Backs.exact h.ink.ord).comp (back F)).sub ((Backs.exact h.front.fio.ord).comp
    (back_glue F h.mask (pmask_pcut_wide Y)))).ink h.approx

variable {K : Type} [Fintype K] {r : PM Y} {n : ℝ} {S B : Slot I K}
  {q : Hy (MSym 3 I I)} {a b : V 3 → ℝ}

def double (N : ℝ) (F : PBun Y I) (q : MSym 3 I I) : FOp 3 I I :=
  galCut N (galCut N (packed F q))

theorem crossed (h : Intrinsic F q) (g : Leg F p m t R A) (k : Leg F r n t S B)
    (hz : Ev (∀ z, eucl z.2 ≤ 3 → q z = 0))
    (he : ∀ x, joined p x * joined r x = joined χ x)
    (hs : Split Y a b) :
    Shows Y a b (m+n) (R.op t ∘ₗ double N F q ∘ₗ adj (S.op t))
      (load (fun z => joined χ z.1 • q z) t A B) := by
  have l := (g.ink.comp (PairPacking.proj F)).cong_order (add_zero _)
  have d := ((FIO.glue F (pmask_pcut_wide Y) k.mask).comp k.front.adj_atlas.fio).cong_order (zero_add _)
  have e := shake h.rapid.ink l d g.approx k.reverse
  have x := rapid_packed F h.rapid
  have y := (((clip_err (clip x) (-1)).sub_trans (clip_err x _)).right k.ink.adj).left g.ink
  have f := ((h.sample g.mask k.mask (hs.sep g.mask k.mask)).right k.front.adj_atlas).left g.front
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, packed, LinearMap.comp_assoc, zero_add]
    at y e f
  refine (f.perturb ((y.cong_order ?_).sub_trans e)).congr_sym ?_
  · abel
  filter_upwards [hz] with _ hz
  funext z
  rcases le_total (eucl z.2) 3 with hz'|hz'
  · simp [load, hz z hz']
  have gz : 2 ≤ eucl z.2 := (by norm_num : (2:ℝ) ≤ 3).trans hz'
  have hn : z.2 ≠ 0 := by intro h; norm_num [h, eucl] at gz
  rw [load, homCut_eq gz, homCut_eq gz, he, swapSym, k.parity _ _ _ hn]
  rfl

variable {w : Hy (MSym 3 I I)}

theorem loading (h : Intrinsic F q) (g : Leg F p m t R A) (k : Leg F r n t S B)
    (hz : Ev (∀ z, eucl z.2 ≤ 3 → q z = 0))
    (he : ∀ x, joined p x * joined r x = joined χ x)
    (hw : Ev (target N w = toPair (galCut N (packed F q)))) :
    Loaded (m+n) w (R.inGal N t) (S.inGal N t)
      (load (fun z => joined χ z.1 • q z) t A B) := by
  have f a b := crossed (a := a) (b := b) h g k hz he
  have hr := (f _ _ (Split.zero _)).rapid
  have e := ev_toPair_right ((clip (rapid_packed F h.rapid)).ink.comp .cap).ord k.ink.ord k.real
  refine ⟨hr, fun s => ((Shows.diagonal f s).add (Fiber.approx hr s)).congr ?_⟩
  filter_upwards [hw, e] with _ hw e
  rw [map_sub, map_sub]
  simp only [CovCalc.raw, LinearMap.comp_apply, sub_add_sub_cancel]
  rw [toPair_comp, double, galCut, LinearMap.comp_assoc, toPair_comp, e,
    CovCalc.toPair_lp, hw, crossOp_eq, Slot.inGal, Slot.inGal, onFst_comp, onSnd_comp]
  rfl

theorem mixed {l : ℝ}
    (h : Intrinsic F q) (hz : Ev (∀ z, eucl z.2 ≤ 3 → q z = 0))
    (hw : Ev (target N w = toPair (galCut N (packed F q))))
    (g : BlockedLayer F G m A.op A.top) (k : Layer Y n B.op B.top) (e : m+n=l) :
    Both l w (fun z => joined χ z.1 • q z) t (unpack G A) A B := by
  subst l
  have he (x) : joined ρ x * joined χ x = joined χ x := by
    by_cases z : joined χ x = 0
    · rw [z, mul_zero]
    obtain ⟨_, hx⟩ := (pmask_pcut Y).joined_mem z
    rw [joined_pad_eq Rad.reach_lt_wide Rad.wide.lt_one.le
      (orbit_mono Rad.core_lt_reach.le hx), one_mul]
  exact ⟨loading h (bare g) (weighted k) hz he hw, add_comm n m ▸
    loading h (weighted k) (bare g) hz (fun x => (mul_comm ..).trans (he x)) hw⟩

end PairStress

omit [Freq] in
/-- Supply mean cancellation. -/
public theorem targetStressAPI (Y : Mfd 3) [Pack Y] [QTAPI] [FIO.API] [DeliveryAPI]
    [SmoothFastAPI] [PairBoundsAPI] :
    @TargetStressAPI (backend Y) (backendSpec Y) := by
  let := backend Y
  let := backendSpec Y
  constructor
  intro _ _ I _ X s _ q' hp t ht
  change SpecReady Y (@s) (@q') at hp
  cases hp with
  | intro p q _ hp h e =>
    have g := h.intrinsic t ht
    have z := h.sum_low t
    have w := e.target_eq t ht
    exact MeanCancel.cancel hp.sheet
      ⟨PairStress.mixed g z w hp.L hp.U₀.toLayer (add_zero _),
       PairStress.mixed g z w hp.L hp.U₁.toLayer (neg_add_cancel _),
       PairStress.mixed g z w hp.U₀ hp.U₀.toLayer (add_zero _)⟩ (h.mean t ht)

/-! ## Covariance transport

For frozen operators at first and second Taylor order, note
that transition matrices are constant as far as Taylor
expansion is concerned: alignment persists coefficientwise.
Thus all the frozen generators still preserve packing.
-/

namespace PairBasis

section Taylor
omit [Freq]
variable {K : Type} [Fintype K] {F : PBun Y I} {G : PBun Y J}
  {c : Coeff X K J} {f : I → K}

def select (f : I → K) : Matrix J K ℂ →L[ℝ] Matrix J I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun m := m.submatrix id f
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

structure Preserves (F : PBun Y I) (G : PBun Y J) (c : Coeff X K J) (f : I → K) : Prop where
  coeff : CoeffGood c
  align (t b) : Aligned Rad.buffer F G (fun x => select f (c t x b))

theorem Preserves.step (h : Preserves F G c f) (j : X.L) :
    Preserves F G (fun t x => divide (c t x)) (fun i => (j, f i)) where
  coeff := h.coeff.divide
  align t b := by
    classical
    intro i k x ho
    let L := (mmB (G.cmat i k x)).comp (select f)
    let R := (mmB.flip (F.cmat i k x)).comp (select (J := J) f)
    have e : (fun z => L (c t (Pack.move i k x) z)) = (fun z => R (c t x z)) :=
      funext fun z => by
        simpa only [L, R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          mmB_apply] using h.align t z ho
    have hc := ev_const.mp h.coeff.slice_one t
    have g := congrArg (fun a => hadamard a 0 b (Pi.single j 1)) e
    rw [hadamard_map (hc _), hadamard_map (hc _)] at g
    unfold divide
    simpa only [L, R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      mmB_apply] using! g

variable [DeliveryAPI] [FIO.API]

def Acts (F : PBun Y I) (G : PBun Y J) (a : ℝ → V 3 → Matrix J I ℂ) : Prop :=
  BlockedLayer F G 0 (fun t => vmulOp (a t)) (fun t z => a t z.1)

theorem Preserves.freeze (h : Preserves F G c f) :
    Acts F G (fun t x => select f (c t x 0)) :=
  BlockedLayer.vmul Rad.core_lt_buffer.le ((h.coeff.freeze 0).map (select f))
    (fun t x _ _ => ev_const.mp h.coeff.real t x 0 _ _) (fun t => h.align t 0)

end Taylor

variable [FIO.API] [QTAPI] [DeliveryAPI]

omit [Freq] [QTAPI] in
theorem exact_block {F : PBun Y I} {A a}
    (h : BlockedLayer F F 1 A a) (t : Hy ℝ) (m : ℝ) :
    InkOp P sharp m (A t ∘ₗ F.proj - F.proj ∘ₗ A t) := by
  have x := (h.front t).fio.ord
  have y := F.proj_ord (b := sharp)
  refine FIO.of_smoothing fun _ => OrdOp.diff_fits
    ((x.comp y).eq_of_mat (y.comp x).byRows (.of_forall ?_))
  intro
  funext i j
  exact congrFun (h.commute t (u := unit j) (fun _ => (ball_unit _ _).fits)) i

variable {p : StageSetup Y I X}

omit [Freq] in
theorem freeze_comm {a : ℝ → _} {b : ℝ → _}
    (hp : Valid p) (ha : Acts p.u₀ p.v₁ a) (hb : Acts p.u₁ p.v₀ b) (t : Hy ℝ) :
    InkOp P sharp 0 (frozen p.base t (a t) (b t) ∘ₗ p.cell.proj -
      p.cell.proj ∘ₗ frozen p.base t (a t) (b t)) := by
  unfold Acts at ha hb
  exact exact_block (((hp.V₁.comp (ha.comp hp.U₀)).cong_order (by simp)).add
    ((hp.V₀.comp (hb.comp hp.U₁)).cong_order (by simp))) t 0

theorem focus {q : Hy (Spectrum I)} {h}
    (hp : Valid p) (hq : PairModel p q) (hh : PairTransport p (qsum q) h) :
    Focus (venue Y) p.cell.proj {x | joined χ x ≠ 0} p.base q h := by
  have m : Preserves p.u₀ p.v₁ p.base.c₀ id := ⟨hp.c₀, hp.c₀_sync⟩
  have n : Preserves p.u₁ p.v₀ p.base.c₁ id := ⟨hp.c₁, hp.c₁_sync⟩
  exact {
    narrow := FIO.proj p.cell
    real := .of_forall p.cell.proj_real
    mirror := back p.cell
    localize := packed_zero p.cell
    commute t := exact_block hp.H_base t _
    commute₁ t j := freeze_comm hp (m.step j).freeze (n.step j).freeze t
    commute₂ t j k :=
      freeze_comm hp ((m.step k).step j).freeze ((n.step k).step j).freeze t
    sync t ht := (hq.intrinsic t ht).commute (pmask_pcut_wide Y) (pmask_pcut_wide Y)
    expansion := hh.expansion
  }

omit [Freq] in
theorem prelude (hp : Valid p) : Prelude P p.base where
  toModes := hp.toModes
  U₀ := hp.U₀.sound
  U₁ := hp.U₁.sound
  V₀ := hp.V₀.sound
  V₁ := hp.V₁.sound
  c₀ := hp.c₀
  c₁ := hp.c₁
  tree := hp.H_base.top
  perturbed := ⟨1, .of_forall zero_lt_one, ⟨.rfl, .rfl⟩,
    .of_forall fun t b z _ => hp.perturbed t b z⟩

theorem basis {q q' : Hy (Spectrum I)} (hp : Valid p) (h : PairModel p q)
    (e : Played p q q') :
    ∃ c : Hy (CovBasis I X.L), BasisValid (venue Y) p.base q' c := by
  obtain ⟨_, hh⟩ := h.transport
  refine exists_basis (prelude hp) ⟨h.rapid, h.low, h.wave⟩ ⟨hh.reg, hh.projected⟩
    (focus hp h hh) ?_
  intro t ht
  exact (e.target_eq t ht).mono fun g => by
    rw [g, galCut, ← clipPair_toPair]
    rfl

end PairBasis

omit [Freq] in
/-- Supply the smooth covariance basis. -/
public theorem covBasisAPI (Y : Mfd 3) [Pack Y] [QTAPI] [FIO.API] [DeliveryAPI] :
    @CovBasisAPI (backend Y) (backendSpec Y) := by
  let := backend Y
  let := backendSpec Y
  constructor
  intro _ _ I _ X s _ q' hp
  change SpecReady Y (@s) (@q') at hp
  cases hp with
  | intro p q _ hp h e =>
    obtain ⟨_, hc⟩ := PairBasis.basis hp h e
    exact ⟨venue Y, _, p.sheet, _, rfl, hp.sheet, hc⟩

/-! ## Encoding

The renderer wants a covariance modelled on a simple left
quantization. The packed one is not; encode it as one explicitly,
using no regularity of the encoding. The point is that all the
renderer ultimately cares about is the finite matrix after clipping,
and in this format we continue using the same noise and propagation
contracts as for a lone torus.

The optics does need to look inside. To test locally, tint the
original torus symbol (a genuine rapid symbol) by the squared
packing and window cutoffs. This is a local target thanks to wave
polarization, and `sample` gives the required closeness.
-/

namespace PairWindow
open Optic.Law

/-- Read columns into a rough left symbol. -/
def echo (A : FOp 3 I I) (z : PS 3) : Matrix I I ℂ :=
  let k := Function.invFun freq z.2
  Matrix.of fun j i => osc (-k) z.1 * vsynth (A (unit (k,i))) z.1 j

omit [Freq] in
theorem echo_mat {A : FOp 3 I I} (h : Maps (vsob 2) (vsob 2) A) :
    mat (qt 0 (echo A)) = mat A := by
  funext ⟨k,j⟩ ⟨l,i⟩
  rw [mat_qt, qtCenter_zero]
  change analyze (fun x => echo A (x, freq l) j i) _ = _
  simp only [echo, Matrix.of_apply, Function.leftInverse_invFun freq_injective l,
    vsynth_apply, analyze_osc_mul]
  have hx := (h.ap (ball_unit _ (l,i)).fits).pr j
  rw [analyze_synth (hx.summable_sob (by norm_num)), sub_neg_eq_add, sub_add_cancel]
  rfl

def encode (p : StageSetup Y I X) (q : Spectrum I) : Spectrum I
  | false => fun t => echo (packed p.cell (qsum q t))
  | true => 0

variable {p : StageSetup Y I X} {q q' : Hy (Spectrum I)}

theorem play [FIO.API] [QTAPI] (h : PairModel p q) :
    Played p q (encode p q) where
  eq := ev_forall.mpr fun t => ev_imp.mpr fun _ => by
    filter_upwards [((rapid_packed p.cell (h.sum.at_time t)).maps 2 2).maps, Freq.huge.one_lt]
      with _ g hn
    have e : qsum (encode p q) t = echo (packed p.cell (qsum q t)) := by
      rw [qsum, Fintype.sum_bool]
      simp [encode]
    rw [e]
    refine LinearMap.ext fun x => congrArg (lpLow (N^2)) ?_
    exact (g.eq_of_mat (produces_qt _ _).byRows
      (fun i j => congrFun (congrFun (echo_mat g).symm i) j)
      (((capped_lpLow hn.le x).finSupp (finite_cap _)).fits _)).symm

omit [Freq] in
theorem block {G U Q : Matrix I I ℂ} {r : ℝ}
    (h : G * U = (Complex.I * r) • U) (e : U * Q * Uᴴ = Q) :
    G * Q + Q * Gᴴ = 0 := by
  rw [← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ Uᴴ,
    ← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul]
  simp

theorem cancellation (hp : Valid p) (h : PairModel p q) :
    Ev (∀ t ∈ good, ∀ z, z.2 ≠ 0 →
      p.sys.G t 0 z * qsum q t z + qsum q t z * (p.sys.G t 0 z)ᴴ = 0) := by
  filter_upwards [hp.diagonal, h.wave] with _ d w
  intro t ht z hz
  rw [p.G, qsum, Finset.sum_apply, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => block ((d t z hz).G_proj (.inl i)) (w i t ht z hz)

theorem annulus (h : PairModel p q) (t : Hy ℝ) (z : Hy (PS 3))
    (hn : Ev (qsum q t z ≠ 0)) : ‖z.2‖ ≐ N := by
  obtain ⟨a,b,ha,g⟩ := h.band
  have e : Ev (eucl z.2 ∈ Set.Icc (a*N) (b*N)) := by
    filter_upwards [g,hn] with _ g hn
    by_contra k
    refine hn ?_
    rw [qsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => not_ne_iff.mp fun hi => k (g i t z hi)
  have lo : Ev (a * N ≤ 1 + 3 * ‖z.2‖) :=
    e.mono fun e => by simpa using e.1.trans ((eucl_le_brk _).trans (brk_le _))
  have hi : Ev (‖z.2‖ ≤ b * N) := e.mono fun e => (norm_le_eucl _).trans e.2
  have zn : Ev (0 ≤ ‖z.2‖) := .of_forall (norm_nonneg _)
  fgrow [lo, hi, zn, Freq.large, Freq.huge.pos, ha]

theorem size (h : PairModel p q) (t : Hy ℝ) (z : Hy (PS 3)) :
    ‖qsum q t z‖ ≲ 1 := by
  simp only [qsum, Finset.sum_apply, Fintype.sum_bool]
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans
    (.add (h.amplitude _ _ _) (h.amplitude _ _ _))

theorem tinted (hp : Valid p) (h : PairModel p q) {d : V 3 → ℝ} (hd : Tint d) :
    LocalTarget p.sys (fun t z => d z.1 • qsum q t z) where
  rapid := (h.sum.smul_left (.of_symb (symb_fixed hd.cd hd.per))).cong_order (zero_add _)
  cancel := (cancellation hp h).mono fun g t ht x ξ hn => by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, g t ht (x,ξ) hn, smul_zero]
  band t _ x ξ hx := annulus h t (x,ξ) (hx.mono fun hx hz => hx (by rw [hz, smul_zero]))
  amplitude t _ x ξ := by
    obtain ⟨_, hk⟩ := hd.per.exists_bound hd.cd.continuous
    have g : ‖d x‖ ≲ 1 := .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (hk x))) (.const _)
    simpa only [norm_smul, one_mul] using g.mul (size h t (x,ξ))

variable [Later] [QTAPI] [FIO.API] [DeliveryAPI]

omit [DeliveryAPI] in
theorem norm_bound (h : PairModel p q) (e : Played p q q')
    (t : Hy ℝ) (ht : Ev (t ∈ good)) :
    OBd subpow 1 1 (targetOp N q' t) 1 := by
  have g := ((clip (rapid_packed p.cell (h.sum.at_time t))).ink.ord.mono_budget sharp_le).bd 0
  simp only [zero_add, vsob_zero] at g
  exact g.congr ((e.eq.and ht).mono fun ⟨k,w⟩ => (k t w).symm)

theorem window (hp : Valid p) (h : PairModel p q) (e : Played p q q')
    (i : Disk Y) (U : Set (V 3)) (hu : U ⊆ orbit i Rad.buffer) :
    Nonempty (Window p.sys q' U) := by
  classical
  let inst0 : DecidableEq I := inferInstance
  let d := pad Y Rad.buffer 1 i
  have hd := pmask_pad Y Rad.buffer.lt_one le_rfl
  have a : Tint d := ⟨hd.cd i, hd.per i⟩
  have c := pmask_pcut_wide Y
  have b := tint_joined c
  refine ⟨⟨_, tinted hp h ((a.mul a).mul (b.mul b)), norm_bound h e,
    byField d, _, a.lead.mono_budget sharp_le, ?_, ?_⟩⟩
  · intro inst
    exact .of_forall fun x hx ξ => by
      rw [show d x = 1 from pad_eq Rad.buffer.lt_one le_rfl (hu hx), Complex.ofReal_one, one_smul]
      rw [Subsingleton.elim inst inst0]
  · intro t ht
    have g := (h.intrinsic t ht).sample c c ((Split.disk hd hd i).sep c c)
    have k := (((g.perturb (clip_err (rapid_packed p.cell (h.sum.at_time t)) _)).error a a).maps
      0 0).mono sharp_le
    simp only [vsob_zero, sub_self, zero_add, zero_sub, smul_smul] at k
    refine (k.congr ?_).trans_rel ?_
    · filter_upwards [e.eq, ht] with _ e ht
      rw [targetOp, e t ht]
      rfl
    · apply Budget.StrictBound.little; fgrow [Freq.large, Freq.huge.pos]

end PairWindow

/-- Encode for rendering, matching the packed initial covariance
and with the local structure for optical statistics. -/
public theorem exists_played [Later] [QTAPI] [FIO.API] [DeliveryAPI]
    {p : StageSetup Y I X} {q : Hy (Spectrum I)} (hp : Valid p) (h : PairModel p q) :
    ∃ q' : Hy (Spectrum I), Played p q q' ∧
      Birth.Forecast p.cell (qsum q 0) (qsum q' 0) ∧
      ∀ (i : Disk Y) (U : Set (V 3)), U ⊆ orbit i Rad.buffer →
        Nonempty (Optic.Law.Window p.sys q' U) :=
  let e := PairWindow.play h
  ⟨_, e, ⟨h.sum.at_time 0, e.target_eq 0 (.of_forall ⟨le_rfl, zero_le_one⟩)⟩,
    PairWindow.window hp h e⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
