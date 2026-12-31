module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Freeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short.Whistle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Packing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Reading frames for wave measurements (Rf9.1)

Fixing all but the parameter on [0,1], the measurement is a melody
paired against one snapshot, up to small errors. We prove this by
combining the freezing estimate and the eigenvalue geometry.
Then we deduce a local sampling principle for averages:

* if we query one integrated melody row, get small average;
* if we query the average of a row pair and that of a translated row
  pair, get nearly equal averages of the measurement products.

For the second result, use averaging gain for the centered discrepancy.
For the centers themselves use translation stability, even pointwise.

Finally we take a mesh of legal segments, and query for all widths
needed by freezing. We transfer the result to arbitrary segments
using continuity bounds for the actual measurements. Provides
`WaveMomentAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Grow

open Ultra Micro Freeze Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N
local notation "P" => V 3
local notation "Z" => V 4
local notation "D" => Icc (0 : ℝ) 1
local notation "δ" => tolerance

section

public structure Frame where
  /-- Freezing site. -/
  z : Site
  /-- Segment start and direction. -/
  w : Z
  v : Z

namespace Frame

@[expose] public def pt (p : Frame) (t : ℝ) := p.w + t • p.v
@[expose] public def y (p : Frame) (t : ℝ) := sp (p.pt t)
@[expose] public def lag (p : Frame) (a t : ℝ) := p.pt t 0 - a

structure Valid [Freq] (p : Hy Frame) (a r : Hy ℝ) : Prop where
  start : Ev (a ∈ D)
  here : Ev (legal p.w p.v)
  nonneg : Ev (∀ t ∈ D, a ≤ p.pt t 0)
  long : 1 ≺ₛ N * ‖p.v‖
  short (t : Hy ℝ) : Ev (t ∈ D) → N * p.lag a t ≺₀[subpow] r
  near (t : Hy ℝ) : Ev (t ∈ D) → Ev (‖(p.pt t 0, p.y t) - p.z‖ ≤ δ)

variable {I J : Type} {X : Indices}

section

variable (p : Frame) (a : ℝ) (s : Sys I X) (S : Slot I J) (m n M : ℝ) (j : J)
variable [Fintype I] [Fintype J]

def entry (i : X.Cluster) (t : ℝ) : FSeq 3 I := fun k =>
  conj (n^(-m) • (osc k.1 (p.y t) *
    mode s S n M p.z (p.lag a t) i (freq k.1) j k.2))

@[expose] public def row (t : ℝ) : FSeq 3 I := fun k =>
  conj (n^(-m) • (osc k.1 (p.y t) *
    song s S n M p.z (p.lag a t) (freq k.1) j k.2))

lemma row_sum : p.row a s S m n M j = ∑ i, p.entry a s S m n M j i := by
  funext t k
  simp only [row, song, Matrix.sum_apply, Finset.mul_sum, Finset.smul_sum,
    map_sum, Finset.sum_apply, entry]

public lemma row_pair (hc : Confined n M) (u : FSeq 3 I) (t : ℝ) :
    pair (p.row a s S m n M j t) u =
      n^(-m) • vsynth (play s S n M p.z (p.lag a t) u) (p.y t) j := by
  obtain ⟨R, hR⟩ := hc
  have h := fun k hk => quiet S p.z s (p.lag a t) (hR k hk)
  rw [pair, play, concert h, hsum_eq_sum (R ×ˢ Finset.univ), Finset.sum_product]
  · simp only [row, starRingEnd_self_apply, Finset.mul_sum, Finset.smul_sum,
      smul_mul_assoc, mul_assoc]
  · rintro ⟨k,i⟩ hk
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hk
    simp [row, h k hk]

lemma silent (i : X.Cluster) (t) (k : Port I) (h : bufSym M n (freq k.1) = 0) :
    p.entry a s S m n M j i t k = 0 := by simp [entry, mode, beater, h]

def pitch (e : ℂ) (k : Λ 3) :=
  Complex.I * (sp p.v ⬝ᵥ freq k : ℝ) + p.v 0 * e

lemma solo (k : Λ 3) (e : ℂ) (b : ℝ) (c : ℂ) (d : ℝ) (t : ℝ) :
    let f (r) := conj (d • (osc k (p.y r) * ((b • Complex.exp (p.lag a r • e)) * c)))
    HasDerivAt f (conj (p.pitch e k) * f t) t := by
  have h : HasDerivAt (fun r => freq k ⬝ᵥ p.y r) (sp p.v ⬝ᵥ freq k) t := by
    change HasDerivAt (fun r => freq k ⬝ᵥ (sp p.w + r • sp p.v)) _ _
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (sp _)]
    exact ((hasDerivAt_id' t).mul_const _).const_add _ |>.congr_deriv (one_mul _)
  have g : HasDerivAt (p.lag a) (p.v 0) t :=
    ((((hasDerivAt_id' t).mul_const _).const_add _).sub_const _).congr_deriv (one_mul _)
  dsimp only
  rw [← map_mul]
  apply Complex.conjCLE.hasFDerivAt.comp_hasDerivAt
  rw [pitch, osc, cis]
  refine ((((h.ofReal_comp.const_mul Complex.I).cexp).mul
    ((((g.smul_const e).cexp).const_smul b).mul_const c)).const_smul d).congr_deriv ?_
  simp only [Complex.real_smul, Pi.smul_apply]
  ring

lemma entry_deriv (i : X.Cluster) (k : Port I) (t) :
    HasDerivAt (fun t => p.entry a s S m n M j i t k)
      (conj (p.pitch (plant (s.eig i) p.z (freq k.1)) k.1) *
        p.entry a s S m n M j i t k) t := by
  unfold entry mode beater
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact solo ..

lemma entry_clip (hc : Confined n M) (i : X.Cluster) :
    Clip (p.entry a s S m n M j i) := by
  obtain ⟨R, hR⟩ := hc
  refine ⟨fun k => continuous_iff_continuousAt.mpr fun t =>
    (entry_deriv ..).continuousAt, R ×ˢ Finset.univ, fun t k hk => silent _ _ _ _ _ _ _ _ _ _ _
      (hR _ (fun h => hk (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)))⟩

end

variable [Freq] [Fintype I] [Fintype J]
variable {p : Hy Frame} {a r M : Hy ℝ} {s : Hy (Sys I X)} {S : Hy (Slot I J)} {m : ℝ}

public lemma confined_width (hM : Width M) : Ev (Confined N M) :=
  filter_all _i => confined (¡(Freq.huge.one_lt)).le ¡(hM.one)

lemma Valid.forward (h : Valid p a r) {t : Hy ℝ} (ht : Ev (t ∈ D)) :
    Ev (a ≤ p.pt t 0) :=
  filter_all _i => (¡(h.nonneg)) t ¡ht

lemma Valid.domain (h : Valid p a r) {t : Hy ℝ} (ht : Ev (t ∈ D)) :
    Ev (p.pt t ∈ domain) :=
  filter_all _i => (¡(h.here)) t ¡ht

lemma size [Later] (hf : Ev (∀ t ∈ D, a ≤ p.pt t 0))
    (hs : Modes s) (hS : HomGood m S.top)
    (hM : Width M) (j : Hy J) (i : X.Cluster) (k : Hy (Port I)) (t : Hy ℝ) (ht : Ev (t ∈ D)) :
    ‖p.entry a s S m N M j i t k‖ ≲ₛ 1 := by
  by_cases hn : Ev (bufSym M N (freq k.1) = 0)
  · vgrow [hn.mono fun h => silent p a s S m N M j i t k h]
  have b := hM.hard (filter_all _i =>
    (¡(hM.active)) _ ¡(ev_not.mpr hn))
  have d := b.rpow (Budget.subpow_powers ..) (.const m) (.of_forall (brk_pos _)) Freq.huge.pos
  have e : Ev ((p.lag a t • plant (s.eig i) p.z (freq k.1)).re ≤ 0) := by
    filter_upwards [damp hs p.z i, (hf.and ht).mono fun ⟨hf,ht⟩ => hf _ ht] with _ he ht
    simpa using mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p.lag a t from sub_nonneg.mpr ht)
      (he (freq k.1))
  simp only [entry, mode, beater, Matrix.smul_apply]
  have hb := hM.symbol.val (0,freq k.1)
  simp only [Real.rpow_zero] at hb
  vgrow [d, (exp_cost _ e).val, hb,
    Ev.of_forall (Matrix.norm_entry_le_entrywise_sup_norm
      (seed s S p.z i (freq k.1)) (i := j) (j := k.2)),
    (seed_good hs hS p.z i).val (0,freq k.1),
    Ev.of_forall (norm_osc k.1 (p.y t)), Freq.huge.pos.mono (fun h => Real.rpow_neg h.le m)]

public lemma melody [Later]
    (hf : Ev (∀ t ∈ D, a ≤ p.pt t 0)) (hl : 1 ≺ₛ N * ‖p.v‖)
    (hs : Modes s) (hlen : QuadraticLength s) (hS : HomGood m S.top)
    (hM : Width M) (j : Hy J) :
    Melody (p.row a s S m N M j) := by
  have hp : Ev (p.v ≠ 0) :=
    (show Ev (0 < ‖p.v‖) by vgrow [hl]).mono fun h => norm_pos_iff.mp h
  refine (Melody.sum _ ?_).congr (.of_forall (row_sum ..))
  intro i
  refine Melody.chirp ((confined_width hM).mono fun hc => entry_clip _ _ _ _ _ _ _ _ hc i)
    ⟨hl, slope_thin hs hlen p.z.1 p.z.2 i (v := ‖p.v‖⁻¹ • p.v) (by vgrow [hl]),
      fun k => ⟨?_, size hf hs hS hM j i k⟩, ?_⟩
  · filter_upwards [hp, hM.safe, (hs.eig i).hom, Freq.huge.pos] with _ hp hB e hn
    intro t
    apply (entry_deriv ..).congr_deriv
    by_cases hz : bufSym M N (freq k.1) = 0
    · simp [silent _ _ _ _ _ _ _ _ _ _ _ hz]
    obtain ⟨hx,he,-⟩ := hB _ hz
    rw [rate_eq _ _ _ _ hn.ne' hp _ (by rw [e _ _ _ hx _ (inv_pos.mpr hn), Real.rpow_one]),
      pitch, plant, homCut_eq he]
  · intro k hk
    have b := hM.hard (filter_all _i => (¡(hM.active)) (freq k.1) (by
      obtain ⟨t,ht⟩ := ¡hk
      exact fun hz => ht (silent _ _ _ _ _ _ _ _ _ _ _ hz)))
    vgrow [b, Freeze.pace, Ev.of_forall (norm_le_brk (freq k.1)), Ev.of_forall (brk_le (freq k.1))]

lemma Valid.take (h : Valid p a r) (hS : SlotGood m S) (hM : Width M)
    {A : Hy (ℝ → FSeq 3 I)} (ht : Trust s S A m M r)
    (hr : Ev (∀ t ∈ D, vflipConj (A t) = A t))
    (j : Hy J) (t : Hy ℝ) (hd : Ev (t ∈ D)) :
    ‖(S.watch N m j A (p.pt t) : ℂ) - pair (p.row a s S m N M j t) (A a)‖ ≺ₛ 1 := by
  have e : Ev ((S.watch N m j A (p.pt t) : ℂ) =
      N ^ (-m) • S.read (p.pt t 0) (A (p.pt t 0)) (p.y t) j) := by
    filter_upwards [hr, h.domain hd, hS.real] with _ hr hd hs
    have g : star (S.read (p.pt t 0) (A (p.pt t 0))) = S.read (p.pt t 0) (A (p.pt t 0)) := by
      rw [Slot.read, ← vsynth_vflipConj, hs, hr _ hd]
    rw [Slot.watch_def, Slot.atPt, Complex.ofReal_mul, Complex.real_smul]
    congr 1
    exact Complex.conj_eq_iff_re.mp (congrFun (congrFun g _) _)
  have f := (confined_width hM).mono fun hc => row_pair p a s S m N M j hc (A a) t
  have g := ht p.z a (p.pt t 0) (p.y t) j h.start (h.domain hd) (h.forward hd) (h.short t hd) (h.near t hd)
  unfold lag at f
  vgrow [(e.and f).mono (fun h => congrArg₂ (· - ·) h.1 h.2), g]

/-- Taking two snapshots with frames shifted. -/
structure Slides (p p' : Frame) (a a' : ℝ) (y : P) : Prop where
  base : p'.z = p.z
  lag (t : ℝ) : p'.lag a' t = p.lag a t
  offset (t : ℝ) : p'.y t = y + p.y t

def Turns (x x' : ℝ → FSeq 3 I) (y : P) :=
  ∀ t k, x' t k = conj (osc k.1 y) * x t k

omit [Freq] in
lemma Slides.turns {p p' : Frame} {a a' : ℝ} {y : P} (h : Slides p p' a a' y)
    (s : Sys I X) (S : Slot I J) (m n M : ℝ) (j : J) :
    Turns (p.row a s S m n M j) (p'.row a' s S m n M j) y := by
  intro t k
  rw [row, row, h.lag, h.base, h.offset, osc_at_add, mul_assoc,
    ← mul_smul_comm, map_mul]

end Frame

/-! ## Sampling the integrated rows -/

variable {I : Type}

@[expose] public def duo (x y : ℝ → FSeq 3 I) := mean fun t => outer (x t) (y t)

@[expose] public def center (n : ℝ) (C : FPair I I) (x y : ℝ → FSeq 3 I) :=
  pair (duo x y) ((n ^ 3)⁻¹ • C)

variable [Freq]

@[expose] public def Close (a b : Hy ℂ) : Prop := ‖a-b‖ ≺ₛ 1

namespace Close

variable {a b c : Hy ℂ}

lemma symm (h : Close a b) : Close b a := by simpa only [Close, norm_sub_rev] using h

lemma trans (h : Close a b) (g : Close b c) : Close a c := by
  unfold Close at *
  vgrow [h,g,Ev.of_forall (sub_add_sub_cancel a b c)]

lemma of_eq (h : Ev (a = b)) : Close a b := by
  unfold Close
  vgrow [h.mono fun h => sub_eq_zero.mpr h]

lemma to_real {a b : Hy ℝ} (h : Close (Complex.ofReal a) (Complex.ofReal b)) : a-b ≺ₛ 1 := by
  unfold Close at h
  simp only [← Complex.ofReal_sub] at h
  vgrow [h]

lemma mul {d : Hy ℂ} (h : Close a b) (g : Close c d) (ha : ‖a‖ ≲ₛ 1) (hc : ‖c‖ ≲ₛ 1) :
    Close (a*c) (b*d) := by
  unfold Close at *
  have e : Ev (a*c - b*d = (a-b)*c + b*(c-d)) := .of_forall (by intro; ring)
  vgrow [e, h, g, ha, hc, Ev.of_forall (sub_sub_cancel a b)]

end Close

@[expose] public def listen (g : ℝ → ℝ) := ∫ t in (0:ℝ)..1, g t

public structure Echo (g : Hy (ℝ → ℝ)) (x : Hy (ℝ → Arr I)) (d : Hy (Arr I)) : Prop where
  cont : Ev (ContinuousOn g D)
  size (t : Hy ℝ) : Ev (t ∈ D) → g t ≲ₛ 1
  clip : Ev (Clip x)
  close (t : Hy ℝ) : Ev (t ∈ D) → Close (Complex.ofReal (g t)) (pair (x t) d)

variable {f g : Hy (ℝ → ℝ)}

section
variable {x y : Hy (ℝ → Arr I)} {d : Hy (Arr I)}

lemma Echo.mul (h : Echo f x d) (e : Echo g y d) :
    Echo (fun t => f t * g t) (fun t => outer (x t) (y t)) (outer d d) where
  cont := filter_all _i => (¡(h.cont)).mul ¡(e.cont)
  size t ht := by vgrow [h.size t ht, e.size t ht]
  clip := filter_all _i => (¡(h.clip)).outer ¡(e.clip)
  close t ht := by
    simp only [Complex.ofReal_mul]
    exact ((h.close t ht).mul (e.close t ht) (by vgrow [h.size t ht]) (by vgrow [e.size t ht])).trans
      (.of_eq (filter_all _i => ((¡(h.clip)).outer_pair ¡(e.clip) d d t).symm))

lemma Echo.average (h : Echo g x d) :
    Close (Complex.ofReal (listen g)) (pair (mean x) d) := by
  have b : ‖∫ t in (0:ℝ)..1, (g t : ℂ) - pair (x t) d‖ ≺₀[subpow] 1 :=
    unit_bound fun t ht => .inr (h.close t ht)

  have e : Ev (∫ t in (0:ℝ)..1, (g t : ℂ) - pair (x t) d =
      (listen g : ℂ) - pair (mean x) d) := by
    filter_upwards [h.clip,h.cont] with _ hc hg
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_ofReal, hc.pair_mean, listen]
    · exact (Complex.continuous_ofReal.comp_continuousOn hg).intervalIntegrable_of_Icc zero_le_one
    · exact (hc.cont_pair d).intervalIntegrable ..
  unfold Close
  vgrow [e,b]
end

variable {x y : Hy (ℝ → FSeq 3 I)} {C : Hy (FPair I I)} {A : Hy (FSeq 3 I)}
variable {Q : Hy (Query I)}

/-- The pointwise preparation for sampling a segment measurement. -/
public structure Take (g : Hy (ℝ → ℝ)) (x : Hy (ℝ → FSeq 3 I)) (A : Hy (FSeq 3 I)) : Prop
    extends Echo g x A where
  melody : Melody x

public lemma Take.one [Fintype I] (h : Take g x A)
    (hs : Sample Q A C) (hm : Ev (mean x ∈ Q.one)) :
    listen g ≺ₛ 1 := by
  have b := h.average.trans (c := 0) (by
    have p := hs.one _ hm
    have e := (RBall.iff.mp h.melody.one).2
    unfold bern at p e
    unfold Close
    vgrow [p,e,Freeze.pace])
  unfold Close at b
  simp only [sub_zero] at b
  vgrow [b]

public lemma Take.two [Fintype I] (h : Take f x A) (h' : Take g y A)
    (hs : Sample Q A C) (hm : Ev (duo x y ∈ Q.two)) :
    Close (Complex.ofReal (listen fun t => f t * g t)) (center N C x y) := by
  apply (h.toEcho.mul h'.toEcho).average.trans
  simp only [Close, center, duo, ← pair_sub_right]
  have p := hs.two _ hm
  unfold duo at p
  vgrow [p, (RBall.iff.mp (h.melody.two h'.melody)).2, Freeze.pace]

omit [Freq] in
set_option backward.isDefEq.respectTransparency.types false in
public lemma outer_test {x y : Arr I} (hx : FinSupp x) (hy : FinSupp y) (T : Arr (I × I)) :
    pair (outer x y) T = pair x (asOp T (star y)) := by
  let s := Set.Finite.toFinset hx
  let r := Set.Finite.toFinset hy
  have a (i) (h : i ∉ s) : x i = 0 := by simpa [s] using h
  have b (j) (h : j ∉ r) : y j = 0 := by simpa [r] using h
  have e (i) : (asOp T (star y)) i = ∑ j ∈ r, T (i,j) * conj (y j) := by
    rw [asOp_def]
    apply produces_liftK
    exact hasSum_sum_of_ne_finset_zero (fun j h => by simp [b j h])
  rw [pair, pair, hsum_eq_sum (s ×ˢ r), hsum_eq_sum s, Finset.sum_product]
  · simp only [outer_apply, map_mul, e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro i hi
    simp [a i hi]
  · rintro ⟨i,j⟩ h
    by_cases hi : i ∈ s
    · simp [outer_apply, b j (fun hj => h (Finset.mem_product.mpr ⟨hi,hj⟩))]
    · simp [outer_apply, a i hi]

public lemma Melody.adjust_cost [Fintype I]
    (hx : Melody x) (hy : Melody y) (h : PairLittle C)
    {t : Hy ℝ} (ht : Ev (t ∈ D)) :
    ‖pair (outer (x t) (y t)) C‖ ≺₀[subpow] N^3 := by
  have p := RBall.pair_right (x := x t) (r := bern N) (by simpa only [inv_one] using hx.peak ht)
    (h.plain.ap (hy.peak ht).star)
  have a : Ev _ := filter_all _i =>
    outer_test ((¡(hx.clip)).fin t) ((¡(hy.clip)).fin t) C
  unfold bern at p
  vgrow [p,a,Freeze.pace]

lemma Melody.adjust [Fintype I] {C' : Hy (FPair I I)}
    (hx : Melody x) (hy : Melody y) (h : PairLittle (C-C')) :
    Close (center N C x y) (center N C' x y) := by
  simp only [Close, center, ← pair_sub_right, ← smul_sub]
  simp only [pair_rsmul_right]
  have e : Ev _ := filter_all _i => ((¡(hx.clip)).outer ¡(hy.clip)).pair_mean (C-C')
  have b : ‖∫ t in (0:ℝ)..1, pair (outer (x t) (y t)) (C-C')‖ ≺₀[subpow] N^3 := by
    apply unit_bound
    exact fun _ ht => hx.adjust_cost hy h ht
  unfold duo
  vgrow [e,b,Freeze.pace]

def rotate (C : FPair I I) (z : P) : FPair I I :=
  fun k => osc (k.1.1 + k.2.1) z * C k

omit [Freq] in
lemma center_rotate {x y x' y' : ℝ → FSeq 3 I} {z : P}
    (hx : Frame.Turns x x' z) (hy : Frame.Turns y y' z)
    (C : FPair I I) (n : ℝ) :
    center n C x' y' = center n (rotate C z) x y := by
  have e (k) : duo x' y' k = conj (osc (k.1.1 + k.2.1) z) * duo x y k := by
    rw [duo, mean, duo, mean, ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [outer_apply, outer_apply, hx, hy, osc_add, map_mul, mul_mul_mul_comm]
  rw [center, center, pair_rsmul_right, pair_rsmul_right, pair, pair]
  congr 2
  funext k
  rw [e, map_mul, starRingEnd_self_apply]
  unfold rotate
  ring

section
variable [Fintype I] {X : Indices} {s : Hy (Sys I X)} {q : Hy (Spectrum I)}
variable {u u' : Hy (ℝ → FSeq 3 I)} {a : Hy ℝ}

lemma single (h : MeasuredWave s q Q u u') (ha : Ev (a ∈ D))
    (hx : Take f x (u a)) (hm : Ev (mean x ∈ Q.one)) :
    listen f ≺ₛ 1 := by
  obtain ⟨_, -, -, H⟩ := h.measured a ha
  exact hx.one H hm

lemma predict (h : MeasuredWave s q Q u u') (ha : Ev (a ∈ D))
    (hx : Take f x (u a)) (hy : Take g y (u a)) (hm : Ev (duo x y ∈ Q.two)) :
    Close (Complex.ofReal (listen fun t => f t * g t))
      (center N (target N (qsum q a)) x y) := by
  obtain ⟨C, -, hC, H⟩ := h.measured a ha
  exact (hx.two hy H hm).trans (hx.melody.adjust hy.melody hC)

lemma similar [Later] [SmoothFastAPI] [TargetAPI]
    {f' g' : Hy (ℝ → ℝ)} {x' y' : Hy (ℝ → FSeq 3 I)} {a' : Hy ℝ} {z : Hy P}
    (hq : Model s q) (h : MeasuredWave s q Q u u')
    (ha : Ev (a ∈ D)) (ha' : Ev (a' ∈ D))
    (ht : a'-a ≺ₛ 1) (hz : ‖z‖ ≺ₛ 1)
    (hx : Take f x (u a)) (hy : Take g y (u a)) (hm : Ev (duo x y ∈ Q.two))
    (hx' : Take f' x' (u a')) (hy' : Take g' y' (u a')) (hm' : Ev (duo x' y' ∈ Q.two))
    (sx : Ev (Frame.Turns x x' z)) (sy : Ev (Frame.Turns y y' z)) :
    listen (fun t => f' t * g' t) - listen (fun t => f t * g t) ≺ₛ 1 := by
  apply Close.to_real
  have e := Close.of_eq (filter_all _i => center_rotate ¡sx ¡sy (target N (qsum q a')) N)
  apply ((predict h ha' hx' hy' hm').trans e).trans
  refine Close.trans ?_ (predict h ha hx hy hm).symm
  apply hx.melody.adjust hy.melody
  have b := (hq.qsum_rapid.slide a a' z).pairOpCost.mono sharp_le
  simp only [Real.rpow_zero, one_mul] at b
  exact b.trans_rel (by vgrow [ht,hz])

end

/-! ## Using system readouts

Package the frames for these readings and allow tiny measurement errors
for a mesh argument below.
-/

def period (k : Λ 3) : Z := Fin.cons 0 (grid k)

def grain : Hy ℝ := N ^ (-1000 : ℝ)

structure Robust (f : Hy (Z → ℝ)) : Prop extends Signal f where
  per : Ev (∀ z k, f (z + period k) = f z)
  forgiving {z z' : Hy Z} : Ev (z ∈ domain) → Ev (z' ∈ domain) →
    ‖z-z'‖ ≲ₛ grain → f z - f z' ≺ₛ 1

abbrev Label (X : Indices) := X.L ⊕ X.U₀

variable {J : Type} [Fintype I] [Fintype J] {X : Indices}

def track (s : Sys I X) (n M : ℝ) (p : Frame) (a : ℝ) : Label X → ℝ → FSeq 3 I :=
  Sum.elim (fun j => p.row a s s.L (-1) n M j) (fun j => p.row a s s.U₀ 0 n M j)

omit [Freq] in
lemma Frame.Slides.track {p p' : Frame} {a a' : ℝ} {y : P} (h : Slides p p' a a' y)
    (s : Sys I X) (n M : ℝ) (j : Label X) :
    Turns (track s n M p a j) (track s n M p' a' j) y := by
  cases j <;> exact h.turns _ _ _ _ _ _

structure Ready (s : Hy (Sys I X)) (u : Hy (ℝ → FSeq 3 I)) (M r : Hy ℝ) : Prop where
  width : Width M
  pos : Ev (0 < r)
  long : 1 ≺ₛ r
  limit : r ≲ₛ δ * N
  robust (j : Label X) : Robust (s.readout N u j)
  take {p : Hy Frame} {a : Hy ℝ} (h : Frame.Valid p a r) (j : Label X) :
    Take (fun t => s.readout N u j (p.pt t)) (track s N M p a j) (u a)

variable {s : Hy (Sys I X)} {u u' : Hy (ℝ → FSeq 3 I)}
variable [VertexAPI] [QTAPI] [Later]

lemma increments (hs : Good s) (h : Line s u u') (k : ℝ)
    (t t' : Hy ℝ) (ht : Ev (t ∈ D)) (ht' : Ev (t' ∈ D)) :
    OBall subpow (vsob k) (u t - u t') (N^(k+1) * (t-t')) := by
  apply RBall.trans (RBall.mean (c := N^(k+1)) h.deriv (.of_forall isPreconnected_Icc)
    ht' ht ?_) (by vgrow [])
  intro r hr
  have b := (h.diff r hr).sob k
  have e := (((hs.lin_std r).mono_budget sharp_le).ord.bd k).ap ((h.wave r hr).sob (k+1))
  simp only [one_mul] at e
  have g := Freeze.pace.1.mono (fun hn => Real.rpow_add_one hn.ne' k)
  exact ((b.trans (by vgrow [Freeze.pace, g])).add e).congr (.of_forall (sub_add_cancel ..))

variable {S : Hy (Slot I J)} {m : ℝ}

lemma robust (hs : Good s) (h : Line s u u') (hS : SlotGood m S) (j : Hy J) :
    Robust (S.watch N m j u) := by
  have hi := fun t ht => (h.wave t ht).sob (1.505+m)
  have lo := increments hs h (0.505+m)
  rw [show 0.505+m+1 = 1.505+m by ring] at lo
  refine ⟨⟨(hS.cont hi lo).mono (fun hc => continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn (continuousOn_pi.mp hc j))), ?_⟩, ?_, ?_⟩
  · intro z hz
    have b : ‖S.atPt u z j‖ ≲ₛ N^m :=
      (h.wave (z 0) hz).price (((hS.leading _).mono_budget sharp_le).std) _ j
    exact (observe_price b m).trans (by vgrow [Freeze.pace.1.mono (fun h => Real.rpow_neg h.le m)])
  · refine .of_forall fun z k => ?_
    have e : sp (z+period k) = sp z + grid k := by ext; simp [sp, period]
    simp only [Slot.watch_def, Slot.atPt, Slot.read, e, tper_vsynth _ _ _, Pi.add_apply,
      show period k 0 = 0 from Fin.cons_zero .., add_zero]
  · intro z z' hz hz' d
    have b := hS.step_read (x := z) (y := z') (hi (z 0) hz) (hi (z' 0) hz')
      ((lo _ _ hz hz').trans (by vgrow [time_gap z z'])) j
    simp only [Slot.watch_def, Slot.atPt, ← mul_sub, ← Complex.sub_re]
    have e := Freeze.pace.1.mono fun h => Real.rpow_add h 1.505 m
    have c : ∀ x : Hy ℂ, x.re ≲ₛ ‖x‖ := fun x => by vgrow [Ev.of_forall (Complex.abs_re_le_norm x)]
    have a := c (S.read (z 0) (u (z 0)) (sp z) j - S.read (z' 0) (u (z' 0)) (sp z') j)
    have f := Freeze.pace.1.mono fun h => Real.rpow_neg h.le m
    unfold grain at d
    fgrow [a,b,d,e,f,Freeze.pace]

lemma recording (hs : Good s) (h : Line s u u') (hr : Ev (∀ t ∈ D, vflipConj (u t) = u t))
    (hS : SlotGood m S) {M R : Hy ℝ} (hM : Width M) (ht : Trust s S u m M R)
    {p : Hy Frame} {a r : Hy ℝ} (hp : Frame.Valid p a r) (hR : r ≲ₛ R) (j : Hy J) :
    Take (fun t => S.watch N m j u (p.pt t)) (p.row a s S m N M j) (u a) := by
  have c := robust hs h hS j
  have v : Frame.Valid p a R :=
    { hp with short := fun t hd => by vgrow [hp.short t hd,hR] }
  have b := Frame.melody hp.nonneg hp.long hs.modes (quadraticLength hs) hS.top hM j
  refine ⟨⟨?_, fun t hd => c.bound _ (hp.domain hd), b.clip, v.take hS hM ht hr j⟩, b⟩
  filter_upwards [c.cont, hp.here] with _ hc hd
  exact hc.comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn) hd

lemma ready (hs : Good s) (h : Line s u u') (hr : Ev (∀ t ∈ D, vflipConj (u t) = u t)) :
    ∃ (b : Hy ℕ) (r : Hy ℝ), Ready s u b r := by
  obtain ⟨b,hb,hk⟩ := Freeze.choose h.wave
  obtain ⟨l,lp,ll,hl⟩ := trust hs hs.L (.inl rfl) hb h hk
  obtain ⟨v,vp,vl,hv⟩ := trust hs hs.U₀ (.inr rfl) hb h hk
  let r : Hy ℝ := min (min l v) (δ*N)
  have e : Ev (0 < r) ∧ 1 ≺ₛ r ∧ r ≲ₛ δ*N ∧ r ≲ₛ l ∧ r ≲ₛ v := by
    have rp : Ev (0 < r) := filter_all _i =>
      lt_min (lt_min ¡lp ¡vp) (mul_pos ¡(slack.1) ¡(Freeze.pace.1))
    refine ⟨rp, ?_, .of_le (rp.mono fun h => h.le) (.of_forall (min_le_right ..)),
      .of_le (rp.mono fun h => h.le) (.of_forall ((min_le_left ..).trans (min_le_left ..))),
      .of_le (rp.mono fun h => h.le) (.of_forall ((min_le_left ..).trans (min_le_right ..)))⟩
    have g : Ev (r=l ∨ r=v ∨ r=δ*N) :=
      .of_forall (by intro; simp only [r,min_def]; split_ifs <;> simp)
    rcases ev_or.mp g with e | g
    · vgrow [e,ll]
    rcases ev_or.mp g with e | e
    · vgrow [e,vl]
    · vgrow [e,Freeze.pace,slack]
  refine ⟨b,r,hb,e.1,e.2.1,e.2.2.1,?_,?_⟩
  · intro j
    simp only [Sys.readout_eq]
    cases j with
    | inl i => exact robust hs h hs.L i
    | inr i => exact robust hs h hs.U₀ i
  · intro p a hp j
    simp only [Sys.readout_eq]
    cases j with
    | inl i => exact recording hs h hr hs.L hb hl hp e.2.2.2.1 i
    | inr i => exact recording hs h hr hs.U₀ hb hv hp e.2.2.2.2 i

end

/-! ## Segment geometry -/

abbrev Panel := (Bool → Z) × Z × Z

namespace Panel

abbrev w (p : Panel) := p.1
abbrev v (p : Panel) := p.2.1
abbrev d (p : Panel) := p.2.2

def off (p : Panel) (i : Bool) := cond i p.d 0

/-- Side s (original or translated), measurement i (main or offset).
Freeze all at the main untranslated start. -/
def frame (p : Panel) (s i : Bool) : Frame :=
  ⟨(p.w false 0, sp (p.w false)), p.w s + p.off i, p.v⟩

def start (p : Panel) (s : Bool) :=
  p.w s 0 + min (p.d 0) 0 + min (p.v 0) 0

def Legal (p : Panel) :=
  ∀ s i, legal (p.w s + p.off i) p.v

lemma pt (p : Panel) (s i : Bool) (t) :
    (p.frame s i).pt t = p.w s + p.off i + t • p.v := rfl

lemma forward (p : Panel) (s i : Bool) {t} (ht : t ∈ D) :
    p.start s ≤ (p.frame s i).pt t 0 := by
  simp only [pt, start, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · cases i
    · exact min_le_right ..
    · exact min_le_left ..
  · rcases le_total 0 (p.v 0) with h|h
    · exact (min_le_right ..).trans (mul_nonneg ht.1 h)
    · exact (min_le_left ..).trans (by simpa using mul_le_mul_of_nonpos_right ht.2 h)

lemma Legal.start {p : Panel} (h : Legal p) (s) : p.start s ∈ D := by
  obtain ⟨i,hi⟩ : ∃ i, min (p.d 0) 0 = p.off i 0 := by
    rw [min_def]
    split
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  obtain ⟨t,ht,he⟩ : ∃ t ∈ D, min (p.v 0) 0 = t * p.v 0 := by
    rw [min_def]
    split
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,(one_mul _).symm⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,(zero_mul _).symm⟩
  rw [Panel.start, hi, he]
  exact h s i t ht

lemma slides (p : Panel) (i) :
    Frame.Slides (p.frame false i) (p.frame true i) (p.start false) (p.start true)
      (sp (p.w true) - sp (p.w false)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t
    simp only [Frame.lag, pt, Pi.add_apply, start]
    abel
  · intro t
    ext
    simp only [Frame.y, pt, sp, Pi.add_apply, Pi.sub_apply]
    abel

variable [Freq]

structure Test (r : Hy ℝ) (p : Hy Panel) : Prop where
  legal : Ev p.Legal
  long : 1 ≺ₛ N * ‖p.v‖
  len : ‖p.v‖ ≺ₛ r/N
  offset : ‖p.d‖ ≺ₛ r/N
  near (s : Bool) : ‖p.w s - p.w false‖ ≺ₛ δ

variable {p : Hy Panel} {r : Hy ℝ}

lemma unit {t : Hy ℝ} (ht : Ev (t ∈ D)) : t ≲ₛ 1 :=
  .of_le (ev_and.mp ht).1 (ev_and.mp ht).2

lemma low (x : Hy ℝ) : min x 0 ≲ₛ x := by
  by_cases h : Ev (x ≤ 0)
  · vgrow [h.mono (fun h => min_eq_left h)]
  · vgrow [(ev_not.mpr h).mono (fun h => min_eq_right (not_le.mp h).le)]

lemma Test.valid (h : Test r p) (hr : r ≲ₛ δ*N) (s i : Bool) :
    Frame.Valid (p.frame s i) (p.start s) r := by
  have b : ‖p.off i‖ ≲ₛ ‖p.d‖ := by
    cases i
    · change ‖(0:Z)‖ ≲ₛ _
      vgrow []
    · exact .rfl
  refine ⟨h.legal.mono (fun h => h.start s), h.legal.mono (fun h => h s i),
    .of_forall (fun _ => forward p s i), h.long, ?_, ?_⟩
  · intro t ht
    have e : Ev ((p.frame s i).lag (p.start s) t =
        p.off i 0 + t * p.v 0 - min (p.d 0) 0 - min (p.v 0) 0) := by
      simp only [Frame.lag, pt, start, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact .of_forall (by intro; abel)
    vgrow [e, h.len, h.offset, b, unit ht, low (p.d 0), low (p.v 0)]
  · intro t ht
    let x : Hy Z := (p.frame s i).pt t
    have e : Ev (x - p.w false = (p.w s - p.w false) + p.off i + t • p.v) :=
      .of_forall (by intro; rw [show x = _ from pt p s i t]; abel)
    have hz : ‖x-p.w false‖ ≺ₛ δ := by
      vgrow [e,h.near s,b,h.offset,h.len,unit ht,hr,slack]
    change Ev (‖(x 0 - p.w false 0, sp x - sp (p.w false))‖ ≤ δ)
    vgrow [hz,slack,time_gap x (p.w false),sp_gap x (p.w false)]

def trace (p : Panel) (f : Z → ℝ) (i s : Bool) (t : ℝ) :=
  f ((p.frame s i).pt t)

variable {X : Indices} {I L : Type} [Fintype I]

structure Result (F : Hy (L → Z → ℝ)) (p : Hy Panel) : Prop where
  single (j : L) : Parallel (p.trace (F j) false)
  pair (i j : L) : Parallel (fun b t => p.trace (F i) false b t * p.trace (F j) true b t)

def clip (p : Panel) (s : Sys I X) (n M : ℝ) (b i : Bool) :=
  track s n M (p.frame b i) (p.start b)

variable {s : Hy (Sys I X)} {q : Hy (Spectrum I)} {Q : Hy (Query I)}
variable {u u' : Hy (ℝ → FSeq 3 I)} {M : Hy ℝ}

lemma result [Later] [SmoothFastAPI] [TargetAPI]
    (hq : Model s q) (h : MeasuredWave s q Q u u') (hr : Ready s u M r) (hp : Test r p)
    (one : ∀ (b : Bool) (i : Label X), Ev (let x := mean (p.clip s N M b false i)
      FinSupp x → x ∈ Q.one))
    (two : ∀ (b : Bool) (i j : Label X),
      Ev (let x := duo (p.clip s N M b false i) (p.clip s N M b true j)
        FinSupp x → x ∈ Q.two)) :
    Result (s.readout N u) p := by
  have ha := fun b => (hp.valid hr.limit b false).start
  have t := fun b i => hr.take (hp.valid hr.limit b i)
  refine ⟨fun j => ?_, fun i j => ?_⟩
  · have z (b) : ∫ t in (0:ℝ)..1, p.trace (s.readout N u j) false b t ≺ₛ 1 :=
      single h (ha b) (t b false j) (filter_all _i =>
        (¡(one b j)) (¡((t b false j).clip)).mean_fin)
    unfold Parallel
    fgrow [z false,z true]
  have g := fun b => (show Ev _ from filter_all _i =>
    (¡(two b i j)) ((¡((t b false i).clip)).outer ¡((t b true j).clip)).mean_fin)
  refine similar hq h (ha false) (ha true) ?_ ?_ (t false false i) (t false true j) (g false)
    (t true false i) (t true true j) (g true)
    (.of_forall ((p.slides _).track s N M i)) (.of_forall ((p.slides _).track s N M j))
  · simp only [start, add_sub_add_right_eq_sub]
    vgrow [hp.near true, slack, time_gap (p.w true) (p.w false)]
  · vgrow [hp.near true, slack, sp_gap (p.w true) (p.w false)]

/-! ## Moving to a net point -/

structure Step (p p' : Hy Panel) (k : Hy (Λ 3)) : Prop where
  w (b : Bool) : ‖p.w b + period k - p'.w b‖ ≲ₛ grain
  v : ‖p.v - p'.v‖ ≲ₛ grain
  d : ‖p.d - p'.d‖ ≲ₛ grain

variable {p' : Hy Panel} {k : Hy (Λ 3)}

lemma Step.test (e : Step p p' k) (h : Test r p) (hp : Ev p'.Legal) (hr : 1 ≺ₛ r) :
    Test r p' := by
  have g : N * grain ≺ₛ 1 := by unfold grain; fgrow [Freeze.pace]
  have b : ‖p'.v‖ ≐ₛ ‖p.v‖ := by
    vgrow [e.v,h.long,g,Ev.of_forall (sub_add_cancel p.v p'.v),Ev.of_forall (sub_sub_cancel p.v p'.v)]
  refine ⟨hp, by vgrow [b,h.long], by vgrow [b,h.len], ?_, fun s => ?_⟩
  · vgrow [e.d,h.offset,hr,g,Freeze.pace,Ev.of_forall (sub_sub_cancel p.d p'.d)]
  · have z : Ev (p'.w s - p'.w false = (p.w s - p.w false)
        - (p.w s + period k - p'.w s) + (p.w false + period k - p'.w false)) :=
      .of_forall (by intro; abel)
    vgrow [e.w s,e.w false,h.near s,z,g,slack,Freeze.pace]

omit [Freq] in
lemma safe (p : Panel) (hp : p.Legal) (s i : Bool) (t : ℝ) (ht : t ∈ D) :
    (p.frame s i).pt t ∈ domain :=
  hp s i t ht

variable {f : Hy (Z → ℝ)}

lemma mild (h : Ev p.Legal) (hf : Signal f) (i : Bool) :
    Mild (p.trace f i) where
  cont s := filter_all _i => (¡(hf.cont)).comp
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn) ((¡h) s i)
  bound s t ht := hf.bound _ (filter_all _i => safe p ¡h s i t ¡ht)

lemma Step.trace (e : Step p p' k) (h : Ev p.Legal) (h' : Ev p'.Legal)
    (hf : Robust f) (i b : Bool) (t : Hy ℝ) (ht : Ev (t ∈ D)) :
    p.trace f i b t - p'.trace f i b t ≺ₛ 1 := by
  let x : Hy Z := (p.frame b i).pt t
  let y : Hy Z := (p'.frame b i).pt t
  have hx : Ev (x + period k ∈ domain) := by
    simp only [domain,period,mem_ofPred_eq,Pi.add_apply,Fin.cons_zero,add_zero]
    exact filter_all _i => safe p ¡h b i t ¡ht
  have d : ‖p.off i - p'.off i‖ ≲ₛ grain := by
    cases i
    · simp only [off,Bool.cond_false,sub_self]; vgrow []
    · exact e.d
  have z : Ev (x + period k - y = (p.w b + period k - p'.w b)
      + (p.off i - p'.off i) + t • (p.v - p'.v)) :=
    .of_forall (by intro; simp only [x,y,pt,smul_sub]; abel)
  have g : ‖x + period k - y‖ ≲ₛ grain := by vgrow [z,e.w b,d,e.v,unit ht]
  have a := hf.forgiving hx (filter_all _i => safe p' ¡h' b i t ¡ht) g
  change f x - f y ≺ₛ 1
  fgrow [a,hf.per.mono (fun h => congrArg (· - f y) (h x k))]

lemma transfer {f g : Couple} (m : Mild f) (m' : Mild g) (h : Parallel g)
    (e : ∀ b (t : Hy ℝ), Ev (t ∈ D) → f b t - g b t ≺ₛ 1) : Parallel f :=
  h.approx h m' m' m (a := 0) (by fgrow [])
    (fun b t ht => by simpa only [zero_mul,sub_zero] using e b t ht)

variable {F : Hy (L → Z → ℝ)}

lemma Step.transfer_result (e : Step p p' k) (h : Ev p.Legal) (h' : Ev p'.Legal)
    (hf : ∀ i, Robust (F i)) (hr : Result F p') :
    Result F p := by
  have m := fun i => mild h (hf i).toSignal
  have m' := fun i => mild h' (hf i).toSignal
  have g := fun i => e.trace h h' (hf i)
  refine ⟨fun i => transfer (m i _) (m' i _) (hr.single i) (g i _), fun i j =>
    transfer ((m i _).mul (m j _)) ((m' i _).mul (m' j _)) (hr.pair i j) fun b t ht => ?_⟩
  simp only [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d by intros; ring]
  fgrow [g i false b t ht, g j true b t ht, (m i false).bound b t ht, (m' j true).bound b t ht]

def region : Set Panel := {p | p.Legal ∧ ‖p‖ ≤ 2}

def shift (p : Panel) (k : Λ 3) : Panel :=
  (fun s => p.w s + period k, p.v, p.d)

omit [Freq] in
lemma Legal.shift {p : Panel} (h : Legal p) (hd : ‖p.d‖ ≤ 2) (hv : ‖p.v‖ ≤ 2)
    (hw : ‖p.w true - p.w false‖ ≤ 1) :
    ∃ k, p.shift k ∈ region := by
  obtain ⟨k, hk⟩ := exists_norm_add_grid_le (sp (p.w false))
  have ht : p.w false 0 ∈ D := by
    simpa [off,domain] using h false false 0 ⟨le_rfl,zero_le_one⟩
  have b : ‖p.w false + period k‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    cases i using Fin.cases with
    | zero =>
      simpa [period,abs_of_nonneg ht.1] using ht.2
    | succ i =>
      simpa [period, sp] using ((norm_le_pi_norm _ i).trans hk).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  refine ⟨k, ?_, max_le ?_ (max_le hv hd)⟩
  · intro s i t ht
    change (p.w s + period k + p.off i + t • p.v) 0 ∈ D
    simpa [period,domain] using h s i t ht
  · refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr ?_
    intro s
    cases s
    · exact b.trans (by norm_num)
    · change ‖p.w true + period k‖ ≤ _
      rw [← sub_add_cancel (p.w true) (p.w false), add_assoc]
      exact (norm_add_le ..).trans ((add_le_add hw b).trans (by norm_num))

open Packing

lemma Test.shift (h : Test r p) (hr : r ≲ₛ δ*N) :
    ∃ k : Hy (Λ 3), Ev (p.shift k ∈ region) := by
  have hd : Ev (‖p.d‖ ≤ 2) := by vgrow [hr,h.offset,slack]
  have hv : Ev (‖p.v‖ ≤ 2) := by vgrow [hr,h.len,slack]
  have hw : Ev (‖p.w true - p.w false‖ ≤ 1) := by vgrow [h.near true,slack]
  exact ev_exists.mp (filter_all _i => (¡(h.legal)).shift ¡hd ¡hv ¡hw)

lemma extend {S : Hy (Finset Panel)} (mesh : Ev (Mesh region grain S))
    (hr : 1 ≺ₛ r) (hR : r ≲ₛ δ*N) (hf : ∀ i, Robust (F i))
    (out : ∀ p : Hy Panel, Ev (p ∈ S) → Test r p → Result F p)
    (hp : Test r p) :
    Result F p := by
  obtain ⟨k,hk⟩ := hp.shift hR
  obtain ⟨q,hq⟩ := ev_exists.mp (filter_all _i => (¡mesh).cover _ ¡hk)
  obtain ⟨hq,d⟩ := ev_and.mp hq
  have l : Ev q.Legal := filter_all _i => ((¡mesh).sub ¡hq).1
  let z : Hy Panel := p.shift k - q
  have b : ‖z‖ ≲ₛ grain :=
    .of_le (.of_forall (norm_nonneg _)) (d.mono fun h => by rw [dist_eq_norm] at h; exact h.le)
  have w (i : Bool) : ‖z.1 i‖ ≲ₛ grain := by vgrow [b,Ev.of_forall (norm_le_pi_norm z.1 i)]
  have e : Step p q k :=
    ⟨w, show ‖z.2.1‖ ≲ₛ grain by vgrow [b], show ‖z.2.2‖ ≲ₛ grain by vgrow [b]⟩
  exact e.transfer_result hp.legal l hf (out q hq (e.test hp l hr))

/-! ## Back to short segments -/

def form (z z' v d : Z) : Panel := (fun b => cond b z' z, v, d)

omit [Freq] in
lemma main_pt (z z' v d : Z) (b : Bool) (t : ℝ) :
    ((form z z' v d).frame b false).pt t = cond b z' z + t • v := by
  rw [pt,off,Bool.cond_false,add_zero]; rfl

omit [Freq] in
lemma off_pt (z z' v d : Z) (b : Bool) (t : ℝ) :
    ((form z z' v d).frame b true).pt t = cond b z' z + t • v + d := by
  rw [pt,add_right_comm]; rfl

lemma test {z z' v d : Hy Z} (hr : 1 ≺ₛ r) (h : Short.Test (Real.sqrt r) z z' v d) :
    Test r (form z z' v d) := by
  refine ⟨?_, h.long, ?_, ?_, ?_⟩
  · filter_upwards [h.here, h.there, h.here', h.there'] with _ a b c e
    intro s i
    cases i
    · rw [off,Bool.cond_false,add_zero]
      cases s
      · exact a
      · exact b
    · cases s
      · exact c
      · exact e
  · change ‖v‖ ≺ₛ _
    vgrow [hr,h.len,Freeze.pace]
  · change ‖d‖ ≺ₛ _
    vgrow [hr,h.offset,Freeze.pace]
  · intro s
    cases s
    · simp only [sub_self, norm_zero]
      vgrow [slack]
    · change ‖z'-z‖ ≺ₛ _
      unfold tolerance
      fgrow [h.near, Freeze.pace]

lemma quality (hr : 1 ≺ₛ r) (hf : ∀ i, Robust (F i))
    (out : ∀ p : Hy Panel, Test r p → Result F p) :
    Quality (Real.sqrt r) F where
  signal j := (hf j).toSignal
  single j := by
    intro z z' v h
    have a := (out _ (test hr h)).single j
    simp only [Parallel,trace,main_pt] at a
    exact a
  pair i j := by
    intro z z' v d h
    have a := (out _ (test hr h)).pair i j
    simp only [Parallel,trace,main_pt,off_pt] at a
    exact a

/-! ## Queries -/

variable {S : Hy (Finset Panel)}

omit [Freq] in
lemma radius : ∀ y ∈ region, dist y 0 ≤ 2 := by
  simpa using (fun _ h => h.2 : ∀ y ∈ region, ‖y‖ ≤ 2)

lemma net : ∃ S : Hy (Finset Panel), Ev (Mesh region grain S) :=
  ev_exists.mp (filter_all _i => exists_mesh ¡(Freq.huge.rpow_pos _) (by norm_num) radius)

lemma count (h : Ev (Mesh region grain S)) :
    Nat.cast S.card ≲[poly] 1 := by
  have b : 1 + 2*2/grain ≲[poly] 1 := by
    have g : Tame grain := Freq.tame.rpow_posBase Freq.huge.pos _
    fgrow [g]
  exact (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
    (h.mono fun h => h.card_le (by norm_num) radius)).trans
    (by simpa only [one_pow] using b.pow (Module.finrank ℝ Panel))

lemma log_small {x : Hy ℝ} (hx : Ev (1 ≤ x)) (h : x ≲[poly] 1) :
    Real.log x ≲ₛ 1 := by
  obtain ⟨d,hd,a⟩ := Freq.huge.bound_poly_iff.mp h
  obtain ⟨c,hc⟩ := std_zero_iff.mp hd
  have e : Ev (Real.log x ≤ c * Real.log N) := by
    filter_upwards [hx,a,hc,Freq.huge.pos] with _ hx a hc hn
    have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [← Real.log_rpow hn]
    apply Real.log_le_log xp
    simpa only [abs_of_pos xp,hc,abs_one,mul_one] using a
  exact (Budget.Bound.of_le (hx.mono fun h => Real.log_nonneg h) e).trans (by
    fgrow [show Real.log N ≲ₛ 1 from Freq.huge.log_subpow])

section
variable {J α : Type} [Fintype L] {S : Hy (Finset α)} {p : Hy α}

open Classical in
@[expose] public def sample (S : Finset α) (n : ℝ) (f : α → ℕ → L → Arr J) : Finset (Arr J) :=
  ((S ×ˢ (Finset.range (⌊n⌋₊+1) ×ˢ Finset.univ)).image
    (fun x => f x.1 x.2.1 x.2.2)).filter FinSupp

omit [Freq] in
public lemma sample_fin (S : Finset α) (n : ℝ) (f : α → ℕ → L → Arr J) :
    ∀ a ∈ sample S n f, FinSupp a := by
  classical
  exact fun _ h => (Finset.mem_filter.mp h).2

public lemma sample_cost (h : Nat.cast S.card ≲[poly] 1) (f : Hy (α → ℕ → L → Arr J)) :
    Real.log ((sample S N f).card + 2) ≲ₛ 1 := by
  classical
  have b : Ev (Nat.cast (sample S N f).card ≤
      Nat.cast S.card * ((⌊N⌋₊ + 1 : ℝ) * Fintype.card L)) := by
    refine .of_forall ?_
    intro
    norm_cast
    unfold sample
    exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (by simp))
  apply log_small (.of_forall ((by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  fgrow [h,b,Freq.tame,Freq.huge.pos.mono (fun h => Nat.floor_le h.le),
    Ev.of_forall (Nat.cast_nonneg (α := ℝ) (sample S N f).card),
    Ev.of_forall (Nat.cast_nonneg (α := ℝ) ⌊N⌋₊)]

public lemma sample_ask {m : Hy ℕ} (hp : Ev (p ∈ S)) (hm : Width (Nat.cast m))
    (f : Hy (α → ℕ → L → Arr J)) (i : L) :
    Ev (FinSupp (f p m i) → f p m i ∈ sample S N f) := by
  classical
  have b : Ev (Nat.cast m ≤ N) := by vgrow [hm.bound,Freeze.pace]
  filter_upwards [hp,b] with _ hp b
  intro hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,m,i),?_,rfl⟩,hx⟩
  simp [hp,Nat.le_floor b]

end

def sheet (S : Finset Panel) (s : Sys I X) (n : ℝ) : Query I where
  rows
    | 0 => sample S n fun p m (i : Bool × Label X) => mean (p.clip s n m i.1 false i.2)
    | 1 => sample S n fun p m (i : Bool × Label X × Label X) =>
        duo (p.clip s n m i.1 false i.2.1) (p.clip s n m i.1 true i.2.2)
    | _+2 => ∅

lemma cheap (h : Ev (Mesh region grain S)) : CheapQuery (sheet S s N) where
  fin
    | 0 => .of_forall (sample_fin _ _ _)
    | 1 => .of_forall (sample_fin _ _ _)
    | _+2 => .of_forall fun _ h => False.elim (Finset.notMem_empty _ h)
  card
    | 0 => sample_cost (count h) _
    | 1 => sample_cost (count h) _
    | _+2 => .const (Real.log (↑(0 : ℕ) + 2))

lemma success [Later] [SmoothFastAPI] [TargetAPI] [VertexAPI] [QTAPI]
    (hs : Good s) (hq : Model s q) (hm : Ev (Mesh region grain S))
    (h : MeasuredWave s q (sheet S s N) u u') :
    Moments s u := by
  obtain ⟨m,r,hr⟩ := ready hs ⟨h.deriv,h.wave,h.diff⟩ h.real
  refine ⟨Real.sqrt r, hr.pos.mono (fun h => Real.sqrt_pos.2 h), by vgrow [hr.long,hr.pos],
    quality hr.long hr.robust (fun p hp => extend hm hr.long hr.limit hr.robust ?_ hp)⟩
  intro p hmem hp
  refine result hq h hr hp ?_ ?_
  · intro b i
    exact sample_ask hmem hr.width
      (L := Bool × Label X) (fun p m l => mean (p.clip s N m l.1 false l.2)) (b,i)
  · intro b i j
    exact sample_ask hmem hr.width (L := Bool × Label X × Label X)
      (fun p m l => duo (p.clip s N m l.1 false l.2.1) (p.clip s N m l.1 true l.2.2)) (b,i,j)

end Panel

public theorem waveMoment [SmoothFastAPI] [TargetAPI] [VertexAPI] [QTAPI] : WaveMomentAPI where
  averages hs hq := by
    obtain ⟨_,hm⟩ := Panel.net
    exact ⟨_, Panel.cheap hm, Panel.success hs hq hm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Short.waveMoment

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short
