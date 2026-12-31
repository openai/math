module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.InteriorCamera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.InteriorNorms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad

/-!
# Launch: encoding and decoding

Build the interior service of Vu from a stable plant. Here the assumptions
about the plant are:

* soundness and stability;
* accurate and aligned stock (on the camera side: prototype estimates);
* equation lifting. The camera takes plant paths to normalized metric fields
  and drifts; given local settings this gives complete solutions. We assume
  the settings can be chosen so the equation holds as specified along
  launched paths. This last assumption remains to be verified using the
  specific plant hardware and program.

Encoding of launch data is in the tangent bundle of metric coordinates,
then subtracting the prototype state. The energy tolerance is met by
elementary composition estimates with ample precision to spare. There are
high derivatives with polynomial losses, but through output order the
comparison errors are uniformly small.

`Seamed`, `Lift`, `decoded` are defined with an open itinerary: a list
n(k) of absolute cycles for the charts, with a path indexed by relative
cycle number k. Likewise, the uniform encoding estimate (`encodes`)
just refers to the germ used for launch. For the application below with
the moving calendar, we use a straight itinerary starting at a given
cycle, and the tail of a path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Camera

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open PDE EAlg.Reduced
open Plant (Path Input)
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "Z" => V 10
local notation "M" => Mat 4 4
local notation "order" => Merger.reserve Target.r

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : Camera} {s : Plant P} {n i k : ℕ} {p : Path} {x : X} {y : Y}

/-! ## Decode a path -/

def tube (c : Camera) : Set X := {x | -c.o < x 0 ∧ sp x ∈ disk}

def decoded (c : Camera) (n : ℕ → ℕ) (p : Path) (S : X → Ein.Settings) : Solution where
  u := decode ∘ c.stitched n p
  c := c.drift n p
  S := S

structure Lift [BiGauge] (c : Camera) (n : ℕ → ℕ) (p : Path) (lam : ℝ)
    (S : X → Ein.Settings) : Prop where
  smooth : ContDiffOn ℝ ∞ S c.tube
  eq : ∀ x ∈ c.tube, x 0 < c.o ∨ 0.124 ≤ rad (sp x) → S x = BiGauge.i x
  equation : let g := (c.decoded n p S).phys
    ∀ x ∈ c.tube, (0.124 ≤ rad (sp x) ∨
      (∀ y ∈ c.tube, y 0 ∈ Ioo 0 (x 0 - c.o) →
        rad (sp y) ≤ 0.1303 → Ein.C S g y = 0)) →
    Ein.F S g x + (2 * lam) • g x = 0

structure Paired (c : Camera) (s : Plant P) : Prop where
  timing : c.Timing
  period : s.T = c.T
  margin : s.o = c.o
  idle : ∀ y ∈ disk, s.χ y = 1

structure Seamed (c : Camera) (n : ℕ → ℕ) (p : Path) : Prop where
  reg : ∀ k, Regular c.I (p.w k)
  seam : c.Seam disk (c.frame n p)

/-- Seam-matched and small deviation path. (A zero path can also be used
as fallback, with exactly the same decoding.) -/
structure Loose (c : Camera) (s : Plant P) (n : ℕ) (p : Path) : Prop
    extends Seamed c (n + ·) (p.tail n) where
  small : ∀ i, n ≤ i → ∀ x ∈ slab c.J, jnorm (s.j - 3) (p.w i) x ≤ s.ε i ^ 8
  high : ∀ m, ∃ d : ℕ, ∀ᶠ i in atTop, ∀ x ∈ slab c.J,
    jnorm m (p.w i) x ≤ (s.ε i ^ d)⁻¹

lemma disk_open : IsOpen disk := isOpen_lt continuous_rad continuous_const

lemma input_open : IsOpen inputDisk := isOpen_lt continuous_rad continuous_const

lemma disk_sub : disk ⊆ inputDisk :=
  fun _ hy => lt_trans hy (show (0.1304 : ℝ) < 0.1306 by norm_num)

lemma radius (hy : y ∈ inputDisk) : rad y ≤ 0.132 :=
  (lt_trans hy (show (0.1306 : ℝ) < 0.132 by norm_num)).le

lemma Paired.I (h : c.Paired s) : s.I = c.I := by
  rw [Plant.I, h.period, h.margin]; rfl

lemma Paired.J (h : c.Paired s) : s.J = c.J := by
  rw [Plant.J, h.period, h.margin]; rfl

lemma Paired.loose (h : c.Paired s) {z} (hl : s.Launched n z p) : c.Loose s n p where
  reg k := h.I ▸ (hl.solves _ (Nat.le_add_right n k)).regular
  seam := c.frame_tail_seam fun i hi y hy => by
    rw [← h.period]
    exact hl.glue i hi y ((disk_open.eventually_mem hy).mono fun y => h.idle y)
  small := h.J ▸ hl.small
  high := h.J ▸ hl.high

lemma loose_zero : c.Loose s n ⟨0, 0⟩ where
  reg _ := reg_zero _
  seam := c.frame_tail_seam fun _ _ _ _ => EventuallyEq.rfl
  small i _ x _ := jnorm_zero_fun.le.trans (by positivity)
  high _ := ⟨0, .of_forall fun _ _ _ => jnorm_zero_fun.le.trans (by simp)⟩

lemma Seamed.germ {n : ℕ → ℕ} (l : c.Seamed n p) (h : c.Timing) (a : c.Here k (x 0))
    (hx : sp x ∈ disk) :
    c.stitched n p =ᶠ[𝓝 x] c.frame n p k :=
  h.germ l.seam hx a.covers

lemma Warm.plate (hu : c.Warm n) (hx : x ∈ c.region) :
    ContDiffAt ℝ ∞ (c.plate n) x :=
  (hu x hx).comp x (contDiffAt_id.add contDiffAt_const)

lemma Warm.still (hu : c.Warm n) {w : X → Z} (hw : Regular c.I w) (hx : x ∈ c.region) :
    ContDiffAt ℝ ∞ (c.still n w) x :=
  (hu.plate hx).add (hw.smooth.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx.1))

lemma Seamed.stitched {n : ℕ → ℕ} (l : c.Seamed n p) (h : c.Timing) (hu : c.Warm (n k))
    (a : c.Here k (x 0)) (hx : sp x ∈ disk) : ContDiffAt ℝ ∞ (c.stitched n p) x :=
  ((hu.still (l.reg k) (h.loc_region a (radius (disk_sub hx)))).comp x
    (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq (l.germ h a hx)

lemma smooth_decode {z : Z} {m : ℕ∞ω} : ContDiffAt ℝ m decode z :=
  decode_cd contDiffAt_id

lemma decode_cont {ι : Type} {l : Filter ι} {p : ι → Path} {p₀ : Path}
    {n : ℕ → ℕ} {m : ℕ} (h : c.Timing) (hu : ∀ i, c.Warm (n i))
    (w : ∀ j, c.Seamed n (p j)) (w₀ : c.Seamed n p₀)
    (ht : ∀ i,
      TendsCOn m l (fun j => (p j).w i) (p₀.w i) (slab (interior c.J))) :
    (∀ x ∈ c.tube, TendsCAt m l (fun j => decode ∘ c.stitched n (p j))
      (decode ∘ c.stitched n p₀) x) ∧
    ∀ t, TendsCAt m l (fun j => c.drift n (p j)) (c.drift n p₀) t := by
  have le := WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := ↑m))
  constructor
  · intro x hx
    apply TendsCAt.post _ smooth_decode
    apply h.glue_cont
      ((disk_open.preimage continuous_sp).eventually_mem hx.2)
      w₀.seam (.of_forall fun j => (w j).seam)
    intro k hk
    have a : c.Here k (x 0) := ⟨hk, hx.1⟩
    have b := (hu k).plate (h.loc_region a (radius (disk_sub hx.2)))
    exact (tendsCAt_id.sub tendsCAt_fixed).andThen
      ((b.of_le le).tendsCAt.add (ht k _ (h.loc a)))
  · intro t
    exact (drift_cont h (fun i => b_tendsto h (hu i)
      (.of_forall fun j => (w j).reg i) (w₀.reg i) (ht i)) t).of_le le

/-! ## Encoder -/

private def pack (m : M × M) : Z × Z := (encode m.1, fderiv ℝ encode m.1 m.2)
private def read (z : Z × Z) : M × M := (decode z.1, fderiv ℝ decode z.1 z.2)

private lemma smooth_encode {d : M} (hd : 0 < d 1 1) : ContDiffAt ℝ ∞ encode d :=
  encode_cd contDiffAt_id hd.ne'

private lemma smooth_pack {m : M × M} (hm : 0 < m.1 1 1) : ContDiffAt ℝ ∞ pack m :=
  ((smooth_encode hm).comp m contDiffAt_fst).prodMk
    ((((smooth_encode hm).fderiv_right (by simp)).comp m contDiffAt_fst).clm_apply contDiffAt_snd)

private lemma smooth_read {z} : ContDiffAt ℝ ∞ read z :=
  (smooth_decode.comp z contDiffAt_fst).prodMk
    (((smooth_decode.fderiv_right le_rfl).comp z contDiffAt_fst).clm_apply contDiffAt_snd)

private lemma pack_read (z) : pack (read z) = z := by
  refine Prod.ext (encode_decode _) ?_
  have h := (((smooth_encode (decode_pos z.1)).differentiableAt (by simp)).hasFDerivAt).comp z.1
    (smooth_decode.differentiableAt one_ne_zero).hasFDerivAt
  rw [show encode ∘ decode = id from funext encode_decode] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) z.2

private lemma pos_open : IsOpen {d : M | 0 < d 1 1} :=
  isOpen_lt continuous_const (continuous_apply_apply 1 1)

/-- The inverse differential on symmetric tensors, by considering a line. -/
private lemma read_pack (d e : M) (hd : d.IsSymm) (he : e.IsSymm) (hp : 0 < d 1 1) :
    read (pack (d, e)) = (d, e) := by
  refine Prod.ext (decode_encode hd hp) ?_
  let f (t : ℝ) := d + t • e
  have f0 : f 0 = d := by simp only [f, zero_smul, add_zero]
  have h : HasDerivAt f e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add d)
  have chain := (smooth_decode.differentiableAt one_ne_zero).hasFDerivAt.comp d
    ((smooth_encode hp).differentiableAt (by simp)).hasFDerivAt
  have chain' : HasDerivAt ((decode ∘ encode) ∘ f)
      (fderiv ℝ decode (encode d) (fderiv ℝ encode d e)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by rw [f0]; exact chain) h
  refine chain'.unique (h.congr_of_eventuallyEq ?_)
  have hf : 0 < f 0 1 1 := f0.symm ▸ hp
  exact (h.continuousAt.eventually (pos_open.eventually_mem hf)).mono
    fun t ht => decode_encode (hd.add (he.smul t)) ht

private def pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : X → E) (x : X) : E × E := (v x, pd 0 v x)

private lemma pair_decode {u : X → Z} (hu : ContDiffAt ℝ ∞ u x) :
    pair (decode ∘ u) x = read (pair u x) :=
  Prod.ext rfl (pd_comp (smooth_decode.differentiableAt one_ne_zero)
    (hu.differentiableAt (by simp)))

private def start (c : Camera) (n : ℕ) (y : Y) : Z × Z :=
  pair (c.plate n) (tx 0 y)

private def seed (c : Camera) (n : ℕ) (r : Request) (y : Y) : Z × Z :=
  pack (r.d y, r.e y) - start c n y

private def clip : Y → Y := clipRad 0.1304 0.1306

private lemma clip_eq (hy : y ∈ disk) : clip y = y :=
  clipRad_eq (by norm_num) (by norm_num) (by norm_num) (le_of_lt hy)

private lemma clip_mem (y) : clip y ∈ inputDisk := clipRad_lt (by norm_num) (by norm_num) y

private lemma clip_smooth : ContDiff ℝ ∞ clip :=
  contDiff_clipRad (by norm_num) (by norm_num) (by norm_num)

/-- Extend a Cauchy pair on the disk to periodic data. -/
@[no_expose] def clipped (v : Y → Z × Z) : State Z :=
  (fun y => (v (clip y)).1, fun y => (v (clip y)).2)

lemma clipped_eq (v) (hy : y ∈ disk) : ((clipped v).1 y, (clipped v).2 y) = v y := by
  change v (clip y) = v y
  rw [clip_eq hy]

/-- The input to the plant, using the prototype at seam n. -/
@[no_expose] def encoder (c : Camera) (n : ℕ) (r : Request) : Input where
  data := clipped (seed c n r)
  lam := r.lam

variable {r : Request}

lemma encoder_lam : (encoder c n r).lam = r.lam := by simp only [encoder]

lemma encoder_cont {ι : Type} {l : Filter ι} {r : ι → Request} {r₀ : Request}
    (hp : ∀ y ∈ inputDisk, 0 < r₀.d y 1 1)
    (hd : ∀ y ∈ inputDisk, Tendsto (fun j => (r j).d y) l (𝓝 (r₀.d y)))
    (he : ∀ y ∈ inputDisk, Tendsto (fun j => (r j).e y) l (𝓝 (r₀.e y))) :
    Tendsto (fun j => (encoder c n (r j)).data) l (𝓝 (encoder c n r₀).data) := by
  have g (y) : Tendsto (fun j => seed c n (r j) (clip y)) l (𝓝 (seed c n r₀ (clip y))) :=
    ((smooth_pack (hp _ (clip_mem y))).continuousAt.tendsto.comp
      ((hd _ (clip_mem y)).prodMk_nhds (he _ (clip_mem y)))).sub tendsto_const_nhds
  exact (tendsto_pi_nhds.mpr fun y => (g y).fst_nhds).prodMk_nhds
    (tendsto_pi_nhds.mpr fun y => (g y).snd_nhds)

private lemma slice_region (h : c.Timing) (hy : y ∈ inputDisk) :
    tx 0 y ∈ c.region :=
  ⟨h.sub (interior_subset (h.within le_rfl h.per.pos.le)), radius hy⟩

private lemma initial {n : ℕ → ℕ} {m : ℕ} [BaseStation] [BiSeries] [Scene]
    (l : c.Seamed n p) (h : c.Timing) (hu : c.Warm (n 0))
    (hr : Ready m r) (hp : ∀ y ∈ inputDisk, 0 < r.d y 1 1)
    (eq : state (p.w 0) 0 = (encoder c (n 0) r).data)
    (hy : y ∈ disk) :
    pair (decode ∘ c.stitched n p) (tx 0 y) = (r.d y, r.e y) := by
  have a : c.Here 0 ((tx 0 y) 0) := h.here_zero
  have ih := disk_sub hy
  refine (pair_decode (Seamed.stitched (k := 0) (x := tx 0 y) l h hu a hy)).trans ?_
  refine Eq.trans ?_ (read_pack _ _ (hr.d_symm y ih) (hr.e_symm y ih) (hp y ih))
  refine congrArg read ?_
  have g := l.germ h a hy
  have f : c.frame n p 0 = c.plate (n 0) + p.w 0 := by
    have hz : c.zv 0 = 0 := by simp [Console.zv]
    funext; rw [frame, hz, sub_zero]; rfl
  rw [f] at g
  have hx := slice_region h ih
  have e : pair (c.stitched n p) (tx 0 y) =
      start c (n 0) y + pair (p.w 0) (tx 0 y) :=
    Prod.ext g.self_of_nhds
      ((g.pd 0).self_of_nhds.trans (pd_add
        ((hu.plate hx).differentiableAt (by simp))
        (((l.reg 0).smooth.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx.1)).differentiableAt
          (by simp))))
  have e' : pair (p.w 0) (tx 0 y) = seed c (n 0) r (clip y) :=
    congrArg (fun d => (d.1 y, d.2 y)) eq
  rw [e, e', clip_eq hy, seed, add_sub_cancel]

lemma Lift.exact [BaseStation] [BiSeries] [Scene] [BiGauge] [svc : Service]
    {n : ℕ → ℕ} {S : X → Ein.Settings} {m : ℕ}
    (j : c.Lift n p r.lam S) (hm : Service.margin = c.o)
    (l : c.Seamed n p) (h : c.Timing) (hu : ∀ k, c.Warm (n k))
    (hr : Ready m r) (hp : ∀ y ∈ inputDisk, 0 < r.d y 1 1)
    (eq : state (p.w 0) 0 = (encoder c (n 0) r).data) :
    Exact r (c.decoded n p S) := by
  obtain ⟨margin, α, run⟩ := svc
  change margin = _ at hm
  subst margin
  let : Service := ⟨c.o, α, run⟩
  have init := fun y => initial (y := y) l h (hu _) hr hp eq
  refine ⟨?_, fun _ _ => decode_sym _, drift_cd h _ _, j.smooth,
    fun _ => drift_zero h _ _, j.eq,
    fun y hy => congrArg Prod.fst (init y hy), fun y hy => congrArg Prod.snd (init y hy),
    j.equation⟩
  intro x hx
  have a := h.here (x := x) hx.1
  exact (decode_cd (l.stitched h (hu _) a hx.2)).contDiffWithinAt

/-! ### Encoder estimates -/

open Metric

private lemma finite (m : ℕ) : (m : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (m : ℕ∞)))

/-- If d is close to the readout of the pair u, packing it gives
something close to u, with polynomial loss only in high jets of u. -/
private lemma pack_est (k : ℕ) (B : ℝ) :
    ∃ C > 0, ∃ r > 0, ∀ {y} {u : Y → Z × Z} {d : Y → M × M},
      ContDiffAt ℝ k u y → ContDiffAt ℝ k d y → ‖u y‖ ≤ B →
      ∀ {D}, 1 ≤ D → jnorm k u y ≤ D →
      ∀ {η}, η ≤ r → η ≤ 1 → jnorm k (d - read ∘ u) y ≤ η →
        0 < (d y).1 1 1 ∧ jnorm k (pack ∘ d - u) y ≤ C * D ^ k * η := by
  let tr (z : (Z × Z) × M × M) := read z.1 + z.2
  have htr (z) : ContDiffAt ℝ ∞ tr z :=
    (smooth_read.comp z contDiffAt_fst).add contDiffAt_snd
  have hp : IsOpen {z | 0 < (tr z).1 1 1} :=
    pos_open.preimage (continuous_iff_continuousAt.mpr fun z => (htr z).continuousAt.fst)
  have hb := isCompact_closedBall (0 : Z × Z) B
  obtain ⟨_, v, _, hv, hb', hv', sub⟩ := generalized_tube_lemma hb
    (isCompact_singleton (x := 0)) hp (by
      rintro ⟨z, w⟩ ⟨-, hw⟩
      obtain rfl := mem_singleton_iff.mp hw
      change 0 < (read z + 0).1 1 1
      rw [add_zero]
      exact decode_pos _)
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hv' (mem_singleton _)))
  let K := closedBall (0 : Z × Z) B ×ˢ closedBall (0 : M × M) r
  have safe (z) (hz : z ∈ K) : 0 < (tr z).1 1 1 :=
    sub ⟨hb' hz.1, hr' hz.2⟩
  obtain ⟨C, hC, lip⟩ := jet_lip (E := Y) (k := k) (Φ := pack ∘ tr)
    (hb.prod (isCompact_closedBall 0 r)) (fun z hz =>
      ((smooth_pack (safe z hz)).comp z (htr z)).of_le (by exact_mod_cast finite (k + 1)))
  refine ⟨C, hC, r, hr, ?_⟩
  intro y u d hu hd hy D hD uj η ηr η1 ej
  let e := d - read ∘ u
  have he : ContDiffAt ℝ k e y := hd.sub ((smooth_read.of_le (finite k)).comp y hu)
  let f x := (u x, e x)
  let g x := (u x, (0 : Y → M × M) x)
  have eq1 (x) : tr (f x) = d x := by
    change read (u x) + (d x - read (u x)) = _
    exact add_sub_cancel _ _
  have eq2 (x) : tr (g x) = read (u x) := add_zero (read (u x))
  have ub : u y ∈ closedBall 0 B := mem_closedBall_zero_iff.mpr hy
  have hy1 : f y ∈ K :=
    ⟨ub, mem_closedBall_zero_iff.mpr ((norm_le_jnorm k e y).trans (ej.trans ηr))⟩
  have hy2 : g y ∈ K := ⟨ub, mem_closedBall_self (x := (0 : M × M)) hr.le⟩
  refine ⟨eq1 y ▸ safe _ hy1, ?_⟩
  rw [← show (pack ∘ tr) ∘ f = pack ∘ d from funext fun x => congrArg pack (eq1 x)]
  have e2 : (pack ∘ tr) ∘ g = u :=
    funext fun x => (congrArg pack (eq2 x)).trans (pack_read _)
  conv_lhs => arg 2; rhs; rw [← e2]
  refine (lip (u := f) (v := g) (hu.prodMk he) (hu.prodMk contDiffAt_const) hy1 hy2 hD
    ((jnorm_prodMk hu he).le.trans (max_le uj (ej.trans (η1.trans hD))))
    ((jnorm_prodMk hu (show ContDiffAt ℝ k (0 : Y → M × M) y from contDiffAt_const)).le.trans
      (max_le uj (jnorm_zero_fun.le.trans (zero_le_one.trans hD))))).trans ?_
  have sub_eq : f - g = fun x => ((0 : Y → Z × Z) x, e x) :=
    funext fun _ => Prod.ext (sub_self _) (sub_zero _)
  rw [sub_eq,
    jnorm_prodMk (show ContDiffAt ℝ k (0 : Y → Z × Z) y from contDiffAt_const) he,
    jnorm_zero_fun, max_eq_right (jnorm_nonneg ..)]
  exact mul_le_mul_of_nonneg_left ej (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hD) k))

lemma clipped_est (k : ℕ) : ∃ C > 0, ∀ {v : Y → Z × Z} {η : ℝ},
    (∀ y ∈ inputDisk, ContDiffAt ℝ ∞ v y ∧ jnorm k v y ≤ η) →
      GoodState (clipped v) ∧ energy k (clipped v) ≤ C * η := by
  have per : IsPeriodic clip := isPeriodic_clipRad _ _
  have reg : Reg clip := ⟨per, clip_smooth⟩
  obtain ⟨D, hD, h⟩ := jet_bound compact_cell
    (fun _ _ => clip_smooth.contDiffAt.of_le (finite k))
  let C : ℝ := ↑k.factorial * max 1 D ^ k
  have hp : 0 < C :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos (lt_max_of_lt_left zero_lt_one) k)
  refine ⟨C + C, add_pos hp hp, ?_⟩
  intro v η hb
  have cd : ContDiff ℝ ∞ (v ∘ clip) := contDiff_iff_contDiffAt.mpr fun y =>
    (hb _ (clip_mem y)).1.comp y clip_smooth.contDiffAt
  have pb (y) : jnorm k (clipped v).1 y ≤ C * η ∧
      jnorm k (clipped v).2 y ≤ C * η := by
    refine max_le_iff.mp ((jnorm_prod (cd.contDiffAt.of_le (finite k))).symm.le.trans ?_)
    obtain ⟨hg, hj⟩ := hb _ (clip_mem y)
    have hy := (reg.per_jnorm.reduce y).symm.le.trans (h _ (norm_reduce_le y))
    refine (jnorm_comp (hg.of_le (finite k)) (clip_smooth.contDiffAt.of_le (finite k))).trans ?_
    unfold C
    rw [mul_right_comm]
    have hd : 0 < max 1 (jnorm k clip y) := lt_max_of_lt_left zero_lt_one
    have j := jnorm_nonneg k v (clip y)
    gcongr
  refine ⟨⟨per.comp (fun z => (v z).1), per.comp (fun z => (v z).2),
    cd.fst, cd.snd⟩, ?_⟩
  rw [energy, add_mul]
  exact add_le_add (spNorm_le_bound fun y => (pb y).1) (spNorm_le_bound fun y =>
    (jnorm_mono (Nat.sub_le ..)).trans (pb y).2)

/-! ## Uniform estimates at a single cycle -/

def Window (c : Camera) (i m : ℕ) (D : ℝ) : Prop :=
  ∀ x ∈ c.region, jnorm m c.U (x + c.zv i) ≤ D

lemma Window.plate {m D} (w : c.Window n m D) (hx : x ∈ c.region) :
    jnorm m (c.plate n) x ≤ D :=
  (jnorm_comp_add_right ..).le.trans (w _ hx)

private lemma start_cd (h : c.Timing) (hu : c.Warm n) (hy : y ∈ inputDisk) :
    ContDiffAt ℝ ∞ (start c n) y :=
  let hx := hu.plate (slice_region h hy)
  (hx.prodMk (hx.pd 0 (by simp))).comp y (contDiffAt_const.tx contDiffAt_id)

private lemma start_jet (h : c.Timing) (hu : c.Warm n) {m l D} (w : c.Window n m D)
    (hy : y ∈ inputDisk) (hle : l + 1 ≤ m) : jnorm l (start c n) y ≤ D := by
  have hx := hu.plate (slice_region h hy)
  have b := w.plate (slice_region h hy)
  have le : (l : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast finite (l + 1)
  refine (jnorm_slice ((hx.of_le (finite l)).prodMk (hx.pd 0 le))).trans ?_
  rw [jnorm_prodMk (hx.of_le (finite l)) (hx.pd 0 le)]
  exact (max_le (jnorm_mono (Nat.le_succ l)) (jnorm_pd (hx.of_le le) 0)).trans
    ((jnorm_mono hle).trans b)

/-- Local decoder estimate. The constant only depends on the
zeroth-order bound and the jet order. -/
lemma still_compare (m : ℕ) (B : ℝ) :
    ∃ C > 0, ∀ {c : Camera} {n} {w} {x},
      c.Warm n → Regular c.I w → x ∈ c.region →
      ‖c.plate n x‖ ≤ B → ‖w x‖ ≤ 1 →
      ∀ {D}, 1 ≤ D → jnorm m (c.plate n) x ≤ D → jnorm m w x ≤ D →
      jnorm m (decode ∘ c.still n w - decode ∘ c.plate n) x ≤ C * D ^ m * jnorm m w x := by
  obtain ⟨C, hC, lip⟩ := jet_lip (k := m) (E := X)
    (isCompact_closedBall 0 (B + 1)) (Φ := decode) (fun _ _ => smooth_decode)
  refine ⟨C * 2 ^ m, by positivity, ?_⟩
  intro c n w x hu hw hx ub wb D d uj' dj
  have cd := (hu.plate hx).of_le (finite m)
  have dd := (hw.smooth.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx.1)).of_le (finite m)
  have fd := (hu.still hw hx).of_le (finite m)
  have e : c.still n w - c.plate n = w := add_sub_cancel_left ..
  have fm : ‖c.still n w x‖ ≤ B + 1 := by
    rw [still]
    exact (norm_add_le ..).trans (add_le_add ub wb)
  have fj : jnorm m (c.still n w) x ≤ 2 * D := by
    rw [still, two_mul]
    exact (jnorm_add cd dd).trans (add_le_add uj' dj)
  have d2 : D ≤ 2 * D := le_mul_of_one_le_left (zero_le_one.trans d) one_le_two
  have diff := lip fd cd (mem_closedBall_zero_iff.mpr fm)
    (mem_closedBall_zero_iff.mpr (ub.trans (le_add_of_nonneg_right zero_le_one)))
    (d.trans d2) fj (uj'.trans d2)
  rw [e, mul_pow, ← mul_assoc C] at diff
  exact diff

open Scene

private lemma request_near [BaseStation] [BiSeries] [Scene] {m : ℕ}
    (base : ∀ y ∈ inputDisk, BiSeries.i m =ᶠ[𝓝 (tx 0 y)] decode ∘ c.plate n)
    (t : c.Timing) (hu : c.Warm n) (hr : Ready m r) (hy : y ∈ inputDisk) :
    let d := fun z => (r.d z, r.e z)
    ContDiffAt ℝ ∞ d y ∧ jnorm j0 (d - read ∘ start c n) y ≤ h m ^ q := by
  have eq (z) (hz : z ∈ inputDisk) : read (start c n z) = pair (BiSeries.i m) (tx 0 z) := by
    refine (pair_decode (hu.plate (slice_region t hz))).symm.trans ?_
    exact Prod.ext (base z hz).symm.self_of_nhds ((base z hz).symm.pd 0).self_of_nhds
  intro d
  have hd : ContDiffAt ℝ ∞ d y :=
    (hr.d_smooth.contDiffAt (input_open.mem_nhds hy)).prodMk
      (hr.e_smooth.contDiffAt (input_open.mem_nhds hy))
  refine ⟨hd, ?_⟩
  have he : ContDiffAt ℝ ∞ (d - read ∘ start c n) y :=
    hd.sub (smooth_read.comp y (start_cd t hu hy))
  rw [jnorm_prod (he.of_le (finite _))]
  apply max_le
  · refine (jnorm_congr ?_).le.trans (hr.d_close y hy)
    filter_upwards [input_open.mem_nhds hy] with z hz
    exact congrArg (fun a => r.d z - a.1) (eq _ hz)
  · refine (jnorm_congr ?_).le.trans (hr.e_close y hy)
    filter_upwards [input_open.mem_nhds hy] with z hz
    exact congrArg (fun a => r.e z - a.2) (eq _ hz)

/-- Uniform smallness sufficient to encode launch data. -/
def Encodes [Target] (j : ℕ) (B ε : ℝ) : Prop :=
  ∀ [BaseStation] [BiSeries] [Scene] {c : Camera} {m n : ℕ},
    c.Timing → c.Warm n → c.Window n order B → c.Window n (j + 1) ε⁻¹ →
    j0 = j → h m ^ q = ε ^ (j + 30) →
    (∀ y ∈ inputDisk, BiSeries.i m =ᶠ[𝓝 (tx 0 y)] decode ∘ c.plate n) →
    ∀ r, Ready m r →
      GoodState (encoder c n r).data ∧
      energy j (encoder c n r).data ≤ ε ^ 20 ∧
      |(encoder c n r).lam| ≤ ε ^ 20 ∧
      ∀ y ∈ inputDisk, 0 < r.d y 1 1

lemma encodes [Target] (j : ℕ) (B : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Encodes j B ε := by
  have εlim (d : ℕ) (hd : d ≠ 0) :
      Tendsto (fun ε => ε ^ d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, zero_pow hd] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) ((continuous_id.tendsto 0).pow d)
  obtain ⟨C, _, ρ, hρ, packBound⟩ := pack_est j B
  obtain ⟨D, _, clipBound⟩ := clipped_est j
  have slim := (εlim (j + 30) (by omega)).eventually (ge_mem_nhds hρ)
  have de := ((εlim 10 (by decide)).const_mul C).const_mul D
  rw [mul_zero, mul_zero] at de
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one), slim,
    de.eventually (ge_mem_nhds zero_lt_one)] with ε sm ρn dn
  intro _ _ _ c m n t hu lo main launch precision base r hr
  have info (y) (hy : y ∈ inputDisk) : 0 < r.d y 1 1 ∧
      ContDiffAt ℝ ∞ (seed c n r) y ∧ jnorm j (seed c n r) y ≤ C * ε ^ 30 := by
    obtain ⟨hd, hj⟩ := request_near base t hu hr hy
    rw [precision, launch] at hj
    have hs := start_cd t hu hy
    obtain ⟨hp, b⟩ := packBound (hs.of_le (finite _)) (hd.of_le (finite _))
      ((norm_le_jnorm 0 _ _).trans (start_jet t hu lo hy (by unfold Merger.reserve; omega)))
      ((one_le_inv₀ sm.1).mpr sm.2) (start_jet t hu main hy le_rfl)
      ρn (pow_le_one₀ sm.1.le sm.2) hj
    have hg : ContDiffAt ℝ ∞ pack (r.d y, r.e y) := smooth_pack hp
    have hz := (hg.comp y hd).sub hs
    refine ⟨hp, hz, b.trans_eq ?_⟩
    rw [mul_assoc, inv_pow, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ sm.1.ne')]
  obtain ⟨good, b⟩ := clipBound fun y hy => (info y hy).2
  refine ⟨good, b.trans ?_, hr.lam_small.trans ?_, fun y hy => (info y hy).1⟩
  · rw [show 30 = 10 + (20 : ℕ) from rfl, pow_add, ← mul_assoc C, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg sm.1.le _) dn
  · rw [precision]
    exact pow_le_pow_of_le_one sm.1.le sm.2 (by omega)

/-! ## Assumptions concerning prototype stock -/

variable [Target] [BaseStation] [BiSeries] [Scene]

/-- Stock compatible with the given parameters.

The launch order is the plant's wave order j, sufficiently high to allow
the indicated output order. Set ε=h^a, small enough to pay even for high
derivatives through order j+1. Set tolerance h^q = ε^(j+30).
We allow lower precision h^β for uncorrected scale readings.
-/
structure Stock (c : Camera) (s : Plant P) extends Paired c s where
  a : ℕ
  β : ℝ
  B : ℝ
  exponent : a ≠ 0
  rate : β ∈ Ioc 0 1
  bound : 1 ≤ B
  base : BaseStation.P = c.T
  proto : BiSeries.proto = decode ∘ c.U
  launch : j0 = s.j
  reserve : order ≤ s.j - 20
  precision : q = a * (s.j + 30)
  scale : ∀ i, s.ε i = h i ^ a
  late : Tendsto h atTop (𝓝[>] 0)
  warm : ∀ᶠ i in atTop, c.Warm i
  reading : ∀ᶠ i in atTop, |c.b i 0| ≤ h i ^ β
  low : ∀ᶠ i in atTop, c.Window i order B
  main : ∀ᶠ i in atTop, c.Window i (s.j + 1) (s.ε i)⁻¹
  high : ∀ m, ∃ d : ℕ, ∀ᶠ i in atTop, c.Window i m (h i ^ d)⁻¹

namespace Stock
open scoped RealArith

variable (t : Stock c s)
include t

lemma decode_plate (n : ℕ) : BiSeries.i n = decode ∘ c.plate n := by
  funext x
  rw [BiSeries.i, t.proto, t.base, add_comm]
  rfl

lemma small : ∀ᶠ i in atTop, h i ∈ Ioc (0 : ℝ) 1 :=
  t.late.eventually (Ioc_mem_nhdsGT zero_lt_one)

lemma εsmall : ∀ᶠ i in atTop, s.ε i ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [t.small] with i hi
  rw [t.scale]
  exact ⟨pow_pos hi.1 _, pow_le_one₀ hi.1.le hi.2⟩

lemma tolerance (n : ℕ) : h n ^ q = s.ε n ^ (s.j + 30) := by
  rw [t.precision, t.scale, pow_mul]

private lemma admit : ∀ᶠ n in atTop, ∀ r, Ready n r →
    s.Admits n (encoder c n r) ∧ ∀ y ∈ inputDisk, 0 < r.d y 1 1 := by
  have lim : Tendsto s.ε atTop (𝓝[>] 0) := by
    have hl := (t.late.mono_right nhdsWithin_le_nhds).pow t.a
    rw [zero_pow t.exponent] at hl
    exact tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [funext t.scale] using hl, t.εsmall.mono (fun _ hi => hi.1)⟩
  filter_upwards [lim.eventually (encodes s.j t.B), t.warm, t.low, t.main]
    with n h hu lo main r hr
  obtain ⟨good, b, lam, pos⟩ := h t.timing hu lo main t.launch (t.tolerance n)
    (by intro y hy; rw [t.decode_plate]) r hr
  exact ⟨⟨good, b, lam⟩, pos⟩

/-! ### Comparison estimates -/

private lemma compare (m : ℕ) :
    ∃ C > 0, ∀ {n k p}, c.Warm (n + k) → c.Window (n + k) order t.B →
      s.ε (n + k) ∈ Ioc (0 : ℝ) 1 → c.Loose s n p →
      ∀ {D η}, 1 ≤ D → η ≤ D → c.Window (n + k) m D →
      (∀ y ∈ slab c.J, jnorm m (p.w (n + k)) y ≤ η) →
      ∀ {x}, c.Here k (x 0) → sp x ∈ disk →
        jnorm m (decode ∘ c.stitched (n + ·) (p.tail n) - BiSeries.i n) x ≤ C * D ^ m * η := by
  obtain ⟨C, hC, cmp⟩ := still_compare m t.B
  refine ⟨C, hC, ?_⟩
  intro n k p hu b sm l D η d le uj wj x a hx
  have loc : x - c.zv k ∈ slab c.J := interior_subset (s := c.J) (t.timing.loc a)
  have reg := t.timing.loc_region a (radius (disk_sub hx))
  have wb : ‖p.w (n + k) (x - c.zv k)‖ ≤ 1 :=
    (norm_le_jnorm ..).trans
      ((l.small _ (Nat.le_add_right ..) _ loc).trans (pow_le_one₀ sm.1.le sm.2))
  have dj := wj _ loc
  have diff := cmp hu (l.reg k) reg ((norm_le_jnorm ..).trans (b.plate reg)) wb d
    (uj.plate reg) (dj.trans le)
  rw [sub_eq_add_neg x, ← jnorm_comp_add_right] at diff
  rw [t.decode_plate]
  refine (jnorm_congr ?_).le.trans (diff.trans
    (mul_le_mul_of_nonneg_left dj (by have := zero_le_one.trans d; positivity)))
  filter_upwards [l.germ t.timing a hx] with y hy
  change decode (c.stitched (n + ·) (p.tail n) y) - _ = _ - decode (c.U (y - c.zv k + c.zv (n + k)))
  rw [hy, c.align]
  rfl

private lemma εpow : ∀ᶠ i in atTop, s.ε i ^ 8 ≤ h i ^ t.β := by
  filter_upwards [t.small] with i hi
  rw [t.scale, ← pow_mul, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2
    (t.rate.2.trans (by exact_mod_cast (show 1 ≤ t.a * 8 by have := t.exponent; omega)))

private lemma absorb (C : ℝ) : ∀ᶠ i in atTop, C * h i ^ t.β ≤ h i ^ (t.β / 2) := by
  have p := half_pos t.rate.1
  have z := ((t.late.mono_right nhdsWithin_le_nhds).rpow_const (Or.inr p.le)).const_mul C
  rw [Real.zero_rpow p.ne', mul_zero] at z
  filter_upwards [t.small, z.eventually (ge_mem_nhds zero_lt_one)] with i hi hz
  have e : h i ^ t.β = h i ^ (t.β / 2) * h i ^ (t.β / 2) := by
    rw [← Real.rpow_add hi.1, add_halves]
  rw [e, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hi.1.le _) hz

private lemma close : ∃ N : ℕ, ∀ {n k p}, N ≤ n + k → c.Loose s n p →
    ∀ {x}, c.Here k (x 0) → sp x ∈ disk →
      ContDiffAt ℝ ∞ (decode ∘ c.stitched (n + ·) (p.tail n)) x ∧
      jnorm order (decode ∘ c.stitched (n + ·) (p.tail n) - BiSeries.i n) x ≤ h (n + k) ^ (t.β / 2) := by
  obtain ⟨C, hC, cmp⟩ := t.compare order
  obtain ⟨N, H⟩ := eventually_atTop.mp
    ((((t.warm.and t.low).and t.εsmall).and t.εpow).and (t.absorb (C * t.B ^ order)))
  refine ⟨N, ?_⟩
  intro n k p late l x a hx
  obtain ⟨⟨⟨⟨hu, b⟩, sm⟩, pw⟩, ab⟩ := H _ late
  have ord : order ≤ s.j - 3 := t.reserve.trans (by omega)
  have nn := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans t.bound) order)
  have e : s.ε (n + k) ^ 8 ≤ t.B := (pow_le_one₀ sm.1.le sm.2).trans t.bound
  have cmp' := cmp hu b sm l t.bound e b
    (fun _ hy => (jnorm_mono ord).trans (l.small _ (Nat.le_add_right ..) _ hy)) a hx
  exact ⟨decode_cd (l.stitched t.timing hu a hx),
    cmp'.trans ((mul_le_mul_of_nonneg_left pw nn).trans ab)⟩

private lemma drift_small (m : ℕ) : ∃ N : ℕ, ∀ {n k p}, N ≤ n + k → c.Loose s n p →
    ∀ {u}, c.Here k u →
      jnorm m (deriv (c.drift (n + ·) (p.tail n))) u ≤ h (n + k) ^ (t.β / 2) := by
  obtain ⟨C, hC, j⟩ := drift_jet t.timing m
  obtain ⟨N, H⟩ := eventually_atTop.mp
    (((t.warm.and t.reading).and t.εpow).and (t.absorb (C + C)))
  refine ⟨N, ?_⟩
  intro n k p late l u a
  obtain ⟨⟨⟨hu, b⟩, pw⟩, ab⟩ := H _ late
  have le := Nat.le_add_right n k
  have b' := b_bound t.timing hu (l.reg k)
    (fun _ hx => (norm_le_jnorm ..).trans (l.small _ le _ hx))
  have g := j c rfl (n + ·) (p.tail n) k _ (t.timing.sub (interior_subset (t.timing.phase a)))
  rw [sub_add_cancel] at g
  rw [add_mul, ← mul_add] at ab
  exact g.trans ((mul_le_mul_of_nonneg_left (b'.trans (add_le_add pw b)) hC.le).trans ab)

private lemma growth (m : ℕ) (l : c.Loose s n p) :
    ∃ D : ℕ, ∀ᶠ k in atTop, ∀ {x}, c.Here k (x 0) → sp x ∈ disk →
      jnorm m (decode ∘ c.stitched (n + ·) (p.tail n) - BiSeries.i n) x ≤ (h (n + k) ^ D)⁻¹ := by
  obtain ⟨C, _, cmp⟩ := t.compare m
  have cost : ∀ᶠ i in atTop, C ≤ (h i)⁻¹ := ((t.late.inv_tendsto_nhdsGT_zero).eventually
    (eventually_ge_atTop C))
  obtain ⟨u, ub⟩ := t.high m
  obtain ⟨v, vb⟩ := l.high m
  let d := max u (t.a * v)
  refine ⟨(1 + d * m) + d, ?_⟩
  have add : Tendsto (fun k => n + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
  filter_upwards [add.eventually
      ((((((t.warm.and t.low).and t.εsmall).and t.small).and ub).and vb).and cost)]
    with k ⟨⟨⟨⟨⟨⟨hu, b⟩, sm⟩, hi⟩, ju⟩, jv⟩, cst⟩ x a hx
  have one := (one_le_inv₀ (pow_pos hi.1 d)).mpr (pow_le_one₀ hi.1.le hi.2)
  have mono (r) (hr : r ≤ d) : (h (n + k) ^ r)⁻¹ ≤ (h (n + k) ^ d)⁻¹ :=
    inv_anti₀ (pow_pos hi.1 d) (pow_le_pow_of_le_one hi.1.le hi.2 hr)
  rw [t.scale, ← pow_mul] at jv
  refine (cmp hu b sm l one le_rfl
    (fun _ hz => (ju _ hz).trans (mono u (le_max_left ..)))
    (fun _ hz => (jv _ hz).trans (mono _ (le_max_right ..))) a hx).trans ?_
  rw [pow_add, pow_add, pow_one, pow_mul, mul_inv, mul_inv, inv_pow]
  have := pow_pos hi.1 d
  gcongr

/-! ## Service -/

private lemma shorter : c.o < BaseStation.P := by
  rw [t.base]
  rarith [t.timing.pos, t.timing.period]

private lemma here [Service] (hm : Service.margin = c.o) {u} (hu : u ∈ times k) :
    c.Here k u := by
  rw [times, t.base, hm] at hu
  split_ifs at hu with hz
  · subst k
    exact ⟨⟨.inl rfl, by simpa using hu.2⟩, hu.1⟩
  · have pos : 0 < c.T := t.base ▸ t.timing.pos.trans t.shorter
    exact ⟨⟨.inr hu.1, by simpa only [Nat.cast_add, Nat.cast_one] using hu.2⟩,
      (neg_neg_of_pos t.timing.pos).trans_le
        ((mul_nonneg (Nat.cast_nonneg _) pos.le).trans hu.1)⟩

variable [BiGauge]

theorem service [FiniteDimensional ℝ P] [PlantAPI]
    (sound : s.Sound) (stable : s.Stable)
    (lift : ∀ᶠ n in atTop, ∀ z p, s.Launched n z p → ∃ S, c.Lift (n + ·) (p.tail n) z.lam S) :
    ∃ _svc : Service, API := by
  -- Solvers on a tail; the values for earlier n won't matter.
  classical
  have : Nonempty Path := ⟨⟨0, 0⟩⟩
  let run := fun n => Classical.epsilon (s.Solver n)
  have good := (PlantAPI.solve s sound stable).mono
    (show ∀ n, (∃ r, s.Solver n r) → s.Solver n (run n) from fun _ => Classical.epsilon_spec)

  -- Use the returned path when launched, otherwise keep a zero path.
  have pick (n : ℕ) (z : Input) : ∃ p, c.Loose s n p ∧
      (s.Launched n z (run n z) → p = run n z) := by
    by_cases h : s.Launched n z (run n z)
    · exact ⟨_, t.toPaired.loose h, fun _ => rfl⟩
    · exact ⟨_, loose_zero, fun h' => (h h').elim⟩
  choose path loose matchRun using pick
  let pp (n : ℕ) (r : Request) := path n (encoder c n r)
  have loose' (n r) : c.Loose s n (pp n r) := loose _ _

  let track (n : ℕ) (r : Request) := (pp n r).tail n
  let setting (n : ℕ) (r : Request) := Classical.epsilon (c.Lift (n + ·) (track n r) r.lam)
  let svc : Service := ⟨c.o, t.β / 2, fun n r => c.decoded (n + ·) (track n r) (setting n r)⟩
  have tail : ∀ᶠ n in atTop, ∀ i, n ≤ i → c.Warm i :=
    eventually_forall_ge_atTop.mpr t.warm
  refine ⟨svc, t.timing.pos, t.shorter, half_pos t.rate.1, ?_,
    fun n r => ⟨drift_cd t.timing (n + ·) (track n r), fun _ => drift_zero t.timing (n + ·) (track n r)⟩,
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [t.admit, good, lift, tail] with n adm sol lift hu
    intro r hr
    obtain ⟨ha, hp⟩ := adm r hr
    have la := sol.solves _ ha
    have hl : s.Launched n (encoder c n r) (pp n r) := by
      unfold pp
      rw [matchRun _ _ la]
      exact la
    have j : c.Lift (n + ·) (track n r) r.lam (setting n r) :=
      Classical.epsilon_spec (lift _ _ hl)
    exact j.exact rfl (loose' n r).toSeamed t.timing (fun k => hu _ (Nat.le_add_right ..)) hr hp hl.data
  · intro j
    obtain ⟨N, H⟩ := t.drift_small j
    exact ⟨N, fun n _ late r _ hx => H late (loose' n r) (t.here rfl hx)⟩
  · obtain ⟨N, H⟩ := t.close
    exact ⟨N, fun n _ late r _ hx => H late (loose' n r) (t.here rfl hx.1) hx.2⟩
  · intro n r j
    obtain ⟨d, h⟩ := t.growth j (loose' n r)
    exact ⟨d, h.mono fun _ H _ hx => H (t.here rfl hx.1) hx.2⟩
  · filter_upwards [t.admit, good, tail] with n adm sol hu
    intro ι l r r₀ hr₀ hr lam d e
    refine decode_cont t.timing (fun k => hu _ (Nat.le_add_right ..))
      (fun j => (loose' n (r j)).toSeamed) (loose' n r₀).toSeamed ?_
    intro k x hx
    let i := n + k
    have hi : n ≤ i := Nat.le_add_right ..
    change TendsCAt _ _ (fun j => (pp n (r j)).w i) ((pp n r₀).w i) x
    rw [← t.toPaired.J] at hx
    obtain ⟨a, pos⟩ := adm _ hr₀
    have z := (sol.continuity l (fun j => encoder c n (r j)) _ a
      (hr.mono fun _ h => (adm _ h).1) (encoder_cont pos d e) lam i hi).2 x hx
    have he (v) (hv : Ready n v) : pp n v = run n (encoder c n v) :=
      matchRun _ _ (sol.solves _ (adm _ hv).1)
    rw [he _ hr₀]
    refine (z.of_le (Nat.cast_le.mpr t.reserve)).congr ?_ EventuallyEq.rfl
    filter_upwards [tendsto_fst.eventually hr] with y hy
    rw [he _ hy]

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Camera
