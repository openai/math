module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.CoefficientOperator
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.Propulsion.Joint
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.ValuationHistory.HistorySpaces
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketJourneySegments
import OAI.Analysis.Calculus.JetBounds.Interpolation


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CascadeTransport.Raw

open Analysis.AsymptoticField Set ParabolicEvolution PacketTravel
open scoped FastVector FastNormed

namespace Propulsion

/-! ## Time histories on the half-open leg -/

section

variable {l : Leg}

open Filter Topology in
/-- Clip a càdlàg datum to a leg, mapping on a closed region. -/
private theorem clipped_map {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    {f : ℝ → E} (hf : IsCad f) {S : Set E} (hS : IsClosed S)
    (hm : ∀ t ∈ l.spin, f t ∈ S) {g : E → F} (hg : ContinuousOn g S) {u : ℝ → F}
    (on : ∀ t ∈ l.spin, u t = g (f t)) (off : ∀ t ∉ l.spin, u t = 0) :
    IsCad u := by
  have pass {p : Filter ℝ} [NeBot p] (h : l.spin ∈ p) {z} (hz : Tendsto f p (𝓝 z)) :
      Tendsto u p (𝓝 (g z)) := by
    have m : ∀ᶠ t in p, f t ∈ S := mem_of_superset h (fun t ht => hm t ht)
    exact ((hg _ (hS.mem_of_tendsto hz m)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz, m⟩)).congr' (mem_of_superset h fun t ht => (on t ht).symm)
  apply IsCad.clip off
  · exact fun t ht h => (on t ht).symm ▸ pass h (hf.right t)
  · exact fun t _ h => (hf.left t).imp' g fun _ => pass h

/-! ## Snapshot on the leg -/

open CapsuleExposure

variable [Scale] [Params] {i m b : ℕ}

/-- Snapshot from history, re-indexed to the desired norms. -/
def load (r : Pod) (m b : ℕ) (x : Pond i) (t : ℝ) : Stock i m b :=
  (podData r t, (dial x t).regrade m b)

/-- In addition to `Room` we'll use pod readiness: `Sound` and
the bounds needed on each snapshot of pod data.
These are consequences just of `Sound` for sufficiently large raw scale. -/
structure Ready (i : ℕ) (r : Pod) (l : Leg) : Prop where
  sound : r.Sound (MemoryGeometry.Root.system i) l
  bounds : ∀ t ∈ l.spin, ‖podData r t‖ ≤ credit i ∧
    ‖r.arm t‖ ≤ (v i ^ 6)⁻¹ ∧ ‖r.center t‖ ≤ window i / 4096

variable {r : Pod}

-- Càdlàg extension of the snapshots. For the arm inverse
-- use continuity on the closed leg and clip.
private theorem load_leg (hr : Ready i r l) (x : Pond i) (m b : ℕ) :
    ∃ z : Cad (Stock i m b), ∀ t ∈ l.spin, z t = load r m b x t := by
  have inv : ContinuousOn (fun t => (r.arm t).inverse) l.span := by
    intro t ht
    have h := mat_isInvertible.mpr (hr.sound.det_pos t ht).ne'
    exact ((h.contDiffAt_map_inverse (n := 1)).continuousAt.comp
      hr.sound.arm_cont.continuousAt).continuousWithinAt
  have pod := (hr.sound.arm_cad.prod hr.sound.center_cad).prod <|
    (hr.sound.speed_cad.prod hr.sound.velocity_cad).prod (IsCad.indicator_Ico inv)
  have dial : IsCad fun t => (dial x t).regrade m b :=
    ((isCad_vapor x.1.1).prod ((isCad_sim _).prod x.1.2.2.2.1.isCad)).prod <|
      (SmTime.isCad_all x.2.2 m).prod <|
        (SmTime.isCad_all x.1.2.2.2.2 m).prod (x.2.1.isCad_all b)
  exact ⟨Cad.mk _ (pod.prod dial), fun t ht =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl (indicator_of_mem ht (fun t => (r.arm t).inverse)))) rfl⟩

-- Price of loading: read instantaneous entries (norm controlled at any
-- chosen time), with regrading allowed downward. The resulting load is
-- nonexpansive affine when the pod is fixed.
private theorem base_le (x : Pond i) (t : ℝ) : ‖(dial x t).1‖ ≤ ‖x‖ := by
  change ‖(vapor x.1.1 t, sim x.1.2.1 t, x.1.2.2.2.1 t)‖ ≤ _
  pay [vapor_norm x.1.1 t, sim_norm x.1.2.1 t, x.1.2.2.2.1.norm_apply_le t]

private theorem post_le (x : Fax.raw i) (t : ℝ) (hm : m ≤ 1000200) :
    ‖(x t).toSol m‖ ≤ ‖x‖ :=
  ((SolX.norm_le_iff (f := (x t).toSol m)).mpr ((x t).jetOn.order hm)).trans
    (SmTime.norm_apply_le x t)

private theorem dial_le (x : Pond i) (hm : m ≤ 1000200) (hb : b ≤ grade) (t) :
    ‖(dial x t).regrade m b‖ ≤ ‖x‖ := by
  refine max_le (base_le x t) ?_
  change ‖((x.2.2 t).toSol m, (x.1.2.2.2.2 t).toSol m, (x.2.1 t).atOrder b)‖ ≤ _
  pay [post_le x.2.2 t hm, post_le x.1.2.2.2.2 t hm,
    ((x.2.1 t).norm_atOrder_le hb).trans (x.2.1.norm_apply_le t)]

theorem load_sub (x y : Pond i) (hm : m ≤ 1000200) (hb : b ≤ grade) (t) :
    ‖load r m b y t - load r m b x t‖ ≤ ‖y - x‖ := by
  have h : ‖podData r t - podData r t‖ ≤ ‖y - x‖ := by rw [sub_self, norm_zero]; exact norm_nonneg _
  exact max_le h (dial_le (y - x) hm hb t)

theorem load_line (x y : Pond i) (s : ℝ) (t) :
    load r m b (x + s • (y - x)) t =
      load r m b x t + s • (load r m b y t - load r m b x t) := by
  have refl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
      u = u + s • (u - u) := by rw [sub_self, smul_zero, add_zero]
  exact Prod.ext (refl (podData r t)) rfl

variable {x y : Pond i}

public theorem at_line (hx : Fueled.At l x) (hy : Fueled.At l y)
    {s : ℝ} (hs : s ∈ Icc 0 1) : Fueled.At l (x + s • (y - x)) :=
  ⟨mem_closedBall_zero_iff.mp ((convex_closedBall _ _).add_smul_sub_mem
    (mem_closedBall_zero_iff.mpr hx.1) (mem_closedBall_zero_iff.mpr hy.1) hs),
    fun t ht => (dist_eq_norm ..).ge.trans ((convex_closedBall calm _).add_smul_sub_mem
      ((dist_eq_norm ..).le.trans (hx.2 t ht)) ((dist_eq_norm ..).le.trans (hy.2 t ht)) hs)⟩

namespace Ready

theorem fit (hr : Ready i r l) (hx : Fueled.At l x) {t} (ht : t ∈ l.spin) (m b) :
    (load r m b x t).Fits :=
  let ⟨h, a, c⟩ := hr.bounds t ht
  ⟨a, c, (dist_eq_norm ..).le.trans (hx.2 t ht), h, (base_le x t).trans hx.1⟩

theorem box (hr : Ready i r l) (hx : Fueled.At l x) {t} (ht : t ∈ l.spin)
    (hm : m ≤ 1000200) (hb : b ≤ grade) :
    load r m b x t ∈ Stock.box i m b (credit i) :=
  let hf := hr.fit hx ht m b
  ⟨hf, max_le hf.pod ((dial_le x hm hb t).trans hx.1)⟩

end Ready

/-! ## Construct the throttle -/

/-- Read a slice of the throttle. -/
def stamp (z : Throttle) (t : ℝ) : Slice high grade := ((z.1.1 t, z.1.2 t), z.2 t)

def Slice.sameOrder (k : ℕ) (z : Slice high grade) : Slice k k :=
  ((z.1.1.atOrder k, z.1.2), z.2.atOrder k)

-- Extend by zero, assembling the throttle as a history.
omit [Scale] [Params] in
private theorem collect (f : ℝ → Slice high grade)
    (fc : ∀ k (u : ℝ → Slice k k), (∀ t ∈ l.spin, u t = (f t).sameOrder k) →
      (∀ t ∉ l.spin, u t = 0) → IsCad u) :
    ∃ z : Throttle, (∀ t ∈ l.spin, stamp z t = f t) ∧ (∀ t ∉ l.spin, stamp z t = 0) := by
  classical
  let g t := if t ∈ l.spin then f t else 0
  have cad (k) : IsCad (fun t => (g t).sameOrder k) :=
    fc k _ (fun t h => by simp only [g, ite_eq_left h])
      (fun t h => by simp only [g, ite_eq_right h]; rfl)
  have a (k) : IsCad (fun t => (g t).1.1.atOrder k) := (cad k).map continuous_fst.fst
  have b : IsCad (fun t => (g t).1.2) := (cad 0).map continuous_fst.snd
  have c (k) : IsCad (fun t => (g t).2.atOrder k) := (cad k).map continuous_snd
  exact ⟨((Breeze.mk _ a, Cad.mk _ b), Breeze.mk _ c),
    fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩

/-- Slice from instantaneous data. -/
abbrev shot (r : Pod) (k b : ℕ) (x : Pond i) (t : ℝ) : Slice k b :=
  (load r (k + 2) b x t).out k

namespace Ready

variable [Room i] [HarmTheory]

-- Càdlàg at any grade, with no cost estimate required in this step!
-- Stock data are càdlàg, so bounded; use Lipschitz on the closed box.
private theorem allCad (hr : Ready i r l) (hx : Fueled.At l x) (k : ℕ)
    (u : ℝ → Slice k k) (on : ∀ t ∈ l.spin, u t = shot r k k x t)
    (off : ∀ t ∉ l.spin, u t = 0) : IsCad u := by
  obtain ⟨z, hz⟩ := load_leg hr x (k + 2) k
  let A := max (credit i) ‖z‖
  refine clipped_map z.isCad (Stock.boxRegion A).closed ?_ (g := Stock.out k) ?_ ?_ off
  · exact fun t ht =>
      ⟨(hz t ht).symm ▸ hr.fit hx ht _ _, (z.norm_apply_le t).trans (le_max_right ..)⟩
  · apply LipschitzOnWith.continuousOn
    refine LipschitzOnWith.of_dist_le' (K := Stock.cost i (k + 2) A) fun _ hd _ he => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (Stock.price le_rfl (le_max_left ..) (s := 0) ⟨le_rfl, zero_le_one⟩ he hd).lip
  · intro t ht; rw [on t ht, hz t ht]

-- Specialize the free-pod formulas to this pod.
private theorem formula (hr : Ready i r l) (hx : Fueled.At l x) {t} (ht : t ∈ l.spin) :
    let f := shot r high grade x t
    ⇑(f.2) = (dial x t).dry (podData r t) ∧ ⇑(f.1.1) = (dial x t).full (podData r t) ∧
      f.1.2 = (dial x t).diffusivity (podData r t) := by
  have h := (hr.fit hx ht (high + 2) grade).pack
  exact ⟨h, funext fun u => congrArg (· + wet grade (dial x t) u) (congrFun h u), rfl⟩

/-- Existence of throttle with the required properties. -/
theorem fueled (hr : Ready i r l) (hx : Fueled.At l x) :
    Fueled l r x (throttle l r x) := by
  apply Classical.epsilon_spec
  -- Shots at any grades match definitionally across regrading.
  obtain ⟨z, on, off⟩ := collect (shot r high grade x) (hr.allCad hx)
  refine ⟨z, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro t ht u
    change (stamp z t).2 u = _
    rw [on t ht, (hr.formula hx ht).1]
  · intro t ht u
    change (stamp z t).1.1 u = _
    rw [on t ht, (hr.formula hx ht).2.1]
  · intro t ht
    exact (congrArg (·.1.2) (on t ht)).trans (hr.formula hx ht).2.2
  · intro t ht
    have h := off t ht
    exact ⟨congrArg (·.1.1) h, congrArg (·.1.2) h, congrArg Prod.snd h⟩

-- Hence identify the (canonically chosen) throttle with these shots.
theorem on (hr : Ready i r l) (hx : Fueled.At l x) {t} (ht : t ∈ l.spin) :
    stamp (throttle l r x) t = shot r high grade x t :=
  let h := hr.fueled hx
  let w := hr.formula hx ht
  Prod.ext (Prod.ext (Sm.ext fun u => (h.drift ht u).trans (congrFun w.2.1.symm u))
    ((h.diffusion ht).trans w.2.2.symm))
    (Sm.ext fun u => (h.dry ht u).trans (congrFun w.1.symm u))

theorem off (hr : Ready i r l) (hx : Fueled.At l x) {t} (ht : t ∉ l.spin) :
    stamp (throttle l r x) t = 0 :=
  let ⟨a, b, c⟩ := (hr.fueled hx).off ht
  Prod.ext (Prod.ext a b) c

end Ready

/-! ## Price via the sup norm -/

omit [Scale] [Params] in
theorem stamp_bound {z : Throttle} {A} (h : ∀ t, ‖stamp z t‖ ≤ A) : ‖z‖ ≤ A := by
  simp only [stamp, Prod.norm_def, max_le_iff] at h
  exact max_le (max_le ((Breeze.norm_le_iff _).mpr fun t => (h t).1.1)
    (Cad.norm_le_iff.mpr fun t => (h t).1.2)) ((Breeze.norm_le_iff _).mpr fun t => (h t).2)

abbrev charge (i : ℕ) := Stock.cost i (high + 2) (credit i)

open scoped Costs

/-- Raw prices through order `high` (full drift through `grade`). -/
theorem Ready.price [Room i] [HarmTheory] (hr : Ready i r l)
    (hx : Fueled.At l x) (hy : Fueled.At l y) {s} (hs : s ∈ Icc (0 : ℝ) 1) :
    let f := throttle l r (i := i)
    Price (charge i) ‖y - x‖ s (f x) (f y) (f (x + s • (y - x))) := by
  have hz := at_line hx hy hs
  intro f
  have h (t) :
      Price (charge i) ‖y - x‖ s (stamp (f x) t) (stamp (f y) t)
        (stamp (f (x + s • (y - x))) t) := by
    dsimp only [f]
    by_cases ht : t ∈ l.spin
    · rw [hr.on hx ht, hr.on hy ht, hr.on hz ht]
      unfold shot
      rw [load_line]
      have m : high + 2 ≤ 1000200 := by decide
      exact (Stock.price (by decide : grade ≤ high) le_rfl hs
        (hr.box hx ht m le_rfl) (hr.box hy ht m le_rfl)).relax (norm_nonneg _) hs.1
          le_rfl (load_sub x y m le_rfl t)
    · rw [hr.off hx ht, hr.off hy ht, hr.off hz ht]
      exact Price.zero (by pay []) (norm_nonneg _) hs.1
  -- `stamp` respects all the operations here definitionally.
  exact ⟨stamp_bound (fun t => (h t).bound), stamp_bound (fun t => (h t).lip),
    stamp_bound (fun t => (h t).chord)⟩

/-! ## High-order dry estimate

The spatial order `k` can be arbitrarily large, so it is important not
to raise raw-scale factors to that power during frame changes or
composition. The cell arm shrinks, so even the weak fragrant bound suffices.
-/

variable {a : ℝ} {k : ℕ}

-- Resize jets from radius 1 to radius v⁻¹,
-- using fragrance at each order ≤ k.
private theorem fragrant {f : Fax.raw i} (hf : Fragrant k a f) (t : ℝ) :
    JetBoundOn k 1 (v i)⁻¹ (f t) univ (2 * a) := by
  intro u _
  rw [v, ← one_div]
  apply JetBoundAt.of_geometric (scalePower_pos ..)
  intro j hle
  rw [mul_comm]
  exact ((SmTime.order f j t).jetAt u).weaken
    (((SmTime.order f j).norm_apply_le t).trans (hf _ hle))

variable [Room i]

/-- High dry norm, with price linear in the fragrance constant. -/
theorem Ready.dry [HarmTheory] (hr : Ready i r l) (hx : Fueled.At l x)
    (ha : 1 ≤ a) (hf : Fragrant k a x.1.2.2.2.2) (hg : Fragrant k a x.2.2) :
    ‖(throttle l r x).2.atOrder k‖ ≤ Stock.cost i k (credit i) * a := by
  refine (Breeze.norm_le_iff _).mpr fun t => ?_
  change ‖(stamp (throttle l r x) t).2.atOrder k‖ ≤ _
  by_cases ht : t ∈ l.spin
  · rw [hr.on hx ht]
    -- Instantaneous estimate at grade k.
    let d := load r k grade x t
    have hd := hr.fit hx ht k grade
    have hnear : ‖d.data.near‖ ≤ credit i := by
      change ‖x.2.1 t‖ ≤ _
      have hc : ‖x‖ ≤ credit i := hx.1
      pay [hc, x.2.1.norm_apply_le t]
    have hb : 2 * a ≤ credit i * a := by pay [ha]
    have rd : d.Range (credit i * a) :=
      ⟨hd, by pay [ha], (fragrant hg t).weaken hb, (fragrant hf t).weaken hb, by pay [hnear, ha]⟩
    change ‖(pack d.dry).atOrder k‖ ≤ _
    rw [Sm.norm_le_iff, Sm.coe_atOrder, hd.pack]
    exact rd.view.fst.weaken (by pay [ha])
  · rw [hr.off hx ht]
    rw [Prod.snd_zero, Sm.zero_atOrder, norm_zero]
    pay [ha]

end

/-!
## Ellipticity and final accounting

We finish the price statements by cashing in the estimates at
sufficiently large scale. Also the ellipticity (and matching
coarse upper bound), directly from matrix algebra.
-/

private theorem symmetric {M : Mat3} (h : transp M = M) : M.IsSymmetric := by
  intro x y
  have e := dot_transp M x y
  rw [h, dot_eq_inner, dot_eq_inner] at e
  exact e

-- Ellipticity bound, using a right inverse.
private theorem gram {a c : ℝ} {M N : Mat3} (h : M * N = 1) (hl : c ^ 2 * ‖N‖ ^ 2 ≤ a) :
    let G := a • (M * transp M)
    transp G = G ∧ c ^ 2 • 1 ≤ G := by
  have s : transp (a • (M * transp M)) = a • (M * transp M) := by
    rw [transp_smul, transp_mul, transp_transp]
  refine ⟨s, (ContinuousLinearMap.isPositive_iff _).mpr
    ⟨(symmetric s).sub (symmetric (by rw [transp_smul, transp_one])), ?_⟩⟩
  intro x
  rw [sub_apply, inner_sub_left, smul_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg,
    real_inner_comm, ← dot_eq_inner, ← dot_transp, dot_self]
  have e := (transp N).le_opNorm (transp M x)
  rw [norm_transp, ← mul_apply_eq_comp, ← transp_mul, h, transp_one,
    one_apply_eq_self] at e
  pay [sq_nonneg c, hl, e]

-- Upper/lower for diffusion in pod (matrix A) and pose (matrix B).
private theorem gram_pair {c e α V L U : ℝ} (hv : 0 < V) (hal : α ∈ Icc (1 / 2) 2)
    {A B : Mat3} (ha0 : A.det ≠ 0) (ha : ‖A‖ ≤ L) (hai : ‖A.inverse‖ ≤ U)
    (hb0 : B.det ≠ 0) (hb : ‖B‖ ≤ 2) (hbi : ‖B.inverse‖ ≤ 2)
    (he : 2 * (V ^ 2)⁻¹ * (U * 2) ^ 2 ≤ e)
    (hc : c ^ 2 * (2 * L) ^ 2 ≤ (1 / 2) * (V ^ 2)⁻¹) :
    let M := A.inverse * B.inverse
    let G := (α * (V ^ 2)⁻¹) • (M * transp M)
    ‖G‖ ≤ e ∧ transp G = G ∧ c ^ 2 • 1 ≤ G := by
  intro M G
  constructor
  · have hm : ‖M‖ ≤ U * 2 := by pay [hai, hbi]
    pay [hal.1, hal.2, hv, hm, norm_transp M, he]
  · have h : M * (B * A) = 1 := by
      unfold M
      rw [mul_assoc, ← mul_assoc B.inverse, mat_inverse_mul hb0, one_mul, mat_inverse_mul ha0]
    exact gram h (by pay [ha, hb, hv, hal.1, hc, sq_nonneg c])

variable [Scale] [Params] [sep : HarmonicTransfer.FarApart] {i : ℕ} [fund : Funded i]

private theorem room : Room i := by
  constructor
  · unfold window v
    constructor <;> bank []
  · unfold v credit
    bank []
  · unfold v
    constructor <;> bank []
  · bank []

variable {l : Leg} {r : Pod}

private theorem ready (hs : r.Sound (MemoryGeometry.Root.system i) l) :
    Ready i r l := by
  refine ⟨hs, fun t ht => ?_⟩
  have hm := Ico_subset_Icc_self ht
  have ha := hs.arm_bound t hm
  have hc := hs.center_bound t hm
  unfold podData credit window v
  exact ⟨by bank [ha, hc, hs.speed_bound t ht, hs.velocity_bound t ht, hs.inv_bound t hm],
    by bank [ha], by bank [hc]⟩

variable {x : Pond i}

private theorem gram_dial (hr : Ready i r l) (hx : Fueled.At l x) {t}
    (ht : t ∈ l.spin) :
    let G := (dial x t).diffusivity (podData r t)
    ‖G‖ ≤ PhysicalCascade.vpow (-0.62) i ∧ transp G = G ∧ cushion i ^ 2 • 1 ≤ G := by
  have d := hr.fit hx ht 0 0
  have hp : (dial x t).pose ∈ FrameRegistration.Raw.goodSim := d.pose
  have hf : |(dial x t).1.1.1| ≤ 1 / 2 := d.rate
  have ha : (dial x t).α ∈ Icc (1 / 2) 2 := by
    apply FrameRegistration.Raw.near_one
    rw [Dial.α, add_sub_cancel_left]
    exact hf
  have hm := Ico_subset_Icc_self ht
  apply gram_pair (scalePower_pos ..) ha (hr.sound.det_pos t hm).ne'
    (hr.sound.arm_bound t hm) (hr.sound.inv_bound t hm)
    (lin_det_ne hp) (lin_bound hp) (inv_bound hp)
  · bank []
  · unfold cushion
    bank []

private theorem viscosity {z : Throttle} (hr : Ready i r l) (hx : Fueled.At l x)
    (hz : Fueled l r x z) :
    ‖z.1.2‖ ≤ PhysicalCascade.vpow (-0.62) i ∧ ∀ t ∈ l.spin,
      G z.1 t = z.1.2 t ∧ cushion i ^ 2 • 1 ≤ G z.1 t := by
  constructor
  · refine Cad.norm_le_iff.mpr fun t => ?_
    by_cases ht : t ∈ l.spin
    · rw [hz.diffusion ht]
      exact (gram_dial hr hx ht).1
    · rw [(hz.off ht).2.1, norm_zero]
      exact (scalePower_pos ..).le
  · intro t ht
    obtain ⟨_, a, b⟩ := gram_dial hr hx ht
    rw [G, hz.diffusion ht, a, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num),
      one_smul]
    exact ⟨rfl, b⟩

-- `bank` tactic needs `Funded i` available even if the term doesn't.
omit fund in
private theorem cash {k : ℕ} (hk : fee k ≤ credit i) :
    Stock.cost i k (credit i) ≤ throttlePrice i := by
  unfold Stock.cost credit
  unfold credit at hk
  bank [hk, fee_big k]

private theorem prices [HarmTheory] (hk : fee (high + 2) ≤ credit i)
    (hs : r.Sound (MemoryGeometry.Root.system i) l) : Fueled.Prices l r i := by
  have := room (i := i)
  have hr := ready hs
  have c : charge i ≤ throttlePrice i := cash hk
  have c' : 1 ≤ throttlePrice i := by bank []
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  exact {
    runs hx := hr.fueled hx
    bound hx := (hr.price hx hx h₀).bound.trans c
    lip hx hy := (hr.price hx hy h₀).lip.trans (mul_le_mul_of_nonneg_right c (norm_nonneg _))
    chord {_ _} hx hy {_} h := (hr.price hx hy h).chord.trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (c.trans (by pay [c'])) h.1)
        (sq_nonneg _))
    viscosity hx := viscosity hr hx (hr.fueled hx)
  }

end Propulsion

open Propulsion

public theorem fuel [HarmTheory] : WStep (HarmonicTransfer.FarApart) (: ThrottleLaw) := by
  filter_upwards with p
  intros
  -- Fee constants for each fixed grade are negligible.
  have afford (k : ℕ) : Ev i, Propulsion.fee k ≤ credit i :=
    holds_le_scalePower (mul_pos (p.B_pos _) (p.B_pos _)) _
  constructor
  · filter_upwards [eventually_funded, afford (high + 2)] with i hi hk
    exact fun _ _ => prices hk
  · intro k
    filter_upwards [eventually_funded, afford k] with i hi hk
    have := room (i := i)
    intro l r hs x hx a ha f g
    exact ((ready hs).dry hx ha f g).trans
      (mul_le_mul_of_nonneg_right (cash hk) (zero_le_one.trans ha))

end StableCascade.CascadeTransport.Raw

end

end OAI.MathematicalPhysics.NavierStokes
