module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTransportBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.Wind -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

-- internal

/-!
# Matching incoming seeds

Build an exact incoming amplitude by correcting the model lifts using
`Wind`. Read its vertex data at the cut with the cone transport
frame, verify the TT conditions by going arbitrarily far into
the past, and cut off in label to get a `Seeded` datum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue

set_option autoImplicit false

-- begin internal

noncomputable section

namespace Wind.Seeds

open Veil ER Set Filter Topology Gauge Skein
open scoped Accelerate FastAdditive
open scoped Matrix Matrix.Norms.Elementwise

variable {c : Source.Config} {j : Job c} {v : Venue j} {i : j.Id}

local notation "β" => (bonus c)
local notation "b" => (j.m + β)
local notation "w" => (20*j.w)
local notation "w₀" => (16*j.w)
local notation "W" => (24*j.w)
local notation "W'" => (32*j.w)

abbrev Col := Fin 2 → Ten ℝ

theorem small (h : Play v) : w < W := by linarith only [h.pos]

theorem inner (h : Play v) : w₀ < w := by linarith only [h.pos]

theorem wide (h : Play v) : w ≤ W' := (small h).le.trans (widen h).le

/-! ### Weighted correction to an exact incoming amplitude -/

section
variable (v i)

def error (k : Fin 2) (z : Pt) :=
  (gen v i z - baseGen v i (z 0)) (lifts j k (z 0))

def corr (k : Fin 2) := ret j b (gen v i) (error v i k)

def sol (k : Fin 2) (z : Pt) := lifts j k (z 0) + corr v i k z

end

variable {ζ : X 3} {x : Pt} {t : ℝ}

section
variable [c.Ready] (h : Play v) (i : j.Id) (k : Fin 2)
include h

theorem liftReg : Reg (full v i) W j.m (fun z => lifts j k (z 0)) :=
  fun z _ => chain (time ordinary z) ((clock h i).lift k _)

theorem errorReg : Reg (full v i) W b (error v i k) := by
  rw [add_comm]
  exact (approx h i).eval (liftReg h i k)

theorem corrReg : Reg (full v i) w b (corr v i k) :=
  (engine h i).estimate h (lt_add_of_pos_right _ (bonusPos c))
    le_rfl (small h) (errorReg h i k)

theorem solReg : Reg (full v i) w j.m (sol v i k) :=
  ((liftReg h i k).any (small h).le).add
    ((corrReg h i k).mono h (le_add_of_nonneg_right (bonusPos c).le))

theorem solve (hζ : ζ ∈ v.patch i w) (ht : t ≤ v.cut i) :
    HasDerivAt (ray (sol v i k) ζ)
      (gen v i (X.cons t ζ) (sol v i k (X.cons t ζ))) t := by
  have d := (engine h i).deriv h (lt_add_of_pos_right _ (bonusPos c))
    le_rfl (small h) (errorReg h i k) (rigCons hζ ht)
  simp only [error, X.cons_zero, X.tail_cons, sub_apply] at d
  unfold ray sol corr
  simp only [X.cons_zero, map_add]
  refine (((clock h i).evolve k t).add d).congr_deriv ?_
  abel

end

/-! ### To the focus

The signed frame is constant on exact solutions. We also need its
size on the depth-weighted inputs: the exact-growth estimate on
the rig bounds the result via evaluation at the cut.
-/

def send (v : Venue j) (i : j.Id) (ζ : X 3) (t : ℝ) : MatrixE :=
  -frame i ((v.sail i).load ζ) t

def seed (v : Venue j) (i : j.Id) (ζ : X 3) : Col :=
  fun k => send v i ζ (v.cut i) (sol v i k (X.cons (v.cut i) ζ))

section
variable [c.Ready] (h : Play v) (hζ : ζ ∈ v.patch i (20*j.w))
include h hζ

omit [c.Ready] in
theorem pointAt (ht : t ≤ v.cut i) : Point v i (X.cons t ζ) :=
  point h (small h).le (rigCons hζ ht)

theorem invariant (ht : t ≤ v.cut i) (y : ℝ → Ten ℝ)
    (hy : ∀ u ∈ Icc t (v.cut i), HasDerivAt y (gen v i (X.cons u ζ) (y u)) u) :
    send v i ζ (v.cut i) (y (v.cut i)) = send v i ζ t (y t) := by
  have d (u) (hu : u ∈ Icc t (v.cut i)) :
      HasDerivAt (fun r => frame i ((v.sail i).load ζ) r (y r)) 0 u := by
    simpa only [lab, X.tail_cons, X.cons_zero, map_zero] using
      (pointAt h hζ hu.2).framed (y := y) (g := 0) (by simpa using hy u hu)
  have e := constant_of_has_deriv_right_zero
    (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => (d r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    _ (right_mem_Icc.mpr ht)
  simp [send, e]

theorem seed_eq (ht : t ≤ v.cut i) (k : Fin 2) :
    seed v i ζ k = send v i ζ t (sol v i k (X.cons t ζ)) :=
  invariant h hζ ht (ray (sol v i k) ζ) (fun _ hu => solve h i k hζ hu.2)

theorem send_comp (ht : t ≤ v.cut i) :
    send v i ζ t =
      (send v i ζ (v.cut i)).comp (Ode.prop (ray (gen v i) ζ) t (v.cut i)) := by
  have hc := (reg h i).coeff (v.patch_mono _ (small h).le hζ) le_rfl ht
  refine ContinuousLinearMap.ext fun y => ?_
  have e := invariant h hζ ht (fun u => Ode.prop (ray (gen v i) ζ) t u y) (fun u hu =>
    (hc.mono left_mem_uIcc (by rwa [uIcc_of_le ht])).hasDerivAt_apply y)
  simpa using e.symm

theorem send_bound {t : ℋ ℝ} (ht : Ev (t ≤ v.cut i)) :
    ordinary.Dom (depthSize j t j.m • send v i ζ t) 1 := by
  obtain ⟨C, hC⟩ := (engine h i).growth
  apply Dom.of_const (C := ‖send v i ζ (v.cut i)‖ * (C * depthSize j (v.cut i) j.m))
  evt [ht]
  rw [norm_smul, Real.norm_of_nonneg (depthPos ..).le, abs_one, mul_one, send_comp h hζ ht]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_left (hC _ (v.patch_mono _ (small h).le hζ) _ le_rfl _ ht)
      (norm_nonneg _))) (depthPos ..).le).trans ?_
  rw [mul_left_comm, mul_left_comm (depthSize j t _) C, depth, depth, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

end

/-! ### Passing the TT conditions

We isolate a small limiting argument. The incoming lifts are asymptotic
to exact Lorenz positives; the normalized map `L` from the incoming
fiber to the focus is bounded. Thus Lorenz passes to the seed by
closedness. Likewise orthogonality (using action to preserve
the ratios). To get **strict** positivity use action again, now
on actual amplitudes, which are close enough in the past to have
incoming positivity themselves. No estimate on action density
needed.
-/

section
open scoped ER.PolyRel.Tactic
open ER.Raw

structure Transfer (g : Ten ℝ) (q : Pt) (g₀ : Ten ℝ) (q₀ : Pt) (L : MatrixE) : Prop where
  lorenz (y) : symC (invTen g) q y = 0 → symC (invTen g₀) q₀ (L y) = 0
  action : ∃ a : ℝ, 0 < a ∧ ∀ y z,
    symC (invTen g₀) q₀ (L y) = 0 → symC (invTen g₀) q₀ (L z) = 0 →
    deWitt (invTen g₀) (L y) (L z) = a * deWitt (invTen g) y z

theorem cv_pair {u y z : ℋ (Ten ℝ)} {u₀ y₀ z₀ : Ten ℝ}
    (hu : Cv u u₀) (hy : Cv y y₀) (hz : Cv z z₀) :
    Cv (deWitt u y z) (deWitt u₀ y₀ z₀) := by
  have h : CAt ⊤ (fun p => deWitt p.1 p.2.1 p.2.2) (u₀, y₀, z₀) := by polysmooth
  exact Cv.post (hu.prodMk_nhds (hy.prodMk_nhds hz)) h.continuousAt

theorem pass {g : ℋ (Ten ℝ)} {q : ℋ Pt} {g₀ : Ten ℝ} {q₀ : Pt} {L : ℋ MatrixE}
    {Y Z : ℋ Col} {S : Col}
    (h : Ev (Transfer g q g₀ q₀ L)) (he : Ev (∀ k, L (Y k) = S k))
    (hl : ordinary.Dom L 1) (hu : ordinary.Dom (invTen g) 1)
    (hy : ∀ k, ordinary.Dom (Y k) 1)
    (hz : Ev (Carve.Stereo g q Z))
    (hd : ∀ k, Cv (Y k - Z k) 0)
    (hp : ordinary.Dom (1 : ℋ ℝ) (deWitt (invTen g) (Z 0) (Z 0))) :
    Carve.Stereo g₀ q₀ S := by
  obtain ⟨M, hm⟩ := hl.exists_cv
  obtain ⟨u, hu⟩ := hu.exists_cv
  choose y hy using fun k => (hy k).exists_cv
  have hz' (k) : Cv (Z k) (y k) := by simpa using (hy k).sub (hd k)
  have hL (k) : Cv (L (Z k)) (S k) := by
    rw [← tendsto_nhds_unique (hm.clm_apply (hy k)) (Cv.congr_ev cv_const
      (he.mono fun h => (h k).symm))]
    exact hm.clm_apply (hz' k)
  have hzL : Ev (∀ k, symC (invTen g₀) q₀ (L (Z k)) = 0) :=
    (h.and hz).mono fun h k => h.1.lorenz _ (h.2.lorenz k)
  -- Pass Lorenz from the approximate vertex columns.
  have hc : Continuous (symC (invTen g₀) q₀) :=
    without_expected_type
      (IsLinearMap.mk' _ (symC_linear (invTen g₀) q₀)).continuous_of_finiteDimensional
  have hS (k) : symC (invTen g₀) q₀ (S k) = 0 :=
    (hL k).mem_closed (isClosed_eq hc (continuous_const (y := 0))) (hzL.mono fun h => h k)
  refine ⟨hS, deWitt (invTen g₀) (S 0) (S 0), ?_, fun k l => ?_⟩
  · -- Exact action for actual incoming Y. Positivity holds already
    -- sufficiently deep there by nondegeneracy on Z.
    have e : 0 < deWitt u (y 0) (y 0) := by
      have hcv := cv_pair hu (hz' 0) (hz' 0)
      refine lt_of_le_of_ne (ge_of_tendsto hcv ?_) ?_
      · exact Filter.Eventually.mono hz fun _ hs => by
          obtain ⟨_, ha, e⟩ := hs.pair
          simpa [e] using ha.le
      · intro e
        rw [← e] at hcv
        exact one_ne_zero (tendsto_nhds_unique cv_const (hp.cv_zero hcv))
    apply Ev.const_iff.mp
    evt [h, he, (cv_pair hu (hy 0) (hy 0)).ev (lt_mem_nhds e)] with h he hy₀
    have hyL : symC (invTen g₀) q₀ (L (Y 0)) = 0 := by rw [he, hS]
    obtain ⟨_, ha, e⟩ := h.action
    rw [← he, e _ _ hyL hyL]
    exact mul_pos ha hy₀
  · -- Orthogonality by closedness as for Lorenz.
    have hc (k l) := cv_pair (u₀ := invTen g₀) cv_const (hL k) (hL l)
    have rhs : Cv (if k = l then deWitt (invTen g₀) (L (Z 0)) (L (Z 0)) else 0)
        (if k = l then deWitt (invTen g₀) (S 0) (S 0) else 0) := by
      by_cases h : k = l <;> simp [h, hc]
    refine tendsto_nhds_unique (hc k l) (rhs.congr_ev ?_)
    evt [h, hzL, hz]
    obtain ⟨_, _, a⟩ := h.action
    obtain ⟨_, _, p⟩ := hz.pair
    rw [a _ _ (hzL k) (hzL l), a _ _ (hzL 0) (hzL 0)]
    by_cases e : k = l <;> simp [p, e]

end

def vertex (i : j.Id) (x : Pt) := (j.beam i).a.pos (x 0)
def q₀ (i : j.Id) (x : Pt) := (j.G (vertex i x)).skyQ (X.tail x)
def uplink (v : Venue j) (i : j.Id) (ζ : X 3) (t : ℝ) :=
  depthSize j t j.m • send v i ζ t

section
variable [c.Ready] (h : Play v) (hζ : ζ ∈ v.patch i (20*j.w)) (ht : t ≤ v.cut i)
include h hζ ht

local notation "χ" => (Sail.load (v.sail i) ζ)
local notation "p" => (v.fly i (X.cons t ζ))

omit [c.Ready] in
theorem onCone : On v i χ t ∧ t < χ 0 := by
  have P := pointAt h hζ ht
  simpa only [lab, X.tail_cons, X.cons_zero] using And.intro P.onRay P.lt

theorem send_inv (y : Ten ℝ) : mat i χ t *ᵥ send v i ζ t y = (χ 0 - t) • y := by
  simp only [send, neg_apply, Matrix.mulVec_neg]
  rw [← neg_sub t, neg_smul]
  apply congrArg Neg.neg
  simpa only [lab, X.tail_cons, X.cons_zero] using (pointAt h hζ ht).unframe y

open ER.Raw in
theorem transfer : Transfer (j.base.pull p) (grad4 (j.beam i).phase p)
    (j.base.pull (vertex i χ)) (q₀ i χ) (uplink v i ζ t) := by
  obtain ⟨P, lt⟩ := onCone h hζ ht
  let a := depthSize j t j.m * (χ 0 - t)
  have apos : 0 < a := mul_pos (depthPos ..) (sub_pos.mpr lt)
  have back (y) : Conic.R (j.beam i).a j.base.ice j.base.pull χ t *ᵥ uplink v i ζ t y =
      a • y := by
    change mat i χ t *ᵥ (depthSize j t j.m • send v i ζ t y) = _
    rw [Matrix.mulVec_smul, send_inv h hζ ht, smul_smul]
  simp only [fly, X.tail_cons, X.cons_zero, P.phase_q lt.ne, q₀, vertex,
    ← P.good.launch.q_self P.lab.1]
  constructor
  · intro y hy
    refine (P.good.lorenz _).mp ?_
    rw [back, (symC_linear ..).map_smul]
    exact (congrArg (a • ·) hy).trans (smul_zero _)
  let ℓ : Pt → ℝ := fun y => -y 0
  have scale : Conic.ScaleOK (j.beam i).a j.base.ice j.base.pull χ t ℓ :=
    fun u hu => ⟨(contDiffAt_pi.mp contDiffAt_id 0).neg,
      h.deck.ice_z ((P.beam i).along P.lab P.end_le P.arena hu).1⟩
  let D := fun r => Conic.density (j.beam i).a j.base.pull χ r ℓ
  have d₀ : 0 < D (χ 0) := P.good.vertex.density_pos ℓ
  have dt : 0 < D t := P.good.density_pos ℓ
  refine ⟨D t * a^2 / D (χ 0), by positivity, ?_⟩
  intro y z hy hz
  rw [div_mul_eq_mul_div, eq_div_iff d₀.ne', mul_comm _ (D (χ 0))]
  refine (P.good.action scale hy hz).symm.trans ?_
  rw [back, back, (deWitt_linear ..).map_smul, deWitt_comm _ (_ • _),
    (deWitt_linear ..).map_smul, deWitt_comm _ z y, smul_eq_mul, smul_eq_mul]
  ring

end

section
variable [c.Ready] (h : Play v) (hζ : ζ ∈ v.patch i (20*j.w))
include h hζ

theorem stereo :
    Carve.Stereo (j.base.pull (vertex i ((v.sail i).load ζ)))
      (q₀ i ((v.sail i).load ζ)) (seed v i ζ) := by
  obtain ⟨t, deep, ht⟩ := exists_follows (eventually_le_atBot (v.cut i)).frequently
  let z : ℋ Pt := X.cons t ζ
  let d : ℋ ℝ := depthSize j t j.m
  let Y : ℋ Col := fun k => d⁻¹ • sol v i k z
  have hz : Mem (full v i) w z := ht.mono fun ht => rigCons hζ ht
  have van (r : ℝ) (hr : 0 < r) : Cv (depthSize j t r) 0 := by
    simp only [depth]
    exact Real.tendsto_exp_atBot.comp (deep.const_mul_atBot (mul_pos (κpos h) hr))
  obtain ⟨Z, hZ, hclose, hp⟩ := (clock h i).close z (hz.mono (small h).le) (van _ one_pos)
  refine pass (Y := Y) (ht.mono fun ht => transfer h hζ ht) ?_ (send_bound h hζ ht)
    ((clock h i).inverse z (hz.mono (small h).le)) ?_ hZ ?_ hp
  · evt [ht]
    intro k
    change (d • send v i ζ t (d⁻¹ • sol v i k z)) = _
    rw [map_smul, smul_inv_smul₀ (depthPos ..).ne', seed_eq h hζ ht]
  · intro k
    exact ((Dom.refl (a := d⁻¹)).smul (solReg h i k z hz).val).congr_right
      (.all (inv_mul_cancel₀ (depthPos ..).ne'))
  · intro k
    have hc : Cv (d⁻¹ • corr v i k z) 0 := by
      apply ((Dom.refl (a := d⁻¹)).smul (corrReg h i k z hz).val).cv_zero
      refine Cv.congr_ev (van _ (bonusPos c)) ?_
      evt []
      simp only [d, z, X.cons_zero, depthAdd, inv_mul_cancel_left₀ (depthPos ..).ne']
    simpa [Y, sol, d, z, smul_add, add_sub_right_comm] using (hclose k).add hc

end

/-! ### Global label cutoff -/

def bump (h : Play v) (i : j.Id) : ContDiffBump (j.beam i).o :=
  ⟨w₀, w, mul_pos (by norm_num) h.pos, inner h⟩

def cutSeed (h : Play v) (i : j.Id) (x : Pt) : Col :=
  (bump h i) x • seed v i ((v.sail i).store x)

section
open StableAttractors.Extensions
variable (h : Play v)

theorem cut_seed_eq (hx : x ∈ Labels (j.beam i).o w₀) :
    cutSeed h i x = seed v i ((v.sail i).store x) := by
  rw [cutSeed, (bump h i).one_of_mem_closedBall hx.2, one_smul]

variable [c.Ready]
include h

theorem seedCat (hζ : ζ ∈ v.patch i w) : CAt ⊤ (seed v i) ζ := by
  have hframe : CAt ⊤ (Function.uncurry (frame i)) ((v.sail i).load ζ, v.cut i) := by
    simpa only [lab, X.tail_cons, X.cons_zero] using (pointAt h hζ le_rfl).frameCat
  have hs := hframe.chain (f := fun y => ((v.sail i).load y, v.cut i))
    ((h.load_reg (v.patch_mono _ (wide h) hζ)).prodMk contDiffAt_const)
  refine contDiffAt_pi.mpr fun k => hs.neg.clm_apply ?_
  exact ((solReg h i k).smooth (rigCons hζ le_rfl)).chain
    (contDiffAt_const.xcons contDiffAt_id)

theorem smooth (hx : Label x) : CAt ⊤ (cutSeed h i) x := by
  by_cases hb : x ∈ tsupport (bump h i)
  · rw [(bump h i).tsupport_eq] at hb
    have hl : x ∈ Labels (j.beam i).o w := ⟨hx, hb⟩
    exact (bump h i).contDiff.contDiffAt.smul
      ((seedCat h (show (v.sail i).store x ∈ v.patch i w from ⟨x, hl, rfl⟩)).chain
        ((h.sail i).store x (labels_mono (wide h) hl)).1)
  · refine (show CAt ⊤ (fun _ => (0 : Col)) x from contDiffAt_const).congr_of_eventuallyEq ?_
    apply notMem_tsupport_iff_eventuallyEq.mp
    exact mt (fun hx => tsupport_smul_subset_left (bump h i) _ hx) hb

theorem stereo_cut (hx : x ∈ Labels (j.beam i).o w₀) :
    Carve.Stereo (j.base.pull (vertex i x)) (q₀ i x) (cutSeed h i x) := by
  have hx' := labels_mono (inner h).le hx
  rw [cut_seed_eq h hx]
  have s := stereo h (show (v.sail i).store x ∈ v.patch i w from ⟨x, hx', rfl⟩)
  rwa [h.load_store (labels_mono (wide h) hx')] at s

theorem exists_seed (i : j.Id) : ∃ u, v.Seeded i u := by
  have hw := (inner h).le
  refine ⟨cutSeed h i, fun _ hx => smooth h hx, fun _ hx => stereo_cut h hx,
    (fun z k => sol v i k z), ?_, ?_, ?_⟩
  · rintro z ⟨ht, hζ, _⟩ _ _ k
    have hζ' := v.patch_mono _ hw hζ
    have hx := h.load_mem (hw.trans (wide h)) hζ
    change _ = _ • (mat i _ _ *ᵥ cutSeed h i ((v.sail i).load (X.tail z)) k)
    rw [cut_seed_eq h hx, h.store_load (v.patch_mono _ (wide h) hζ'),
      seed_eq h hζ' ht, send_inv h hζ' ht, inv_smul_smul₀
        (sub_ne_zero.mpr (onCone h hζ' ht).2.ne'), X.cons_tail]
  · exact fun z hz => .pi fun k => solReg h i k z (Mem.mono hz hw)
  · intro z hz
    change ordinary.Sym ⊤ (fun y k => sol v i k y - lifts j k (y 0)) z 1 _
    simp only [sol, add_sub_cancel_left]
    exact .pi fun k => corrReg h i k z (Mem.mono hz hw)

end
end Wind.Seeds

end

-- end internal

public section

open ER

variable {c : Source.Config} [c.Ready]

/-- Smooth vertex data, exact TT on the patch and matching incoming lifts up to the
prescribed error in ray coordinates (`Seeded`). -/
theorem Sound.exists_seeded {j : Focus.Job c} {v : Focus.Job.Venue j} (hv : v.Sound)
    (h : j.root.Deck j.D) (i) : ∃ b, v.Seeded i b := /-impl-/
  Focus.Job.Venue.Wind.Seeds.exists_seed ⟨hv, h⟩ i

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue
