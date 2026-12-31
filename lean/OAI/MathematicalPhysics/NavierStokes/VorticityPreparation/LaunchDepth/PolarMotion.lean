module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Change
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Sharp
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment

/-!
# Motions and the leaf thread

An identity-based analytic motion by non-expansive maps. Despite purely
pointwise analyticity, its spatial derivatives vary analytically in the
motion parameter. A differentiable field that varies analytically along the
motion has the same property for its derivatives.

Also each motion map is a change of variables. Thus space integrals vary
analytically when the integrand at the moved point does (given some
natural regularity, support, and uniformity).
We use this to build a thread from a leaf. The derivative property
amounts to differentiating in moving coordinates, as above. For the
average property we simultaneously move all integration points along
the leaf; on the horizontal variables this is an analytic motion, and
allows the observer to move either along the leaf or throughout a full
spatial width (at the averaging radius).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth.Polar

open Analysis.AsymptoticField Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol

variable [Scale] {n : ℕ}

/-- An analytic motion of space, through non-expansive maps. -/
structure Motion (g : 𝓡 → AsymptoticVector n → AsymptoticVector n) : Prop where
  reg {t} : ‖t‖ < 1 → Regular (g t)
  start : g 0 = id
  lip {t} : ‖t‖ < 1 → ∀ p q, ‖g t p - g t q‖ ≤ ‖p - q‖
  disc (p) : Disc (fun t => g t p)

namespace Motion

variable {g : 𝓡 → AsymptoticVector n → AsymptoticVector n} (hg : Motion g) {t : 𝓡}
include hg

lemma diff (ht : ‖t‖ < 1) : Differentiable 𝓡 (g t) :=
  differentiableOn_univ.mp (hg.reg ht).diff

lemma disc_jac (p) : Disc (fun t => jacobianWithin univ (g t) p) :=
  Disc.cjac (.of_forall hg.disc) (fun _ ht => (hg.reg ht).regAt univ_mem)

lemma det (p) : BDisc (fun t => (jacobianWithin univ (g t) p).det) 1 := by
  refine (hg.disc_jac p).det.bdisc fun t ht => ?_
  refine (norm_det_le _).trans (pow_le_one₀ (norm_nonneg _) ?_)
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  rw [jacobianWithin_apply, dirDerivWithin_univ]
  refine (norm_le_pi_norm _ i).trans ((ContinuousLinearMap.le_opNorm ..).trans ?_)
  rw [norm_asymptoticUnitVec, mul_one]
  exact (hg.diff ht p).hasFDerivAt.le_of_lip' zero_le_one
    (.of_forall fun x => by rw [one_mul]; exact hg.lip ht x p)

lemma det_zero (p) : (jacobianWithin univ (g 0) p).det = 1 := by simp [hg.start]

lemma inverse (p) : Disc (fun t => (jacobianWithin univ (g t) p)⁻¹) :=
  (hg.disc_jac p).matInv_of_norm_le (fun _ ht => by
    simpa [hg.det_zero] using (hg.det p).norm_le ht)

lemma det_pos (ht : ‖t‖ < 1) (p) : 0 < (jacobianWithin univ (g t) p).det := by
  have small := (hg.det p).norm_sub_le (y := t) (x := 0) (by simp) ht
  rw [hg.det_zero, zero_sub, norm_neg, mul_one] at small
  simpa using col_lt zero_le_one ((small.trans_lt ht).trans_le norm_one.ge)

/-- Derivatives of a field along a motion also vary analytically. Apply the
parameter argument in moving coordinates, then invert the Jacobian. -/
lemma disc_dirDerivWithin {f : AsymptoticVector n → 𝓡}
    (hd : Differentiable 𝓡 f)
    (ha : ∀ p, Disc (fun t => f (g t p))) (p v) :
    Disc (fun t => dirDerivWithin univ v f (g t p)) := by
  have h : Disc (fun t => fderiv 𝓡 (f ∘ g t) p) :=
    Disc.fderiv (.of_forall ha) fun _ ht => hd.comp (hg.diff ht) p
  refine (h.clm_apply ((hg.inverse p).mulVec (.const v))).congr fun t ht => ?_
  rw [fderiv_comp p (hd _) (hg.diff ht _), ContinuousLinearMap.comp_apply,
    ← dirDerivWithin_univ, ← dirDerivWithin_univ,
      dirDerivWithin_inv_jacobianWithin_mulVec (hg.det_pos ht p).ne']

/-- In fact a bijective isometry: a strict Lipschitz perturbation of identity. -/
lemma transport (ht : ‖t‖ < 1) :
    (∀ p q, ‖g t p - g t q‖ = ‖p - q‖) ∧ Function.Bijective (g t) := by
  have near p q : ‖(g t p - p) - (g t q - q)‖ ≤ ‖t‖ * ‖p - q‖ := by
    have path : BDisc (fun t => g t p - g t q) ‖p - q‖ :=
      ((hg.disc p).sub (hg.disc q)).bdisc fun _ h => hg.lip h p q
    rw [sub_sub_sub_comm]
    simpa [hg.start] using path.norm_sub_le ht (y := 0) (by simp)
  simpa using um_perturb (g := fun p => g t p - p) ht near

lemma isometry (ht : ‖t‖ < 1) : Isometry (g t) :=
  Isometry.of_dist_eq fun p q => by simpa only [dist_eq_norm] using (hg.transport ht).1 p q

lemma change (ht : ‖t‖ < 1) : IsChange univ (g t) where
  op := OpenRep.univ
  reg := hg.reg ht
  inj := (hg.isometry ht).injective.injOn
  det _ _ := (hg.det_pos ht _).ne'

lemma unit (ht : ‖t‖ < 1) (h0 : ‖g t 0‖ ≤ 1) (p) :
    ‖g t p‖ ≤ 1 ↔ ‖p‖ ≤ 1 := by
  have e : ‖g t p - g t 0‖ = ‖p‖ := by simpa using (hg.transport ht).1 p 0
  rw [← e]
  exact ⟨fun hp => um_sub hp h0, fun hp => um_pass hp h0⟩

/-- Analytic parameter integration with moving coordinates. Assume NI per
slice and support in the unit ball; assume uniform analytic control at each
point of that ball, evaluated *after* motion. -/
lemma space {f : 𝓡 → AsymptoticVector n → 𝓡} {A : ℝ}
    (h0 : ∀ t, ‖t‖ < 1 → ‖g t 0‖ ≤ 1)
    (hn : ∀ t, ‖t‖ < 1 → NearlyInternal (f t))
    (hs : ∀ t, ‖t‖ < 1 → ∀ p, 1 < ‖p‖ → f t p = 0)
    (hd : ∀ p, ‖p‖ ≤ 1 → BDisc (fun t => f t (g t p)) A) :
    BDisc (fun t => spaceIntegral (f t)) A := by
  let m t p := (jacobianWithin univ (g t) p).det * f t (g t p)
  have cov t (ht : ‖t‖ < 1) :
      Spaceable (m t) ∧ spaceIntegral (m t) = spaceIntegral (f t) := by
    simpa only [abs_of_pos (hg.det_pos ht _), smul_eq_mul] using
      (hg.change ht).pull_global (hg.transport ht).2.2 ⟨hn t ht, 1, hs t ht⟩
  have hms t (ht : ‖t‖ < 1) (p) (hp : 1 < ‖p‖) : m t p = 0 := by
    simp [m, hs t ht _ (not_le.mp (mt (hg.unit ht (h0 t ht) p).mp hp.not_ge))]
  have hmd p : BDisc (fun t => m t p) A := by
    by_cases hp : ‖p‖ ≤ 1
    · simpa using (hg.det p).mul (hd p hp)
    have hA := (hd 0 (by simp)).nonneg
    exact ((BDisc.const 0).weaken (by simpa)).congr
      (fun t ht => (hms t ht p (not_le.mp hp)).symm)
  have hi : BDisc (fun t => spaceIntegral (m t)) A := by
    simpa using BDisc.spaceIntegral zero_le_one hmd (fun t ht => (cov t ht).1.ni) hms
  exact hi.congr fun t ht => (cov t ht).2

end Motion

/-! ## Horizontal averages -/

open Asymptotic.Wind

variable {A B R : ℝ} {f : AsymptoticVector3 → 𝓡}
  {k : AsymptoticVector2 × AsymptoticVector2 → 𝓡} {r s : 𝓡}

namespace Window
variable (hk : Window k B)
include hk

lemma ni_integrand (hf : NearlyInternal f) (r s : 𝓡) :
    NearlyInternal (fun q : AsymptoticVector3 × AsymptoticVector2 => k
      (hor q.1, q.2) * f (q.1 + mk3 (r • q.2) s)) :=
  (hk.ni.after ((NearlyInternalOn.id.fst.clm hor).prod NearlyInternalOn.id.snd)).mul
    (hf.after (NearlyInternalOn.id.fst.add
      (NearlyInternalOn.mk3 ((NearlyInternalOn.const r).smul NearlyInternalOn.id.snd) (.const s))))

lemma cut_integrand (f : AsymptoticVector3 → 𝓡) (r s : 𝓡) (p h) (hh : 1 < ‖h‖) :
    k (hor p, h) * f (p + mk3 (r • h) s) = 0 := by
  rw [hk.cut _ h hh, zero_mul]

lemma space (hf : NearlyInternal f) (r s : 𝓡) (p : AsymptoticVector3) :
    Spaceable (fun h => k (hor p, h) * f (p + mk3 (r • h) s)) :=
  ⟨(hk.ni_integrand hf r s).after (f := fun x => (p, x))
    ((NearlyInternalOn.const _).prod NearlyInternalOn.id),
    1, hk.cut_integrand f r s p⟩

lemma ni_avg (hf : NearlyInternal f) (r s : 𝓡) : NearlyInternal (hAvg r s k f) := by
  unfold hAvg
  exact NearlyInternalOn.spaceIntegral ((hk.ni_integrand hf r s).mono (subset_univ _))
    ⟨1, fun p _ => hk.cut_integrand f r s p⟩

/-- A simultaneous motion of the integration variables gives analyticity of
the horizontal average on a chosen disc. -/
lemma moved (hf : NearlyInternal f) (p : AsymptoticVector3)
    {δ : 𝓡 → AsymptoticVector3} (hd : BDisc δ 1)
    {g : 𝓡 → AsymptoticVector2 → AsymptoticVector2} (hg : Motion g)
    (h0 : ∀ t, ‖t‖ < 1 → ‖g t 0‖ ≤ 1)
    (h : ∀ x, BDisc (fun t => f (p + δ t + mk3 (r • g t x) s)) A) :
    BDisc (fun t => hAvg r s k f (p + δ t)) (B * A) := by
  unfold hAvg
  refine hg.space h0 (fun _ _ => (hk.space hf r s _).ni)
    (fun _ _ => hk.cut_integrand f r s _) ?_
  intro x hx
  have path : BDisc (fun t => (hor (δ t), g t x)) 1 :=
    ((hd.disc.map hor).prodMk (hg.disc x)).bdisc fun t ht =>
      max_le ((norm_hor_le _).trans (hd.norm_le ht)) ((hg.unit ht (h0 _ ht) x).mpr hx)
  have hk' : BDisc (fun t => k (hor (p + δ t), g t x)) B := by
    refine (hk.disc.bdisc_apply (.univ_norm one_pos) path (x := (hor p, 0)) trivial).congr
      fun t _ => ?_
    change k (hor p + hor (δ t), 0 + g t x) = _
    rw [map_add, zero_add]
  exact hk'.mul (h x)

end Window

/-! ## Leaf thread -/

section Leaf
variable (L : Leaf)

lemma disp_zero (p) : L.disp 0 p = 0 := by
  simpa using L.small 0 (by simp) p

-- Re-export without a public import of the leaf estimates.
lemma disp_disc (p) : BDisc (fun t => L.disp t p) 1 := L.bdisc_disp p

lemma fly : Motion L.fly where
  reg {t} ht := RegularOn.id.add (L.reg.comp ((RegularOn.const t).prod RegularOn.id) (fun _ _ => ht))
  start := funext fun p => by simp [Leaf.fly, Polar.disp_zero]
  disc p := (Disc.const p).add (Polar.disp_disc L p).disc
  lip {t} ht p q := by
    rw [Leaf.fly, Leaf.fly, add_sub_add_comm]
    exact um_add le_rfl ((L.lip t ht p q).trans
      (mul_le_of_le_one_left (norm_nonneg _) ht.le))

lemma on_slow (hf : HasWidth f 1) : L.On f := by
  obtain ⟨_, _, hf⟩ := hf
  exact fun p => (hf.bdisc_apply (.univ_norm one_pos) (disp_disc L p) trivial).disc

lemma on_dirDerivWithin (hR : 0 < R) (hw : HasWidth f R) (h : L.On f) (v) :
    L.On (dirDerivWithin univ v f) := by
  obtain ⟨_, _, d⟩ := hw
  exact fun p => (fly L).disc_dirDerivWithin
    (fun _ => d.differentiableAt (.univ_norm hR) trivial) h p v

/-- The two required discs at once. To move the observation point by
`δ t`, flow all sampled points along corresponding leaves; this amounts
to moving the horizontal integration variable by an analytic motion. -/
lemma along (hk : Window k B)
    (hn : NearlyInternal f) (hb : ∀ p, ‖f p‖ ≤ A) (hf : L.On f)
    (hr : r ≠ 0) (hs : ‖s‖ ≤ ‖r‖)
    (p) {δ : 𝓡 → AsymptoticVector3} (hd : BDisc δ 1) (hz : δ 0 = 0)
    (a : 𝓡) (ha : ‖a‖ ≤ 1)
    (hv : ∀ t, ‖t‖ < 1 → δ t 2 = a * t)
    (he : ∀ t, ‖t‖ < 1 → ‖L.disp (a * t) p - δ t‖ ≤ ‖r‖) :
    BDisc (fun t => hAvg r s k f (p + δ t)) (B * A) := by
  let q x := p + mk3 (r • x) s
  let ℓ t := L.fly (a * t)
  have sm {t : 𝓡} (ht : ‖t‖ < 1) : ‖a * t‖ < 1 := (um_mul_left ha le_rfl).trans_lt ht
  let g t x := r⁻¹ • hor (ℓ t (q x) - (p + δ t))
  have move t (ht : ‖t‖ < 1) x :
      p + δ t + mk3 (r • g t x) s = ℓ t (q x) := by
    apply ext_hor
    · simp [g, smul_inv_smul₀ hr]
    · simp [ℓ, q, Leaf.fly, L.axial _ (sm ht), hv t ht]
      exact add_right_comm ..
  have motion : Motion g := by
    constructor
    · intro t ht
      have hq : Regular q := (RegularOn.const p).add
        (RegOn.mk3 ((RegularOn.const r).smul RegularOn.id) (RegularOn.const s))
      have hℓ := ((fly L).reg (sm ht)).after hq
      exact (RegularOn.const _).smul ((hℓ.sub (RegularOn.const _)).clm hor)
    · funext x
      simp [g, hz, ℓ, (fly L).start, q, inv_smul_smul₀ hr]
    · intro t ht x y
      have le : ‖ℓ t (q x) - ℓ t (q y)‖ ≤ ‖q x - q y‖ := (fly L).lip (sm ht) ..
      rw [← move t ht x, ← move t ht y] at le
      simpa [q, ← mk3_sub, ← smul_sub, norm_smul, norm_pos_iff.mpr hr] using le
    · intro x
      have plot : Disc (fun t => ℓ t (q x)) :=
        (Disc.const _).add ((disp_disc L _).scale ha).disc
      exact (Disc.const _).smul ((plot.sub ((Disc.const _).add hd.disc)).map hor)
  refine hk.moved hn p hd motion ?_ ?_
  · intro t ht
    have hq : ‖q 0 - p‖ ≤ ‖r‖ := by simpa [q] using hs
    have le : ‖ℓ t (q 0) - (p + δ t)‖ ≤ ‖r‖ := by
      refine um_trans (((fly L).lip (sm ht) ..).trans hq) ?_
      simpa [ℓ, Leaf.fly] using he t ht
    dsimp only [g]
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hr), mul_one]
    exact (norm_hor_le _).trans le
  · intro x
    have path : BDisc (fun t => f (L.fly t (q x))) A :=
      (hf _).bdisc fun _ _ => hb _
    exact (path.scale ha).congr fun t ht => congrArg f (move t ht x).symm

/-- Leaf regularity of the horizontal average; also, full analytic discs
at the averaging radius. The input needn't have any such transverse
regularity. -/
lemma average_leaf (hn : NearlyInternal f) (hb : ∀ p, ‖f p‖ ≤ A) (hf : L.On f)
    (hr : r ≠ 0) (hr1 : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ ‖r‖) (hk : Window k B) :
    L.On (hAvg r s k f) ∧
    DiscMap 𝓡 univ {v | ‖v‖ ≤ ‖r‖} (hAvg r s k f) (B * A) := by
  constructor
  · intro p
    refine (along L hk hn hb hf hr hs p (disp_disc L p) (disp_zero L p) 1
      (by simp) ?_ ?_).disc
    · intro t ht
      rw [L.axial t ht, one_mul]
    · simp
  · intro p _ v hv
    have h2 := (norm_le_pi_norm v 2).trans hv
    have hd : BDisc (fun t : 𝓡 => t • v) 1 :=
      (Disc.id.smul (.const v)).bdisc fun t ht => (um_smul_left ht.le hv).trans hr1
    refine along L hk hn hb hf hr hs p hd (zero_smul _ _) (v 2) (h2.trans hr1)
      (fun _ _ => mul_comm ..) ?_
    intro t ht
    have h : ‖v 2 * t‖ < 1 := (um_mul_left (h2.trans hr1) le_rfl).trans_lt ht
    exact um_sub ((L.small _ h p).trans (um_mul_right h2 ht.le)) (um_smul_left ht.le hv)

/-- The thread of fields analytic along a leaf. -/
def makeThread : Thread where
  shade := Shade.all fun p => Shade.discOn (fun t => L.fly t p)
  of_slow := on_slow L
  derivative := on_dirDerivWithin L
  average := average_leaf L

end Leaf

end VorticityPreparation.LaunchDepth.Polar

/-! ## Shades and integration -/

namespace VorticityPreparation.LaunchDepth.Shade

open Analysis.AsymptoticField Set Function
open scoped FastCol

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable (S : Shade I) {w : Weight} {d : ℕ} {f : I → AsymptoticVector d → 𝓡} {A : ℝ}

private lemma cube (hf : ∀ x, S.fit (fun i => f i x) w)
    (ni : NearlyInternal (uncurry f)) (bd : ∀ i x, ‖f i x‖ ≤ A) (r) :
    S.fit (fun i => cubeIntegral r (f i)) w := by
  induction d with
  | zero => exact hf 0
  | succ d ih =>
    simp only [cubeIntegral]
    refine S.ci (A := ‖r‖ ^ d * A) (fun t _ => ih (fun _ => hf _)
      (ni.after (NearlyInternalOn.id.fst.prod
        (NearlyInternalOn.fin_cons (NearlyInternalOn.const t) NearlyInternalOn.id.snd)))
      (fun i x => bd i _)) ?_ ?_
    · exact NearlyInternalOn.cubeIntegral (ni.after
        (NearlyInternalOn.id.fst.fst.prod
          (NearlyInternalOn.fin_cons NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd)))
    · exact fun i t _ => norm_cubeIntegral_le
        (ni.after ((NearlyInternalOn.const i).prod (NearlyInternalOn.fin_cons
          (NearlyInternalOn.const t) NearlyInternalOn.id))) (fun _ _ => bd i _)

/-- As for interval integrals, shade membership passes to space integrals.
Used in constructing and applying threads. -/
lemma space (hf : ∀ x, S.fit (fun i => f i x) w)
    (ni : NearlyInternal (uncurry f)) (bd : ∀ i x, ‖f i x‖ ≤ A)
    (supp : UniformSupportOn (uncurry f) univ) :
    S.fit (fun i => spaceIntegral (f i)) w :=
  let ⟨r, hr⟩ := (NearlyInternalOn.eventually_space_eq (ni.mono (subset_univ _)) supp).exists
  S.congr (S.cube hf ni bd r) (fun i => (hr (mem_univ i)).symm)

end VorticityPreparation.LaunchDepth.Shade

end

end OAI.MathematicalPhysics.NavierStokes
