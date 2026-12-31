module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalDataJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice

-- internal

/-!
# Initial data completion and constraint velocity

See `Seam` for the velocity construction; here we prove its
specification `sliceVelocity_iff`. This achieves vanishing C on
a slice. For the C auxiliary wave we want zero initial velocity
too. This follows from the constraint equations, by projecting
the reduced equations on the normal (`Frozen.pd_C_zero`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Tensor

open Filter Topology
open scoped Accelerate FastAdditive

lemma unpack_adm {h : Mat 3} (N : ℝ) (β : X 3) (hh : h.Symm) :
    unpack (pack (Mat.adm N β h)) = Mat.adm N β h := /-impl-/ by
  have hs : (Mat.adm N β h).Symm := Mat.Symm.of_bil fun v w => by
    rw [Mat.bil_adm, Mat.bil_adm, mul_right_comm _ (v 0), hh.bil]
  exact unpack_pack_eq hs

lemma temporal_pack_adm {h : Mat 3} {N : ℝ} (β : X 3)
    (hN : 0 < N) (hh : h.PosDef) :
    Temporal (unpack (pack (Mat.adm N β h))) := /-impl-/ by
  rw [unpack_adm N _ hh.symm]
  exact Mat.temporal_adm hN _ hh

/-! ## Pointwise calculation -/

section
variable {g : Ten ℝ} (hg : Temporal (unpack g)) (dg : Fin 3 → Ten ℝ) (a : Aux ℝ)
include hg

/-- The velocity dependence of second fundamental form. -/
lemma sliceK_slope (v : Ten ℝ) :
    (2 * Mat.lapse (unpack g)) •
      (sliceK g (Fin.cons v dg) a - sliceK g (Fin.cons 0 dg) a)
      = Mat.slice (unpack v) := /-impl-/ by
  have norm : (Mat.lapse (unpack g))^2 * unpack (invTen g) 0 0 = -1 := by
    rw [invTen_unpack, hg.inv_zero, mul_neg, mul_inv_cancel₀ (pow_ne_zero _ hg.lapse_pos.ne')]
  ein_tensor [sliceK, Mat.slice, Raw.gamma_pair, Fin.sum_univ_succ (n := 3), Raw.physD,
    Fin.cons_zero, Fin.cons_succ] with [norm]

lemma C_time_change (v : Ten ℝ) (b : X 4) :
    Raw.C g (invTen g)
      (Fin.cons (v - (2 * normalizer g) • Raw.symMul dtCov b) dg) a =
        Raw.C g (invTen g) (Fin.cons v dg) a - b := /-impl-/ by
  have e : Fin.cons (v - (2 * normalizer g) • Raw.symMul dtCov b) dg =
      (Fin.cons v dg : Four (Ten ℝ)) +
        (fun i => (-dtCov i * (2 * normalizer g)) • Raw.symMul dtCov b) := by
    funext i
    cases i using Fin.cases <;> simp [dtCov, sub_eq_add_neg]
  rw [e, Raw.C_add_p]
  ein_tensor [Raw.lorenz, Raw.symMul, dtCov, Pi.single_apply] with [mul_normalizer hg]

lemma same_slice_time (v w : Ten ℝ)
    (e : Mat.slice (unpack v) = Mat.slice (unpack w)) :
    ∃ b : X 4, w = v - (2 * normalizer g) • Raw.symMul dtCov b := /-impl-/ by
  refine ⟨fun i => unpack (invTen g) 0 0 *
    (unpack (v-w) i 0 - half * dtCov i * unpack (v-w) 0 0), ?_⟩
  apply unpack_injective
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  all_goals
    ein_tensor [dtCov, Raw.symMul, Mat.slice, Pi.single_eq_same, Pi.single_eq_of_ne
      (Fin.succ_ne_zero _)] with [e, mul_normalizer hg]

lemma velocity_cons {k : Mat 3} (hk : k.Symm) (w : Ten ℝ) :
    w = velocity g dg k a ↔
      sliceK g (Fin.cons w dg) a = k ∧ Raw.C g (invTen g) (Fin.cons w dg) a = 0 := /-impl-/ by
  let base := sliceK g (Fin.cons 0 dg) a
  let h := (2 * Mat.lapse (unpack g)) • (k - base)
  let v := pack (Mat.adm 0 0 h)
  let c := Raw.C g (invTen g) (Fin.cons v dg) a
  have hb : base.Symm := (Mat.slice_symm (unpack_symm _)).smul _
  have hv : Mat.slice (unpack v) = h := by
    unfold v
    rw [unpack_adm _ _ ((hk.sub hb).smul _), Mat.slice_adm]
  constructor
  · intro e
    change w = v - _ • Raw.symMul dtCov c at e
    rw [e, C_time_change hg]
    refine ⟨?_, sub_self _⟩
    have nz := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hg.lapse_pos.ne'
    apply sub_left_injective (b := base)
    apply smul_right_injective _ nz
    dsimp only [base]
    rw [sliceK_slope hg]
    change _ = h
    rw [← hv]
    ein_tensor [Mat.slice, Raw.symMul, dtCov, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
  · rintro ⟨s, z⟩
    have e := sliceK_slope hg dg a w
    rw [s] at e
    obtain ⟨b, t⟩ := same_slice_time hg v w (hv.trans e)
    rw [t, C_time_change hg] at z
    rw [← sub_eq_zero.mp z] at t
    exact t

end

lemma velocity_iff {g : Ten ℝ} {k : Mat 3} {p : Four (Ten ℝ)} {a : Aux ℝ}
    (hg : Temporal (unpack g)) (hk : k.Symm) :
    p 0 = velocity g (fun i => p i.succ) k a ↔
      sliceK g p a = k ∧ Raw.C g (invTen g) p a = 0 := /-impl-/ by
  change _ = velocity g (Fin.tail p) k a ↔ _
  rw [velocity_cons hg _ _ hk, Fin.cons_self_tail]

/-! ## Regularity -/

section Regularity
open scoped PolyRel.Tactic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r : ℕ∞}

lemma pack_adm_cAt {N : E → ℝ} {β : E → X 3} {h : E → Mat 3}
    (hN : CAt r N x) (hβ : CAt r β x) (hh : CAt r h x) :
    CAt r (fun y => pack (Mat.adm (N y) (β y) (h y))) x := /-impl-/ by
  have m := hN.prodMk (hβ.prodMk hh)
  have := ((Mat.adm_reg _).lower le_top).chain m
  exact CAt.pack this

variable {g : E → Ten ℝ} {p : E → Four (Ten ℝ)} {a : E → Aux ℝ}
    {k : E → Mat 3} {dg : E → Fin 3 → Ten ℝ}

lemma sliceK_cAt
    (hg : CAt r g x) (hp : CAt r p x) (ha : CAt r a x)
    (ht : Temporal (unpack (g x))) :
    CAt r (fun y => sliceK (g y) (p y) (a y)) x := /-impl-/ by
  have mu := ((invTen_cAt ht.lorentz.det).lower le_top).chain hg
  have c : CAt r (fun y => Raw.gamma (invTen (g y))
      (Raw.physD (g y) (p y) (Raw.z (a y))) 0) x := by polysmooth
  have m := ((Mat.slice_reg _).lower le_top).chain c.unpack
  exact ((ht.lapse_reg.lower le_top).comp x (f := fun y => unpack (g y)) hg.unpack).smul m

lemma velocity_cAt
    (hg : CAt r g x) (hd : CAt r dg x) (hk : CAt r k x) (ha : CAt r a x)
    (ht : Temporal (unpack (g x))) :
    CAt r (fun y => velocity (g y) (dg y) (k y) (a y)) x := /-impl-/ by
  have cons {v : E → Ten ℝ} (hv : CAt r v x) :
      CAt r (fun y => (Fin.cons (v y) (dg y) : Four (Ten ℝ))) x := by
    refine contDiffAt_pi.mpr fun i => ?_
    cases i using Fin.cases
    · exact hv
    · exact contDiffAt_pi.mp hd _
  have m := sliceK_cAt hg (cons (v := fun _ => 0) contDiffAt_const) ha ht
  have n := (ht.lapse_reg.lower le_top).comp x (f := fun y => unpack (g y)) hg.unpack
  let v y := pack (Mat.adm 0 0 ((2 * Mat.lapse (unpack (g y))) •
    (k y - sliceK (g y) (Fin.cons 0 (dg y)) (a y))))
  have hv : CAt r v x :=
    pack_adm_cAt contDiffAt_const contDiffAt_const ((contDiffAt_const.mul n).smul (hk.sub m))
  change CAt r (fun y => v y - (2 * normalizer (g y)) • Raw.symMul dtCov
    (Raw.C (g y) (invTen (g y)) (Fin.cons (v y) (dg y)) (a y))) x
  have mu := ((invTen_cAt ht.lorentz.det).lower le_top).chain hg
  have r0 : unpack (invTen (g x)) 0 0 ≠ 0 := by rw [invTen_unpack]; exact ht.inv_zero_neg.ne
  have mr := ((normalizer_cAt ht.lorentz.det r0).lower le_top).chain hg
  have hp := cons hv
  polysmooth

end Regularity

variable {g : TenF} {g₀ : X 3 → Ten ℝ} {k : X 3 → Mat 3} {a₀ : X 3 → Aux ℝ}
    {s : Frozen} {ell : ScalF} {t : ℝ} {x : X 3}

lemma sliceVelocity_cAt {r : ℕ∞}
    (hg : CAt (r+1) g₀ x) (hk : CAt r k x) (ha : CAt r a₀ x)
    (ht : Temporal (unpack (g₀ x))) :
    CAt r (sliceVelocity g₀ k a₀) x := /-impl-/ by
  exact velocity_cAt (hg.lower le_self_add) (contDiffAt_pi.mpr fun i => hg.pd i le_rfl) hk ha ht

/-! ## Actual fields -/

local notation "q" => (X.cons t x)

lemma pd_seam {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {f₀ : X 3 → E}
    (hf : CAt 1 f q) (h : ∀ᶠ y in 𝓝 x, f (X.cons t y) = f₀ y) (i : Fin 3) :
    pd i.succ f q = pd i f₀ x := /-impl-/
  (pd_slice i hf.diff1).symm.trans (pd_congr i h)

lemma induced_snd_eq {a : Aux ℝ}
    (hg : CAt 1 g q) (ht : Temporal (unpack (g q))) (he : CAt 1 ell q)
    (hz : Raw.z a = grad4 ell q) :
    (induced (X.cons t) (tensor (physical ell g))).2 x =
      Real.exp (ell q) • sliceK (g q) (grad4 g q) a := /-impl-/ by
  have hp : Temporal (tensor (physical ell g) q) := physical_temporal ht
  refine (congrArg Prod.snd ((induced_cons hp).trans (Loc.data_eq hp))).trans ?_
  have m : tensor (physical ell g) q = Real.exp (2*ell q) • unpack (g q) := rfl
  have sqrt : Real.sqrt (Real.exp (2*ell q)) = Real.exp (ell q) := by
    rw [two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  dsimp only
  rw [m, Mat.lapse_smul (Real.exp_pos _), sqrt, mul_smul,
    ← unpack_gammaPhys hg ht.lorentz.det he, sliceK, hz]

/-- Unique velocity achieving prescribed second form (exp(ℓ) times k)
and zero gauge residual on a seam. -/
lemma sliceVelocity_iff
    (hg : CAt 1 g q) (he : CAt 1 ell q)
    (hz : Raw.z (s.a q) = grad4 ell q)
    (ht : Temporal (unpack (g₀ x))) (hk : (k x).Symm)
    (h0 : ∀ᶠ y in 𝓝 x, g (X.cons t y) = g₀ y) (ha : s.a q = a₀ x) :
    pd 0 g q = sliceVelocity g₀ k a₀ x ↔
      (induced (X.cons t) (tensor (physical ell g))).2 x = Real.exp (ell q) • k x ∧
      s.C g q = 0 := /-impl-/ by
  have e : g q = g₀ x := h0.self_of_nhds
  have hp : Temporal (unpack (g q)) := e.symm ▸ ht
  have d : (fun i => pd i g₀ x) = fun i => grad4 g q i.succ :=
    funext fun i => (pd_seam hg h0 i).symm
  rw [induced_snd_eq hg hp he hz,
    (smul_right_injective _ (Real.exp_ne_zero _)).eq_iff, sliceVelocity, d, ← e, ← ha]
  exact velocity_iff (p := grad4 g q) hp hk

lemma sliceVelocity_iff_unscaled
    (hg : CAt 1 g q) (hz : Raw.z (s.a q) = 0)
    (ht : Temporal (unpack (g₀ x))) (hk : (k x).Symm)
    (h0 : ∀ᶠ y in 𝓝 x, g (X.cons t y) = g₀ y) (ha : s.a q = a₀ x) :
    pd 0 g q = sliceVelocity g₀ k a₀ x ↔
      (induced (X.cons t) (tensor g)).2 x = k x ∧ s.C g q = 0 := /-impl-/ by
  have z : Raw.z (s.a q) = grad4 (0 : ScalF) q := by rw [hz, grad4_zero]; rfl
  simpa [physical_zero] using
    sliceVelocity_iff (k := k) (ell := 0) hg contDiffAt_const z ht hk h0 ha

/-! ## Projection on the unit normal -/

/-- Noncharacteristicity of the divergence-of-B operator at the time covector
(here we feed B the derivative dt ⊗ b, then contract with dt). -/
lemma revB_time {v : Ten ℝ} (ht : Temporal (unpack v)) (a : Aux ℝ) (b : X 4) :
    Mat.mv (unpack (-Raw.B v (invTen v) a 0 (fun i => dtCov i • b)))
        ((Mat.inv (unpack v)).mv dtCov) =
      (half * Mat.inv (unpack v) 0 0) • b := /-impl-/ by
  rw [← invTen_unpack]
  ein_tensor [Mat.mv, dtCov, Pi.single_apply, Raw.B, Raw.symMul, Raw.rev, Raw.tr]
    with [invTen_isInv_temporal ht]

/-- Projection of the reduced equations on the initial unit normal
gives zero velocity for C. -/
lemma Frozen.pd_C_zero {Λ : ℝ}
    (hg : CAt 2 g q) (ht : Temporal (unpack (g q)))
    (he : CAt 2 ell q) (ha : CAt 1 s.a q)
    (hz : ∀ᶠ y in 𝓝 q, Raw.z (s.a y) = grad4 ell y)
    (hl : s.lam q = Λ * Real.exp (2 * ell q)) (hf : s.f q = 0)
    (hc : let d := induced (X.cons t) (tensor (physical ell g))
          ConstraintsAt Λ d.1 d.2 x)
    (hC : ∀ᶠ y in 𝓝 x, s.C g (X.cons t y) = 0) (hF : s.F g q = 0) :
    pd 0 (s.C g) q = 0 := /-impl-/ by
  have hd := ht.lorentz.det
  have m := tensor_temporalAt (physical_cAt hg he) (physical_temporal ht)
  have orth := induced_ortho m hc
  have res := (F_zero_iff _ ht).mp hF
  rw [stress_eq hg hd ha, ein_eq ha he hz, hl, hf, sub_zero, add_eq_zero_iff_eq_neg] at res
  have stress : StableAttractors.ein (tensor (physical ell g)) q + Λ • tensor (physical ell g) q =
      unpack (-s.B g (s.C g) q) := by
    rw [← res, unpack_add, unpack_einPhys hg hd he, mul_smul]
    rfl
  let b := pd 0 (s.C g) q
  have dc : grad4 (s.C g) q = (fun i => dtCov i • b) := by
    have reg := C_cAt (k := 1) hg ht ha
    funext i
    cases i using Fin.cases with
    | zero => simp [dtCov, b, grad4]
    | succ i =>
      rw [grad4, pd_seam (f₀ := fun _ => 0) reg hC i, pd_const]
      simp [dtCov]
  have scale : tensor (physical ell g) q =
      Real.exp (2*ell q) • unpack (g q) := rfl
  rw [stress, scale, Mat.normal_smul (Real.exp_pos _), Mat.normal, Mat.mv_smul,
    Mat.mv_smul, B, hC.self_of_nhds, dc, revB_time ht] at orth
  have p := ht.lapse_pos
  have n := ht.inv_zero_neg
  have h : (half : ℝ) ≠ 0 := by norm_num [half]
  have u : 0 < Real.sqrt (Real.exp (2 * ell q)) := by positivity
  simpa [smul_eq_zero, n.ne, p.ne', h, u.ne'] using orth

lemma Frozen.pd_C_zero_unscaled {Λ : ℝ}
    (hg : CAt 2 g q) (ht : Temporal (unpack (g q)))
    (ha : CAt 1 s.a q)
    (hz : ∀ᶠ y in 𝓝 q, Raw.z (s.a y) = 0)
    (hl : s.lam q = Λ) (hf : s.f q = 0)
    (hc : let d := induced (X.cons t) (tensor g)
          ConstraintsAt Λ d.1 d.2 x)
    (hC : ∀ᶠ y in 𝓝 x, s.C g (X.cons t y) = 0) (hF : s.F g q = 0) :
    pd 0 (s.C g) q = 0 := /-impl-/ by
  exact pd_C_zero (Λ := Λ) (ell := 0) hg ht contDiffAt_const ha
    (by rw [grad4_zero]; exact hz) (by simp [hl]) hf (by rw [physical_zero]; exact hc) hC hF

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
