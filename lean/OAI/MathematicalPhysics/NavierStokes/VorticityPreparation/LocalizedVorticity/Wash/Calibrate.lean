module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.Focus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract
import OAI.Analysis.VectorCalculus.Complex
import Mathlib.Analysis.LocallyConvex.HahnBanach
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.Interpolation

/-!
# Calibration

Run powers of the reference cycle on the compact template. Normalize
the final field to centered tap one, and use it (trimmed) as the common
profile. For other packets, their final centered tap is the coefficient.
Subtracting that multiple kills the final tap, so contraction gives
exponential accuracy to the rank-one model on the whole cube.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Wash

open Set
open scoped FastNormed FastVector ComplexConjugate

/-!
## Extension of packet calibration functionals

We calibrate on smooth solenoidal packets. It's convenient for estimates
and approximation that the functional has an extension to arbitrary fields,
bounded on bounded fields for the sup norm, and still close to the leading
functional on continuous bounded fields. We use Hahn–Banach for the leading
functional and for the small error separately.
-/

def mirror (f : VF) : VF := fun x => conjVec (f x)

section
variable {f g : VF} {A B : ℝ}

theorem mirror_mirror (f : VF) : mirror (mirror f) = f :=
  funext fun _ => conjVec_conjVec _

theorem mirror_add (f g : VF) : mirror (f + g) = mirror f + mirror g :=
  funext fun x => map_add conjVec (f x) (g x)

theorem mirror_smul (c : ℂ) (f : VF) : mirror (c • f) = conj c • mirror f := by
  ext; simp [mirror]

theorem mirror_sup (h : SupLe f A) : SupLe (mirror f) A :=
  fun x => (norm_conjVec _).trans_le (h x)

theorem mirror_sol (h : Sol f) : Sol (mirror f) := by
  refine ⟨((conjVec : C3 →L[ℝ] C3).contDiff.comp h.smooth :), ?_⟩
  funext x
  unfold mirror conjVec
  rw [coordDivergence_mapVec _ (h.diff x), h.div, Pi.zero_apply, map_zero]

theorem mirror_isPacket (h : IsPacket A f) : IsPacket A (mirror f) :=
  ⟨mirror_sol h.toSol, fun x hx => by rw [mirror, h.supp hx, map_zero]⟩

-- Marked noncomputable explicitly to avoid a compiler (boxing) panic.
private noncomputable def bounded : Submodule ℂ VF where
  carrier := {f | ∃ A, SupLe f A}
  zero_mem' := ⟨_, .zero⟩
  add_mem' := by
    rintro f g ⟨_, h⟩ ⟨_, k⟩
    exact ⟨_, h.add k⟩
  smul_mem' := by
    rintro c f ⟨_, h⟩
    exact ⟨_, h.smul c⟩

private theorem bound (f : bounded) : SupLe f.1 (size f.1) := by
  obtain ⟨_, h⟩ := f.2
  exact h.tight

private noncomputable def seminorm : Seminorm ℂ bounded :=
  .ofSMulLE (fun f => size f.1)
    (le_antisymm SupLe.zero.size_le (size_nonneg _))
    (fun f g => ((bound f).add (bound g)).size_le)
    (fun c f => ((bound f).smul c).size_le)

private noncomputable def sym (L : VF →ₗ[ℂ] ℂ) : VF →ₗ[ℂ] ℂ where
  toFun f := (L f + conj (L (mirror f))) / 2
  map_add' f g := by
    rw [mirror_add, map_add, map_add, map_add]
    ring
  map_smul' c f := by
    rw [mirror_smul, map_smul, map_smul]
    simp only [RingHom.id_apply, smul_eq_mul, map_mul, starRingEnd_self_apply]
    ring

private theorem sym_apply (L : VF →ₗ[ℂ] ℂ) (f : VF) :
    sym L f = (L f + conj (L (mirror f))) / 2 := rfl

private theorem extend (p : VF → Prop) (L : VF → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (zero : p 0)
    (add : ∀ {f g}, p f → p g → p (f + g))
    (smul : ∀ (c : ℂ) {f}, p f → p (c • f))
    (real : ∀ {f}, p f → p (mirror f))
    (la : ∀ {f g}, p f → p g → L (f + g) = L f + L g)
    (ls : ∀ (c : ℂ) {f}, p f → L (c • f) = c * L f)
    (lr : ∀ {f}, p f → L (mirror f) = conj (L f))
    (lb : ∀ {f A}, p f → SupLe f A → ‖L f‖ ≤ K * A) :
    ∃ T : VF →ₗ[ℂ] ℂ,
      (∀ f, T (mirror f) = conj (T f)) ∧
      (∀ {f A}, SupLe f A → ‖T f‖ ≤ K * A) ∧
      (∀ {f A}, p f → SupLe f A → T f = L f) := by
  let S : Submodule ℂ bounded :=
    { carrier := {f | p f.1}
      zero_mem' := zero
      add_mem' := fun hf hg => add hf hg
      smul_mem' := fun c _ hf => smul c hf }
  let F : S →ₗ[ℂ] ℂ :=
    { toFun := fun f => L f.1.1
      map_add' := fun f g => la f.2 g.2
      map_smul' := fun c f => ls c f.2 }
  let k : NNReal := ⟨K, hK⟩
  obtain ⟨G, eqG, bdG⟩ := Module.Dual.exists_extension_of_le_seminorm S F
    (p := k • seminorm)
    (fun f => lb f.2 (bound f.1))
  obtain ⟨T, eqT⟩ := LinearMap.exists_extend G
  have t (f : bounded) : T f.1 = G f := DFunLike.congr_fun eqT f
  have bt {f A} (h : SupLe f A) : ‖T f‖ ≤ K * A := by
    let x : bounded := ⟨f, ⟨_, h⟩⟩
    exact ((congrArg norm (t x)).trans_le (bdG x)).trans
      (mul_le_mul_of_nonneg_left h.size_le hK)
  have ext {f A} (hf : p f) (h : SupLe f A) : T f = L f := by
    let x : bounded := ⟨f, ⟨_, h⟩⟩
    exact (t x).trans (eqG ⟨x, hf⟩)
  refine ⟨sym T, ?_, ?_, ?_⟩
  · intro f
    rw [sym_apply, sym_apply, mirror_mirror, map_div₀, map_ofNat, map_add,
      starRingEnd_self_apply, add_comm]
  · intro f A h
    rw [sym_apply, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      mul_two]
    refine (norm_add_le ..).trans ?_
    rw [Complex.norm_conj]
    exact add_le_add (bt h) (bt (mirror_sup h))
  · intro f A hf h
    rw [sym_apply, ext hf h, ext (real hf) (mirror_sup h), lr hf, starRingEnd_self_apply]
    ring

end

/-- Reference cycle. -/
structure Cal (N : ℝ) where
  op : VF → VF
  good : Cycle.CalGood N (design N) op

abbrev inputRadius (N : ℝ) := N ^ (0.6 : ℝ)
abbrev trimRadius (N : ℝ) := N ^ (0.06 : ℝ)

namespace Cal
variable {N : ℝ} (C : Cal N) {U V : VF}

noncomputable def traj (U : VF) (t : ℕ) : VF :=
  C.op^[t] U

def last (U : VF) : VF := C.traj U (steps N)
def tap (U : VF) : ℂ := readChi (C.last U)

/-! ## Properties of the reference trajectories -/

theorem succ (U t) : C.traj U (t + 1) = C.op (C.traj U t) :=
  Function.iterate_succ_apply' ..

theorem nice (t : ℕ) : Cycle.Nice (design N) (C.op^[t]) := by
  induction t with
  | zero => exact .id
  | succ t ih => exact ih.comp C.good.toNice

theorem traj_sol (h : Sol U) (t) : Sol (C.traj U t) := (C.nice t).sol h

theorem map_last : Cycle.Nice (design N) C.last := C.nice _

theorem last_conj (h : Sol U) : C.last (mirror U) = mirror (C.last U) := C.map_last.conj h

theorem tap_add (h : Sol U) (g : Sol V) : C.tap (U + V) = C.tap U + C.tap V := by
  rw [tap, C.map_last.add h g]
  exact readChi_add (C.map_last.sol h).cont (C.map_last.sol g).cont

theorem tap_sub (h : Sol U) (g : Sol V) : C.tap (U - V) = C.tap U - C.tap V := by
  rw [tap, C.map_last.sub h g]
  exact readChi_sub (C.map_last.sol h).cont (C.map_last.sol g).cont

theorem tap_smul (h : Sol U) (c : ℂ) : C.tap (c • U) = c * C.tap U := by
  rw [tap, C.map_last.smul h]
  exact readChi_smul ..

theorem tap_conj (h : Sol U) : C.tap (mirror U) = conj (C.tap U) := by
  rw [tap, C.last_conj h]
  exact readChi_conj _

theorem last_shift (h : Sol U) {v} (hv : WashSink N v) :
    C.last (shift v U) = shift v (C.last U) := by
  have he : (design N).Lattice (-v) := by
    intro i
    have hg : Grid ((design N).stride i) (v i) := by
      unfold Cycle.Design.stride
      split
      · exact hv.grid i
      · next hi => exact hv.transverse i hi
    obtain ⟨k, hk⟩ := hg
    exact ⟨-k, by rw [PiLp.neg_apply, hk, Int.cast_neg, neg_mul, mul_comm]⟩
  unfold shift
  simp only [sub_eq_add_neg]
  exact C.map_last.translate h he

theorem step (h : Sol U) (t y) :
    Cycle.ApproxAt N (design N) 1 1 (C.traj U t) (C.traj U (t + 1)) y := by
  rw [succ]
  exact C.good.approx (C.traj_sol h t) y

variable {B : ℝ} [Big N]

theorem bound (h : Sol U) (hb : SupLe U B) :
    ∀ t ≤ steps N, SupLe (C.traj U t) (N ^ 60 * B) :=
  stable le_rfl (fun t _ => (C.traj_sol h t).cont)
    (fun y => ⟨y, fun _ _ => rfl, .inl
      ⟨1, one_in, 1, one_in, .inl rfl, fun t _ z _ => C.step h t z⟩⟩) hb

structure Input (N : ℝ) (U : VF) : Prop extends Sol U where
  inside : ∀ x, U x ≠ 0 → x ∈ Initial N 0

theorem focus (h : Input N U) (hb : SupLe U B) :
    Sharp N (C.traj U) (N ^ 60 * B) 0 :=
  Slab.focus ⟨fun t _ => C.traj_sol h.toSol t, C.bound h.toSol hb⟩
    (sink_zero N).toLatticePoint (fun t _ y _ => C.step h.toSol t y) (fun x _ => h.inside x)

omit [Big N] in
theorem Input.smul (h : Input N U) (c : ℂ) : Input N (c • U) :=
  ⟨h.toSol.smul c, fun x hn => h.inside x (right_ne_zero_of_smul (show c • U x ≠ 0 from hn))⟩

omit [Big N] in
theorem Input.sub (h : Input N U) (g : Input N V) : Input N (U - V) := by
  refine ⟨h.toSol.sub g.toSol, fun x hn => ?_⟩
  by_cases hu : U x = 0
  · exact g.inside x fun hv => hn (by rw [Pi.sub_apply, hu, hv, sub_zero])
  · exact h.inside x hu

theorem input_shift {d : Dock} (hd : d ≠ .erase) (hp : IsPacket (inputRadius N) U) :
    Input N (shift (d.offset N) U) := by
  refine ⟨hp.toSol.shift _, fun x hn => initial_dock hd ?_⟩
  rw [zero_add]
  exact (le_of_not_gt fun hx => hn (hp.supp hx)).trans (by pay [big N])

theorem T_input (N : ℝ) [Big N] : Input N (T N) := by
  have h := input_shift (N := N) (d := .center) (by decide)
    ((isPacket_T N).mono (by pay [big N]))
  rwa [Dock.offset, shift_zero] at h

theorem tap_close (h : Input N U) (hb : SupLe U B) :
    ‖C.tap U - taps N 0 U‖ ≤ N ^ (-580 : ℝ) * B :=
  (C.focus h hb).last_read.trans (by pay [big N, hb.nonneg])

theorem tap_bound (h : Input N U) (hb : SupLe U B) :
    ‖C.tap U‖ ≤ N ^ 14 * B :=
  (norm_le_norm_sub_add _ (taps N 0 U)).trans
    (by pay [C.tap_close h hb, taps_le N 0 hb.nonneg (fun x _ => hb x), hb.nonneg, big N])

/-! ## Normalized profile -/

def τ := C.tap (T N)
def seed : VF := C.τ⁻¹ • T N
def raw : VF := C.last C.seed
def profile : VF := (Port.mk 0 1).extract (trimRadius N) C.raw

theorem τ_close : ‖C.τ - 1‖ ≤ N ^ (-570 : ℝ) := by
  have h := C.tap_close (T_input N) (T_sup N)
  rw [taps_zero_T] at h
  exact h.trans (by pay [big N])

theorem τ_lower : 1 / 2 ≤ ‖C.τ‖ := by
  have h := norm_le_norm_sub_add 1 C.τ
  rw [norm_one, norm_sub_rev] at h
  tiny_linarith only [h, C.τ_close, show N ^ (-570 : ℝ) ≤ 1 / 2 by pay [big N]]

theorem τ_ne : C.τ ≠ 0 :=
  norm_ne_zero_iff.mp ((by pay : (0 : ℝ) < 1 / 2).trans_le C.τ_lower).ne'

omit [Big N] in
theorem τ_real : conj C.τ = C.τ := by
  rw [τ, ← C.tap_conj (sol_T N), show mirror (T N) = T N from funext (T_real N)]

theorem seed_input : Input N C.seed := (T_input N).smul _

theorem seed_bound : SupLe C.seed 8 :=
  ((T_sup N).smul C.τ⁻¹).mono (by pay [C.τ_lower])

omit [Big N] in
theorem seed_real : mirror C.seed = C.seed := by
  rw [seed, mirror_smul, map_inv₀, C.τ_real,
    show mirror (T N) = T N from funext (T_real N)]

theorem seed_tap : C.tap C.seed = 1 := by
  rw [seed, C.tap_smul (sol_T N)]
  exact inv_mul_cancel₀ C.τ_ne

theorem raw_sol : Sol C.raw := C.map_last.sol C.seed_input.toSol

theorem raw_real : mirror C.raw = C.raw := by
  rw [raw, ← C.last_conj C.seed_input.toSol, C.seed_real]

variable {x : R3}

theorem raw_close (hx : x ∈ Cube N 0) : ‖C.raw x - T N x‖ ≤ N ^ (-500 : ℝ) := by
  let a := taps N 0 C.seed
  have he : ‖a - 1‖ ≤ N ^ (-580 : ℝ) * 8 := by
    rw [norm_sub_rev, ← C.seed_tap]
    exact C.tap_close C.seed_input C.seed_bound
  have hb : ‖C.raw x - a • T N x‖ ≤ N ^ (-650 : ℝ) * (N ^ 60 * 8) :=
    (C.focus C.seed_input C.seed_bound).last hx
  refine err_via (a • T N x) ?_
  rw [show a • T N x - T N x = (a - 1) • T N x by rw [sub_smul, one_smul]]
  pay [he, hb, T_sup N x, big N]

theorem radius_pos (N : ℝ) [Big N] : 0 < trimRadius N := by pay [big N]

theorem raw_outer (hx : x ∈ Cube N 0) (ho : trimRadius N / 2 ≤ ‖x‖) :
    ‖C.raw x‖ ≤ dust N ^ 79 := by
  refine ((C.focus C.seed_input C.seed_bound).outer hx (fun _ _ => ?_)).trans
    (by pay [big N])
  rw [sub_zero]
  pay [ho, big N]

omit [Big N] in
theorem localize_raw (x) : (Port.mk 0 1).localize C.raw x = C.raw x := by
  change C.raw (0 + (1 : ℝ) • x) = _
  rw [zero_add, one_smul]

theorem profile_inside (hx : ‖x‖ ≤ trimRadius N / 2) :
    C.profile x = C.raw x :=
  (Port.extract_inside _ (radius_pos N) hx).trans (C.localize_raw x)

theorem profile_outer (hx : trimRadius N / 2 ≤ ‖x‖) :
    ‖C.profile x‖ ≤ dust N ^ 78 := by
  refine (Port.tail_extract _ (radius_pos N) C.raw_sol.cont
    (A := dust N ^ 79) ?_ x hx).trans (by pay [Big.trim_le (N := N), big N])
  intro y hy hy'
  rw [C.localize_raw]
  refine C.raw_outer (cube_of_norm ?_) hy'
  rw [sub_zero]
  pay [hy, big N]

theorem profile_approx (hx : x ∈ Cube N 0) :
    ‖C.raw x - C.profile x‖ ≤ dust N ^ 77 := by
  rcases le_total ‖x‖ (trimRadius N / 2) with ho | ho
  · rw [C.profile_inside ho, sub_self, norm_zero]
    pay
  · pay [C.raw_outer hx ho, C.profile_outer ho, big N]

theorem profile_isPacket : IsPacket (N ^ (0.07 : ℝ)) C.profile :=
  (Port.extract_isPacket _ (radius_pos N) C.raw_sol).mono (by pay [big N])

theorem profile_real : mirror C.profile = C.profile := by
  have h : RealVF C.raw := fun x => conjVec_eq_iff_im.mp (congrFun C.raw_real x)
  exact funext fun x => conjVec_eq_iff_im.mpr (Port.real_extract_of _ h x)

theorem profile_close_T (x : R3) :
    ‖C.profile x - T N x‖ ≤ N ^ (-500 : ℝ) := by
  rcases le_total ‖x‖ (trimRadius N / 2) with hx | hx
  · rw [C.profile_inside hx]
    refine C.raw_close (cube_of_norm ?_)
    rw [sub_zero]
    pay [hx, big N]
  · rw [(isPacket_T N).supp (by pay [hx, big N]), sub_zero]
    pay [C.profile_outer hx, big N]

theorem profile_close :
    SupLe (C.profile - template) (N ^ (-100 : ℝ)) :=
  fun x => (norm_sub_le_norm_sub_add_norm_sub (C.profile x) (T N x) _).trans
    (by pay [C.profile_close_T x, T_close N x, big N])

theorem profile_fixed : readChi C.profile = 1 := by
  refine (readChi_congr (X := C.raw) (fun y hy => ?_)).trans C.seed_tap
  rw [C.profile_inside (by pay [norm_lt_one_of_chi hy, big N])]

/-! ## Rank-one approximation -/

theorem rank_raw (h : Input N U) (hb : SupLe U B) (hx : x ∈ Cube N 0) :
    ‖C.last U x - C.tap U • C.raw x‖ ≤ dust N ^ 79 * B := by
  let W := U - C.tap U • C.seed
  have hw : Input N W := h.sub (C.seed_input.smul _)
  have hw' : SupLe W (N ^ 15 * B) :=
    (hb.sub (C.seed_bound.smul _)).mono (by pay [C.tap_bound h hb, big N, hb.nonneg])
  have he : C.tap W = 0 := by
    rw [C.tap_sub h.toSol (C.seed_input.toSol.smul _), C.tap_smul C.seed_input.toSol,
      C.seed_tap, mul_one, sub_self]
  have he' : ‖C.last W x‖ ≤ dust N ^ 79 * B :=
    ((C.focus hw hw').kill he x hx).trans (by pay [big N, hb.nonneg])
  rw [C.map_last.sub h.toSol (C.seed_input.toSol.smul _),
    C.map_last.smul C.seed_input.toSol] at he'
  exact he'

theorem rank (h : Input N U) (hb : SupLe U B) (hx : x ∈ Cube N 0) :
    ‖C.last U x - C.tap U • C.profile x‖ ≤ dust N ^ 70 * B := by
  refine err_via (C.tap U • C.raw x) ?_
  rw [← smul_sub]
  pay [C.rank_raw h hb hx, C.tap_bound h hb, C.profile_approx hx, hb.nonneg, big N]

/-! ## Higher-order closeness -/

theorem raw_jet (m x) :
    JetBoundAt m 2 1 C.raw x (Cycle.price N * (N ^ 60 * 8)) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (steps_pos N).ne'
  rw [raw, last, ht, succ]
  have hs := C.traj_sol C.seed_input.toSol t
  exact C.good.sharp hs (C.bound C.seed_input.toSol C.seed_bound t (by omega)) m x

private theorem error_jet (m x) :
    JetBoundAt m 2 1 (C.profile - template) x (N ^ (1e119 : ℝ)) := by
  have ht := Big.trim_le (N := N)
  have hr : 1 ≤ (trimRadius N / 2) / Bog.totalCost := by
    pay [ht, big N, Bog.one_le_totalCost]
  have hj' := (Port.extract_jet (k := m) (Port.mk 0 1) one_pos (radius_pos N)
    le_rfl zero_le_one hr (by rw [mul_one]; exact fun y _ => C.raw_jet m y)).everywhere x
  refine (hj'.sub ((jetAt_template m x).mono le_rfl one_le_two le_rfl)).weaken ?_
  pay [ht, big N]

/-- Interpolate with the (costly but uniform in the order) high
derivative bound. Any fixed final order would work by allowing N
large enough depending on it. -/
theorem jet_close : JetBoundOn 6 1 1 (C.profile - template) univ (N ^ (-10 : ℝ)) := by
  obtain ⟨n, hm, hc⟩ := Big.interp (N := N)
  intro x _
  have hi := JetBoundOn.interp (f := C.profile - template) (x := x)
    (fun y _ => C.error_jet n y) zero_lt_one
    (fun y _ => C.profile_close y)
    (show (0 : ℝ) ≤ 1e-120 by pay) (by pay) (i := 6) (by simpa using hm)
  have hj := (hi.lower 1).scale (show (1 : ℝ) ≤ (6 : ℕ) + (1 : ℝ) by norm_num)
  rw [mul_one_div_cancel (by positivity)] at hj
  exact hj.weaken (by pay [hc, big N])

theorem profile_jets : JetBoundOn 2 1 1 C.profile univ N := by
  rw [← sub_add_cancel C.profile template]
  exact ((C.jet_close.order (by decide)).add
    (fun x _ => jetAt_template 2 x)).weaken (by pay [big N])

/-! ## The kit -/

private theorem scalar_extend (d : Dock) :
    ∃ T : VF →ₗ[ℂ] ℂ,
      (∀ f, T (mirror f) = conj (T f)) ∧
      (∀ {f A}, SupLe f A → ‖T f‖ ≤ readCost / 10 * A) ∧
      (∀ {f A}, Continuous f → SupLe f A → ‖T f - d.tap f‖ ≤ N ^ (-100 : ℝ) * A) ∧
      (d ≠ .erase → ∀ {f}, IsPacket (inputRadius N) f → T f = C.tap (shift (d.offset N) f)) := by
  -- Erasure has no outputs, may use the center tap there as well.
  obtain ⟨b, hb, e, e'⟩ : ∃ b : Dock, b ≠ .erase ∧ b.tap = d.tap ∧ (d ≠ .erase → b = d) := by
    by_cases h : d = .erase
    · exact ⟨.center, by decide, by rw [h]; rfl, fun g => (g h).elim⟩
    · exact ⟨d, h, rfl, fun _ => rfl⟩
  let L (f) := C.tap (shift (b.offset N) f)
  have la {f g} (hf : IsPacket (inputRadius N) f) (hg : IsPacket (inputRadius N) g) :
      L (f + g) = L f + L g := C.tap_add (hf.toSol.shift _) (hg.toSol.shift _)
  have ls (c : ℂ) {f} (hf : IsPacket (inputRadius N) f) :
      L (c • f) = c * L f := C.tap_smul (hf.toSol.shift _) _
  have lc {f} (hf : IsPacket (inputRadius N) f) :
      L (mirror f) = conj (L f) := C.tap_conj (hf.toSol.shift _)
  have he' : N ^ (-100 : ℝ) ≤ 1 := by pay [big N]
  -- Extend the nominal value on bounded continuous fields.
  obtain ⟨U, ur, ub, ue⟩ := extend Continuous d.tap (∫ x, |chi x|)
    (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
    continuous_const (fun hf hg => hf.add hg) (fun c {_} hf => hf.const_smul c)
    (fun hf => ((conjVec : C3 →L[ℝ] C3).continuous.comp hf :))
    d.tap_add (fun c {_} _ => d.tap_smul c _) (fun _ => d.tap_conj _)
    (fun _ hf => d.norm_tap_le (fun x _ => hf x))
  -- Extend the small difference on packets.
  obtain ⟨V, vr, vb, ve⟩ := extend (IsPacket (inputRadius N)) (fun f => L f - d.tap f)
    (N ^ (-100 : ℝ)) (by pay [big N])
    (IsPacket.zero (inputRadius N)) IsPacket.add (fun c {_} hf => hf.smul c) mirror_isPacket
    (fun hf hg => by rw [la hf hg, d.tap_add hf.cont hg.cont]; abel)
    (fun c {_} hf => by rw [ls c hf, d.tap_smul, mul_sub])
    (fun {f} hf => by
      rw [lc hf, map_sub]
      exact congrArg _ (d.tap_conj f))
    (fun {f A} hf hg => by
      have h := taps_dock (sink_zero N) hb (W := f) (fun _ hx => hf.supp (by pay [hx, big N]))
      rw [zero_add, e] at h
      rw [← h]
      exact (C.tap_close (input_shift hb hf) (fun _ => hg _)).trans (by pay [big N, hg.nonneg]))
  refine ⟨U + V, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [LinearMap.add_apply, LinearMap.add_apply, ur, vr, map_add]
  · intro f A hf
    rw [LinearMap.add_apply]
    refine (norm_add_le ..).trans ((add_le_add (ub hf) (vb hf)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold readCost; linarith only [he']) hf.nonneg
  · intro f A hc hf
    rw [LinearMap.add_apply, ue hc hf, add_sub_cancel_left]
    exact vb hf
  · intro hd f hf
    rw [LinearMap.add_apply, ue hf.cont hf.size, ve hf hf.size]
    rw [add_sub_cancel]
    exact congrArg (fun q : Dock => C.tap (shift (q.offset N) f)) (e' hd)

/-- Compatibility of a kit with the reference. -/
structure Fits (k : WashKit) : Prop where
  good : k.Good N
  profile : k.profile = C.profile
  scalar d : d ≠ .erase → ∀ {U}, IsPacket (inputRadius N) U →
    k.scalar d U = C.tap (shift (d.offset N) U)

theorem exists_kit : ∃ k, C.Fits k := by
  choose T tr tb tc te using C.scalar_extend
  let F := C.profile
  have hN := Big.read (N := N)
  have sol := C.profile_isPacket.toSol
  have real := C.profile_real
  have fixed := C.profile_fixed
  have hc := ten_le_readCost
  have fb : SupLe F 10 := fun x =>
    norm_chain (C.profile_close x) (norm_template x) (by pay [big N])
  let U := T Dock.center
  let g := (U F).re
  have ug : (g : ℂ) = U F := by
    apply Complex.conj_eq_iff_re.mp
    rw [← tr Dock.center, real]
  have gc : ‖(g : ℂ) - 1‖ ≤ N ^ (-90 : ℝ) := by
    have h : ‖U F - readChi F‖ ≤ N ^ (-100 : ℝ) * 10 :=
      tc Dock.center sol.cont fb
    rw [ug, ← fixed]
    pay [h, hc, hN]
  have gc' : |g - 1| ≤ N ^ (-90 : ℝ) := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using gc
  have gp : 1 / 2 ≤ g := by
    linarith only [(abs_le.mp gc').1, show N ^ (-90 : ℝ) ≤ 1 / 2 by pay [hc, hN]]
  have gz : (g : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le gp))
  let read := (g : ℂ)⁻¹ • U
  have read_g (f) : U f = g * read f := by
    change _ = _ * ((g : ℂ)⁻¹ * U f)
    rw [mul_inv_cancel_left₀ gz]
  have rb {f A} (h : SupLe f A) : ‖read f‖ ≤ readCost * A := by
    change ‖(g : ℂ)⁻¹ * U f‖ ≤ _
    have : ‖U f‖ ≤ readCost / 10 * A := tb Dock.center h
    pay [this, gp, h.nonneg, hc]
  refine ⟨⟨⟨F, read, g⟩, T⟩, ?_, rfl, te⟩
  refine
    { toIsPacket := C.profile_isPacket
      real := congrFun real
      bd := fb
      jets := C.profile_jets
      jet_close := C.jet_close
      read_profile := ?_
      fixed := fixed
      read_conj := ?_
      read_bd := rb
      read_close := ?_
      gain_close := gc'.trans (by pay [hc, hN])
      center := read_g
      conj_eq := tr
      bound := fun d {_ _} h => (tb d h).trans (by pay [hc, SupLe.nonneg h])
      close := fun d {_ _} hf h => (tc d hf h).trans (by pay [hc, hN, SupLe.nonneg h]) }
  · change (g : ℂ)⁻¹ * U F = 1
    rw [← ug, inv_mul_cancel₀ gz]
  · intro f
    change (g : ℂ)⁻¹ * U (mirror f) = conj ((g : ℂ)⁻¹ * U f)
    rw [tr Dock.center, map_mul, map_inv₀, Complex.conj_ofReal]
  · intro f A hf hb
    change ‖read f - readChi f‖ ≤ _
    rw [show read f - readChi f =
      (U f - readChi f) - ((g : ℂ) - 1) * read f by rw [read_g]; ring]
    have : ‖U f - readChi f‖ ≤ N ^ (-100 : ℝ) * A := tc Dock.center hf hb
    pay [this, gc, rb hb, SupLe.nonneg hb, hc, hN]

variable {C} {k : WashKit} {v a : R3} {d : Dock}

theorem Fits.rank (h : C.Fits k) (hv : WashSink N v) (hd : d ≠ .erase)
    (ha : a = v + d.offset N) (hp : IsPacket (inputRadius N) U) (hb : SupLe U B)
    (hx : x ∈ Cube N 0) :
    ‖C.last (shift a U) (v + x) - k.scalar d U • k.profile x‖ ≤ dust N ^ 70 * B := by
  have he : shift a U = shift v (shift (d.offset N) U) := by
    funext y
    rw [ha, shift, shift, shift, sub_add_eq_sub_sub]
  rw [he, C.last_shift (hp.toSol.shift _) hv, shift, add_sub_cancel_left,
    h.scalar d hd hp, h.profile]
  exact C.rank (input_shift hd hp) (fun _ => hb _) hx

end Cal

end VorticityPreparation.LocalizedVorticity.Wash

end

end OAI.MathematicalPhysics.NavierStokes
