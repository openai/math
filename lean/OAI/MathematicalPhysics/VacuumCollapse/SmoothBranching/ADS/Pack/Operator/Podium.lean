module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMixer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOperator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Pair metaplectic covariance and Duhamel comparison

We want simultaneous canonical changes on two packets, acting on
general two-packet states (not just simple tensors). And we want their
exact commutation with mixing rotations when the relevant moment is
preserved. We'll use this both for exact symmetries and for asymptotics,
in particular the common-chart case where one rotation angle needn't
be small.

* `Mover M T`: unitary transport of pair states by a canonical map,
  commuting with complex-linear maps on the helicity fiber.
* `Mover.comm`: exact commutation with a compressed rotation. We see
  this on matrix elements by the Cayley formula (Weyl symbol).
* `fly`: product action moving each leg by a kJump and a phase.
* `toChart`: move each leg by its chart installation.

We also develop two analytic tools for the angular kernel in packet
charts (ADS, Two waves in one chart and Two separated charts):

* `regular_chart`, `regular_horizontal`: regularity of matrix elements
  at specific widths. For horizontal width in a single chart we exploit
  exact commutation. In general the angle increments for regularity
  have an extra small factor, geometric mean of the cell scales; despite
  possibly very different scales, this suffices by the mixing geometry.
* `duhamel`, `price_raw_model`: error estimate comparing the rotation
  with a phase multiplier (in chart coordinates). Here we work
  generally, exposing inputs to the estimate. In particular we ask for
  the symbol error at phase-space points in a box, with momentum width
  appropriate to the oscillation of the multiplier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator

set_option autoImplicit false

@[expose] public section

noncomputable section
section

open ZoomCalc Mixer
open scoped ComplexConjugate
variable [Zoom]

abbrev Pod := Duo × Duo

/-- Our requirements on a transport. In particular we avoid having
to fix phase conventions of a metaplectic representation for every map. -/
structure Mover (M : Pod → Pod) (T : Twin → Twin) : Prop where
  sympl : KSympl M
  soft {a : Twin} : SoftZ a → SoftZ (T a)
  onto {b : Twin} : SoftZ b → ∃ a, SoftZ a ∧ T a = b
  wig {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (v : Pod) :
    kwig (T a) (T b) (M v) = kwig a b v
  fiber (L : HH →ₗ[KC] HH) (a : Twin) : T (L ∘ a) = L ∘ T a
  uniform (p : ℝ) : ∃ q, ∀ a, Band p a → Band q (T a)
  lift {X R : Type} [Reps X R] {s : Set X} {a : X → Twin} {p : ℝ}
      (ha : ∀ t ∈ s, Band p (a t)) (la : LiftPacket a s) :
    LiftPacket (fun t => T (a t)) s

namespace Mover

variable {M : Pod → Pod} {T : Twin → Twin} (h : Mover M T)
include h

theorem comp {N : Pod → Pod} {U : Twin → Twin} (g : Mover N U) :
    Mover (M ∘ N) (T ∘ U) where
  sympl := h.sympl.comp g.sympl
  soft ha := h.soft (g.soft ha)
  onto hb := by
    obtain ⟨_, hc, rfl⟩ := h.onto hb
    obtain ⟨_, hd, rfl⟩ := g.onto hc
    exact ⟨_, hd, rfl⟩
  wig ha hb v := (h.wig (g.soft ha) (g.soft hb) _).trans (g.wig ha hb v)
  fiber L a := by simp only [Function.comp_apply, g.fiber, h.fiber]
  uniform p := by
    obtain ⟨q, hq⟩ := g.uniform p
    obtain ⟨r, hr⟩ := h.uniform q
    exact ⟨_, fun _ ha => hr _ (hq _ ha)⟩
  lift {X R _ s a p} ha la :=
    let ⟨_, k⟩ := g.uniform p
    h.lift (fun t ht => k _ (ha t ht)) (g.lift ha la)

variable [PhaseTheory] [IntegrationTheory] [LinChangeTheory] {a b : Twin}

theorem wig_integral (ha : SoftZ a) (hb : SoftZ b) {f : Pod → KC} (hf : Lifts f) :
    (∫ᶻ v, f v * kwig (T a) (T b) v) =
      ∫ᶻ v, f (M v) * kwig a b v := by
  have hi : IntegrableZ (fun v => f v * kwig (T a) (T b) v) volumeZ :=
    ((h.soft ha).kwig (h.soft hb)).integrableZ.mul_left hf
  rw [← volumeZ_comp_sympl hi (e := h.sympl.equiv) h.sympl]
  change (∫ᶻ v, f (M v) * kwig (T a) (T b) (M v)) = _
  simp_rw [h.wig ha hb]

theorem kip (ha : SoftZ a) (hb : SoftZ b) : kip2 (T a) (T b) = kip2 a b := by
  simpa only [one_mul, hb.integralZ_kwig ha, (h.soft hb).integralZ_kwig (h.soft ha)] using
    h.wig_integral hb ha (f := fun _ => 1) (.const _)

theorem op : PacketOp T where
  soft := h.soft
  tester hb := by
    obtain ⟨a, ha, rfl⟩ := h.onto hb
    exact ⟨_, ha, fun hx => h.kip ha hx⟩

theorem norm (ha : SoftZ a) : knorm2 (T a) = knorm2 a := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, h.kip ha ha]

end Mover

/-! ## Commutation by the moment -/

def leaf (d : Bool) : Zond → Zond → KC := if d then twY else twX

/-- Preserves the X or Y complex moment. -/
def Keeps (M : Pod → Pod) (d : Bool) : Prop :=
  ∀ v, leaf d (leg1 (M v)) (leg2 (M v)) = leaf d (leg1 v) (leg2 v)

theorem feather_lifts (q : KC × KC) :
    Lifts (fun v : Pod => feather q (leg1 v) (leg2 v)) :=
  have l : Lifts leg1 := (.pair (.fst (.fst .id)) (.fst (.snd .id)))
  have r : Lifts leg2 := (.pair (.snd (.fst .id)) (.snd (.snd .id)))
  (((LiftsOn.const _).mul (free_twX.lifts l r)).add
    ((LiftsOn.const _).mul (free_twY.lifts l r))).re.phase
namespace Mover

variable [PhaseTheory] [IntegrationTheory] [LinChangeTheory] [MixerTheory] [KIPTheory]
variable {M : Pod → Pod} {T : Twin → Twin} (h : Mover M T) {d : Bool} {a : Twin}

include h

theorem through_both (ha : SoftZ a) (θ φ τ ψ : K) (hne : cayDen θ τ ≠ 0)
    (inv : ∀ v, feather (cayFreq θ φ τ ψ) (leg1 (M v)) (leg2 (M v)) =
      feather (cayFreq θ φ τ ψ) (leg1 v) (leg2 v)) :
    T (rotBos true τ ψ (rotBos false θ φ a)) =
      rotBos true τ ψ (rotBos false θ φ (T a)) := by
  have s {a} (ha : SoftZ a) := (rotation_laws.bos true).soft
    ((rotation_laws.bos false).soft ha θ φ) τ ψ
  apply (h.soft (s ha)).kip2_ext (s (h.soft ha))
  intro b₀ hb₀
  obtain ⟨b, hb, rfl⟩ := h.onto hb₀
  rw [h.kip hb (s ha), rotation_laws.cayley ha hb hne,
    rotation_laws.cayley (h.soft ha) (h.soft hb) hne, h.wig_integral ha hb (feather_lifts _)]
  simp_rw [inv]

theorem comm_bos (ha : SoftZ a) (hm : Keeps M d) (θ φ : K) :
    T (rotBos d θ φ a) = rotBos d θ φ (T a) := by
  have key {a} (ha : SoftZ a) (t : K) (ht : K.cos (t/2) + 1 ≠ 0) :
      T (rotBos d t φ a) = rotBos d t φ (T a) := by
    cases d
    · have e := h.through_both ha t φ 0 φ (by simpa [cayDen]) ?_
      · simpa only [(rotation_laws.bos true).zero] using e
      · simp [Keeps, leaf] at hm
        simp [feather, cayFreq, hm]
    · have e := h.through_both ha 0 φ t φ (by simpa [cayDen, add_comm] using ht) ?_
      · simpa only [(rotation_laws.bos false).zero] using e
      · simp [Keeps, leaf] at hm
        simp [feather, cayFreq, hm]
  by_cases ht : K.cos (θ/2) + 1 = 0
  · have ht' : K.cos ((θ/2)/2) + 1 ≠ 0 := by
      rw [← add_halves (θ/2), K.cos_add] at ht
      intro e
      nlinarith [K.sin_sq_add_cos_sq ((θ/2)/2)]
    rw [← add_halves θ, rotation_laws.bos_add, rotation_laws.bos_add,
      key ((rotation_laws.bos d).soft ha _ _) _ ht', key ha _ ht']
  · exact key ha θ ht

theorem comm (ha : SoftZ a) (hm : Keeps M d) (θ φ : K) :
    T (rot d θ φ a) = rot d θ φ (T a) := by
  let L := (rotation_laws.hel_linear d θ φ).mk'
  change T (L ∘ rotBos d θ φ a) = L ∘ rotBos d θ φ (T a)
  rw [h.fiber, h.comm_bos ha hm]

end Mover

/-! ## Product actions -/

/-- Phase lift of inverse with adjoint. -/
def cot (e : Duo ≃ₗ[K] Duo) : Pod → Pod := Prod.map e.symm (kAdj e)

theorem cot_sympl (e : Duo ≃ₗ[K] Duo) : KSympl (cot e) := by
  intro v w
  simp [cot, psPair, pairZ_kAdj_left, pairZ_kAdj_right]

--

theorem equiv_price (e : Duo ≃ₗ[K] Duo) :
    ∃ r : ℝ, ∀ p z, Price p z → Price (p+r) (e z) := by
  let := Fintype.ofFinite (Cart.Index Duo)
  obtain ⟨r, h⟩ := exists_price (fun i => e (Cart.unit i))
  refine ⟨r, fun p z hz => ?_⟩
  rw [← Cart.sum_coord z, map_sum]
  exact Price.sum fun i _ => map_smul e _ _ ▸ (Cart.price_iff.mp hz i).smul (h.apply i)

theorem mover_cot [PhaseTheory] (e : Duo ≃ₗ[K] Duo) (c : K) (hc : c^2 = kAbsDet e) :
    Mover (cot e) (fun a => c • (a ∘ e)) where
  sympl := cot_sympl e
  soft ha := (ha.precomp e.toLinearMap e.injective).const_smul c
  onto {b} hb := by
    have cn : c ≠ 0 := by
      rintro rfl
      exact (kAbsDet_pos e).ne' (by rw [← hc];norm_num)
    refine ⟨_, (hb.precomp e.symm.toLinearMap e.symm.injective).const_smul c⁻¹, ?_⟩
    funext z
    change c • c⁻¹ • b (e.symm (e z)) = _
    rw [smul_inv_smul₀ cn, e.symm_apply_apply]
  wig ha hb v := by
    rw [kwig_real_left, kwig_real_right, Pi.smul_apply, Pi.smul_apply, smul_smul, ← sq, hc]
    simp only [Function.comp_def, ha.kwig_comp_linearEquiv hb, cot, Prod.map_fst, Prod.map_snd,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta,
      smul_inv_smul₀ (kAbsDet_pos e).ne']
  fiber L a := funext fun _ => (map_smul (L.restrictScalars K) c _).symm
  uniform p := by
    obtain ⟨r, h⟩ := equiv_price e
    obtain ⟨s, i⟩ := equiv_price e.symm
    refine ⟨p-min r s, fun a ha => (ha.precomp e.toLinearMap ?_ ?_).const_smul c⟩
    · intro z hz
      rw [← e.symm_apply_apply z]
      exact (i _ _ hz).mono (by linarith [min_le_right r s])
    · exact fun z hz => (h _ _ hz).mono (by linarith [min_le_left r s])
  lift _ la := (LiftsOn.const c).smul
    (la.comp (.pair (.fst .id) ((.snd .id : LiftsOn _ _).linear e.toLinearMap))
      (fun _ => id))

/-- Componentwise kRotate. -/
def turn (M : Pod → Pod) (a : Twin) : Twin :=
  fun z i j => kRotate M (fun w => a w i j) z

theorem fiber_turn (M : Pod → Pod) (L : HH →ₗ[KC] HH) (a : Twin) :
    turn M (L ∘ a) = L ∘ turn M a := by
  funext z i j
  let u (s t : Fin 2) := L (Pi.single s (Pi.single t 1)) i j
  have e (x : HH) : L x i j = ∑ s, ∑ t, u s t * x s t := by
    have hx : (∑ s, ∑ t, x s t • (Pi.single s (Pi.single t 1) : HH)) = x := by
      funext k l
      fin_cases k <;> fin_cases l <;> simp [Finset.sum_apply]
    simpa [Finset.sum_apply, u, mul_comm] using
      congrArg (fun x => L x i j) hx.symm
  have eq : (fun w => L (a w) i j) = ∑ s, ∑ t, u s t • fun w => a w s t := by
    funext
    simp [e, Finset.sum_apply]
  change kRotateLinear M (fun w => L (a w) i j) z = L (turn M a z) i j
  rw [e, eq]
  simp only [map_sum, map_smul, Finset.sum_apply]
  rfl

theorem pair_kwig_turn (M : Pod → Pod) (a b : Twin)
    (h : ∀ i j v, kwig (kRotate M (fun w => a w i j)) (kRotate M (fun w => b w i j)) (M v) =
      kwig (fun w => a w i j) (fun w => b w i j) v)
    (v : Pod) : kwig (turn M a) (turn M b) (M v) = kwig a b v := by
  simp only [kwig_pi, Finset.sum_apply, turn, h]

theorem soft_turn [RotateTheory] {M : Pod → Pod} (hm : KUnitary M) {a}
    (ha : SoftZ a) : SoftZ (turn M a) :=
  SoftZ.pi fun i => SoftZ.pi fun j => ((ha.apply i).apply j).kRotate hm

theorem mover_turn [RotateTheory] [ElemTheory] [PhaseTheory] {M : Pod → Pod}
    (hm : KUnitary M) : Mover M (turn M) where
  sympl := hm.sympl
  soft := soft_turn hm
  onto hb := by
    refine ⟨_, soft_turn hm.invFun hb, ?_⟩
    funext z i j
    exact congrFun (((hb.apply i).apply j).kRotate_cancel hm.invFun
      (Function.rightInverse_invFun hm.bijective.2)) z
  wig ha hb := pair_kwig_turn M _ _ (fun i j =>
    ((ha.apply i).apply j).kwig_kRotate ((hb.apply i).apply j) hm)
  fiber := fiber_turn M
  uniform p :=
    have l := le_max_left p 0
    ⟨_, fun _ ha => PhaseBand.pi fun i => PhaseBand.pi fun j =>
      (((ha.mono l l).apply i).apply j).kRotate (le_max_right ..) hm⟩
  lift {X R _ s a p} ha la := by
    refine LiftsOn.pi fun i => LiftsOn.pi fun j => ?_
    rw [← Set.prod_univ]
    apply liftsOn_kRotate (M := fun _ => M) (x := fun t z => a t z i j)
    · exact LiftsOn.id.snd.linear hm.orth.linear.mk'
    · rw [Set.prod_univ]
      exact (la.apply i).apply j
    · exact fun t ht => ((ha t ht).apply i).apply j

theorem Mover.phase {M : Pod → Pod} {T : Twin → Twin} (h : Mover M T) (t : K) :
    Mover M (fun a => KC.phase t • T a) where
  sympl := h.sympl
  soft ha := (h.soft ha).const_smul (KC.phase t)
  onto hb := by
    obtain ⟨_, ha, e⟩ := h.onto (hb.const_smul (KC.phase (-t)))
    refine ⟨_, ha, ?_⟩
    change T _ = KC.phase (-t) • _ at e
    rw [e, smul_smul, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_smul]
  wig ha hb v := by
    rw [kwig_smul_left, kwig_smul_right, smul_smul, KC.conj_phase, ← KC.phase_add, add_neg_cancel,
      KC.phase_zero, one_smul, h.wig ha hb]
  fiber L a := by
    rw [h.fiber]
    exact funext fun _ => (map_smul L _ _).symm
  uniform p := by
    obtain ⟨q, e⟩ := h.uniform p
    exact ⟨q, fun a ha => (e a ha).const_smul (KC.phase t)⟩
  lift ha la := (LiftsOn.const (KC.phase t)).csmul (h.lift ha la)

/-- Product map, re-ordered. -/
def legs (M N : Zond → Zond) (v : Pod) : Pod :=
  let z := M (leg1 v)
  let w := N (leg2 v)
  ((z.1, w.1), (z.2, w.2))

theorem add_pair_leg (v w : Pod) :
    pairZ (leg1 v) (leg1 w) + pairZ (leg2 v) (leg2 w) = pairZ v w := by
  simp only [leg1, leg2, pairZ_prod]
  ring

theorem add_ps_leg (v w : Pod) :
    psPair (leg1 v) (leg1 w) + psPair (leg2 v) (leg2 w) = psPair v w := by
  simp only [leg1, leg2, psPair, pairZ_prod]
  ring

@[simp] theorem leg1_legs (M N : Zond → Zond) (v : Pod) : leg1 (legs M N v) = M (leg1 v) := rfl
@[simp] theorem leg2_legs (M N : Zond → Zond) (v : Pod) : leg2 (legs M N v) = N (leg2 v) := rfl

theorem unitary_legs {M N : Zond → Zond} (hm : KUnitary M) (hn : KUnitary N) :
    KUnitary (legs M N) where
  orth v w := by
    rw [← add_pair_leg]
    simp only [leg1_legs, leg2_legs, hm.orth _ _, hn.orth _ _, add_pair_leg]
  sympl v w := by
    rw [← add_ps_leg]
    simp only [leg1_legs, leg2_legs, hm.sympl _ _, hn.sympl _ _, add_ps_leg]

theorem vac_prod (z : Duo) : kVac z = kVac z.1 * kVac z.2 := by
  have h (x : Sp) : ExpOK (-pairZ x x / 2) :=
    .of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pairZ_self_nonneg _)) zero_le_two)
  have n : Nat.card (Cart.Index Duo) = Nat.card (Cart.Index Sp) + Nat.card (Cart.Index Sp) :=
    Nat.card_sum
  rw [kVac, kVac, kVac, n, pow_add, pairZ_prod, neg_add, add_div, K.exp_add (h _) (h _),
    ← KC.ofK_mul, mul_mul_mul_comm]

theorem shift_prod (v : Pod) (z : Duo) : weylShift v kVac z =
    weylShift (leg1 v) kVac z.1 * weylShift (leg2 v) kVac z.2 := by
  rw [weylShift, weylShift, weylShift, pairZ_prod, KC.phase_add, vac_prod]
  exact mul_mul_mul_comm ..
section
variable [ElemTheory] [RotateTheory] [IntegrationTheory] {f g : WallOsc}

theorem kwin_prod (hf : SoftZ f) (hg : SoftZ g) (v : Pod) :
    kwin kVac (fun z => f z.1 * g z.2) v =
      kwin kVac f (leg1 v) * kwin kVac g (leg2 v) := by
  have e (x y : Sp) :
      kip (weylShift v kVac (x, y)) (f x * g y) =
        kip (weylShift (leg1 v) kVac x) (f x) * kip (weylShift (leg2 v) kVac y) (g y) := by
    rw [shift_prod, kip_kc, kip_kc, kip_kc, map_mul, mul_mul_mul_comm]
  rw [kwin, kip2, volumeZ_prod]
  · simp only [e, integralZ_const_mul_c, integralZ_mul_const_c]
    rfl
  · exact ((softZ_kVac.weylShift v).bilinear (hf.tensor hg (LinearMap.mul K KC))
      kipLinear).integrableZ

theorem rotate_prod (hf : SoftZ f) (hg : SoftZ g) {M N : Zond → Zond}
    (hm : KUnitary M) (hn : KUnitary N) :
    kRotate (legs M N) (fun z => f z.1 * g z.2) =
      fun z => kRotate M f z.1 * kRotate N g z.2 := by
  have u := hf.kRotate hm
  have w := hg.kRotate hn
  apply SoftZ.kRotate_kwin_ext (hf.tensor hg (LinearMap.mul K KC))
    (u.tensor w (LinearMap.mul K KC)) (unitary_legs hm hn)
  intro v
  simp only [LinearMap.mul_apply']
  rw [kwin_prod hf hg, kwin_prod u w, leg1_legs, leg2_legs,
    ← softZ_kVac.kwin_kRotate hf hm, ← softZ_kVac.kwin_kRotate hg hn,
    kRotate_kVac hm, kRotate_kVac hn]

end

/-- Product action of two unitary canonical maps, with a phase. -/
def fly (M N : Zond → Zond) (t : K) (a : Twin) : Twin :=
  KC.phase t • turn (legs M N) a

variable {M N : Zond → Zond}

theorem mover_fly [RotateTheory] [ElemTheory] [PhaseTheory]
    (hm : KUnitary M) (hn : KUnitary N) (t : K) : Mover (legs M N) (fly M N t) :=
  (mover_turn (unitary_legs hm hn)).phase t

theorem fly_pair [ElemTheory] [RotateTheory] [IntegrationTheory] {x y x' y' : Rad}
    (hm : KUnitary M) (hn : KUnitary N) (hx : SoftZ x) (hy : SoftZ y)
    {q r : K}
    (ex : ∀ i, (fun z => x' z i) = KC.phase q • kRotate M (fun z => x z i))
    (ey : ∀ i, (fun z => y' z i) = KC.phase r • kRotate N (fun z => y z i)) :
    fly M N (q+r) (pair x y) = pair x' y' := by
  funext z i j
  simp only [fly, KC.phase_add, turn, pair, Pi.smul_apply, smul_eq_mul]
  rw [rotate_prod (hx.apply i) (hy.apply j) hm hn]
  exact (mul_mul_mul_comm ..).trans
    (congrArg₂ (· * ·) (congrFun (ex i).symm _) (congrFun (ey j).symm _))

/-! ## The chart mover -/

/-- Product of two squeezes. -/
def widen (u v : K) (a : Twin) : Twin :=
  fun z => (u*v) • a (K.sqrt u • z.1, K.sqrt v • z.2)

def scale (u : K) (Z : Zond) : Zond := ((K.sqrt u)⁻¹ • Z.1, K.sqrt u • Z.2)

theorem mover_widen [PhaseTheory] {u v : K} (hu : 0 < u) (hv : 0 < v) :
    Mover (legs (scale u) (scale v)) (widen u v) := by
  let dil {t : K} (h : 0 < t) :=
    LinearEquiv.smulOfNeZero K Sp (K.sqrt t) (K.sqrt_pos.mpr h).ne'
  let e := LinearEquiv.prodCongr (dil hu) (dil hv)
  have hd {t : K} (h : 0 < t) : LinearMap.det (dil h).toLinearMap = t^2 := by
    have dim : Module.finrank K Sp = 4 := by
      change Module.finrank K (Fin 4 → K) = _
      rw [Module.finrank_pi, Fintype.card_fin]
    rw [show (dil h).toLinearMap = K.sqrt t • LinearMap.id from rfl, LinearMap.det_smul,
      LinearMap.det_id, mul_one, dim, show 4 = 2*2 from rfl, pow_mul, K.sq_sqrt h.le]
  have adj : kAdj e = e := LinearEquiv.ext fun x => pairZ_left_ext fun y => by
    rw [pairZ_kAdj_left]
    change pairZ x (K.sqrt u • y.1, K.sqrt v • y.2) =
      pairZ (K.sqrt u • x.1, K.sqrt v • x.2) y
    simp only [pairZ_prod, pairZ_smul_left, pairZ_smul_right]
  rw [show legs (scale u) (scale v) = cot e by rw [cot, adj]; rfl]
  apply mover_cot e (u*v)
  rw [kAbsDet_end]
  change _ = |LinearMap.det ((dil hu).toLinearMap.prodMap (dil hv).toLinearMap)|
  rw [LinearMap.det_prodMap, hd hu, hd hv, ← mul_pow, abs_of_nonneg (sq_nonneg _)]

theorem unitary_move (q : K) : KUnitary (twMove q) :=
  ⟨kOrth_twMove q, kSympl_twMove q⟩

def toChart (q u r v : K) : Twin → Twin :=
  fly (twMove q) (twMove r) (q+r) ∘ widen u v

theorem chart [RotateTheory] [ElemTheory] [PhaseTheory]
    (q : K) {u : K} (hu : 0 < u) (r : K) {v : K} (hv : 0 < v) :
    Mover (legs (twChart q u) (twChart r v)) (toChart q u r v) := by
  rw [show twChart q u = twMove q ∘ scale u from funext (twChart_eq hu.le q),
      show twChart r v = twMove r ∘ scale v from funext (twChart_eq hv.le r)]
  have eq (M N P Q : Zond → Zond) :
      legs (M ∘ P) (N ∘ Q) = legs M N ∘ legs P Q := rfl
  rw [eq, toChart]
  exact (mover_fly (unitary_move q) (unitary_move r) (q+r)).comp (mover_widen hu hv)

theorem chart_pair [RotateTheory] [ElemTheory] [IntegrationTheory]
    {x y : Rad} (hx : SoftZ x) (hy : SoftZ y)
    (q : K) {u : K} (hu : 0 < u) (r : K) {v : K} (hv : 0 < v) :
    toChart q u r v (pair x y) = pair (pre q u x) (pre r v y) := by
  let w (t : K) (a : Rad) : Rad := fun z i => wsqueeze t (fun y => a y i) z
  have we : widen u v (pair x y) = pair (w u x) (w v y) := by
    funext z i j
    simp only [widen, pair, Pi.smul_apply, w, wsqueeze, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm u]
  have wx : SoftZ (w u x) := SoftZ.pi fun i => soft_wsqueeze (hx.apply i) hu
  have wy : SoftZ (w v y) := SoftZ.pi fun i => soft_wsqueeze (hy.apply i) hv
  have e {q u : K} {x} (hx : SoftZ (w u x)) (i) :
      (fun z => pre q u x z i) = KC.phase q • kRotate (twMove q) (fun z => w u x z i) := by
    change winst q u (fun z => x z i) = _
    rw [winst, wtime, kJump_eq, kRotate_smul, twMove, (hx.apply i).kRotate_comp
      ⟨kOrth_twWall, kSympl_twWall⟩ ⟨kOrth_twRot q, kSympl_twRot q⟩]
  rw [toChart, Function.comp_apply, we]
  exact fly_pair (unitary_move q) (unitary_move r) wx wy (e wx) (e wy)

/-- Common chart: X moment exactly unchanged. -/
theorem keeps_chart (q : K) {u : K} (hu : 0 < u) :
    Keeps (legs (twChart q u) (twChart q u)) false := by
  have e (θ : K) (Z) : twChart q u (twPhase θ Z) = twPhase θ (twChart q u Z) := by
    rw [twChart_eq hu.le, twChart_eq hu.le, twPhase_twMove]
    simp only [twPhase, (kOrth_phase θ).linear.map_smul]
  intro v
  rw [leg1_legs, leg2_legs]
  exact (kSympl_twChart hu q).twX_eq e _ _

theorem keeps_both (hm : KSympl M) (p : ∀ θ Z, M (twPhase θ Z) = twPhase θ (M Z))
    (f : ∀ Z, M (twFlip Z) = twFlip (M Z)) (d : Bool) :
    Keeps (legs M M) d := by
  intro v
  rw [leg1_legs, leg2_legs]
  cases d
  · exact hm.twX_eq p _ _
  · simp only [leaf, ↓reduceIte, twY_eq, ← f, hm.twX_eq p]

/-! ## Angular regularity -/

section
variable [MixerTheory]

section
variable [ArcTheory] [KIPTheory] [IntegrationTheory] [GenericTheory]

omit [ArcTheory] [KIPTheory] [IntegrationTheory] [GenericTheory] in
theorem arc_rot_fixed {a : K → Twin} (ha : Arc a) (d : Bool) (θ φ : K) :
    Arc (fun t => rot d θ φ (a t)) :=
  fun z => (ha (rotPt d θ φ z)).linear
    ((rotation_laws.hel_linear d θ φ).mk'.restrictScalars K)

/-- Regularity of a matrix element via analyticity of each rotated ket separately. -/
theorem arc_shell {a b : Twin} (ha : SoftZ a) (hb : SoftZ b)
    {θ τ : K → K}
    (hx : ∀ φ, Arc (fun t => rot false (θ t) φ a))
    (hy : ∀ ψ, Arc (fun t => rot true (τ t) ψ a)) :
    Arc (fun t => mixShell a b (θ t) (τ t)) := by
  have lr := ko_laws.lifts_raw ha hb
  refine arc_integralZ_finite (fun φ _ => arc_integralZ_finite (fun ψ _ => ?_) ?_) ?_
  · simp only [raw, rotation_laws.both]
    apply arc_kip2 (.const _)
    · exact fun z => arc_diag
        (fun t u => rot true (τ u) ψ (rot false (θ t) φ a) z)
        (fun t _ => ((arc_rot_fixed (hy ψ) false (θ t) φ) z).congr fun u _ =>
          congrFun (rotation_laws.comm _ _ _ _ _) z)
        (fun u _ => (arc_rot_fixed (hx φ) true (τ u) ψ) z)
    · exact fun _ _ => hb.integrableZ
    · exact fun _ _ => ((rotation_laws.compressed true).soft
        ((rotation_laws.compressed false).soft ha _ _) _ _).integrableZ
  · intro t _
    exact lr.comp (f := fun ψ => ((θ t, φ), (τ t, ψ)))
      (.pair (.const _) (.pair (.const _) .id)) (fun _ _ => Set.mem_univ _)
  · intro t _
    apply LiftsOn.integralZ_finite
    exact lr.comp (f := fun z : K × K => ((θ t, z.1), (τ t, z.2)))
      (.pair (.pair (.const (θ t)) (.fst .id)) (.pair (.const (τ t)) (.snd .id)))
      (fun _ _ => Set.mem_univ _)

variable [PhaseTheory] [LinChangeTheory] [RotateTheory] [ElemTheory] [FourierTheory]

theorem regular_horizontal {p : ℝ} (hp : 0 ≤ p) (q : K) {u : K} (hu : 0 < u)
    {x y : Rad} (hx : Band p x) (hy : Band p y)
    {b : Twin} (hb : SoftZ b) (τ : K) :
    RegularZ (2*p) (fun θ => mixShell (pair (pre q u x) (pre q u y)) b θ τ) Set.univ := by
  have h := chart q hu q hu
  have a := band_pair hx hy
  have s := h.soft a.softZ
  rw [← chart_pair hx.softZ hy.softZ q hu q hu]
  refine ⟨(ko_laws.smooth_mixShell s hb).liftsOn.comp (f := fun z => (z, τ)) (.pair .id (.const τ))
    (fun _ _ => Set.mem_univ _), ?_⟩
  intro z _
  rw [kBall_eq_disc]
  intro θ hθ d
  refine arc_shell (θ := θ) (τ := fun _ => τ) s hb ?_ (fun _ => Arc.const _)
  intro φ
  simp_rw [← h.comm a.softZ (keeps_chart q hu)]
  apply h.op.arc
  · exact (rotation_laws.compressed false).arc (θ := θ) (φ := fun _ => φ) hp
      (fun _ _ => a) (by
        intro t ht
        exact disc_subset (mem_disc.mpr (mem_disc.mp (d zero_mem_delta)).sub_symm) (d ht))
      (by simp) (.const _) hθ (.const _)
  · exact fun _ _ => (rotation_laws.compressed false).soft a.softZ _ _

end

/-- Motion of a point in the anisotropic support when the angle
changes by less than the scaled width. -/
theorem step_point {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (z : Duo)
    (x : Price (-p) z.1) (y : Price (-q) z.2)
    (d : Bool) (φ : K) {h : K} (hh : High (p+q) h) :
    High p ((rotPt d h φ z).1 - z.1) ∧ High q ((rotPt d h φ z).2 - z.2) := by
  obtain ⟨r, hr, ph⟩ := hh
  have ss {t : K} (pt : Price r t) : Price r (K.sin t) := by
    simpa using Price.sin_sub (show Price r (t-0) by simpa)
  have s : Price r (K.sin (h/2)) := ss (by zprice [ph])
  have c : Price (2*r) (K.cos (h/2)-1) := by
    let t := h/2/2
    have st := ss (show Price r t by unfold t; zprice [ph])
    rw [show K.cos (h/2)-1 = -2 * K.sin t ^ 2 by
      rw [show h/2 = 2*t by unfold t; ring, K.cos_two_mul]
      linarith [K.sin_sq_add_cos_sq t]]
    zprice [st]
  have e : rotPt d h φ z - z = (K.cos (h/2)-1) • z + K.sin (h/2) • rotJ d φ z := by
    rw [rotation_laws.pt, sub_smul, one_smul]
    abel
  have jx : Price (-q) (rotJ d φ z).1 :=
    ((rotation_laws.kOrth_arm d _).price_iff.mpr y).neg
  have jy : Price (-p) (rotJ d φ z).2 := (rotation_laws.kOrth_arm d _).price_iff.mpr x
  rw [← Prod.fst_sub, ← Prod.snd_sub, e]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  constructor
  · exact ((c.smul x).high (by linarith)).add ((s.smul jx).high (by linarith))
  · exact ((c.smul y).high (by linarith)).add ((s.smul jy).high (by linarith))

theorem arc_rot_pair {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {x y : Rad} (hx : Band p x) (hy : Band q y) {θ : K → K}
    (ha : Arc θ) (hs : ∀ t ∈ delta, High (p+q) (θ t - θ 0))
    (d : Bool) (φ : K) :
    Arc (fun t => rot d (θ t) φ (pair x y)) := by
  have hw {t} (ht : t ∈ delta) : (θ t, φ) ∈ disc 0 (θ 0, φ) :=
    ((hs t ht).mono (add_nonneg hp hq)).pair (by simp)
  intro z
  let v t := rotPt d (θ t) φ z
  have av : Arc v :=
    (rotation_laws.pt_hol d (θ 0) φ).arc (c := fun t => ((θ t, φ), z))
      ((ha.pair (.const φ)).pair (.const z)) (fun _ ht => ⟨hw ht, Set.mem_univ _⟩)
  suffices a : Arc (fun t => pair x y (v t)) from
    (rotation_laws.hel_hol d (θ 0) φ).arc (c := fun t => ((θ t, φ), pair x y (v t)))
      ((ha.pair (.const φ)).pair a) (fun _ ht => ⟨hw ht, Set.mem_univ _⟩)
  intro i j
  change Arc (fun t => x (v t).1 i * y (v t).2 j)
  by_cases h : ∃ t ∈ delta, x (v t).1 i * y (v t).2 j ≠ 0
  case neg =>
    push Not at h
    exact (Arc.const 0).congr (fun t ht => (h t ht).symm)
  obtain ⟨s, ds, h⟩ := h
  have sx := (hx.apply i).support _ (left_ne_zero_of_mul h)
  have sy := (hy.apply j).support _ (right_ne_zero_of_mul h)
  have step {t} (dt : t ∈ delta) :
      (v t).1 ∈ disc p (v s).1 ∧ (v t).2 ∈ disc q (v s).2 := by
    have diff := (hs _ dt).sub (hs _ ds)
    rw [sub_sub_sub_cancel_right] at diff
    rw [show v t = rotPt d (θ t - θ s) φ (v s) by
      unfold v; rw [← rotation_laws.pt_add, sub_add_cancel]]
    exact step_point hp hq _ sx sy d φ diff
  exact (((hx.hol _).arc av.fst (fun _ ht => (step ht).1)).apply i).mul
    (((hy.hol _).arc av.snd (fun _ ht => (step ht).2)).apply j)

/-- Holomorphy of the angular change on scaled discs. -/
theorem arc_bend {p q r : ℝ} (hn : 0 ≤ r) (hr : r ≤ p + q) {m : K} (hm : Price p m)
    {f : K → K} (hf : Arc f) (df : ∀ t ∈ delta, High q (f t - f 0)) :
    Arc (fun t => bend false (m * f t)) ∧
      ∀ t ∈ delta, High r (bend false (m * f t) - bend false (m * f 0)) := by
  have h {t} (ht : t ∈ delta) : High r (m * f t - m * f 0) := by
    rw [← mul_sub]
    exact (hm.mul_high (df t ht)).mono hr
  constructor
  · have a := (bend_laws.regular false).hol (m * f 0) (Set.mem_univ _)
    rw [kBall_eq_disc] at a
    exact a.arc ((Arc.const m).mul hf) (fun _ ht => (h ht).mono hn)
  · intro t ht
    obtain ⟨s, hs, hp⟩ := h ht
    exact ⟨s, hs, bend_laws.price_sub false hp⟩
section

variable [ArcTheory] [KIPTheory] [IntegrationTheory] [GenericTheory]

theorem regular_bent {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : p+q ≤ s+r)
    {m : K} (hm : Price s m) {x y : Rad} (hx : Band p x) (hy : Band q y)
    {b : Twin} (hb : SoftZ b) :
    RegularZ r (Function.uncurry (bent false m (pair x y) b)) Set.univ := by
  have a := soft_pair hx.softZ hy.softZ
  refine ⟨(model_laws.smooth_bent a hb false m).liftsOn.mono (Set.subset_univ _), ?_⟩
  intro z _
  rw [kBall_eq_disc]
  intro f hf df
  have fd t (ht : t ∈ delta) : High r (f t - f 0) :=
    disc_subset (mem_disc.mpr (mem_disc.mp (df zero_mem_delta)).sub_symm) (df ht)
  obtain ⟨a₁, d₁⟩ := arc_bend (add_nonneg hp hq) hr hm hf.fst (fun t ht => (fd t ht).fst)
  obtain ⟨a₂, d₂⟩ := arc_bend (add_nonneg hp hq) hr hm hf.snd (fun t ht => (fd t ht).snd)
  exact arc_shell a hb (arc_rot_pair hp hq hx hy a₁ d₁ false)
    (arc_rot_pair hp hq hx hy a₂ d₂ true)

theorem regular_chart [InstallTheory] {p U V : ℝ} (hp : 0 ≤ p)
    (q r : K) {u v : K} (hu : Narrow 0 U u) (hv : Narrow 0 V v)
    {x y : Rad} (hx : Band p x) (hy : Band p y)
    {b : Twin} (hb : SoftZ b) :
    RegularZ (2*p)
      (Function.uncurry (bent false (K.sqrt (u*v)) (pair (pre q u x) (pre r v y)) b)) Set.univ :=
  regular_bent (by positivity) (by positivity)
    (s := (U+V)/2) (by rw [abs_of_nonneg hu.width, abs_of_nonneg hv.width]; linarith)
    (by zprice [hu.exactPrice.price, hv.exactPrice.price])
    (band_pre hp hx q hu.pos hu.exactPrice) (band_pre hp hy r hv.pos hv.exactPrice) hb

end

end

/-! ## Testing a quadratic Weyl symbol

Put all moment costs on the ket, charging by the two bandwidths.
Equivalently: the test doesn't cost more, in price, than evaluating
the bilinear symbol on the corresponding classical boxes.
-/

abbrev Keyboard := Pod →ₗ[K] Pod →ₗ[K] K

section
variable [PhaseTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] {a b : Twin}

theorem test_one (ha : SoftZ a) (hb : SoftZ b) (i : Pod) :
    (∫ᶻ v, psPair i v • kwig a b v) = kip2 b (weylGen i a) := by
  simp_rw [ha.psPair_smul_kwig hb i]
  rw [integralZ_smul, integralZ_add, (ha.weylGen i).integralZ_kwig hb,
    ha.integralZ_kwig (hb.weylGen i), hb.kip2_weylGen ha, ← two_smul K, smul_smul]
  norm_num

theorem test_two (ha : SoftZ a) (hb : SoftZ b) (i j : Pod) :
    (∫ᶻ v, psPair i v • psPair j v • kwig a b v) =
      (1/2 : K) •
        (kip2 b (weylGen i (weylGen j a)) + kip2 b (weylGen j (weylGen i a))) := by
  simp_rw [ha.psPair_smul_kwig hb j, smul_comm (psPair i _) (1/2 : K),
    smul_add (psPair i _)]
  rw [integralZ_smul, integralZ_add, test_one (ha.weylGen j) hb, test_one ha (hb.weylGen j),
    hb.kip2_weylGen (ha.weylGen i)]

end

def Boxed (p q : ℝ) (v : Pod) : Prop := Price (-p) v.1 ∧ Price (-q) v.2

def Muted (p q : ℝ) (v : Pod) : Prop := Price q v.1 ∧ Price p v.2

theorem exists_keys [Fintype (Cart.Index Pod)] (p q : ℝ) :
    ∃ u v : Cart.Index Pod → Pod, (∀ i, Boxed p q (u i)) ∧ (∀ i, Muted p q (v i)) ∧
      ∀ w, (∑ i, psPair (v i) w • u i) = w := by
  let F := LinearEquiv.prodCongr
    (LinearEquiv.smulOfNeZero K Duo (mon p) (mon_pos p).ne')
    (LinearEquiv.smulOfNeZero K Duo (mon q) (mon_pos q).ne')
  let j (w : Pod) := (w.2, -w.1)
  have adj (x w : Pod) : psPair (j (F x)) w = pairZ x (F w) := by
    change psPair (mon q • x.2, -(mon p • x.1)) w =
      pairZ x (mon p • w.1, mon q • w.2)
    rw [pairZ_prod]
    simp [psPair, pairZ_smul_left, pairZ_smul_right, add_comm]
  refine ⟨fun i => F.symm (Cart.unit i), fun i => j (F (Cart.unit i)), ?_, ?_, ?_⟩
  · intro i
    have h := Cart.price_unit i
    change Price (-p) ((mon p)⁻¹ • (Cart.unit i).1) ∧
      Price (-q) ((mon q)⁻¹ • (Cart.unit i).2)
    constructor <;> zprice [h.fst, h.snd]
  · intro i
    have h := Cart.price_unit i
    change Price q (mon q • (Cart.unit i).2) ∧ Price p (-(mon p • (Cart.unit i).1))
    constructor <;> zprice [h.fst, h.snd]
  · intro w
    apply F.injective
    simp only [map_sum, map_smul, F.apply_symm_apply, adj, pairZ_unit_left, Cart.sum_coord]

/-- Box testing bound. -/
theorem price_test [PhaseTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
    {a b : Twin} {p q n m e : ℝ}
    (ha : PhaseBand p q a) (hb : SoftZ b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (L : Keyboard) (hL : ∀ v w, Boxed p q v → Boxed p q w → Price e (L v w)) :
    Price (e+(n+m)) (∫ᶻ w, L w w • kwig a b w) := by
  let := Fintype.ofFinite (Cart.Index Pod)
  obtain ⟨u, v, f, g, keys⟩ := exists_keys p q
  have pu (i) {x : Twin} (hx : PhaseBand p q x) (px : Price m (knorm2 x)) :
      Price m (knorm2 (weylGen (v i) x)) := by
    rw [← add_zero m]
    exact hx.price_knorm2_weylGen px (by simpa using (g i).1) (by simpa using (g i).2)
  have cut (i j) : Price (n+m) (kip2 b (weylGen (v i) (weylGen (v j) a))) :=
    hb.integrableZ.price_kip2
      ((ha.weylGen _).weylGen _).integrableZ pb (pu i (ha.weylGen _) (pu j ha pa))
  have dec (w) :
      L w w = ∑ i, ∑ j, L (u i) (u j) * (psPair (v i) w * psPair (v j) w) := by
    conv_lhs => rw [← keys w, map_sum L, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [map_smul L, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]; ring)
  conv => rhs; arg 2; ext w; rw [dec]
  simp only [Finset.sum_smul, mul_smul, integralZ_sum, integralZ_smul,
    test_two ha.softZ hb]
  apply Price.sum
  intro i _
  apply Price.sum
  intro j _
  apply (hL _ _ (f i) (f j)).smul
  zprice [cut i j, cut j i]

/-! ## Position chirps -/

abbrev Staff := Duo →ₗ[K] Duo →ₗ[K] K

/-- Multiplier model for the rotation. -/
def tune (S : Staff) (c : K) (a : Twin) : Twin :=
  fun z => KC.phase (c*S z z) • a z

def RangeCost (S : Staff) (h : ℝ) : Prop :=
  ∀ {p q : ℝ} {z w}, Price p z → Price q w → Price (p+q-h) (S z w)

section
variable {a : Twin} {S : Staff}

@[simp] theorem tune_zero : tune S 0 a = a := by
  funext z; simp [tune]

theorem norm_tune (c : K) : knorm2 (tune S c a) = knorm2 a := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re]
  simp only [kip2, tune, kip_smul_left]
  simp only [kip_smul_right, ← mul_assoc, KC.conj_phase,
    ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]

theorem lifts_tune (S : Staff) (ha : SoftZ a) (s : Set K) :
    LiftPacket (fun c => tune S c a) s :=
  (LiftsOn.id.fst.mul (LiftsOn.id.snd.bilinear LiftsOn.id.snd S)).phase.csmul
    (ha.lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _))

variable [ElemTheory] {p h : ℝ}

theorem band_tune (hs : RangeCost S h) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (ha : Band p a) {c : K} (hc : Price 0 c) :
    PhaseBand p (p+h) (tune S c a) where
  lifts := ((LiftsOn.const c).mul (LiftsOn.id.bilinear .id S)).phase.csmul ha.lifts
  support z hn := ha.support _ (by intro e; exact hn (by rw [tune, e, smul_zero]))
  hol z f hf d := by
    have diff {t r} (ht : t ∈ delta) (hr : r ∈ delta) : Price (p+h) (f t - f r) := by
      simpa using (mem_disc.mp (d ht)).price.sub (mem_disc.mp (d hr)).price
    by_cases hz : ∃ r ∈ delta, a (f r) ≠ 0
    case neg =>
      push Not at hz
      exact (Arc.const 0).congr (fun t ht => by rw [tune, hz t ht, smul_zero])
    obtain ⟨r, hr, hn⟩ := hz
    have pz {t} (ht : t ∈ delta) : Price (-p) (f t) :=
      sub_add_cancel (f t) (f r) ▸
        ((diff ht hr).mono (by linarith : -p ≤ p+h)).add (ha.support _ hn)
    refine (((Arc.const c).mul (hf.bilinear hf S)).phase ?_).smul'
      ((ha.hol z).arc hf (fun _ ht => (mem_disc.mp (d ht)).mono (by linarith)))
    intro t ht
    have h₀ := zero_mem_delta
    have e := ((hs (pz ht) (diff ht h₀)).mono (by linarith : 0 ≤ -p+(p+h)-h)).add
      ((hs (diff ht h₀) (pz h₀)).mono (by linarith))
    rw [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel] at e
    rw [← mul_sub]
    exact (hc.mul e).mono (by rw [add_zero])

theorem arc_tune (hs : RangeCost S h) (ha : Band p a)
    {c : K → K} (ac : Arc c) (dc : ∀ t ∈ delta, Price (2*p+h) (c t-c 0)) :
    Arc (fun t => tune S (c t) a) := by
  intro z
  by_cases hz : a z = 0
  · simp only [tune, hz, smul_zero]
    exact .const _
  · refine ((ac.mul (.const (S z z))).phase ?_).smul' (.const (a z))
    intro t ht
    rw [← sub_mul]
    exact ((dc t ht).mul (hs (ha.support z hz) (ha.support z hz))).mono (by linarith)

theorem dif_tune {c : K → K} {d} (hc : HasDifZ c 0 d 1) (S : Staff) (a : Twin) (z : Duo) :
    HasDifZ (fun t => tune S (c t) a z) 0 d
      (KC.I • S z z • tune S (c 0) a z) := by
  have h : HasDifZ (fun t => c t * S z z) 0 d (S z z) := by
    simpa using hc.mul (HasDifZ.const (S z z))
  refine (h.phase.smul' (HasDifZ.const (a z))).congr_value ?_
  rw [smul_zero, add_zero, tune, ← IsScalarTower.algebraMap_smul (A := KC) (S z z),
    smul_smul, smul_smul]
  change _ = (KC.I * (S z z : KC) * _) • a z
  rw [mul_assoc (KC.phase _), mul_comm (KC.phase _)]

end

/-! ## Duhamel

The compressed fiber is dealt with by its separate second-order price
bound. Here we use only the bosonic rotation: so we have the group law
and exact unitarity at our disposal. -/

/-- A double rotation, giving a one-parameter group by scaling both angles. -/
structure Sweep where
  θ : K
  φ : K
  τ : K
  ψ : K

theorem free_rotMoment (d : Bool) (φ : K) : FreeBil (rotMoment d φ) :=
  have h : FreeBil (leaf d) := by cases d; exact free_twX; exact free_twY
  have e : rotMoment d φ = fun z w => (conj (KC.phase φ) * leaf d z w).re := by cases d <;> rfl
  e.symm ▸ show FreeBil (fun z w => (conj (KC.phase φ) * leaf d z w).re) from
  { add_left := fun _ _ _ => by rw [h.add_left, mul_add, KC.add_re]
    add_right := fun _ _ _ => by rw [h.add_right, mul_add, KC.add_re]
    smul_left := fun _ _ _ => by rw [h.smul_left, mul_smul_comm, KC.smul_re, smul_eq_mul]
    smul_right := fun _ _ _ => by rw [h.smul_right, mul_smul_comm, KC.smul_re, smul_eq_mul]
    price := fun hx hy => by zprice [h.price hx hy] }

namespace Sweep

variable (g : Sweep)

def run (s : K) (a : Twin) : Twin :=
  rotBos true (s*g.τ) g.ψ (rotBos false (s*g.θ) g.φ a)

/-- Bilinear symbol (separate arguments for the two legs). -/
def music : Zond →ₗ[K] Zond →ₗ[K] K :=
  g.θ • (free_rotMoment false g.φ).toBilin + g.τ • (free_rotMoment true g.ψ).toBilin

theorem music_apply (Z W : Zond) :
    g.music Z W = g.θ * rotMoment false g.φ Z W + g.τ * rotMoment true g.ψ Z W := rfl

variable [MixerTheory] {a b : Twin} {q : ℝ}

@[simp] theorem zero : g.run 0 a = a := by
  simp only [run, zero_mul, (rotation_laws.bos _).zero]

theorem soft (ha : SoftZ a) (s : K) : SoftZ (g.run s a) :=
  (rotation_laws.bos _).soft ((rotation_laws.bos _).soft ha _ _) _ _

theorem band (ha : Band q a) (s : K) : Band q (g.run s a) :=
  (rotation_laws.bos _).band ((rotation_laws.bos _).band ha _ _) _ _

theorem price (ha : SoftZ a) (pa : Price q (knorm2 a)) (s : K) :
    Price q (knorm2 (g.run s a)) :=
  (rotation_laws.bos _).price_norm ((rotation_laws.bos _).soft ha _ _)
    ((rotation_laws.bos _).price_norm ha pa _ _) _ _

theorem add (s t : K) : g.run (s+t) a = g.run s (g.run t a) := by
  simp only [run, add_mul, rotation_laws.bos_add, rotation_laws.bos_comm]

theorem adj (ha : SoftZ a) (hb : SoftZ b) (s : K) :
    kip2 (g.run (-s) b) a = kip2 b (g.run s a) := by
  rw [run, run, (rotation_laws.bos true).kip ((rotation_laws.bos false).soft ha _ _) hb,
    (rotation_laws.bos false).kip ha ((rotation_laws.bos true).soft hb _ _),
    neg_mul, neg_mul, rotation_laws.bos_comm]

theorem lift {c : K → K} {s : Set K} (hc : LiftsOn c s) (hb : SoftZ b) :
    LiftPacket (fun t => g.run (c t) b) s :=
  (rotation_laws.bos _).lifts
    ((rotation_laws.bos _).lifts
      (hb.lifts.comp (f := Prod.snd) (.snd .id) (fun _ _ => Set.mem_univ _))
      (hc.mul (.const _)) (.const _)) (hc.mul (.const _)) (.const _)

theorem arc (pθ : Price 0 g.θ) (pτ : Price 0 g.τ) (hq : 0 ≤ q) (hb : Band q b)
    {c : K → K} (ac : Arc c) (dc : ∀ t ∈ delta, High (2*q) (c t-c 0)) :
    Arc (fun t => g.run (c t) b) := by
  have k (θ) (p : Price 0 θ) (t) (ht : t ∈ delta) : High (2*q) (c t*θ-c 0*θ) := by
    simpa only [add_zero, sub_mul] using (dc t ht).mul_price p
  have hx : Arc (fun t => rotBos false (c t*g.θ) g.φ b) :=
    (rotation_laws.bos false).arc hq (fun _ _ => hb) (k _ pθ) (by simp)
      (.const _) (ac.mul (.const _)) (.const _)
  exact (rotation_laws.bos true).arc hq
    (fun _ _ => (rotation_laws.bos false).band hb _ _)
    (k _ pτ) (by simp) hx (ac.mul (.const _)) (.const _)

theorem dif_bra (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    HasDifZ (fun t => kip2 (g.run (t-1) b) a) c 1
      (- (KC.I * ∫ᶻ v, g.music (leg1 v) (leg2 v) • kwig a (g.run (c-1) b) v)) := by
  have h : HasDifZ (fun t => kip2 (g.run (c-1) b) (g.run t a)) 0 1
      (KC.I * ∫ᶻ v, g.music (leg1 v) (leg2 v) • kwig a (g.run (c-1) b) v) :=
    rotation_laws.dif_cayley ha (g.soft hb _) _ _ _ _
  refine ((h.dir_smul (-1 : K)).congr_line ?_).congr_value (by rw [neg_one_smul])
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [smul_eq_mul, zero_add, mul_one, mul_neg]
  rw [← g.adj ha (g.soft hb _), ← g.add]
  congr 3
  ring

end Sweep

section
variable [PhaseTheory] [IntegrationTheory] {a b : Twin}

theorem margin (ha : SoftZ a) (hb : SoftZ b) {f : Duo → K} (hf : Lifts f) :
    kip2 b (fun z => f z • a z) = ∫ᶻ v, f v.1 • kwig a b v := by
  have i : IntegrableZ (fun v => f v.1 • kwig a b v) volumeZ :=
    ⟨(hf.comp (.fst .id) (fun _ _ => Set.mem_univ _)).smul (ha.kwig hb).integrableZ.lifts,
      (ha.kwig hb).integrableZ.support.of_support (by
        intro v _ e
        rw [e, smul_zero])⟩
  rw [volumeZ_prod i]
  simp only [integralZ_smul, ha.marginal_kwig hb, kip2, kip_real_right]

theorem Mover.wig_integral' [LinChangeTheory]
    {M : Pod → Pod} {T} (h : Mover M T)
    (ha : SoftZ a) (hb : SoftZ b) {f : Pod → K} (hf : Lifts f) :
    (∫ᶻ v, f v • kwig (T a) (T b) v) =
      ∫ᶻ v, f (M v) • kwig a b v := by
  simp only [Algebra.smul_def]
  exact h.wig_integral ha hb (hf.linear (Algebra.linearMap K KC))

end

theorem dif_both [KIPTheory] [IntegrationTheory] {x y : K → Twin} (ax : Arc x) (ay : Arc y)
    (hx : ∀ t ∈ delta, SoftZ (x t)) (hy : ∀ t ∈ delta, SoftZ (y t))
    {d : K} {r s : KC}
    (hr : HasDifZ (fun t => kip2 (x t) (y 0)) 0 d r)
    (hs : HasDifZ (fun t => kip2 (x 0) (y t)) 0 d s) :
    HasDifZ (fun t => kip2 (x t) (y t)) 0 d (r+s) := by
  have i := fun t ht => (hx t ht).integrableZ
  have j := fun t ht => (hy t ht).integrableZ
  have h₀ := zero_mem_delta
  refine (hasDifZ_kip2_arc ax ay i j h₀ d).congr_value ?_
  rw [← hr.difZ, ← hs.difZ,
    (hasDifZ_kip2_arc ax (.const _) i (fun _ _ => j 0 h₀) h₀ d).difZ,
    (hasDifZ_kip2_arc (.const _) ay (fun _ _ => i 0 h₀) j h₀ d).difZ]
  simp only [difZ_const, ← Pi.zero_def, kip2_zero_right, kip2_zero_left, zero_add, add_zero]

section Variation

variable {G : Pod → Pod} {T : Twin → Twin}
variable {p h m n e : ℝ} {S : Staff} {a b : Twin} {g : Sweep}

/-- The residual generator as a quadratic Weyl symbol. -/
def residual (hm : Mover G T) (g : Sweep) (S : Staff) : Keyboard :=
  let L : Pod →ₗ[K] Zond := ⟨⟨leg1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let R : Pod →ₗ[K] Zond := ⟨⟨leg2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let A := hm.sympl.equiv.toLinearMap
  let P : Pod →ₗ[K] Duo := LinearMap.fst ..
  S.compl₁₂ P P - g.music.compl₁₂ (L.comp A) (R.comp A)

theorem residual_apply (hm : Mover G T) (v w : Pod) :
    residual hm g S v w = S v.1 w.1 - g.music (leg1 (G v)) (leg2 (G w)) := rfl

variable [PhaseTheory] [LinChangeTheory] [MixerTheory] [ElemTheory] [IntegrationTheory]
  [KIPTheory] [FourierTheory]

theorem variation (hm : Mover G T) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hs : RangeCost S h) (pθ : Price 0 g.θ) (pτ : Price 0 g.τ)
    (ha : Band p a) (hb : SoftZ b)
    {z : K} (hz : Price 0 z) {w : Twin} (hw : SoftZ w)
    (tw : T w = g.run (z-1) b) :
    HasDifZ (fun c => kip2 (g.run (c-1) b) (T (tune S c a))) z 1
      (KC.I * ∫ᶻ v, residual hm g S v v • kwig (tune S z a) w v) := by
  -- Look in a small analytic disc; use its rescaled arc coordinates.
  obtain ⟨q, hq, bq⟩ := ((Filter.eventually_ge_atTop 0).and hb.bands).exists
  let δ := mon (2*q + 2*p + h)
  let c (t : K) := z + t*δ
  have nz : δ ≠ 0 := (mon_pos _).ne'
  have ac : Arc c := (Arc.const z).add (Arc.id.mul (.const δ))
  have dc (t : K) (ht : t ∈ delta) : High (2*q + 2*p + h) (c t - c 0) := by
    simpa [c, δ] using (mem_delta.mp ht).mul_price (Price.mon (2*q+2*p+h))
  have ez : c 0 = z := by simp [c]
  have path (t : K) : c (0+t • δ⁻¹) = z + t • (1:K) := by simp [c, nz]
  have dif : HasDifZ c 0 δ⁻¹ 1 :=
    (HasDifZ.id (x := z) (v := 1)).congr_line (Filter.Eventually.of_forall fun t => (path t).symm)

  let x t := g.run (c t - 1) b
  have ax : Arc x :=
    g.arc pθ pτ hq bq (ac.sub (.const 1))
      (fun t ht => by rw [sub_sub_sub_cancel_right]; exact (dc t ht).mono (by linarith))
  have hx (t) (_ : t ∈ delta) : SoftZ (x t) := g.soft hb _
  have x0 : x 0 = T w := by rw [tw]; simp only [x, ez]
  let y t := tune S (c t) a
  have ay : Arc y := arc_tune hs ha ac (fun t ht => (dc t ht).price.mono (by linarith))
  have hy (t) (ht : t ∈ delta) : SoftZ (y t) := by
    have pc : Price 0 (c t) := by
      rw [← sub_add_cancel (c t) (c 0)]
      exact ((dc t ht).price.mono (by positivity)).add (ez.symm ▸ hz)
    exact (band_tune hs hp hh ha pc).softZ
  have y0 : y 0 = tune S z a := by simp only [y, ez]
  have hy0 := hy 0 zero_mem_delta

  -- The two contributions. The moment full and its position model
  -- appear on the very same Wigner distribution.
  let F (v : Pod) := g.music (leg1 v) (leg2 v)
  have fl : Lifts F :=
    LiftsOn.bilinear (.pair (.fst (.fst .id)) (.fst (.snd .id)))
      (.pair (.snd (.fst .id)) (.snd (.snd .id))) g.music

  have left : HasDifZ (fun t => kip2 (x t) (T (y 0))) 0 δ⁻¹
      (- (KC.I * ∫ᶻ v, F (G v) • kwig (y 0) w v)) := by
    rw [← hm.wig_integral' hy0 hw fl, tw]
    refine (g.dif_bra (hm.soft hy0) hb z).congr_line (Filter.Eventually.of_forall fun t => ?_)
    simp only [x, path]
  have right : HasDifZ (fun t => kip2 (x 0) (T (y t))) 0 δ⁻¹
      (KC.I * ∫ᶻ v, S v.1 v.1 • kwig (y 0) w v) := by
    rw [← margin hy0 hw (LiftsOn.id.bilinear .id S), ← kip2_smul_right]
    have eq : (fun v => difZ (fun t => y t v) 0 δ⁻¹) =
        KC.I • (fun v => S v v • y 0 v) := funext (fun v => (dif_tune dif S a v).difZ)
    rw [← eq, x0]
    refine (hasDifZ_kip2_right_arc hw ay hy zero_mem_delta _).congr ?_
    exact (WideZ.delta.near zero_mem_delta).mono (fun t ht => (hm.kip hw (hy t ht)).symm)

  refine ((dif_both ax (hm.op.arc ay hy) hx
    (fun t ht => hm.soft (hy t ht)) left right).congr_line ?_).congr_value ?_
  · exact Filter.Eventually.of_forall fun t => by simp only [x, y, path]
  · simp only [residual_apply, ← y0, sub_smul, integralZ_sub, mul_sub, F]
    ring

omit [PhaseTheory] [LinChangeTheory] [MixerTheory] [ElemTheory] [KIPTheory] [FourierTheory] in
theorem price_change {f : K → KC} (lf : LiftsOn f (Set.Icc 0 1))
    (hd : ∀ z, Price 0 z → ∃ y, HasDifZ f z 1 y ∧ Price e y) :
    Price e (f 0 - f 1) := by
  have h z (hz : z ∈ Set.Ioo (0:K) 1) :
      HasDifZ f z 1 (difZ f z 1) ∧ Price e (difZ f z 1) := by
    obtain ⟨_, d, p⟩ := hd z (Price.one.of_le hz.1.le hz.2.le)
    rw [d.difZ]
    exact ⟨d, p⟩
  refine Price.sub_symm (Cart.price_iff.mpr fun i => ?_)
  let L : KC →ₗ[K] K := (LinearMap.proj i).comp Cart.coord.toLinearMap
  obtain ⟨z, hz, ez⟩ := mean_valueZ zero_lt_one (lf.linear L) (fun z hz => (h z hz).1.linear L)
  change Price e (L (f 1 - f 0))
  rw [map_sub, ez, sub_zero, mul_one]
  exact Cart.price_iff.mp (h z hz).2 i

variable [ArcTheory] [GenericTheory]

/-- Duhamel comparison. We ask for the classical moment error on the
product of two boxes: original position width, momentum width after
modulation. We obtain that very price on the matrix element (plus
amplitudes). The test `b` has no bandwidth restriction. -/
theorem duhamel (hm : Mover G T) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hs : RangeCost S h) (pθ : Price 0 g.θ) (pτ : Price 0 g.τ)
    (ha : Band p a) (hb : SoftZ b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (err : ∀ v w, Boxed p (p+h) v → Boxed p (p+h) w →
      Price e (S v.1 w.1 - g.music (leg1 (G v)) (leg2 (G w)))) :
    Price (e + (n+m)) (kip2 (T b) (g.run 1 (T a)) - kip2 b (tune S 1 a)) := by
  have bt z (pz : Price 0 z) := band_tune hs hp hh ha pz
  have ba z (hz : z ∈ Set.Icc (0:K) 1) : Band (p+h) (tune S z a) :=
    (bt z (Price.one.of_le hz.1 hz.2)).mono (by linarith) le_rfl
  let f z := kip2 (g.run (z-1) (T b)) (T (tune S z a))
  have f₀ : f 0 = kip2 (T b) (g.run 1 (T a)) := by
    simpa only [f, tune_zero, zero_sub] using g.adj (hm.soft ha.softZ) (hm.soft hb) 1
  have f₁ : f 1 = kip2 b (tune S 1 a) := by
    simp only [f, sub_self, Sweep.zero]
    exact hm.kip hb (bt 1 Price.one).softZ
  rw [← f₀, ← f₁]
  have tb := hm.soft hb
  apply price_change
  · obtain ⟨q, qb⟩ := tb
    apply liftsOn_kip2 (p := -q)
    · rw [Set.prod_univ]
      exact g.lift (LiftsOn.id.sub (.const _)) qb.softZ
    · rw [Set.prod_univ]
      exact hm.lift ba (lifts_tune S ha.softZ _)
    · exact fun z _ v h _ => (g.band qb _).support v h
  · intro z pz
    obtain ⟨w, sw, tw⟩ := hm.onto (g.soft tb (z-1))
    have pw : Price n (knorm2 w) := by
      rw [← hm.norm sw, tw]
      apply g.price tb
      rwa [hm.norm hb]
    refine ⟨_, variation hm hp hh hs pθ pτ ha tb pz sw tw, ?_⟩
    have p₀ : Price m (knorm2 (tune S z a)) := by rwa [norm_tune]
    have key := price_test (bt z pz) sw p₀ pw (residual hm g S)
      (e := e) (by simp only [residual_apply]; exact err)
    zprice [key]

omit [PhaseTheory] [LinChangeTheory] [ElemTheory] [FourierTheory] [ArcTheory] [GenericTheory] in
theorem price_kip_rot (ha : SoftZ a) (hb : SoftZ b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (pθ : Price e g.θ) (pτ : Price e g.τ) :
    Price (n+(m+2*e)) (raw a b g.θ g.φ g.τ g.ψ - kip2 b (g.run 1 a)) := by
  let x := rot false g.θ g.φ a
  let y := rotBos false g.θ g.φ a
  have sx : SoftZ x := (rotation_laws.compressed false).soft ha _ _
  have px : Price m (knorm2 x) := (rotation_laws.compressed false).price_norm ha pa _ _
  have sg : SoftZ (x-y) := sx.sub ((rotation_laws.bos false).soft ha _ _)
  have e₁ := hb.integrableZ.price_kip2
    (((rotation_laws.compressed true).soft sx g.τ g.ψ).sub
      ((rotation_laws.bos true).soft sx _ _)).integrableZ
    pb (rotation_laws.price_sub sx px true pτ _)
  have e₂ := hb.integrableZ.price_kip2
    ((rotation_laws.bos true).soft sg g.τ g.ψ).integrableZ
    pb ((rotation_laws.bos true).price_norm sg
      (rotation_laws.price_sub ha pa false pθ _) _ _)
  rw [((rotation_laws.bos true).linear _ _).map_sub, kip2_sub_right] at e₂
  rw [← Pi.sub_def, kip2_sub_right] at e₁
  rw [raw, rotation_laws.both, Sweep.run, one_mul, one_mul]
  simpa only [sub_add_sub_cancel] using e₁.add e₂

theorem price_raw_model (hm : Mover G T) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hs : RangeCost S h)
    {r : ℝ} (hr : 0 ≤ r) (he : e ≤ 2*r)
    (pθ : Price r g.θ) (pτ : Price r g.τ)
    (ha : Band p a) (hb : SoftZ b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (err : ∀ v w, Boxed p (p+h) v → Boxed p (p+h) w →
      Price e (S v.1 w.1 - g.music (leg1 (G v)) (leg2 (G w)))) :
    Price (e + (n+m)) (raw (T a) (T b) g.θ g.φ g.τ g.ψ - kip2 b (tune S 1 a)) := by
  have e₁ := price_kip_rot (hm.soft ha.softZ) (hm.soft hb) (m := m) (n := n)
    (by rwa [hm.norm ha.softZ]) (by rwa [hm.norm hb]) pθ pτ
  have e₂ := duhamel hm hp hh hs (pθ.mono hr) (pτ.mono hr) ha hb pa pb err
  rw [← sub_add_sub_cancel _ (kip2 (T b) (g.run 1 (T a)))]
  exact (e₁.mono (by linarith)).add e₂

end Variation

end

/-!
# Angular comparison in one or two charts

We apply the Duhamel estimate above, so that essentially
the question is how accurate the position model is on phase-space
boxes of the appropriate widths:

* In general, we take the positions in each leg's broad plane, and
  the error has the size of the larger cell scale.
* For a common chart, we commute the horizontal angle through
  exactly. And on the vertical axis, the accuracy of the position
  model improves to quadratic.

Finally convert the estimates, averaging both azimuths, to the
Bessel form. Together with angular regularity this gives us
`AngleTheory` (for ADS, Two waves in one chart and Two separated
charts).

-/

section

open ZoomCalc Mixer
open scoped ComplexConjugate

variable [Zoom]

/-! ## Symbol comparison on boxes -/

variable {p h U V : ℝ} {u v s t : K}

def Seat (p h : ℝ) (Z : Zond) : Prop := Price (-p) Z.1 ∧ Price (-(p+h)) Z.2

theorem seat1 {w} (a : Boxed p (p+h) w) : Seat p h (leg1 w) :=
  ⟨a.1.fst, a.2.fst⟩

theorem seat2 {w} (a : Boxed p (p+h) w) : Seat p h (leg2 w) :=
  ⟨a.1.snd, a.2.snd⟩

def broadMap (q : K) : Sp →ₗ[K] Zond :=
  (kOrth_twMove q).linear.mk'.comp (LinearMap.inl ..)

theorem broad_price {z} (hz : Price p z) (q : K) :
    Price p (twBroad q z) :=
  (kOrth_twMove q).price_iff.mpr ⟨hz, .zero⟩

variable {Z W : Zond}

theorem loc_price (hz : Seat p h Z) (q : K) (hu : Price U u) (r : h ≤ U) :
    Price (-p) (twLoc q u Z) :=
  (kOrth_twMove q).price_iff.mpr ⟨hz.1, (hu.smul hz.2).mono (by linarith)⟩

theorem loc_error (hz : Seat p h Z) (q : K) (hu : Price U u) :
    Price (U-p-h) (twBroad q Z.1 - twLoc q u Z) := by
  rw [twBroad, twLoc, ← (kOrth_twMove q).linear.map_sub, (kOrth_twMove q).price_iff]
  simp only [Prod.mk_sub_mk, sub_self, zero_sub]
  zprice [hz.2, hu]

theorem far_error (hz : Seat p h Z) (hw : Seat p h W)
    (q r : K) (hu : Price U u) (hv : Price V v) (hl : 0 ≤ h) (hr : h ≤ min U V)
    (d : Bool) (φ : K) :
    Price (min U V - 2*h - 2*p)
      (rotMoment d φ (twBroad q Z.1) (twBroad r W.1) -
       rotMoment d φ (twLoc q u Z) (twLoc r v W)) :=
  (free_rotMoment d φ).price_sub (loc_price hz q hu (le_min_iff.mp hr).1)
    (broad_price hw.1 r) (loc_error hz q hu) (loc_error hw r hv)
    (by linarith [min_le_left U V]) (by linarith [min_le_right U V])

theorem near_error [SpinTheory] (hz : Seat p h Z) (hw : Seat p h W)
    (q : K) (hu : Price U u) (ψ : K) :
    Price (2*U - 2*h - 2*p)
      (rotMoment true ψ (twBroad q Z.1) (twBroad q W.1) -
       rotMoment true ψ (twLoc q u Z) (twLoc q u W)) := by
  simp only [rotMoment, twBroad, twLoc, ↓reduceIte, twY_twMove, ← KC.sub_re,
    ← mul_sub, ← sub_div, spdet_self, add_sub_add_left_eq_sub]
  zprice [free_spdet.price (hu.smul hz.2) (hu.smul hw.2)]

theorem abs_Y [SpinTheory] (q : K) (z : Duo) :
    (twY (twBroad q z.1) (twBroad q z.2)).abs = K.sqrt (detSq z) := by
  rw [← K.sqrt_sq (KC.abs_nonneg _), twBroad, twBroad, twY_twMove, detSq]
  simp
  rw [div_pow, KC.sq_abs, KC.sq_abs]
  norm_num [KC.normSq_apply]

variable {η : K} {E D : ℝ}

theorem bend_price [MixerTheory] (hη : Price E η) (hs : Price (-h) s) :
    Price (E-h) (bend false (η*s)) := by
  have p : Price (E-h) (η*s - 0) := by rw [sub_zero]; zprice [hη, hs]
  simpa only [bend_laws.zero, sub_zero] using bend_laws.price_sub false p

theorem axis_error [MixerTheory] (q r : K) (d : Bool) (φ : K)
    (hη : ExactPrice E η) (eq : η = K.sqrt u * K.sqrt v) (hs : Price (-h) s)
    (hD : D ≤ 2*E)
    (hz : Price (-p) (twLoc q u Z)) (hw : Price (-p) (twLoc r v W))
    (herr : Price (D-2*h-2*p)
      (rotMoment d φ (twBroad q Z.1) (twBroad r W.1) -
       rotMoment d φ (twLoc q u Z) (twLoc r v W))) :
    Price (D-3*h-2*p)
      (s * rotMoment d φ (twBroad q Z.1) (twBroad r W.1) -
       bend false (η*s) * rotMoment d φ (twChart q u Z) (twChart r v W)) := by
  have l := free_rotMoment d φ
  rw [twChart, twChart, l.smul_left, l.smul_right, smul_eq_mul, smul_eq_mul,
    ← mul_assoc (K.sqrt u)⁻¹, ← mul_inv, ← eq]
  have e := bend_laws.price_error false (hη.price.mul hs)
  have id (a b c : K) : s*b - c*(η⁻¹*a) =
      s*(b-a) - (c-η*s)*(η⁻¹*a) := by field_simp [hη.ne_zero]; ring
  rw [id]
  zprice [hs, herr, e, hη, l.price hz hw, hD]

def score (q r s φ t ψ : K) : Staff :=
  (Sweep.music ⟨s, φ, t, ψ⟩).compl₁₂
    ((broadMap q).comp (LinearMap.fst ..))
    ((broadMap r).comp (LinearMap.snd ..))

theorem score_apply (q r s φ t ψ : K) (x y : Duo) :
    score q r s φ t ψ x y =
      s * rotMoment false φ (twBroad q x.1) (twBroad r y.2) +
      t * rotMoment true ψ (twBroad q x.1) (twBroad r y.2) := rfl

theorem score_cost (q r : K) (hs : Price (-h) s) (ht : Price (-h) t)
    (φ ψ : K) :
    RangeCost (score q r s φ t ψ) h := by
  intro _ _ _ _ hx hy
  rw [score_apply]
  have f d θ := (free_rotMoment d θ).price (broad_price hx.fst q) (broad_price hy.snd r)
  zprice [hs, ht, f false φ, f true ψ]

/-! ## Before averaging -/

section

variable [MixerTheory] [ElemTheory] [IntegrationTheory] [PhaseTheory] [LinChangeTheory]
  [RotateTheory] [FourierTheory] [ArcTheory] [GenericTheory] [KIPTheory]
variable {a b : Twin} {m n : ℝ}

theorem far_raw (hp : 0 ≤ p) (hl : 0 ≤ h) (hr : h ≤ min U V)
    (q r : K) (hu : Narrow 0 U u) (hv : Narrow 0 V v)
    (hs : Price (-h) s) (ht : Price (-h) t)
    (ha : Band p a) (hb : SoftZ b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (φ ψ : K) :
    let η := K.sqrt (u*v)
    let T := toChart q u r v
    Price (min U V - 3*h - 2*p + (n+m))
      (raw (T a) (T b) (bend false (η*s)) φ (bend false (η*t)) ψ -
        kip2 b (tune (score q r s φ t ψ) 1 a)) := by
  intro η T
  have hη : ExactPrice ((U+V)/2) η :=
    (hu.exactPrice.mul hv.exactPrice).sqrt (mul_nonneg hu.pos.le hv.pos.le)
  have hu' := le_min_iff.mp hr
  have d : min U V ≤ 2*((U+V)/2) := by linarith [min_le_left U V]
  let g : Sweep := ⟨bend false (η*s), φ, bend false (η*t), ψ⟩
  apply price_raw_model (chart q hu.pos r hv.pos) hp hl (score_cost q r hs ht φ ψ)
    (g := g) (by linarith) (by linarith)
    (bend_price hη.price hs) (bend_price hη.price ht)
    ha hb pa pb
  intro x y hx hy
  rw [score_apply, leg1_legs, leg2_legs, Sweep.music_apply, add_sub_add_comm]
  have pu := hu.exactPrice.price
  have pv := hv.exactPrice.price
  have e {z} (hz : Price (-h) z) (i) (θ) :=
    axis_error q r i θ hη (K.sqrt_mul hu.pos.le _) hz d
      (loc_price (seat1 hx) q pu hu'.1)
      (loc_price (seat2 hy) r pv hu'.2)
      (far_error (seat1 hx) (seat2 hy) q r pu pv hl hr i θ)
  exact (e hs false φ).add (e ht true ψ)

theorem near_raw [SpinTheory] (hp : 0 ≤ p) (hl : 0 ≤ h) (hr : h ≤ U)
    (q : K) (hu : Narrow 0 U u) (θ : K) (ht : Price (-h) t)
    (ha : Band p a) (hb : SoftZ b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (φ ψ : K) :
    let T := toChart q u q u
    Price (2*U - 3*h - 2*p + (n+m))
      (raw (T a) (T b) θ φ (bend false (u*t)) ψ -
        kip2 b (tune (score q q 0 φ t ψ) 1 (rot false θ φ a))) := by
  let g : Sweep := ⟨0, φ, bend false (u*t), ψ⟩
  have c := chart q hu.pos q hu.pos
  have rc := rotation_laws.compressed false
  have e :
      raw (toChart q u q u a) (toChart q u q u b) θ φ (bend false (u*t)) ψ =
        raw (toChart q u q u (rot false θ φ a)) (toChart q u q u b)
          0 φ (bend false (u*t)) ψ := by
    simp only [raw, rotation_laws.both, rc.zero, c.comm ha.softZ (keeps_chart q hu.pos)]
  dsimp only
  rw [e]
  have pu := hu.exactPrice.price
  refine price_raw_model c hp hl (score_cost q q .zero ht φ ψ)
    (g := g) (by linarith) (by linarith) .zero (bend_price pu ht)
    (rc.band ha θ φ) hb (rc.price_norm ha.softZ pa θ φ) pb ?_
  intro x y hx hy
  simp only [score_apply, leg1_legs, leg2_legs, Sweep.music_apply, g, zero_mul, zero_add]
  exact axis_error (Z := leg1 x) (W := leg2 y) q q true ψ hu.exactPrice (by rw [← sq, K.sq_sqrt hu.pos.le]) ht le_rfl
    (loc_price (seat1 hx) q pu hr) (loc_price (seat2 hy) q pu hr)
    (near_error (seat1 hx) (seat2 hy) q pu ψ)

end

/-! ## Double averaging -/

open Mixer.Sweep (lift_integral band_integral kip_integral)

section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side
variable {a b : Twin}

theorem lift_score (q r s t : K) {f : K × K → Twin} (lf : LiftPacket f Set.univ) :
    LiftPacket (fun z => tune (score q r s z.1 t z.2) 1 (f z)) Set.univ := by
  have l (q : K) : Lifts (twBroad q) := LiftsOn.id.linear (broadMap q)
  apply LiftsOn.csmul _ lf
  simp only [score_apply, rotMoment, Bool.false_eq_true, ↓reduceIte]
  zmove [free_twX.lifts, free_twY.lifts, l q, l r] <;> zside

variable [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem price_shell [MixerTheory] {c} (ha : SoftZ a) (hb : SoftZ b) (hc : SoftZ c)
    {θ τ : K} {f : K × K → Twin}
    (lf : LiftPacket f Set.univ) (bf : ∀ φ ψ, Band p (f (φ, ψ)))
    {m : ℝ} (err : ∀ φ ψ, Price m (raw a b θ φ τ ψ - kip2 c (f (φ, ψ)))) :
    Price m (mixShell a b θ τ - kip2 c
      (fun z => ∫ᶻ φ, (∫ᶻ ψ, f (φ, ψ) z ∂circleZ) ∂circleZ)) := by
  have k : Lifts (fun z : K × K => raw a b θ z.1 τ z.2 - kip2 c (f z)) := by
    refine LiftsOn.sub ?_ (liftsOn_kip2 (p := -p) ?_ ?_ ?_)
    · zmove [ko_laws.lifts_raw ha hb]
      zside
    · rw [Set.prod_univ]; exact LiftPacket.constFamily hc.lifts
    · rw [Set.prod_univ]; exact lf
    · exact fun _ _ _ _ => (bf _ _).support _
  have li φ : LiftPacket (fun ψ => f (φ, ψ)) circleZ.set := by zmove [lf]; zside
  have lo := lift_integral (μ := circleZ) (s := circleZ.set) (f := f)
    (lf.mono (fun _ _ => Set.mem_univ _))
  have bi φ ψ (_ : ψ ∈ circleZ.set) := bf φ ψ
  rw [mixShell, kip_integral hc (fun φ _ => band_integral (bi φ) (li φ)) lo]
  simp_rw [fun φ => kip_integral hc (bi φ) (li φ), ← integralZ_sub]
  exact price_circleZ (LiftsOn.integralZ_finite (k.restrict _)) fun φ _ =>
    price_circleZ (k.comp (f := fun ψ => (φ, ψ)) (.pair (.const φ) .id)
      (fun _ _ => Set.mem_univ _)) fun ψ _ => err φ ψ

end

theorem mean_phase [PlaneTheory] (d : Bool) (t : K) (Z W : Zond) (x : HH) :
    (∫ᶻ φ, KC.phase (t*rotMoment d φ Z W) • x ∂circleZ) =
      Plane.J (t*(if d then twY Z W else twX Z W).abs) • x := by
  let L := (LinearMap.id : KC →ₗ[KC] KC).smulRight x
  rw [← IsScalarTower.algebraMap_smul (A := KC)]
  change _ = L (KC.ofK _)
  rw [Plane.J_eq_exp]
  exact (map_integralZ _ _ (L.restrictScalars K)).symm

theorem mean_far [PlaneTheory] (q r s t : K) (a b : Twin) :
    kip2 b (fun z => ∫ᶻ φ, (∫ᶻ ψ, tune (score q r s φ t ψ) 1 a z ∂circleZ) ∂circleZ) =
      farWave q r a b s t := by
  refine congrArg (kip2 b) (funext fun z => ?_)
  simp only [tune, score_apply, one_mul, KC.phase_add, mul_smul, circleZ_smul,
    mean_phase, Bool.false_eq_true, ↓reduceIte]

theorem mean_near [PlaneTheory] [SpinTheory] (q u s t : K) (a b : Twin) :
    kip2 b (fun z => ∫ᶻ φ, (∫ᶻ ψ, tune (score q q 0 φ t ψ) 1
      (rot false (bend false (u*s)) φ a) z ∂circleZ) ∂circleZ) =
      nearWave u a b s t := by
  refine congrArg (kip2 b) (funext fun z => ?_)
  simp only [tune, score_apply, one_mul, zero_mul, zero_add, mean_phase, ↓reduceIte, abs_Y,
    integralZ_smul, mixAvg_circle]
  rfl

theorem price_amplitude [KIPTheory] {x y : Rad} (hx : RadSmall p x) (hy : RadSmall p y) :
    Price (-6*p) (knorm2 (pair x y)) := by
  apply ((band_pair hx.band hy.band).price_knorm2 (price_pair hx.price hy.price)).mono
  have n : Nat.card (Cart.Index Duo) = Nat.card (Cart.Index Sp) + Nat.card (Cart.Index Sp) :=
    Nat.card_sum
  rw [n, card_index_pi_k, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num; linarith

end

open ZoomCalc Mixer

/-- Both angular comparisons and regularity. -/
theorem angleTheory [MixerTheory] [ElemTheory] [IntegrationTheory]
    [PhaseTheory] [LinChangeTheory] [RotateTheory] [FourierTheory]
    [ArcTheory] [GenericTheory] [KIPTheory] [SpinTheory] [PlaneTheory] [InstallTheory] :
    AngleTheory where
  regular_bent_prePair := regular_chart
  regular_mixShell_horiz hp q _ hu := regular_horizontal hp q hu.pos
  price_bent_far hp q r u v hu hv _ _ _ _ hx hy hz hw _ pb h hl hr s t hs ht := by
    have ha := band_pair hx.band hy.band
    have hb := soft_pair hz hw
    have c := chart q hu.pos r hv.pos
    unfold prePair
    rw [← mean_far, ← chart_pair hx.band.softZ hy.band.softZ q hu.pos r hv.pos,
      ← chart_pair hz hw q hu.pos r hv.pos]
    exact (price_shell (c.soft ha.softZ) (c.soft hb) hb
      (lift_score q r s t (.constFamily ha.lifts))
      (fun _ _ => (band_tune (score_cost q r hs ht _ _) hp hl ha Price.one).mono
        (by linarith) le_rfl)
      (far_raw hp hl hr q r hu hv hs ht ha hb (price_amplitude hx hy) pb)).mono (by linarith)
  price_bent_near hp q u hu _ _ _ _ hx hy hz hw _ pb h hl hr s t ht := by
    have ha := band_pair hx.band hy.band
    have hb := soft_pair hz hw
    have c := chart q hu.pos q hu.pos
    have rc := rotation_laws.compressed false
    unfold prePair
    rw [← mean_near q, ← chart_pair hx.band.softZ hy.band.softZ q hu.pos q hu.pos,
      ← chart_pair hz hw q hu.pos q hu.pos]
    exact (price_shell (c.soft ha.softZ) (c.soft hb) hb
      (lift_score q q 0 t (rc.lifts (.constFamily ha.lifts) (.const _) (.fst .id)))
      (fun _ _ => (band_tune (score_cost q q .zero ht _ _) hp hl (rc.band ha ..) Price.one).mono
        (by linarith) le_rfl)
      (near_raw hp hl hr q hu (bend false (u*s)) ht ha hb (price_amplitude hx hy) pb)).mono
      (by linarith)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Operator.angleTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator
