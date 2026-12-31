module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAFLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.WeakRotation

/-!
# Two legs and polar mixing

* Pair and contraction (including norms and band), determinant,
  exchange reflection law, circular average `mixAvg` of `mix`. Algebra
  for `pair`, `contract`, `twSwap` is in `AFLin`.
* The rotation laws themselves (price control including L² price,
  joint lifts/arc, adjoints, band, etc.) are imported from
  `Weak.Rotation`: open `Mixer Sweep`. At d=false:
  `rot false θ φ a` is defeq `mix a θ φ`, `rotHel false` is
  `mixHel`, and `mixAvg_eq` identifies `mixAvg a θ` with
  `avgRot false θ a`. See `compressed false`, `avg_*`, `hel_*`,
  `pt_*`, `rot_*`, `kip2_twSwap`, `band_twSwap`, etc.
  Here we include extensions to some broader classes of inputs
  (`arc_mixAvg` without a band hypothesis).

For ADS, Two waves in one chart and the resulting flat kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

section Pair

variable {X R : Type} [Reps X R] {s : Set X}

namespace LiftPacket

variable {A A' B B' : Type} [Reps A A'] [Reps B B'] {f : X → A → B}

theorem evalJoint (h : LiftPacket f s)
    {Y Y' : Type} [Reps Y Y'] {t : Set Y} {q : Y → X} {r : Y → A}
    (hq : LiftsOn q t) (hr : LiftsOn r t) (m : Set.MapsTo q t s) :
    LiftsOn (fun y => f (q y) (r y)) t :=
  h.comp (hq.pair hr) m

theorem liftsAt (h : LiftPacket f s) {x} (hx : x ∈ s) : Lifts (f x) :=
  h.evalJoint (.const _) .id (fun _ _ => hx)

theorem constFamily {g : A → B} (h : Lifts g) : LiftPacket (fun _ => g) s :=
  h.comp (.snd .id) (fun _ _ => trivial)

end LiftPacket

/-! ## Pair -/

variable [Zoom] {p q : ℝ} {x y z w : Rad} {a b : Twin}

theorem pair_ne_zero {v : Duo} (h : pair x y v ≠ 0) : x v.1 ≠ 0 ∧ y v.2 ≠ 0 := by
  constructor <;> intro e <;> apply h <;> funext i j <;> simp [pair, e]

theorem price_pair (hx : Price p x) (hy : Price q y) :
    Price (p+q) (pair x y) :=
  fun v i j => ((hx.apply v.1).apply i).mul ((hy.apply v.2).apply j)

theorem arc_pair {x y : K → Rad} (hx : Arc x) (hy : Arc y) :
    Arc (fun t => pair (x t) (y t)) :=
  fun v i j => ((hx.apply v.1).apply i).mul ((hy.apply v.2).apply j)

theorem lifts_pair {x y : X → Rad} (hx : LiftPacket x s) (hy : LiftPacket y s) :
    LiftPacket (fun t => pair (x t) (y t)) s :=
  .pi fun i => .pi fun j =>
    ((hx.evalJoint (.fst .id) (.fst (.snd .id)) (fun _ h => h)).apply i).mul
      ((hy.evalJoint (.fst .id) (.snd (.snd .id)) (fun _ h => h)).apply j)

theorem lifts_pair' (hx : Lifts x) (hy : Lifts y) :
    Lifts (pair x y) :=
  (lifts_pair (s := Set.univ) (.constFamily hx) (.constFamily hy)).liftsAt
    (Set.mem_univ (0 : K))

theorem band_pair (hx : PhaseBand p q x) (hy : PhaseBand p q y) :
    PhaseBand p q (pair x y) where
  lifts := lifts_pair' hx.lifts hy.lifts
  support _ h := ⟨hx.support _ (pair_ne_zero h).1, hy.support _ (pair_ne_zero h).2⟩
  hol v _ h hm :=
    have m := hx.hol v.1 h.fst (fun _ ht => High.fst (hm ht))
    have n := hy.hol v.2 h.snd (fun _ ht => High.snd (hm ht))
    fun i j => (m.apply i).mul (n.apply j)

theorem soft_pair (hx : SoftZ x) (hy : SoftZ y) : SoftZ (pair x y) :=
  let ⟨p,hx⟩ := hx
  let ⟨q,hy⟩ := hy
  let l := le_max_left p q
  let r := le_max_right p q
  (band_pair (hx.mono l l) (hy.mono r r)).softZ

variable [IntegrationTheory]

theorem integrable_pair (hx : IntegrableZ x volumeZ) (hy : IntegrableZ y volumeZ) :
    IntegrableZ (pair x y) volumeZ :=
  let ⟨lx, p, bx⟩ := integrableZ_volumeZ.mp hx
  let ⟨ly, q, by'⟩ := integrableZ_volumeZ.mp hy
  integrableZ_volumeZ.mpr ⟨lifts_pair' lx ly, min p q, fun _ h =>
    ⟨(bx _ (pair_ne_zero h).1).mono (min_le_left ..),
     (by' _ (pair_ne_zero h).2).mono (min_le_right ..)⟩⟩

/-! ## Contraction -/

theorem kip2_contract_eq (ha : Lifts a)
    (hw : IntegrableZ w volumeZ) (hz : IntegrableZ z volumeZ) :
    kip2 w (contract a z) = kip2 (pair w z) a := by
  have := integrableZ_volumeZ.mp (integrable_pair hw hz)
  have i : IntegrableZ (fun u => kip (pair w z u) (a u)) volumeZ :=
    let ⟨l,p,h⟩ := this
    integrableZ_volumeZ.mpr ⟨l.kip ha, p, fun u hu => h u fun e => hu (by simp [e])⟩
  rw [kip2, kip2, volumeZ_prod i]
  refine integralZ_congr' fun u _ => ?_
  simp only [kip_pi (B := fun _ : Fin 2 => Fin 2 → KC), integralZ_sum]
  rw [kip_pi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kip_kc]
  exact (kip2_smul_left (w u j) z (fun v => a (u,v) j)).symm

theorem kip2_pair_int (hx : IntegrableZ x volumeZ) (hy : IntegrableZ y volumeZ)
    (hw : IntegrableZ w volumeZ) (hz : IntegrableZ z volumeZ) :
    kip2 (pair x y) (pair w z) = kip2 x w * kip2 y z := by
  rw [← kip2_contract_eq (integrable_pair hw hz).lifts hx hy,
    contract_pair, kip2_smul_right, mul_comm]

theorem kip2_pair (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) :
    kip2 (pair x y) (pair w z) = kip2 x w * kip2 y z :=
  kip2_pair_int hx.integrableZ hy.integrableZ hw.integrableZ hz.integrableZ

variable [KIPTheory]

theorem knorm2_pair_int (hx : IntegrableZ x volumeZ) (hy : IntegrableZ y volumeZ) :
    knorm2 (pair x y) = knorm2 x * knorm2 y := by
  apply (sq_eq_sq₀ (knorm2_nonneg _) (mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _))).mp
  apply KC.ofK_injective
  rw [← (integrable_pair hx hy).kip2_self, kip2_pair_int hx hy hx hy,
    hx.kip2_self, hy.kip2_self, mul_pow, KC.ofK_mul]

theorem knorm2_pair (hx : SoftZ x) (hy : SoftZ y) :
    knorm2 (pair x y) = knorm2 x * knorm2 y :=
  knorm2_pair_int hx.integrableZ hy.integrableZ

omit [IntegrationTheory] in
theorem lifts_contract {a : X → Twin} {z : X → Rad}
    (ha : LiftPacket a s) (hz : LiftPacket z s)
    (bz : ∀ t ∈ s, ∀ u, z t u ≠ 0 → Price p u) :
    LiftPacket (fun t => contract (a t) (z t)) s := by
  refine .pi fun i => ?_
  apply liftsOn_kip2 (p := p) (f := fun r : X × Sp => z r.1)
    (g := fun r u => a r.1 (r.2,u) i)
  · exact hz.evalJoint (.fst (.fst .id)) (.snd .id) (fun _ h => h.1)
  · exact (ha.evalJoint (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))
      (fun _ h => h.1)).apply i
  · exact fun _ ht u hn _ => bz _ ht u hn

theorem lifts_contract' (ha : Lifts a) (hz : IntegrableZ z volumeZ) :
    Lifts (contract a z) :=
  let ⟨l,_,e⟩ := integrableZ_volumeZ.mp hz
  (lifts_contract (s := Set.univ) (.constFamily ha) (.constFamily l) (fun _ _ => e)).liftsAt
    (Set.mem_univ (0 : K))

omit [IntegrationTheory] [KIPTheory] in
theorem contract_ne_zero {u : Sp} (h : contract a z u ≠ 0) : ∃ v, a (u,v) ≠ 0 := by
  by_contra! e
  apply h
  funext i
  simp [contract, kip2, e]

omit [IntegrationTheory] [KIPTheory] in
theorem support_contract (ha : ∀ v, a v ≠ 0 → Price p v) (z : Rad) {u : Sp}
    (h : contract a z u ≠ 0) : Price p u :=
  let ⟨_,hn⟩ := contract_ne_zero h
  (ha _ hn).fst

theorem integrable_contract (ha : IntegrableZ a volumeZ) (hz : IntegrableZ z volumeZ) :
    IntegrableZ (contract a z) volumeZ :=
  let ⟨l,p,h⟩ := integrableZ_volumeZ.mp ha
  integrableZ_volumeZ.mpr ⟨lifts_contract' l hz, p, fun _ => support_contract h z⟩

theorem knorm2_contract_le (ha : IntegrableZ a volumeZ) (hz : IntegrableZ z volumeZ) :
    knorm2 (contract a z) ≤ knorm2 a * knorm2 z := by
  have i := integrable_contract ha hz
  rcases (knorm2_nonneg (contract a z)).eq_or_lt with e|e
  · rw [← e]; exact mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _)
  apply le_of_mul_le_mul_left _ e
  have g := (integrable_pair i hz).kip2_abs_le ha
  rw [← kip2_contract_eq ha.lifts i hz, i.kip2_self, knorm2_pair_int i hz,
    KC.abs_ofK, abs_of_nonneg (sq_nonneg _)] at g
  rwa [← sq, mul_comm (knorm2 a), ← mul_assoc]

omit [KIPTheory] in
theorem integrable_twin_slice (ha : IntegrableZ a volumeZ) (u : Sp) (i : Fin 2) :
    IntegrableZ (fun v => a (u,v) i) volumeZ :=
  let ⟨l,p,h⟩ := integrableZ_volumeZ.mp ha
  integrableZ_volumeZ.mpr ⟨(l.comp (.pair (.const _) .id) (fun _ _ => trivial)).apply i,
    p, fun v hn => (h (u,v) (fun e => hn (by simp [e]))).snd⟩

theorem arc_contract {a : K → Twin} {z : K → Rad}
    (ha : Arc a) (hz : Arc z)
    (ia : ∀ t ∈ delta, IntegrableZ (a t) volumeZ)
    (iz : ∀ t ∈ delta, IntegrableZ (z t) volumeZ) :
    Arc (fun t => contract (a t) (z t)) :=
  fun u i => arc_kip2 hz (g := fun t v => a t (u,v) i)
    (fun v => (ha.apply (u,v)).apply i) iz
    (fun t ht => integrable_twin_slice (ia t ht) u i)

theorem band_contract_int (ha : PhaseBand p q a) (hz : IntegrableZ z volumeZ) :
    PhaseBand p q (contract a z) where
  lifts := lifts_contract' ha.lifts hz
  support _ := support_contract ha.support z
  hol u r hr hm i :=
    arc_kip2 (.const z) (g := fun t v => a (r t,v) i)
      (fun v => (ha.hol (u,v) (show Arc (fun t => (r t,v)) from ⟨hr, .const v⟩)
        (fun _ ht => High.pair (hm ht) (by simp))).apply i)
      (fun _ _ => hz)
      (fun _ _ => integrable_twin_slice ha.softZ.integrableZ _ _)

theorem band_contract (ha : PhaseBand p q a) (hz : SoftZ z) :
    PhaseBand p q (contract a z) :=
  band_contract_int ha hz.integrableZ

end Pair

/-! ## Determinant -/

open KSpin

variable [Zoom]

theorem detSq_nonneg (v : Duo) : 0 ≤ detSq v :=
  div_nonneg (KC.normSq_nonneg _) (by norm_num)

theorem detSq_swap (v : Duo) : detSq v.swap = detSq v := by
  rw [detSq, spdet_swap, KC.normSq_neg]; rfl

theorem detSq_phase (θ φ : K) (z w : Sp) :
    detSq (phase θ z, phase φ w) = detSq (z,w) := by
  simp [detSq, phase_eq_spC, spdet_spC_left, spdet_spC_right]

theorem detSq_spMat {m : CMat 2} (hm : m.det.abs = 1) (z w : Sp) :
    detSq (spMat m z, spMat m w) = detSq (z,w) := by
  simp [detSq, spdet_spMat, ← KC.sq_abs, hm]

theorem detSq_antip (z w : Sp) :
    detSq (antip z, antip w) = detSq (z,w) := by
  rw [detSq, spdet_eq, spIP_antip, ← conj_spIP]
  simp [detSq, spdet_eq]

theorem detSq_smul (t : K) (v : Duo) : detSq (t • v) = t^4 * detSq v := by
  simp [detSq, spdet_smul_left, spdet_smul_right]; ring

theorem lifts_detSq : Lifts detSq :=
  (free_spdet.lifts (.fst .id) (.snd .id)).normSq.div (.const _) (fun _ _ => by norm_num)

theorem hol_detSq : Hol detSq Set.univ := by
  intro v hv _
  simp only [detSq, KC.normSq_apply, div_eq_mul_inv]
  have e := free_spdet.arc hv.fst hv.snd
  exact ((e.re.pow 2).add (e.im.pow 2)).mul (.const _)

theorem price_detSq {v : Duo} {p : ℝ} (h : Price p v) : Price (4*p) (detSq v) :=
  have h4 : Low 0 (4 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  ((free_spdet.price h.fst h.snd).normSq.div h4).mono (by linarith)

/-! ## Mixing and spinors -/

theorem mixPt_spinor (θ φ : K) (z : Duo) :
    mixPt θ φ z =
      (K.cos (θ/2) • z.1 + spC (-conj (mixB θ φ)) z.2,
       spC (mixB θ φ) z.1 + K.cos (θ/2) • z.2) := by
  simp [mixPt, sub_eq_add_neg, spC]

theorem spdet_mixPt (θ φ : K) (v : Duo) :
    spdet (mixPt θ φ v).1 (mixPt θ φ v).2 = spdet v.1 v.2 := by
  simp only [mixPt_spinor, spdet_add_left, spdet_add_right, spdet_smul_left,
    spdet_smul_right, spdet_spC_left, spdet_spC_right, spdet_self]
  rw [spdet_swap v.2]
  have h : (mixB θ φ).normSq = K.sin (θ/2) ^ 2 := by simp [mixB, KC.smul_def]
  have g := KC.mul_conj (mixB θ φ)
  rw [h, KC.ofK_pow] at g
  have e := congrArg KC.ofK (K.sin_sq_add_cos_sq (θ/2))
  rw [KC.ofK_add, KC.ofK_pow, KC.ofK_pow, KC.ofK_one] at e
  linear_combination spdet v.1 v.2 * (g + e)

theorem detSq_mixPt (θ φ : K) (v : Duo) :
    detSq (mixPt θ φ v) = detSq v := by
  rw [detSq, spdet_mixPt]; rfl

theorem mixPt_spMat (θ φ : K) (m : CMat 2) (v : Duo) :
    mixPt θ φ (spMat m v.1, spMat m v.2) =
      (spMat m (mixPt θ φ v).1, spMat m (mixPt θ φ v).2) := by
  simp only [mixPt_spinor, spMat_add, spMat_smul, spMat_spC]

theorem mixPt_antip (θ φ : K) (v : Duo) :
    mixPt θ φ (antip v.1, antip v.2) =
      (antip (mixPt θ (-φ) v).1, antip (mixPt θ (-φ) v).2) := by
  have e : mixB θ (-φ) = conj (mixB θ φ) := by
    simp [mixB, KC.smul_def, KC.phase_neg]
  have h : KOrth antip := fun z w => by
    rw [pairZ_spIP, pairZ_comm z w, pairZ_spIP, spIP_antip]
  simp only [mixPt_spinor, e, h.linear.map_add, antip_spC, h.linear.map_smul,
    starRingEnd_self_apply, map_neg]

theorem mixPt_phase (θ φ α β : K) (v : Duo) :
    mixPt θ φ (phase α v.1, phase β v.2) =
      (phase α (mixPt θ (φ + α - β) v).1, phase β (mixPt θ (φ + α - β) v).2) := by
  simp only [mixPt_spinor, phase_eq_spC, spC_add, spC_smul, ← mul_spC]
  have e : mixB θ φ * KC.phase α = KC.phase β * mixB θ (φ + α - β) := by
    rw [mixB, mixB, KC.smul_def, KC.smul_def, mul_left_comm (KC.phase β), mul_assoc,
      ← KC.phase_add, ← KC.phase_add, add_sub_cancel ..]
  have d : -conj (mixB θ φ) * KC.phase β = KC.phase α * -conj (mixB θ (φ + α - β)) := by
    simp only [mixB, KC.smul_def, map_mul, neg_mul, mul_neg]
    rw [mul_left_comm (KC.phase α), mul_assoc, KC.conj_phase, KC.conj_phase,
      ← KC.phase_add, ← KC.phase_add, show α + -(φ+α-β) = -φ+β by abel]
  rw [d,e]

/-! ## Phase covariance and exchange -/

private theorem phase_pow_eight (t : K) : KC.phase t ^ 8 = KC.phase (8*t) := by
  have h (n : ℕ) : KC.phase t ^ n = KC.phase (n*t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← KC.phase_add, Nat.cast_succ, add_mul, one_mul]
  simpa using h 8

theorem mix_phase {a : Twin} (ha : twinHelic a)
    (θ φ α β : K) (v : Duo) (i j : Fin 2) :
    mix a θ φ (phase α v.1, phase β v.2) i j =
      KC.phase (winding i * α + winding j * β) *
        mix a θ (φ+α-β) v i j := by
  rw [mix, mixPt_phase _ _ _ _ v, mix]
  unfold twinHelic at ha
  fin_cases i <;> fin_cases j <;> simp [mixHel, ha, KC.smul_def, mul_add]
  all_goals
    refine congrArg₂ (·+·) (mul_left_comm ..) ?_
    rw [← mul_assoc, ← mul_assoc]
    apply congrArg (· * _)
    simp only [mixB, KC.smul_def, map_mul, mul_pow, KC.conj_phase, phase_pow_eight]
    rw [mul_left_comm (KC.phase _), mul_assoc, ← KC.phase_add, ← KC.phase_add]
    exact congrArg (fun t => _ * KC.phase t) (by ring)

variable {a : Twin}

theorem twinHelic.swap (ha : twinHelic a) : twinHelic (twSwap a) :=
  fun α β x y i j => by
    rw [add_comm]
    exact ha β α y x j i

theorem twinHelic.left (ha : twinHelic a) (y : Sp) (j : Fin 2) :
    helic (fun x i => a (x,y) i j) :=
  fun θ x i => by simpa using ha θ 0 x y i j

theorem twinHelic.right (ha : twinHelic a) (x : Sp) (i : Fin 2) :
    helic (fun y j => a (x,y) i j) :=
  ha.swap.left x i

theorem twinHelic.neg_left (ha : twinHelic a) (x y : Sp) : a (-x,y) = a (x,y) :=
  funext fun i => funext fun j => congrFun ((ha.left y j).even x) i

theorem twinHelic_pair {x y : Rad} (hx : helic x) (hy : helic y) :
    twinHelic (pair x y) := by
  intro θ φ z w i j
  change x (phase θ z) i * y (phase φ w) j = _ * (_ * _)
  rw [hx,hy,KC.phase_add,mul_mul_mul_comm]

theorem twinHelic.contract (ha : twinHelic a) (z : Rad) : helic (Pack.contract a z) := by
  intro θ x i
  unfold Pack.contract
  rw [← kip2_smul_right]
  exact congrArg (kip2 z) (funext fun y => funext fun j => ha.left y j ..)

private theorem mixPt_zero_az (θ : K) (v : Duo) :
    mixPt θ 0 v =
      (K.cos (θ/2) • v.1 + - (K.sin (θ/2) • v.2),
       K.sin (θ/2) • v.1 + K.cos (θ/2) • v.2) := by
  simp [mixPt_spinor, mixB, KC.smul_def, ofK_spC]

private theorem mix_reflect_meridian (ha : twinHelic a) (θ : K) :
    mix a (K.pi-θ) 0 = mix (twSwap a) (-θ) 0 := by
  funext v
  have e : mixPt (K.pi-θ) 0 v = (-(mixPt (-θ) 0 v).2, (mixPt (-θ) 0 v).1) := by
    simp only [mixPt_zero_az, sub_div, neg_div, K.cos_pi_div_two_sub, K.sin_pi_div_two_sub,
      K.cos_neg, K.sin_neg, neg_smul, neg_add, neg_neg]
  rw [mix, e, ha.neg_left, mix]
  simp [mixHel, twSwap, mixB, sub_div, neg_div, KC.smul_def, K.cos_pi_div_two_sub,
      K.sin_pi_div_two_sub, Prod.swap, (show Even 8 from ⟨4,rfl⟩).neg_pow, add_comm]

theorem mix_reflect (ha : twinHelic a) (θ φ : K) :
    mix a (K.pi-θ) φ = mix (twSwap a) (-θ) φ := by
  funext v i j
  apply mul_left_cancel₀ (show KC.phase (winding i * φ + winding j * 0) ≠ 0 by simp)
  have e := mix_phase ha (K.pi-θ) 0 φ 0 v i j
  rw [mix_reflect_meridian ha] at e
  simpa only [zero_add, sub_zero] using e.symm.trans (mix_phase ha.swap (-θ) 0 φ 0 v i j)

/-! ## Circular average -/

open Mixer Mixer.Sweep

variable {X R : Type} [Reps X R] {s : Set X}

theorem lifts_twSwap {f : X → Twin} (h : LiftPacket f s) :
    LiftPacket (fun t => twSwap (f t)) s :=
  .pi fun i => .pi fun j =>
    ((h.evalJoint (.fst .id) (.pair (.snd (.snd .id)) (.fst (.snd .id)))
      (fun _ h => h)).apply j).apply i

theorem lifts_twSwap' (ha : Lifts a) : Lifts (twSwap a) :=
  (lifts_twSwap (s := Set.univ) (.constFamily ha)).liftsAt
    (Set.mem_univ (0 : K))

theorem mixAvg_circle (a : Twin) (θ : K) (z : Duo) :
    mixAvg a θ z = ∫ᶻ φ, mix a θ φ z ∂circleZ := by
  rw [mixAvg_eq]
  rfl

theorem periodic_mix (a : Twin) (θ : K) (z : Duo) :
    PeriodicAngle (fun φ => mix a θ φ z) :=
  (rot_angle false θ).post (fun R => R a z)

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]

theorem lifts_mix (ha : Lifts a) (θ : K) (z : Duo) :
    Lifts (fun φ => mix a θ φ z) :=
  lift_at ((compressed false).lifts (.constFamily ha) (.const θ) .id) z

theorem mixAvg_translate (ha : Lifts a) (θ u : K) (z : Duo) :
    (∫ᶻ φ, mix a θ (φ + u) z ∂circleZ) = mixAvg a θ z := by
  rw [mixAvg_circle]
  exact circleZ_translate u (f := fun φ => mix a θ φ z) (periodic_mix a θ z) (lifts_mix ha θ z)

theorem twinHelic.avg (h : twinHelic a) (ha : Lifts a) (θ : K) :
    twinHelic (mixAvg a θ) := by
  intro α β x y i j
  rw [mixAvg_circle, ← mixAvg_translate ha θ (α-β)]
  simp only [integralZ_apply, ← add_sub_assoc]
  refine Eq.trans (integralZ_congr fun φ _ => mix_phase h θ φ α β (x,y) i j) ?_
  exact circleZ_smul (A := KC) _ (fun φ => mix a θ (φ+α-β) (x,y) i j)

theorem mixAvg_neg (ha : Lifts a) (θ : K) :
    mixAvg a (-θ) = mixAvg a θ := by
  funext z
  rw [mixAvg_circle, ← mixAvg_translate ha θ K.pi z]
  exact integralZ_congr fun φ _ => congrFun (congrFun (rot_pi false θ φ).symm a) z

theorem mixAvg_rev (ha : Lifts a) (θ : K) (z : Duo) :
    (∫ᶻ φ, mix a θ (-φ) z ∂circleZ) = mixAvg a θ z := by
  rw [mixAvg_circle]
  exact circleZ_neg (f := fun φ => mix a θ φ z) (periodic_mix a θ z) (lifts_mix ha θ z)

theorem twSwap_mixAvg (ha : Lifts a) (θ : K) :
    twSwap (mixAvg a θ) = mixAvg (twSwap a) θ := by
  rw [← mixAvg_neg ha]
  funext z i j
  rw [mixAvg_eq (twSwap a), avgRot]
  simp_rw [rot_twSwap]
  simp only [twSwap, ← mixAvg_rev ha, integralZ_apply]
  rfl

theorem mixAvg_reflect' (ha : Lifts a) (h : twinHelic a) (θ : K) :
    mixAvg a (K.pi-θ) = mixAvg (twSwap a) θ := by
  rw [← mixAvg_neg (lifts_twSwap' ha)]
  funext z
  simp only [mixAvg_circle, mix_reflect h]

variable [GenericTheory]

theorem lifts_mixAvg {a : X → Twin} {θ : X → K}
    (ha : LiftPacket a s) (hθ : LiftsOn θ s) :
    LiftPacket (fun t => mixAvg (a t) (θ t)) s := by
  simp only [mixAvg_eq]
  exact avg_lifts false hθ ha

theorem arc_mixAvg {a : K → Twin}
    (ha : Arc a) (la : ∀ t ∈ delta, Lifts (a t)) (θ : K) :
    Arc (fun t => mixAvg (a t) θ) := by
  intro z
  simp only [mixAvg_circle]
  exact arc_integralZ_finite (fun φ _ =>
    hel_arc false (.const θ) (.const φ) (ha.apply (mixPt θ φ z)) (by simp) (by simp))
    (fun t h => (lifts_mix (la t h) θ z).restrict _)

theorem band_mixAvg {p : ℝ} (ha : Band p a) (θ : K) :
    Band p (mixAvg a θ) := by
  rw [mixAvg_eq]
  exact avg_band false ha θ

theorem kip2_mixAvg {b : Twin} (ha : SoftZ a) (hb : SoftZ b) (θ : K) :
    kip2 a (mixAvg b θ) = kip2 (mixAvg a θ) b := by
  rw [mixAvg_eq, mixAvg_eq]
  exact avg_kip false hb ha θ

theorem mixAvg_integralZ {μ : MeasureZ X} [μ.Finite] {a : X → Twin}
    (ha : LiftPacket a μ.set) (θ : K) (z : Duo) :
    mixAvg (fun w => ∫ᶻ t, a t w ∂μ) θ z = ∫ᶻ t, mixAvg (a t) θ z ∂μ := by
  simp only [mixAvg_circle]
  refine Eq.trans ?_ (integralZ_swap_finite ?_).symm
  · exact integralZ_congr fun φ _ =>
      map_integralZ μ (fun t => a t (mixPt θ φ z)) (helMap false θ φ)
  · exact lift_at ((compressed false).lifts (lift_pull ha (.fst .id) (fun _ h => h.1))
      (.const θ) (.snd .id)) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
