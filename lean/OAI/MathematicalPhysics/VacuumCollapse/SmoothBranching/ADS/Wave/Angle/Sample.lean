module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Meshwork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanCombine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Sampling lemmas for angular synthesis

Reflecting proof. Algebra and analytic regularity of pitch-spin averages.
Also weighted pushforward of a pitch family of profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-! ## Scalar multiples of lint -/

section
variable [Zoom]

theorem Lint.zero (ℓ : K) : Lint ℓ 0 := by
  refine ⟨.const _, fun _ h => (h rfl).elim, 0, .zero, fun _ => ?_⟩
  constructor <;> intros <;> simp [band]

theorem Lip.smul {T b} (h : Lip T b) (a : K) :
    Lip (|a| * T) (a • b) where
  value x := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.value x) (abs_nonneg _)
  diff x y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.diff x y) (abs_nonneg _)

theorem Lint.smul {ℓ ρ} (h : Lint ℓ ρ) {a : K} (ha : Price 0 a) : Lint ℓ (a • ρ) where
  lifts := (LiftsOn.const a).mul h.lifts
  support x hx := h.support x (fun e => hx (by rw [Pi.smul_apply, e, smul_zero]))
  lip := by
    obtain ⟨T, h₁, h₂⟩ := h.lip
    refine ⟨|a| * T, by simpa only [zero_add] using ha.abs.mul_high h₁, fun y => ?_⟩
    have he : band (a • ρ) ℓ y = a • band ρ ℓ y := by
      funext φ
      simp only [band, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
    rw [he, mul_div_assoc]
    exact (h₂ y).smul a

end

/-! ## Algebra -/

variable [Request] [Design] [Block]

/-- Node space (pitch × azimuth). -/
def nodes : Set (K × K) := pitchZ.set ×ˢ spinZ.set

/-- Pointwise price of a field on nodes. -/
def NodePrice (p : ℝ) (y : K → K → K) : Prop :=
  ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, Price p (y k a)

theorem nodeAvg_congr {y z} (h : ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, y k a = z k a) :
    nodeAvg y = nodeAvg z :=
  integralZ_congr fun _ hk => integralZ_congr (fun _ ha => h _ hk _ ha)

section
variable (y z : K → K → K)

@[simp] theorem nodeAvg_zero : nodeAvg (fun _ _ => 0) = 0 := by
  simp only [nodeAvg, integralZ_zero]

theorem nodeAvg_add : nodeAvg (fun k a => y k a + z k a) = nodeAvg y + nodeAvg z := by
  simp only [nodeAvg, integralZ_add]

theorem nodeAvg_sub : nodeAvg (fun k a => y k a - z k a) = nodeAvg y - nodeAvg z := by
  simp only [nodeAvg, integralZ_sub]

theorem nodeAvg_neg : nodeAvg (fun k a => -y k a) = -nodeAvg y := by
  simp only [nodeAvg, integralZ_neg]

theorem nodeAvg_const_mul (c : K) : nodeAvg (fun k a => c * y k a) = c * nodeAvg y := by
  simp only [nodeAvg, integralZ_const_mul]

end

/-! ## Liftability of fields -/

variable {X R Y S : Type} [Reps X R] [Reps Y S] {U : Set X} {V : Set Y}

namespace NodeLifts

theorem liftsOn {y} (h : NodeLifts y) : LiftsOn (fun p => y p.1 p.2) nodes := h

theorem comp {y} (h : NodeLifts y) {k a : X → K}
    (hk : LiftsOn k U) (ha : LiftsOn a U) (hm : ∀ x ∈ U, (k x, a x) ∈ nodes) :
    LiftsOn (fun x => y (k x) (a x)) U :=
  h.liftsOn.comp (hk.pair ha) fun _ hx => hm _ hx

theorem add {y z} (h : NodeLifts y) (g : NodeLifts z) : NodeLifts (y + z) :=
  h.liftsOn.add g.liftsOn

theorem mul {y z} (h : NodeLifts y) (g : NodeLifts z) : NodeLifts (y * z) :=
  h.liftsOn.mul g.liftsOn

theorem smul {y} (h : NodeLifts y) (c : K) : NodeLifts (c • y) :=
  (LiftsOn.const c).mul h.liftsOn

theorem neg {y} (h : NodeLifts y) : NodeLifts (-y) := h.liftsOn.neg

end NodeLifts

/-- Liftability with parameters of a field on nodes. -/
def NodeJoint (y : X → K → K → K) (U : Set X) : Prop :=
  LiftsOn (fun p => y p.1 p.2.1 p.2.2) (U ×ˢ nodes)

namespace NodeJoint

theorem liftsOn {y} (h : NodeJoint y U) :
    LiftsOn (fun p => y p.1 p.2.1 p.2.2) (U ×ˢ nodes) := h

theorem eval {y} (h : NodeJoint y U) {ι : Y → X} {k a : Y → K}
    (hι : LiftsOn ι V) (hk : LiftsOn k V) (ha : LiftsOn a V)
    (hm : ∀ t ∈ V, ι t ∈ U ∧ k t ∈ pitchZ.set ∧ a t ∈ spinZ.set) :
    LiftsOn (fun t => y (ι t) (k t) (a t)) V :=
  h.liftsOn.comp (hι.pair (hk.pair ha)) fun _ ht => hm _ ht

theorem slice {y} (h : NodeJoint y U) {x} (hx : x ∈ U) : NodeLifts (y x) :=
  h.eval (.const x) LiftsOn.id.fst LiftsOn.id.snd (fun _ ht => ⟨hx, ht⟩)

theorem comp {y} (h : NodeJoint y U) {ι : Y → X} (hι : LiftsOn ι V) (hm : Set.MapsTo ι V U) :
    NodeJoint (fun t => y (ι t)) V :=
  h.eval (hι.comp LiftsOn.id.fst fun _ hp => hp.1) LiftsOn.id.snd.fst LiftsOn.id.snd.snd
    fun _ hp => ⟨hm hp.1, hp.2⟩

theorem mul {y z} (h : NodeJoint y U) (g : NodeJoint z U) :
    NodeJoint (fun x k a => y x k a * z x k a) U := h.liftsOn.mul g.liftsOn

end NodeJoint

theorem NodeLifts.joint {y} (h : NodeLifts y) : NodeJoint (fun _ => y) U :=
  h.liftsOn.comp LiftsOn.id.snd fun _ hp => hp.2

/-! ## Liftability, price, regularity of averages -/

section
variable [GenericTheory] [IntegrationTheory]

omit [GenericTheory] in
theorem nodeAvg_const (c : K) : nodeAvg (fun _ _ => c) = c := by
  simp only [nodeAvg, integralZ_const, spinZ_mass, one_smul, pitchZ_mass]

theorem NodeJoint.avg {y} (h : NodeJoint y U) : LiftsOn (fun x => nodeAvg (y x)) U := by
  refine LiftsOn.integralZ_finite ?_
  exact LiftsOn.integralZ_finite (h.eval LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
    fun _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩)

theorem NodePrice.avg {y p} (h : NodePrice p y) (g : NodeLifts y) : Price p (nodeAvg y) := by
  have p₁ : Price 0 pitchZ.mass := pitchZ_mass.symm ▸ Price.one
  have p₂ : Price 0 spinZ.mass := spinZ_mass.symm ▸ Price.one
  rw [← zero_add p, ← zero_add (0+p)]
  exact price_integralZ_finite p₁ (LiftsOn.integralZ_finite g) fun k hk =>
    price_integralZ_finite p₂ (g.comp (.const k) .id fun _ ha => ⟨hk, ha⟩) (h k hk)

theorem compact_nodes : CompactZ nodes :=
  pitchZ.compact_set.prod spinZ.compact_set

theorem NodeLifts.exists_price {y} (h : NodeLifts y) : ∃ p, NodePrice p y := by
  obtain ⟨p, hp⟩ := (compact_nodes.image h.liftsOn).exists_price
  exact ⟨p, fun k hk a ha => hp _ ⟨(k,a), ⟨hk, ha⟩, rfl⟩⟩

theorem regularZ_nodeAvg [Arcs X] [KClose X] {r} {f : X → K → K → K}
    (hl : NodeJoint f (kThick r U))
    (h : ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, RegularZ r (fun x => f x k a) U) :
    RegularZ r (fun x => nodeAvg (f x)) U := by
  refine regularZ_integralZ_finite ?_ fun x hx k hk => RegularZ.hol ?_ x hx
  · exact LiftsOn.integralZ_finite (hl.eval LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
      fun _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩)
  · exact regularZ_integralZ_finite
      (hl.eval LiftsOn.id.fst (.const k) LiftsOn.id.snd fun _ hp => ⟨hp.1, hk, hp.2⟩)
      (fun b hb a ha => (h _ hk _ ha).hol b hb)

end

/-! ## Pushforward -/

theorem regularZ_push [KGeom] {r} {f : KS2 → K}
    (hf : RegularZ r f Set.univ) (hr : 0 ≤ r) (k a : K) :
    RegularZ r (push k a f) Set.univ :=
  hf.pre (tightZ_ks2_rotate.comp₂_univ (.const (rot k a)⁻¹) .id) hr (Set.mapsTo_univ ..)

/-- Weighted average of the radiation profiles about the sample equators. -/
def spray (f : K → KS2 → K) : (K → K → K) →ₗ[K] (KS2 → K) where
  toFun y x := nodeAvg (fun k a => y k a * push k a (f k) x)
  map_add' y z := by
    funext x
    simp only [Pi.add_apply, add_mul, nodeAvg_add]
  map_smul' c y := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, nodeAvg_const_mul]

variable {f : K → KS2 → K} {y : K → K → K}

theorem spray_apply (f y x) :
    spray f y x = nodeAvg (fun k a => y k a * push k a (f k) x) := rfl

theorem Channel.send_eq (C : Channel) (y) : C.send y = spray C.core y + C.aux y := rfl

theorem spray_even (hf : ∀ k ∈ pitchZ.set, ∀ x, f k (-x) = f k x)
    (y) (x : KS2) : spray f y (-x) = spray f y x :=
  nodeAvg_congr fun k hk a _ => by simp only [push, KS2.rotate_neg, hf _ hk]

theorem liftsOn_pitch_frame :
    LiftsOn (fun k => Mem.frame (K.sqrt (1 - pitch k ^ 2)) (pitch k)) pitchZ.set := by
  let r (k : K) := K.sqrt ((1 + pitch k) / 2)
  have hr (k) (hk : k ∈ pitchZ.set) : r k ≠ 0 :=
    have hk' := (mon_pos 5).trans_le (pitch_lb hk)
    (K.sqrt_pos.mpr (by positivity : 0 < (1 + pitch k) / 2)).ne'
  have hp := lifts_pitch.restrict pitchZ.set
  have hr' : LiftsOn r pitchZ.set :=
    ((LiftsOn.const 1 |>.add hp).div (.const 2) (fun _ _ => two_ne_zero)).sqrt
  unfold Mem.frame
  refine liftsOn_toSph.comp (LiftsOn.pi ?_) (fun k hk e => hr k hk (congrFun e 3))
  intro i
  fin_cases i
  · exact LiftsOn.const (0 : K)
  · exact ((LiftsOn.const 1).sub (hp.pow 2)).sqrt.neg.div ((LiftsOn.const 2).mul hr')
      fun _ hk => mul_ne_zero two_ne_zero (hr _ hk)
  · exact LiftsOn.const (0 : K)
  · exact hr'

variable [KGeom]

theorem liftsOn_rot : LiftsOn (fun p => rot p.1 p.2) (pitchZ.set ×ˢ Set.univ) :=
  tightZ_ks3_mul.lifts_univ.comp₂_univ
    ((lifts_spin.post KS3.lifts_az).right) liftsOn_pitch_frame.left

/-- Liftability of the point at which a profile is evaluated. -/
theorem liftsOn_point {k a : X → K} {n : X → KS2}
    (hk : LiftsOn k U) (ha : LiftsOn a U) (hn : LiftsOn n U)
    (hm : Set.MapsTo k U pitchZ.set) :
    LiftsOn (fun x => KS2.rotate (rot (k x) (a x))⁻¹ (n x)) U :=
  have h := liftsOn_rot.comp₂ hk ha (fun _ hx => ⟨hm hx, trivial⟩)
  tightZ_ks2_rotate.lifts_univ.comp₂_univ (h.post tightZ_ks3_inv.lifts_univ) hn

variable {f₀ : X → K → KS2 → K}

theorem nodeJoint_push (hf : LiftsOn (fun p => f p.1 p.2) (pitchZ.set ×ˢ Set.univ)) :
    NodeJoint (fun x k a => push k a (f k) x) Set.univ :=
  hf.comp₂ LiftsOn.id.snd.fst
    (liftsOn_point LiftsOn.id.snd.fst LiftsOn.id.snd.snd LiftsOn.id.fst (fun _ h => h.2.1))
    (fun _ h => ⟨h.2.1, trivial⟩)

variable [GenericTheory] [IntegrationTheory]

theorem spray_joint {y : X → K → K → K}
    (hf : LiftsOn (fun p => f₀ p.1 p.2.1 p.2.2) (U ×ˢ pitchZ.set ×ˢ Set.univ))
    (hy : NodeJoint y U) :
    LiftsOn (fun p => spray (f₀ p.1) (y p.1) p.2) (U ×ˢ Set.univ) := by
  refine NodeJoint.avg ?_
  refine (hy.comp LiftsOn.id.fst (fun _ h => h.1)).mul ?_
  exact hf.comp₃ LiftsOn.id.fst.fst LiftsOn.id.snd.fst
    (liftsOn_point LiftsOn.id.snd.fst LiftsOn.id.snd.snd LiftsOn.id.fst.snd (fun _ h => h.2.1))
    (fun _ h => ⟨h.1.1, h.2.1, trivial⟩)

theorem regularZ_spray {r} (hf : LiftsOn (fun p => f p.1 p.2) (pitchZ.set ×ˢ Set.univ))
    (hy : NodeLifts y) (hr : 0 ≤ r)
    (h : ∀ k ∈ pitchZ.set, RegularZ r (f k) Set.univ) :
    RegularZ r (spray f y) Set.univ := by
  refine regularZ_nodeAvg ?_ fun k hk a _ =>
    (RegularZ.const (y k a)).mul (regularZ_push (h k hk) hr k a)
  rw [kThick_univ]
  exact hy.joint.mul (nodeJoint_push hf)

theorem price_spray {p q} (hf : LiftsOn (fun p => f p.1 p.2) (pitchZ.set ×ˢ Set.univ))
    (hy : NodeLifts y) (hp : NodePrice p y) (hq : ∀ k ∈ pitchZ.set, Price q (f k)) :
    Price (p + q) (spray f y) :=
  fun x => NodePrice.avg (fun _ hk _ ha => (hp _ hk _ ha).mul (hq _ hk _))
    (hy.mul ((nodeJoint_push hf).slice (Set.mem_univ x)))

theorem band_spray {ℓ} (hf : LiftsOn (fun p => f p.1 p.2) (pitchZ.set ×ˢ Set.univ))
    (hy : NodeLifts y) (hℓ : Price 0 ℓ)
    (h : ∀ k ∈ pitchZ.set, Band ℓ (f k)) :
    Band ℓ (spray f y) :=
  fun r hr => regularZ_spray hf hy (hℓ.le hr) fun _ hk => h _ hk r hr

theorem tiny_spray {ℓ} (hf : LiftsOn (fun p => f p.1 p.2) (pitchZ.set ×ˢ Set.univ))
    (hy : NodeLifts y) (hp : NodePrice 0 y) (hℓ : Price 0 ℓ)
    (h : ∀ k ∈ pitchZ.set, Band ℓ (f k)) (hl : ∀ k ∈ pitchZ.set, Lint ℓ (f k)) :
    Tiny ℓ (spray f y) := by
  refine ⟨band_spray hf hy hℓ h, fun k a => y k a • f k, ?_,
    fun _ hk _ ha => (hl _ hk).smul (hp _ hk _ ha), rfl⟩
  exact (hy.comp LiftsOn.id.fst LiftsOn.id.snd.fst (fun _ h => ⟨h.1, h.2.1⟩)).mul
    (hf.comp₂ LiftsOn.id.fst LiftsOn.id.snd.snd fun _ h => ⟨h.1, h.2.2⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle
