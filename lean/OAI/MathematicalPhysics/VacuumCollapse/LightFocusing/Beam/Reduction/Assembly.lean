module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.GrowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WKBAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Extraction
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Pasting
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.ArrayLayer
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.AxisSplits
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionLength
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Lower
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.OutputReg
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFValid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Evolution slots and the beam run

The assembly for the evolution reduction. Public API here is just the provider for `RunAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro SmoothBranching.Stat.Rf

section

variable {Y : Mfd 3} [Pack Y]

open SmoothBranching.CEFE Fiber

variable (a : Auxiliary Y) in
abbrev Shift := LengthLift a.length (a.bundle LegSp)

/-!
## Slot choices for the evolution

We now specify all array operators for `stage`. See e.g. `topU₀`
for principal symbols, `Trail` for the physical equations they
implement. The only parameter beyond the auxiliary background
is an order shift on the spatial coframe increment.
-/

namespace Slots

variable (a : Auxiliary Y)

/-- Multiply by bundle embedding: the coframe increment feeds the low
slot, where coefficients may depend on its unwindowed value (in the
trivial bundle). -/
def embed : FOp 3 (Idx Leg) (LowIdx Y) := vmulOp (lowerMatrix a)

/-- Feedback of torsion charge to spatial legs. -/
def X : Vel := gauger a twist

/-- Feedback of curvature charge to spatial connection. -/
def A : Amp := gauger a addition

variable {a} (s : Shift a)

/-- Place spatial legs in the state (with one derivative). -/
def putLeg : BudLo := inl LegSp SpinSp ∘ₗ s.up

def putSpin : BudHi := inr LegSp SpinSp

/-- Spatial legs from state. -/
def legs : FOp 3 I (Idx LegSp) := s.down ∘ₗ fst LegSp SpinSp

/-- Full leg increment from state (including temporal gauge). -/
def pickLeg (t : ℝ) : FOp 3 I (Idx Leg) :=
  (tempus _ ∘ₗ gauger a timeLeg t + spatium _) ∘ₗ legs s

variable (a) in
def pickSpin (t : ℝ) : FOp 3 I (Idx Spin) :=
  (tempus _ ∘ₗ gauger a timeSpin t + spatium _) ∘ₗ snd LegSp SpinSp

def ops : Ops Y where
  L t := embed a ∘ₗ pickLeg s t
  U₀ t := inl Spin Out₁ ∘ₗ pickSpin a t +
    inr Spin Out₁ ∘ₗ a.dLeg.op a t ∘ₗ pickLeg s t
  U₁ t := inl Leg (Two LorAlg) ∘ₗ pickLeg s t +
    inr Leg (Two LorAlg) ∘ₗ a.dSpin.op a t ∘ₗ pickSpin a t
  V₀ t := putSpin ∘ₗ (A a t ∘ₗ snd SpinSp HP - fst SpinSp HP)
  V₁ t := putLeg s ∘ₗ (X a t ∘ₗ snd LegSp LegSp - fst LegSp LegSp)

end Slots

/-!
## Two layers for slots

The principal symbols of `Slots.ops` and the needed next orders as
specified in `WKBAPI`. Also the operator properties for `GrowAPI`.
-/

namespace TwoLayer

variable {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R]
  {i : PBun Y P} {j : PBun Y Q} {k : PBun Y R}
  {m : ℝ} {M : Matrix R Q ℂ} {N : Matrix Q P ℂ}

lemma retop {A g g' h} (p : TwoLayer i j m A g g')
    (e : ∀ t z, g t z = h t z) : TwoLayer i j m A h g' := by
  have : g = h := funext fun t => funext (e t)
  exact this ▸ p

variable [FIO.API] [QTAPI]

lemma post {A a a' B} (h : TwoLayer j k 0 B (fun _ _ => M) 0)
    (g : TwoLayer i j m A a a') :
    TwoLayer i k m (fun t => B t ∘ₗ A t) (fun t z => M * a t z)
      (fun t z => M * a' t z) := by
  refine ((h.comp g).cong_order (zero_add m)).congr_sym (fun _ _ _ _ => rfl) ?_
  intros
  simp [F.behind, F.cross, pξ]

lemma post₀ {A a B} (h : TwoLayer j k 0 B (fun _ _ => M) 0)
    (g : TwoLayer i j m A a 0) :
    TwoLayer i k m (fun t => B t ∘ₗ A t) (fun t z => M * a t z) 0 := by
  refine (h.post g).congr_sym (fun _ _ _ _ => rfl) ?_
  simp

lemma pre₀ {A B b} (h : TwoLayer j k m B b 0)
    (g : TwoLayer i j 0 A (fun _ _ => N) 0) :
    TwoLayer i k m (fun t => B t ∘ₗ A t) (fun t z => b t z * N) 0 := by
  refine ((h.comp g).cong_order (add_zero m)).congr_sym (fun _ _ _ _ => rfl) ?_
  intros
  simp [F.behind, F.cross, px]

end TwoLayer

namespace Slots

section

variable (a : Auxiliary Y)

lemma shift [LengthLift.API] : Nonempty (Shift a) :=
  LengthLift.API.nonempty a.lengthOK _

lemma synced (i j : Disk Y) (z) (h : Overlap i j Rad.buffer z.1)
    (_ : z.2 ≠ 0) : a.length (jumpP i j z) = a.length z :=
  a.length_jump (h.mono Rad.buffer.lt_one.le)

variable {a} (s : Shift a) [FIO.API] [QTAPI]

open scoped Classical in
lemma up :
    ∃ b, TwoLayer (a.bundle LegSp) (a.bundle LegSp) 1 (fun _ => s.up)
      (fun _ z => a.length z • 1) b :=
  ⟨_, .up s a.lengthOK (synced a)⟩

omit [QTAPI] in
/-- Principal symbol criterion for input launch. -/
lemma sings {P Q : Type} [Fintype P] [Fintype Q]
    {L : FOp 3 P Q} {g} {m} (h : RF.Layer Y m (fun _ => L) (fun _ => g)) :
    Birth.Sings m L g where
  real := h.real 0
  principal := ⟨h.top, fun x _ hξ i j => congrArg (fun M => M i j) (h.parity 0 x _ hξ)⟩
  gap := (h.front 0).fgap.ord

variable [DeliveryAPI]

lemma putLeg_blocked :
    RF.BlockedLayer (a.bundle LegSp) (a.bundle State) 1 (fun _ => putLeg s)
      (fun _ z => a.length z • inLeft LegSp SpinSp) := by
  classical
  obtain ⟨_, h⟩ := up s
  have g := ((nat_inl LegSp SpinSp).twoLayer a).post h
  refine g.toBlockedLayer.congr_sym ?_
  intro t x ξ _
  rw [Matrix.mul_smul, Matrix.mul_one]
  rfl

variable (a) in
omit [QTAPI] in
lemma putSpin_blocked :
    RF.BlockedLayer (a.bundle SpinSp) (a.bundle State) 0 (fun _ => putSpin)
      (fun _ _ => inRight LegSp SpinSp) :=
  ((nat_inr LegSp SpinSp).twoLayer a).toBlockedLayer

lemma starter : Starter a (putLeg s) putSpin :=
  ⟨sings (putLeg_blocked s).toLayer, sings (putSpin_blocked a).toLayer⟩

lemma launch_packed {d : Bud} (h : d.Reg a) :
    (a.bundle State).proj (d.launch Y (putLeg s) putSpin) = d.launch Y (putLeg s) putSpin := by
  have he : SectionAt a 0.52 d.e := ⟨⟨h.e_cd, h.e_per⟩, h.e_coh⟩
  have ha : SectionAt a 0.52 d.a := ⟨⟨h.a_cd, h.a_per⟩, h.a_coh⟩
  rw [Bud.launch, map_add]
  exact congrArg₂ (· + ·)
    ((putLeg_blocked s).packed 0 (he.store_rapid Y) (he.proj_store (by norm_num)))
    ((putSpin_blocked a).packed 0 (ha.store_rapid Y) (ha.proj_store (by norm_num)))

lemma legs_two :
    ∃ b, TwoLayer (a.bundle State) (a.bundle LegSp) (-1) (fun _ => legs s)
      (fun _ z => (a.length z)⁻¹ • mFst LegSp SpinSp) b := by
  classical
  have h := TwoLayer.down s a.lengthOK (synced a)
  have h := (h.comp ((nat_fst LegSp SpinSp).twoLayer a)).cong_order (add_zero _)
  refine ⟨_, h.retop ?_⟩
  intro t z
  rw [Matrix.smul_mul, Matrix.one_mul]
  rfl

lemma legs_layer : RF.Layer Y (-1) (fun _ => legs s)
    (fun _ z => (a.length z)⁻¹ • mFst LegSp SpinSp) :=
  let ⟨_, h⟩ := legs_two s
  h.toLayer

variable (a) [PrimitivesAPI]

open PrimitivesAPI

lemma X_two :
    TwoLayer (a.bundle LegSp) (a.bundle LegSp) 0 (X a) (a.eval twist) 0 :=
  well_twist.twoLayer a

lemma A_two :
    TwoLayer (a.bundle HP) (a.bundle SpinSp) 0 (A a) (a.eval addition) 0 :=
  well_addition.twoLayer a

lemma feedback : Feedback a (X a) (A a) :=
  ⟨(X_two a).toLayer, (A_two a).toLayer⟩

lemma pickSpin_two :
    TwoLayer (a.bundle State) (a.bundle Spin) 0 (pickSpin a) (a.eval topSpin) 0 := by
  have ht := ((nat_time LorAlg).twoLayer a).post₀ (well_timeSpin.twoLayer a)
  have h := ht.add ((nat_space LorAlg).twoLayer a)
  rw [zero_add] at h
  exact h.pre₀ ((nat_snd LegSp SpinSp).twoLayer a)

variable {a}

lemma pickLeg_two :
    ∃ b, TwoLayer (a.bundle State) (a.bundle Leg) (-1) (pickLeg s) (a.eval topLeg) b := by
  have ht := ((nat_time (V 4)).twoLayer a).post₀ (well_timeLeg.twoLayer a)
  have h := ht.add ((nat_space (V 4)).twoLayer a)
  obtain ⟨_, g⟩ := legs_two s
  have h := (h.comp g).cong_order (zero_add _)
  refine ⟨_, h.retop ?_⟩
  intro t z
  rw [Matrix.mul_smul]
  rfl

lemma pickLeg_blocked :
    RF.BlockedLayer (a.bundle State) (a.bundle Leg) (-1) (pickLeg s) (a.eval topLeg) :=
  let ⟨_, h⟩ := pickLeg_two s
  h.toBlockedLayer

lemma V₀_two :
    TwoLayer (a.bundle Out₀) (a.bundle State) 0 (ops s).V₀ (a.eval topV₀) 0 := by
  have h := (A_two a).pre₀ ((nat_snd SpinSp HP).twoLayer a)
  have h := h.sub ((nat_fst SpinSp HP).twoLayer a)
  rw [sub_zero] at h
  exact ((nat_inr LegSp SpinSp).twoLayer a).post₀ h

/-- Only need that the second symbol lands in the left (leg) summand.
Even if Λ has nontrivial second symbol, the last operator in V₁
is just inclusion by a constant matrix. -/
lemma V₁_two :
    ∃ b, TwoLayer (a.bundle Out₁) (a.bundle State) 1 (ops s).V₁ (a.eval topV₁) b ∧
      ∀ t z, mSnd LegSp SpinSp * b t z = 0 := by
  classical
  have h := (X_two a).pre₀ ((nat_snd LegSp LegSp).twoLayer a)
  have h := h.sub ((nat_fst LegSp LegSp).twoLayer a)
  obtain ⟨_, g⟩ := up s
  have h := (g.comp h).cong_order (add_zero _)
  have h := ((nat_inl LegSp SpinSp).twoLayer a).post h
  refine ⟨_, h.retop ?_, ?_⟩
  · intro t z
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    rfl
  · intro t z
    have h : mSnd LegSp SpinSp * (mtx fun x : LegSp => (x, (0 : SpinSp))) = 0 :=
      mSnd_left ..
    rw [← Matrix.mul_assoc, h, Matrix.zero_mul]

-- Avoid expensive unfolding of the composed operators when
-- matching the layered compositions against U₀ and U₁.

attribute [local irreducible] LinearMap.comp

variable [GeoAPI]

lemma U₀_two :
    ∃ b, TwoLayer (a.bundle State) (a.bundle In₀) 0 (ops s).U₀ (a.eval topU₀) b := by
  have hl := ((nat_inl Spin Out₁).twoLayer a).post₀ (pickSpin_two a)
  have hd := a.facts.dLeg_spec.good.twoLayer
  obtain ⟨_, hg⟩ := pickLeg_two s
  have hr := ((nat_inr Spin Out₁).twoLayer a).post ((hd.comp hg).cong_order (add_neg_cancel _))
  refine ⟨_, (hl.add hr).retop ?_⟩
  intro t z
  simp only [Pi.add_apply]
  rw [FirstOrder.principal, funext (a.facts.dLeg_spec.top t z.1 z.2)]
  rfl

/-- Its left summand, picking legs, is two orders below principal. -/
lemma U₁_two :
    TwoLayer (a.bundle State) (a.bundle In₁) 1 (ops s).U₁ (a.eval topU₁) (nextU₁ a) := by
  have hl := ((nat_inl Leg (Two LorAlg)).twoLayer a).toBlockedLayer.comp (pickLeg_blocked s)
  have hl := (TwoLayer.raise (hl.lift (n := 0) (by norm_num))).cong_order (zero_add _)
  have hd := a.facts.dSpin_spec.good.twoLayer
  have hd := (hd.comp (pickSpin_two a)).cong_order (add_zero _)
  have hr := ((nat_inr Leg (Two LorAlg)).twoLayer a).post hd
  have h := hl.add hr
  rw [zero_add, zero_add] at h
  refine h.retop ?_
  intro t z
  rw [FirstOrder.principal, funext (a.facts.dSpin_spec.top t z.1 z.2)]
  rfl

lemma weaves : Weaves a (ops s) := by
  obtain ⟨_, u⟩ := U₀_two s
  obtain ⟨_, v, hv⟩ := V₁_two s
  exact ⟨_, _, hv, u, U₁_two s, V₀_two s, v⟩

lemma ready [PBun.EmbedAPI] : ReadyOps a (ops s) := by
  obtain ⟨w⟩ := weaves s
  refine ⟨?_, w.U₀.toBlockedLayer, w.U₁.toBlockedLayer,
    w.V₀.toBlockedLayer, w.V₁.toBlockedLayer⟩
  have embed_layer : RF.BlockedLayer (a.bundle Leg) (.trivial ..) 0 (fun _ => embed a)
      (fun _ z => lowerMatrix a z.1) := by
    refine RF.BlockedLayer.vmul Rad.core_lt_buffer.le ?_
      (fun _ => lowerMatrix_real a) (fun _ => aligned_lowerMatrix a)
    exact RF.macro_of_fixed ((cd_lowerMatrix a).comp contDiff_snd)
      (fun _ => per_lowerMatrix a) 0 (fun _ _ _ _ _ => rfl)
  exact (embed_layer.comp (pickLeg_blocked s)).cong_order (zero_add _)

end

/-! ## Action identities -/

section

variable {a : Auxiliary Y} (s : Shift a)

lemma tail_pickLeg (t u) : takeTail _ (pickLeg s t u) = legs s u := by
  rw [pickLeg, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, tail_time, tail_space, zero_add]

variable (a) in
lemma tail_pickSpin (t u) : takeTail _ (pickSpin a t u) = snd LegSp SpinSp u := by
  rw [pickSpin, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, tail_time, tail_space, zero_add]

lemma legs_put {u} (hu : VRapid u) (v) :
    legs s (putLeg s u + putSpin v) = u := by
  rw [legs, LinearMap.comp_apply, putLeg, LinearMap.comp_apply, putSpin, map_add (fst ..),
    fst_inl, fst_inr, add_zero, s.down_up (hu 0)]

lemma snd_put (u v) :
    snd LegSp SpinSp (putLeg s u + putSpin v) = v := by
  rw [putLeg, LinearMap.comp_apply, putSpin, map_add, snd_inl, snd_inr, zero_add]

lemma V₁_store (t) (f : V 3 → Out₁) :
    (ops s).V₁ t (store Y f) =
      putLeg s (X a t (store Y (fun x => (f x).2)) - store Y (fun x => (f x).1)) := by
  rw [← fst_store, ← snd_store]; rfl

lemma V₀_store (t) (f : V 3 → Out₀) :
    (ops s).V₀ t (store Y f) =
      putSpin (A a t (store Y (fun x => (f x).2)) - store Y (fun x => (f x).1)) := by
  rw [← fst_store, ← snd_store]; rfl

/-!
## A viewed slice

The exact relationship between a slice of a physical trajectory and an
array state: the two picked increments are its partitioned fields.
-/

def leg (q : Trail) (t : ℝ) (x : V 3) := q.e (tx t x)

def spin (q : Trail) (t : ℝ) (x : V 3) := q.a (tx t x)

variable (a) in
def row₀ (q : Trail) (t : ℝ) (x : V 3) : In₀ :=
  (spin q t x, a.dLeg.eval t (leg q t) x)

variable (a) in
def row₁ (q : Trail) (t : ℝ) (x : V 3) : In₁ :=
  (leg q t x, a.dSpin.eval t (spin q t) x)

structure View (q : Trail) (t : ℝ) (u : FSeq 3 I) : Prop where
  legSec : SectionAt a 0.5 (leg q t)
  spinSec : SectionAt a 0.5 (spin q t)
  legVal : pickLeg s t u = store Y (leg q t)
  spinVal : pickSpin a t u = store Y (spin q t)

namespace View

variable {s} {q t u} (h : View s q t u)
include h

lemma legTail : store Y (fun x => tail (leg q t x)) = legs s u := by
  rw [← tail_store, ← h.legVal, tail_pickLeg]

lemma spinTail : store Y (fun x => tail (spin q t x)) = snd LegSp SpinSp u := by
  rw [← tail_store, ← h.spinVal, tail_pickSpin]

variable [GeoAPI]

lemma row₀Sec : SectionAt a 0.5 (row₀ a q t) :=
  h.spinSec.prod (a.facts.dLeg_spec.good.section_eval _ (by norm_num) h.legSec)

lemma row₁Sec : SectionAt a 0.5 (row₁ a q t) :=
  h.legSec.prod (a.facts.dSpin_spec.good.section_eval _ (by norm_num) h.spinSec)

variable [DeliveryAPI]

lemma U₀_store : (ops s).U₀ t u = store Y (row₀ a q t) := by
  unfold row₀
  rw [store_prod, ← h.spinVal, ← a.facts.dLeg_spec.good.op_store _ h.legSec, ← h.legVal]
  rfl

lemma U₁_store : (ops s).U₁ t u = store Y (row₁ a q t) := by
  unfold row₁
  rw [store_prod, ← h.legVal, ← a.facts.dSpin_spec.good.op_store _ h.spinSec, ← h.spinVal]
  rfl

end View

lemma start {d : Bud} (hd : d.Reg a) {u} {q}
    (h : View s q 0 u) (h₀ : u = d.launch Y (putLeg s) putSpin) :
    q.Start Y d := by
  refine ⟨h.legTail.trans ?_, h.spinTail.trans ?_⟩
  · rw [h₀, Bud.launch]
    exact legs_put s (SmoothPer.store_rapid Y ⟨hd.e_cd, hd.e_per⟩) _
  · rw [h₀, Bud.launch, snd_put]

end

/-!
## Reading off the physical right-hand side

From each viewed state in a small leg range we recover the inputs into
the two output slots of the actual renderer. These are windowed
residuals (`Tres`, `Hres`) plus the fixed-source correction. It is
important here that exactly one partition window appears, including
for products.
-/

lemma cd_legsMat : ContDiff ℝ ∞ legsMat :=
  contDiff_matrix.mpr fun i j => by
    change ContDiff ℝ ∞ (fun e : Leg => e j i)
    exact contDiff_pi.mp (contDiff_pi.mp contDiff_id j) i

namespace View

lemma unpack_window [DeliveryAPI] {J : Type} [Fintype J] {B : PBun Y J}
    {f : V 3 → Arr J} (hc : B.Coh 0.5 f) (hr : SmoothPer f)
    {x} (hx : joined (pcut Y) x ≠ 0) :
    vsynth (B.unpack (vanalyze (fun x => joined (pcut Y) x • f x))) x = f x := by
  obtain ⟨i, hi⟩ := (pmask_pcut Y).joined_mem hx
  have hw := hr.window Y
  have h₁ : (0.5 : ℝ) ≤ Rad.reach := Rad.core_lt_reach.le
  rewrite [B.unpack_at (fits_vanalyze_smooth hw.per hw.cd _) (orbit_mono h₁ hi),
    vsynth_vanalyze_smooth hw.per hw.cd]
  exact hc.read_pcut le_rfl (by norm_num) hi

/-- Factoring out one partition window in the curvature equation. -/
lemma store_quadratic {J K : Type} [Fintype J] [Fintype K]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    {src out : V 3 → E}
    {A : V 3 → Matrix (Idx E) K ℂ} {B : V 3 → Matrix (Idx E) (J × J) ℂ}
    {f f' g : V 3 → Arr J} {v v' : V 3 → Arr K}
    (hf : f = fun x => joined (pcut Y) x • f' x)
    (hv : v = fun x => joined (pcut Y) x • v' x)
    (h : ∀ x, joined (pcut Y) x ≠ 0 →
      enc (src x) + (A x *ᵥ v' x + B x *ᵥ outer (g x) (f' x)) = enc (out x)) :
    store Y src +
      vanalyze (fun x => A x *ᵥ v x + B x *ᵥ outer (g x) (f x)) =
    store Y out := by
  rw [hf, hv, store_eq, store_eq, ← map_add]
  congr 1
  funext x
  rw [Pi.add_apply, (outer _).map_smul_of_tower, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ← smul_add, ← smul_add]
  by_cases hx : joined (pcut Y) x = 0
  · rw [hx, zero_smul, zero_smul]
  · rw [h x hx]

variable {a : Auxiliary Y} {s : Shift a} {q : Trail} {t : ℝ} {u : FSeq 3 I}
variable (h : View s q t u)
include h

lemma smoothPer_T [GeoAPI] : SmoothPer (q.Tres a t) := by
  have hm : SmoothPer (fun x => a.mNew (tx t x) (leg q t x)) :=
    (smoothPer_slice a.m_cd a.m_per t).add (h.legSec.toSmoothPer.comp cd_legsMat)
  exact (hm.prod h.row₀Sec.toSmoothPer).comp (u := fun z => tors z.1 z.2)
    (contDiff_iff_contDiffAt.mpr fun _ => cd_tors contDiffAt_fst contDiffAt_snd)

variable [DeliveryAPI]

lemma low [PBun.EmbedAPI] (p : Plan Y) {x} (hx : joined (pcut Y) x ≠ 0) :
    (stage a p (ops s)).sys.b t u x = lower a x (leg q t x) := by
  let f y := lowerMatrix a y *ᵥ enc (leg q t y)
  let B := PBun.trivial Y (LowIdx Y)
  have hc : B.Coh 0.5 f := ((a.coh_enc_iff ..).mpr h.legSec.coh).aligned
    ((aligned_lowerMatrix a).mono Rad.core_lt_buffer.le)
  have hr := h.legSec.encoded
  have hf : SmoothPer f := ⟨cd_cmulVec (cd_lowerMatrix a) hr.cd, fun y k => by
    dsimp only [f]; rw [per_lowerMatrix, h.legSec.per]⟩
  funext i
  change (vsynth (B.unpack (embed a (pickLeg s t u))) x i).re = _
  rewrite [h.legVal, store_eq, embed, vmul_vanalyze (cd_lowerMatrix a).continuous
    (hr.window Y).cd.continuous]
  simp only [Matrix.mulVec_smul]
  rewrite [unpack_window hc hf hx]
  dsimp only [f]
  rw [lowerMatrix_enc, Complex.ofReal_re]

variable [GeoAPI]

lemma read₀ :
    vsynth ((ops s).U₀ t u) = fun x => joined (pcut Y) x • enc (row₀ a q t x) := by
  rw [h.U₀_store, h.row₀Sec.vsynth_store Y]

lemma read₁ :
    vsynth ((ops s).U₁ t u) = fun x => joined (pcut Y) x • enc (row₁ a q t x) := by
  rw [h.U₁_store, h.row₁Sec.vsynth_store Y]

lemma unpack₀ {x} (hx : joined (pcut Y) x ≠ 0) :
    vsynth ((a.bundle In₀).unpack ((ops s).U₀ t u)) x = enc (row₀ a q t x) := by
  rw [h.U₀_store, store_eq]
  exact unpack_window ((a.coh_enc_iff ..).mpr h.row₀Sec.coh) h.row₀Sec.encoded hx

variable [PBun.EmbedAPI] {p : Plan Y} {tol : ℝ} (r : Reads a p tol)
  (hl : ∀ x, ‖lower a x (leg q t x)‖ ≤ tol)
include r hl

lemma read_T :
    vanalyze (fun x =>
      p.c₀ t x ((stage a p (ops s)).sys.b t u x) *ᵥ vsynth ((ops s).U₀ t u) x) =
    store Y (q.Tres a t) := by
  rewrite [store_eq, h.read₀]
  congr 1
  funext x
  rewrite [Matrix.mulVec_smul]
  by_cases hx : joined (pcut Y) x = 0
  · rw [hx, zero_smul, zero_smul]
  rewrite [h.low p hx, r.torsion _ _ _ (hl x), mtx_enc (lin_tors _)]
  rfl

lemma read_H :
    store Y (source a t) + vanalyze (fun x =>
      p.c₁ t x ((stage a p (ops s)).sys.b t u x) *ᵥ vsynth ((ops s).U₁ t u) x +
      p.c₂ t x ((stage a p (ops s)).sys.b t u x) *ᵥ
        outer (vsynth ((a.bundle In₀).unpack ((ops s).U₀ t u)) x)
          (vsynth ((ops s).U₀ t u) x)) =
    store Y (q.Hres a t) := by
  refine store_quadratic h.read₀ h.read₁ fun x hx => ?_
  rewrite [h.low p hx, h.unpack₀ hx]
  have e := r.curvature t x (row₀ a q t x) (row₁ a q t x) (hl x)
  unfold Trail.Hres Trail.mm
  unfold row₀ row₁ leg spin at e ⊢
  exact e

end View

/-!
## Exact reduced equations

The renderer's right-hand side on a viewed slice; time differentiation to
the physical equations of `Trail.Good`.
-/

local notation "S" => Set.Icc (0 : ℝ) 1

/-- Differentiate smooth synthesis and analyze again to bound
an otherwise coefficientwise derivative. -/
lemma deriv_fits {J : Type} [Fintype J] {u v : ℝ → FSeq 3 J}
    (hu : PathSmooth u) (hv : PathDerivOn S u v) (s : ℝ) : FitsOn S (vsob s) v := by
  let f (z : V 4) := vsynth (u (z 0)) (sp z)
  let g t x := pd 0 f (tx t x)
  have hf : ContDiff ℝ ∞ f := hu.cd.comp ((contDiff_apply ℝ ℝ 0).prodMk contDiff_sp)
  have df := hf.differentiable (by simp)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (hf.pd 0 (by simp)).comp (contDiff_fst.tx contDiff_snd)
  obtain ⟨C, h⟩ := torBall_param hg (time_per df (by simpa [f] using fun t => tper_vsynth (u t)))
    (show IsCompact S from isCompact_Icc) s
  have he : (fun t => vanalyze (vsynth (u t))) = u :=
    funext fun t => vanalyze_vsynth' ((hu.rapid t 2).summable_vsob (by norm_num))
  have dv : PathDerivOn S u (fun t => vanalyze (g t)) := by
    rw [← he]
    intro i t ht
    exact vanalyze_param_deriv isPreconnected_Icc hu.cd.continuous.continuousOn
      hg.continuous.continuousOn
      (fun r _ x => (by simpa only [f, tx_zero, sp_tx] using
        (hasDerivAt_tx_left (df (tx r x))).hasDerivWithinAt (s := S))) ht i
  have e (t) (ht : t ∈ S) : v t = vanalyze (g t) := funext fun i =>
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (hv i t ht) (dv i t ht)
  exact ⟨_, fun t ht => (e t ht).symm ▸ (h t ht).vanalyze_sob⟩

/-- If D recovers stored spatial components from the path, D also
recovers their stored time derivative from the derivative path. -/
lemma compare [FIO.API] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] {f : V 4 → Frm E}
    {J : Type} [Fintype J] {u v : ℝ → FSeq 3 J}
    {D : FOp 3 J (Idx (Sp3 E))} {m g} (hD : RF.Layer Y m (fun _ => D) g)
    (hf : ContDiff ℝ ∞ f)
    (hu : PathSmooth u) (hv : PathDerivOn S u v)
    (he : ∀ t ∈ S, store Y (fun x => tail (f (tx t x))) = D (u t))
    {t} (ht : t ∈ S) :
    store Y (fun x => tail (pd 0 f (tx t x))) = D (v t) := by
  let L : Frm E →L[ℝ] Sp3 E := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj i.succ
  change store Y (fun x => L (pd 0 f (tx t x))) = _
  have hp (z) : pd 0 (fun z => L (f z)) z = L (pd 0 f z) := by
    rw [pd, fderiv_fun_comp z L.differentiableAt (hf.differentiable (by simp) _), L.fderiv]
    rfl
  have df := pathDerivOn_store Y (f := fun z => L (f z)) (L.contDiff.comp hf) S
  simp_rw [hp] at df
  have df' := df.congr (z := fun s => D (u s)) he (fun _ _ => rfl)
  have dv := (ord_const_iff.mp (hD.front 0).fio.ord 0).path hv (convex_Icc ..) (deriv_fits hu hv _)
  funext k
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (df' k t ht) (dv k t ht)

lemma collect {U V W : Type} [AddCommMonoid U] [AddCommMonoid V]
    [AddCommMonoid W] [Module ℂ U] [Module ℂ V] [Module ℂ W]
    (B : U →ₗ[ℂ] W) (C : V →ₗ[ℂ] W) {u u' : U} {src v v' : V}
    (hu : u = u') (hv : src + v = v') :
    C src + B u + C v = B u' + C v' := by
  rw [hu, ← hv, map_add]
  abel

variable (a : Auxiliary Y)

def rhsLeg (q : Trail) (t : ℝ) :=
  X a t (store Y (fun x => (q.Tres a t x).2)) - store Y (fun x => (q.Tres a t x).1)

def rhsSpin (q : Trail) (t : ℝ) :=
  A a t (store Y (fun x => (q.Hres a t x).2)) - store Y (fun x => (q.Hres a t x).1)

variable {a} {s : Shift a} {p : Plan Y} {q : Trail}

lemma View.rhsLeg_rapid [FIO.API] [GeoAPI] {t} {u} (h : View s q t u)
    (hx : RF.Layer Y 0 (X a) (a.eval twist)) : VRapid (rhsLeg a q t) :=
  fun r => (hx.rapid t ((h.smoothPer_T.comp contDiff_snd).store_rapid Y) r).sub
    ((h.smoothPer_T.comp contDiff_fst).store_rapid Y r)

variable [DeliveryAPI]

lemma View.rhs [PBun.EmbedAPI] [GeoAPI] {t u} (h : View s q t u)
    {tol} (r : Reads a p tol) (hl : ∀ x, ‖lower a x (leg q t x)‖ ≤ tol) :
    (stage a p (ops s)).sys.F t u =
      putLeg s (rhsLeg a q t) + putSpin (rhsSpin a q t) := by
  rw [RF.StageSetup.F, rhsLeg, rhsSpin, ← V₁_store, ← V₀_store]
  exact collect _ _ (h.read_T r hl) (h.read_H r hl)

variable [FIO.API] [RegularityAPI]

lemma restore {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axis E] [Turns E] [Body E] {m D d}
    (hD : RF.BlockedLayer (a.bundle State) (a.bundle E) m D d)
    {u} (hu : PathSmooth u) (hr : ∀ t ∈ S, vflipConj (u t) = u t)
    (hp : ∀ t ∈ S, (a.bundle State).proj (u t) = u t) :
    ∃ f : V 4 → E,
      (∀ t x, f (tx t x) = decode a (D t (u t)) x) ∧ ContDiff ℝ ∞ f ∧
      (∀ t, SectionAt a 0.52 (fun x => f (tx t x))) ∧
      (∀ t ∈ S, D t (u t) = store Y (fun x => f (tx t x))) := by
  have hv := hu.op hD.smooth
  refine ⟨fun z => decode a (D (z 0) (u (z 0))) (sp z), ?_⟩
  simp only [tx_zero, sp_tx]
  have hd := cd_decode (u := fun t => D t (u t)) a hv.cd
  have hd := hd.comp ((contDiff_apply ℝ ℝ 0).prodMk contDiff_sp)
  refine ⟨fun _ _ => trivial, hd,
    fun t => (section_decode a (hv.rapid t)).mono (by norm_num), fun t ht => ?_⟩
  refine (store_decode a (hv.rapid t) ?_ (hD.packed t (hu.rapid t) (hp t ht))).symm
  rw [hD.real t (u t), hr t ht]

variable [PBun.EmbedAPI] [GeoAPI] [QTAPI] [PrimitivesAPI] (s)

/-- Decoding to smooth physical fields. This is a standard statement;
all we need of the particular trajectory besides qualitative solution
properties is small synthesis at the leg output. -/
lemma decode_solution (h : Conforms a p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u, PathSmooth u →
      (∀ t ∈ S, vflipConj (u t) = u t) → (∀ t ∈ S, (a.bundle State).proj (u t) = u t) →
      PathDerivOn S u (fun t => (stage a p (ops s)).sys.F t (u t)) →
      (∀ t ∈ S, ∀ x, ‖vsynth (pickLeg s t (u t)) x‖ ≤ δ) →
      ∃ q : Trail, q.Good a (X a) (A a) ε ∧ ∀ t ∈ S, View s q t (u t) := by
  obtain ⟨tol, ht, r⟩ := h.reads
  obtain ⟨ε', hε', hlo⟩ := small_lower a ht
  obtain ⟨δ, hδ, hde⟩ := small_decode (E := Leg) a (lt_min hε hε')
  refine ⟨δ, hδ, fun u hu hr hp hv hs => ?_⟩
  have hl := pickLeg_blocked s
  obtain ⟨e, he, ce, se, ue⟩ := restore hl hu hr hp
  obtain ⟨b, -, cb, sb, ub⟩ := restore (pickSpin_two a).toBlockedLayer hu hr hp
  let q : Trail := ⟨e, b⟩
  have hq (t) (ht : t ∈ S) : View s q t (u t) :=
    ⟨(se t).mono (by norm_num), (sb t).mono (by norm_num), ue t ht, ub t ht⟩
  have small {t} (ht : t ∈ S) (x) : ‖e (tx t x)‖ ≤ ε ∧ ‖e (tx t x)‖ ≤ ε' := by
    rw [he]
    exact le_min_iff.mp (hde _ (hs t ht) x)
  have hw := hv.congr_deriv (fun t ht =>
    (hq t ht).rhs r (fun x => hlo x _ (small ht x).2))
  refine ⟨q, ⟨ce, cb, fun t => (se t).per, fun t => (sb t).per,
    fun t => (se t).coh, fun t => (sb t).coh, fun ht x => (small ht x).1, ?_, ?_⟩, hq⟩
  · intro t ht
    exact (compare (legs_layer s) ce hu hw (fun t h => (hq t h).legTail) ht).trans
      (legs_put s ((hq t ht).rhsLeg_rapid (feedback a).vel) _)
  · intro t ht
    have hd := ((Fiber.nat_snd LegSp SpinSp).twoLayer a).toLayer
    exact (compare hd cb hu hw (fun t h => (hq t h).spinTail) ht).trans (snd_put s _ _)

end Slots

end

namespace Slots

open SmoothBranching.Stat SmoothBranching.Ultra _root_.Set _root_.Filter Optic
open SmoothBranching.DeckStat.Rh (Session Toss)
open Birth

section

variable {Y : Mfd 3} [Pack Y] {a : Auxiliary Y} (s : Shift a)

/-- Observation for the line laws. -/
def observe : Slot I (Idx Leg) := ⟨pickLeg s, a.eval topLeg⟩

/-! ## Reading the metric from the observation -/

variable (a)

def optic (p : V 4 × (Idx Leg → ℝ)) : Mat 4 4 :=
  pull (eta 4)
    (a.mNew p.1 (coords.symm ((joined (pcut Y) (sp p.1))⁻¹ • p.2)) * a.P (sp p.1))

lemma weight_ne {i : Disk Y} {x} (hx : x ∈ precinct i) :
    joined (pcut Y) x ≠ 0 := by
  rw [(pmask_pcut Y).joined_eq (by norm_num)
    (target_orbit (precinct_patch hx))]
  exact (pcut_pos (disk_closedDisk hx)).ne'

lemma cd_optic {i : Disk Y} {z} (hz : z ∈ plank (precinct i)) :
    ContDiffAt ℝ ∞ (optic a) (z, 0) := by
  unfold optic Auxiliary.mNew
  apply contDiffAt_const.pull
  refine ContDiffAt.matrix_mul ?_ (a.P_cd.comp (contDiff_sp.comp contDiff_fst)).contDiffAt
  refine (a.m_cd.comp contDiff_fst).contDiffAt.add (cd_legsMat.contDiffAt.comp _ ?_)
  refine coords.symm.contDiff.contDiffAt.fun_comp _ ?_
  have hj : ContDiffAt ℝ ∞ (fun p : V 4 × (Idx Leg → ℝ) => joined (pcut Y) (sp p.1)) (z, 0) :=
    ((pmask_pcut Y).joined_cd.comp (contDiff_sp.comp contDiff_fst)).contDiffAt
  exact (hj.inv (weight_ne hz.2)).smul contDiffAt_snd

lemma optic_zero (z) : optic a (z, 0) = a.G z := by
  simp only [optic, map_zero, smul_zero, a.mNew_zero, a.m_decomp, a.metric]

variable {a} {s}

lemma optic_slot {u : ℝ → FSeq 3 I} {q : Trail} {z}
    (h : View s q (z 0) (u (z 0))) {i : Disk Y} (hx : sp z ∈ precinct i) :
    q.metric a z = optic a (z, Law.slot (observe s) u z) := by
  have hslot : Law.slot (observe s) u z =
      joined (pcut Y) (sp z) • coords (q.e z) := by
    funext j
    change (vsynth (pickLeg s (z 0) (u (z 0))) (sp z) j).re = _
    rw [h.legVal, h.legSec.vsynth_store Y]
    simp [enc_apply, leg]
  rw [hslot, optic, inv_smul_smul₀ (weight_ne hx), ContinuousLinearEquiv.symm_apply_apply]
  rfl

variable (s) in
def Outcome (g : MetricField Y) (D : Set Y) (u : ℝ → FSeq 3 I)
    (m : MetricField Y) : Prop :=
  (Vacuum m ∧ SameOutside D g m) ∧
  ∀ i : Disk Y, ∀ z ∈ plank (precinct i),
    formula m i z = optic a (z, Law.slot (observe s) u z)

variable {g : MetricField Y} {D : Set Y}

lemma outcome [CurvatureAPI] [SecondAPI] (hm : Matches g a)
    {ε} {l : Loom} (hl : Grows a D (putLeg s) putSpin (X a) (A a) ε l)
    {d} (hd : Sheet (a.folio D) d)
    {u : ℝ → FSeq 3 I} (hi : u 0 = l.launch (a.folio D) d)
    {q : Trail} (hq : q.Good a (X a) (A a) ε)
    (hv : ∀ t ∈ Icc 0 1, View s q t (u t)) :
    ∃ m, Outcome s g D u m := by
  obtain ⟨b, hb, he, h⟩ := hl.fits hd
  have hloc := h q hq (start s hb (hv 0 (by simp)) (hi.trans he))
  obtain ⟨m, hvac, hext, hf⟩ := stitch hm hloc
  exact ⟨m, ⟨hvac, hext⟩, fun i z hz =>
    (hf i z hz.2).trans (optic_slot (hv (z 0) hz.1) hz.2)⟩

/-! ## Turning a screened trajectory into a run -/

variable [Freq] {p : Plan Y} {u : Hy (ℝ → FSeq 3 I)}

lemma success
    (hg : OnStage g) (hm : Matches g a)
    {w} (hu : RF.Screened (stage a p (ops s)) (observe s) w u)
    {m : Hy (MetricField Y)} (ho : Ev (Outcome s g D u m)) :
    Success g D m := by
  refine ⟨ho.mono (fun h => h.1), fun i => ?_⟩
  have sub : precinct i ⊆ orbit i Rad.buffer :=
    (disk_mono (by change (1:ℝ)/3 ≤ 0.7; norm_num)).trans disk_orbit
  refine hu.report i (precinct_open i) sub (Optic.regular hg i)
    (ho.mono fun h => Optic.regular h.1.1.toOnStage i) ?_
  exact ⟨optic a, fun z hz => ⟨cd_optic a hz,
    (hm (precinct_box hz)).eq_of_nhds.trans (optic_zero a z).symm⟩,
    ho.mono fun h => h.2 i⟩

variable [FIO.API] [QTAPI] [DeliveryAPI] [PrimitivesAPI]

lemma small (hu : RegularSolution (stage a p (ops s)).sys u)
    {δ : ℝ} (hδ : 0 < δ) :
    Ev (∀ t x, ‖vsynth (pickLeg s t (u t)) x‖ ≤ δ) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
  have h := (hu.jet le_rfl (pickLeg_blocked s).smooth (t,x)).val
  simp only [smul_zero, add_zero] at h
  fgrow [h, Freq.huge.pos, Freq.large, hδ]

lemma close_run [RegularityAPI] [PBun.EmbedAPI] [GeoAPI] [CurvatureAPI] [SecondAPI]
    (hg : OnStage g) (hm : Matches g a) (hp : Conforms a p)
    {ε} (hε : 0 < ε) {l : Loom} (hl : Grows a D (putLeg s) putSpin (X a) (A a) ε l)
    {d : Hy Constraint.Pair} (hd : Ev (Sheet (a.folio D) d))
    (hu : RF.Screened (stage a p (ops s)) (observe s) (l.launch (a.folio D) d) u) :
    ∃ m, Success g D m := by
  obtain ⟨δ, hδ, h⟩ := decode_solution s hp hε
  have hex : Ev (∃ m, Outcome s g D u m) := by
    filter_upwards [hd, hu.initial, hu.smooth, hu.real, hu.packed, hu.deriv,
      small hu.toRegularSolution hδ] with _ hs hi hc hr hb hv hw
    obtain ⟨_, hq, hview⟩ := h _ hc hr hb hv (fun t _ => hw t)
    exact outcome hm hl hs hi hq hview
  obtain ⟨m, ho⟩ := ev_exists.mp hex
  exact ⟨m, success hg hm hu ho⟩

end

/-! ## The run -/

public theorem provideRun [FIO.API] [QTAPI] [DeliveryAPI] [LengthLift.API]
    [RegularityAPI] [PBun.EmbedAPI]
    [GeoAPI] [PrimitivesAPI] [FactoryAPI] [WKBAPI] [GrowAPI]
    [BirthAPI] [RF.Screening] [CurvatureAPI] [SecondAPI] :
    RunAPI := by
  constructor
  intro Y _ _ _ g D a hm hg hD hf

  -- Fixed choices: evolution system, launch and covariance model.
  obtain ⟨s⟩ := shift a
  obtain ⟨p, hp⟩ := FactoryAPI.plan a
  obtain ⟨ε, hε, l, hl⟩ := GrowAPI.grow D (starter s) (feedback a)
  have ho := ready s
  have hv := hp.valid _ ho
  have hq := WKBAPI.pairModel a p _ hp ho (weaves s)

  -- The constraint construction produces sheets against any matching
  -- launch. Here reproduction matches the model.
  let S : Session := ⟨0.52, by norm_num, le_rfl, univ, .of_forall (fun _ => trivial)⟩
  obtain ⟨d, hd⟩ := BirthAPI.birth S a hD hf

  let w (b : Toss) : Hy (FSeq 3 I) := l.launch (a.folio D) (d b)
  have hw : ∀ᶠ b in S.hp, Ev ((a.bundle State).proj (w b) = w b) := by
    refine hd.good.mono fun b h => h.2.mono fun hs => ?_
    obtain ⟨_, hb, he, -⟩ := hl.fits hs
    unfold w
    rw [he, launch_packed s hb]

  -- Feed these data to the analytic renderer with our observation slot.
  have render := RF.Screening.render S hv hq (a.quadraticLength _ rfl)
    (observe s) (pickLeg_blocked s).toLayer w
    (fun _ => hd.seedable hl.tame hl.matches_front) hw
  obtain ⟨b, hb, u, hu⟩ := (hd.good.and render).exists
  exact close_run hg hm hp hε hl hb.2 hu

end Slots

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Reduction.Slots.provideRun

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
