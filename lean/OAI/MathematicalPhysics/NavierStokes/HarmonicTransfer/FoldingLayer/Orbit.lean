module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Layer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.LabelRotationAndNodeGeometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.CatAlgebra
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Recur
public import OAI.Analysis.AsymptoticField.Offset

/-!
# Orbit, slope, alphabet transport
On the folding torus (Paper II A5). First, using the triangular
and deck properties of one-step maps, construct regular transitions
`Orbit` between all pairs of nodes; build slope. Then compute the
one-step coefficients for transport of our frames.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Multi-step transport on the covering torus
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol
open Function

theorem Route.Leg.origin {r : Route} {i} (h : r.Leg i) : r.G i 0 = 0 :=
  Odd.map_zero h.G_odd

namespace Route.Good

variable {r : Route} (hr : r.Good)
include hr

theorem dspan : DSpan 0 r.N :=
  ⟨zero_mem _, hr.N_int, hr.N_pos.le, by rw [sub_zero, hr.norm_N]⟩

theorem link {i} (hi : i ∈ r.steps) : r.q (i + 1) = r.q i * r.B i :=
  (mul_div_cancel₀ _ (hr.node (src hi)).q_ne).symm

theorem reg_q : RegularOn r.q r.nodes := Suspension.discrete hr.q_ni

private theorem run : ∃ f, DSpan.Run 0 r.N r.G f := by
  refine hr.dspan.evolve hr.G_ni (hr.q_ni.pow 2)
    (fun _ hi => pow_pos (hr.node hi).q_pos _) zero_lt_one ?_
  intro i hi
  have leg := hr.step hi
  refine ⟨leg.origin, leg.G_regular, fun _ => (leg.G_jet _).toOffset zero_le_one, _,
    by rw [hr.link hi, mul_pow], leg.G_lip, fun x y => ?_⟩
  simpa only [Gi, leftInverse_invFun leg.G_bij.injective _] using
    leg.Gi_lip (r.G i x) (r.G i y)

variable {f : 𝓡 → Plane → Plane} (hf : DSpan.Run 0 r.N r.G f)
include hf

private theorem odd {i} (hi : i ∈ r.nodes) x : f i (-x) = -f i x := by
  simpa [hf.start] using hf.follow hr.dspan (hf.path x).neg
    (fun _ hj => by rw [hf.step hj, (hr.step hj).G_odd]) hi

private theorem deck {i} (hi : i ∈ r.nodes) {h} (hh : Deck h) x :
    f i (x + h) = f i x + cat (r.time i) h := by
  rw [show x + h = f 0 x + cat (r.time 0) h by simp [hf.start, hr.time_zero]]
  refine hf.follow hr.dspan ((hf.path x).add
    (ni_cat hr.time_ni (fun _ hj => (hr.node hj).time_bound) (NearlyInternalOn.const h)))
    ?_ hi
  intro j hj
  have hs := hr.node (src hj)
  have bd : r.dt j ≼ₐ clogN := Arch.sub (hr.node (dst hj)).time_bound hs.time_bound
  rw [hf.step hj, (hr.step hj).G_deck _ (cat_deck hs.time_bound hs.time_int hh),
    ← cat_add _ bd hs.time_bound, dt, sub_add_cancel]

private theorem tri {i} (hi : i ∈ r.nodes) x : u (f i x) = r.q i * u x := by
  have ni := ((hf.path x).clm u).div hr.q_ni (fun _ hj => (hr.node hj).q_ne)
  have h := NearlyInternalOn.irange_eq ni hr.zero_node hi hi.2.1 fun j hj _ => by
    rw [hf.step hj, (hr.step hj).G_tri, hr.link hj, mul_comm (r.q j),
      mul_div_mul_left _ _ (zero_lt_one.trans_le (hr.step hj).B_lb').ne']
  rwa [hf.start, hr.q_zero, div_one, div_eq_iff_mul_eq (hr.node hi).q_ne, mul_comm, eq_comm] at h

end Route.Good

/-- Regular transitions; first index is destination. -/
structure Orbit (r : Route) where
  route : r.Good
  pull : 𝓡 → 𝓡 → Lab → Lab
  reg : RegularOn (fun p => pull p.1.1 p.1.2 p.2) ((r.nodes ×ˢ r.nodes) ×ˢ univ)
  self {i} (hi : i ∈ r.nodes) (x) : pull i i x = x
  comp {i j k} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hk : k ∈ r.nodes) (x) :
    pull i j (pull j k x) = pull i k x
  next {i} (hi : i ∈ r.steps) : pull (i + 1) i = r.fwd i
  neg {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) :
    pull i j (blink x) = blink (pull i j x)
  deck {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) {h} (hh : Period h) :
    ∃ k, Period k ∧ ∀ x, pull i j (x + h) = pull i j x + k
  theta {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) (θ : 𝓡) :
    pull i j (x + θ • asymptoticUnitVec 1) = pull i j x + θ • asymptoticUnitVec 1
  first {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) :
    pull i j x 0 = (r.q i / r.q j) * x 0
  angle {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) : pull i j x 1 = x 1

variable {r : Route}

theorem Route.Good.orbit (hr : r.Good) : Nonempty (Orbit r) := by
  obtain ⟨f, hf⟩ := hr.run
  let inv j := invFun (f j)
  have l {j} (hj : j ∈ r.nodes) y : inv j (f j y) = y :=
    leftInverse_invFun (hf.bij hj).injective _
  have rgt {j} (hj : j ∈ r.nodes) y : f j (inv j y) = y :=
    rightInverse_invFun (hf.bij hj).surjective _
  let p i j := cyl fun x => f i (inv j x)
  refine ⟨⟨hr, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩⟩
  · exact regularOn_loc (hf.reg.comp (RegularOn.id.fst.fst.prod
      (hf.inv.comp (RegularOn.id.fst.snd.prod (RegularOn.id.snd.clm foot))
        (fun _ h => ⟨h.1.2, trivial⟩))) (fun _ h => ⟨h.1.1, trivial⟩))
        (RegularOn.id.snd.apply 1)
  · intro i hi x
    simp [p, cyl, rgt hi]
  · intro i j k hi hj hk x
    simp [p, cyl, l hj]
  · intro i hi
    funext x
    simp [p, cyl, hf.step hi, rgt (Route.src hi), Route.fwd]
  · intro i j hi hj x
    have e y : inv j (-y) = -inv j y :=
      (hf.bij hj).injective (by rw [hr.odd hf hj, rgt hj, rgt hj])
    simp [p, cyl, e, hr.odd hf hi]
  · intro i j hi hj h hh
    obtain ⟨d, e⟩ := (cat_bij (hr.node hj).time_bound).surjective (foot h)
    have dck : Deck d :=
      (cat_deck_iff (hr.node hj).time_bound (hr.node hj).time_int d).mp (e.symm ▸ hh.1)
    have ive y : inv j (y + foot h) = inv j y + d :=
      (hf.bij hj).injective (by rw [rgt hj, hr.deck hf hj dck, e, rgt hj])
    exact ⟨_, Period.loc (cat_deck (hr.node hi).time_bound (hr.node hi).time_int dck) hh.2,
      fun _ => by simp [p, cyl, ive, hr.deck hf hi dck, loc_add]⟩
  · intro i j hi hj x θ
    exact lab_ext (by simp [p]) rfl
  · intro i j hi hj x
    have e : x 0 = r.q j * u (inv j (foot x)) := by rw [← hr.tri hf hj, rgt hj, u_foot]
    change u (f i (inv j (foot x))) = _
    rw [hr.tri hf hi, e, ← mul_assoc, div_mul_cancel₀ _ (hr.node hj).q_ne]

section Joint

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Regular families on any subset of times. -/
abbrev Joint (S : Set 𝓡) (f : 𝓡 → Lab → Y) :=
  RegularOn (uncurry f) (S ×ˢ univ)

variable {S : Set 𝓡} {f : 𝓡 → Lab → Y} {g : 𝓡 → Lab → Lab}

theorem Joint.slice (hf : Joint S f) {i} (hi : i ∈ S) : Regular (f i) :=
  hf.holdLeft hi

theorem Joint.along (hf : Joint S f) {x} (hx : NearlyInternalOn x S) :
    NearlyInternalOn (fun i => f i (x i)) S :=
  hf.ni.comp (NearlyInternalOn.id.prod hx) fun _ hi => ⟨hi, trivial⟩

theorem Joint.inner (hf : Joint S f) (hg : Joint S g) : Joint S (fun i x => f i (g i x)) :=
  hf.comp (RegularOn.id.fst.prod hg) (fun _ h => ⟨h.1, trivial⟩)

theorem Joint.cv (hf : Joint S f) (hg : Joint S g) : Joint S (fun i => cv (g i) (f i)) := by
  simpa only [dirDerivWithin_univ] using! hf.sliceDir_right hg fun _ hp =>
    Filter.Eventually.of_forall fun _ => ⟨hp.1, trivial⟩

theorem Joint.leaf {b : 𝓡 → Lab → 𝓡} (hb : Joint S b) : Joint S (fun i => leaf (b i)) := by
  unfold Joint uncurry
  simp only [leaf_eq]
  exact (RegularOn.const _).add (hb.smul (RegularOn.const _))

end Joint

theorem Route.Leg.high_level {i} (h : r.Leg i) (hi : r.At i) (hj : r.At (i + 1))
    {x} (hx : 1 ≤ r.level i x) : 100 ≤ r.level (i + 1) (r.fwd i x) := by
  apply (hj.score_iff (by norm_num)).mpr
  rw [foot_cyl]
  exact h.G_clear ((hi.score_iff (by norm_num)).mp hx)

private theorem derivative_projection {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f : X → X} {x} (hf : DifferentiableAt 𝓡 f x) (l : X →L[𝓡] 𝓡)
    {a : 𝓡} (e : ∀ y, l (f y) = a * l y) (v) : l (fderiv 𝓡 f x v) = a * l v := by
  have h := fderiv_fun_comp x l.differentiableAt hf
  rw [funext e, (l.hasFDerivAt.const_mul a).fderiv, l.fderiv] at h
  exact DFunLike.congr_fun h.symm v

namespace Orbit

variable (o : Orbit r) {i j k : 𝓡}

theorem pull_from (hi : i ∈ r.nodes) : Joint r.nodes (fun j => o.pull j i) :=
  o.reg.comp ((RegularOn.id.fst.prod (RegularOn.const i)).prod RegularOn.id.snd)
    (fun _ h => ⟨⟨h.1, hi⟩, trivial⟩)

theorem pull_to (hi : i ∈ r.nodes) : Joint r.nodes (o.pull i) :=
  o.reg.comp (((RegularOn.const i).prod RegularOn.id.fst).prod RegularOn.id.snd)
    (fun _ h => ⟨⟨hi, h.1⟩, trivial⟩)

theorem pull_regular (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) : Regular (o.pull i j) :=
  (o.pull_to hi).slice hj

theorem cancel (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) :
    o.pull i j (o.pull j i x) = x :=
  (o.comp hi hj hi x).trans (o.self hi x)

theorem pull_period (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) {h} (hh : Period h) :
    Period (o.pull i j (x + h) - o.pull i j x) := by
  obtain ⟨_, hk, e⟩ := o.deck hi hj hh
  rwa [e, add_sub_cancel_left]

open Route (src dst)

theorem to_fwd (hi : i ∈ r.nodes) (hj : j ∈ r.steps) (x) :
    o.pull i (j + 1) (r.fwd j x) = o.pull i j x := by
  rw [← o.next hj, o.comp hi (dst hj) (src hj)]

theorem from_fwd (hi : i ∈ r.steps) (hj : j ∈ r.nodes) (x) :
    o.pull (i + 1) j x = r.fwd i (o.pull i j x) := by
  rw [← o.next hi, o.comp (dst hi) (src hi) hj]

theorem track (hi : i ∈ r.nodes) (x) : NearlyInternalOn (fun j => o.pull j i x) r.nodes :=
  (o.pull_from hi).along (NearlyInternalOn.const _)

/-- Persistence of clearance by an order argument with the threshold gap. -/
theorem clear (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
    {m} (hm : m ∈ Icc 2 100) {x} (hx : m ≤ r.level i (o.pull i j x)) :
    m ≤ r.level j x := by
  let a k := r.level k (o.pull k j x)
  have na : NearlyInternalOn a r.nodes :=
    o.route.score_ni.comp (NearlyInternalOn.id.prod ((o.track hj x).clm foot))
      (fun _ h => ⟨h, trivial⟩)
  have inc : min m (max 1 (a i)) ≤ min m (max 1 (a j)) := by
    have hn := ((NearlyInternalOn.const m).min ((NearlyInternalOn.const 1).max na))
    refine NearlyInternalOn.irange_le (f := fun k => min m (max 1 (a k))) hn hi hj hij ?_
    intro k hk _
    refine le_min (min_le_left ..) ?_
    rcases le_total (a k) 1 with h | h
    · exact (min_le_right ..).trans (le_max_of_le_left (max_le le_rfl h))
    refine (min_le_left ..).trans (le_max_of_le_right (hm.2.trans ?_))
    dsimp only [a]
    rw [o.from_fwd hk hj]
    exact (o.route.step hk).high_level (o.route.node (src hk)) (o.route.node (dst hk)) h
  have hmj : m ≤ max 1 (a j) :=
    ((le_min le_rfl (le_max_of_le_right hx)).trans inc).trans (min_le_right ..)
  rw [← o.self hj x]
  exact (le_max_iff.mp hmj).resolve_left ((one_lt_two.trans_le hm.1).not_ge)

theorem diff (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) :
    DifferentiableAt 𝓡 (o.pull i j) x :=
  ((o.pull_regular hi hj).regAt Filter.univ_mem).diff

theorem d_comp (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hk : k ∈ r.nodes) (x v) :
    fderiv 𝓡 (o.pull i j) (o.pull j k x) (fderiv 𝓡 (o.pull j k) x v) =
    fderiv 𝓡 (o.pull i k) x v := by
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_fun_comp x (o.diff hi hj _) (o.diff hj hk _), funext (o.comp hi hj hk)]

theorem d_first (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x v) :
    fderiv 𝓡 (o.pull i j) x v 0 = (r.q i / r.q j) * v 0 :=
  derivative_projection (o.diff hi hj x) (.proj 0) (o.first hi hj) v

theorem d_angle (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x v) :
    fderiv 𝓡 (o.pull i j) x v 1 = v 1 := by
  rw [← one_mul (v 1)]
  exact derivative_projection (o.diff hi hj x) (.proj 1)
    (fun y => by rw [one_mul]; exact o.angle hi hj y) v

theorem vertical (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) :
    ∃ a : 𝓡, vv (o.pull i j) x = a • asymptoticUnitVec 2 := by
  refine ⟨vv (o.pull i j) x 2, ?_⟩
  ext k
  fin_cases k <;> simp [vv, cv, asymptoticUnitVec, o.d_first hi hj, o.d_angle hi hj]

theorem d_period (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) :
    Per (fderiv 𝓡 (o.pull i j)) := by
  intro x h hh
  obtain ⟨k, _, e⟩ := o.deck hi hj hh
  rw [← fderiv_comp_add_right, funext e, fderiv_add_const]

theorem d_theta (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) :
    Axisym (fderiv 𝓡 (o.pull i j)) := by
  intro x θ
  rw [← fderiv_comp_add_right, funext (fun y => o.theta hi hj y θ), fderiv_add_const]

theorem d_blink (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x v) :
    fderiv 𝓡 (o.pull i j) (blink x) (blink v) = blink (fderiv 𝓡 (o.pull i j) x v) := by
  rw [fderiv_comp_blink (o.pull_regular hi hj), funext (o.neg hi hj),
    fderiv_fun_comp x (regular_blink.regAt Filter.univ_mem).diff (o.diff hi hj _),
    fderiv_blink, ContinuousLinearMap.comp_apply, blinkL_apply]

/-- Slope at i as projectivized tangent image from node zero. -/
def slope (b : Lab → 𝓡) (i : 𝓡) (x : Lab) : 𝓡 :=
  cv (leaf b) (o.pull i 0) (o.pull 0 i x) 2 / r.q i

variable {b : Lab → 𝓡}

theorem slope_joint (hb : Regular b) : Joint r.nodes (o.slope b) := by
  have l : Joint r.nodes (fun _ => leaf b) := Joint.leaf hb.liftRight
  exact (((o.pull_from o.route.zero_node).cv l).inner
    (o.pull_to o.route.zero_node)).apply 2 |>.div
    o.route.reg_q.liftLeft (fun _ h => (o.route.node h.1).q_ne)

theorem slope_period (hi : i ∈ r.nodes) (hb : Per b) : Per (o.slope b i) := by
  intro x h hh
  obtain ⟨d, hd, e⟩ := o.deck o.route.zero_node hi hh
  simp only [slope, cv, e, leaf_eq, o.d_period hi o.route.zero_node _ d hd, hb _ d hd]

theorem slope_axis (hi : i ∈ r.nodes) (hb : Axisym b) : Axisym (o.slope b i) := by
  intro x θ
  simp only [slope, cv, o.theta o.route.zero_node hi, leaf_eq,
    o.d_theta hi o.route.zero_node _ θ, hb _ θ]

theorem slope_blink (hi : i ∈ r.nodes) (hb : ∀ x, b (blink x) = b x) (x) :
    o.slope b i (blink x) = o.slope b i x := by
  have e y : leaf b (blink y) = -blink (leaf b y) := by
    simp [leaf_eq, hb, add_comm]
  unfold slope cv
  rw [o.neg o.route.zero_node hi, e, map_neg, o.d_blink hi o.route.zero_node,
    Pi.neg_apply, blink_2, neg_neg]

theorem slope_zero (b) : o.slope b 0 = b := by
  funext x
  have e : o.pull 0 0 = id := funext (o.self o.route.zero_node)
  rw [slope, cv, e, o.route.q_zero, div_one, fderiv_id]
  rfl

private theorem slope_from (hi : i ∈ r.nodes) (b) (x) :
    fderiv 𝓡 (o.pull i 0) x (leaf b x) =
      r.q i • leaf (o.slope b i) (o.pull i 0 x) := by
  have h0 := o.route.zero_node
  ext k
  fin_cases k
  · simp [o.d_first hi h0, leaf, o.route.q_zero]
  · simp [o.d_angle hi h0, leaf]
  · change _ = r.q i * o.slope b i (o.pull i 0 x)
    rw [slope, o.cancel h0 hi, mul_div_cancel₀ _ (o.route.node hi).q_ne]
    rfl

theorem push (hi : i ∈ r.steps) (b) (x) :
    cv (leaf (o.slope b i)) (r.fwd i) x =
      r.B i • leaf (o.slope b (i + 1)) (r.fwd i x) := by
  have h0 := o.route.zero_node
  obtain ⟨y, rfl⟩ : ∃ y, x = o.pull i 0 y := ⟨_, (o.cancel (src hi) h0 x).symm⟩
  rw [cv, ← o.next hi, o.comp (dst hi) (src hi) h0]
  apply smul_right_injective _ (o.route.node (src hi)).q_ne
  dsimp only
  rw [← map_smul, ← o.slope_from (src hi), o.d_comp (dst hi) (src hi) h0,
    o.slope_from (dst hi), smul_smul, ← o.route.link hi]

end Orbit

end HarmonicTransfer.FoldingLayer

/-!
## One-step transport coefficients (Paper II A5)

The derivative pushes the alphabet directions independently and expansively.

* `Ray`: indexing the three letters across frames (`Ray.field`).
* `Route.factor`: derivative factor, as a function of source.
* `Route.Leg.forward`: push all, assuming leaf pushed.
* Hence one-step conormal calculus in both directions (here
`Tube.Good.con_fwd`, precomposition by the forward map).
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol
open Filter Function

inductive Ray | tangential | angular | normal

def Ray.field (b : Lab → 𝓡) (K : 𝓡) : Ray → Lab → Lab
  | .tangential => leaf b
  | .angular => fun _ => asymptoticUnitVec 1
  | .normal => fun _ => K⁻¹ • asymptoticUnitVec 2

variable {b : Lab → 𝓡} {K : 𝓡} {w : Lab → Lab}

theorem Ray.mem (d : Ray) : d.field b K ∈ alf b K := by
  cases d
  · exact leaf_mem
  · exact angle_mem
  · exact normal_mem

theorem alf_cases (hw : w ∈ alf b K) : ∃ d : Ray, d.field b K = w := by
  rcases hw with rfl | rfl | h
  · exact ⟨.tangential, rfl⟩
  · exact ⟨.angular, rfl⟩
  · exact ⟨.normal, (mem_singleton_iff.mp h).symm⟩

namespace Route

/-- Meridian Jacobian of the forward map. -/
def jacLab (r : Route) (i : 𝓡) (x : Lab) : 𝓡 :=
  jac (r.G i) (foot x)

/-- Factor expanding a given letter. -/
def factor (r : Route) (i : 𝓡) : Ray → Lab → 𝓡
  | .tangential => fun _ => r.B i
  | .angular => fun _ => 1
  | .normal => fun x => r.jacLab i x / r.c i

/-- Slope of the image of the constant horizontal direction. -/
def shear (r : Route) (i : 𝓡) (x : Lab) : 𝓡 :=
  v (fderiv 𝓡 (r.G i) (foot x) eu) / r.B i

/-- Linear coefficient in slope transformation. -/
def shrink (r : Route) (i : 𝓡) (x : Lab) : 𝓡 :=
  r.jacLab i x / (r.B i) ^ 2

variable {r : Route} {i : 𝓡}

namespace Leg
variable (h : r.Leg i)
include h

theorem regular_fwd : Regular (r.fwd i) := regular_cyl h.G_regular

theorem B_pos : 0 < r.B i := zero_lt_one.trans_le h.B_lb'

theorem c_pos : 0 < r.c i := one_half_pos.trans_le h.c_bounds.1

theorem norm_c : ‖r.c i‖ = 1 :=
  le_antisymm (by simpa using norm_mono h.c_pos.le h.c_bounds.2)
    (by simpa using norm_mono one_half_pos.le h.c_bounds.1)

theorem jac_lb (x) : r.c i ≤ r.jacLab i x := h.G_jac_lb _

theorem jac_pos (x) : 0 < r.jacLab i x := h.c_pos.trans_le (h.jac_lb x)

theorem jac_clear (hi : r.At i) {x} (hx : 1 ≤ r.level i x) :
    r.jacLab i x = r.c i :=
  h.G_jac ((hi.score_iff (by norm_num)).mp hx)

theorem expanding (d x) : 1 ≤ r.factor i d x := by
  cases d
  · exact h.B_lb'
  · exact le_rfl
  · exact (one_le_div h.c_pos).mpr (h.jac_lb x)

theorem shear_bound (x) : |r.shear i x| ≤ 1 / 100 := by
  rw [shear, abs_div, abs_of_pos h.B_pos, div_le_iff₀ h.B_pos, one_div,
    inv_mul_eq_div]
  exact h.G_skew _

theorem shrink_pos (x) : 0 < r.shrink i x :=
  div_pos (h.jac_pos _) (pow_pos h.B_pos _)

theorem shrink_drive (x) : r.shrink i x ^ 2 * r.B i ≤ 1 := by
  unfold shrink
  rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos (pow_pos h.B_pos _) _)]
  calc
    _ ≤ (r.B i) ^ 3 * r.B i :=
      mul_le_mul_of_nonneg_right (h.G_jac_ub _) h.B_pos.le
    _ = _ := by ring

theorem shrink_bound (x) : r.shrink i x ≤ 1 / 10 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  have a := (mul_le_mul_of_nonneg_left h.B_lb (sq_nonneg _)).trans (h.shrink_drive x)
  linarith only [a]

theorem jac_ub (x) : r.jacLab i x ≤ r.c i * r.B i ^ 2 :=
  (div_le_iff₀ (pow_pos h.B_pos _)).mp
    ((h.shrink_bound x).trans (le_trans (by norm_num) h.c_bounds.1))

theorem norm_jac (x) : ‖r.jacLab i x‖ = 1 :=
  le_antisymm
    (by simpa [norm_mul, h.norm_c, h.norm_B] using norm_mono (h.jac_pos x).le (h.jac_ub x))
    (h.norm_c ▸ norm_mono h.c_pos.le (h.jac_lb x))

theorem norm_factor (d x) : ‖r.factor i d x‖ = 1 := by
  cases d
  · exact h.norm_B
  · exact norm_one
  · rw [factor, norm_div, h.norm_c, h.norm_jac, div_one]

theorem d_tri (x y) : u (fderiv 𝓡 (r.G i) x y) = r.B i * u y :=
  derivative_projection (h.G_regular.regAt univ_mem).diff _ h.G_tri y

theorem jac_formula (x) :
    r.jacLab i x = r.B i * v (fderiv 𝓡 (r.G i) (foot x) ev) := by
  have a := wedge_fderiv (r.G i) (foot x) eu ev
  rw [wedge_eu_ev, mul_one, wedge_uv, h.d_tri, h.d_tri, u_eu, u_ev, mul_one,
    mul_zero, mul_zero, sub_zero] at a
  exact a.symm

omit h in
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.fderiv_cyl
    {g : Plane → Plane} (hg : Regular g) (x y) :
    fderiv 𝓡 (cyl g) x y =
    loc (fderiv 𝓡 g (foot x) (foot y)) (y 1) := by
  let L : Lab →L[𝓡] 𝓡 := ContinuousLinearMap.proj 1
  have e : cyl g = locL ∘ fun z => ((g ∘ foot) z, L z) :=
    funext fun _ => (locL_apply ..).symm
  rw [e, (locL.hasFDerivAt.comp x ((((hg.regAt univ_mem).diff.hasFDerivAt).comp x
    foot.hasFDerivAt).prodMk L.hasFDerivAt)).fderiv]
  exact locL_apply ..

theorem vertical (x) :
    vv (r.fwd i) x = (r.jacLab i x / r.B i) • asymptoticUnitVec 2 := by
  rw [vv, cv, fwd, fderiv_cyl h.G_regular, foot_ce2, h.jac_formula,
    mul_div_cancel_left₀ _ h.B_pos.ne']
  ext k
  fin_cases k <;> simp [h.d_tri, asymptoticUnitVec]

theorem vv_comp {f : Lab → 𝓡} (hf : Regular f) (x) :
    vv (fun y => f (r.fwd i y)) x =
      (r.jacLab i x / r.B i) * vv f (r.fwd i x) :=
  vv_after hf h.regular_fwd (h.vertical x)

theorem slope {b' : Lab → 𝓡} (x : Lab)
    (push : cv (leaf b) (r.fwd i) x = r.B i • leaf b' (r.fwd i x)) :
    b' (r.fwd i x) = r.shrink i x * b x + r.shear i x := by
  have a := congrFun push 2
  change fderiv 𝓡 (cyl _) x (leaf b x) 2 = r.B i * b' _ at a
  rw [fderiv_cyl h.G_regular, loc_2, leaf_eq, map_add, map_smul, foot_ce0, foot_ce2,
    map_add, map_smul, map_add, map_smul, smul_eq_mul] at a
  apply mul_left_cancel₀ h.B_pos.ne'
  rw [← a, shear, shrink, h.jac_formula]
  have := h.B_pos
  field_simp
  ring

theorem forward {b' : Lab → 𝓡} {K' : 𝓡} (step : K' = K * r.B i / r.c i)
    (d : Ray) (x)
    (push : cv (leaf b) (r.fwd i) x = r.B i • leaf b' (r.fwd i x)) :
    cv (d.field b K) (r.fwd i) x =
      r.factor i d x • d.field b' K' (r.fwd i x) := by
  cases d
  · exact push
  · rw [factor, one_smul, Ray.field, Ray.field, cv, fwd, fderiv_cyl h.G_regular,
      foot_ce1, map_zero, ← foot_ce1, loc_foot]
  · have e : fderiv 𝓡 (r.fwd i) x (asymptoticUnitVec 2) = _ := h.vertical x
    rw [factor, Ray.field, Ray.field, cv, map_smul, e, smul_smul, smul_smul, step]
    congr 1
    dsimp only
    rw [inv_div, ← mul_div_assoc _ (r.c i), div_mul_cancel₀ _ h.c_pos.ne']
    ring

private theorem jet_vertical {z : Plane} (hz : ‖z‖ ≤ 1) (x) :
    JetBound {d | ‖d‖ ≤ 1} (fun y => v (fderiv 𝓡 (r.G i) (foot y) z)) x 1 := by
  have a := (h.G_jet (foot x)).cjet_dirDerivWithin hz
  unfold dirDerivWithin at a
  simp only [fderivWithin_univ] at a
  refine ((a.comp_linear foot (fun d hd => (norm_foot_le d).trans hd)).clm v).mono ?_
  rw [mul_one]
  exact v.opNorm_le_bound zero_le_one (fun z => by simpa using norm_v_le z)

theorem jet_jac (x) :
    JetBound {d | ‖d‖ ≤ 1} (r.jacLab i) x 1 := by
  rw [funext h.jac_formula]
  simpa only [h.norm_B, one_mul] using
    (JetBound.const (r.B i)).mul (h.jet_vertical norm_ev.le x)

theorem jet_shrink (x) :
    JetBound {d | ‖d‖ ≤ 1} (r.shrink i) x 1 := by
  unfold shrink
  simp only [div_eq_mul_inv]
  refine ((h.jet_jac x).mul (JetBound.const _)).mono ?_
  rw [norm_inv, norm_pow, h.norm_B, one_pow, inv_one, one_mul]

theorem jet_shear (x) :
    JetBound {d | ‖d‖ ≤ 1} (r.shear i) x 1 := by
  unfold shear
  simpa [div_eq_mul_inv, h.norm_B] using
    (h.jet_vertical norm_eu.le x).mul (JetBound.const (r.B i)⁻¹)

theorem jet_factor (d x) :
    JetBound {v | ‖v‖ ≤ 1} (r.factor i d) x 1 := by
  cases d
  · exact (JetBound.const _).mono h.norm_B.le
  · exact (JetBound.const _).mono norm_one.le
  · rw [factor]
    simpa [div_eq_mul_inv, h.norm_c] using (h.jet_jac x).mul (JetBound.const (r.c i)⁻¹)

theorem coMap_fwd {b' : Lab → 𝓡} {K' : 𝓡} (step : K' = K * r.B i / r.c i)
    (hb : Frame b K)
    (push : ∀ x, cv (leaf b) (r.fwd i) x = r.B i • leaf b' (r.fwd i x))
    (x) : CoMap (alf b K) (alf b' K') (r.fwd i) x := by
  refine ⟨h.regular_fwd.regAt univ_mem, fun w hw => ?_⟩
  obtain ⟨d, rfl⟩ := alf_cases hw
  have eq : cv (d.field b K) (r.fwd i) = _ := funext (fun y => h.forward step d y (push y))
  rw [eq]
  exact CoSpan.smul (b := d.field b' K' ∘ r.fwd i)
    (co_of_cjet hb (h.jet_factor d x)) (.of_mem ⟨_, d.mem, rfl⟩)

end Leg

theorem Good.rate_step (hr : r.Good) (P) (hi : i ∈ r.steps) :
    r.rate P (i + 1) = r.rate P i * r.B i / r.c i := by
  have n := hr.node (src hi)
  unfold rate B c
  rw [div_div_eq_mul_div]
  field_simp [n.q_ne, n.lam_pos.ne']

end Route

open Route (src dst)

theorem Tube.Good.con_fwd {r : Route} {P i} {t : Tube r P} (ht : t.Good)
    (hi : i ∈ r.steps) {f A} (hf : t.Layer (i + 1) f A) :
    t.Layer i (fun x => f (r.fwd i x)) A := by
  have leg := ht.route.step hi
  refine ⟨hf.reg.after leg.regular_fwd, ?_, fun x => (hf.co _).comp (leg.coMap_fwd
    (ht.route.rate_step P hi) (ht.frame (src hi)) (ht.push hi) x)⟩
  rw [← ht.pull_succ hi]
  exact fun _ _ h => hf.per.sub (ht.periodic (dst hi) (src hi) _ h)

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
