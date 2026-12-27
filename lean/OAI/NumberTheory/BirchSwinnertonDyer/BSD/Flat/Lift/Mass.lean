module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Midpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.Barycenter

/-!
# Jensen on finite distributions of parties

Every modular price test extends to label distributions in such a
way that taking barycenters (adding masses from original labels) has
the expected price bound by any coupling. Distance to any original
label is controlled; also we have a variance bound.

This is CAT barycenter theory in the completion supplied upstream.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open CAT

abbrev Pool (P : Type) := (P → ℝ) →ₗ[ℝ] ℝ

variable {I P Q U K : Type}

def particle (x : P) : Pool P := LinearMap.proj x

@[simp] lemma particle_apply (x : P) (f : P → ℝ) : particle x f = f x := rfl

def channel (f : P → Q) : Pool P →ₗ[ℝ] Pool Q :=
  (LinearMap.funLeft ℝ ℝ f).dualMap

lemma channel_apply (f : P → Q) (μ : Pool P) (g : Q → ℝ) :
    channel f μ g = μ (g ∘ f) := rfl

lemma channel_particle (f : P → Q) (x : P) :
    channel f (particle x) = particle (f x) := rfl

lemma channel_channel (g : P → Q) (f : I → P) (μ : Pool I) :
    channel g (channel f μ) = channel (g ∘ f) μ := rfl

def marginal (μ : Pool (U → P)) (u : U) := channel (fun x ↦ x u) μ

def shared (U : Type) (μ : Pool P) := channel (fun x (_ : U) ↦ x) μ

lemma marginal_shared (μ : Pool P) (u : U) :
    marginal (shared U μ) u = μ := rfl

lemma marginal_add (μ ν : Pool (U → P)) (u : U) :
    marginal (μ+ν) u = marginal μ u + marginal ν u := rfl

structure Mass (μ : Pool P) (w : ℝ) : Prop where
  mono : Monotone μ
  unit : μ 1 = w

variable {μ ν : Pool P} {w r a : ℝ}

lemma Mass.const (h : Mass μ w) (c : ℝ) : μ (fun _ ↦ c) = w * c := by
  rw [show (fun _ : P ↦ c) = c • 1 from funext fun _ ↦ by simp]
  rw [map_smul,h.unit,smul_eq_mul,mul_comm]

lemma Mass.nonneg (h : Mass μ w) : 0 ≤ w := by
  rw [← h.unit, ← map_zero μ]
  exact h.mono zero_le_one

lemma particle_mass (x : P) : Mass (particle x) 1 :=
  ⟨fun _ _ h ↦ h x, rfl⟩

lemma Mass.add (h : Mass μ w) (g : Mass ν r) : Mass (μ+ν) (w+r) :=
  ⟨fun _ _ l ↦ add_le_add (h.mono l) (g.mono l), congrArg₂ _ h.unit g.unit⟩

lemma Mass.smul (h : Mass μ w) (e : 0 ≤ a) : Mass (a • μ) (a*w) :=
  ⟨fun _ _ l ↦ mul_le_mul_of_nonneg_left (h.mono l) e, congrArg (a * ·) h.unit⟩

lemma Mass.sum [Fintype I] {μ : I → Pool P} {w : I → ℝ} (h : ∀ i, Mass (μ i) (w i)) :
    Mass (∑ i, μ i) (∑ i, w i) := by
  constructor
  · intro _ _ l
    rw [LinearMap.sum_apply,LinearMap.sum_apply]
    exact Finset.sum_le_sum fun i _ ↦ (h i).mono l
  · rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (h i).unit

lemma Mass.channel (h : Mass μ w) (f : P → Q) : Mass (Lift.channel f μ) w :=
  ⟨fun _ _ l ↦ h.mono (fun _ ↦ l _),h.unit⟩

lemma Mass.shared (h : Mass μ w) (U : Type) : Mass (Lift.shared U μ) w := h.channel _

lemma Mass.marginal {μ : Pool (U → P)} (h : Mass μ w) (u : U) :
    Mass (Lift.marginal μ u) w := h.channel _

def Mass.weight [Finite P] (h : Mass μ w) (p : 0 < w) : Weight P where
  avg f := μ f / w
  avg_const a := by rw [h.const,mul_div_cancel_left₀ _ p.ne']
  avg_mono l := div_le_div_of_nonneg_right (h.mono l) p.le
  avg_add f g := by change μ (f+g) / _ = _; rw [map_add,add_div]
  avg_const_mul a f := by
    change μ (a • f) / w = _
    rw [map_smul,smul_eq_mul,mul_div_assoc]
  continuous_avg := μ.continuous_of_finiteDimensional.div_const w

variable [Field K]

def job (F : TF P K) (t : Ten U K) (x : U → P) := F.real (t.push x)

lemma job_pull (F : TF P K) (t : Ten U K) (x : U → Q) (f : Q → P) :
    job (F.pull f) t x = job F t (f ∘ x) := by
  rw [job,TF.pull_real,Ten.push_push]; rfl

structure Augments (F : TF P K) (B : TF (Pool P) K) : Prop where
  mod : B.Modular
  extends' : B.pull particle = F
  cost {U : Type} [Finite U] (t : Ten U K) {μ : Pool (U → P)} {w} :
    Mass μ w → 0 < w → w * job B t (marginal μ) ≤ μ (job F t)
  dist {I : Type} [Finite I] {μ : Pool I} {w} :
    Mass μ w → 0 < w → ∀ x y : I → P,
    w * B.dist (channel x μ) (channel y μ) ≤ μ (fun i ↦ F.dist (x i) (y i))
  point {μ : Pool P} {w} :
    Mass μ w → 0 < w → ∀ x, w * B.dist (particle x) μ ≤ μ (F.dist x)
  variance {μ : Pool P} {w} :
    Mass μ w → 0 < w → ∀ x,
    μ (fun y ↦ B.dist (particle y) μ ^ 2) + w * B.dist μ (particle x) ^ 2 ≤
      μ (fun y ↦ F.dist y x ^ 2)

lemma augment [Finite P] [Nonempty P] [NumberField K] {F : TF P K} (m : F.Modular) :
    ∃ B, Augments F B := by
  classical
  obtain ⟨X,_,_,_,G,f,g,e,rfl⟩ := ClassTF.Midpoint.extend (modular_midpoint K) m
  change G.Modular at g
  let b (μ : Pool P) :=
    if h : Mass μ (μ 1) ∧ 0 < μ 1 then (h.1.weight h.2).bar f else f Classical.ofNonempty
  have spec {μ w} (h : Mass μ w) (p : 0 < w) : b μ = (h.weight p).bar f := by
    obtain rfl := h.unit
    unfold b; rw [_root_.dite_eq_left ⟨h,p⟩]
  have bp (x) : b (particle x) = f x := by
    rw [spec (particle_mass x) zero_lt_one,
      show (particle_mass x).weight zero_lt_one = Weight.single x from
        Weight.ext (fun _ ↦ div_one _), Weight.bar_single]
  have bc {I : Type} [Finite I] {μ w} (h : Mass μ w) (p : 0 < w) (x : I → P) :
      b (channel x μ) = (h.weight p).bar (f ∘ x) := by
    rw [spec (h.channel x) p]
    exact Weight.bar_eq_of_moment _ (fun _ ↦ rfl)
  refine ⟨_,g.pull b,?_,?_,?_,?_,?_⟩
  · simp [bp]
  · intro U _ t μ w h p
    rw [job_pull,job, show b ∘ marginal μ =
        (fun u ↦ (h.weight p).bar (fun i ↦ f (i u))) from
        funext fun u ↦ bc h p (· u), ← le_div_iff₀' p]
    rw [show job (G.pull f) t = (fun i ↦ job G t (f ∘ i)) from
      funext fun i ↦ job_pull ..]
    exact (h.weight p).jensen_pi (fun i ↦ f ∘ i) (e.continuous_push t)
      (fun _ hr x y ↦ e.mix_le t x y hr)
  · intro I _ μ w h p x y
    rw [TF.pull_dist, bc h p, bc h p, e, ← le_div_iff₀' p]
    simp only [TF.pull_dist,e _ _]
    exact (h.weight p).dist_bar_le _ _
  · intro μ w h p x
    rw [TF.pull_dist,bp,spec h p,e, ← le_div_iff₀' p]
    rw [show (G.pull f).dist x = dist (f x) ∘ f from
      funext fun y ↦ by rw [TF.pull_dist,e]; rfl]
    conv_lhs => rw [← (h.weight p).bar_const (f x)]
    exact (h.weight p).dist_bar_le _ _
  · intro μ w h p x
    simp only [TF.pull_dist,bp,spec h p,e _ _]
    rw [← div_le_div_iff_of_pos_right p, add_div, mul_div_cancel_left₀ _ p.ne']
    exact (h.weight p).variance f _

lemma Augments.base {F : TF P K} {B} (e : Augments F B) : F.Modular := by
  rw [← e.extends']
  exact e.mod.pull _

variable {F : TF P K} {B : TF (Pool P) K}

lemma Augments.dist_original (e : Augments F B) (x y : P) :
    B.dist (particle x) (particle y) = F.dist x y := by
  rw [← TF.pull_dist,e.extends']

/-- Cost limit survives padding by a common pool (also changing total mass). -/
lemma Augments.cost_shift [Finite U] (e : Augments F B) (t : Ten U K)
    {x : Pool (U → P)} (h : Mass x w) (g : Mass μ r) (p : 0 < w+r) :
    (w+r) * job B t (fun u ↦ marginal x u + μ) ≤ x (job F t) := by
  have := e.cost t (h.add (g.shared U)) p
  rw [LinearMap.add_apply, shared,channel_apply,
    show job F t ∘ (fun (q : P) (_ : U) ↦ q) = 0 from
      funext fun q ↦ price_const e.base.triv t q, map_zero, add_zero] at this
  exact this

lemma Augments.dist_shift [Finite I] [Finite P] (e : Augments F B)
    {x : Pool I} (h : Mass x w) (g : Mass μ r) (p : 0 < w+r)
    (a b : I → P) :
    (w+r) * B.dist (channel a x + μ) (channel b x + μ) ≤
      x (fun i ↦ F.dist (a i) (b i)) := by
  have := e.dist ((h.channel Sum.inl).add (g.channel Sum.inr)) p
    (Sum.elim a id) (Sum.elim b id)
  refine this.trans ?_
  change x _ + μ (fun j ↦ F.dist j j) ≤ _
  rw [show (fun j ↦ F.dist j j) = 0 from funext fun j ↦ F.dist_self j,map_zero, add_zero]
  exact le_rfl

def toll (t : Ten U K) := ∑ u ∈ t.support, t.rate u

omit [Field K] in
lemma toll_nonneg (t : Ten U K) : 0 ≤ toll t :=
  Finset.sum_nonneg (fun _ _ ↦ t.rate_nonneg _)

lemma job_ball (h : F.Triv) (t : Ten U K) (p : P) {x : U → P}
    (e : ∀ u, F.dist p (x u) ≤ r) :
    job F t x ≤ r * toll t := by
  refine (F.real_push_le t t.on_support (fun _ ↦ p) x).trans ?_
  rw [price_const h,zero_add,toll,Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _ ↦
    mul_le_mul_of_nonneg_right (e u) (t.rate_nonneg _))

/-- Lower and upper potentials for distance from o, using a distant pair o,p. -/
def ceiling (F : TF P K) (o : P) := F.dist o

def floorPot (F : TF P K) (o p : P) := (fun _ ↦ F.dist o p) - F.dist p

def gapPot (F : TF P K) (o p : P) := ceiling F o - floorPot F o p

lemma Augments.floor (e : Augments F B) (h : Mass μ w) (p : 0 < w) (x y : P) :
    μ (floorPot F x y) ≤ w * B.dist (particle x) μ := by
  rw [floorPot,map_sub,h.const, ← e.dist_original]
  have t := mul_le_mul_of_nonneg_left
    (B.dist_triangle (particle x) μ (particle y)) p.le
  rw [B.dist_comm μ] at t
  linarith only [t,e.point h p y]

/-! ### Finite uniform couplings and weighted pools -/

def drops [Fintype I] (x : I → P) : Pool P := ∑ i, particle (x i)

lemma drops_mass [Fintype I] (x : I → P) : Mass (drops x) (Fintype.card I) := by
  simpa [drops] using Mass.sum (fun i ↦ particle_mass (x i))

lemma drops_apply [Fintype I] (x : I → P) (f : P → ℝ) :
    drops x f = ∑ i, f (x i) := LinearMap.sum_apply ..

def beads [Fintype I] (a : I → ℝ) (x : I → P) : Pool P :=
  ∑ i, a i • particle (x i)

lemma singleton_mass (x : P) (p : 0 ≤ r) : Mass (r • particle x) r := by
  simpa using (particle_mass x).smul p

lemma beads_mass [Fintype I] {a : I → ℝ} (h : ∀ i, 0 ≤ a i) (x : I → P) :
    Mass (beads a x) (∑ i, a i) :=
  Mass.sum (fun i ↦ singleton_mass _ (h i))

lemma beads_apply [Fintype I] (a : I → ℝ) (x : I → P) (f : P → ℝ) :
    beads a x f = ∑ i, a i * f (x i) := LinearMap.sum_apply ..

lemma channel_beads [Fintype I] (a : I → ℝ) (x : I → P) (f : P → Q) :
    channel f (beads a x) = beads a (f ∘ x) :=
  LinearMap.ext fun _ ↦ by rw [channel_apply,beads_apply,beads_apply]; rfl

lemma channel_const (h : Mass μ w) (x : Q) :
    channel (fun _ ↦ x) μ = w • particle x :=
  LinearMap.ext (fun _ ↦ h.const _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
