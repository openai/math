module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilYarn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Picard iteration in the pencil palette

Reflecting proof (ADS gend). Our ODE for the launching pencil will be
set in a constrained subset of the strand space of `Yarn`. Contraction
in price, and angular inversion by another contraction, will avoid
working with a nonlinear PDE directly.

Here we do the general calculus for such iterations: price dynamics,
angular motion conditions, Euler integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc Wave Wave.Pr Screen Screen.Pulse
open scoped Matrix FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Common hypotheses for this part of the pencil construction.

set_option linter.unusedSectionVars false
variable [DressBasic] [spoken : Spoke] [GlyphTheory] [Channel.Theory]
  [ArcTheory] [KmanTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [AxK.Theory]
include spoken

set_option genSizeOf false
set_option genInjectivity false

/-- The data not differentiated in radial and angular evolution. -/
structure Page where
  z : Dial
  q : K
  θ : Phase
  vol : Vol z
  price : Price 0 q

/-- Evaluate at page parameters. -/
scoped notation:max f:arg "⌜" p "⌝" => f (Page.z p) (Page.q p) (Page.θ p)

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f g : Sheet A}

def Pays (r : ℝ) (f : Sheet A) : Prop :=
  ∀ p : Page, ∀ x ∈ path, ∀ n, Price r (f⌜p⌝ x n)

def Match (r : ℝ) (f g : Sheet A) : Prop :=
  ∀ p : Page, ∀ x ∈ path, ∀ n, Price r (f⌜p⌝ x n - g⌜p⌝ x n)

variable {r : ℝ} {σ : Bool}

lemma Match.of_price (h : Price r (f-g)) : Match r f g :=
  fun _ _ _ _ => h _ _ _ _ _

lemma Pays.due (h : Pays r f) : DueAll r f :=
  fun z hz q hq θ => h ⟨z, q, θ, hz, hq⟩

/-- Closure under arbitrary approximation. -/
def Stable (S : Sheet A → Prop) : Prop :=
  ∀ {f}, (∀ r, ∃ g, S g ∧ Match r f g) → S f

lemma Stable.strand : Stable (A := A) (Strand σ) := by
  intro f h
  refine Strand.limit fun r => ?_
  obtain ⟨_, hg, hd⟩ := h r
  exact ⟨_, hg, Pays.due hd⟩

lemma Stable.pays : Stable (A := A) (Pays r) := by
  intro f h p x hx n
  obtain ⟨_, hg, hd⟩ := h r
  simpa only [sub_add_cancel] using (hd p x hx n).add (hg p x hx n)

/-! ## Price iteration -/

/-- Self-contained contraction step conditions for an iteration in
the palette. -/
structure Picard (S : Sheet A → Prop) (J : Sheet A → Sheet A) : Prop where
  zero : S 0
  stable : Stable S
  price {f : Sheet A} : S f → Pays 0 f
  step {f : Sheet A} : S f → S (J f)
  gain {f g : Sheet A} {r : ℝ} : S f → S g → Match r f g → Match (r+1) (J f) (J g)

open Classical in
def restrictPath (f : Sheet A) : Sheet A :=
  fun z q θ x n => if Vol z ∧ Price 0 q ∧ x ∈ path then f z q θ x n else 0

lemma restrict_eq (f : Sheet A) (p : Page) {x} (hx : x ∈ path) (n) :
    (restrictPath f)⌜p⌝ x n = f⌜p⌝ x n :=
  ite_eq_left ⟨p.vol, p.price, hx⟩

def solveSheet (S : Sheet A → Prop) (J : Sheet A → Sheet A) : Sheet A :=
  fixedZ (fun f => restrictPath (J f)) ({f | S f} ∩ {f | Price 0 f})

variable {S : Sheet A → Prop} {J : Sheet A → Sheet A}

-- For instances on sheets (many curried parameters).

set_option synthInstance.maxSize 2048
lemma Picard.basin (h : Picard S J) :
    BasinZ (fun f => restrictPath (J f)) ({f | S f} ∩ {f | Price 0 f}) where
  nonempty := ⟨0, h.zero, show Price 0 (0 : Sheet A) from .zero⟩
  complete := by
    refine CompleteZ.inter (.of_closed ?_) (.price _)
    intro s f hs hc
    refine h.stable fun r => ?_
    obtain ⟨_, hd⟩ := (hc r).exists
    exact ⟨_, hs _, .of_price hd.sub_symm⟩
  finite _ hf _ hg := ⟨_, Price.sub hf.2 hg.2⟩
  mapsTo f hf := by
    refine ⟨h.stable (fun _ => ⟨_, h.step hf.1, fun p x hx n => ?_⟩), ?_⟩
    · beta_reduce; rw [restrict_eq _ _ hx, sub_self]; exact .zero
    · intro z q θ x n
      beta_reduce; rw [restrictPath]; split
      · next hx => exact h.price (h.step hf.1) ⟨z, q, θ, hx.1, hx.2.1⟩ x hx.2.2 n
      · exact .zero
  contraction := by
    refine ⟨1, zero_lt_one, ?_⟩
    intro f hf g hg r he z q θ x n
    change Price _ (restrictPath (J f) z q θ x n - restrictPath (J g) z q θ x n)
    unfold restrictPath
    split
    · next hx =>
        exact h.gain hf.1 hg.1 (.of_price he)
          ⟨z, q, θ, hx.1, hx.2.1⟩ x hx.2.2 n
    · rw [sub_self]; exact .zero

lemma Picard.solves (h : Picard S J) : S (solveSheet S J) := h.basin.spec.1.1

lemma Picard.eqn (h : Picard S J) (p : Page) {x} (hx : x ∈ path) (n) :
    (solveSheet S J)⌜p⌝ x n = (J (solveSheet S J))⌜p⌝ x n :=
  (congrArg (fun f => f⌜p⌝ x n) h.basin.spec.2.symm).trans (restrict_eq _ p hx n)

end

/-! ## Following the Euler derivative -/

variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {a b : K} {r : ℝ}

structure Run (f v : K → A) : Prop where
  lifts : LiftsOn f path
  has {x : K} (hx : x ∈ path) : HasDifZ f x x.sin (v x)

/-- A run starting at zero at the wall. -/
structure Start (f v : K → A) : Prop extends Run f v where
  wall : f wallAngle = 0

namespace Run

variable {f g v t : K → A}

lemma sub (hf : Run f v) (hg : Run g t) :
    Run (fun x => f x - g x) (fun x => v x - t x) :=
  ⟨hf.lifts.sub hg.lifts, fun hx => (hf.has hx).sub (hg.has hx)⟩

lemma linear {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    (hf : Run f v) (L : A →ₗ[K] B) : Run (fun x => L (f x)) (fun x => L (v x)) :=
  ⟨hf.lifts.linear L, fun hx => (hf.has hx).linear L⟩

lemma log : Run K.log (fun x => x.sin / x) where
  lifts := LiftsOn.id.log fun _ hx => (clean hx).pos.ne'
  has hx := hasDifZ_log (clean hx).pos.ne' _

lemma mean {f v : K → K} (hf : Run f v) (ha : a ∈ path) (hb : b ∈ path) :
    ∃ x ∈ Set.uIcc a b, f b - f a = (v x / x.sin) * (b-a) := by
  have m {a b} (ha : a ∈ path) (hb : b ∈ path) (h : a < b) :
      ∃ x ∈ Set.uIcc a b, f b - f a = (v x / x.sin) * (b-a) := by
    have sub := (lane_ord w₀).out ha hb
    have d (x) (hx : x ∈ Set.Ioo a b) : HasDifZ f x 1 (v x / x.sin) := by
      have j := sub (Set.Ioo_subset_Icc_self hx)
      have k := (hf.has j).dir_smul x.sin⁻¹
      rwa [smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (sin_ne j), mul_comm,
        ← div_eq_mul_inv] at k
    obtain ⟨x, hx, e⟩ := mean_valueZ (f' := fun x => v x / x.sin) h (hf.lifts.mono sub) d
    rw [Set.uIcc_of_le h.le]
    exact ⟨x, Set.Ioo_subset_Icc_self hx, e⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact m ha hb h
  · exact ⟨_, Set.left_mem_uIcc, by rw [sub_self, sub_self, mul_zero]⟩
  · obtain ⟨x, hx, e⟩ := m hb ha h
    rw [Set.uIcc_comm]
    exact ⟨x, hx, by rw [← neg_sub (f a), e, ← mul_neg, neg_sub]⟩

lemma scale {f v : K → K} (hf : Run f v) (c : K) : Run (fun x => c * f x) (fun x => c * v x) :=
  hf.linear (c • LinearMap.id)

lemma price_real {f v : K → K} (hf : Run f v) (ha : a ∈ path) (hb : b ∈ path)
    (h : ∀ x ∈ Set.uIcc a b, Price r (v x)) : Price r (f b - f a) := by
  -- Cauchy mean value theorem with log as comparator.
  obtain rfl | hab := eq_or_ne b a
  · rw [sub_self]; exact .zero
  obtain ⟨x, hx, e⟩ :=
    ((hf.scale (b.log-a.log)).sub (log.scale (f b - f a))).mean ha hb
  rw [show _ - _ = (0 : K) from ?_] at e
  · have hx' := (lane_ord w₀).uIcc_subset ha hb hx
    rw [eq_comm, mul_eq_zero, or_iff_left (sub_ne_zero.mpr hab), div_eq_zero_iff,
      or_iff_left (sin_ne hx'), sub_eq_zero] at e
    zprice [e, Price.log a, Price.log b, h x hx, sector_val_sin (clean hx').sector, (clean hx').pos]
  · ring

lemma price (hf : Run f v) (ha : a ∈ path) (hb : b ∈ path)
    (h : ∀ x ∈ Set.uIcc a b, Price r (v x)) : Price r (f b - f a) := by
  refine Cart.price_iff.mpr fun i => ?_
  rw [map_sub]
  exact (hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)).price_real ha hb
    (fun x hx => Cart.price_iff.mp (h x hx) i)

lemma radial_real {f v : K → K} (hf : Run f v) (ha : a ∈ path) (hb : b ∈ path)
    (h : ∀ x ∈ Set.uIcc a b, Price 0 (v x)) (hd : b ∈ relBall w a) :
    High w (f b - f a) := by
  obtain ⟨x, hx, e⟩ := hf.mean ha hb
  have c := clean ((lane_ord w₀).uIcc_subset ha hb hx)
  have val : valZ x ≤ valZ a := by
    rcases min_le_iff.mp hx.1 with ha' | hb'
    · zprice +sign [(clean ha).pos, ha']
    · zprice +sign [(clean ha).pos, (clean hb).pos, hb', mem_relBall.mp hd, w₀]
  rw [e]
  zprice [val, (clean ha).pos, mem_relBall.mp hd, h x hx, sector_val_sin c.sector]

lemma radial (hf : Run f v) (ha : a ∈ path) (hb : b ∈ path)
    (h : ∀ x ∈ path, Price 0 (v x)) (hd : b ∈ relBall w a) :
    High w (f b - f a) := by
  refine Cart.high_iff.mpr fun i => ?_
  rw [map_sub]
  exact (hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)).radial_real ha hb
    (fun x hx => Cart.price_iff.mp (h x ((lane_ord w₀).uIcc_subset ha hb hx)) i) hd

end Run

namespace Start

variable {f g v t : K → A}

lemma sub (hf : Start f v) (hg : Start g t) :
    Start (fun x => f x - g x) (fun x => v x - t x) :=
  ⟨hf.toRun.sub hg.toRun, by rw [hf.wall, hg.wall, sub_self]⟩

lemma linear {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    (hf : Start f v) (L : A →ₗ[K] B) : Start (fun x => L (f x)) (fun x => L (v x)) :=
  ⟨hf.toRun.linear L, by rw [hf.wall, map_zero]⟩

lemma price_on (hf : Start f v) (ha : a ∈ path)
    (h : ∀ x ∈ Set.uIcc wallAngle a, Price r (v x)) : Price r (f a) := by
  have k := hf.toRun.price (lane_wall w₀) ha h
  rwa [hf.wall, sub_zero] at k

lemma price (hf : Start f v) (ha : a ∈ path)
    (h : ∀ x ∈ path, Price r (v x)) : Price r (f a) :=
  hf.price_on ha (fun x hx => h x ((lane_ord w₀).uIcc_subset (lane_wall w₀) ha hx))

end Start

def evolve (f : Sheet A) : Sheet A := fun z => (f z).primSin

/-- Evolution from zero wall data. -/
def Follows (f v : Sheet A) : Prop :=
  ∀ p : Page, ∀ n, Start (fun x => f⌜p⌝ x n) (fun x => v⌜p⌝ x n)

variable {σ : Bool} {f g v t : Sheet A}

lemma integral_self (u : K → A) (x : K) : (∫ᶻ y in x..x, u y) = 0 := by
  have h : Set.EqOn u (fun _ => u x) (boxZ x x).set := by
    rw [boxZ_set_k, Set.uIcc_self]
    exact fun _ hy => congrArg u hy
  rw [integralZ_congr h, integralZ_const, boxZ_mass_k, sub_self, zero_smul]

include A₀

lemma evolve_follows (hf : Strand σ f) : Follows (evolve f) f := by
  intro p n
  exact {
    lifts := (hf.primSin.top p.vol).lifts_radial _ p.price _ n
    has := by
      intro x hx
      simpa only [smul_eq_mul, mul_one, smul_inv_smul₀ (sin_ne hx)] using!
        (hf.primSin_deriv p.vol p.price p.θ hx n).dir_smul x.sin
    wall := integral_self (fun x => (x.sin)⁻¹ • f⌜p⌝ x n) _
  }

/-- Improvement in price of differences between nearby directions. -/
def Glide (d : ℝ) (f : Sheet A) : Prop :=
  ∀ p : Page, ∀ x ∈ path, ∀ {n n' : KS2} {r : ℝ}, 0 < r → Price r (n'.val - n.val) →
    Price (r + d) (f⌜p⌝ x n' - f⌜p⌝ x n)

/-- Radial variation at through width. -/
def Flex (f : Sheet A) : Prop :=
  ∀ p : Page, ∀ x ∈ near w, ∀ y ∈ relBall w x, ∀ n, High w (f⌜p⌝ y n - f⌜p⌝ x n)

namespace Follows

lemma linear {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    (hf : Follows f v) (L : A →ₗ[K] B) :
    Follows (fun z q θ x n => L (f z q θ x n)) (fun z q θ x n => L (v z q θ x n)) :=
  fun p n => (hf p n).linear L

lemma pays (hf : Follows f v) (h : Pays r v) : Pays r f :=
  fun p _ hx n => (hf p n).price hx fun y hy => h p y hy n

lemma respects (hf : Follows f v) (hg : Follows g t) (h : Match r v t) : Match r f g :=
  fun p _ hx n => ((hf p n).sub (hg p n)).price hx fun y hy => h p y hy n

lemma glide (hf : Follows f v) (h : Glide r v) : Glide r f :=
  fun p _ hx _ _ _ hr hd => ((hf p _).sub (hf p _)).price hx fun y hy => h p y hy hr hd

lemma flex (hf : Follows f v) (h : Pays 0 v) : Flex f :=
  fun p _ hx _ hd n => (hf p n).radial (near_lane w₀ hx)
    (near_lane w₀ (near_stay w₀ hx hd)) (fun y hy => h p y hy n) hd

end Follows

omit A₀

lemma Stable.glide : Stable (A := A) (Glide r) := by
  intro f h p x hx n n' s hs hd
  obtain ⟨_, hg, he⟩ := h (s+r)
  exact (he p x hx n').sub_trans ((hg p x hx hs hd).sub_trans (he p x hx n).sub_symm)

lemma Stable.flex : Stable (A := A) Flex := by
  intro f h p x hx y hy n
  obtain ⟨_, hg, he⟩ := h (w+1)
  have j : w < w+1 := lt_add_one _
  exact ((he p y (near_lane w₀ (near_stay w₀ hx hy)) n).high j).sub_trans
    ((hg p x hx y hy n).sub_trans ((he p x (near_lane w₀ hx) n).sub_symm.high j))

/-! ## Conditions for angular motion -/

/-- Horizontally quiet on the outer region (every applicable
tier). -/
def Still (f : Sheet (KV 3)) : Prop :=
  ∀ p : Page, ∀ {b}, DialTier b p.z → ∀ x ∈ far (Shade.plan b), ∀ n,
    Price (s 405) (f⌜p⌝ x n)

abbrev rotation := yawMap Lens.tri

/-- Nearly equivariant, including ambiguity across pages. -/
def Yaw (f : Sheet (KV 3)) : Prop :=
  ∀ p j : Page, ∀ x ∈ path, ∀ φ, ∀ {n n' : KS2},
    Price (s 405) (n'.val - rotation φ *ᵥ n.val) →
    Price (s 405) (f⌜j⌝ x n' - rotation φ *ᵥ f⌜p⌝ x n)

structure Rise (f : Sheet (KV 3)) : Prop where
  pays : Pays 4000 f
  glide : Glide 4000 f
  still : Still f
  yaw : Yaw f

/-- Conditions for an angular displacement. -/
structure Sway (f : Sheet (KV 3)) : Prop extends Rise f where
  flex : Flex f

lemma Stable.still : Stable Still := by
  intro f h p b hb x hx n
  obtain ⟨_, hg, he⟩ := h (s 405)
  simpa only [sub_add_cancel] using (he p x ((ok p.vol hb).far_sub hx) n).add (hg p hb x hx n)

lemma rotation_ortho (φ) : Ortho (rotation φ) :=
  (show Ortho Lens.tri from Spoke.tri).yaw_ortho _

lemma Stable.yaw : Stable Yaw := by
  intro f h p j x hx φ n n' hd
  obtain ⟨_, hg, he⟩ := h (s 405)
  refine (he j x hx n').sub_trans ((hg p j x hx φ hd).sub_trans ?_)
  rw [← Matrix.mulVec_sub]
  zprice [(he p x hx n).sub_symm, (rotation_ortho φ).price]

lemma Stable.of_imp {S T : Sheet A → Prop} (ht : Stable T)
    (i : ∀ {f}, S f → T f) (h : ∀ b, ∃ g, S g ∧ Match b f g) : T f :=
  ht fun b => let ⟨_, hg, d⟩ := h b; ⟨_, i hg, d⟩

lemma Stable.sway : Stable Sway := by
  intro f h
  exact {
    pays := Stable.pays.of_imp (fun x => x.pays) h
    glide := Stable.glide.of_imp (fun x => x.glide) h
    still := Stable.still.of_imp (fun x => x.still) h
    yaw := Stable.yaw.of_imp (fun x => x.yaw) h
    flex := Stable.flex.of_imp (fun x => x.flex) h
  }

lemma Follows.sway {f v : Sheet (KV 3)} (hf : Follows f v) (h : Rise v) :
    Sway f where
  pays := hf.pays h.pays
  glide := hf.glide h.glide
  still p _ hp x hx n := (hf p n).price_on ((ok p.vol hp).far_sub hx)
    fun y hy => h.still p hp y (far_ord.uIcc_subset far_wall hx hy) n
  yaw p j x hx φ n n' hd :=
    ((hf j n').sub ((hf p n).linear (rotation φ).mulVecLin)).price hx
      fun y hy => h.yaw p j y hy φ hd
  flex := hf.flex fun _ _ hx _ => (h.pays _ _ hx _).mono (by norm_num)

lemma Pays.zero : Pays (A := A) r (fun _ _ _ _ _ => 0) :=
  fun _ _ _ _ => .zero

lemma Glide.zero : Glide (A := A) r (fun _ _ _ _ _ => 0) :=
  fun _ _ _ _ _ _ _ _ => .sub .zero .zero

lemma Sway.zero : Sway (fun _ _ _ _ _ => 0) where
  pays := .zero
  glide := .zero
  still _ _ _ _ _ _ := .zero
  yaw _ _ _ _ _ _ _ _ := by rw [Matrix.mulVec_zero]; exact .sub .zero .zero
  flex _ _ _ _ _ _ := .sub .zero .zero

lemma Sway.shift {u : Sheet (KV 3)} (hu : Sway u) {v : KV 3} (hv : Price (s 405) v) :
    Sway (fun z q θ x n => u z q θ x n + v) where
  pays p _ hx n := (hu.pays p _ hx n).add (hv.mono (by price []))
  glide p _ hx _ _ _ hr hd := by rw [add_sub_add_right_eq_sub]; exact hu.glide p _ hx hr hd
  flex p _ hx _ hy n := by rw [add_sub_add_right_eq_sub]; exact hu.flex p _ hx _ hy n
  still p _ hp _ hx n := (hu.still p hp _ hx n).add hv
  yaw p j _ hx φ _ _ hd := by
    rw [Matrix.mulVec_add, add_sub_add_comm]
    exact (hu.yaw p j _ hx φ hd).add (hv.sub (by zprice [hv, (rotation_ortho φ).price]))

/-! ## Angular movement -/

def deviated (u : Sheet (KV 3)) : Sheet (KV 3) :=
  fun z q θ x n => n.val + u z q θ x n

def aim (u : Sheet (KV 3)) : Sheet KS2 :=
  fun z q θ x n => KSph.toSph (deviated u z q θ x n)

def length (u : Sheet (KV 3)) : Sheet K :=
  fun z q θ x n => krad (deviated u z q θ x n)

lemma resolve (u : Sheet (KV 3)) (p : Page) (x n) :
    (length u)⌜p⌝ x n • ((aim u)⌜p⌝ x n).val = (deviated u)⌜p⌝ x n :=
  KSph.krad_smul_toSph _

lemma dir_price {x y : KV 3} (hx : ExactPrice 0 x) (h : Price r (y-x)) :
    Price r ((KSph.toSph y).val - (KSph.toSph x).val) :=
  dir_price_sub hx ((zero_add r).symm ▸ h)

lemma yaw_dir {x y : KV 3} (hx : ExactPrice 0 x) {φ}
    (h : Price r (y - rotation φ *ᵥ x)) :
    Price r (krad y - krad x) ∧
      Price r ((KSph.toSph y).val - rotation φ *ᵥ (KSph.toSph x).val) := by
  have k : krad (rotation φ *ᵥ x) = krad x := by rw [krad_def, krad_def, (rotation_ortho φ).dot]
  refine ⟨k ▸ h.krad_sub, ?_⟩
  have hr := exactPrice_krad_iff.mpr hx
  have e : (KSph.toSph (rotation φ *ᵥ x)).val = rotation φ *ᵥ (KSph.toSph x).val := by
    apply smul_right_injective _ hr.ne_zero
    beta_reduce
    rw [← Matrix.mulVec_smul, KSph.krad_smul_toSph, ← k, KSph.krad_smul_toSph]
  rw [← e]
  exact dir_price (exactPrice_krad_iff.mp (by rwa [k])) h

variable {u : Sheet (KV 3)}

namespace Sway

variable (hu : Sway u) (p : Page) {x : K} (hx : x ∈ path)
include hu hx

lemma pair (n) : Pair 4000 ((deviated u)⌜p⌝ x n) n.val :=
  .of_right (by positivity) (by rw [deviated, add_sub_cancel_left]; exact hu.pays p x hx n)
    (sphere_price _)

lemma unit (n) : ExactPrice 0 ((deviated u)⌜p⌝ x n) :=
  (hu.pair p hx n).unit (by positivity) (KSph.exactPrice_val n)

lemma exact_length (n) : ExactPrice 0 ((length u)⌜p⌝ x n) :=
  exactPrice_krad_iff.mpr (hu.unit p hx n)

lemma aim_error {n} (h : Price r (u⌜p⌝ x n)) :
    Price r (((aim u)⌜p⌝ x n).val - n.val) := by
  have e : Price r ((deviated u)⌜p⌝ x n - n.val) := by rwa [deviated, add_sub_cancel_left]
  simpa only [aim, KSph.toSph_val_self] using dir_price (KSph.exactPrice_val n) e

lemma aim_glide {n n' : KS2} (hr : 0 < r) (h : Price r (n'.val - n.val)) :
    Price r ((length u)⌜p⌝ x n' - (length u)⌜p⌝ x n) ∧
    Price r (((aim u)⌜p⌝ x n').val - ((aim u)⌜p⌝ x n).val) := by
  have e : Price r ((deviated u)⌜p⌝ x n' - (deviated u)⌜p⌝ x n) := by
    rw [deviated, deviated, add_sub_add_comm]
    exact h.add ((hu.glide p x hx hr h).mono (by karith))
  exact ⟨e.krad_sub, dir_price (hu.unit p hx n) e⟩

lemma aim_yaw (j : Page) (φ) {n n' : KS2}
    (h : Price (s 405) (n'.val - rotation φ *ᵥ n.val)) :
    Price (s 405) ((length u)⌜j⌝ x n' - (length u)⌜p⌝ x n) ∧
    Price (s 405) (((aim u)⌜j⌝ x n').val - rotation φ *ᵥ ((aim u)⌜p⌝ x n).val) := by
  refine yaw_dir (hu.unit p hx n) ?_
  rw [deviated, deviated, Matrix.mulVec_add, add_sub_add_comm]
  exact h.add (hu.yaw p j x hx φ h)

lemma aim_exact_yaw (j : Page) (φ n) :
    Price (s 405) (((aim u)⌜j⌝ x (Pulse.yaw Lens.tri φ n)).val -
      (Pulse.yaw Lens.tri φ ((aim u)⌜p⌝ x n)).val) := by
  rw [yaw_val Spoke.tri]
  exact (hu.aim_yaw p hx j φ
    (by rw [yaw_val Spoke.tri, rotation, yawMap, sub_self]; exact .zero)).2

lemma aim_motion (j : Page) (n) :
    (aim u)⌜j⌝ x n ∈ kBall (s 402) ((aim u)⌜p⌝ x n) := by
  have h := hu.aim_exact_yaw p hx j 0 n
  rw [yaw_zero Spoke.tri, yaw_zero Spoke.tri] at h
  exact h.high (by price [])

omit hx

lemma aim_flex (hn : x ∈ near w) {y} (hy : y ∈ relBall w x) (n) :
    High w ((length u)⌜p⌝ y n - (length u)⌜p⌝ x n) ∧
    High w (((aim u)⌜p⌝ y n).val - ((aim u)⌜p⌝ x n).val) := by
  have e : High w ((deviated u)⌜p⌝ y n - (deviated u)⌜p⌝ x n) := by
    rw [deviated, deviated, add_sub_add_left_eq_sub]
    exact hu.flex p x hn y hy n
  obtain ⟨_, he, d⟩ := e
  exact ⟨d.krad_sub.high he, (dir_price (hu.unit p (near_lane w₀ hn) n) d).high he⟩

variable (su : Strand σ u)
include su

lemma length_strand : Strand σ (length u) := by
  have h := Strand.dir.add su
  refine ((h.dot h).sqrt_one (p := 4000) ?_ (by positivity)).congr ?_
  · intro z hz q hq θ x hx n
    have k := hu.pair ⟨z, q, θ, hz, hq⟩ hx n
    have d := (k.dot k).diff
    rw [n.prop] at d; exact d
  · intros; exact (krad_def _).symm

lemma aim_strand : Strand σ (fun z q θ x n => (aim u z q θ x n).val) := by
  have h := hu.length_strand su
  refine ((h.inv_one (p := 4000) ?_ (by positivity)).smul (Strand.dir.add su)).congr ?_
  · intro z hz q hq θ x hx n
    have d := (hu.pair ⟨z, q, θ, hz, hq⟩ hx n).diff.krad_sub
    rw [KSph.krad_val] at d; exact d
  · intro z hz q hq θ x hx n
    let p : Page := ⟨z, q, θ, hz, hq⟩
    change ((length u)⌜p⌝ x n)⁻¹ • (deviated u)⌜p⌝ x n = _
    rw [← resolve, inv_smul_smul₀ (hu.exact_length p hx n).ne_zero]

lemma pose {z} (hz : Vol z) {b} (hb : DialTier b z) :
    Pose (Shade.plan b) Lens.tri w (way σ) (aim u z) where
  glyph := (hu.aim_strand su).glyph z hz b hb
  outer q hq θ x hx n := hu.aim_error ⟨z, q, θ, hz, hq⟩ ((ok hz hb).far_sub hx)
    (hu.still _ hb x hx n)
  equivariant q hq t ht θ θ' _ hx := hu.aim_exact_yaw ⟨z, q, θ, hz, hq⟩ (near_lane w₀ hx)
    ⟨z, t, θ', hz, ht⟩
  stays q hq θ x hx n y hy n' hn := by
    let p : Page := ⟨z, q, θ, hz, hq⟩
    change High w (n'.val - n.val) at hn
    obtain ⟨_, hr, h⟩ := hn
    exact (hu.aim_flex p hx hy n').2.sub_trans
      ((hu.aim_glide p (near_lane w₀ hx) (w₀.trans_lt hr) h).2.high hr)

/-- Movement in angle by normalizing a perturbed direction, simultaneously
with small movement in the pulse parameter. -/
lemma pull (hf : Strand σ f) {b : Sheet K} (hb : Strand σ b)
    (h : Pays r (fun z q θ x n => b z q θ x n - q)) (hr : 0 < r) :
    Strand σ (fun z q θ x n => f z (b z q θ x n) θ x (aim u z q θ x n)) := by
  have d z (hz : Vol z) q (hq : Price 0 q) θ x (hx : x ∈ path) n :
      b z q θ x n ∈ kBall 0 q := (h ⟨z, q, θ, hz, hq⟩ x hx n).high hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_, k⟩ := hf.bound
    exact ⟨_, fun z hz q hq θ x hx n =>
      k z hz _ (Strand.q_ball hq (d z hz q hq θ x hx n)) θ x hx _⟩
  · exact fun z hz p hp => (hf.glyph z hz p hp).pose_shift (hb.glyph z hz p hp)
      (ok hz hp) (hu.pose su hz hp) (h.due z hz) hr
  · intro z hz q hq θ x hx n
    let p : Page := ⟨Dress.z₀, q, θ, DressBasic.vol, hq⟩
    exact hf.line_pose hz hq θ hx _ (hb.line z hz q hq θ x hx n)
      ((hu.aim_strand su).line z hz q hq θ x hx n)
      (fun t ht => d _ (hz.vol t ht) q hq θ x hx n)
      (fun t ht => hu.aim_motion p hx ⟨z t, q, θ, hz.vol t ht, hq⟩ n)
  · intro φ z z' hz hz' tw q hq θ x hx n
    have e : aim u z' q θ x n = aim u z q (θ+φ) x n :=
      Subtype.ext ((hu.aim_strand su).twist φ z z' hz hz' tw q hq θ x hx n)
    rw [e, hb.twist φ z z' hz hz' tw q hq θ x hx n]
    exact hf.twist φ z z' hz hz' tw _ (Strand.q_ball hq (d z hz q hq _ x hx n)) θ x hx _

lemma pull_angle (hf : Strand σ f) :
    Strand σ (fun z q θ x n => f z q θ x (aim u z q θ x n)) :=
  hu.pull su hf Strand.pulse (r := 1) (fun _ _ _ _ => by beta_reduce; rw [sub_self]; exact .zero) one_pos

end Sway

lemma pull_pulse (hf : Strand σ f) {b : Sheet K} (hb : Strand σ b)
    (h : Pays r (fun z q θ x n => b z q θ x n - q)) (hr : 0 < r) :
    Strand σ (fun z q θ x n => f z (b z q θ x n) θ x n) :=
  (Sway.zero.pull (Strand.const _) hf hb h hr).congr fun _ _ _ _ _ _ _ _ => by
    rw [aim, deviated, add_zero, KSph.toSph_val_self]

/-! ## Angular inversion -/

def AngleSet (σ : Bool) (u : Sheet (KV 3)) : Prop := Strand σ u ∧ Sway u

/-- A candidate displacement, already known to have unit-length
`deviated` vector. Thus `aim` is exactly the moved direction. -/
structure Steer (σ : Bool) (u : Sheet (KV 3)) : Prop extends Sway u where
  strand : Strand σ u
  one (p : Page) {x} (hx : x ∈ path) (n) : (length u)⌜p⌝ x n = 1

def angleStep (u v : Sheet (KV 3)) : Sheet (KV 3) :=
  fun z q θ x n => -(length v z q θ x n • u z q θ x (aim v z q θ x n))

def backAngle (σ : Bool) (u : Sheet (KV 3)) : Sheet (KV 3) :=
  solveSheet (AngleSet σ) (angleStep u)

lemma Stable.pair {S T : Sheet A → Prop} (h : Stable S) (k : Stable T) :
    Stable (fun x => S x ∧ T x) :=
  fun e => ⟨h.of_imp And.left e, k.of_imp And.right e⟩

namespace Sway

variable (hu : Sway u) {v v' : Sheet (KV 3)}
include hu

lemma step_pays (hv : Sway v) : Pays 4000 (angleStep u v) := by
  intro p x hx n
  rw [angleStep]
  exact zero_add (4000 : ℝ) ▸ ((hv.exact_length p hx n).price.smul (hu.pays p x hx _)).neg

lemma step_lip (hv : Sway v) (hv' : Sway v') (p : Page) {x} (hx : x ∈ path) {n n'}
    (d : Price r ((deviated v')⌜p⌝ x n' - (deviated v)⌜p⌝ x n)) :
    Price (r+4000) ((angleStep u v')⌜p⌝ x n' - (angleStep u v)⌜p⌝ x n) := by
  rcases le_or_gt r 0 with hr | hr
  · exact ((hu.step_pays hv' p x hx _).sub (hu.step_pays hv p x hx _)).mono (by karith [hr])
  rw [angleStep, angleStep, neg_sub_neg]
  have e : Price r (((aim v')⌜p⌝ x n').val - ((aim v)⌜p⌝ x n).val) :=
    dir_price (hv.unit p hx n) d
  have k : Price r ((length v')⌜p⌝ x n' - (length v)⌜p⌝ x n) := d.krad_sub
  refine Price.sub_symm (Price.sub_trans (b := (length v)⌜p⌝ x n •
    u⌜p⌝ x ((aim v')⌜p⌝ x n')) ?_ ?_)
  · rw [← sub_smul]; exact k.smul (hu.pays p x hx _)
  · rw [← smul_sub]; zprice [hu.glide p x hx hr e, hv.exact_length p hx n]

lemma step (hv : Sway v) : Sway (angleStep u v) where
  pays := hu.step_pays hv
  glide p x hx _ _ _ hr hd := hu.step_lip hv hv p hx (by
    rw [deviated, deviated, add_sub_add_comm]
    exact hd.add ((hv.glide p x hx hr hd).mono (by karith)))
  still p _ hb x hx n := by
    rw [angleStep]
    have l := (hv.exact_length p ((ok p.vol hb).far_sub hx) n).price
    simpa only [zero_add] using (l.smul (hu.still p hb x hx ((aim v)⌜p⌝ x n))).neg
  yaw p j x hx φ n n' hd := by
    obtain ⟨dl, da⟩ := hv.aim_yaw p hx j φ hd
    rw [angleStep, angleStep, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_sub_neg]
    refine Price.sub_symm (Price.sub_trans (b := (length v)⌜p⌝ x n •
      u⌜j⌝ x ((aim v)⌜j⌝ x n')) ?_ ?_)
    · rw [← sub_smul]
      zprice [dl, hu.pays j x hx ((aim v)⌜j⌝ x n')]
    · rw [← smul_sub]; zprice [hu.yaw p j x hx φ da, hv.exact_length p hx n]
  flex p x hx y hy n := by
    obtain ⟨dl, _, hr, da⟩ := hv.aim_flex p hx hy n
    rw [angleStep, angleStep, neg_sub_neg]
    have ax := near_lane w₀ hx
    have ay := near_lane w₀ (near_stay w₀ hx hy)
    refine High.sub_symm (High.sub_trans (b := (length v)⌜p⌝ x n •
      u⌜p⌝ y ((aim v)⌜p⌝ y n)) ?_ ?_)
    · rw [← sub_smul]
      zprice [dl, hu.pays p y ay ((aim v)⌜p⌝ y n)]
    · have dg := (hu.glide p x ax (lt_of_le_of_lt w₀ hr) da)
      have d := (hu.flex p x hx y hy ((aim v)⌜p⌝ y n)).sub_trans (dg.high (by price [hr]))
      rw [← smul_sub]; zprice [d, hv.exact_length p ax n]

lemma picard (su : Strand σ u) : Picard (AngleSet σ) (angleStep u) where
  zero := ⟨Strand.const _, Sway.zero⟩
  stable := Stable.strand.pair Stable.sway
  price h p x hx n := (h.2.pays p x hx n).mono (by norm_num)
  step h := ⟨((h.2.length_strand h.1).smul (h.2.pull_angle h.1 su)).neg, hu.step h.2⟩
  gain h k d p x hx n := (hu.step_lip k.2 h.2 p hx
    (by rw [deviated, deviated, add_sub_add_left_eq_sub]; exact d p x hx n)).mono (by karith)

end Sway

namespace Steer

variable (hu : Steer σ u)
local notation "vback" => backAngle σ u
include hu

lemma val_aim (p : Page) {x} (hx : x ∈ path) (n) :
    ((aim u)⌜p⌝ x n).val = n.val + u⌜p⌝ x n :=
  let h := resolve u p x n
  by rwa [hu.one p hx n, one_smul] at h

lemma injective (p : Page) {x} (hx : x ∈ path) :
    Function.Injective ((aim u)⌜p⌝ x) := by
  intro n m he
  have e : n.val - m.val = u⌜p⌝ x m - u⌜p⌝ x n := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ m.val, ← hu.val_aim p hx,
      ← hu.val_aim p hx, he]
  have hi : High 0 (n.val - m.val) :=
    e.symm ▸ ((hu.pays p x hx m).sub (hu.pays p x hx n)).high (by positivity)
  apply Subtype.ext
  by_contra hd
  obtain ⟨r, hr⟩ := exists_exact (sub_ne_zero.mpr hd)
  have h := hu.glide p x hx (by zprice [hi, hr]) hr.price
  zprice [h.sub_symm, e, hr]

lemma back_right (p : Page) {x} (hx : x ∈ path) (n) :
    (length vback)⌜p⌝ x n = 1 ∧ (aim u)⌜p⌝ x ((aim vback)⌜p⌝ x n) = n := by
  have e : (length vback)⌜p⌝ x n • ((aim u)⌜p⌝ x ((aim vback)⌜p⌝ x n)).val = n.val := by
    have eqn : (vback)⌜p⌝ x n = (angleStep u vback)⌜p⌝ x n :=
      (hu.picard hu.strand).eqn p hx n
    rw [hu.val_aim p hx, smul_add, resolve, deviated, eqn, angleStep]
    abel
  have h := congrArg krad e
  have k : 0 ≤ (length vback)⌜p⌝ x n := krad_nonneg _
  rw [krad_smul, abs_of_nonneg k, KSph.krad_val, mul_one, KSph.krad_val] at h
  rw [h, one_smul] at e
  exact ⟨h, Subtype.ext e⟩

lemma back_left (p : Page) {x} (hx : x ∈ path) (n) :
    (aim vback)⌜p⌝ x ((aim u)⌜p⌝ x n) = n :=
  hu.injective p hx (hu.back_right p hx _).2

lemma back : Steer σ vback :=
  let h := (hu.picard hu.strand).solves
  ⟨h.2, h.1, fun p _ hx n => (hu.back_right p hx n).1⟩

end Steer

/-! ## Pulse parameter inversion -/

structure Slip (σ : Bool) (b : Sheet K) : Prop where
  strand : Strand σ b
  pays : Pays (s 470) b

def jog (b : Sheet K) : Sheet K := fun z q θ x n => q + b z q θ x n

def slipStep (b d : Sheet K) : Sheet K :=
  fun z q θ x n => -b z (jog d z q θ x n) θ x n

def backPulse (σ : Bool) (b : Sheet K) : Sheet K :=
  solveSheet (Slip σ) (slipStep b)

namespace Slip

variable {d : Sheet K} (h : Slip σ d) {x : K}
include h

lemma rate : Pays (s 470) (fun z q θ x n => jog d z q θ x n - q) := by
  simp only [jog, add_sub_cancel_left]; exact h.pays

lemma stay (p : Page) (hx : x ∈ path) (n) : (jog d)⌜p⌝ x n ∈ kBall 0 p.q :=
  (h.rate p x hx n).high (by price [])

lemma cost (p : Page) (hx : x ∈ path) (n) : Price 0 ((jog d)⌜p⌝ x n) :=
  Strand.q_ball p.price (h.stay p hx n)

lemma pull (hf : Strand σ f) :
    Strand σ (fun z q θ x n => f z (jog d z q θ x n) θ x n) :=
  pull_pulse hf (Strand.pulse.add h.strand) h.rate (by price [])

lemma lip (p : Page) (hx : x ∈ path) (n)
    {j k} (hj : j ∈ kBall 0 p.q) (hk : k ∈ kBall 0 p.q) (e : Price r (j-k)) :
    Price (r+1) (d p.z j p.θ x n - d p.z k p.θ x n) :=
  (((h.strand.vista p.vol).pulse _ p.price p.θ x hx n).price_sub_disc
    (fun y hy => h.pays ⟨p.z, y, p.θ, p.vol, Strand.q_ball p.price hy⟩ x hx n)
    hj hk e).mono (by price [])

lemma picard : Picard (Slip σ) (slipStep d) where
  zero := ⟨Strand.const _, Pays.zero⟩
  stable := fun e => ⟨Stable.strand.of_imp Slip.strand e, Stable.pays.of_imp Slip.pays e⟩
  price hb p x hx n := (hb.pays p x hx n).mono (by price [])
  step hb := ⟨(hb.pull h.strand).neg, fun p x hx n =>
    (h.pays ⟨p.z, _, p.θ, p.vol, hb.cost p hx n⟩ x hx n).neg⟩
  gain hb hc e p x hx n := by
    rw [slipStep, slipStep, neg_sub_neg]
    apply Price.sub_symm
    exact h.lip p hx n (hb.stay p hx n) (hc.stay p hx n)
      (by rw [jog, jog, add_sub_add_left_eq_sub]; exact e p x hx n)

lemma back : Slip σ (backPulse σ d) := h.picard.solves

lemma back_right (p : Page) (hx : x ∈ path) (n) :
    jog d p.z ((jog (backPulse σ d))⌜p⌝ x n) p.θ x n = p.q := by
  have e : (backPulse σ d)⌜p⌝ x n = -d p.z ((jog (backPulse σ d))⌜p⌝ x n) p.θ x n :=
    h.picard.eqn p hx n
  rw [jog, ← neg_eq_iff_eq_neg.mpr e, jog]
  abel

lemma back_left (p : Page) (hx : x ∈ path) (n) :
    jog (backPulse σ d) p.z ((jog d)⌜p⌝ x n) p.θ x n = p.q := by
  let p' : Page := ⟨p.z, _, p.θ, p.vol, h.cost p hx n⟩
  let q' := (jog (backPulse σ d))⌜p'⌝ x n
  have hi : q' ∈ kBall 0 p.q :=
    disc_subset (h.stay p hx n) (h.back.stay p' hx n)
  have e : q' + d p.z q' p.θ x n = p.q + d⌜p⌝ x n := h.back_right p' hx n
  change q' = p.q
  by_contra hd
  obtain ⟨r, hr⟩ := exists_exact (sub_ne_zero.mpr hd)
  have k := (h.lip p hx n hi mem_kBall hr.price).sub_symm
  rw [show d⌜p⌝ x n - d p.z q' p.θ x n = q' - p.q by linear_combination -e] at k
  zprice [k, hr]

end Slip

/-! ## The pair of cell charts -/

/-- From label coordinates, simultaneously move the direction (normalize
after adding `u`) and pulse parameter (add `d`). -/
structure Map (σ : Bool) where
  u : Sheet (KV 3)
  d : Sheet K

namespace Map

variable (M : Map σ)

structure OK : Prop where
  steer : Steer σ M.u
  slip : Slip σ M.d
  wall (p : Page) (n) :
    (M.u)⌜p⌝ wallAngle n = 0 ∧ (M.d)⌜p⌝ wallAngle n = 0

/- Motion of the direction and its inverse at fixed label time q. -/

def dir := aim M.u
def birth := aim (backAngle σ M.u)

/-- Slip of label time at fixed spatial direction. -/
def hold : Sheet K :=
  fun z q θ x n => M.d z q θ x (M.birth z q θ x n)

/- Aliases using `space` to pick the forward or the inverse motion. -/

def shift (space : Bool) : Sheet K :=
  bif space then backPulse σ M.hold else M.d

def move (space : Bool) : Sheet KS2 :=
  bif space then fun z q θ x n => M.birth z (jog (M.shift true) z q θ x n) θ x n
  else M.dir

def jump (space : Bool) : Sheet (KV 4) :=
  fun z q θ x n => pack σ (!space) z (jog (M.shift space) z q θ x n) θ x
    (M.move space z q θ x n)

def change (space : Bool) : Cell (KV 4) :=
  fun z θ y => M.jump space z (off σ space z θ y) θ (chi y) (rayUnit y)

lemma jump_pack (space z q θ x n) (hx : x ∈ path) :
    M.change space z θ (pack σ space z q θ x n) = M.jump space z q θ x n := by
  rw [change, off_pack _ _ _ _ _ _ _ hx, chi_pack _ _ _ _ _ _ _ hx,
    rayUnit_pack _ _ _ _ _ _ _ hx]

lemma radius {space z θ y} (hy : (θ, y) ∈ rect σ space z) :
    AxK.srad (M.change space z θ y) = AxK.srad y := by
  rw [← pack_off σ space z θ y, jump_pack _ _ _ _ _ _ _ hy.1, jump,
    srad_pack _ _ _ _ _ _ _ hy.1, srad_pack _ _ _ _ _ _ _ hy.1]

namespace OK

variable {M} (h : OK M)
include h

lemma tail : Slip σ M.hold :=
  ⟨h.steer.back.pull_angle h.steer.back.strand h.slip.strand,
   fun p x hx _ => h.slip.pays p x hx _⟩

lemma shift (space) : Slip σ (M.shift space) := by
  cases space
  · exact h.slip
  · exact h.tail.back

lemma pull (space) (hf : Strand σ f) :
    Strand σ (fun z q θ x n =>
      f z (jog (M.shift space) z q θ x n) θ x (M.move space z q θ x n)) := by
  cases space
  · exact h.steer.pull h.steer.strand hf (Strand.pulse.add h.slip.strand)
      h.slip.rate (by price [])
  · exact h.tail.back.pull (h.steer.back.pull_angle h.steer.back.strand hf)

lemma dir_birth (p : Page) {x} (hx : x ∈ path) (n) :
    (M.dir)⌜p⌝ x ((M.birth)⌜p⌝ x n) = n :=
  (h.steer.back_right p hx n).2

lemma birth_dir (p : Page) {x} (hx : x ∈ path) (n) :
    (M.birth)⌜p⌝ x ((M.dir)⌜p⌝ x n) = n :=
  h.steer.back_left p hx n

lemma undo (space) (p : Page) {x} (hx : x ∈ path) (n) :
    M.change (!space) p.z p.θ ((M.jump space)⌜p⌝ x n) = (pack σ space)⌜p⌝ x n := by
  rw [jump, jump_pack _ _ _ _ _ _ _ hx, jump, Bool.not_not]
  cases space
  · have e : jog (M.shift true) p.z ((jog M.d)⌜p⌝ x n) p.θ x ((M.dir)⌜p⌝ x n) = p.q := by
      have v : (jog M.d)⌜p⌝ x n = (jog M.hold)⌜p⌝ x ((M.dir)⌜p⌝ x n) := by
        rw [jog, jog, hold, h.birth_dir p hx n]
      rw [v]; exact h.tail.back_left p hx _
    exact (congrArg (fun q => pack σ false p.z q p.θ x
      (M.birth p.z q p.θ x ((M.dir)⌜p⌝ x n))) e).trans
        (congrArg (fun y => (pack σ false)⌜p⌝ x y) (h.birth_dir p hx n))
  · let p' : Page := ⟨p.z, _, p.θ, p.vol, (h.shift true).cost p hx n⟩
    exact congrArg₂ (fun q y => pack σ true p.z q p.θ x y)
      (h.tail.back_right p hx n) (h.dir_birth p' hx n)

lemma pull_cell (space) {g : Cell A} (hg : Strung σ (!space) g) :
    Strung σ space (fun z θ y => g z θ (M.change space z θ y)) :=
  (h.pull space (show Strand σ (packed σ (!space) g) from hg)).congr
    fun z _ _ _ θ _ hx _ => congrArg (g z θ) (M.jump_pack _ _ _ _ _ _ hx).symm

lemma change_strung (space) : Strung σ space (M.change space) :=
  h.pull_cell space (show Strung σ (!space) (fun _ _ x => x) from Strand.packed _ _)

variable {space : Bool} {z : Dial} {θ : Phase} {y : KV 4}

lemma maps (hz : Vol z) (hy : (θ, y) ∈ rect σ space z) :
    (θ, M.change space z θ y) ∈ rect σ (!space) z :=
  pack_rect _ _ _ _ _ _ _ ((h.shift space).cost ⟨_, _, θ, hz, hy.2⟩ hy.1 _) hy.1

lemma inverse (hz : Vol z) (hy : (θ, y) ∈ rect σ space z) :
    M.change (!space) z θ (M.change space z θ y) = y :=
  (h.undo space ⟨_, _, θ, hz, hy.2⟩ hy.1 (rayUnit y)).trans (pack_off _ _ _ _ _)

lemma offset (hz : Vol z) (hy : (θ, y) ∈ rect σ space z) :
    Price 1000 (off σ (!space) z θ (M.change space z θ y) - off σ space z θ y) := by
  rw [change, jump, off_pack _ _ _ _ _ _ _ hy.1]
  exact ((h.shift space).rate ⟨_, _, θ, hz, hy.2⟩ _ hy.1 _).mono (by price [])

lemma dir_wall (p : Page) (n) : (M.dir)⌜p⌝ wallAngle n = n :=
  Subtype.ext ((h.steer.val_aim p (lane_wall w₀) n).trans (by rw [(h.wall p n).1, add_zero]))

lemma wall_map (space) (p : Page) (n) :
    M.change space p.z p.θ ((pack σ space)⌜p⌝ wallAngle n) =
      (pack σ (!space))⌜p⌝ wallAngle n := by
  have e : (M.jump false)⌜p⌝ wallAngle n = (pack σ true)⌜p⌝ wallAngle n := by
    change pack σ true p.z (p.q + (M.d)⌜p⌝ wallAngle n) p.θ wallAngle
      ((M.dir)⌜p⌝ wallAngle n) = _
    rw [h.dir_wall, (h.wall p n).2, add_zero]
  cases space
  · exact (M.jump_pack _ _ _ _ _ _ (lane_wall w₀)).trans e
  · rw [← e]
    exact h.undo false p (lane_wall w₀) n

lemma dif_back (hz : Vol z) (hy : (θ, y) ∈ rect σ space z) (v) :
    difZ (M.change (!space) z θ) (M.change space z θ y) (difZ (M.change space z θ) y v) = v := by
  have e := (field_at (h.change_strung (!space)) hz (h.maps hz hy)).difZ_comp
    (field_at (h.change_strung space) hz hy) v
  rw [← e]
  refine HasDifZ.difZ (HasDifZ.id.congr ?_)
  refine (mem_nhdsZ.mpr (NearZ.disc (s 840) y)).mono (fun _ hx => (h.inverse hz
    (rect_width hz hy ?_)).symm)
  rw [kBall_prod]; exact ⟨mem_kBall, hx⟩

end OK
end Map

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
