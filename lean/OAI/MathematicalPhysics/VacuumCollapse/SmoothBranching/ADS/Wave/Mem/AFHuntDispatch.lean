module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFAffine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAFLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart

/-!
# Large mixing angles

See ADS hmem, interaction calculus: the split into small mixing and the
complement, the momentum and plane tests, and the collinear estimate,
particularly frequency derivatives (tracking all four energy centers).

Here:

* `wide_mix` large part of the mixing integral, and `large_mix` obtained by
  restoring an extra angle harmless on physical states;
* `DispatchTheory.large_bracket` the incidence test;
* `DispatchTheory` other properties include the geometric localization at
  rays and the collinear estimates with analyticity along motions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Smooth cutoff to small mixing radius over radius scale. -/
def iris (x : K) : K := K.smoothTransition (2-x^2)

/-- Weight for the large-angle integral (`0 < s`; includes folding cut). -/
def wideCut (s θ : K) : K :=
  mixCut θ / K.sin θ * (1 - iris ((K.sin (θ/2) / K.cos (θ/2)) / s))

def wide_mix (s : K) (a : Twin) : Twin :=
  fun p => ∫ᶻ θ in 0..K.pi, wideCut s θ • mixAvg a θ p

/-- Restore two opposite helicity rotations linked by the same angle. -/
def restore (a : Twin) : Twin :=
  fun p i j => ∫ᶻ α, KC.phase ((winding j - winding i) * α) *
    a (KSpin.phase α p.1, KSpin.phase (-α) p.2) i j ∂circleZ

/-- Large-angle integral after restoring a torus variable.
This version is convenient when decomposing the waves into `Post.shot`s
(phase-localized pieces), because it can be expressed as a weighted
SU(2)-invariant Haar integral for arbitrary smooth input. -/
def large_mix (s : K) (a : Twin) : Twin := wide_mix s (restore a)

def wide_op (s : K) (a : Twin) : Twin :=
  fun p => (detSq p / 2) • wide_mix s a p

/-- The large part of `Pack.afOrder` (excluding the subtraction). -/
def wide_order (s : K) (x y z : Rad) : Rad :=
  contract (wide_op s (pair x y)) z

def wide_box (s : K) (x y w z : Rad) : KC := kip2 w (wide_order s x y z)

def small_order (L s : K) (x y z : Rad) : Rad := afOrder L x y z - wide_order s x y z

def small_box (L s : K) (x y w z : Rad) : KC := afO L x y w z - wide_box s x y w z

/-- Recenter both slots (and demodulate). -/
def focusTwin (Z W : Zond) (a : Twin) : Twin :=
  fun p => KC.phase (-pairZ Z.2 p.1 - pairZ W.2 p.2) • a (Z.1+p.1, W.1+p.2)

/-- Ray in a single helicity slot. -/
def Post.vector (p : Post) (ℓ : K) (j : Fin 2) (u : Tile) : Rad :=
  fun z => Pi.single j (p.ray ℓ j u z)

namespace Hunt

/-! ## Patch terminology -/

/-- One of the legs at a patch. -/
structure Arrow where
  post : Post
  hel : Fin 2
  tile : Tile

def Arrow.signal (a : Arrow) (ℓ : K) : Rad :=
  a.post.vector ℓ a.hel a.tile

def Arrow.Mild (a : Arrow) (m : ℝ) : Prop :=
  a.post.Mild m ∧ Band m a.tile

/-- Check whether the reference direction and frequency on the ruling agree to
the indicated resolution. Such an agreement need not describe the
*central ray* unless the ruling data also agree. -/
def Near (w : ℝ) (b c : Post) : Prop :=
  Price w (wrapAngle (b.α - c.α)) ∧ Price w (b.f - c.f)

/-- The two rulings are complementary to this resolution, in a common frame. -/
def Apart (m : ℝ) (x y : Line) : Prop :=
  Low m (x.τ-y.τ,x.β-y.β)

def Split (m : ℝ) (x y : Line) : Prop :=
  x = y ∨ Apart m x y

/-- Collinear estimate with a common angular center. -/
structure Stack where
  L : Line
  α : K
  f : Fin 4 → K
  tile : Fin 4 → Tile

def Stack.post (q : Stack) (i : Fin 4) : Post :=
  ⟨q.L,q.α,q.f i⟩

def Stack.vector (q : Stack) (ℓ : K) (j : Fin 4 → Fin 2) (i : Fin 4) : Rad :=
  (q.post i).vector ℓ (j i) (q.tile i)

def Stack.Mild (q : Stack) (m : ℝ) : Prop :=
  ∀ i, (q.post i).Mild m ∧ Band m (q.tile i)

def Stack.total (q : Stack) : K :=
  q.f 0 + q.f 1 - (q.f 2 + q.f 3)
def Stack.gap (q : Stack) : K :=
  q.f 0 - q.f 2

def Stack.result (q : Stack) (ℓ s : K) (j : Fin 4 → Fin 2) : KC :=
  let v := q.vector ℓ j
  wide_box s (v 0) (v 1) (v 2) (v 3)

/-- Large-angle matrix element is analytic when frequencies are varied
keeping the energy imbalance within errors and the single gap under
control. (If that gap is resolvable, one can require relative control.) -/
structure Tracked (r m : ℝ) (q : K → Stack) : Prop where
  mild : ∀ t ∈ delta, (q t).Mild m
  post (i : Fin 4) : Post.Move (fun t => (q t).post i) (10^8*m)
  tile : Arc fun t => (q t).tile
  total : Price (r-m) (q 0).total
  totalChange : ∀ t ∈ delta, High (r+10^8*m) ((q t).total - (q 0).total)
  gap : Low m (q 0).gap ∨
        ∃ e, (e = r ∨ Low e (q 0).gap) ∧
          ∀ t ∈ delta, High (e+10^8*m) ((q t).gap - (q 0).gap)

/-! ### Two mixed legs -/

/-- Two mixed legs among the four slots. By symmetry let the first slot
be one of the mixed legs. There are three options for the other. -/
inductive Socket where
  | second | third | fourth

def Socket.order {A B : Type} (o : Socket) (f : A → A → A → A → B)
    (a b c d : A) : B :=
  match o with
  | .second => f a b c d
  | .third => f a c b d
  | .fourth => f a c d b

/-- Ruling lines of the mixed legs a,b are each complementary to
both pure-line rulings c,d. The latter may coincide. The former are
also allowed to coincide or be close. -/
structure SplitTwo (m : ℝ) (a b c d : Line) : Prop where
  ac : Apart m a c
  bc : Apart m b c
  ad : Apart m a d
  bd : Apart m b d
  cd : Split m c d
  frame : a.frm = d.frm ∧ b.frm = d.frm ∧ c.frm = d.frm
/-! ### Ray laws -/

/-- Position-frequency support. -/
structure PostLaws (r m : ℝ) (ℓ : K) : Prop where
  band {a : Arrow} (ha : a.Mild m) : RadBand (r+10^8*m) (a.signal ℓ)
  overlap {a b : Arrow} (ha : a.Mild m) (hb : b.Mild m)
      (same : a.post.L.frm = b.post.L.frm)
      {z : Sp} (h : a.signal ℓ z ≠ 0) (g : b.signal ℓ z ≠ 0) :
    Near (r-10^8*m) a.post b.post

/-- Localization tests and collinear laws for a split at mixing scale s. -/
structure RayLaws (r m k : ℝ) (ℓ s : K) : Prop where
  /-- Small mixing requires agreement of both angular position and energy. -/
  small_near (L : K) {a b c : Arrow}
      (ha : a.Mild m) (hb : b.Mild m) (hc : c.Mild m)
      (same : b.post.L.frm = c.post.L.frm)
      (ne : small_order L s (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) ≠ 0) :
    Near (k-10^8*m) b.post c.post
  /-- With at most two ruling planes, only collinear interactions can
  contribute in the large sector. -/
  wide_near (hk : k < r-10^8*m) {a b c : Arrow}
      (ha : a.Mild m) (hb : b.Mild m) (hc : c.Mild m)
      (ac : a.post.L.frm = c.post.L.frm) (bc : b.post.L.frm = c.post.L.frm)
      (two : a.post.L = b.post.L ∨ a.post.L = c.post.L ∨ b.post.L = c.post.L)
      (spa : Split m a.post.L c.post.L) (spb : Split m b.post.L c.post.L)
      (ne : wide_order s (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) ≠ 0) :
    a.post.L = c.post.L ∧ b.post.L = c.post.L ∧
    Price (r-10^8*m) (wrapAngle (a.post.α - c.post.α)) ∧
    Price (r-10^8*m) (wrapAngle (b.post.α - c.post.α))
  /-- Action estimates on collinear patches. -/
  collinear (q : Stack) (j : Fin 4 → Fin 2)
      (hm : q.Mild m) (hp : Price 0 q.tile) :
    Price (4*r-10^8*m) (q.result ℓ s j) ∧
    ((j 0 ≠ j 2 ∨ j 1 ≠ j 3 ∨ Low m q.gap) →
      Price (5*r-10^8*m) (q.result ℓ s j))
  arc_result {q : K → Stack} (h : Tracked r m q) (j : Fin 4 → Fin 2) :
    Arc fun t => (q t).result ℓ s j
  /-- Two mixed + two pure-line matrix element. With the two mixed
  posts fixed, there is localization in each pure-line angle (also
  each energy) independent of the other. -/
  two_mixed (hk : k < r-10^8*m) (o : Socket) {A B : Post} {C D : Line}
      (h : SplitTwo m A.L B.L C D) :
    ∃ P Q : Post, ∀ {a b c d : Arrow},
      a.post = A → b.post = B → c.post.L = C → d.post.L = D →
      a.Mild m → b.Mild m → c.Mild m → d.Mild m →
      let val := o.order (wide_box s) (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) (d.signal ℓ)
      (val ≠ 0 → Near (r-10^8*m) c.post P ∧ Near (r-10^8*m) d.post Q) ∧
      (Price 0 a.tile → Price 0 b.tile → Price 0 c.tile → Price 0 d.tile →
        Price (3*r-10^8*m) val)
end Hunt

/-! ## Basic mapping properties -/

/-- Regularity of integral operators used in the large-angle calculation. -/
structure Hunt.MixLaws (T : Twin → Twin) : Prop where
  lifts {X R : Type} [Reps X R] {u : Set X} {a : X → Twin}
      (ha : LiftPacket a u) : LiftPacket (fun t => T (a t)) u
  arc {a : K → Twin} (ha : Arc a)
      (hl : ∀ t ∈ delta, Lifts (a t)) : Arc fun t => T (a t)
  band {p : ℝ} {a : Twin} (hp : 0 ≤ p) (ha : Band p a) : Band p (T a)
  fubini {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite] {a : X → Twin}
      (ha : LiftPacket a μ.set) :
    T (fun k => ∫ᶻ t, a t k ∂μ) = fun k => ∫ᶻ t, T (a t) k ∂μ

structure Hunt.WideLaws (s : K) : Prop where
  lifts_wideCut : Lifts (wideCut s)
  mix : MixLaws (wide_mix s)
  adj_mix {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) :
    kip2 (wide_mix s a) b = kip2 a (wide_mix s b)
  weight_mix (a : Twin) :
    wide_mix s (fun k => detSq k • a k) = fun k => detSq k • wide_mix s a k
  swap_mix {a : Twin} (ha : Lifts a) :
    wide_mix s (twSwap a) = twSwap (wide_mix s a)
  band {p : ℝ} (hp : 0 ≤ p) {x y z : Rad}
      (hx : Band p x) (hy : Band p y) (hz : Band p z) :
    Band p (wide_order s x y z)
  lifts {X R : Type} [Reps X R] {u : Set X} {x y z : X → Rad} {p : ℝ}
      (ax : LiftPacket x u) (ay : LiftPacket y u) (az : LiftPacket z u)
      (hz : ∀ t ∈ u, Band p (z t)) :
    LiftPacket (fun t => wide_order s (x t) (y t) (z t)) u
  arc {x y z : K → Rad} (ax : Arc x) (ay : Arc y) (az : Arc z)
      (hx : ∀ t ∈ delta, SoftZ (x t)) (hy : ∀ t ∈ delta, SoftZ (y t))
      (hz : ∀ t ∈ delta, SoftZ (z t)) :
    Arc fun t => wide_order s (x t) (y t) (z t)
  swap {x y w z : Rad}
      (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) :
    wide_box s x y w z = wide_box s y x z w
  adj {x y w z : Rad}
      (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) :
    conj (wide_box s x y w z) = wide_box s w z x y
/-- Assembly contract: the large mixing sector. -/
class DispatchTheory : Prop where
  restoreLaws [Zoom] : Hunt.MixLaws restore
  wideLaws [Zoom] {s : K} (hs : 0 < s) : Hunt.WideLaws s
  largeLaws [Zoom] {s : K} (hs : 0 < s) : Hunt.MixLaws (large_mix s)
  /-- Moment test for a centered pair. -/
  large_bracket [Zoom] {m r k : ℝ} (hm : 0 ≤ m) (hr : m ≤ r)
      {s : K} (hs : 0 < s) (hlo : Low k s)
      {Z W : Zond} (hz : Price (-r) Z) (hw : Price (-r) W)
      {a : Twin} (ha : Band m (focusTwin Z W a)) (hne : large_mix s a ≠ 0) :
    Price (-max k (r+m)) (twX Z W)
  postLaws [Zoom] {r m : ℝ} {ℓ : K}
      (p : Pitch r m ℓ) (room : 10^9*m < r) : Hunt.PostLaws r m ℓ
  rayLaws [Zoom] {r m k : ℝ} {ℓ s : K}
      (p : Pitch r m ℓ) (room : 10^9*m < r)
      (hk : 0 < k) (hkr : k ≤ r)
      (hs : 0 < s) (size : ExactPrice k s) : Hunt.RayLaws r m k ℓ s
/-! ## Algebra -/

theorem kip2_small_order (L s : K) (x y w z : Rad) :
    kip2 w (small_order L s x y z) = small_box L s x y w z :=
  kip2_sub_right ..

theorem restore_eq {a : Twin} (h : twinHelic a) : restore a = a := by
  funext p i j
  rw [restore]
  have H (α : K) :
      KC.phase ((winding j - winding i)*α) *
        a (KSpin.phase α p.1, KSpin.phase (-α) p.2) i j = a p i j := by
    rw [h, ← mul_assoc, ← KC.phase_add, sub_mul, mul_neg]
    rw [← add_assoc, sub_add_cancel, add_neg_cancel, KC.phase_zero, one_mul]
  simp only [H, integralZ_const, circleZ_mass, one_smul]

theorem large_mix_eq {a : Twin} (h : twinHelic a) (s : K) :
    large_mix s a = wide_mix s a := by
  rw [large_mix, restore_eq h]

theorem Post.vector_add (p : Post) (ℓ : K) (j : Fin 2) (u v : Tile) :
    p.vector ℓ j (u+v) = p.vector ℓ j u + p.vector ℓ j v := by
  funext z
  simp only [Pi.add_apply, Post.vector, Post.ray_add, Pi.single_add]

theorem Post.vector_smul (p : Post) (ℓ : K) (j : Fin 2) (c : KC) (u : Tile) :
    p.vector ℓ j (c • u) = c • p.vector ℓ j u := by
  funext z
  simp only [Pi.smul_apply, Post.vector, Post.ray_smul, Pi.single_smul]
theorem restore_add (a b : Twin) : restore (a+b) = restore a + restore b := by
  funext p i j
  simp only [restore, Pi.add_apply, mul_add, integralZ_add]

theorem restore_smul (c : KC) (a : Twin) : restore (c • a) = c • restore a := by
  funext p i j
  simp only [restore, Pi.smul_apply, mul_smul_comm]
  exact (map_integralZ _ _ (c • (LinearMap.id : KC →ₗ[K] KC))).symm

theorem wide_mix_add (s : K) (a b : Twin) :
    wide_mix s (a+b) = wide_mix s a + wide_mix s b := by
  funext p
  simp only [wide_mix, mixAvg_add, Pi.add_apply, smul_add, integralZ_add]

theorem wide_mix_smul (s : K) (c : KC) (a : Twin) :
    wide_mix s (c • a) = c • wide_mix s a := by
  funext p
  simp only [wide_mix, mixAvg_smul, Pi.smul_apply, smul_comm _ c]
  exact (map_integralZ _ _ (c • (LinearMap.id : HH →ₗ[K] HH))).symm

theorem wide_op_add (s : K) (a b : Twin) : wide_op s (a+b) = wide_op s a + wide_op s b := by
  funext p
  simp only [wide_op, wide_mix_add, Pi.add_apply, smul_add]

theorem wide_op_smul (s : K) (c : KC) (a : Twin) : wide_op s (c • a) = c • wide_op s a := by
  funext p
  simp only [wide_op, wide_mix_smul, Pi.smul_apply, smul_comm _ c]
theorem wide_order_add_fst (s : K) (x x' y z : Rad) :
    wide_order s (x+x') y z = wide_order s x y z + wide_order s x' y z := by
  simp only [wide_order, pair_add_left, wide_op_add, contract_add_left]

theorem wide_order_add_snd (s : K) (x y y' z : Rad) :
    wide_order s x (y+y') z = wide_order s x y z + wide_order s x y' z := by
  simp only [wide_order, pair_add_right, wide_op_add, contract_add_left]

theorem wide_order_add_thd (s : K) (x y z z' : Rad) :
    wide_order s x y (z+z') = wide_order s x y z + wide_order s x y z' :=
  contract_add_right ..

theorem wide_order_smul_fst (s : K) (c : KC) (x y z : Rad) :
    wide_order s (c • x) y z = c • wide_order s x y z := by
  simp only [wide_order, pair_smul_left, wide_op_smul, contract_smul_left]

theorem wide_order_smul_snd (s : K) (c : KC) (x y z : Rad) :
    wide_order s x (c • y) z = c • wide_order s x y z := by
  simp only [wide_order, pair_smul_right, wide_op_smul, contract_smul_left]

theorem wide_order_smul_thd (s : K) (c : KC) (x y z : Rad) :
    wide_order s x y (c • z) = conj c • wide_order s x y z :=
  contract_smul_right ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
