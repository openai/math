module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Finite probe for a shell root with tape width

An elementary device in the optical step of ADS `janchor`, `dstations`
(the junction). For the station's Fourier tests, we'll use an energy
constructed by *finite* operations with the right support calculus.
We can afford very many of them. The energy may then not be a root,
but will agree with one to high price.

* `Probe.tune`: finite correction to an energy near a simple reference
  root. Uses Picard iteration for the shift equation with slope frozen,
  with an interpolated right hand side. This allows a very direct support
  calculus even though the Hamiltonian need not be polynomial in momenta.
* `Grade`: rough product count, to pay for tape reuse, or through which we
  can test preservation of arc width, etc.
* `Slice`: specialize a ledger to a single spacetime point, keeping the
  sky variables. Track elements not only of the ledger but of the closed
  linear hull on such slices. Precisely the state needed when our fixed
  momenta probe the Hamiltonian through a backdrop independent of sky
  (locally in spacetime).
* `Tint` for testing an optical Hamiltonian using backdrop × ledger;
  `Emitter` probes it to build an energy. Sample eligibility
  in a packet is tested naively: each sample needs grade `d`,
  while all ingredients to do with the pilot (energy and slope of
  the **annulus metric** at the normalized probe) as well as spatial
  normalization enter at grade zero. See `Emitter.payload`.
* `Flight`: analytic interface for that Hamiltonian, in the
  wallet stages. We work locally where the snapshot's slow bed
  metric stays well within the pilot bin (`Vest`). Application
  including use at the junction:
  - `Energy`: picture an optical proxy scalar for the surrogate
    graph, at each sky. `Flight.fee` compares to that graph.
  - `Flight.arc` queries the *through-calculation* arc width.
    Provided the backdrop terms are arc-regular at the queries,
    just test width for ledger fields at the actual points.
    `Flight.Path` for conditions, with tools like
    `Flight.query_arc` and `Flight.query_high` to help.
  - `Flight.arc75`: plain global width case.
  - `Flight.turn`, `beat`, `spin`, `time`: sky/spacetime action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section ProbeKits

variable [Zoom]

/-! ## Interpolating `n` points of an arc -/

namespace Probe

def samples (δ : K) (f : K → K) (i : ℕ) : K :=
  f (i*δ)

def tail (δ : K) (a : ℕ → K) (i : ℕ) : K :=
  (((i:K) + 1)*δ)⁻¹ * (a (i + 1) - a 0)

/-- Newton interpolation on nodes spaced `δ`. -/
@[no_expose] def patch (δ : K) : ℕ → (ℕ → K) → K → K
  | 0, _, _ => 0
  | n + 1, a, t => a 0 + t * patch δ n (tail δ a) (t - δ)

variable {δ : K} {f : K → K} {p r : ℝ}

theorem tail_samples (hn : δ ≠ 0) :
    tail δ (samples δ f) = samples δ (fun x => shiftZ f (x + δ)) := by
  funext i
  simp only [tail, samples, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul]
  rw [← smul_shiftZ, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero (by positivity) hn),
    add_mul, one_mul]

theorem price_patch [ArcTheory] (hr : 0 < r) (hn : δ ≠ 0) (hδ : Price r δ)
    (hf : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    (n : ℕ) {t} (ht : Price r t) :
    Price (p + n*r) (f t - patch δ n (samples δ f) t) := by
  induction n generalizing f t with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero, patch, sub_zero] using hp t (ht.high hr)
  | succ n ih =>
    have hs : Set.MapsTo (fun x => x + δ) delta delta :=
      fun _ hx => High.add hx (hδ.high hr)
    have h := ih (hf.shift.comp (.add .id (.const _)) hs)
      (fun _ hx => hf.price_shift hp _ (hs hx)) (ht.sub hδ)
    rw [sub_add_cancel] at h
    replace h := ht.mul h
    rw [mul_sub, ← smul_eq_mul t, smul_shiftZ, sub_sub] at h
    rw [patch, tail_samples hn, show samples δ f 0 = f 0 by simp [samples],
      Nat.cast_succ, show p + (n + 1)*r = r + (p + n*r) by ring]
    exact h

/-- Finite iteration, actually using only finitely many of the samples. -/
@[no_expose] def spin (δ : K) (n : ℕ) (a : ℕ → K) (i : ℕ) : K :=
  (patch δ n a)^[i] 0

theorem spin_zero (δ n a) : spin δ n a 0 = 0 := by unfold spin; rfl

theorem spin_succ (δ n a i) : spin δ n a (i + 1) = patch δ n a (spin δ n a i) := by
  unfold spin
  exact Function.iterate_succ_apply' _ _ _

theorem price_spin [ArcTheory] (hr : 0 < r) (hn : δ ≠ 0) (hδ : Price r δ)
    (hf : Arc f) (hp : ∀ t ∈ delta, Price r (f t))
    {root} (hd : root ∈ delta) (he : f root = root)
    {n i : ℕ} (hi : i ≤ n) :
    Price (r + i*r) (root - spin δ n (samples δ f) i) := by
  have hx : Price r root := he ▸ hp _ hd
  induction i with
  | zero => simpa [spin_zero] using hx
  | succ i ih =>
    specialize ih (Nat.le_of_succ_le hi)
    have ht := hx.sub (ih.mono (le_add_of_nonneg_right (by positivity)))
    rw [sub_sub_cancel] at ht
    have hc := hf.price_sub hp hd (ht.high hr) ih
    rw [show r + (r + i*r) = r + (i + 1)*r by ring, he] at hc
    have h := hc.add ((price_patch hr hn hδ hf hp n ht).mono
      (by gcongr; exact_mod_cast hi))
    rwa [Nat.cast_succ, spin_succ, ← sub_add_sub_cancel root (f _)]

/-- Fixed-slope correction function on shift `δ*t` from `q`, with
inverse slope `k`. -/
def edit (δ k q : K) (f : K → K) (t : K) : K :=
  t - (δ⁻¹ * k) * f (q + δ*t)

/-- Solve from samples. -/
def tune (δ : K) (n : ℕ) (k q : K) (f : K → K) : K :=
  q + δ * spin δ n (samples δ (edit δ k q f)) n

def node (δ q : K) (i : ℕ) : K :=
  q + δ*(i*δ)

theorem tune_eq (δ n k q f) : tune δ n k q f = q + δ *
    spin δ n (fun i => i*δ - (δ⁻¹*k)*f (node δ q i)) n := rfl

theorem tune_congr {g : K → K} {k q} (h : ∀ i, f (node δ q i) = g (node δ q i)) (n : ℕ) :
    tune δ n k q f = tune δ n k q g := by
  simp_rw [tune_eq, h]

/-- The fixed-slope correction converges rapidly to the actual root.
We freeze at the reciprocal slope of a leading part, using only
through-values closeness on the shift arc. -/
theorem price_tune [ArcTheory] (hr : 0 < r) (hδ : ExactPrice r δ) {k q x}
    (hx : f x = 0) (hq : High r (x - q))
    (hf : Arc (fun t => f (q + δ*t)))
    (ha : ∀ t ∈ delta, Price (2*r) (δ*t - k*f (q + δ*t)))
    (n : ℕ) : Price ((n + 2)*r) (x - tune δ n k q f) := by
  have hn : δ ≠ 0 := hδ.ne_zero
  have hg : Arc (edit δ k q f) :=
    Arc.id.sub ((Arc.const _).mul hf)
  have hp : ∀ t ∈ delta, Price r (edit δ k q f t) := by
    intro t ht
    have h := hδ.inv.price.mul (ha t ht)
    rwa [show -r + 2*r = r by ring, mul_sub, inv_mul_cancel_left₀ hn,
      ← mul_assoc] at h
  have hd := hδ.inv.price.mul_high hq
  rw [neg_add_cancel] at hd
  have he : edit δ k q f (δ⁻¹ * (x - q)) = δ⁻¹ * (x - q) := by
    rw [edit, mul_inv_cancel_left₀ hn, add_sub_cancel, hx, mul_zero, sub_zero]
  have h := hδ.price.mul (price_spin hr hn hδ.price hg hp hd he (le_refl n))
  rw [show r + (r + n*r) = (n + 2)*r by ring, mul_sub, mul_inv_cancel_left₀ hn, sub_sub] at h
  exact h

end Probe

/-! ## Through computation -/

/-- Unbounded grading on families of probe scalars. E.g. a predicate
that becomes trivial above some degree. -/
structure Grade {X : Type} (P : ℕ → (X → K) → Prop) : Prop where
  const (u : K) : P 0 (fun _ => u)
  raise {n m f} : P n f → n ≤ m → P m f
  add {n f g} : P n f → P n g → P n (fun x => f x + g x)
  sub {n f g} : P n f → P n g → P n (fun x => f x - g x)
  mul {n m f g} : P n f → P m g → P (n + m) (fun x => f x * g x)

namespace Grade

open Probe
variable {X : Type} {P : ℕ → (X → K) → Prop} (G : Grade P)
variable {d m : ℕ}
include G

theorem constant (u : K) : P d (fun _ => u) :=
  G.raise (G.const u) (Nat.zero_le _)

theorem cmul {f g} (hf : P 0 f) (hg : P d g) :
    P d (fun x => f x * g x) :=
  G.raise (G.mul hf hg) (by simp)

theorem patch (δ : K) {a : X → ℕ → K} (ha : ∀ i, P d (fun x => a x i))
    {t} (ht : P m t) (n : ℕ) :
    P (d + n*m) (fun x => patch δ n (a x) (t x)) := by
  induction n generalizing a t with
  | zero =>
    simp only [Probe.patch]
    exact G.constant _
  | succ n ih =>
    simp only [Probe.patch]
    refine G.add (G.raise (ha 0) (by omega)) (G.raise (G.mul ht (ih ?_ ?_)) ?_)
    · exact fun i => G.cmul (G.const _) (G.sub (ha (i + 1)) (ha 0))
    · exact G.sub ht (G.constant _)
    · rw [Nat.succ_mul]; omega

theorem spin (δ : K) {a : X → ℕ → K} (ha : ∀ i, P d (fun x => a x i))
    (n i : ℕ) :
    P (d*(n + 1)^i) (fun x => spin δ n (a x) i) := by
  induction i with
  | zero =>
    simp only [spin_zero]
    exact G.constant _
  | succ i ih =>
    simp only [spin_succ]
    apply G.raise (G.patch δ ha ih n)
    rw [show d*(n + 1)^(i + 1) = d*(n + 1)^i + n * (d*(n + 1)^i) by ring]
    gcongr
    exact Nat.le_mul_of_pos_right d (by positivity)

/-- An energy shift depending polynomially on probe values. -/
theorem tune (δ : K) {k q} {f : X → K → K}
    (hk : P 0 k) (hq : P 0 q)
    (hf : ∀ i, P d (fun x => f x (node δ (q x) i)))
    (n : ℕ) :
    P (d*(n + 1)^n) (fun x => tune δ n (k x) (q x) (f x)) := by
  simp only [tune_eq]
  refine G.add (G.raise hq (Nat.zero_le _)) (G.cmul (G.const _) (G.spin δ ?_ n n))
  exact fun _ => G.sub (G.constant _) (G.cmul (G.cmul (G.const _) hk) (hf _))

end Grade

namespace Probe

theorem arc_tune (δ : K) {k q} {f : K → K → K}
    (hk : Arc k) (hq : Arc q)
    (hf : ∀ i, Arc (fun x => f x (node δ (q x) i)))
    (n : ℕ) : Arc (fun x => tune δ n (k x) (q x) (f x)) := by
  have G : Grade (fun _ u => Arc u) :=
    ⟨Arc.const, fun h _ => h, Arc.add, Arc.sub, Arc.mul⟩
  exact G.tune δ (d := 0) hk hq hf n

theorem liftsOn_tune (δ : K) {X R : Type} [Reps X R] {s : Set X}
    {k q} {f : X → K → K}
    (hk : LiftsOn k s) (hq : LiftsOn q s)
    (hf : ∀ i, LiftsOn (fun x => f x (node δ (q x) i)) s)
    (n : ℕ) : LiftsOn (fun x => tune δ n (k x) (q x) (f x)) s := by
  have G : Grade (fun _ u => LiftsOn u s) :=
    ⟨LiftsOn.const, fun h _ => h, LiftsOn.add, LiftsOn.sub, LiftsOn.mul⟩
  exact G.tune δ (d := 0) hk hq hf n

end Probe

/-! ## Sky slices

Linear hulls are at joint inputs. Specializing non-sky variables is
normal (`Hull.normal_pull`); the backdrop factors independent of the
sky are then just scalar multiples. Thus an output of the specialization
belongs to the closed linear hull of single-point slices of ledger fields.
As a result we can take products with transparent degree accounting, even
though the tape itself knew nothing about momentum dependence.
-/

open D

def atom (b : Ledger) (X : K4) (d : ℕ) (f : Unit → Sky → KC) : Prop :=
  ∃ a, b (tick d) a ∧ f = fun _ s => a () (s, X)

/-- The slice condition. -/
def Slice (b : Ledger) (X : K4) (d : ℕ) (g : Sky → KC) : Prop :=
  Hull (atom b X d) (fun _ => g)

namespace Slice

variable {b : Ledger} {X : K4} {d : ℕ} {f g : Sky → KC}

theorem zero : Slice b X d (fun _ => 0) :=
  Hull.zero (β := Unit)

theorem add (hf : Slice b X d f) (hg : Slice b X d g) :
    Slice b X d (fun a => f a + g a) :=
  Hull.add hf hg

theorem sub (hf : Slice b X d f) (hg : Slice b X d g) :
    Slice b X d (fun a => f a - g a) :=
  Hull.sub hf hg

theorem mul_left (c : KC) (hf : Slice b X d f) :
    Slice b X d (fun a => c * f a) :=
  Hull.smul c hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Sky → KC}
    (h : ∀ i ∈ s, Slice b X d (f i)) :
    Slice b X d (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (b := b) (X := X) (d := d))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

section
variable {cap : ℕ} {s : Studio} {w : Wind s} {π} (own : b.Owns w π cap)
include own

theorem basic {a} (ha : b (tick d) a) (hd : d ≤ cap) :
    Slice b X d (fun u => a () (u, X)) := by
  refine Hull.mem (show atom b X d _ from ⟨a, ha, rfl⟩) ?_
  intro _
  exact LiftsOn.comp ((own.stable hd).lifts ha ()) (.pair .id (.const X)) (fun _ _ => trivial)

theorem raise (hf : Slice b X d f) {n} (le : d ≤ n) (hn : n ≤ cap) : Slice b X n f :=
  Hull.mono hf (fun _ ⟨a, ha, e⟩ => ⟨a, own.raise le hn ha, e⟩)

theorem const (c : KC) : Slice b X 0 (fun _ => c) := by
  have h : Slice b X 0 (fun _ => 1) := basic own own.sound.one (Nat.zero_le cap)
  simpa only [mul_one] using mul_left c h

variable [HullTheory]

theorem mul (hf : Slice b X d f) {n} (hg : Slice b X n g)
    (le : d + n ≤ cap) : Slice b X (d + n) (fun z => f z * g z) := by
  refine Hull.mul hf hg ?_
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ _ _
  exact basic own (own.sound.mul (by change MI.size (tick (d + n)) ≤ _; rwa [tick_size]) hu hv) le

theorem grade : Grade (fun d f => d ≤ cap → Slice b X d (fun a => KC.ofK (f a))) where
  const c _ := const own _
  raise hf le hm := raise own (hf (le.trans hm)) le hm
  add hf hg hd := by
    simp only [KC.ofK_add]
    exact add (hf hd) (hg hd)
  sub hf hg hd := by
    simp only [KC.ofK_sub]
    exact sub (hf hd) (hg hd)
  mul hf hg hd := by
    simp only [KC.ofK_mul]
    exact mul own (hf (by omega)) (hg (by omega)) hd

/-- Finite probing of the sky-dependent Hamiltonian on ledger slices. -/
theorem tune (δ k q : K) {H : Sky → K → K}
    (h : ∀ i, Slice b X d (fun a => KC.ofK (H a (Probe.node δ q i))))
    {n} (hn : d*(n + 1)^n ≤ cap) :
    Slice b X (d*(n + 1)^n) (fun a => KC.ofK (Probe.tune δ n k q (H a))) :=
  (grade own).tune δ ((grade own).const k) ((grade own).const q)
    (fun i _ => h i) n hn

end

variable [HullTheory]

/-- Through axis tests. -/
theorem eq (hf : Slice b X d f) {u v : Sky}
    (h : ∀ a, b (tick d) a → a () (u, X) = a () (v, X)) :
    f u = f v :=
  (Hull.elim hf (Hull.stable_eqAt () u () v)
    (fun _ ⟨a, ha, e⟩ hg => ⟨hg, by rw [e]; exact h _ ha⟩)).2

end Slice
/-! ## Tint

The backdrop factors, even without a constancy assumption, can be
used directly for arc tests. Have approximation on exact-price-zero
momenta.
-/

abbrev RayPt := K4 × K4
abbrev Back := Set (Sky → RayPt → KC)
abbrev Ham := Sky → RayPt → K

def swatch (back : Back) (π : Sky → Sky) (b : Ledger) (d : ℕ)
    (g : Unit → Sky × RayPt → KC) : Prop :=
  ∃ q ∈ back, ∃ f, b (tick d) f ∧ g = fun i z => q (π z.1) z.2 * f i (z.1, z.2.1)

/-- Scalar Hamiltonian eligible for tape testing jointly with a
backdrop factor. -/
def Tint (back : Back) (π : Sky → Sky) (b : Ledger) (d : ℕ) (H : Ham) : Prop :=
  ∀ p, ∃ g, Hull (swatch back π b d) g ∧
    ∀ a z, ExactPrice 0 z.2 → Price p (KC.ofK (H a z) - g () (a, z))

namespace Tint

variable {back : Back} {π : Sky → Sky} {b : Ledger} {d : ℕ} {H : Ham}

variable [HullTheory]

theorem arc (t : Tint back π b d H) {a : K → Sky} {z : K → RayPt}
    (ha : Arc a) (hz : Arc z)
    (hp : ∀ τ ∈ delta, ExactPrice 0 (z τ).2)
    (hb : ∀ q ∈ back, Arc (fun τ => q (π (a τ)) (z τ)))
    (hf : ∀ f, b (tick d) f → Arc (fun τ => f () (a τ, (z τ).1))) :
    Arc (fun τ => H (a τ) (z τ)) := by
  refine arc_of_approx fun r hr p => ?_
  obtain ⟨g, hg, h⟩ := t p
  refine ⟨_, (Hull.elim hg (Hull.stable_arc () (ha.pair hz)) ?_).2.re,?_⟩
  · rintro _ ⟨q, hq, f, he, rfl⟩ hh
    exact ⟨hh, (hb _ hq).mul (hf _ he)⟩
  · intro τ ht
    have v := (h (a τ) (z τ) (hp τ (ht.high hr))).re
    rwa [KC.sub_re, KC.ofK_re] at v

/-- When the backdrop factors are constant in sky at a query point. -/
theorem slice {cap s} {w : Wind s}
    (t : Tint back π b d H) (own : b.Owns w π cap) (hd : d ≤ cap)
    {z : RayPt} (hz : ExactPrice 0 z.2)
    (hb : ∀ q ∈ back, ∀ a, q (π a) z = q (π 0) z) :
    Slice b z.1 d (fun a => KC.ofK (H a z)) := by
  refine Hull.stable.approx fun _ p _ => ?_
  obtain ⟨g, hg, h⟩ := t p
  refine ⟨fun _ a => g () (a,z), ?_, fun _ _ a _ => (h _ _ hz).sub_symm⟩
  refine Hull.mapElim hg Hull.stable
    (Hull.normal_pull (fun _ => ()) (fun _ => LiftsOn.id.pair (.const z))) ?_
  rintro _ ⟨q, hq, f, hf, rfl⟩ _
  have eq : (fun _ : Unit => fun a => q (π a) z * f () (a, z.1)) =
      fun _ a => q (π 0) z * f () (a, z.1) := by
    funext _ a; rw [hb q hq a]
  exact eq.symm ▸ Slice.mul_left (q (π 0) z) (Slice.basic (X := z.1) own hf hd)

end Tint

/-! ## Turning the pilot probes

Geometry facts to compare unit probes in the comoving chart and at
rest sky. The Euclidean normalization and slope of the pilot are
unchanged by the orthogonal turns.
-/

open Plate T.Glide
open scoped Matrix

/-- Sky acting on a plate point. -/
def yaw (a : Sky) (z : Pt K) := Plate.shift (a 0) (Plate.rot (a 1) z)

/-- Spatial momentum part. -/
def swing (a : Sky) (p : KV 3) := ksp (AxK.rot (a 1) (ktx 0 p))

open Rotate.Iso

theorem turn_rotM (a : Sky) : AxK.rotM (a 1) = a.turn.m := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem turn_pos (a : Sky) (x : K4) :
    a.turn.pos x = AxK.shiftT (a 0) (AxK.rot (a 1) x) := by
  rw [Sky.turn, pos_az]
  funext i; fin_cases i <;> rfl

theorem yaw_eq (a : Sky) (z : Pt K) : yaw a z = (a.turn.pos z.1, swing a z.2) := by
  have e (t) (x) : AxK.shiftT t x = x + Pi.single 0 t := by
    funext i
    cases i using Fin.cases <;> simp [AxK.shiftT, ktx, ksp]
  rw [turn_pos, e]; rfl

theorem ktx_swing (a : Sky) (t) (p) :
    ktx t (swing a p) = a.turn.m *ᵥ ktx t p := by
  rw [Sky.turn, m_az, azMat_mulVec]
  funext i; fin_cases i <;> rfl

theorem turn_time (a : Sky) (x : K4) : (a.turn.m *ᵥ x) 0 = x 0 := by
  rw [Sky.turn, m_az, azMat_mulVec]; rfl

theorem turn_dot (a : Sky) (x y : K4) :
    (a.turn.m *ᵥ x) ⬝ᵥ (a.turn.m *ᵥ y) = x ⬝ᵥ y := by
  rw [← Matrix.vecMul_transpose a.turn.m x, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, a.turn.orth, Matrix.one_mulVec]

theorem ktx_dot (p q : KV 3) : ktx 0 p ⬝ᵥ ktx 0 q = p ⬝ᵥ q := by
  simp [ktx, dotProduct, Fin.sum_univ_succ]

theorem swing_dot (a : Sky) (p q : KV 3) :
    swing a p ⬝ᵥ swing a q = p ⬝ᵥ q := by
  rw [← ktx_dot, ktx_swing, ktx_swing, turn_dot, ktx_dot]

theorem swing_smul (a : Sky) (s : K) (p : KV 3) :
    swing a (s • p) = s • swing a p := by
  rw [← ksp_ktx (s * 0) (swing a (s • p)), ktx_swing, ktx_smul, Matrix.mulVec_smul,
    ← ktx_swing, ksp_smul, ksp_ktx]

section

/-- Pilot slope. The quad convention is unhalved. -/
def tilt (g : KMat 4 4) (p : KV 3) :=
  -2 * (g⁻¹ *ᵥ ktx (-OpticK.root g p) p) 0

variable {a : Sky} {g g' : KMat 4 4} (h : g' = a.turn.m * g * a.turn.mᵀ)
include h

theorem turn_inv_vec (x : K4) :
    g'⁻¹ *ᵥ (a.turn.m *ᵥ x) = a.turn.m *ᵥ (g⁻¹ *ᵥ x) := by
  rw [h, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv a.turn.orth, Matrix.inv_eq_left_inv a.turn.orth',
    Matrix.mulVec_mulVec, mul_assoc, mul_assoc, a.turn.orth, mul_one,
    ← Matrix.mulVec_mulVec]

theorem turn_inv_zero : g'⁻¹ 0 0 = g⁻¹ 0 0 := by
  have hs : a.turn.m *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [Sky.turn, m_az, Matrix.mulVec_single_one]
    funext i; fin_cases i <;> rfl
  have hv := congrFun (turn_inv_vec h (Pi.single 0 1)) 0
  rw [hs, turn_time, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hv
  exact hv

theorem turn_root (p : KV 3) : OpticK.root g' (swing a p) = OpticK.root g p := by
  simp only [OpticK.root, ktx_swing, turn_inv_vec h, turn_inv_zero h, turn_time]
  rw [turn_dot]

theorem turn_tilt (p : KV 3) : tilt g' (swing a p) = tilt g p := by
  rw [tilt, turn_root h, ktx_swing, turn_inv_vec h, turn_time]; rfl

end

theorem turn_gCart {b : Spine K} {w} (h : b.Regular w)
    {x} (hx : x ∈ b.tube) (a : Sky) :
    b.gCart (a.turn.pos x) = a.turn.m * b.gCart x * a.turn.mᵀ := by
  have hx' : AxK.rot (a 1) x ∈ b.tube := by
    show b.Wide _
    rwa [h.pitch_rot]
  rw [turn_pos, (h.toric hx').time _, (h.toric hx).axial, turn_rotM]

/-! ## Unit spatial normalization -/

def mag (p : KV 3) := K.sqrt (p ⬝ᵥ p)
def dir (p : KV 3) := (mag p)⁻¹ • p

variable {p : KV 3} {s : K} {r : ℝ}

theorem dot_nonneg (p : KV 3) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem mag_sq (p) : mag p ^ 2 = p ⬝ᵥ p :=
  K.sq_sqrt (dot_nonneg _)

theorem le_mag (p i) : |p i| ≤ |mag p| := by
  rw [← sq_le_sq, mag_sq, sq]
  exact Finset.single_le_sum (f := fun j => p j * p j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

theorem mag_pos (hp : p ≠ 0) : 0 < mag p := by
  refine lt_of_le_of_ne (K.sqrt_nonneg _) (fun h => hp ?_)
  funext i
  simpa only [← (show (0:K) = mag p from h), abs_zero, abs_nonpos_iff, Pi.zero_apply] using
    le_mag p i

theorem mag_exact (hp : ExactPrice r p) : ExactPrice r (mag p) := by
  refine ⟨?_, fun h => hp.low (high_pi_iff.mpr fun i => h.of_abs_le (le_mag p i))⟩
  have h : Price (r + r) (p ⬝ᵥ p) :=
    Price.sum (fun i _ => (hp.price.apply i).mul (hp.price.apply i))
  simpa only [mag, add_self_div_two] using h.sqrt

theorem mag_one (h : p ⬝ᵥ p = 1) : mag p = 1 := by rw [mag, h, K.sqrt_one]

theorem dir_unit (hp : p ≠ 0) : dir p ⬝ᵥ dir p = 1 := by
  rw [dir, smul_dotProduct, dotProduct_smul, ← mag_sq, smul_eq_mul, smul_eq_mul, sq,
    inv_mul_cancel_left₀ (mag_pos hp).ne', inv_mul_cancel₀ (mag_pos hp).ne']

theorem dir_self (h : p ⬝ᵥ p = 1) : dir p = p := by rw [dir, mag_one h, inv_one, one_smul]

theorem mag_dir_smul (hp : p ≠ 0) : mag p • dir p = p :=
  smul_inv_smul₀ (mag_pos hp).ne' _

theorem mag_swing (a p) : mag (swing a p) = mag p := by rw [mag, swing_dot]; rfl

theorem dir_swing (a p) : dir (swing a p) = swing a (dir p) := by
  rw [dir, mag_swing, ← swing_smul]; rfl

theorem mag_smul (hs : 0 ≤ s) (p) : mag (s • p) = s * mag p := by
  rw [mag, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, K.sqrt_mul (sq_nonneg _), K.sqrt_sq hs]
  rfl

theorem dir_smul (hs : 0 < s) (p) : dir (s • p) = dir p := by
  rw [dir, mag_smul hs.le, mul_inv_rev, mul_smul, inv_smul_smul₀ hs.ne']
  rfl

variable {X R : Type} [Reps X R] {U : Set X}

theorem lifts_mag {f} (hf : LiftsOn f U) : LiftsOn (fun x => mag (f x)) U :=
  (LiftsOn.sum (f := fun i x => f x i * f x i) (fun i _ => (hf.apply i).mul (hf.apply i))).sqrt

theorem lifts_dir {f} (hf : LiftsOn f U) (hne : ∀ x ∈ U, f x ≠ 0) :
    LiftsOn (fun x => dir (f x)) U :=
  ((lifts_mag hf).inv (fun x h => (mag_pos (hne x h)).ne')).smul hf

theorem dot_exact (hp : ExactPrice r p) : ExactPrice (r + r) (p ⬝ᵥ p) := by
  rw [← mag_sq, sq]; exact (mag_exact hp).mul (mag_exact hp)

theorem arc_mag [ElemTheory] {f} (hf : Arc f) (he : ∀ t ∈ delta, ExactPrice r (f t)) :
    Arc (fun t => mag (f t)) :=
  (Arc.sum (f := fun t i => f t i * f t i)
    (fun i _ => (hf.apply i).mul (hf.apply i))).sqrt
      (dot_exact (he 0 High.zero)).low
      (fun t h => (dot_exact (he t h)).price.sub (dot_exact (he 0 High.zero)).price)

theorem arc_dir [ArcTheory] [ElemTheory] {f} (hf : Arc f) (he : ∀ t ∈ delta, ExactPrice r (f t)) :
    Arc (fun t => dir (f t)) :=
  ((arc_mag hf he).inv (fun t h => (mag_exact (he t h)).price)
    (mag_exact (he 0 High.zero)).low).smul hf

omit [Zoom] in
theorem exact_disc {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x y : A} (hx : ExactPrice r x) (hy : y ∈ disc r x) : ExactPrice r y :=
  add_sub_cancel x y ▸ hx.add hy

theorem unit_exact (hp : p ⬝ᵥ p = 1) : ExactPrice 0 p := by
  have hm : Price 0 (mag p) := mag_one hp ▸ Price.one
  have hx : Price 0 p := price_pi_iff.mpr (fun i => hm.of_abs_le (le_mag p i))
  refine ⟨hx, fun h => (ExactPrice.one (A := K)).low ?_⟩
  rw [← hp]
  exact High.sum (fun i _ => by
    simpa only [zero_add] using (hx.apply i).mul_high (high_pi_iff.mp h i))

theorem dir_exact (hp : p ≠ 0) : ExactPrice 0 (dir p) := unit_exact (dir_unit hp)

theorem high_dir [ArcTheory] [ElemTheory] (hp : ExactPrice r p) {b} (hb : 0 ≤ b)
    {p'} (h : High (b + r) (p' - p)) :
    High b (dir p' - dir p) := by
  have hd : Hol dir (disc r p) :=
    fun _ hf he => arc_dir hf (fun _ ht => exact_disc hp (he ht))
  simpa only [zero_add, add_sub_cancel_right] using hd.high_sub_disc
    (fun _ hx => (dir_exact (exact_disc hp hx).ne_zero).price)
    (h.mono (le_add_of_nonneg_left hb)) (by simp) h

/-! ## Pilot operations -/

theorem exact_ktx {t} (ht : Price r t) (hp : ExactPrice r p) :
    ExactPrice r (ktx t p) :=
  ⟨ht.ktx hp.price, fun h => hp.low (by simpa only [ksp_ktx] using High.ksp h)⟩

theorem lifts_ktx {f : X → K} {p : X → KV 3}
    (hf : LiftsOn f U) (hp : LiftsOn p U) :
    LiftsOn (fun x => ktx (f x) (p x)) U := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [ktx, Fin.cons_zero] using hf
  | succ i => simpa only [ktx, Fin.cons_succ] using hp.apply i

theorem lifts_root {g : X → KMat 4 4} {p : X → KV 3}
    (hg : LiftsOn (fun x => (g x)⁻¹) U) (h : ∀ x ∈ U, Healthy (g x)) (hp : LiftsOn p U) :
    LiftsOn (fun x => OpticK.root (g x) (p x)) U := by
  have ht := lifts_ktx (LiftsOn.const 0) hp
  have hv := hg.mulVec ht
  have ha := hg.entry 0 0
  have hb := hv.apply 0
  refine .div (hb.sub ((hb.pow 2).sub (ha.mul ?_)).sqrt) ha (fun x hx => (h x hx).time_neg.ne)
  exact LiftsOn.sum (f := fun i x => _ * _) (fun i _ => (ht.apply i).mul (hv.apply i))

theorem lifts_tilt {g : X → KMat 4 4} {p : X → KV 3}
    (hg : LiftsOn (fun x => (g x)⁻¹) U) (h : ∀ x ∈ U, Healthy (g x)) (hp : LiftsOn p U) :
    LiftsOn (fun x => tilt (g x) (p x)) U :=
  .mul (.const _) ((hg.mulVec (lifts_ktx (lifts_root hg h hp).neg hp)).apply 0)

theorem arc_tilt {g : K → KMat 4 4} {p : K → KV 3}
    (hg : Arc (fun x => (g x)⁻¹)) (hp : Arc p)
    (hr : Arc (fun x => OpticK.root (g x) (p x))) :
    Arc (fun x => tilt (g x) (p x)) :=
  .mul (.const _) (by
    simp only [Matrix.mulVec, dotProduct]
    exact .sum fun i _ => (hg.entry 0 i).mul ((hr.neg.ktx hp).apply i))

/-! ## Pilot scalar quadratic -/

variable {g g' : KMat 4 4}

theorem price_quad_sub (h : Healthy g) (h' : Healthy g')
    (hg : Price r (g - g')) {u} (hu : Price 0 u) :
    Price r (quadForm g u - quadForm g' u) := by
  rw [quadForm, quadForm, ← dotProduct_sub, ← Matrix.sub_mulVec]
  have him : Price r (g⁻¹ - g'⁻¹) := by
    have h0 := (h.inv_price.mul hg.sub_symm).mul h'.inv_price
    rwa [add_zero, zero_add, mul_sub, sub_mul, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr h.det_neg.ne), one_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h'.det_neg.ne), mul_one] at h0
  apply Price.sum
  intro i _
  simpa using (hu.apply i).mul ((him.mulVec hu).apply i)

/-- First-order coefficient is the tilt. -/
theorem quad_move (h : Healthy g) (p : KV 3) (d : K) :
    quadForm g (ktx (-(OpticK.root g p + d)) p) =
      quadForm g (ktx (-OpticK.root g p) p) + tilt g p * d + g⁻¹ 0 0 * d^2 := by
  have cross (u v : K4) : u ⬝ᵥ (g⁻¹ *ᵥ v) = v ⬝ᵥ (g⁻¹ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm.inv.eq, dotProduct_comm]
  have e (u) : ktx (-(u + d)) p = ktx (-u) p - Pi.single 0 d := by
    funext i
    cases i using Fin.cases
    · simp [ktx, sub_eq_add_neg, add_comm]
    · simp [ktx]
  rw [quadForm, e, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    cross (ktx _ _) (Pi.single 0 d), single_dotProduct, Matrix.mulVec_single, single_dotProduct]
  simp only [tilt, quadForm, Pi.smul_apply, Matrix.col_apply, op_smul_eq_smul, smul_eq_mul]
  ring

/-! ## Probing an optical Hamiltonian

An emitter has a pilot annulus, spacing and computation length.
The energy formula *normalizes* the spatial momentum before any
interpolation queries; restore homogeneity afterwards.
-/

structure Emitter where
  body : Spine K
  gap : K
  count : ℕ

namespace Emitter

variable (e : Emitter)

def pilot (z : Pt K) := OpticK.root (e.body.gCart z.1) z.2
def seed (z : Pt K) := e.pilot (z.1, dir z.2)
def current (z : Pt K) := (tilt (e.body.gCart z.1) (dir z.2))⁻¹

/-- Momentum to probe. -/
def query (i : ℕ) (z : Pt K) :=
  ktx (-Probe.node e.gap (e.seed z) i) (dir z.2)

def tuned (H : Ham) (a : Sky) (z : Pt K) :=
  Probe.tune e.gap e.count (e.current z) (e.seed z)
    (fun u => H a (z.1, ktx (-u) (dir z.2)))

/-- Energy for use on a plate. -/
def energy (H : Ham) (a : Sky) (z : Pt K) : K :=
  mag z.2 * e.tuned H a z

def rises (d : ℕ) := d * (e.count + 1)^e.count

theorem tuned_zoom (H a) (hs : 0 < s) (z) : e.tuned H a (zoom s z) = e.tuned H a z := by
  simp only [tuned, current, seed, zoom, dir_smul hs]

theorem conic (H a) : Conic (e.energy H a) := by
  intro z _ s hs
  rw [energy, tuned_zoom _ _ _ hs, zoom, energy]
  simp only [mag_smul hs.le, mul_assoc]

theorem energy_of_unit (H a) {z} (hu : z.2 ⬝ᵥ z.2 = 1) :
    e.energy H a z =
      Probe.tune e.gap e.count (tilt (e.body.gCart z.1) z.2)⁻¹ (e.pilot z)
        (fun u => H a (z.1, ktx (-u) z.2)) := by
  simp only [energy, mag_one hu, one_mul, tuned, current, seed, dir_self hu]

section
variable {H H' : Ham} {a b : Sky} {z : Pt K}

theorem energy_congr (h : ∀ i,
    H a (z.1, e.query i z) = H' b (z.1, e.query i z)) :
    e.energy H a z = e.energy H' b z :=
  congrArg (mag z.2 * ·) (Probe.tune_congr h _)

theorem energy_turn {w} (hr : e.body.Regular w) (hx : z.1 ∈ e.body.tube)
    {c : Sky} (h : ∀ i,
      H a (z.1, e.query i z) = H' b (c.turn.pos z.1, c.turn.m *ᵥ e.query i z)) :
    e.energy H a z = e.energy H' b (yaw c z) := by
  have hg := turn_gCart hr hx c
  simp only [energy, yaw_eq, mag_swing, tuned, current, seed, pilot, dir_swing,
    turn_root hg, turn_tilt hg, ktx_swing]
  exact congrArg _ (Probe.tune_congr h _)

end

/-- Grade bookkeeping for the energy on a test family of
sky-spacetime-momentum points. -/
theorem payload {A : Type} {P : ℕ → (A → K) → Prop} (G : Grade P)
    {a : A → Sky} {z : A → Pt K} {d : ℕ} {H : A → Ham}
    (hm : P 0 (fun x => mag (z x).2))
    (hc : P 0 (fun x => e.current (z x)))
    (hs : P 0 (fun x => e.seed (z x)))
    (hq : ∀ i, P d (fun x => (H x) (a x) ((z x).1, e.query i (z x)))) :
    P (e.rises d) (fun x => e.energy (H x) (a x) (z x)) :=
  G.cmul hm (G.tune _ hc hs hq _)

theorem slice [HullTheory] {cap s} {w : Wind s} {π b} (own : Ledger.Owns b w π cap)
    {d} {H : Ham} {z : Pt K} (hd : e.rises d ≤ cap)
    (h : ∀ i, Slice b z.1 d (fun a => KC.ofK (H a (z.1, e.query i z)))) :
    Slice b z.1 (e.rises d) (fun a => KC.ofK (e.energy H a z)) :=
  e.payload (Slice.grade own) ((Slice.grade own).const _)
    ((Slice.grade own).const _) ((Slice.grade own).const _) (fun i _ => h i) hd

theorem arc_query {z : K → Pt K} (hs : Arc (fun t => e.seed (z t)))
    (hp : Arc (fun t => dir (z t).2)) (i) : Arc (fun t => e.query i (z t)) :=
  (hs.add (.const _)).neg.ktx hp

theorem arc_energy {a : K → Sky} {z : K → Pt K} {H : K → Ham}
    (hm : Arc (fun t => mag (z t).2)) (hc : Arc (fun t => e.current (z t)))
    (hs : Arc (fun t => e.seed (z t)))
    (hq : ∀ i, Arc (fun t => (H t) (a t) ((z t).1, e.query i (z t)))) :
    Arc (fun t => e.energy (H t) (a t) (z t)) :=
  hm.mul (Probe.arc_tune _ hc hs hq _)

section
variable {w} (hr : e.body.Regular w) {a : X → Sky} {z : X → Pt K}
  (lz : LiftsOn z U) (hz : ∀ x ∈ U, z x ∈ slit)
  (hx : ∀ x ∈ U, (z x).1 ∈ e.body.tube)
  (hh : ∀ x ∈ U, Healthy (e.body.gCart (z x).1))
include hr lz hx hh

theorem lifts_pilot : LiftsOn (fun x => e.pilot (z x)) U :=
  lifts_root (hr.cart_inv_reg.lifts.comp lz.fst (fun x => hx x)) hh lz.snd

include hz

theorem lifts_seed : LiftsOn (fun x => e.seed (z x)) U :=
  e.lifts_pilot hr (lz.fst.pair (lifts_dir lz.snd hz)) hx hh

theorem lifts_query (i) : LiftsOn (fun x => e.query i (z x)) U :=
  lifts_ktx ((e.lifts_seed hr lz hz hx hh).add (.const _)).neg (lifts_dir lz.snd hz)

theorem lifts_energy {H : X → Ham}
    (ht : ∀ x ∈ U, tilt (e.body.gCart (z x).1) (dir (z x).2) ≠ 0)
    (hq : ∀ i, LiftsOn (fun x => (H x) (a x) ((z x).1, e.query i (z x))) U)
    : LiftsOn (fun x => e.energy (H x) (a x) (z x)) U := by
  have lt := lifts_tilt (hr.cart_inv_reg.lifts.comp lz.fst (fun x => hx x)) hh
    (lifts_dir lz.snd hz)
  exact (lifts_mag lz.snd).mul
    (Probe.liftsOn_tune _ (lt.inv ht) (e.lifts_seed hr lz hz hx hh) hq _)

end

/-! ## Price estimate from any exact shell root -/

theorem price_shift (gg : Healthy g)
    (quad : quadForm g (ktx (-OpticK.root g p) p) = 0)
    (te : ExactPrice 0 (tilt g p))
    {u d : K} (hd : Price r d)
    (h : Price (2*r) (u - quadForm g (ktx (-(OpticK.root g p + d)) p))) :
    Price (2*r) (d - (tilt g p)⁻¹ * u) := by
  rw [quad_move gg, quad, zero_add] at h
  have h0 : Price (2*r) (g⁻¹ 0 0 * d^2) := by
    simpa using (price_matrix_iff.mp gg.inv_price 0 0).mul (hd.pow 2)
  have h1 := h.add h0
  rw [← sub_sub, sub_add_cancel] at h1
  have h2 := te.inv.price.mul h1.sub_symm
  rwa [neg_zero, zero_add, mul_sub, inv_mul_cancel_left₀ te.ne_zero] at h2

theorem energy_root [ArcTheory] {z : Pt K} (hz : z.2 ⬝ᵥ z.2 = 1)
    (gg : Healthy (e.body.gCart z.1))
    (pr : Price 0 (e.pilot z))
    (quad : quadForm (e.body.gCart z.1) (ktx (-e.pilot z) z.2) = 0)
    (te : ExactPrice 0 (tilt (e.body.gCart z.1) z.2))
    (rpos : 0 < r) (gap : ExactPrice r e.gap)
    {H : Ham} {a}
    (paid : ∀ p : K4, ExactPrice 0 p →
      Price (2*r) (H a (z.1, p) - quadForm (e.body.gCart z.1) p))
    (arc : Arc (fun t => H a (z.1, ktx (-(e.pilot z + e.gap*t)) z.2)))
    {u} (zero : H a (z.1, ktx (-u) z.2) = 0) (near : High r (u - e.pilot z)) :
    Price ((e.count + 2)*r) (u - e.energy H a z) := by
  rw [energy_of_unit _ _ _ hz]
  refine Probe.price_tune rpos gap zero near arc (fun t ht => ?_) _
  have hd : Price r (e.gap*t) := by simpa using gap.price.mul (High.price ht)
  exact price_shift gg quad te hd
    (paid _ (exact_ktx (pr.add (hd.mono rpos.le)).neg (unit_exact hz)))

end Emitter
end ProbeKits

/-! ## Shared energy for the wallet stages

Analytic interface. We need prescribed sky behavior, prices, and the
tint clause. The source is the keep-terms Hamiltonian of an actual
cabinet. We don't need a single ledger shared by all calls.

Work over the annulus of a purse, with current and next year's
slots. Several prices written with this year's slots multiplied by
the next year's front factor.
-/

open D Plate T.Glide
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

abbrev tab (r : Purse) (q : ℚ) : ℝ := r.z.x * (r.y.page.v q : ℝ)

abbrev toll (r : Purse) : ℝ := r.z.x * (r.y.page.v 241.8 : ℝ)⁻¹

def beacon (r : Purse) : Emitter where
  body := r.h.ann.toSpine
  gap := mon (tab r 220)
  count := r.y.page.v 241.12

/-- Ready-to-use energy formula in a purse. -/
abbrev Energy (r : Purse) := (beacon r).energy

def bed (r : Purse) (w : Wind r.active) (a : Sky) (x : K4) : KMat 4 4 :=
  Matrix.of fun i j => (w.metric a x i j).re

/-- In range of the pilot at a point. -/
structure Vest (r : Purse) (w : Wind r.active) (a : Sky) (x : K4) : Prop where
  tube : x ∈ r.h.ann.tube
  price : Price (tab r 222) (bed r w a x - r.h.ann.gCart x)

/-- Issue on a projected sky. `H` is tested at **all** skies and
should use the wind taken at `c.project a`. -/
structure Flight (r : Purse) (w : Wind r.active) (c : Cadence) (back : Back) (H : Ham) : Prop where
  regular : r.h.ann.toSpine.Regular (toll r)
  healthy (a x) : Healthy (bed r w (c.project a) x)
  paid (a) (z : RayPt) : ExactPrice 0 z.2 → Price (tab r 233)
    (H a z - quadForm (bed r w (c.project a) z.1) z.2)
  liftsOn : LiftsOn (Function.uncurry H) {p | ExactPrice 0 p.2.2}
  angles (a) (z : RayPt) : ExactPrice 0 z.2 → Hol (H a) (disc (r.width 195) z)
  roof (a) (z : Pt K) : (z.2 ⬝ᵥ z.2 = 1) → ∃ u,
    H a (z.1, ktx (-u) z.2) = 0 ∧
    Price (tab r 233) (u - OpticK.root (bed r w (c.project a) z.1) z.2) ∧
    (a = 0 → u = r.graph .surrogate w z)
  turns (a b) (z : RayPt) : ExactPrice 0 z.2 →
    H (still a + b) z = H b (a.turn.pos z.1, a.turn.m *ᵥ z.2)
  repeats {d} : Beat c r.y.time r.h.mz d → ∀ a (z : RayPt), ExactPrice 0 z.2 →
    H (d + a) z = H a z
  tint (b : Ledger) : b.Owns w c.project r.active.cap →
    Tint back c.project b r.active.cap H
  backdrop (q) : q ∈ back → ∀ a (z : RayPt), ExactPrice 0 z.2 →
    Hol (Function.uncurry q) (disc (r.width 72) (a, z))

def Mission (r : Purse) (back : Back) : Prop :=
  ∀ ⦃t c w⦄, r.Ready t c w → ∃ H, Flight r w c back H

omit [Request] [Design] [Forecast] in
theorem tilt_exact [Silo.Warden.LowTheory] {g : KMat 4 4} (hg : Healthy g)
    {p} (hp : ExactPrice 0 p) :
    ExactPrice 0 (tilt g p) := by
  have h : ExactPrice 0 (-2 : K) := by
    simpa only [map_neg, map_ofNat] using ExactPrice.real (c := -2) (by norm_num)
  simpa only [tilt, add_zero] using h.mul (hg.root_transverse_exact hp)

variable {r : Purse} {c : Cadence} {w : Wind r.active} {back : Back} {H : Ham}
variable {a : Sky} {x : K4} {z : Pt K}

theorem rises_bound (r : Purse) (d : ℕ) :
    (beacon r).rises d ≤ d * r.y.page.v 241.13 := by
  apply Nat.mul_le_mul_left
  change (r.y.page.v 241.12 + 1)^_ ≤ _
  have m : Menu.Valid 241.125 := by norm_num [Menu.Valid, Slot.Valid]; decide
  have h : r.y.page.v 241.12 < r.y.page.v 241.125 := by eprice []
  refine le_trans ?_ ((Slot.pow_step (r.y.page.v 241.125)).le.trans
    (Menu.step _ m (by norm_num [Menu.Valid, Slot.Valid]; decide) (by norm_num)))
  exact (Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h) (Nat.le_add_right_of_le h.le))

namespace Flight

variable [Silo.Warden.LowTheory] (f : Flight r w c back H)
include f

theorem pilot_body (hx : Vest r w (c.project a) x) : Healthy (r.h.ann.gCart x) :=
  (f.healthy a x).transfer (f.regular.cart_symm hx.tube)
    (hx.price.sub_symm.high (by eprice [r.z.pos]))

theorem pilot_price (hx : Vest r w (c.project a) z.1) (hp : z ∈ band) :
    ExactPrice 0 ((beacon r).pilot z) :=
  (f.pilot_body hx).root_exact hp

theorem query_exact (hx : Vest r w (c.project a) z.1) (hz : z ∈ slit) (i) :
    ExactPrice 0 ((beacon r).query i z) := by
  have hp := dir_exact hz
  have hg : Price 0 (beacon r).gap :=
    (ExactPrice.mon _).price.mono (by eprice [r.z.pos])
  refine exact_ktx (.neg (.add ((f.pilot_body hx).root_exact hp).price ?_)) hp
  simpa using hg.mul ((Price.natCast (A := K) i).mul hg)

theorem lifts_energy :
    LiftsOn (Function.uncurry (Energy r H))
      {p | Vest r w (c.project p.1) p.2.1 ∧ p.2 ∈ slit} := by
  refine (beacon r).lifts_energy f.regular LiftsOn.id.snd
    (fun _ h => h.2) (fun _ h => h.1.tube) (fun _ h => f.pilot_body h.1) ?_ ?_
  · exact fun _ h => (tilt_exact (f.pilot_body h.1) (dir_exact h.2)).ne_zero
  · intro i
    refine f.liftsOn.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair ?_))
      (fun _ h => f.query_exact h.1 h.2 _)
    exact (beacon r).lifts_query f.regular LiftsOn.id.snd
      (fun _ h => h.2) (fun _ h => h.1.tube) (fun _ h => f.pilot_body h.1) _

theorem turn (hx : Vest r w (c.project a) z.1) (hz : z ∈ slit) (u v : Sky) :
    Energy r H (still u + v) z = Energy r H v (yaw u z) :=
  (beacon r).energy_turn f.regular hx.tube
    (fun i => f.turns _ _ _ (f.query_exact hx hz i))

theorem beat (hx : Vest r w (c.project a) z.1) (hz : z ∈ slit)
    {d} (hd : Beat c r.y.time r.h.mz d) (b) :
    Energy r H (d + b) z = Energy r H b z :=
  (beacon r).energy_congr
    (fun i => f.repeats hd _ _ (f.query_exact hx hz i))

/-! ### Price on unit probes -/

variable [ArcTheory]

theorem comparison (hx : Vest r w (c.project a) z.1) (hu : z.2 ⬝ᵥ z.2 = 1) :
    let u := OpticK.root (bed r w (c.project a) z.1) z.2
    Price (tab r 233) (Energy r H a z - u) ∧
      (a = 0 → Price (tab r 241.10) (Energy r H a z - r.graph .surrogate w z)) := by
  have pg := f.pilot_body hx
  have bg := f.healthy a z.1
  have hp := unit_exact hu
  have pp := (pg.root_exact hp).price
  obtain ⟨u, h0, p, g⟩ := f.roof a z hu
  have he : Price (tab r 241.10) (Energy r H a z - u) := by
    refine Price.sub_symm (Price.mono ((beacon r).energy_root hu pg pp (pg.root_quad _)
      (tilt_exact pg hp) (r := tab r 220) (by eprice [r.z.pos]) (ExactPrice.mon _) ?_ ?_
      h0 ?_) ?_)
    · intro p hp
      have h := (f.paid a (z.1, p) hp).mono (show tab r 222 ≤ _ by eprice [r.z.pos])
      exact (h.sub_trans (price_quad_sub bg pg hx.price hp.price)).mono (by eprice [r.z.pos])
    · refine f.angles a (z.1, ktx (-(beacon r).pilot z) z.2) (exact_ktx pp.neg hp)
        (.pair (.const _) (.ktx (.neg (.add (.const _) (.mul (.const _) .id))) (.const _)))
        (fun t ht => ?_)
      simp only [disc, Set.mem_ofPred_eq, Prod.mk_sub_mk, sub_self, high_prod_iff,
        ← ktx_sub, neg_sub_neg, sub_add_cancel_left]
      have d : Price (r.width 195) (beacon r).gap :=
        (ExactPrice.mon _).price.mono (by eprice [r.z.pos])
      have h := d.mul_high ht
      rw [add_zero] at h
      exact ⟨High.zero, h.neg.ktx High.zero⟩
    · have h := (p.mono (show tab r 222 ≤ _ by eprice [r.z.pos])).sub_trans
        (pg.root_lip bg hp hx.price)
      exact h.high (by eprice [r.z.pos])
    · change _ ≤ ((r.y.page.v 241.12 : ℝ) + 2) * _
      eprice [r.z.pos]
  exact ⟨(he.mono (by eprice [r.z.pos])).sub_trans p, fun h => g h ▸ he⟩

/-- Through the top wallet fees at once. -/
theorem fee (hx : Vest r w 0 z.1) (hu : z.2 ⬝ᵥ z.2 = 1) :
    Price (tab r 241.10) (Energy r H 0 z - r.graph .surrogate w z) :=
  (f.comparison (a := 0) (by rwa [Cadence.project_zero]) hu).2 rfl

theorem price_unit (hx : Vest r w (c.project a) z.1) (hu : z.2 ⬝ᵥ z.2 = 1)
    {p} (cap : p ≤ tab r 233)
    (hp : Price p (bed r w (c.project a) z.1 - r.h.ann.gCart z.1)) :
    Price p (Energy r H a z - (beacon r).pilot z) :=
  ((f.comparison hx hu).1.mono cap).sub_trans <|
    (f.pilot_body hx).root_lip (f.healthy ..) (unit_exact hu) hp

/-- Improved closeness if the metric is closer to the pilot. -/
theorem price (hx : Vest r w (c.project a) z.1)
    {s} (hz : ExactPrice s z.2)
    {p} (cap : p ≤ tab r 233)
    (hp : Price p (bed r w (c.project a) z.1 - r.h.ann.gCart z.1)) :
    Price (p + s) (Energy r H a z - (beacon r).pilot z) := by
  let u : Pt K := (z.1, dir z.2)
  have hu : u.2 ⬝ᵥ u.2 = 1 := dir_unit hz.ne_zero
  have e : z = zoom (mag z.2) u := Prod.ext rfl (mag_dir_smul hz.ne_zero).symm
  have mp := mag_pos hz.ne_zero
  rw [Energy, e, (beacon r).conic H a (unit_exact hu).ne_zero mp]
  have ep : (beacon r).pilot (zoom (mag z.2) u) = mag z.2 * (beacon r).pilot u :=
    (f.pilot_body hx).root_smul mp.le _
  rw [ep, ← mul_sub, add_comm]
  exact (mag_exact hz).price.mul (f.price_unit (z := u) hx hu cap hp)

theorem band_price (hx : Vest r w (c.project a) z.1) (hz : z ∈ band)
    {p} (cap : p ≤ tab r 233)
    (hp : Price p (bed r w (c.project a) z.1 - r.h.ann.gCart z.1)) :
    Price p (Energy r H a z - (beacon r).pilot z) := by
  simpa using f.price hx hz cap hp

theorem exact (hx : Vest r w (c.project a) z.1) (hz : z ∈ band) :
    ExactPrice 0 (Energy r H a z) :=
  exact_disc (f.pilot_price hx hz)
    ((f.band_price hx hz (by eprice [r.z.pos]) hx.price).high (by eprice [r.z.pos]))

end Flight

/-! ### Pilot arcs -/

/-- Test path on which we're prepared to use the pilot. -/
structure Flight.Path (r : Purse) (w : Wind r.active) (c : Cadence) (s : ℝ)
    (z : K → Pt K) : Prop where
  arc : Arc z
  reach (t) : t ∈ delta → (z t).1 ∈ disc (toll r) (z 0).1
  vest (t) : t ∈ delta → ∃ a, Vest r w (c.project a) (z t).1
  price (t) : t ∈ delta → ExactPrice s (z t).2

namespace Flight

variable [Silo.Warden.LowTheory]

variable (f : Flight r w c back H) {z : K → Pt K} {s : ℝ}
    (hz : Path r w c s z)
include f hz

theorem healthy_path {t} (ht : t ∈ delta) : Healthy (r.h.ann.gCart (z t).1) :=
  let ⟨_, h⟩ := hz.vest t ht
  f.pilot_body h

variable [ArcTheory] [ElemTheory]

theorem seed_arc : Arc (fun t => (beacon r).seed (z t)) := by
  obtain ⟨_, h⟩ := hz.vest 0 High.zero
  exact (f.regular.cart_reg.hol _ h.tube hz.arc.fst (fun _ => hz.reach _)).opticRoot
    (arc_dir hz.arc.snd hz.price) (fun _ => f.healthy_path hz)
    (fun _ ht => dir_exact (hz.price _ ht).ne_zero)

theorem query_arc (i) : Arc (fun t => (beacon r).query i (z t)) :=
  (beacon r).arc_query (f.seed_arc hz) (arc_dir hz.arc.snd hz.price) i

theorem current_arc : Arc (fun t => (beacon r).current (z t)) := by
  obtain ⟨_, h⟩ := hz.vest 0 High.zero
  have ht (t) (ht : t ∈ delta) :=
    tilt_exact (f.healthy_path hz ht) (dir_exact (hz.price _ ht).ne_zero)
  exact (arc_tilt (f.regular.cart_inv_reg.hol _ h.tube hz.arc.fst (fun _ => hz.reach _))
    (arc_dir hz.arc.snd hz.price) (f.seed_arc hz)).inv
    (fun t hu => (ht t hu).price) (ht 0 High.zero).low

theorem arc [HullTheory] {a : K → Sky} (ha : Arc a)
    {b : Ledger} (own : b.Owns w c.project r.active.cap)
    (backdrop : ∀ q ∈ back, ∀ i, Arc (fun t =>
      q (c.project (a t)) ((z t).1, (beacon r).query i (z t))))
    (tape : ∀ g, b (tick r.active.cap) g → Arc (fun t => g () (a t, (z t).1))) :
    Arc (fun t => Energy r H (a t) (z t)) := by
  refine (beacon r).arc_energy (arc_mag hz.arc.snd hz.price)
    (f.current_arc hz) (f.seed_arc hz) (fun i => ?_)
  refine (f.tint b own).arc ha (hz.arc.fst.pair (f.query_arc hz i)) ?_
    (fun _ h => backdrop _ h i) tape
  intro t ht
  obtain ⟨_, h⟩ := hz.vest t ht
  exact f.query_exact h (hz.price _ ht).ne_zero _

section
omit f hz [ElemTheory]
omit [Request] [Design] [Forecast] in
theorem root_high {g g'} (hg : Healthy g) (hg' : Healthy g')
    {p p'} (hp : ExactPrice 0 p)
    {b} (bpos : 0 ≤ b) (bg : High b (g' - g)) (bp : High b (p' - p)) :
    High b (OpticK.root g' p' - OpticK.root g p) := by
  have m : High b (OpticK.root g' p - OpticK.root g p) := by
    obtain ⟨q, hq, hgq⟩ := bg
    exact (hg.root_lip hg' hp hgq).high hq
  rw [← sub_add_sub_cancel _ (OpticK.root g' p)]
  refine High.add ?_ m
  have h : Hol (OpticK.root g') (disc 0 p) :=
    fun _ hf hm => (Arc.const _).opticRoot hf (fun _ _ => hg')
      (fun _ ht => exact_disc hp (hm ht))
  simpa using h.high_sub_disc (fun _ hx => (hg'.root_exact (exact_disc hp hx)).price)
    (bp.mono bpos) (by simp) bp

end

theorem seed_high {t} (ht : t ∈ delta)
    {b} (bpos : 0 ≤ b)
    (hx : High (b + 2*toll r) ((z t).1 - (z 0).1))
    (hp : High (b + s) ((z t).2 - (z 0).2)) :
    High b ((beacon r).seed (z t) - (beacon r).seed (z 0)) := by
  have hv := hz.price 0 High.zero
  refine root_high (f.healthy_path hz High.zero) (f.healthy_path hz ht)
    (dir_exact hv.ne_zero) bpos ?_ (high_dir hv bpos hp)
  obtain ⟨_, h⟩ := hz.vest 0 High.zero
  have e := (f.regular.cart_reg.hol _ h.tube).high_sub_disc
    (f.regular.cart_reg.val _ h.tube) (hz.reach _ ht) (by simp) hx
  rwa [show -toll r + (b + 2*toll r) - toll r = b by ring] at e

theorem query_high {t} (ht : t ∈ delta)
    {b} (bpos : 0 ≤ b)
    (hx : High (b + 2*toll r) ((z t).1 - (z 0).1))
    (hp : High (b + s) ((z t).2 - (z 0).2))
    (i) :
    High b ((beacon r).query i (z t) - (beacon r).query i (z 0)) := by
  simp only [Emitter.query, Probe.node, ← ktx_sub, neg_sub_neg, add_sub_add_right_eq_sub]
  exact (f.seed_high hz ht bpos hx hp).sub_symm.ktx (high_dir (hz.price _ High.zero) bpos hp)

end Flight

/-! ### A useful width

This part needs no aperture information about the backdrop. It
illustrates a point in the price bookkeeping. The ledger need
only propagate exactly the width asked of it; the iteration may
wish to allow slightly larger arc excursions in its momentum probes,
but they are only fed to the backdrop.
-/

section
omit [Request] [Design] [Forecast]

theorem high_project {u v : Sky} {p} (h : High p (u - v)) : High p (c.project u - c.project v) := by
  cases c
  · exact h
  · exact h
  · apply high_pi_iff.mpr
    intro i
    simp only [Cadence.project, still, Pi.sub_apply]
    split
    · rw [sub_zero]; exact High.zero
    · exact high_pi_iff.mp h i

theorem arc_project {u} (h : Arc u) : Arc (fun t => c.project (u t)) := by
  cases c
  · exact h
  · exact h
  · rw [arc_pi_iff]
    intro i
    simp only [Cadence.project, still]
    split
    · exact .const _
    · exact h.apply i

end

namespace Flight
variable [Silo.Warden.LowTheory] (f : Flight r w c back H)
include f

theorem arc75 [ArcTheory] [ElemTheory] [HullTheory]
    {z : K → Pt K} {a : K → Sky} (hz : Arc z) (ha : Arc a)
    (dz : ∀ t ∈ delta, High (r.width 75) (z t - z 0))
    (da : ∀ t ∈ delta, High (r.width 75) (a t - a 0))
    (hv : ∀ t ∈ delta, ∃ u, Vest r w (c.project u) (z t).1)
    (hp : z 0 ∈ band)
    {b : Ledger} (own : b.Owns w c.project r.active.cap)
    (tape : ∀ g, b (tick r.active.cap) g → Arc (fun t => g () (a t, (z t).1))) :
    Arc (fun t => Energy r H (a t) (z t)) := by
  have dx t h := (high_prod_iff.mp (dz t h)).1
  have dp t h := (high_prod_iff.mp (dz t h)).2
  have path : Path r w c 0 z := ⟨hz, fun t h => (dx t h).mono (by eprice [r.z.pos]), hv,
    fun t h => exact_disc hp ((dp t h).mono (by eprice [r.z.pos]))⟩
  obtain ⟨_, v⟩ := hv 0 High.zero
  refine f.arc path ha own (fun q hq i => ?_) tape
  refine f.backdrop q hq (c.project (a 0)) ((z 0).1, _)
    (f.query_exact v (band_subset_slit hp) i) ((arc_project ha).pair
      (hz.fst.pair (f.query_arc path i))) (fun t ht => ?_)
  have le : r.width 72 ≤ r.width 75 := by eprice [r.z.pos]
  exact high_prod_iff.mpr ⟨(high_project (da t ht)).mono le, high_prod_iff.mpr
    ⟨(dx t ht).mono le, f.query_high path ht (by eprice [r.z.pos])
      ((dx t ht).mono (by eprice [r.z.pos])) ((dp t ht).mono (by simpa using le)) _⟩⟩

/-! ### Physical periods -/

theorem rigid (v : r.Valid) (hx : Vest r w (c.project a) z.1) (hz : z ∈ slit)
    {t θ} (ht : Plate.Turn r.y.time.merged t) (hθ : Plate.Turn r.h.mz θ)
    (u : Sky) :
    Energy r H u (Plate.rigid t θ z) = Energy r H u z := by
  let d : Sky := still ![t, θ, 0]
  rw [show Plate.rigid t θ z = yaw d z by rfl, ← f.turn hx hz, still_still]
  have hd : Beat .merged r.y.time r.h.mz d := ⟨hθ, rfl, ht⟩
  exact f.beat hx hz (by
    cases c
    · exact v.finer.back hd
    · exact v.merge.back hd
    · exact hd) u

end Flight

omit [Request] [Design] [Forecast] in
theorem shift_zero (z : Pt K) : Plate.shift 0 z = z := by simp [Plate.shift]

omit [Request] [Design] [Forecast] in
theorem rot_zero (z : Pt K) : Plate.rot 0 z = z := by
  have h := yaw_eq 0 z
  have hm : swing 0 z.2 = z.2 := by
    rw [← ksp_ktx 0 (swing 0 z.2), ktx_swing, Sky.turn_zero, Rotate.Iso.m_ident,
      Matrix.one_mulVec, ksp_ktx]
  simpa only [yaw, Pi.zero_apply, shift_zero, Sky.turn_zero, Rotate.Iso.pos_ident, hm] using h

namespace Flight
variable [Silo.Warden.LowTheory] (f : Flight r w c back H)
include f

theorem spin (v : r.Valid) (hx : Vest r w (c.project a) z.1) (hz : z ∈ slit)
    {θ} (hθ : Plate.Turn r.h.mz θ) (u : Sky) :
    Energy r H u (Plate.rot θ z) = Energy r H u z := by
  simpa only [Plate.rigid, Function.comp_apply, shift_zero] using
    f.rigid v hx hz (t := 0) (by simp [Plate.Turn]) hθ u

theorem time (v : r.Valid) (hx : Vest r w (c.project a) z.1) (hz : z ∈ slit)
    {t} (ht : Plate.Turn r.y.time.merged t) (u : Sky) :
    Energy r H u (Plate.shift t z) = Energy r H u z := by
  simpa only [Plate.rigid, Function.comp_apply, rot_zero] using
    f.rigid v hx hz ht (θ := 0) (by simp [Plate.Turn]) u

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye
