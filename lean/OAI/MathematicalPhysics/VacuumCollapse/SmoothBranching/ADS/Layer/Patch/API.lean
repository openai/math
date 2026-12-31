module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.LayerRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Annular patching for the wall layer

In ADh–i we solve PEC problems on large annuli. This is the
existence/stability step for the reduced PEC system (no constraints).
Unlike using Cartesian patches translated to a large radius, we
keep estimates through all required angular derivatives, even
as the angular sphere grows.

* `API.solve` repairs an approximate solution on a fixed compact
  tag region K, requiring certain bounds around K. Variables and
  coefficients are in Cartesian PEC coordinates; jets are measured in
  tags. Closure estimates include concordance with given solutions near
  the initial face.
* `API.drained`: drainage for regular K. Use to apply
  `Sweep.Propagation` (uniqueness, exact CEFE).
* `API.bootstrap`: variant for exactness up to barriers for which
  the spacelike margin can depend on already having exactness, as
  at the guard of ADh4.2.

`wall` chooses whether to have a reflecting boundary (no in ADh,
yes in ADi). Here `α` is the small annulus scale. It is **not**
`P.α`: the problems here all have `P.α = 1`. Internally, after
changing to angular patches, we use Sweep's option of slow derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open CEFE Set Filter Ultra Sweep
open scoped Matrix ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Regions -/

/-- Drum selection. With wall, ball of radius `α⁻¹`. -/
def drum (wall : Bool) (α : ℝ) : Drum :=
  if wall then (if h : 0 < α then .ball α⁻¹ (inv_pos.mpr h) else .space)
  else .space

/-- Drum tube in tags. -/
def tube (wall : Bool) (A : Rig) : Set (V 4) := {p | wall = true → A.L p ≤ 0}

structure Tiny (α : Hy ℝ) : Prop where
  pos : Ev (0 < α)
  near : Near (𝓝 0) α

/-- Tags infinitesimally near K and in the tube. -/
structure Halo (wall : Bool) (A : Rig) (K : Set (V 4)) (p : Hy (V 4)) : Prop where
  mem : Ev (p ∈ tube wall A)
  near : ∃ z ∈ K, Near (𝓝 z) p

/-- A C¹ top with strictly spacelike slope for the limiting metric.
Test by the two radial future null derivatives. -/
structure TopAt (A : Rig) (p : V 4) (f : V 4 → ℝ) : Prop where
  cd : ContDiffAt ℝ 1 f p
  out : 0 < fderiv ℝ f p (A.push 0 p (tx 1 (angle p)))
  inward : 0 < fderiv ℝ f p (A.push 0 p (tx 1 (-angle p)))

/-- Valid compact tags (also in the tube if using a wall). -/
structure Region (wall : Bool) (A : Rig) (K : Set (V 4)) : Prop where
  ne : A.C ≠ 0
  compact : IsCompact K
  positive : ∀ p ∈ K, 0 < radius p
  sub : K ⊆ tube wall A

/-- Basin for propagation: locally an intersection in the tube of
`0 ≤ T` and finitely many top constraints `f ≤ 0`. -/
structure Basin (wall : Bool) (A : Rig) (K : Set (V 4)) : Prop
    extends Region wall A K where
  time : ∀ p ∈ K, 0 ≤ A.T p
  tops : ∀ p ∈ K, ∃ F : Set (V 4 → ℝ), F.Finite ∧ (∀ f ∈ F, TopAt A p f) ∧
    ∀ᶠ y in 𝓝 p, y ∈ tube wall A → 0 ≤ A.T y → (y ∈ K ↔ ∀ f ∈ F, f y ≤ 0)

/-! ## Solve specification

We permit custom tolerances `G`, downward closed among infinitesimals.
For example,

* `fun x => x ≲[b] σ` for a loss budget `b` and a sufficiently tiny
  positive `σ`. See `Tolerance.big`. Use for size ε with polynomial
  losses in the incident patch.
* `fun x => x ≺ 1` as in the reflection patch.

To ensure the errors are uniform, the `Test` hypotheses should hold
on some **internal** set D containing the halo (e.g., slightly
relax defining inequalities).
-/

structure Tolerance (G : Hy ℝ → Prop) : Prop where
  nontrivial : ∃ x : Hy ℝ, Ev (0 < x) ∧ G x
  down {x y : Hy ℝ} : G y → x ≲ y → G x
  tiny {x : Hy ℝ} : G x → x ≺ 1

/-- `JetAt`, with custom tolerance on `jnorm`. -/
def Err (G : Hy ℝ → Prop) (k : ℕ)
    (f : Hy (V 4 → State)) (p : Hy (V 4)) : Prop :=
  Ev (ContDiffAt ℝ k f p) ∧ G (jnorm k f p)

/-- Test at a tag. `P` the PEC problem, `w` a guide, `u₀` a solution
near the seam T=0. Through-wall ambient jets. -/
structure Test (A : Rig) (smooth : Bool) (k : ℕ) (G : Hy ℝ → Prop)
    (α : Hy ℝ) (d : Hy Drum) (P : Hy Problem)
    (w u₀ : Hy (V 4 → State)) (p : Hy (V 4)) : Prop where
  nice : Ev (P.Nice d (A.cast α p))
  flat : Near (𝓝 1) (P.cof w (A.cast α p))
  coeff : JetAt .base k 1 (P.a ∘ A.cast α) p
  force (τ : Hy ℝ) (hτ : τ ≲ 1) :
    JetAt .base k 1 (fun y : V 4 × ℝ => P.force (A.cast α y.1, y.2)) (p, τ)
  bound : JetAt .base k 1 (w ∘ A.cast α) p
  shadow : Ev (A.cast α p ∈ d.wall) → JetAt .base k 1 (P.shadow ∘ A.cast α) p
  resid : Err G (k-1) (P.resid w ∘ A.cast α) p
  gap : Ev (A.cast α p ∈ d.wall) →
    Err G k (P.gap d w ∘ d.retract ∘ A.cast α) p
  seam : Ev (A.T p = 0) → Ev (∀ᶠ q in 𝓝[d.tube] (A.cast α p), P.Sol d u₀ q)
  seam_err : Ev (A.T p = 0) → Err G k ((u₀ - w) ∘ A.cast α) p
  corner : Ev (A.T p = 0) → Ev (A.cast α p ∈ d.wall) →
    Ev (SmoothNear P.a (A.cast α p) ∧ SmoothNear u₀ (A.cast α p))
  fine : smooth = true → Ev (SmoothNear P.a (A.cast α p))
  fine_seam : smooth = true → Ev (A.T p = 0) → Ev (SmoothNear u₀ (A.cast α p))

/-- Inputs to the solve. Derivatives paid up front: `Test` through
`k`, which should be `Sweep.price` of desired output order. -/
structure Trial (wall : Bool) (A : Rig) (K : Set (V 4))
    (smooth : Bool) (k : ℕ) (G : Hy ℝ → Prop)
    (α : Hy ℝ) (P : Hy Problem) (w u₀ : Hy (V 4 → State)) : Prop where
  basin : Basin wall A K
  tolerance : Tolerance G
  tiny : Tiny α
  speed : Ev (P.α = 1)
  c_bound : P.c ≲ 1
  tests : ∃ D : Hy (Set (V 4)),
    (∀ p : Hy (V 4), Halo wall A K p → Ev (p ∈ D)) ∧
    ∀ p : Hy (V 4), Ev (p ∈ D) → Test A smooth k G α (drum wall α) P w u₀ p

/-- Solution near the Cartesian image of K, in the tube.
`cd` through-wall and `error` in tags through k orders at all
including nonstandard points of K. Neighborhoods in `sol`, `cd`,
`seam` need only be internal, not fixed size. -/
structure Repair (wall : Bool) (A : Rig) (K : Set (V 4))
    (smooth : Bool) (k : ℕ) (G : Hy ℝ → Prop)
    (α : Hy ℝ) (P : Hy Problem) (w u₀ u : Hy (V 4 → State)) : Prop where
  sol : Ev (∀ p ∈ K, ∀ᶠ q in 𝓝[(drum wall α).tube] (A.cast α p), P.Sol (drum wall α) u q)
  cd : Ev (∀ p ∈ K, ∀ᶠ q in 𝓝 (A.cast α p), ContDiffAt ℝ (grade smooth k) u q)
  seam : Ev (∀ p ∈ K, A.T p = 0 → u =ᶠ[𝓝[(drum wall α).tube] (A.cast α p)] u₀)
  error (p : Hy (V 4)) (hp : Ev (p ∈ K)) : Err G k ((u - w) ∘ A.cast α) p
  flat (p : Hy (V 4)) (hp : Ev (p ∈ K)) : Near (𝓝 1) (P.cof u (A.cast α p))

/-! ## Barrier bootstrap -/

/-- C¹ controlling function at a PEC point, vertical-increasing,
strictly spacelike if `ok`. -/
structure Face (ok : Prop) (g : Mat 4 4) (q : V 4) (f : V 4 → ℝ) : Prop where
  cd : ContDiffAt ℝ 1 f q
  up : 0 < pd 0 f q
  norm : ok → bil g⁻¹ (parts f q) (parts f q) < 0

/-- A barrier certificate (e.g., by the active exit faces) near a
PEC point. -/
def Barriers (d : Drum) (K : Set (V 4)) (ok : Prop) (g : Mat 4 4) (q : V 4) : Prop :=
  ∃ F : Set (V 4 → ℝ), F.Finite ∧ (∀ f ∈ F, Face ok g q f) ∧
    ∀ᶠ y in 𝓝[d.tube] q, (∀ f ∈ F, f y ≤ f q) → y ∈ K

/-! ## API -/

class API : Prop where
  /-- Repair the PEC guide on an annular basin, retaining
  estimates through angular derivatives. -/
  solve {wall : Bool} {A : Rig} {K : Set (V 4)}
      {smooth : Bool} {k : ℕ} {G : Hy ℝ → Prop}
      {α : Hy ℝ} {P : Hy Problem} {w u₀ : Hy (V 4 → State)}
      (h : Trial wall A K smooth (Sweep.price k) G α P w u₀) :
      ∃ u : Hy (V 4 → State), Repair wall A K smooth k G α P w u₀ u

  /-- Basin drainage. In particular applies on K with the repaired
  solution. Also for sub-basins. -/
  drained {wall : Bool} {A : Rig} {K : Set (V 4)}
      {α : Hy ℝ} {P : Hy Problem} {u : Hy (V 4 → State)}
      (b : Basin wall A K) (t : Tiny α)
      (h : Ev (∀ p ∈ K,
        ∀ᶠ q in 𝓝[(drum wall α).tube] (A.cast α p), P.Sol (drum wall α) u q))
      (hf : ∀ p : Hy (V 4), Ev (p ∈ K) → Near (𝓝 1) (P.cof u (A.cast α p))) :
      Ev (Drained (drum wall α) (P.lor u) (A.cast α '' K))

  /-- Bootstrap full CEFE up to barriers from the feet and a free stop
  set E. Strict spacelikeness of barriers at q need only be proved
  assuming full CEFE at q itself (other conditions unconditional). -/
  bootstrap {d : Drum} {K E : Set (V 4)} {P : Problem} {u : V 4 → State} {κ : ℝ}
      (ck : IsCompact K) (sub : K ⊆ d.tube) (time : ∀ q ∈ K, 0 ≤ q 0)
      (ce : IsCompact E) (stop : E ⊆ K)
      (speed : P.α = 1) (hc : P.c ≠ 0)
      (sol : ∀ q ∈ K, ∀ᶠ y in 𝓝[d.tube] q, P.Sol d u y ∧ P.source u y = 0)
      (seed : ∀ q ∈ K, q 0 = 0 ∨ q ∈ E → ∀ᶠ y in 𝓝[d.tube] q, P.Full u κ y)
      (guard : ∀ q ∈ K \ E, 0 < q 0 → Barriers d K (P.Full u κ q) (P.metric u q) q) :
      ∀ q ∈ K, ∀ᶠ y in 𝓝[d.tube] q, P.Full u κ y

  /-- Certify unconditional spacelike faces by tag first-derivative
  comparison at a near point. Here F in PEC coordinates and f in tags. -/
  face_of_top {A : Rig} {p : V 4} {f : V 4 → ℝ}
      {α : Hy ℝ} {y : Hy (V 4)} {g : Hy (Mat 4 4)} {F : Hy (V 4 → ℝ)}
      (hC : A.C ≠ 0) (hp : 0 < radius p) (top : TopAt A p f)
      (t : Tiny α) (hy : Near (𝓝 p) y) (hg : Near (𝓝 (eta 4)) g)
      (cd : Ev (ContDiffAt ℝ 1 F (A.cast α y)))
      (comp : Near (𝓝 (fderiv ℝ f p)) (fderiv ℝ (F ∘ A.cast α) y)) :
      Ev (Face True g (A.cast α y) F)

/-! ## Convenience lemmas -/

lemma Face.mono {ok ok' : Prop} {g : Mat 4 4} {q : V 4} {f : V 4 → ℝ}
    (h : Face ok g q f) (ho : ok' → ok) : Face ok' g q f :=
  ⟨h.cd, h.up, fun o => h.norm (ho o)⟩

lemma Tolerance.big {b : Budget} {σ : Hy ℝ} (hp : Ev (0 < σ)) (hs : σ ≺[b] 1) :
    Tolerance (fun x => x ≲[b] σ) where
  nontrivial := ⟨σ, hp, Budget.Bound.refl σ⟩
  down h h' := (b.of_bound h').trans h
  tiny h he := hs ((b.of_bound he).trans h)

lemma Tolerance.small : Tolerance (fun x => x ≺ 1) where
  nontrivial := by
    obtain ⟨x, hx, hp⟩ := Budget.base.exists_eps
    exact ⟨x, hp, hx.strict⟩
  down h h' he := h (he.trans h')
  tiny := id

lemma err_big {b : Budget} {σ : Hy ℝ} {k : ℕ} {f : Hy (V 4 → State)} {p : Hy (V 4)} :
    Err (fun x => x ≲[b] σ) k f p ↔ JetAt b k σ f p :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.cd, h.bound⟩⟩

variable {wall : Bool} {A : Rig} {K : Set (V 4)}

lemma drum_false (a : ℝ) : drum false a = .space := rfl

lemma drum_true {a : ℝ} (ha : 0 < a) :
    drum true a = .ball a⁻¹ (inv_pos.mpr ha) := by simp [drum, ha]

lemma cast_mem {a : ℝ} {p : V 4} (hs : A.Source a p) (ha : 0 < a) :
    A.cast a p ∈ (drum wall a).tube ↔ p ∈ tube wall A := by
  cases wall with
  | false => exact ⟨fun _ h => (by cases h), fun _ => mem_univ _⟩
  | true =>
    rw [drum_true ha]
    change radius (A.cast a p) ≤ a⁻¹ ↔ (true = true → _)
    rw [hs.radius_cast, Rig.R]
    simp

variable {α : Hy ℝ} {p : Hy (V 4)}

lemma Region.halo (r : Region wall A K) (hp : Ev (p ∈ K)) : Halo wall A K p :=
  ⟨hp.mono (fun hp => r.sub hp), r.compact.exists_near hp⟩

lemma Halo.source (h : Halo wall A K p) (r : Region wall A K) (t : Tiny α) :
    Ev (A.Source α p) :=
  let ⟨_, hx, hn⟩ := h.near
  Rig.source_near r.ne t.near t.pos hn (r.positive _ hx)

lemma Halo.cast (h : Halo wall A K p) (r : Region wall A K) (t : Tiny α) :
    Ev (A.cast α p ∈ (drum wall α).tube) := by
  filter_upwards [h.source r t, t.pos, h.mem] with i hs hp hm using (cast_mem hs hp).mpr hm

lemma Region.source (r : Region wall A K) (t : Tiny α) :
    Ev (∀ p ∈ K, A.Source α p) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hp => (r.halo hp).source r t

lemma Region.cast (r : Region wall A K) (t : Tiny α) :
    Ev (∀ p ∈ K, A.cast α p ∈ (drum wall α).tube) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hp => (r.halo hp).cast r t

variable {smooth : Bool} {k : ℕ} {G : Hy ℝ → Prop}
variable {P : Hy Problem} {w u₀ u : Hy (V 4 → State)}

lemma Trial.test (h : Trial wall A K smooth k G α P w u₀) (hp : Halo wall A K p) :
    Test A smooth k G α (drum wall α) P w u₀ p := by
  obtain ⟨_, d, t⟩ := h.tests
  exact t p (d p hp)

lemma Repair.drained [API] (h : Repair wall A K smooth k G α P w u₀ u)
    (b : Basin wall A K) (t : Tiny α) :
    Ev (Drained (drum wall α) (P.lor u) (A.cast α '' K)) :=
  API.drained b t h.sol h.flat

lemma fderiv_depth_tx {p : V 4} (hp : 0 < radius p) (a b : ℝ) :
    fderiv ℝ depth p (tx a (b • angle p)) = b := by
  rw [fderiv_depth hp, sp_tx, dotProduct_smul, rad_eq_one.mp (rad_angle hp), smul_eq_mul, mul_one]

lemma fderiv_angle_tx {p : V 4} (hp : 0 < radius p) (a b : ℝ) :
    fderiv ℝ angle p (tx a (b • angle p)) = 0 := by
  rw [fderiv_angle hp, screen, sp_tx, dotProduct_smul, rad_eq_one.mp (rad_angle hp),
    smul_eq_mul, mul_one, sub_self, smul_zero]

lemma top_at {p : V 4} (hp : 0 < radius p) {f : V 4 → ℝ} {D : ℝ → ℝ → ℝ}
    (cd : ContDiffAt ℝ 1 f p)
    (diff : ∀ a b, fderiv ℝ f p (tx a (b • angle p)) = D a b)
    (out : 0 < D 0 (-A.C⁻¹))
    (inward : 0 < D (2 * A.C) (2 * A.t - A.C⁻¹)) :
    TopAt A p f where
  cd := cd
  out := by
    rw [A.push_zero, diff, A.dU_dot, A.dD_dot, tx_zero, sp_tx, rad_eq_one.mp (rad_angle hp),
      sub_self, mul_zero, mul_zero, mul_one, zero_sub]
    exact out
  inward := by
    rw [A.push_zero, diff, A.dU_dot, A.dD_dot, tx_zero, sp_tx, dotProduct_neg,
      rad_eq_one.mp (rad_angle hp), sub_neg_eq_add, one_add_one_eq_two, mul_one,
      mul_comm A.C, mul_comm A.t]
    exact inward

lemma Basin.cut (h : Basin wall A K) {f : V 4 → ℝ} (hf : ∀ x ∈ K, TopAt A x f) :
    Basin wall A (K ∩ {p | f p ≤ 0}) where
  ne := h.ne
  compact := by
    have c : ContinuousOn f K :=
      fun x hx => (hf x hx).cd.continuousAt.continuousWithinAt
    have cl : IsClosed (K ∩ f ⁻¹' Iic 0) :=
      c.preimage_isClosed_of_isClosed h.compact.isClosed isClosed_Iic
    exact h.compact.of_isClosed_subset cl inter_subset_left
  positive x hx := h.positive x hx.1
  sub := inter_subset_left.trans h.sub
  time x hx := h.time x hx.1
  tops x hx := by
    obtain ⟨F, fin, top, loc⟩ := h.tops x hx.1
    refine ⟨insert f F, fin.insert _, forall_mem_insert.mpr ⟨hf x hx.1, top⟩, ?_⟩
    filter_upwards [loc] with y hy
    intro ht hpos
    rw [mem_inter_iff, hy ht hpos, forall_mem_insert]
    exact and_comm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch
