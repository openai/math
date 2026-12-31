module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.FrameRot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Poly
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Angular spaces and radial state for half scattering

PRS I.C and SB Rb. We use polynomial angular cutoffs rather than irreducible
representations. At a cutoff `m`, there are finite dimensional angular spaces
of fields (functions of an oriented orthonormal frame on the round sphere).

* `Scalar`: scalar functions
* `Vec`: angular covectors
* `TF`: symmetric trace-free angular 2-tensors
* `Gas`: scalar functions on the frame bundle

All complex. In every case the components of the field at a frame must be
polynomial in the frame entries, of degree ≤ m.

We also introduce several products of these spaces and their decoding,
for perturbations in EF gauge. See `Polar`, `State`, `Source`.

## Implementation

Spaces `Angular b m` have sup norm. We use finite collocation (from
`Sphere.Poly`), giving a continuous projection `Angular.pick` to this space
from *all* fields on SO(3). This facilitates constructing the radial ODE: we may
simply project back to the desired angular spaces. To show these are indeed the
required Einstein equations, we show the projections act trivially on actual
tensors in the cutoff (`Source.eval_pick`) and similar results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Sphere _root_.Set _root_.Filter _root_.Matrix
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Spaces of fields -/

/-- A finite-dimensional fiber, with a submodule of fields (encoding the
linear conditions, e.g., invariance or covariance under changes of frame). -/
structure Fiber where
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℂ E]
  [finite : FiniteDimensional ℂ E]
  law : Submodule ℂ (SO → E)

attribute [instance] Fiber.normed Fiber.space Fiber.finite

private def sections (b : Fiber) (m : ℕ) : Submodule ℂ C(SO, b.E) where
  carrier := {u | APoly m u ∧ (u : SO → _) ∈ b.law}
  zero_mem' := ⟨IsPoly.const _, b.law.zero_mem⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, b.law.add_mem hu.2 hv.2⟩
  smul_mem' a _ hu :=
    ⟨hu.1.map (a • LinearMap.id), b.law.smul_mem _ hu.2⟩

/-- Angular polynomial space, using sup norm. -/
@[no_expose] def Angular (b : Fiber) (m : ℕ) : Type := sections b m

namespace Angular

variable {b : Fiber} {m : ℕ}

@[no_expose] instance : NormedAddCommGroup (Angular b m) :=
  inferInstanceAs (NormedAddCommGroup (sections b m))

@[no_expose] instance : NormedSpace ℂ (Angular b m) :=
  inferInstanceAs (NormedSpace ℂ (sections b m))

/-- View a field as a function on frames. -/
@[no_expose] def val (u : Angular b m) : SO → b.E :=
  (show sections b m from u).1

instance : CoeFun (Angular b m) (fun _ => SO → b.E) := ⟨val⟩

variable (u v : Angular b m)

theorem poly : APoly m u := (show sections b m from u).2.1

theorem lawful : (u : SO → _) ∈ b.law := (show sections b m from u).2.2

@[ext] theorem ext (h : ∀ g, u g = v g) : u = v :=
  Subtype.ext (ContinuousMap.ext h)

theorem norm_le (g : SO) : ‖u g‖ ≤ ‖u‖ := ContinuousMap.norm_coe_le_norm _ _

theorem norm_le_iff (r : ℝ) : ‖u‖ ≤ r ↔ ∀ g, ‖u g‖ ≤ r :=
  ⟨fun h g => (u.norm_le g).trans h,
   fun h => (ContinuousMap.norm_le _ ((norm_nonneg _).trans (h 1))).mpr h⟩

@[simp] theorem zero_apply (g : SO) : (0 : Angular b m) g = 0 := by rfl

@[simp] theorem add_apply (g : SO) : (u + v) g = u g + v g := by rfl

@[simp] theorem neg_apply (g : SO) : (-u) g = -u g := by rfl

@[simp] theorem sub_apply (g : SO) : (u - v) g = u g - v g := by rfl

@[simp] theorem smul_apply (c : ℂ) (g : SO) : (c • u) g = c • u g := by rfl

@[simp] theorem real_smul_apply (c : ℝ) (g : SO) : (c • u) g = c • u g := by rfl

/-- Evaluation. -/
def eval (g : SO) : Angular b m →L[ℂ] b.E :=
  LinearMap.mkContinuous ⟨⟨fun u => u g, fun _ _ => add_apply ..⟩,
    fun _ _ => smul_apply ..⟩ 1 fun u => (u.norm_le g).trans_eq (one_mul _).symm

@[simp] theorem eval_apply (g : SO) : eval g u = u g := rfl

private def sample : Angular b m →ₗ[ℂ] (Fin (IsPoly.grid rotCoord m).size → b.E) :=
  LinearMap.pi fun i => (eval ((IsPoly.grid _ _).point i)).toLinearMap

private theorem sample_injective : Function.Injective (sample (b := b) (m := m)) := by
  intro x y h
  apply ext
  intro g
  rw [← x.poly.reconstruct (IsPoly.grid rotCoord m) g, ← y.poly.reconstruct (IsPoly.grid _ _) g]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (congrFun h i)

instance : FiniteDimensional ℂ (Angular b m) :=
  FiniteDimensional.of_injective _ sample_injective

instance : FiniteDimensional ℝ (Angular b m) :=
  FiniteDimensional.trans ℝ ℂ _

instance : CompleteSpace (Angular b m) := FiniteDimensional.complete ℂ _

private theorem pick_exists (b : Fiber) (m : ℕ) :
    ∃ L : (SO → b.E) →L[ℂ] Angular b m, (∀ u : Angular b m, L u = u) ∧
      ∃ (n : ℕ) (p : Fin n → SO) (A : (Fin n → b.E) →L[ℂ] Angular b m),
        ∀ f : SO → b.E, L f = A (fun i => f (p i)) := by
  obtain ⟨A, h⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (sample_injective (b := b) (m := m)))
  exact ⟨A.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj ((IsPoly.grid rotCoord m).point i)),
    fun u => DFunLike.congr_fun h u,
    _, (IsPoly.grid rotCoord m).point, A.toContinuousLinearMap, fun _ => rfl⟩

/-- Projection by collocation. Only its restriction to legitimate fields
is prescribed. -/
@[no_expose] def pick (b : Fiber) (m : ℕ) : (SO → b.E) →L[ℂ] Angular b m :=
  (pick_exists b m).choose

@[simp] theorem pick_val : pick b m u = u := (pick_exists b m).choose_spec.1 u

theorem pick_apply {f : SO → b.E} (hp : APoly m f) (hl : f ∈ b.law) (g : SO) :
    pick b m f g = f g := by
  let u : Angular b m := ⟨⟨_, hp.continuous rotCoord_continuous⟩, hp, hl⟩
  exact congrArg (eval g) (pick_val u)

theorem pick_finite (b : Fiber) (m : ℕ) :
    ∃ (n : ℕ) (p : Fin n → SO) (A : (Fin n → b.E) →L[ℂ] Angular b m),
      ∀ f : SO → b.E, pick b m f = A (fun i => f (p i)) :=
  (pick_exists b m).choose_spec.2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : F} {k : ℕ∞ω}

theorem contDiffAt_pick {f : F → SO → b.E}
    (h : ∀ g, ContDiffAt ℝ k (fun x => f x g) x) :
    ContDiffAt ℝ k (fun x => pick b m (f x)) x := by
  obtain ⟨n,p,A,hA⟩ := pick_finite b m
  simp_rw [hA]
  exact (A.restrictScalars ℝ).contDiff.comp_contDiffAt _ (contDiffAt_pi.mpr fun i => h (p i))

theorem contDiffAt_iff {f : F → Angular b m} :
    ContDiffAt ℝ k f x ↔ ∀ g, ContDiffAt ℝ k (fun x => f x g) x := by
  constructor
  · exact fun h g => ((eval g).restrictScalars ℝ).contDiff.comp_contDiffAt _ h
  · intro h
    simpa only [pick_val] using (contDiffAt_pick (m := m) h)

theorem contDiffAt_val {f : F → Angular b m} {g : F → SO} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k (fun x => (g x).val) x) :
    ContDiffAt ℝ k (fun x => f x (g x)) x :=
  IsPoly.contDiffAt_eval (Eventually.of_forall fun _ => poly _) (contDiffAt_iff.mp hf)
    fun _ => hg.matrix_elem _ _

end Angular

abbrev CV (n : ℕ) := Fin n → ℂ

abbrev CMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def complexMat {m n : ℕ} (X : Mat m n) : CMat m n := X.map Complex.ofReal

@[simp] theorem complexMat_apply {m n : ℕ} (X : Mat m n) (i j) :
    complexMat X i j = X i j := rfl

/-- Real or imaginary part, indexed by 0 or 1. -/
def part (i : Fin 2) : ℂ →L[ℝ] ℝ := if i = 0 then Complex.reCLM else Complex.imCLM

@[simp] theorem part_zero (z : ℂ) : part 0 z = z.re := rfl

@[simp] theorem part_one (z : ℂ) : part 1 z = z.im := rfl

def realMat {m n : ℕ} (i : Fin 2) : CMat m n →L[ℝ] Mat m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X.map (part i)
      map_add' := fun _ _ => Matrix.ext fun _ _ => map_add (part i) _ _
      map_smul' := fun _ _ => Matrix.ext fun _ _ => map_smul (part i) _ _ }

@[simp] theorem realMat_apply {m n : ℕ} (i : Fin 2) (X : CMat m n) (a b) :
    realMat i X a b = part i (X a b) := rfl

def rel (g h : SO) : CMat 2 2 := complexMat (SO.rel g h)

def rel4 (g h : SO) : CMat 4 4 := complexMat (angBlock (SO.rel g h))

def scalarLaw : Submodule ℂ (SO → ℂ) where
  carrier := {u | ∀ g h, SO.ang g = SO.ang h → u g = u h}
  zero_mem' _ _ _ := rfl
  add_mem' hu hv g h e := congrArg₂ (· + ·) (hu g h e) (hv g h e)
  smul_mem' a _ hu g h e := congrArg (a • ·) (hu g h e)

def vecLaw : Submodule ℂ (SO → CV 2) where
  carrier := {u | ∀ g h, SO.ang g = SO.ang h → (rel g h)ᵀ *ᵥ u g = u h}
  zero_mem' _ _ _ := mulVec_zero _
  add_mem' hu hv g h e := by rw [Pi.add_apply, mulVec_add, hu g h e, hv g h e]; rfl
  smul_mem' _ _ hu g h e := by rw [Pi.smul_apply, mulVec_smul, hu g h e]; rfl

def tfLaw : Submodule ℂ (SO → CMat 2 2) where
  carrier := {u | (∀ g, (u g).IsSymm) ∧ (∀ g, (u g).trace = 0) ∧
    ∀ g h, SO.ang g = SO.ang h → (rel g h)ᵀ * u g * rel g h = u h}
  zero_mem' := ⟨fun _ => isSymm_zero, fun _ => trace_zero _ _, by simp⟩
  add_mem' hu hv := ⟨fun _ => (hu.1 _).add (hv.1 _),
    fun _ => by rw [Pi.add_apply, trace_add, hu.2.1, hv.2.1, zero_add],
    fun g h e => by rw [Pi.add_apply, mul_add, add_mul, hu.2.2 g h e, hv.2.2 g h e]; rfl⟩
  smul_mem' a _ hu := ⟨fun g => (hu.1 g).smul a,
    fun _ => by rw [Pi.smul_apply, trace_smul, hu.2.1, smul_zero],
    fun g h e => by rw [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, hu.2.2 g h e]; rfl⟩

abbrev gasFiber : Fiber where
  E := ℂ
  law := ⊤

abbrev scalarFiber : Fiber where
  E := ℂ
  law := scalarLaw

abbrev vecFiber : Fiber where
  E := CV 2
  law := vecLaw

abbrev tfFiber : Fiber where
  E := CMat 2 2
  law := tfLaw

/-- Gas angular fields; no covariance condition. -/
abbrev Gas := Angular gasFiber

/-- Angular scalars. -/
abbrev Scalar := Angular scalarFiber

/-- Angular covectors. -/
abbrev Vec := Angular vecFiber

/-- Symmetric trace-free angular 2-tensors. -/
abbrev TF := Angular tfFiber

variable {m : ℕ} {g h : SO}

theorem Scalar.frame (u : Scalar m) (e : SO.ang g = SO.ang h) :
    u g = u h := u.lawful g h e

theorem Vec.frame (u : Vec m) (e : SO.ang g = SO.ang h) :
    (rel g h)ᵀ *ᵥ u g = u h := u.lawful g h e

theorem TF.frame (u : TF m) (e : SO.ang g = SO.ang h) :
    (rel g h)ᵀ * u g * rel g h = u h := u.lawful.2.2 g h e

theorem TF.symm (u : TF m) (g : SO) : (u g).IsSymm := u.lawful.1 g

theorem TF.trace (u : TF m) (g : SO) : (u g).trace = 0 := u.lawful.2.1 g

/-! ## State spaces -/

/-- Two scalars and a covector. -/
abbrev Data (m : ℕ) := Scalar m × Scalar m × Vec m

/-- The metric perturbation in EF gauge: `u = ((f,v,Z), H)`, with

* f variation of log conformal factor
* v variation of q (= −V/2 in PRS notation)
* Z off-diagonal shift (W of Rb)
* H angular metric TF perturbation

See `Polar.eval`.
-/
abbrev Polar (m : ℕ) := Data m × TF m

/-- First-order metric unknown `(u,w,d)`; `w=(f',v',Z')`, `d=H' + l H`. -/
abbrev State (m : ℕ) := Polar m × Data m × TF m

/-- Parameters of center solutions. -/
abbrev Column (m : ℕ) := Polar m × Data m

/-- Symmetric 2-tensor fields, split into components.
Order: `((yy,ys,yA), (atr,ss,sA), tf)`, with `atr` **half** angular
trace and `tf` the trace-free part of the angular block. Frequently
we use an un-rescaled tensor in the panel, e.g. for Ricci. -/
abbrev Source (m : ℕ) := Data m × Data m × TF m

/-- First derivative of `u` prescribed by the first-order state. The
parameter l is the radial derivative of log conformal radius. -/
def du (l : ℂ) : State m →L[ℂ] Polar m :=
  LinearMap.toContinuousLinearMap
  { toFun := fun u => (u.2.1, u.2.2 - l • u.1.2)
    map_add' := by
      intro u v
      simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
      rw [sub_add_sub_comm]
    map_smul' := by
      intro a u
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, RingHom.id_apply, smul_sub]
      rw [smul_comm l a] }

theorem du_apply (l : ℂ) (u : State m) :
    du l u = (u.2.1, u.2.2 - l • u.1.2) := rfl

/-! ## Components of symmetric tensors -/

abbrev PointRow := ℂ × ℂ × CV 2

abbrev Slots := PointRow × PointRow × CMat 2 2

/-- Split into slots as in `Source`; reads the upper triangle for
mixed components (outside the angular block). -/
def slots (T : CMat 4 4) : Slots :=
  let t := (T 2 2 + T 3 3) / 2
  ((T 1 1, T 0 1, fun i => T 1 i.succ.succ),
   (t, T 0 0, fun i => T 0 i.succ.succ),
   of (fun i j => T i.succ.succ j.succ.succ) - t • 1)

def cprepend {E : Type} (x y : E) (v : Fin 2 → E) : Fin 4 → E :=
  Fin.cons x (Fin.cons y v)

@[elab_as_elim] theorem ef_cases {P : Fin 4 → Prop} (s : P 0) (y : P 1)
    (ang : ∀ i : Fin 2, P i.succ.succ) (i) : P i :=
  Fin.cases s (Fin.cases y ang) i

/-- Write a tensor from its slots. -/
def join (s : Slots) : CMat 4 4 :=
  of (cprepend (cprepend s.2.1.2.1 s.1.2.1 s.2.1.2.2)
    (cprepend s.1.2.1 s.1.1 s.1.2.2)
    (fun i => cprepend (s.2.1.2.2 i) (s.1.2.2 i) ((s.2.2 + s.2.1.1 • 1) i)))

section
variable (s : Slots) (i j : Fin 2)

theorem join_ss : join s 0 0 = s.2.1.2.1 := rfl

theorem join_sy : join s 0 1 = s.1.2.1 := rfl

theorem join_sa : join s 0 j.succ.succ = s.2.1.2.2 j := rfl

theorem join_ys : join s 1 0 = s.1.2.1 := rfl

theorem join_yy : join s 1 1 = s.1.1 := rfl

theorem join_ya : join s 1 j.succ.succ = s.1.2.2 j := rfl

theorem join_as : join s i.succ.succ 0 = s.2.1.2.2 i := rfl

theorem join_ay : join s i.succ.succ 1 = s.1.2.2 i := rfl

theorem join_aa : join s i.succ.succ j.succ.succ = s.2.2 i j + s.2.1.1 * (1 : CMat 2 2) i j := rfl

end

theorem join_slots {T : CMat 4 4} (h : T.IsSymm) :
    join (slots T) = T := by
  ext i j : 2
  cases i using ef_cases <;> cases j using ef_cases <;> try rfl
  · exact h.apply 1 0
  · exact h.apply _ 0
  · exact h.apply _ 1
  · rw [join_aa, slots]
    exact sub_add_cancel _ _

theorem slots_join {s : Slots} (h : s.2.2.trace = 0) :
    slots (join s) = s := by
  have h' : (join s 2 2 + join s 3 3) / 2 = s.2.1.1 := by
    rw [show (2 : Fin 4) = (0 : Fin 2).succ.succ from rfl,
        show (3 : Fin 4) = (1 : Fin 2).succ.succ from rfl, join_aa, join_aa,
        one_apply_eq, one_apply_eq, add_add_add_comm]
    rw [trace_fin_two] at h
    rw [h, zero_add, mul_one, add_self_div_two]
  rw [slots, h']
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact add_sub_cancel_right _ _

theorem symm_join {s : Slots} (h : s.2.2.IsSymm) : (join s).IsSymm := by
  rw [IsSymm.ext_iff]
  intro i j
  cases i using ef_cases <;> cases j using ef_cases <;> try rfl
  exact (h.add (isSymm_one.smul _)).apply _ _

theorem trace_slots (T : CMat 4 4) : (slots T).2.2.trace = 0 := by
  simp only [slots, trace_sub, trace_smul, trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, div_mul_cancel₀ _ (NeZero.ne _), trace_fin_two]
  exact sub_self _

theorem symm_slots {T : CMat 4 4} (h : T.IsSymm) : (slots T).2.2.IsSymm :=
  (show (of (fun i j : Fin 2 => T i.succ.succ j.succ.succ)).IsSymm from
    IsSymm.ext fun _ _ => h.apply ..).sub (isSymm_one.smul _)

def joinL : Slots →L[ℂ] CMat 4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := join
      map_add' := by
        intro s t
        ext i j : 2
        cases i using ef_cases <;> cases j using ef_cases <;> try rfl
        rw [join_aa, Matrix.add_apply, join_aa, join_aa]
        rw [add_add_add_comm, ← add_mul]
        rfl
      map_smul' := by
        intro c s
        ext i j : 2
        cases i using ef_cases <;> cases j using ef_cases <;> try rfl
        rw [join_aa, Matrix.smul_apply, join_aa, smul_add, ← smul_mul_assoc]
        rfl }

def slotsL : CMat 4 4 →L[ℂ] Slots :=
  LinearMap.toContinuousLinearMap
    { toFun := slots
      map_add' := by
        intro T U
        simp only [slots, Matrix.add_apply]
        rw [add_add_add_comm, add_div]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [add_smul]
        simp only [Prod.snd_add]
        rw [sub_add_sub_comm]
        rfl
      map_smul' := by
        intro c T
        simp only [slots, Matrix.smul_apply]
        rw [← smul_add, smul_div_assoc]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [smul_assoc]
        simp only [Prod.smul_snd]
        rw [smul_sub]
        rfl }

@[simp] theorem joinL_apply (s) : joinL s = join s := rfl

@[simp] theorem slotsL_apply (T) : slotsL T = slots T := rfl

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

/-- Pointwise lifting. -/
def onFrames (L : E →L[ℂ] F) : (SO → E) →L[ℂ] (SO → F) :=
  ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i)

end

open ContinuousLinearMap (fst snd)

section

variable {E F A B : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedAddCommGroup A] [NormedAddCommGroup B]
  [NormedSpace ℂ A] [NormedSpace ℂ B]

def prodPick (l : (SO → E) →L[ℂ] A) (r : (SO → F) →L[ℂ] B) :
    (SO → E × F) →L[ℂ] A × B :=
  (l.comp (onFrames (fst ..))).prod (r.comp (onFrames (snd ..)))

theorem prodPick_apply (l : (SO → E) →L[ℂ] A) (r : (SO → F) →L[ℂ] B) (f) :
    prodPick l r f = (l (fun g => (f g).1), r (fun g => (f g).2)) := rfl

end

def Data.pick (m : ℕ) : (SO → PointRow) →L[ℂ] Data m :=
  prodPick (Angular.pick scalarFiber _)
    (prodPick (Angular.pick scalarFiber _) (Angular.pick vecFiber _))

def Data.eval (g : SO) : Data m →L[ℂ] PointRow :=
  (Angular.eval g).prodMap ((Angular.eval g).prodMap (Angular.eval g))

theorem Data.eval_apply (g : SO) (u : Data m) :
    eval g u = (u.1 g, u.2.1 g, u.2.2 g) := rfl

theorem Data.pick_apply (m : ℕ) (f : SO → PointRow) :
    pick m f = (Angular.pick scalarFiber m (fun g => (f g).1),
      Angular.pick scalarFiber m (fun g => (f g).2.1),
      Angular.pick vecFiber m (fun g => (f g).2.2)) := by
  rw [pick, prodPick_apply, prodPick_apply]

@[simp] theorem Data.pick_eval (u : Data m) :
    pick m (fun g => eval g u) = u := by
  simp only [pick_apply, eval_apply, Angular.pick_val]

theorem Data.poly (u : Data m) :
    APoly m (fun g => eval g u) :=
  u.1.poly.pair (u.2.1.poly.pair u.2.2.poly)

namespace Source

def pickSlots (m : ℕ) : (SO → Slots) →L[ℂ] Source m :=
  prodPick (Data.pick m) (prodPick (Data.pick m) (Angular.pick tfFiber _))

theorem pickSlots_apply (m : ℕ) (f : SO → Slots) :
    pickSlots m f = (Data.pick m (fun g => (f g).1), Data.pick m (fun g => (f g).2.1),
      Angular.pick tfFiber m (fun g => (f g).2.2)) := by
  rw [pickSlots, prodPick_apply, prodPick_apply]

def pick (m : ℕ) : (SO → CMat 4 4) →L[ℂ] Source m :=
  (pickSlots m).comp (onFrames slotsL)

theorem pick_apply (m : ℕ) (f : SO → CMat 4 4) :
    pick m f = pickSlots m (fun g => slots (f g)) := rfl

/-- The symmetric 2-tensor in a frame. -/
def eval (g : SO) : Source m →L[ℂ] CMat 4 4 :=
  joinL.comp ((Data.eval g).prodMap ((Data.eval g).prodMap (Angular.eval g)))

variable (u : Source m)

theorem eval_apply (g : SO) :
    eval g u = join (Data.eval g u.1, Data.eval g u.2.1, u.2.2 g) := rfl

theorem slots_eval (g : SO) :
    slots (eval g u) = (Data.eval g u.1, Data.eval g u.2.1, u.2.2 g) := by
  rw [eval_apply, slots_join]
  exact u.2.2.trace _

theorem symm (g : SO) : (eval g u).IsSymm := by
  rw [eval_apply]
  exact symm_join (u.2.2.symm _)

theorem poly : APoly m (fun g => eval g u) := by
  simp_rw [eval_apply, ← joinL_apply]
  exact (u.1.poly.pair (u.2.1.poly.pair u.2.2.poly)).map
    (joinL.restrictScalars ℝ).toLinearMap

@[simp] theorem pick_eval : pick m (fun g => eval g u) = u := by
  simp only [pick_apply, slots_eval, pickSlots_apply, Data.pick_eval, Angular.pick_val]

theorem ext (u v : Source m) (h : ∀ g, eval g u = eval g v) : u = v :=
  (pick_eval u).symm.trans ((congrArg (pick m) (funext h)).trans (pick_eval v))

end Source

namespace Polar

/-- Panel perturbation divided by the square of the conformal radius.
Includes the variation of the conformal factor. Does not include any
temporal mode factor. -/
def asSource (q : ℂ) : Polar m →L[ℂ] Source m :=
  LinearMap.toContinuousLinearMap
  { toFun := fun u => ((0, -(2:ℂ) • u.1.1, 0),
      ((2:ℂ) • u.1.1, (2:ℂ) • u.1.2.1 + (4*q) • u.1.1, u.1.2.2), u.2)
    map_add' := by
      intro u v
      simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, add_zero]
      rw [add_add_add_comm (_ • u.1.2.1)]
    map_smul' := by
      intro a u
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_zero, RingHom.id_apply,
        smul_add]
      rw [smul_comm _ a, smul_comm (2:ℂ) a, smul_comm (2:ℂ) a, smul_comm (4*q) a] }

theorem asSource_apply (q : ℂ) (u : Polar m) :
    asSource q u = ((0, -(2:ℂ) • u.1.1, 0),
      ((2:ℂ) • u.1.1, (2:ℂ) • u.1.2.1 + (4*q) • u.1.1, u.1.2.2), u.2) := rfl

def eval (q : ℂ) (g : SO) : Polar m →L[ℂ] CMat 4 4 :=
  (Source.eval g).comp (asSource q)

theorem eval_apply (q : ℂ) (g : SO) (u : Polar m) :
    eval q g u = Source.eval g (asSource q u) := rfl

end Polar

/-! ### Covariance -/

section

variable {n k l : ℕ}

theorem complexMat_mul (A : Mat n k) (B : Mat k l) :
    complexMat (A * B) = complexMat A * complexMat B := by
  ext i j : 2
  simp only [mul_apply, complexMat_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem complexMat_one : complexMat (1 : Mat n n) = 1 := by
  ext i j : 2
  by_cases H : i = j <;> simp [Matrix.one_apply,H]

theorem complexMat_transpose (A : Mat n k) :
    complexMat Aᵀ = (complexMat A)ᵀ := rfl

theorem part_real_mul (i : Fin 2) (x : ℝ) (z : ℂ) : part i (↑x * z) = x * part i z :=
  map_smul (part i) x z

theorem part_mul_real (i : Fin 2) (z : ℂ) (x : ℝ) : part i (z * ↑x) = part i z * x := by
  rw [mul_comm, part_real_mul, mul_comm]

theorem realMat_mul_left (a : Fin 2) (A : Mat n k) (X : CMat k l) :
    realMat a (complexMat A * X) = A * realMat a X := by
  ext i j
  simp only [mul_apply, realMat_apply, complexMat_apply, map_sum, part_real_mul]

theorem realMat_mul_right (a : Fin 2) (X : CMat n k) (B : Mat k l) :
    realMat a (X * complexMat B) = realMat a X * B := by
  ext i j
  simp only [mul_apply, realMat_apply, complexMat_apply, map_sum, part_mul_real]

end

theorem ortho_rel (e : SO.ang g = SO.ang h) : (rel g h)ᵀ * rel g h = 1 := by
  rw [rel, ← complexMat_transpose, ← complexMat_mul, SO.ortho_rel e, complexMat_one]

theorem ef_sum {E : Type} [AddCommMonoid E] (f : Fin 4 → E) :
    ∑ i, f i = f 0 + (f 1 + ∑ i : Fin 2, f i.succ.succ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

private theorem mul_rel (v : CV 4) :
    (∑ i, v i * rel4 g h i 0) = v 0 ∧
    (∑ i, v i * rel4 g h i 1) = v 1 ∧
    ∀ j : Fin 2, (∑ i, v i * rel4 g h i j.succ.succ) =
      ∑ i : Fin 2, v i.succ.succ * rel g h i j := by
  simp only [ef_sum, rel4, complexMat_apply]
  let A := SO.rel g h
  have e (i : Fin 2) : angBlock A i.succ.succ = pack4 0 0 (A i) := blocks_succ_succ ..
  have e0 : angBlock A 0 = pack4 1 0 0 := rfl
  have e1 : angBlock A 1 = pack4 0 1 0 := rfl
  unfold A at e e0 e1
  simp only [e,e0,e1,pack4_zero,pack4_one,pack4_succ_succ]
  simp [rel]

private theorem rel_mul (T : CMat 4 4) (j : Fin 4) :
    ((rel4 g h)ᵀ * T) 0 j = T 0 j ∧
    ((rel4 g h)ᵀ * T) 1 j = T 1 j ∧
    ∀ i : Fin 2, ((rel4 g h)ᵀ * T) i.succ.succ j =
      ∑ t : Fin 2, rel g h t i * T t.succ.succ j := by
  simp_rw [mul_apply, transpose_apply, mul_comm _ (T _ j)]
  exact mul_rel (fun k => T k j)

def sliceA (T : CMat 4 4) : CMat 2 2 := of fun i j => T i.succ.succ j.succ.succ

theorem sliceA_frame (T : CMat 4 4) :
    sliceA ((rel4 g h)ᵀ * T * rel4 g h) = (rel g h)ᵀ * sliceA T * rel g h := by
  ext i j : 2
  rw [sliceA, of_apply, mul_apply, (mul_rel _).2.2]
  simp_rw [(rel_mul _ _).2.2]
  rfl

theorem sliceA_trace_frame (e : SO.ang g = SO.ang h) (T : CMat 4 4) :
    (sliceA ((rel4 g h)ᵀ * T * rel4 g h)).trace = (sliceA T).trace := by
  rw [sliceA_frame, trace_mul_cycle, mul_eq_one_comm.mp (ortho_rel e), one_mul]

def rowFrame (g h : SO) (p : PointRow) : PointRow :=
  (p.1,p.2.1,(rel g h)ᵀ *ᵥ p.2.2)

def slotsFrame (g h : SO) (s : Slots) : Slots :=
  (rowFrame g h s.1, rowFrame g h s.2.1, (rel g h)ᵀ * s.2.2 * rel g h)

theorem slots_alt (T : CMat 4 4) :
    slots T =
      ((T 1 1, T 0 1, fun i => T 1 i.succ.succ),
      ((sliceA T).trace / 2, T 0 0, fun i => T 0 i.succ.succ),
      sliceA T - ((sliceA T).trace / 2) • 1) := by
  rw [trace_fin_two]; rfl

theorem slots_frame (e : SO.ang g = SO.ang h) (T : CMat 4 4) :
    slots ((rel4 g h)ᵀ * T * rel4 g h) = slotsFrame g h (slots T) := by
  simp only [slots_alt, slotsFrame, rowFrame, sliceA_trace_frame e]
  rw [sliceA_frame, mul_sub, sub_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, ortho_rel e, Matrix.mul_assoc (rel4 g h)ᵀ]
  simp_rw [(rel_mul _ _).1, (rel_mul _ _).2.1]
  simp only [mul_apply]
  simp_rw [(mul_rel _).1, (mul_rel _).2.1, (mul_rel _).2.2, mul_comm _ (rel _ _ _ _)]
  rfl

theorem Data.frame (u : Data m) (e : SO.ang g = SO.ang h) :
    rowFrame g h (Data.eval g u) = Data.eval h u :=
  Prod.ext (u.1.frame e) (Prod.ext (u.2.1.frame e) (u.2.2.frame e))

theorem Source.frame (u : Source m) (e : SO.ang g = SO.ang h) :
    (rel4 g h)ᵀ * Source.eval g u * rel4 g h = Source.eval h u := by
  have hs : ((rel4 g h)ᵀ * Source.eval g u * rel4 g h).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, u.symm, transpose_transpose,
      Matrix.mul_assoc]
  rw [← join_slots hs, ← join_slots (u.symm h), slots_frame e, slots_eval, slots_eval]
  rw [slotsFrame]
  simp only [u.1.frame e, u.2.1.frame e, u.2.2.frame e]

theorem Polar.frame (u : Polar m) (q : ℂ) (e : SO.ang g = SO.ang h) :
    (rel4 g h)ᵀ * Polar.eval q g u * rel4 g h = Polar.eval q h u :=
  (Polar.asSource q u).frame e

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
   {u : SO → E × F}

theorem apoly_fst (h : APoly m u) : APoly m (fun g => (u g).1) :=
  h.map (LinearMap.fst ..)

theorem apoly_snd (h : APoly m u) : APoly m (fun g => (u g).2) :=
  h.map (LinearMap.snd ..)

end

theorem Data.eval_pick {f : SO → PointRow} (hp : APoly m f)
    (hf : ∀ g h, SO.ang g = SO.ang h → rowFrame g h (f g) = f h) (g : SO) :
    Data.eval g (Data.pick m f) = f g := by
  simp only [Data.pick_apply, Data.eval_apply]
  rw [Angular.pick_apply (b := scalarFiber) (apoly_fst hp)
    (fun _ _ e => (Prod.mk.inj (hf _ _ e)).1)]
  rw [Angular.pick_apply (b := scalarFiber) (apoly_fst (apoly_snd hp))
    (fun _ _ e => (Prod.mk.inj (Prod.mk.inj (hf _ _ e)).2).1)]
  rw [Angular.pick_apply (b := vecFiber) (apoly_snd (apoly_snd hp))
    (fun _ _ e => (Prod.mk.inj (Prod.mk.inj (hf _ _ e)).2).2)]

theorem Source.eval_pick {f : SO → CMat 4 4} (hp : APoly m f) (hs : ∀ g, (f g).IsSymm)
    (hf : ∀ g h, SO.ang g = SO.ang h → (rel4 g h)ᵀ * f g * rel4 g h = f h) (g : SO) :
    Source.eval g (Source.pick m f) = f g := by
  have P : APoly m (fun g => slots (f g)) :=
    hp.map (slotsL.restrictScalars ℝ).toLinearMap
  have F (g h) (e : SO.ang g = SO.ang h) :
      slotsFrame g h (slots (f g)) = slots (f h) := by
    rw [← slots_frame e, hf g h e]
  simp only [pick_apply, pickSlots_apply, eval_apply]
  rw [Data.eval_pick (apoly_fst P) (fun _ _ e => (Prod.mk.inj (F _ _ e)).1)]
  rw [Data.eval_pick (apoly_fst (apoly_snd P)) (fun _ _ e =>
    (Prod.mk.inj (Prod.mk.inj (F _ _ e)).2).1)]
  rw [Angular.pick_apply (b := tfFiber) (apoly_snd (apoly_snd P))
    ⟨fun g => symm_slots (hs g), fun _ => trace_slots _,
      fun _ _ e => (Prod.mk.inj (Prod.mk.inj (F _ _ e)).2).2⟩]
  exact join_slots (hs g)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {k : ℕ∞ω}

theorem Data.contDiffAt_pick {f : E → SO → PointRow}
    (h : ∀ g, ContDiffAt ℝ k (fun x => f x g) x) :
    ContDiffAt ℝ k (fun x => Data.pick m (f x)) x := by
  simp_rw [Data.pick_apply]
  exact (Angular.contDiffAt_pick (fun _ => (h _).fst)).prodMk
    ((Angular.contDiffAt_pick (fun _ => (h _).snd.fst)).prodMk
      (Angular.contDiffAt_pick (fun _ => (h _).snd.snd)))

theorem Source.contDiffAt_pick {f : E → SO → CMat 4 4}
    (h : ∀ g, ContDiffAt ℝ k (fun x => f x g) x) :
    ContDiffAt ℝ k (fun x => Source.pick m (f x)) x := by
  simp_rw [Source.pick_apply, Source.pickSlots_apply]
  have H g : ContDiffAt ℝ k (fun x => slots (f x g)) x :=
    (slotsL.restrictScalars ℝ).contDiff.comp_contDiffAt _ (h g)
  exact (Data.contDiffAt_pick (fun _ => (H _).fst)).prodMk
    ((Data.contDiffAt_pick (fun _ => (H _).snd.fst)).prodMk
      (Angular.contDiffAt_pick (fun _ => (H _).snd.snd)))

theorem Source.contDiffAt_eval {u : E → Source m} {g : E → SO}
    (hu : ContDiffAt ℝ k u x)
    (hg : ContDiffAt ℝ k (fun x => (g x).val) x) :
    ContDiffAt ℝ k (fun x => Source.eval (g x) (u x)) x :=
  IsPoly.contDiffAt_eval (a := fun x g => Source.eval g (u x))
    (Eventually.of_forall fun _ => Source.poly _)
    (fun _ => ((Source.eval _).restrictScalars ℝ).contDiff.comp_contDiffAt _ hu)
    (fun _ => hg.matrix_elem _ _)

theorem Polar.contDiffAt_asSource {u : E → Polar m} {q : E → ℂ}
    (hq : ContDiffAt ℝ k q x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun x => Polar.asSource (q x) (u x)) x := by
  simp_rw [Polar.asSource_apply]
  exact ((contDiffAt_const.prodMk
    ((hu.fst.fst.const_smul _).prodMk contDiffAt_const)).prodMk
    (((hu.fst.fst.const_smul _).prodMk (((hu.fst.snd.fst.const_smul _).add
      ((contDiffAt_const.mul hq).smul hu.fst.fst)).prodMk hu.fst.snd.snd)).prodMk hu.snd))

theorem Polar.contDiffAt_eval {u : E → Polar m} {q : E → ℂ} {g : E → SO}
    (hq : ContDiffAt ℝ k q x) (hu : ContDiffAt ℝ k u x)
    (hg : ContDiffAt ℝ k (fun x => (g x).val) x) :
    ContDiffAt ℝ k (fun x => Polar.eval (q x) (g x) (u x)) x :=
  Source.contDiffAt_eval (Polar.contDiffAt_asSource hq hu) hg

end

/-! ## Low cutoffs -/

theorem rel_phase (g : SO) (t : ℝ) :
    rel g (g * SO.phase t) = complexMat (SO.rot2 t) := by
  rw [rel, SO.rel, SO.phase_up, ← Matrix.mul_assoc, SO.down_mul_up, Matrix.one_mul]

theorem complexMat_neg {m n : ℕ} (A : Mat m n) : complexMat (-A) = -complexMat A :=
  Matrix.ext fun _ _ => Complex.ofReal_neg _

theorem Angular.const_val {b : Fiber} (u : Angular b 0) (g h : SO) : u g = u h := by
  obtain ⟨L,hL⟩ := u.poly
  rw [← hL, ← hL]
  refine congrArg L (funext fun k => ?_)
  simp [monom]

theorem Vec.phase_pi (u : Vec m) (g : SO) : u (g * SO.phase Real.pi) = -u g := by
  rw [← u.frame (SO.phase_ang _ _).symm, rel_phase, SO.rot2_pi, complexMat_neg,
    complexMat_one, transpose_neg, transpose_one, neg_mulVec, one_mulVec]

instance : Subsingleton (Vec 0) := by
  have h (u : Vec 0) g : u g = 0 :=
    neg_eq_self.mp ((u.phase_pi g).symm.trans (u.const_val _ _))
  exact ⟨fun u v => Angular.ext u v fun _ => (h ..).trans (h ..).symm⟩

theorem TF.phase_pi (u : TF m) (g : SO) : u (g * SO.phase Real.pi) = u g := by
  rw [← u.frame (SO.phase_ang _ _).symm, rel_phase, SO.rot2_pi, complexMat_neg,
    complexMat_one, transpose_neg, transpose_one, Matrix.neg_mul, Matrix.one_mul,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one]

/-- TF has vertical frequency two, in particular negates under a quarter turn. -/
theorem TF.phase_pi_div_two (u : TF m) (g : SO) :
    u (g * SO.phase (Real.pi / 2)) = -u g := by
  rw [← u.frame (SO.phase_ang _ _).symm, rel_phase, SO.rot2,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have e : u g 1 1 = -u g 0 0 := by
    have H := u.trace g
    rw [trace_fin_two] at H
    exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans H)
  have s : u g 1 0 = u g 0 1 := (u.symm g).apply _ _
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, e,s]

/-- Vertical average over an antipodal pair already sees only the
base point at cutoff one. -/
theorem antipodal_sum {E : Type} [AddCommGroup E] [Module ℝ E]
    {u : SO → E} (hp : APoly 1 u) (e : SO.ang g = SO.ang h) :
    u g + u (g * SO.phase Real.pi) = u h + u (h * SO.phase Real.pi) := by
  obtain ⟨L,hL⟩ := hp
  simp_rw [← hL, ← map_add]
  refine congrArg L (funext fun k => ?_)
  simp only [Pi.add_apply, monom, Fin.prod_univ_one]
  rcases k 0 with _ | ⟨i,j⟩
  · rfl
  cases j using Fin.lastCases with
  | last =>
    change SO.ang g i + SO.ang (g * SO.phase Real.pi) i =
      SO.ang h i + SO.ang (h * SO.phase Real.pi) i
    rw [SO.phase_ang, SO.phase_ang, e]
  | cast j =>
    change SO.up g i j + SO.up (g * SO.phase Real.pi) i j =
      SO.up h i j + SO.up (h * SO.phase Real.pi) i j
    rw [SO.phase_up_pi, SO.phase_up_pi]
    simp

private theorem tf_small (hm : m ≤ 1) : Subsingleton (TF m) := by
  have H (u : TF m) g : u g = 0 := by
    have h := antipodal_sum (u.poly.mono hm) (SO.phase_ang g (Real.pi / 2))
    rw [u.phase_pi, u.phase_pi, u.phase_pi_div_two, ← neg_add] at h
    ext i j : 2
    exact neg_eq_self.mp (eq_neg_of_add_eq_zero_left
      (neg_eq_self.mp (congrArg (fun x => x i j) h))).symm
  exact ⟨fun u v => Angular.ext u v fun _ => (H ..).trans (H ..).symm⟩

instance : Subsingleton (TF 0) := tf_small (by decide)

instance : Subsingleton (TF 1) := tf_small le_rfl

/-- Constant scalar field. -/
def Scalar.const (m : ℕ) : ℂ →L[ℂ] Scalar m :=
  (Angular.pick scalarFiber m).comp (ContinuousLinearMap.pi fun _ => .id ℂ ℂ)

@[simp] theorem Scalar.const_apply (m : ℕ) (z) (g) : Scalar.const m z g = z :=
  Angular.pick_apply (b := scalarFiber) (IsPoly.const z) (fun _ _ _ => rfl) g

def Gas.const (m : ℕ) : ℂ →L[ℂ] Gas m :=
  (Angular.pick gasFiber m).comp (ContinuousLinearMap.pi fun _ => .id ℂ ℂ)

@[simp] theorem Gas.const_apply (m : ℕ) (z) (g) : Gas.const m z g = z :=
  Angular.pick_apply (b := gasFiber) (IsPoly.const z) trivial g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
