module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Asymptotic spacetime regularity

In this file: linear estimates, unboxed and boxed.
Also periodicity of derivatives, and commuting box coefficients with jets.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Set SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro SmoothBranching.Gauge Branching.Ground SmoothBranching.Ground

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-! ### Instance shortcuts

Optional aliases for use alongside `FastInstances` (+ `Normed`, `Elementwise`)
in files where
gauges on Grounds are used heavily. As there, can introduce implicit
dependencies on normed structure. Use only with elementwise matrix norms.
-/

namespace FastGround

variable (E : Type) [NormedAddCommGroup E]

@[reducible] scoped instance (priority := 1002) : AddCommGroup (Ground E) := by
  infer_instance

@[reducible] scoped instance (priority := 1002) : AddCommMonoid (Ground E) := by
  infer_instance

@[reducible] scoped instance (priority := 1002) [NormedSpace ℝ E] : Module ℝ (Ground E) := by
  infer_instance

open Branching.WJ SmoothBranching.WJ
variable (I : Type) [Fintype I]

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (LC I E) := by
  infer_instance

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Jet2 E) := by
  infer_instance

variable [NormedSpace ℝ E]

@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (LC I E) := by
  infer_instance

@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Jet2 E) := by
  infer_instance

variable [FiniteDimensional ℝ E]

scoped instance (priority := 1002) : FiniteDimensional ℝ (LC I E) := by infer_instance
scoped instance (priority := 1002) : FiniteDimensional ℝ (Jet2 E) := by infer_instance

end FastGround

open scoped FastGround

/-! ## Periodicity -/

namespace Ground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Set ℝ} {u : Ground E}

theorem Per.dt (hu : u.Per T) (hc : u.Class 1 T) (hT : Span T) : u.dt.Per T :=
  fun _ ht x k => UniqueDiffWithinAt.eq_deriv T (hT.uniqueDiffOn _ ht)
    (hc.hasDerivAt ht _).hasDerivWithinAt
    ((hc.hasDerivAt ht x).hasDerivWithinAt.congr_of_mem (fun _ hs => hu _ hs x k) ht)

theorem Per.dx (hu : u.Per T) (i : Fin 3) : (u.dx i).Per T := by
  intro t ht x k
  unfold Ground.dx pd
  rw [← fderiv_comp_add_right, show (fun x => u t (x + grid k)) = u t from
    funext fun x => hu t ht x k]

theorem Per.derivSlice (hu : u.Per T) (hc : u.Class 1 T) (hT : Span T) (i) :
    (u.derivSlice i).Per T := by
  cases i using Fin.cases with
  | zero => exact hu.dt hc hT
  | succ i => rw [derivSlice_succ]; exact hu.dx i

theorem Per.j1 (hu : u.Per T) (hc : u.Class 1 T) (hT : Span T) : u.j1.Per T :=
  fun _ ht x k => Prod.ext (hu _ ht x k) (funext fun i => by
    rw [hc.grad ht, hc.grad ht]
    exact hu.derivSlice hc hT i _ ht x k)

theorem Per.j2 (hu : u.Per T) (hc : u.Class 2 T) (hT : Span T) : u.j2.Per T :=
  have hc' := hc.of_le (by decide : 1 ≤ 2)
  fun _ ht x k => Prod.ext (hu.j1 hc' hT _ ht x k) (funext fun i => funext fun j => by
    rw [hc.hess ht, hc.hess ht]
    exact (hu.derivSlice hc' hT j).derivSlice (hc.derivSlice j) hT i _ ht x k)

theorem Per.j2x (hu : u.Per T) (hc : u.Class 2 T) (hT : Span T) : u.j2x.Per T :=
  fun _ ht => (hu.j2 hc hT _ ht).map _

end Ground

/-! ## Passing to coefficients -/

namespace Ultra

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem cdif_rel_sub (P : A → B → Prop)
    (sub : ∀ {a b c d}, P a b → P c d → P (a-c) (b-d))
    {s : Finset ℕ} {x : Cu A} {y : Cu B} (h : OnCube s (P x y)) :
    P (cdif s x) (cdif s y) := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    rw [cdif_empty, cdif_empty]
    exact h.vertex (empty_subset _)
  | @insert i s hi ih =>
    rw [cdif_insert hi, cdif_insert hi]
    exact sub (ih (fun _ ht => h.vertex (union_subset
      (ht.trans (subset_insert _ _)) (singleton_subset_iff.mpr (mem_insert_self ..)))))
      (ih (h.subset (subset_insert ..)))

variable [Module ℝ A] [Module ℝ B] {D : Box} {f : Face}

theorem Face.In.coeff_rel (hf : f.In D.axes) (P : A → B → Prop)
    (sub : ∀ {a b c d}, P a b → P c d → P (a-c) (b-d))
    (smul : ∀ {a b}, P a b → ∀ r : ℝ, P (r • a) (r • b))
    {x : Cu A} {y : Cu B} (h : D.At (P x y)) :
    P (D.coeff f.axes (f.pull x)) (D.coeff f.axes (f.pull y)) :=
  smul (cdif_rel_sub P sub (fun _ _ => hf.pull h)) _

theorem Face.In.coeff_mem (hf : f.In D.axes) (P : A → Prop)
    (sub : ∀ {a b}, P a → P b → P (a-b))
    (smul : ∀ {a}, P a → ∀ r : ℝ, P (r • a))
    {x : Cu A} (h : D.At (P x)) :
    P (D.coeff f.axes (f.pull x)) :=
  hf.coeff_rel (y := x) (fun a _ => P a) (fun h => sub h) (fun h => smul h) h

end Ultra

namespace Ground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : Ground E} {T : Set ℝ} {X : Set (V 3)} {k : ℕ} {t : ℝ} {x : V 3}

theorem ClassOn.sub (hu : u.ClassOn k T X) (hv : v.ClassOn k T X) :
    (u-v).ClassOn k T X :=
  fun _ ht _ hx => (hu _ ht _ hx).sub (hv _ ht _ hx)

theorem ClassOn.smul (hu : u.ClassOn k T X) (r : ℝ) :
    (r • u).ClassOn k T X :=
  fun _ ht _ hx => contDiffAt_const.smul (hu _ ht _ hx)

theorem ClassOn.j1_sub (hu : u.ClassOn 1 T X) (hv : v.ClassOn 1 T X)
    (ht : t ∈ T) (hx : x ∈ X) : (u-v).j1 t x = u.j1 t x - v.j1 t x :=
  Prod.ext rfl (funext fun i => pds_sub (l := [i]) (hu _ ht _ hx) (hv _ ht _ hx))

theorem ClassOn.j2_sub (hu : u.ClassOn 2 T X) (hv : v.ClassOn 2 T X)
    (ht : t ∈ T) (hx : x ∈ X) : (u-v).j2 t x = u.j2 t x - v.j2 t x :=
  Prod.ext ((hu.of_le (by decide)).j1_sub (hv.of_le (by decide)) ht hx)
    (funext fun i => funext fun j => pds_sub (l := [i,j]) (hu _ ht _ hx) (hv _ ht _ hx))

theorem ClassOn.j2x_sub (hu : u.ClassOn 2 T X) (hv : v.ClassOn 2 T X)
    (ht : t ∈ T) (hx : x ∈ X) : (u-v).j2x t x = u.j2x t x - v.j2x t x := by
  simp only [j2x, Function.comp_apply, hu.j2_sub hv ht hx, map_sub]

theorem ClassOn.derivSlice_sub (hu : u.ClassOn 1 T X) (hv : v.ClassOn 1 T X) (i)
    (ht : t ∈ T) (hx : x ∈ X) :
    (u-v).derivSlice i t x = u.derivSlice i t x - v.derivSlice i t x := by
  rw [← (hu.sub hv).grad ht hx, hu.j1_sub hv ht hx, ← hu.grad ht hx, ← hv.grad ht hx]
  rfl

theorem ClassOn.derivSlice_smul (hu : u.ClassOn 1 T X) (r : ℝ) (i)
    (ht : t ∈ T) (hx : x ∈ X) :
    (r • u).derivSlice i t x = r • u.derivSlice i t x := by
  rw [← (hu.smul r).grad ht hx, j1_smul, ← hu.grad ht hx]
  rfl

theorem ClassOn.dtdt_sub (hu : u.ClassOn 2 T X) (hv : v.ClassOn 2 T X)
    (ht : t ∈ T) (hx : x ∈ X) : (u-v).dt.dt t x = u.dt.dt t x - v.dt.dt t x :=
  ((hu.sub hv).hess ht hx 0 0).symm.trans (by
    rw [hu.j2_sub hv ht hx, Prod.snd_sub, Pi.sub_apply, Pi.sub_apply,
      hu.hess ht hx, hv.hess ht hx]; rfl)

theorem ClassOn.dtdt_smul (hu : u.ClassOn 2 T X) (r : ℝ)
    (ht : t ∈ T) (hx : x ∈ X) : (r • u).dt.dt t x = r • u.dt.dt t x :=
  ((hu.smul r).hess ht hx 0 0).symm.trans (by
    rw [j2_smul]
    exact congrArg (r • ·) (hu.hess ht hx 0 0))

end Ground

namespace Ultra.Face.In
open SmoothBranching.Ultra.Face SmoothBranching.Ultra.Face.In

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F]
  {D : Box} {f : Face} (hf : f.In D.axes)
  {u v : Cu (Ground E)} {T : Set ℝ} {X : Set (V 3)} {k : ℕ}
include hf

theorem classOn_coeff (hu : D.At (u.ClassOn k T X)) :
    (D.coeff f.axes (f.pull u)).ClassOn k T X :=
  hf.coeff_mem (ClassOn · k T X) ClassOn.sub ClassOn.smul hu

theorem class_coeff (hu : D.At (u.Class k T)) :
    (D.coeff f.axes (f.pull u)).Class k T :=
  hf.coeff_mem (Class · k T) Class.sub Class.smul hu

theorem per_coeff (hu : D.At (u.Per T)) : (D.coeff f.axes (f.pull u)).Per T :=
  hf.coeff_mem (Per · T) (fun h g _ ht => (h _ ht).sub (g _ ht))
    (fun h r _ ht => (h _ ht).const_smul r) hu

theorem eqOn_coeff (h : D.At (EqOn u v T)) :
    EqOn (D.coeff f.axes (f.pull u)) (D.coeff f.axes (f.pull v)) T :=
  hf.coeff_rel (EqOn · · T) (fun h g _ ht => congrArg₂ (·-·) (h ht) (g ht))
    (fun h r _ ht => congrArg (r • ·) (h ht)) h

theorem eqOnX_coeff (h : D.At (∀ t ∈ T, EqOn (u t) (v t) X)) :
    ∀ t ∈ T, EqOn (D.coeff f.axes (f.pull u) t) (D.coeff f.axes (f.pull v) t) X :=
  hf.coeff_rel (fun u v : Ground E => ∀ t ∈ T, EqOn (u t) (v t) X)
    (fun h g _ ht _ hx => congrArg₂ (·-·) (h _ ht hx) (g _ ht hx))
    (fun h r _ ht _ hx => congrArg (r • ·) (h _ ht hx)) h

theorem op_coeffOn (hu : D.At (u.ClassOn k T X)) (L : Ground E → Ground F)
    (sub : ∀ {a b : Ground E}, a.ClassOn k T X → b.ClassOn k T X →
      ∀ {t} (_ : t ∈ T) {x} (_ : x ∈ X), L (a-b) t x = L a t x - L b t x)
    (smul : ∀ {a : Ground E}, a.ClassOn k T X → ∀ (r : ℝ)
      {t} (_ : t ∈ T) {x} (_ : x ∈ X), L (r • a) t x = r • L a t x) :
    ∀ t ∈ T, EqOn (L (D.coeff f.axes (f.pull u)) t) (D.coeff f.axes (f.pull (L u)) t) X :=
  fun t ht x hx =>
    (hf.coeff_rel (fun u (v : Ground F) => u.ClassOn k T X ∧ L u t x = v t x)
      (fun h g => ⟨h.1.sub g.1, (sub h.1 g.1 ht hx).trans (congrArg₂ (·-·) h.2 g.2)⟩)
      (fun h r => ⟨h.1.smul r, (smul h.1 r ht hx).trans (congrArg (r • ·) h.2)⟩)
      (x := u) (y := L u) (fun _ i => ⟨hu i,rfl⟩)).2

theorem j1_coeffOn (hu : D.At (u.ClassOn 1 T X)) :
    ∀ t ∈ T, EqOn ((D.coeff f.axes (f.pull u)).j1 t)
      (D.coeff f.axes (f.pull u.j1) t) X :=
  hf.op_coeffOn hu (fun u => u.j1)
    (fun h g _ ht _ hx => h.j1_sub g ht hx)
    (fun _ r _ _ _ _ => congrFun (congrFun (j1_smul r _) _) _)

theorem j1_coeff (hu : D.At (u.Class 1 T)) :
    EqOn ((D.coeff f.axes (f.pull u)).j1)
      (D.coeff f.axes (f.pull u.j1)) T :=
  fun _ ht => funext fun _ =>
    hf.j1_coeffOn (fun _ a => (hu a).onSpace) _ ht (mem_univ _)

theorem j2_coeffOn (hu : D.At (u.ClassOn 2 T X)) :
    ∀ t ∈ T, EqOn ((D.coeff f.axes (f.pull u)).j2 t)
      (D.coeff f.axes (f.pull u.j2) t) X :=
  hf.op_coeffOn hu (fun u => u.j2)
    (fun h g _ ht _ hx => h.j2_sub g ht hx)
    (fun _ r _ _ _ _ => congrFun (congrFun (j2_smul r _) _) _)

theorem j2_coeff (hu : D.At (u.Class 2 T)) :
    EqOn ((D.coeff f.axes (f.pull u)).j2)
      (D.coeff f.axes (f.pull u.j2)) T :=
  fun _ ht => funext fun _ =>
    hf.j2_coeffOn (fun _ a => (hu a).onSpace) _ ht (mem_univ _)

theorem j2x_coeffOn (hu : D.At (u.ClassOn 2 T X)) :
    ∀ t ∈ T, EqOn ((D.coeff f.axes (f.pull u)).j2x t)
      (D.coeff f.axes (f.pull u.j2x) t) X :=
  hf.op_coeffOn hu (fun u => u.j2x)
    (fun h g _ ht _ hx => h.j2x_sub g ht hx)
    (fun _ r _ _ _ _ => congrFun (congrFun (j2x_smul r _) _) _)

theorem j2x_coeff (hu : D.At (u.Class 2 T)) :
    EqOn ((D.coeff f.axes (f.pull u)).j2x)
      (D.coeff f.axes (f.pull u.j2x)) T :=
  fun _ ht => funext fun _ =>
    hf.j2x_coeffOn (fun _ a => (hu a).onSpace) _ ht (mem_univ _)

theorem dtdt_coeffOn (hu : D.At (u.ClassOn 2 T X)) :
    ∀ t ∈ T, EqOn ((D.coeff f.axes (f.pull u)).dt.dt t)
      (D.coeff f.axes (f.pull u.dt.dt) t) X :=
  hf.op_coeffOn hu (fun u => u.dt.dt)
    (fun h g _ ht _ hx => h.dtdt_sub g ht hx)
    (fun h r _ ht _ hx => h.dtdt_smul r ht hx)

theorem dtdt_coeff (hu : D.At (u.Class 2 T)) :
    EqOn ((D.coeff f.axes (f.pull u)).dt.dt)
      (D.coeff f.axes (f.pull u.dt.dt)) T :=
  fun _ ht => funext fun _ =>
    hf.dtdt_coeffOn (fun _ a => (hu a).onSpace) _ ht (mem_univ _)

theorem derivSlice_coeffOn (hu : D.At (u.ClassOn 1 T X)) (i) :
    ∀ t ∈ T, EqOn ((D.coeff f.axes (f.pull u)).derivSlice i t)
      (D.coeff f.axes (f.pull (u.derivSlice i)) t) X :=
  hf.op_coeffOn hu (fun u => u.derivSlice i)
    (fun h g _ ht _ hx => h.derivSlice_sub g i ht hx)
    (fun h r _ ht _ hx => h.derivSlice_smul r i ht hx)

theorem derivSlice_coeff (hu : D.At (u.Class 1 T)) (i) :
    EqOn ((D.coeff f.axes (f.pull u)).derivSlice i)
      (D.coeff f.axes (f.pull (u.derivSlice i))) T :=
  fun _ ht => funext fun _ =>
    hf.derivSlice_coeffOn (fun _ a => (hu a).onSpace) i _ ht (mem_univ _)

theorem dt_coeffOn (hu : D.At (u.ClassOn 1 T X)) :
    ∀ t ∈ T, EqOn ((D.coeff f.axes (f.pull u)).dt t)
      (D.coeff f.axes (f.pull u.dt) t) X :=
  hf.derivSlice_coeffOn hu 0

theorem dt_coeff (hu : D.At (u.Class 1 T)) :
    EqOn ((D.coeff f.axes (f.pull u)).dt)
      (D.coeff f.axes (f.pull u.dt)) T :=
  fun _ ht => funext fun _ =>
    hf.dt_coeffOn (fun _ a => (hu a).onSpace) _ ht (mem_univ _)

theorem dx_coeffOn (hu : D.At (u.ClassOn 1 T X)) (i) :
    ∀ t ∈ T, EqOn ((D.coeff f.axes (f.pull u)).dx i t)
      (D.coeff f.axes (f.pull (u.dx i)) t) X :=
  by simpa only [derivSlice_succ] using hf.derivSlice_coeffOn hu i.succ

theorem dx_coeff (hu : D.At (u.Class 1 T)) (i) :
    EqOn ((D.coeff f.axes (f.pull u)).dx i)
      (D.coeff f.axes (f.pull (u.dx i))) T :=
  fun _ ht => funext fun _ =>
    hf.dx_coeffOn (fun _ a => (hu a).onSpace) i _ ht (mem_univ _)

end Ultra.Face.In

/-! ## Comparing regularity gauges -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}
  {r : Hy ℝ} {T T' : Hy (Set ℝ)} {X X' : Hy (Set (V 3))} {D : Hy Box}

namespace Ground

variable {k j : Hy ℕ} {s : Hy ℝ}

theorem Iso_evValid : EvValid (Iso (E := E) k T) :=
  Ev.of_forall Iso_valid

theorem IsoOn_evValid : EvValid (IsoOn (E := E) k T X) :=
  Ev.of_forall IsoOn_valid

theorem RgOn_evValid : EvValid (RgOn (E := E) k j T X) :=
  Ev.of_forall RgOn_valid

theorem WS_evValid : EvValid (WS (E := E) s j T) :=
  Ev.of_forall WS_valid

theorem Tri_evValid : EvValid (Tri (E := E) s j T) :=
  Ev.of_forall Tri_valid

theorem Rg_evValid : EvValid (Rg (E := E) k j T) :=
  Ev.of_forall Rg_valid

end Ground

namespace Ultra.GBound
open scoped SmoothBranching.FilterAll
open SmoothBranching.Ultra.GBound

variable {s s' : ℝ} {j j' k k' : ℕ} [rel : GRel R b]

section

variable {u v : Hy (Ground E)}

section
omit [NormedSpace ℝ E]

theorem iso_of_le (hu : GBound R (Iso k T) u r) (hk : k' ≤ k) :
    GBound R (Iso k' T) u r :=
  hu.map (.of_forall (fun _ h => Iso_of_le h hk))

theorem iso_mono (hu : GBound R (Iso k T) u r) (hT : Ev (T' ⊆ T)) :
    GBound R (Iso k T') u r :=
  hu.map (filter_all _i => fun _ h => Iso_mono h ¡hT)

theorem iso_congr (hu : GBound R (Iso k T) u r) (e : Ev (EqOn u v T)) :
    GBound R (Iso k T) v r :=
  hu.map (filter_all _i => fun _ h => Iso_congr h ¡e)

theorem isoOn_of_le (hu : GBound R (IsoOn k T X) u r) (hk : k' ≤ k) :
    GBound R (IsoOn k' T X) u r :=
  hu.map (.of_forall (fun _ h => IsoOn_of_le h hk))

theorem isoOn_mono (hu : GBound R (IsoOn k T X) u r) (hT : Ev (T' ⊆ T)) (hX : Ev (X' ⊆ X)) :
    GBound R (IsoOn k T' X') u r :=
  hu.map (filter_all _i => fun _ h => IsoOn_mono h ¡hT ¡hX)

theorem isoOn_congr (hu : GBound R (IsoOn k T X) u r) (e : Ev (∀ t ∈ T, EqOn (u t) (v t) X)) :
    GBound R (IsoOn k T X) v r :=
  hu.map (filter_all _i => fun _ h => IsoOn_congr h ¡e)

theorem rgOn_of_le (hu : GBound R (RgOn k j T X) u r) (hk : k' ≤ k) (hj : j' ≤ j) :
    GBound R (RgOn k' j' T X) u r :=
  hu.map (.of_forall (fun _ h => RgOn_of_le h hk hj))

theorem rgOn_mono (hu : GBound R (RgOn k j T X) u r) (hT : Ev (T' ⊆ T)) (hX : Ev (X' ⊆ X)) :
    GBound R (RgOn k j T' X') u r :=
  hu.map (filter_all _i => fun _ h => RgOn_mono h ¡hT ¡hX)

theorem rgOn_congr (hu : GBound R (RgOn k j T X) u r) (e : Ev (∀ t ∈ T, EqOn (u t) (v t) X)) :
    GBound R (RgOn k j T X) v r :=
  hu.map (filter_all _i => fun _ h => RgOn_congr h ¡e)

end

theorem ws_of_le (hu : GBound R (WS s j T) u r) (hs : s' ≤ s) (hj : j' ≤ j) :
    GBound R (WS s' j' T) u r :=
  hu.map (.of_forall (fun _ h => WS_of_le h hs hj))

theorem ws_mono (hu : GBound R (WS s j T) u r) (hT : Ev (T' ⊆ T)) :
    GBound R (WS s j T') u r :=
  hu.map (filter_all _i => fun _ h => WS_mono h ¡hT)

theorem ws_congr (hu : GBound R (WS s j T) u r) (e : Ev (EqOn u v T)) :
    GBound R (WS s j T) v r :=
  hu.map (filter_all _i => fun _ h => WS_congr h ¡e)

theorem tri_of_le (hu : GBound R (Tri s j T) u r) (hs : s' ≤ s) (hj : j' ≤ j) :
    GBound R (Tri s' j' T) u r :=
  hu.map (.of_forall (fun _ h => Tri_of_le h hs hj))

theorem tri_mono (hu : GBound R (Tri s j T) u r) (hT : Ev (T' ⊆ T)) :
    GBound R (Tri s j T') u r :=
  hu.map (filter_all _i => fun _ h => Tri_mono h ¡hT)

theorem tri_congr (hu : GBound R (Tri s j T) u r) (e : Ev (EqOn u v T)) :
    GBound R (Tri s j T) v r :=
  hu.map (filter_all _i => fun _ h => Tri_congr h ¡e)

end

section

variable {u v : HC (Ground E)}

theorem box_iso_of_le (hu : GBound R ((Iso k T).box D) u r) (hk : k' ≤ k) :
    GBound R ((Iso k' T).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => Iso_of_le (h f hf) hk))

theorem box_iso_mono (hu : GBound R ((Iso k T).box D) u r) (hT : Ev (T' ⊆ T)) :
    GBound R ((Iso k T').box D) u r :=
  hu.map (filter_all _i => fun _ h f hf => Iso_mono (h f hf) ¡hT)

theorem box_iso_congr (hu : GBound R ((Iso k T).box D) u r) (e : Ev (D.At (EqOn u v T))) :
    GBound R ((Iso k T).box D) v r :=
  hu.map (filter_all _i => fun _ h f hf => Iso_congr (h f hf) (hf.eqOn_coeff ¡e))

theorem box_isoOn_of_le (hu : GBound R ((IsoOn k T X).box D) u r) (hk : k' ≤ k) :
    GBound R ((IsoOn k' T X).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => IsoOn_of_le (h f hf) hk))

theorem box_isoOn_mono (hu : GBound R ((IsoOn k T X).box D) u r) (hT : Ev (T' ⊆ T))
    (hX : Ev (X' ⊆ X)) :
    GBound R ((IsoOn k T' X').box D) u r :=
  hu.map (filter_all _i => fun _ h f hf => IsoOn_mono (h f hf) ¡hT ¡hX)

theorem box_isoOn_congr (hu : GBound R ((IsoOn k T X).box D) u r)
    (e : Ev (D.At (∀ t ∈ T, EqOn (u t) (v t) X))) :
    GBound R ((IsoOn k T X).box D) v r :=
  hu.map (filter_all _i => fun _ h f hf => IsoOn_congr (h f hf) (hf.eqOnX_coeff ¡e))

theorem box_rgOn_of_le (hu : GBound R ((RgOn k j T X).box D) u r) (hk : k' ≤ k) (hj : j' ≤ j) :
    GBound R ((RgOn k' j' T X).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => RgOn_of_le (h f hf) hk hj))

theorem box_rgOn_mono (hu : GBound R ((RgOn k j T X).box D) u r) (hT : Ev (T' ⊆ T))
    (hX : Ev (X' ⊆ X)) :
    GBound R ((RgOn k j T' X').box D) u r :=
  hu.map (filter_all _i => fun _ h f hf => RgOn_mono (h f hf) ¡hT ¡hX)

theorem box_rgOn_congr (hu : GBound R ((RgOn k j T X).box D) u r)
    (e : Ev (D.At (∀ t ∈ T, EqOn (u t) (v t) X))) :
    GBound R ((RgOn k j T X).box D) v r :=
  hu.map (filter_all _i => fun _ h f hf => RgOn_congr (h f hf) (hf.eqOnX_coeff ¡e))

theorem box_ws_of_le (hu : GBound R ((WS s j T).box D) u r) (hs : s' ≤ s) (hj : j' ≤ j) :
    GBound R ((WS s' j' T).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => WS_of_le (h f hf) hs hj))

theorem box_ws_mono (hu : GBound R ((WS s j T).box D) u r) (hT : Ev (T' ⊆ T)) :
    GBound R ((WS s j T').box D) u r :=
  hu.map (filter_all _i => fun _ h f hf => WS_mono (h f hf) ¡hT)

theorem box_ws_congr (hu : GBound R ((WS s j T).box D) u r) (e : Ev (D.At (EqOn u v T))) :
    GBound R ((WS s j T).box D) v r :=
  hu.map (filter_all _i => fun _ h f hf => WS_congr (h f hf) (hf.eqOn_coeff ¡e))

theorem box_tri_of_le (hu : GBound R ((Tri s j T).box D) u r) (hs : s' ≤ s) (hj : j' ≤ j) :
    GBound R ((Tri s' j' T).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => Tri_of_le (h f hf) hs hj))

theorem box_tri_mono (hu : GBound R ((Tri s j T).box D) u r) (hT : Ev (T' ⊆ T)) :
    GBound R ((Tri s j T').box D) u r :=
  hu.map (filter_all _i => fun _ h f hf => Tri_mono (h f hf) ¡hT)

theorem box_tri_congr (hu : GBound R ((Tri s j T).box D) u r) (e : Ev (D.At (EqOn u v T))) :
    GBound R ((Tri s j T).box D) v r :=
  hu.map (filter_all _i => fun _ h f hf => Tri_congr (h f hf) (hf.eqOn_coeff ¡e))

end

include rel in
theorem of_all_fin {ι H : Type*} [Finite ι] [Nonempty ι]
    [AddCommGroup H] [Module ℝ H] {p : Hy (ι → Gauge H)} {x : Hy H}
    (hp : Ev (∀ i, (p i).Valid))
    (h : ∀ i : ι, GBound R (p i) x r) : GBound R (Gauge.all p) x r := by
  refine (gbound_all_iff hp).mpr fun i => ?_
  have hi : Std 0 i :=
    (Std.const univ).of_mem_finite (.of_forall (finite_univ)) (.of_forall (mem_univ _))
  obtain ⟨j, hj⟩ := std_zero_iff.mp hi
  exact (h j).map (hj.mono fun e _ => by rw [e]; exact id)

section

variable {u : Hy (Ground E)}

theorem tri_ws (hu : GBound R (Tri s j T) u r) (hs : s' ≤ s-j') (hj : j' ≤ j) :
    GBound R (WS s' j' T) u r :=
  hu.map (.of_forall (fun _ h => Tri_ws h hs hj))

theorem tri_ws_zero (hu : GBound R (Tri s j T) u r) :
    GBound R (WS s 0 T) u r :=
  hu.map (.of_forall (fun _ h => Tri_ws_zero h))

theorem ws_tri (hu : GBound R (WS s j T) u r) :
    GBound R (Tri s j T) u r :=
  hu.map (.of_forall (fun _ h => WS_tri h))

include rel in
theorem tri_of_ws (hu : ∀ i ≤ j, GBound R (WS (s-i) i T) u r) :
    GBound R (Tri s j T) u r :=
  of_all_fin (.of_forall fun _ => WS_valid) fun i => hu i (Nat.le_of_lt_succ i.2)

section
omit [NormedSpace ℝ E]

theorem iso_rg (hu : GBound R (Iso k T) u r) (hk : k'+j ≤ k) :
    GBound R (Rg k' j T) u r :=
  hu.map (.of_forall (fun _ h => Iso_rg h hk))

theorem isoOn_rg (hu : GBound R (IsoOn k T X) u r) (hk : k'+j ≤ k) :
    GBound R (RgOn k' j T X) u r :=
  hu.map (.of_forall (fun _ h => IsoOn_rg h hk))

end

include rel

theorem rg_iso (hu : GBound R (Rg k k T) u r) :
    GBound R (Iso k T) u r :=
  hu.map_constant (2^k) (.of_forall (fun h => Rg_iso h))

theorem rgOn_iso (hu : GBound R (RgOn k k T X) u r) :
    GBound R (IsoOn k T X) u r :=
  hu.map_constant (2^k) (.of_forall (fun h => RgOn_iso h))

variable [RegAPI] [FiniteDimensional ℝ E]

theorem ws_rg (hu : GBound R (WS (k+2) j T) u r) :
    GBound R (Rg k j T) u r :=
  let ⟨C,_,g⟩ := WS_rg (E := E) k
  hu.map_constant C (.of_forall (fun h => g h))

theorem rg_ws (hu : GBound R (Rg (k+1) j T) u r) (hp : Ev (u.Per T)) :
    GBound R (WS k j T) u r :=
  let ⟨C,_,g⟩ := Rg_ws (E := E) k
  hu.map_constant C (filter_all _i => fun _ h => g h ¡hp)

theorem tri_iso (hu : GBound R (Tri (k+2) k T) u r) :
    GBound R (Iso k T) u r :=
  let ⟨C,_,g⟩ := Tri_iso (E := E) k
  hu.map_constant C (.of_forall (fun h => g h))

theorem iso_tri (hu : GBound R (Iso (k+1) T) u r) (hp : Ev (u.Per T)) :
    GBound R (Tri k k T) u r :=
  let ⟨C,_,g⟩ := Iso_tri (E := E) k
  hu.map_constant C (filter_all _i => fun _ h => g h ¡hp)

end

section

variable {u : HC (Ground E)}

theorem box_tri_ws (hu : GBound R ((Tri s j T).box D) u r) (hs : s' ≤ s-j') (hj : j' ≤ j) :
    GBound R ((WS s' j' T).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => Tri_ws (h f hf) hs hj))

theorem box_tri_ws_zero (hu : GBound R ((Tri s j T).box D) u r) :
    GBound R ((WS s 0 T).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => Tri_ws_zero (h f hf)))

theorem box_ws_tri (hu : GBound R ((WS s j T).box D) u r) :
    GBound R ((Tri s j T).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => WS_tri (h f hf)))

include rel in
theorem box_tri_of_ws (hu : ∀ i ≤ j, GBound R ((WS (s-i) i T).box D) u r) :
    GBound R ((Tri s j T).box D) u r := by
  simp only [Tri, box_all]
  exact of_all_fin (.of_forall fun _ => WS_valid.box _) fun i => hu i (Nat.le_of_lt_succ i.2)

theorem box_iso_rg (hu : GBound R ((Iso k T).box D) u r) (hk : k'+j ≤ k) :
    GBound R ((Rg k' j T).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => Iso_rg (h f hf) hk))

theorem box_isoOn_rg (hu : GBound R ((IsoOn k T X).box D) u r) (hk : k'+j ≤ k) :
    GBound R ((RgOn k' j T X).box D) u r :=
  hu.map (.of_forall (fun _ h f hf => IsoOn_rg (h f hf) hk))

include rel

theorem box_rg_iso (hu : GBound R ((Rg k k T).box D) u r) :
    GBound R ((Iso k T).box D) u r :=
  hu.map_constant (2^k) (.of_forall (fun h f hf => Rg_iso (h f hf)))

theorem box_rgOn_iso (hu : GBound R ((RgOn k k T X).box D) u r) :
    GBound R ((IsoOn k T X).box D) u r :=
  hu.map_constant (2^k) (.of_forall (fun h f hf => RgOn_iso (h f hf)))

variable [RegAPI] [FiniteDimensional ℝ E]

theorem box_ws_rg (hu : GBound R ((WS (k+2) j T).box D) u r) :
    GBound R ((Rg k j T).box D) u r :=
  let ⟨C,_,g⟩ := WS_rg (E := E) k
  hu.map_constant C (.of_forall (fun h f hf => g (h f hf)))

theorem box_rg_ws (hu : GBound R ((Rg (k+1) j T).box D) u r) (hp : Ev (D.At (u.Per T))) :
    GBound R ((WS k j T).box D) u r :=
  let ⟨C,_,g⟩ := Rg_ws (E := E) k
  hu.map_constant C (filter_all _i => fun _ h f hf => g (h f hf) (hf.per_coeff ¡hp))

theorem box_tri_iso (hu : GBound R ((Tri (k+2) k T).box D) u r) :
    GBound R ((Iso k T).box D) u r :=
  let ⟨C,_,g⟩ := Tri_iso (E := E) k
  hu.map_constant C (.of_forall (fun h f hf => g (h f hf)))

theorem box_iso_tri (hu : GBound R ((Iso (k+1) T).box D) u r) (hp : Ev (D.At (u.Per T))) :
    GBound R ((Tri k k T).box D) u r :=
  let ⟨C,_,g⟩ := Iso_tri (E := E) k
  hu.map_constant C (filter_all _i => fun _ h f hf => g (h f hf) (hf.per_coeff ¡hp))

end

/-! ## Differentiating -/

section
variable {A B C Z : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]
  {p : Hy (Gauge A)} {q : Hy (Gauge B)} {s₁ : Hy (Gauge C)} {w : Hy (Gauge Z)}
  {a : Hy A} {β : Hy B} {c : Hy C} {z : Hy Z}

include rel

theorem map_pair (ha : GBound R p a r) (hb : GBound R q β r)
    (hp : EvValid p) (hq : EvValid q)
    (h : Ev (∀ t, p a t → q β t → w z t)) :
    GBound R w z r :=
  have h' : GBound R (p.prod q) (a, β) r := (hp.prod_iff hq).mpr ⟨ha, hb⟩
  h'.map (filter_all _i => fun _ h' => (¡h) _ h'.1 h'.2)

theorem map_triple (ha : GBound R p a r) (hb : GBound R q β r) (hc : GBound R s₁ c r)
    (hp : EvValid p) (hq : EvValid q) (hs : EvValid s₁)
    (h : Ev (∀ t, p a t → q β t → s₁ c t → w z t)) :
    GBound R w z r :=
  have h' : GBound R (p.prod q) (a, β) r := (hp.prod_iff hq).mpr ⟨ha, hb⟩
  h'.map_pair hc (filter_all _i => (¡hp).prod ¡hq) hs
    (filter_all _i => fun _ h' => (¡h) _ h'.1 h'.2)

end

section

variable {u : Hy (Ground E)}

theorem iso_derivSlice (hu : GBound R (Iso (k+1) T) u r) (hc : Ev (u.Class 1 T))
    (hT : Ev (Span T)) (i) :
    GBound R (Iso k T) (u.derivSlice i) r :=
  hu.map (filter_all _i => fun _ h =>
    Iso_derivSlice h ¡hc ¡hT i)

theorem iso_j1 (hu : GBound R (Iso (k+1) T) u r) (hc : Ev (u.Class 1 T)) (hT : Ev (Span T)) :
    GBound R (Iso k T) u.j1 r :=
  hu.map (filter_all _i => fun _ h =>
    Iso_j1 h ¡hc ¡hT)

theorem iso_j2 (hu : GBound R (Iso (k+2) T) u r) (hc : Ev (u.Class 2 T)) (hT : Ev (Span T)) :
    GBound R (Iso k T) u.j2 r :=
  hu.map (filter_all _i => fun _ h =>
    Iso_j2 h ¡hc ¡hT)

theorem isoOn_derivSlice (hu : GBound R (IsoOn (k+1) T X) u r) (hc : Ev (u.ClassOn 1 T X))
    (hT : Ev (Span T)) (hX : Ev (IsOpen X)) (hv : Ev (Convex ℝ X)) (i) :
    GBound R (IsoOn k T X) (u.derivSlice i) r :=
  hu.map (filter_all _i => fun _ h =>
    IsoOn_derivSlice h ¡hc ¡hT ¡hX ¡hv i)

theorem isoOn_j1 (hu : GBound R (IsoOn (k+1) T X) u r) (hc : Ev (u.ClassOn 1 T X))
    (hT : Ev (Span T)) (hX : Ev (IsOpen X)) (hv : Ev (Convex ℝ X)) :
    GBound R (IsoOn k T X) u.j1 r :=
  hu.map (filter_all _i => fun _ h =>
    IsoOn_j1 h ¡hc ¡hT ¡hX ¡hv)

theorem isoOn_j2 (hu : GBound R (IsoOn (k+2) T X) u r) (hc : Ev (u.ClassOn 2 T X))
    (hT : Ev (Span T)) (hX : Ev (IsOpen X)) (hv : Ev (Convex ℝ X)) :
    GBound R (IsoOn k T X) u.j2 r :=
  hu.map (filter_all _i => fun _ h =>
    IsoOn_j2 h ¡hc ¡hT ¡hX ¡hv)

variable [RegAPI] [FiniteDimensional ℝ E]

theorem rgOn_dt (hu : GBound R (RgOn k (j+1) T X) u r) (hc : Ev (u.ClassOn 1 T X))
    (hT : Ev (Span T)) :
    GBound R (RgOn k j T X) u.dt r :=
  hu.map (filter_all _i => fun _ h =>
    RgOn_dt h ¡hc ¡hT)

theorem rgOn_dx (hu : GBound R (RgOn (k+1) j T X) u r) (hc : Ev (u.ClassOn 1 T X))
    (hX : Ev (IsOpen X)) (i) :
    GBound R (RgOn k j T X) (u.dx i) r :=
  hu.map (filter_all _i => fun _ h =>
    RgOn_dx h ¡hc ¡hX i)

section
include rel

theorem rgOn_of_dt (hu : GBound R (RgOn k 0 T X) u r) (ht : GBound R (RgOn k j T X) u.dt r)
    (hc : Ev (u.ClassOn 1 T X)) (hT : Ev (Span T)) :
    GBound R (RgOn k (j+1) T X) u r :=
  hu.map_pair ht RgOn_evValid RgOn_evValid (filter_all _i => fun _ h g =>
    (RgOn_dt_iff ¡hc ¡hT).mpr ⟨h, g⟩)

theorem rgOn_j1 (hu : GBound R (RgOn (k+1) j T X) u r) (ht : GBound R (RgOn k j T X) u.dt r)
    (hc : Ev (u.ClassOn 1 T X)) (hX : Ev (IsOpen X)) :
    GBound R (RgOn k j T X) u.j1 r :=
  hu.map_pair ht RgOn_evValid RgOn_evValid (filter_all _i => fun _ h g =>
    RgOn_j1 h g ¡hc ¡hX)

theorem rgOn_j2x (hu : GBound R (RgOn (k+2) j T X) u r)
    (ht : GBound R (RgOn (k+1) j T X) u.dt r) (hc : Ev (u.ClassOn 2 T X)) (hX : Ev (IsOpen X)) :
    GBound R (RgOn k j T X) u.j2x r :=
  hu.map_pair ht RgOn_evValid RgOn_evValid (filter_all _i => fun _ h g =>
    RgOn_j2x h g ¡hc ¡hX)

theorem rgOn_j2 (hu : GBound R (RgOn (k+2) j T X) u r) (ht : GBound R (RgOn (k+1) j T X) u.dt r)
    (htt : GBound R (RgOn k j T X) u.dt.dt r) (hc : Ev (u.ClassOn 2 T X)) (hX : Ev (IsOpen X)) :
    GBound R (RgOn k j T X) u.j2 r :=
  hu.map_triple ht htt RgOn_evValid RgOn_evValid RgOn_evValid (filter_all _i => fun _ h g g' =>
    RgOn_j2 h g g' ¡hc ¡hX)

end

theorem ws_dt (hu : GBound R (WS s (j+1) T) u r) (hc : Ev (u.Class 1 T)) (hT : Ev (Span T)) :
    GBound R (WS s j T) u.dt r :=
  hu.map (filter_all _i => fun _ h =>
    WS_dt h ¡hc ¡hT)

theorem ws_dx (hu : GBound R (WS (s+1) j T) u r) (hc : Ev (u.Class 1 T)) (i) :
    GBound R (WS s j T) (u.dx i) r :=
  hu.map (filter_all _i => fun _ h =>
    WS_dx h ¡hc i)

section
include rel

theorem ws_of_dt (hu : GBound R (WS s 0 T) u r) (ht : GBound R (WS s j T) u.dt r)
    (hc : Ev (u.Class 1 T)) (hT : Ev (Span T)) :
    GBound R (WS s (j+1) T) u r :=
  hu.map_pair ht WS_evValid WS_evValid (filter_all _i => fun _ h g =>
    (WS_dt_iff ¡hc ¡hT).mpr ⟨h, g⟩)

theorem ws_j1 (hu : GBound R (WS (s+1) j T) u r) (ht : GBound R (WS s j T) u.dt r)
    (hc : Ev (u.Class 1 T)) :
    GBound R (WS s j T) u.j1 r :=
  hu.map_pair ht WS_evValid WS_evValid (filter_all _i => fun _ h g =>
    WS_j1 h g ¡hc)

theorem ws_j2x (hu : GBound R (WS (s+2) j T) u r) (ht : GBound R (WS (s+1) j T) u.dt r)
    (hc : Ev (u.Class 2 T)) :
    GBound R (WS s j T) u.j2x r :=
  hu.map_pair ht WS_evValid WS_evValid (filter_all _i => fun _ h g =>
    WS_j2x h g ¡hc)

theorem ws_j2 (hu : GBound R (WS (s+2) j T) u r) (ht : GBound R (WS (s+1) j T) u.dt r)
    (htt : GBound R (WS s j T) u.dt.dt r) (hc : Ev (u.Class 2 T)) :
    GBound R (WS s j T) u.j2 r :=
  hu.map_triple ht htt WS_evValid WS_evValid WS_evValid (filter_all _i => fun _ h g g' =>
    WS_j2 h g g' ¡hc)

end

theorem tri_dt (hu : GBound R (Tri s (j+1) T) u r) (hc : Ev (u.Class 1 T)) (hT : Ev (Span T)) :
    GBound R (Tri (s-1) j T) u.dt r :=
  hu.map (filter_all _i => fun _ h =>
    Tri_dt h ¡hc ¡hT)

theorem tri_dx (hu : GBound R (Tri s j T) u r) (hc : Ev (u.Class 1 T)) (i) :
    GBound R (Tri (s-1) j T) (u.dx i) r :=
  hu.map (filter_all _i => fun _ h =>
    Tri_dx h ¡hc i)

theorem tri_j1 (hu : GBound R (Tri s (j+1) T) u r) (hc : Ev (u.Class 1 T)) (hT : Ev (Span T)) :
    GBound R (Tri (s-1) j T) u.j1 r :=
  hu.map (filter_all _i => fun _ h =>
    Tri_j1 h ¡hc ¡hT)

theorem tri_j2x (hu : GBound R (Tri s (j+1) T) u r) (hc : Ev (u.Class 2 T)) (hT : Ev (Span T)) :
    GBound R (Tri (s-2) j T) u.j2x r :=
  hu.map (filter_all _i => fun _ h =>
    Tri_j2x h ¡hc ¡hT)

theorem tri_j2 (hu : GBound R (Tri s (j+2) T) u r) (hc : Ev (u.Class 2 T)) (hT : Ev (Span T)) :
    GBound R (Tri (s-2) j T) u.j2 r :=
  hu.map (filter_all _i => fun _ h =>
    Tri_j2 h ¡hc ¡hT)

section
include rel

theorem tri_of_dt (hu : GBound R (WS s 0 T) u r) (ht : GBound R (Tri (s-1) j T) u.dt r)
    (hc : Ev (u.Class 1 T)) (hT : Ev (Span T)) :
    GBound R (Tri s (j+1) T) u r :=
  hu.map_pair ht WS_evValid Tri_evValid (filter_all _i => fun _ h g =>
    (Tri_dt_iff ¡hc ¡hT).mpr ⟨h, g⟩)

end

end

section

variable {u : HC (Ground E)}

theorem box_iso_derivSlice (hu : GBound R ((Iso (k+1) T).box D) u r)
    (hc : Ev (D.At (u.Class 1 T))) (hT : Ev (Span T)) (i) :
    GBound R ((Iso k T).box D) (u.derivSlice i) r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Iso_derivSlice (h f hf) c ¡hT i
    Iso_congr e (hf.derivSlice_coeff ¡hc i))

theorem box_iso_j1 (hu : GBound R ((Iso (k+1) T).box D) u r) (hc : Ev (D.At (u.Class 1 T)))
    (hT : Ev (Span T)) :
    GBound R ((Iso k T).box D) u.j1 r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Iso_j1 (h f hf) c ¡hT
    Iso_congr e (hf.j1_coeff ¡hc))

theorem box_iso_j2 (hu : GBound R ((Iso (k+2) T).box D) u r) (hc : Ev (D.At (u.Class 2 T)))
    (hT : Ev (Span T)) :
    GBound R ((Iso k T).box D) u.j2 r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Iso_j2 (h f hf) c ¡hT
    Iso_congr e (hf.j2_coeff ¡hc))

theorem box_isoOn_derivSlice (hu : GBound R ((IsoOn (k+1) T X).box D) u r)
    (hc : Ev (D.At (u.ClassOn 1 T X))) (hT : Ev (Span T)) (hX : Ev (IsOpen X))
    (hv : Ev (Convex ℝ X)) (i) :
    GBound R ((IsoOn k T X).box D) (u.derivSlice i) r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.classOn_coeff ¡hc
    have e := IsoOn_derivSlice (h f hf) c ¡hT ¡hX ¡hv i
    IsoOn_congr e (hf.derivSlice_coeffOn ¡hc i))

theorem box_isoOn_j1 (hu : GBound R ((IsoOn (k+1) T X).box D) u r)
    (hc : Ev (D.At (u.ClassOn 1 T X))) (hT : Ev (Span T)) (hX : Ev (IsOpen X))
    (hv : Ev (Convex ℝ X)) :
    GBound R ((IsoOn k T X).box D) u.j1 r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.classOn_coeff ¡hc
    have e := IsoOn_j1 (h f hf) c ¡hT ¡hX ¡hv
    IsoOn_congr e (hf.j1_coeffOn ¡hc))

theorem box_isoOn_j2 (hu : GBound R ((IsoOn (k+2) T X).box D) u r)
    (hc : Ev (D.At (u.ClassOn 2 T X))) (hT : Ev (Span T)) (hX : Ev (IsOpen X))
    (hv : Ev (Convex ℝ X)) :
    GBound R ((IsoOn k T X).box D) u.j2 r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.classOn_coeff ¡hc
    have e := IsoOn_j2 (h f hf) c ¡hT ¡hX ¡hv
    IsoOn_congr e (hf.j2_coeffOn ¡hc))

variable [RegAPI] [FiniteDimensional ℝ E]

theorem box_rgOn_dt (hu : GBound R ((RgOn k (j+1) T X).box D) u r)
    (hc : Ev (D.At (u.ClassOn 1 T X))) (hT : Ev (Span T)) :
    GBound R ((RgOn k j T X).box D) u.dt r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.classOn_coeff ¡hc
    have e := RgOn_dt (h f hf) c ¡hT
    RgOn_congr e (hf.dt_coeffOn ¡hc))

theorem box_rgOn_dx (hu : GBound R ((RgOn (k+1) j T X).box D) u r)
    (hc : Ev (D.At (u.ClassOn 1 T X))) (hX : Ev (IsOpen X)) (i) :
    GBound R ((RgOn k j T X).box D) (u.dx i) r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.classOn_coeff ¡hc
    have e := RgOn_dx (h f hf) c ¡hX i
    RgOn_congr e (hf.dx_coeffOn ¡hc i))

section
include rel

theorem box_rgOn_of_dt (hu : GBound R ((RgOn k 0 T X).box D) u r)
    (ht : GBound R ((RgOn k j T X).box D) u.dt r) (hc : Ev (D.At (u.ClassOn 1 T X)))
    (hT : Ev (Span T)) :
    GBound R ((RgOn k (j+1) T X).box D) u r :=
  hu.map_pair ht (RgOn_evValid.box _) (RgOn_evValid.box _) (filter_all _i => fun _ h g f hf =>
    have c := hf.classOn_coeff ¡hc
    have a := RgOn_congr (g f hf)
      (fun _ t _ x => (hf.dt_coeffOn ¡hc _ t x).symm)
    (RgOn_dt_iff c ¡hT).mpr ⟨h f hf, a⟩)

theorem box_rgOn_j1 (hu : GBound R ((RgOn (k+1) j T X).box D) u r)
    (ht : GBound R ((RgOn k j T X).box D) u.dt r) (hc : Ev (D.At (u.ClassOn 1 T X)))
    (hX : Ev (IsOpen X)) :
    GBound R ((RgOn k j T X).box D) u.j1 r :=
  hu.map_pair ht (RgOn_evValid.box _) (RgOn_evValid.box _) (filter_all _i => fun _ h g f hf =>
    have c := hf.classOn_coeff ¡hc
    have a := RgOn_congr (g f hf)
      (fun _ t _ x => (hf.dt_coeffOn ¡hc _ t x).symm)
    have e := RgOn_j1 (h f hf) a c ¡hX
    RgOn_congr e (hf.j1_coeffOn ¡hc))

theorem box_rgOn_j2x (hu : GBound R ((RgOn (k+2) j T X).box D) u r)
    (ht : GBound R ((RgOn (k+1) j T X).box D) u.dt r) (hc : Ev (D.At (u.ClassOn 2 T X)))
    (hX : Ev (IsOpen X)) :
    GBound R ((RgOn k j T X).box D) u.j2x r :=
  hu.map_pair ht (RgOn_evValid.box _) (RgOn_evValid.box _) (filter_all _i => fun _ h g f hf =>
    have c := hf.classOn_coeff ¡hc
    have a := RgOn_congr (g f hf)
      (fun _ t _ x => (hf.dt_coeffOn (fun _ i => ((¡hc) i).of_le (by decide)) _ t x).symm)
    have e := RgOn_j2x (h f hf) a c ¡hX
    RgOn_congr e (hf.j2x_coeffOn ¡hc))

theorem box_rgOn_j2 (hu : GBound R ((RgOn (k+2) j T X).box D) u r)
    (ht : GBound R ((RgOn (k+1) j T X).box D) u.dt r)
    (htt : GBound R ((RgOn k j T X).box D) u.dt.dt r) (hc : Ev (D.At (u.ClassOn 2 T X)))
    (hX : Ev (IsOpen X)) :
    GBound R ((RgOn k j T X).box D) u.j2 r :=
  hu.map_triple ht htt (RgOn_evValid.box _) (RgOn_evValid.box _) (RgOn_evValid.box _)
    (filter_all _i => fun _ h g g' f hf =>
      have c := hf.classOn_coeff ¡hc
      have a := RgOn_congr (g f hf)
        (fun _ t _ x => (hf.dt_coeffOn (fun _ i => ((¡hc) i).of_le (by decide)) _ t x).symm)
      have a' := RgOn_congr (g' f hf)
        (fun _ t _ x => (hf.dtdt_coeffOn ¡hc _ t x).symm)
      have e := RgOn_j2 (h f hf) a a' c ¡hX
      RgOn_congr e (hf.j2_coeffOn ¡hc))

end

theorem box_ws_dt (hu : GBound R ((WS s (j+1) T).box D) u r) (hc : Ev (D.At (u.Class 1 T)))
    (hT : Ev (Span T)) :
    GBound R ((WS s j T).box D) u.dt r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := WS_dt (h f hf) c ¡hT
    WS_congr e (hf.dt_coeff ¡hc))

theorem box_ws_dx (hu : GBound R ((WS (s+1) j T).box D) u r) (hc : Ev (D.At (u.Class 1 T))) (i) :
    GBound R ((WS s j T).box D) (u.dx i) r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := WS_dx (h f hf) c i
    WS_congr e (hf.dx_coeff ¡hc i))

section
include rel

theorem box_ws_of_dt (hu : GBound R ((WS s 0 T).box D) u r)
    (ht : GBound R ((WS s j T).box D) u.dt r) (hc : Ev (D.At (u.Class 1 T))) (hT : Ev (Span T)) :
    GBound R ((WS s (j+1) T).box D) u r :=
  hu.map_pair ht (WS_evValid.box _) (WS_evValid.box _) (filter_all _i => fun _ h g f hf =>
    have c := hf.class_coeff ¡hc
    have a := WS_congr (g f hf) ((hf.dt_coeff ¡hc).symm)
    (WS_dt_iff c ¡hT).mpr ⟨h f hf, a⟩)

theorem box_ws_j1 (hu : GBound R ((WS (s+1) j T).box D) u r)
    (ht : GBound R ((WS s j T).box D) u.dt r) (hc : Ev (D.At (u.Class 1 T))) :
    GBound R ((WS s j T).box D) u.j1 r :=
  hu.map_pair ht (WS_evValid.box _) (WS_evValid.box _) (filter_all _i => fun _ h g f hf =>
    have c := hf.class_coeff ¡hc
    have a := WS_congr (g f hf) ((hf.dt_coeff ¡hc).symm)
    have e := WS_j1 (h f hf) a c
    WS_congr e (hf.j1_coeff ¡hc))

theorem box_ws_j2x (hu : GBound R ((WS (s+2) j T).box D) u r)
    (ht : GBound R ((WS (s+1) j T).box D) u.dt r) (hc : Ev (D.At (u.Class 2 T))) :
    GBound R ((WS s j T).box D) u.j2x r :=
  hu.map_pair ht (WS_evValid.box _) (WS_evValid.box _) (filter_all _i => fun _ h g f hf =>
    have c := hf.class_coeff ¡hc
    have a := WS_congr (g f hf) ((hf.dt_coeff (fun _ i => ((¡hc) i).of_le (by decide))).symm)
    have e := WS_j2x (h f hf) a c
    WS_congr e (hf.j2x_coeff ¡hc))

theorem box_ws_j2 (hu : GBound R ((WS (s+2) j T).box D) u r)
    (ht : GBound R ((WS (s+1) j T).box D) u.dt r) (htt : GBound R ((WS s j T).box D) u.dt.dt r)
    (hc : Ev (D.At (u.Class 2 T))) :
    GBound R ((WS s j T).box D) u.j2 r :=
  hu.map_triple ht htt (WS_evValid.box _) (WS_evValid.box _) (WS_evValid.box _)
    (filter_all _i => fun _ h g g' f hf =>
      have c := hf.class_coeff ¡hc
      have a := WS_congr (g f hf) ((hf.dt_coeff (fun _ i => ((¡hc) i).of_le (by decide))).symm)
      have a' := WS_congr (g' f hf) ((hf.dtdt_coeff ¡hc).symm)
      have e := WS_j2 (h f hf) a a' c
      WS_congr e (hf.j2_coeff ¡hc))

end

theorem box_tri_dt (hu : GBound R ((Tri s (j+1) T).box D) u r) (hc : Ev (D.At (u.Class 1 T)))
    (hT : Ev (Span T)) :
    GBound R ((Tri (s-1) j T).box D) u.dt r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Tri_dt (h f hf) c ¡hT
    Tri_congr e (hf.dt_coeff ¡hc))

theorem box_tri_dx (hu : GBound R ((Tri s j T).box D) u r) (hc : Ev (D.At (u.Class 1 T))) (i) :
    GBound R ((Tri (s-1) j T).box D) (u.dx i) r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Tri_dx (h f hf) c i
    Tri_congr e (hf.dx_coeff ¡hc i))

theorem box_tri_j1 (hu : GBound R ((Tri s (j+1) T).box D) u r) (hc : Ev (D.At (u.Class 1 T)))
    (hT : Ev (Span T)) :
    GBound R ((Tri (s-1) j T).box D) u.j1 r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Tri_j1 (h f hf) c ¡hT
    Tri_congr e (hf.j1_coeff ¡hc))

theorem box_tri_j2x (hu : GBound R ((Tri s (j+1) T).box D) u r) (hc : Ev (D.At (u.Class 2 T)))
    (hT : Ev (Span T)) :
    GBound R ((Tri (s-2) j T).box D) u.j2x r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Tri_j2x (h f hf) c ¡hT
    Tri_congr e (hf.j2x_coeff ¡hc))

theorem box_tri_j2 (hu : GBound R ((Tri s (j+2) T).box D) u r) (hc : Ev (D.At (u.Class 2 T)))
    (hT : Ev (Span T)) :
    GBound R ((Tri (s-2) j T).box D) u.j2 r :=
  hu.map (filter_all _i => fun _ h f hf =>
    have c := hf.class_coeff ¡hc
    have e := Tri_j2 (h f hf) c ¡hT
    Tri_congr e (hf.j2_coeff ¡hc))

section
include rel

theorem box_tri_of_dt (hu : GBound R ((WS s 0 T).box D) u r)
    (ht : GBound R ((Tri (s-1) j T).box D) u.dt r) (hc : Ev (D.At (u.Class 1 T)))
    (hT : Ev (Span T)) :
    GBound R ((Tri s (j+1) T).box D) u r :=
  hu.map_pair ht (WS_evValid.box _) (Tri_evValid.box _) (filter_all _i => fun _ h g f hf =>
    have c := hf.class_coeff ¡hc
    have a := Tri_congr (g f hf) ((hf.dt_coeff ¡hc).symm)
    (Tri_dt_iff c ¡hT).mpr ⟨h f hf, a⟩)

end

end

/-! ## Linear operations -/

open ContinuousLinearMap

include rel

section

variable {u : Hy (Ground E)} {w : Hy (Ground F)}

theorem iso_clm (hu : GBound R (Iso k T) u r) (L : E →L[ℝ] F) :
    GBound R (Iso k T) (fun t x => L (u t x)) r :=
  hu.map_constant ‖L‖ (.of_forall fun h => Iso_clm h L)

theorem iso_prod (hu : GBound R (Iso k T) u r) (hw : GBound R (Iso k T) w r) :
    GBound R (Iso k T) (fun t x => (u t x, w t x)) r :=
  (Iso_evValid.add (hu.iso_clm (inl ..)) (hw.iso_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem isoOn_clm (hu : GBound R (IsoOn k T X) u r) (L : E →L[ℝ] F) :
    GBound R (IsoOn k T X) (fun t x => L (u t x)) r :=
  hu.map_constant ‖L‖ (.of_forall fun h => IsoOn_clm h L)

theorem isoOn_prod (hu : GBound R (IsoOn k T X) u r) (hw : GBound R (IsoOn k T X) w r) :
    GBound R (IsoOn k T X) (fun t x => (u t x, w t x)) r :=
  (IsoOn_evValid.add (hu.isoOn_clm (inl ..)) (hw.isoOn_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem rgOn_clm (hu : GBound R (RgOn k j T X) u r) (L : E →L[ℝ] F) :
    GBound R (RgOn k j T X) (fun t x => L (u t x)) r :=
  hu.map_constant ‖L‖ (.of_forall fun h => RgOn_clm h L)

theorem rgOn_prod (hu : GBound R (RgOn k j T X) u r) (hw : GBound R (RgOn k j T X) w r) :
    GBound R (RgOn k j T X) (fun t x => (u t x, w t x)) r :=
  (RgOn_evValid.add (hu.rgOn_clm (inl ..)) (hw.rgOn_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem ws_clm (hu : GBound R (WS s j T) u r) (L : E →L[ℝ] F) :
    GBound R (WS s j T) (fun t x => L (u t x)) r :=
  hu.map_constant ‖L‖ (.of_forall fun h => WS_clm h L)

theorem ws_prod (hu : GBound R (WS s j T) u r) (hw : GBound R (WS s j T) w r) :
    GBound R (WS s j T) (fun t x => (u t x, w t x)) r :=
  (WS_evValid.add (hu.ws_clm (inl ..)) (hw.ws_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem tri_clm (hu : GBound R (Tri s j T) u r) (L : E →L[ℝ] F) :
    GBound R (Tri s j T) (fun t x => L (u t x)) r :=
  hu.map_constant ‖L‖ (.of_forall fun h => Tri_clm h L)

theorem tri_prod (hu : GBound R (Tri s j T) u r) (hw : GBound R (Tri s j T) w r) :
    GBound R (Tri s j T) (fun t x => (u t x, w t x)) r :=
  (Tri_evValid.add (hu.tri_clm (inl ..)) (hw.tri_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

end

section

variable {u : HC (Ground E)} {w : HC (Ground F)}

theorem box_iso_clm (hu : GBound R ((Iso k T).box D) u r) (L : E →L[ℝ] F) :
    GBound R ((Iso k T).box D) (fun t x => L (u t x)) r :=
  hu.box_map Iso_evValid ((L.toLinearMap.compLeft _).compLeft _)
    (fun _ h => h.iso_clm L)

theorem box_iso_prod (hu : GBound R ((Iso k T).box D) u r) (hw : GBound R ((Iso k T).box D) w r) :
    GBound R ((Iso k T).box D) (fun t x => (u t x, w t x)) r :=
  ((Iso_evValid.box _).add (hu.box_iso_clm (inl ..)) (hw.box_iso_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem box_isoOn_clm (hu : GBound R ((IsoOn k T X).box D) u r) (L : E →L[ℝ] F) :
    GBound R ((IsoOn k T X).box D) (fun t x => L (u t x)) r :=
  hu.box_map IsoOn_evValid ((L.toLinearMap.compLeft _).compLeft _)
    (fun _ h => h.isoOn_clm L)

theorem box_isoOn_prod (hu : GBound R ((IsoOn k T X).box D) u r)
    (hw : GBound R ((IsoOn k T X).box D) w r) :
    GBound R ((IsoOn k T X).box D) (fun t x => (u t x, w t x)) r :=
  ((IsoOn_evValid.box _).add (hu.box_isoOn_clm (inl ..)) (hw.box_isoOn_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem box_rgOn_clm (hu : GBound R ((RgOn k j T X).box D) u r) (L : E →L[ℝ] F) :
    GBound R ((RgOn k j T X).box D) (fun t x => L (u t x)) r :=
  hu.box_map RgOn_evValid ((L.toLinearMap.compLeft _).compLeft _)
    (fun _ h => h.rgOn_clm L)

theorem box_rgOn_prod (hu : GBound R ((RgOn k j T X).box D) u r)
    (hw : GBound R ((RgOn k j T X).box D) w r) :
    GBound R ((RgOn k j T X).box D) (fun t x => (u t x, w t x)) r :=
  ((RgOn_evValid.box _).add (hu.box_rgOn_clm (inl ..)) (hw.box_rgOn_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem box_ws_clm (hu : GBound R ((WS s j T).box D) u r) (L : E →L[ℝ] F) :
    GBound R ((WS s j T).box D) (fun t x => L (u t x)) r :=
  hu.box_map WS_evValid ((L.toLinearMap.compLeft _).compLeft _)
    (fun _ h => h.ws_clm L)

theorem box_ws_prod (hu : GBound R ((WS s j T).box D) u r)
    (hw : GBound R ((WS s j T).box D) w r) :
    GBound R ((WS s j T).box D) (fun t x => (u t x, w t x)) r :=
  ((WS_evValid.box _).add (hu.box_ws_clm (inl ..)) (hw.box_ws_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

theorem box_tri_clm (hu : GBound R ((Tri s j T).box D) u r) (L : E →L[ℝ] F) :
    GBound R ((Tri s j T).box D) (fun t x => L (u t x)) r :=
  hu.box_map Tri_evValid ((L.toLinearMap.compLeft _).compLeft _)
    (fun _ h => h.tri_clm L)

theorem box_tri_prod (hu : GBound R ((Tri s j T).box D) u r)
    (hw : GBound R ((Tri s j T).box D) w r) :
    GBound R ((Tri s j T).box D) (fun t x => (u t x, w t x)) r :=
  ((Tri_evValid.box _).add (hu.box_tri_clm (inl ..)) (hw.box_tri_clm (inr ..))).congr
    (Ev.of_forall (by intro; funext; exact Prod.ext (add_zero _) (zero_add _)))

end

/-! ## Slices -/

omit rel in
theorem box_cube_apply {A G : Type*} [SeminormedAddCommGroup A]
    [AddCommGroup G] [Module ℝ G]
    {p : Hy (Gauge G)} {S : Hy (Set A)} {f : HC (A → G)}
    (hf : GBound R ((p.cube k S).box D) f r)
    {x : Hy A} (hx : Ev (x ∈ S)) : GBound R (p.box D) (f x) r :=
  (gbound_box_cube_flip.mp hf).cube_apply hx

theorem cube_zero_of_apply {A G : Type*} [SeminormedAddCommGroup A]
    [AddCommGroup G] [Module ℝ G]
    {p : Hy (Gauge G)} {S : Hy (Set A)} {f : Hy (A → G)}
    (hp : EvValid p)
    (h : ∀ x : Hy A, Ev (x ∈ S) → GBound R p (f x) r) :
    GBound R (p.cube 0 S) f r :=
  let ⟨_,ht,h0,h⟩ := hp.uniform_const (· ∈ S) f r h
  ⟨_, filter_all _i => cube_zero_iff.mpr ⟨¡h0,¡h⟩, ht⟩

theorem ws_zero {u : Hy (Ground E)}
    (hu : ∀ t : Hy ℝ, Ev (t ∈ T) → GBound R (torGauge (sob s)) (u t) r) :
    GBound R (WS s 0 T) u r :=
  cube_zero_of_apply (torGauge_evValid _) hu

theorem box_ws_zero {u : HC (Ground E)}
    (hu : ∀ t : Hy ℝ, Ev (t ∈ T) → GBound R ((torGauge (sob s)).box D) (u t) r) :
    GBound R ((WS s 0 T).box D) u r :=
  gbound_box_cube_flip.mpr (cube_zero_of_apply ((torGauge_evValid _).box _) hu)

theorem isoOn_of_rg {u : Hy (Ground E)}
    (hu : ∀ i j, i+j = k → GBound R (RgOn i j T X) u r) :
    GBound R (IsoOn k T X) u r := by
  simp only [GBound, IsoOn_iff]
  exact (EvValid.cube_curry_iff (ofNorm_valid.evValid)).mpr fun _ _ h =>
    hu _ _ ((Nat.add_comm ..).trans h)

theorem box_isoOn_of_rg {u : HC (Ground E)}
    (hu : ∀ i j, i+j = k → GBound R ((RgOn i j T X).box D) u r) :
    GBound R ((IsoOn k T X).box D) u r :=
  IsoOn_evValid.box_iff.mpr fun _ hf =>
    isoOn_of_rg fun i j h => (hu i j h).face_coeff hf

/-! ## Operators on slices -/

section
variable {A G H : Type*} [SeminormedAddCommGroup A]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
  {p : Hy (Gauge G)} {q : Hy (Gauge H)} {S : Hy (Set A)}
  {f : Hy (A → G)} {g : HC (A → G)} {c : Hy ℝ}

theorem cube_map_linear (hf : GBound R (p.cube k S) f r)
    (hp : EvValid p) (hq : EvValid q)
    (L : Hy (G →ₗ[ℝ] H)) (h : ∀ x : Hy G, GBound R p x r → GBound R q (L x) c) :
    GBound R (q.cube k S) (fun t => L (f t)) c :=
  hq.cube_box_iff.mpr fun _ hd _ ha hs =>
    (hf.cube_box hp hd ha hs).box_map hq L h

theorem box_cube_map_linear (hg : GBound R ((p.cube k S).box D) g r)
    (hp : EvValid p) (hq : EvValid q)
    (L : Hy (G →ₗ[ℝ] H)) (h : ∀ x : Hy G, GBound R p x r → GBound R q (L x) c) :
    GBound R ((q.cube k S).box D) (fun t => L (g t)) c :=
  hg.box_map (hq.cube ..) (L.compLeft _) fun _ hf => hf.cube_map_linear hp hq L h

variable {q : Hy (Gauge G)}

theorem cube_sub_map (hf : GBound R (p.cube k S) f r)
    (hp : EvValid p) (hq : EvValid q)
    (L : Hy (G →ₗ[ℝ] G)) (h : ∀ x : Hy G, GBound R p x r → GBound R q (x - L x) c) :
    GBound R (q.cube k S) (f - (fun t => L (f t))) c :=
  hq.cube_box_iff.mpr fun _ hd _ ha hs =>
    (hf.cube_box hp hd ha hs).box_sub_map hq L h

theorem box_cube_sub_map (hg : GBound R ((p.cube k S).box D) g r)
    (hp : EvValid p) (hq : EvValid q)
    (L : Hy (G →ₗ[ℝ] G)) (h : ∀ x : Hy G, GBound R p x r → GBound R q (x - L x) c) :
    GBound R ((q.cube k S).box D) (g - (fun t => L (g t))) c :=
  hg.box_sub_map (hq.cube ..) (L.compLeft _) fun _ hf => hf.cube_sub_map hp hq L h

end

section

variable [ParaPhysAPI] [FiniteDimensional ℝ E] {O : Hy (Set (V 3))}

section

variable {u : Hy (Ground E)}

theorem ws_extendPhys (hu : GBound R (WS s j T) u r) (st : Stencil 3) (hs : 5 ≤ s)
    (hO : Ev (IsOpen O)) :
    GBound R (WS s j T) (fun t => st.extendPhys O (u t)) r :=
  hu.cube_map_linear (torGauge_evValid _) (torGauge_evValid _) (st.extendPhys O)
    fun _ h => h.extendPhys st (by norm_num; exact hs) hO

theorem tri_extendPhys (hu : GBound R (Tri s j T) u r) (st : Stencil 3) (hs : j + 5 ≤ s)
    (hO : Ev (IsOpen O)) :
    GBound R (Tri s j T) (fun t => st.extendPhys O (u t)) r :=
  tri_of_ws fun i hi =>
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    (hu.tri_ws le_rfl hi).ws_extendPhys st (by linarith) hO

theorem iso_extendPhys [RegAPI] (hu : GBound R (Iso (k+6) T) u r) (hp : Ev (u.Per T))
    (st : Stencil 3) (hO : Ev (IsOpen O)) :
    GBound R (Iso k T) (fun t => st.extendPhys O (u t)) r :=
  ((((hu.iso_tri (k := k+5) hp).tri_of_le (show (k : ℝ)+5 ≤ _ by simp)
    (show k ≤ k + 5 by omega)).tri_extendPhys st le_rfl hO).tri_of_le
      (by linarith) le_rfl).tri_iso

theorem ws_smoothPhys (hu : GBound R (WS s j T) u r) (st : Stencil 3) (hl : 5 ≤ s')
    (hs : s ≤ s') (N : Hy ℕ) :
    GBound R (WS s' j T) (fun t => st.smoothPhys N (u t))
      (dyad N ^ (s'-s) * r) :=
  hu.cube_map_linear (torGauge_evValid _) (torGauge_evValid _) (st.smoothPhys N)
    fun _ h => h.smoothPhys st (by norm_num; exact hl) hs N

theorem ws_sub_smoothPhys (hu : GBound R (WS s j T) u r) (st : Stencil 3) (hl : 5 ≤ s)
    (hs : s' ≤ s) (N : Hy ℕ) :
    GBound R (WS s' j T) (u - (fun t => st.smoothPhys N (u t)))
      (dyad N ^ (s'-s) * r) :=
  hu.cube_sub_map (torGauge_evValid _) (torGauge_evValid _) (st.smoothPhys N)
    fun _ h => h.sub_smoothPhys st (by norm_num; exact hl) hs N

theorem ws_avgSmoothPhys (hu : GBound R (WS s j T) u r) (st : Stencil 3) (hl : 5 ≤ s')
    (hs : s ≤ s') (N : Hy ℕ) {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R (WS s' j T) (fun t => st.avgSmoothPhys N l (u t))
      (dyad (N+l) ^ (s'-s) * r) :=
  hu.cube_map_linear (torGauge_evValid _) (torGauge_evValid _) (st.avgSmoothPhys N l)
    fun _ h => h.avgSmoothPhys st (by norm_num; exact hl) hs N h0

theorem ws_sub_avgSmoothPhys (hu : GBound R (WS s j T) u r) (st : Stencil 3) (hl : 5 ≤ s)
    (hs : s' ≤ s) (N : Hy ℕ) {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R (WS s' j T) (u - (fun t => st.avgSmoothPhys N l (u t)))
      (dyad N ^ (s'-s) * r) :=
  hu.cube_sub_map (torGauge_evValid _) (torGauge_evValid _) (st.avgSmoothPhys N l)
    fun _ h => h.sub_avgSmoothPhys st (by norm_num; exact hl) hs N h0

end

section

variable {u : HC (Ground E)}

theorem box_ws_extendPhys (hu : GBound R ((WS s j T).box D) u r) (st : Stencil 3) (hs : 5 ≤ s)
    (hO : Ev (IsOpen O)) :
    GBound R ((WS s j T).box D) (fun t => st.extendPhys O (u t)) r :=
  hu.box_cube_map_linear (torGauge_evValid _) (torGauge_evValid _) (st.extendPhys O)
    fun _ h => h.extendPhys st (by norm_num; exact hs) hO

theorem box_tri_extendPhys (hu : GBound R ((Tri s j T).box D) u r) (st : Stencil 3)
    (hs : j + 5 ≤ s) (hO : Ev (IsOpen O)) :
    GBound R ((Tri s j T).box D) (fun t => st.extendPhys O (u t)) r :=
  box_tri_of_ws fun i hi =>
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    (hu.box_tri_ws le_rfl hi).box_ws_extendPhys st (by linarith) hO

theorem box_iso_extendPhys [RegAPI] (hu : GBound R ((Iso (k+6) T).box D) u r)
    (hp : Ev (D.At (u.Per T))) (st : Stencil 3) (hO : Ev (IsOpen O)) :
    GBound R ((Iso k T).box D) (fun t => st.extendPhys O (u t)) r :=
  ((((hu.box_iso_tri (k := k+5) hp).box_tri_of_le (show (k : ℝ)+5 ≤ _ by simp)
    (show k ≤ k + 5 by omega)).box_tri_extendPhys st le_rfl hO).box_tri_of_le
      (by linarith) le_rfl).box_tri_iso

theorem box_ws_smoothPhys (hu : GBound R ((WS s j T).box D) u r) (st : Stencil 3) (hl : 5 ≤ s')
    (hs : s ≤ s') (N : Hy ℕ) :
    GBound R ((WS s' j T).box D) (fun t => st.smoothPhys N (u t))
      (dyad N ^ (s'-s) * r) :=
  hu.box_cube_map_linear (torGauge_evValid _) (torGauge_evValid _) (st.smoothPhys N)
    fun _ h => h.smoothPhys st (by norm_num; exact hl) hs N

theorem box_ws_sub_smoothPhys (hu : GBound R ((WS s j T).box D) u r) (st : Stencil 3)
    (hl : 5 ≤ s) (hs : s' ≤ s) (N : Hy ℕ) :
    GBound R ((WS s' j T).box D) (u - (fun t => st.smoothPhys N (u t)))
      (dyad N ^ (s'-s) * r) :=
  hu.box_cube_sub_map (torGauge_evValid _) (torGauge_evValid _) (st.smoothPhys N)
    fun _ h => h.sub_smoothPhys st (by norm_num; exact hl) hs N

theorem box_ws_avgSmoothPhys (hu : GBound R ((WS s j T).box D) u r) (st : Stencil 3)
    (hl : 5 ≤ s') (hs : s ≤ s') (N : Hy ℕ) {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R ((WS s' j T).box D) (fun t => st.avgSmoothPhys N l (u t))
      (dyad (N+l) ^ (s'-s) * r) :=
  hu.box_cube_map_linear (torGauge_evValid _) (torGauge_evValid _) (st.avgSmoothPhys N l)
    fun _ h => h.avgSmoothPhys st (by norm_num; exact hl) hs N h0

theorem box_ws_sub_avgSmoothPhys (hu : GBound R ((WS s j T).box D) u r) (st : Stencil 3)
    (hl : 5 ≤ s) (hs : s' ≤ s) (N : Hy ℕ) {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R ((WS s' j T).box D) (u - (fun t => st.avgSmoothPhys N l (u t)))
      (dyad N ^ (s'-s) * r) :=
  hu.box_cube_sub_map (torGauge_evValid _) (torGauge_evValid _) (st.avgSmoothPhys N l)
    fun _ h => h.sub_avgSmoothPhys st (by norm_num; exact hl) hs N h0

end

end

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
