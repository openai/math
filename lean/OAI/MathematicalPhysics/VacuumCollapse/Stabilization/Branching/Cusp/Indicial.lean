module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp

open scoped Names

open_stabilization_methods

/-!
# Indicial operator and slot transport identity

See V.F2–3 and Hc4. Work in comoving coordinates, dividing unknown by
the amplitude (`vol`). The indicial operator is a triple of spatial
Weyl operators for time orders 0, 1, 2. The Weyl algebra in this expression
is in comoving coordinates at the *current* time; for packets based
at a different time we just rescale each of the three coefficients.

Algorithm:
1. shear wave operator to comoving coordinates, and spatially Taylor
   about tip (including the Taylor operation on all lower coefficients);
2. conjugate by amplitude (translation of time derivative);
3. divide on left by a longitudinal derivative and a scalar (normally
   −2 times tip mixed coefficient).

This yields a precise action on packets up to Taylor remainder, and in
the aligned case, a precise leading part with positive gain remainder.
Record also the identities required of slot transport (no need to know
the slot vector field here).

The last part of the interface is the Ward identity and its consequences
for infinitesimal symmetries. Here we use the identities for the actual
center and its correction rows.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}
open scoped SmoothBranching.Weyl.Fast

/-- Change of variables to comoving coordinates based at this slice. -/
def shear {I K : Type} [DecidableEq I] [Ring K] [Algebra ℝ K]
    (r : Rates) (y : V 3) (l : LC I K) : LC I K :=
  l.push (j2 (r.unroll 0) (tx 0 y))

abbrev Drum := WOp SymIx SymIx
abbrev Triple := Fin 3 → Drum

abbrev Slice := V 3 → LC SymIx ℝ
abbrev Copy (n : ℕ) := Jar (Fin 3) n (LC SymIx ℝ)

variable {n : ℕ}
namespace Indicial

/-- Terms of wave operator. -/
inductive Pin
  | second (i j : Fin 4)
  | first (i : Fin 4)
  | constant
  deriving DecidableEq, Fintype

namespace Pin

def coeff (k : Pin) (l : LC SymIx ℝ) : Mat 10 10 :=
  match k with
  | .second i j => l.a i j • 1
  | .first i => l.b i
  | .constant => l.c

def time : Pin → Fin 3
  | .second i j => if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 0)
  | .first i => if i = 0 then 1 else 0
  | .constant => 0

def spatial : Fin 4 → Mono := Fin.cons 0 Mono.D

def space : Pin → Mono
  | .second i j => spatial i + spatial j
  | .first i => spatial i
  | .constant => 0

def mono (k : Pin) (s : Multiset (Fin 3)) : Mono :=
  Mono.poly s.count + k.space

def term (k : Pin) (s : Multiset (Fin 3)) (l : LC SymIx ℝ) : Drum :=
  (Taylor.fact s : ℝ)⁻¹ • WOp.single (k.mono s) (k.coeff l)

end Pin

def piece (s : Multiset (Fin 3)) (l : LC SymIx ℝ) : Triple :=
  ∑ k : Pin, Pi.single k.time (k.term s l)

/-- Wave operator without the overall minus sign. -/
def raw (u : Copy n) : Triple :=
  ∑ s : Taylor.through (Fin 3) n, piece s (u s)

def slide {E : Type} [Add E] [SMul ℝ E] (c : ℝ) (I : Fin 3 → E) : Fin 3 → E :=
  ![I 0 + c • I 1 + c ^ 2 • I 2, I 1 + (2 * c) • I 2, I 2]

def undo : Drum := WOp.letter SymIx (Mono.long (-1))

/-- From sheared data. The second argument is the *inverse* scalar. -/
def stamp (r : Rates) (e : ℝ) (u : Copy n) : Triple :=
  fun j => (-e) • (undo * slide r.drift (raw u) j)

/-- Spatial jets after shear (descriptor on slice alone). -/
def trace (r : Rates) (n : ℕ) (l : Slice) : Copy n :=
  jar n (fun y => shear r y (l y)) 0

/-- Same from jets before shear. -/
def record (r : Rates) (u : Copy n) : Copy n :=
  trace r n (Jar.model u 0)

/-- From unsheared data, again with inverse scalar. -/
def code (r : Rates) (e : ℝ) (u : Copy n) : Triple :=
  stamp r e (record r u)

/-- The indicial triple. -/
def write (r : Rates) (n : ℕ) (d0 : ℝ) (l : Slice) : Triple :=
  stamp r d0⁻¹ (trace r n l)

def base (R : Mat 10 10) : Triple :=
  ![-WOp.C R, 1, 0]

/-- Non-leading part for an aligned slice. -/
def overtone (r : Rates) (n : ℕ) (l : Slice) : Triple :=
  write r n (-2 * (l 0).w) l - base ((l 0).R r)

namespace Pin

lemma lin_coeff (k : Pin) : IsLinearMap ℝ k.coeff where
  map_add x y := by
    cases k with
    | second i j => exact add_smul _ _ _
    | _ => rfl
  map_smul c x := by
    cases k with
    | second i j => exact mul_smul _ _ _
    | _ => rfl

lemma lin_term (k : Pin) (s) : IsLinearMap ℝ (k.term s) :=
  (((Taylor.fact s : ℝ)⁻¹) •
    (WOp.singleₗ (k.mono s)).comp (k.lin_coeff.mk' _)).isLinear

lemma depth_spatial (i) : (spatial i).depth ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [spatial]

lemma depth_space (k : Pin) : k.space.depth ≤ 2 := by
  cases k with
  | second i j =>
      exact (Mono.depth_add_le _ _).trans (Nat.add_le_add (depth_spatial i) (depth_spatial j))
  | first i => exact (depth_spatial i).trans (by decide)
  | constant => simp [space]

lemma depth_mono (k : Pin) (s) : (k.mono s).depth ≤ s.card + 2 :=
  (Mono.depth_add_le ..).trans (Nat.add_le_add
    (by simp [Mono.depth_poly, Multi.size]) k.depth_space)

end Pin

lemma lin_piece (s) : IsLinearMap ℝ (piece s) where
  map_add x y := by simp [piece, (Pin.lin_term _ _).map_add, Pi.single_add, Finset.sum_add_distrib]
  map_smul c x := by simp [piece, (Pin.lin_term _ _).map_smul, Pi.single_smul, Finset.smul_sum]

lemma lin_raw : IsLinearMap ℝ (raw (n := n)) where
  map_add x y := by simp [raw, (lin_piece _).map_add, Finset.sum_add_distrib]
  map_smul c x := by simp [raw, (lin_piece _).map_smul, Finset.smul_sum]

private lemma cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

lemma lin_slide {E : Type} [AddCommMonoid E] [Module ℝ E] (c) : IsLinearMap ℝ (slide (E := E) c) where
  map_add x y := by
    funext j
    rcases cases3 j with rfl | rfl | rfl <;> simp [slide, smul_add]
    · rw [add_add_add_comm (x _) (y _), add_add_add_comm]
    · rw [add_add_add_comm]
  map_smul t x := by
    funext j
    rw [Pi.smul_apply]
    rcases cases3 j with rfl | rfl | rfl <;> simp [slide, smul_add, smul_comm t]

lemma lin_stamp (r e) : IsLinearMap ℝ (stamp (n := n) r e) where
  map_add x y := by
    funext j
    rw [stamp, lin_raw.map_add, (lin_slide _).map_add, Pi.add_apply, mul_add, smul_add]
    rfl
  map_smul c x := by
    funext j
    rw [stamp, lin_raw.map_smul, (lin_slide _).map_smul, Pi.smul_apply, mul_smul_comm, smul_comm]
    rfl

lemma raw_on (u : Copy n) {P : Mono → Prop}
    (h : ∀ (s : Taylor.through (Fin 3) n) (k : Pin), k.coeff (u s) ≠ 0 → P (k.mono s))
    (j) : (raw u j).On P := by
  simp only [raw, piece, Finset.sum_apply]
  refine WOp.on_sum fun s _ => WOp.on_sum fun k _ => ?_
  rw [Pi.single_apply]
  split
  · by_cases hv : k.coeff (u s) = 0
    · simp [Pin.term, hv]
    · exact (WOp.on_single (h s k hv)).smul _
  · exact WOp.on_zero

lemma slide_on {I : Triple} {P : Mono → Prop} (h : ∀ j, (I j).On P) (c j) :
    (slide c I j).On P := by
  rcases cases3 j with rfl | rfl | rfl
  · exact ((h _).add ((h _).smul _)).add ((h _).smul _)
  · exact (h _).add ((h _).smul _)
  · exact h _

lemma depth_raw (u : Copy n) (j) : (raw u j).depth ≤ n + 2 :=
  WOp.depth_le.mpr (raw_on u (fun s k _ =>
    (k.depth_mono _).trans (Nat.add_le_add_right (Taylor.mem_through.mp s.property) _)) j)

lemma depth_undo : undo.depth ≤ 1 :=
  (WOp.depth_single ..).trans (by simp)

lemma depth_stamp (u : Copy n) (r e j) : (stamp r e u j).depth ≤ n + 3 := by
  refine (WOp.depth_smul ..).trans ((WOp.depth_mul_le ..).trans ?_)
  rw [show n + 3 = 1 + (n + 2) from by omega]
  exact Nat.add_le_add depth_undo
    (WOp.depth_le.mpr (slide_on (fun j => WOp.depth_le.mp (depth_raw _ j)) _ _))

lemma depth_code (u : Copy n) (r e j) : (code r e u j).depth ≤ n + 3 :=
  depth_stamp ..

lemma depth_write (r n d0 l j) : (write r n d0 l j).depth ≤ n + 3 :=
  depth_stamp ..

variable {k : ℕ∞ω}

lemma cd_slide {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : A → ℝ} {f : A → Fin 3 → E}
    (c : ContDiff ℝ k a) (hf : ContDiff ℝ k f) (j : Fin 3) :
    ContDiff ℝ k (fun x => slide (a x) (f x) j) := by
  have d := contDiff_pi.mp hf
  rcases cases3 j with rfl | rfl | rfl
  · exact ((d 0).add (c.smul (d 1))).add ((c.pow 2).smul (d 2))
  · exact (d 1).add ((contDiff_const.mul c).smul (d 2))
  · exact d 2

lemma cd_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (h : IsLinearMap ℝ f) : ContDiff ℝ k f :=
  (h.mk' _).toContinuousLinearMap.contDiff

lemma cd_raw : ContDiff ℝ k (raw (n := n)) :=
  cd_linear lin_raw

lemma cd_stamp :
    ContDiff ℝ k (fun z : Rates × ℝ × Copy n => stamp z.1 z.2.1 z.2.2) := by
  rw [contDiff_pi]
  intro j
  apply ContDiff.smul (contDiff_snd.fst.neg)
  rw [contDiff_iff_contDiffAt]
  intro z
  refine WOp.contDiffAt_mul contDiffAt_const ?_ (.of_forall fun _ => depth_undo)
    (.of_forall fun x => WOp.depth_le.mpr (slide_on (fun i => WOp.depth_le.mp (depth_raw x.2.2 i)) _ _))
  exact (cd_slide (Rates.contDiff_drift.fun_comp contDiff_fst) (cd_raw.fun_comp contDiff_snd.snd) j).contDiffAt

end Indicial

variable {k : ℕ∞ω}

/-! Curried composition lemmas. These shapes are convenient for winding up
a composition without costly defeq comparisons on pair projections. -/
section
variable {E A B C D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma cd_app₂ (f : A → B → D) {g : E → A} {h : E → B}
    (hf : ContDiff ℝ k (fun z : A × B => f z.1 z.2))
    (hg : ContDiff ℝ k g)
    (hh : ContDiff ℝ k h) :
    ContDiff ℝ k (fun z => f (g z) (h z)) :=
  hf.comp (hg.prodMk hh)

lemma cdAt_app₂ (f : A → B → D) {x : E} {g : E → A} {h : E → B}
    (hf : ContDiff ℝ k (fun z : A × B => f z.1 z.2))
    (hg : ContDiffAt ℝ k g x)
    (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun z => f (g z) (h z)) x :=
  hf.comp_contDiffAt _ (hg.prodMk hh)

lemma cd_app₃ (f : A → B → C → D) {g : E → A} {h : E → B} {i : E → C}
    (hf : ContDiff ℝ k (fun z : A × B × C => f z.1 z.2.1 z.2.2))
    (hg : ContDiff ℝ k g)
    (hh : ContDiff ℝ k h)
    (hi : ContDiff ℝ k i) :
    ContDiff ℝ k (fun z => f (g z) (h z) (i z)) :=
  hf.comp (hg.prodMk (hh.prodMk hi))

lemma cdAt_app₃ (f : A → B → C → D) {x : E} {g : E → A} {h : E → B} {i : E → C}
    (hf : ContDiff ℝ k (fun z : A × B × C => f z.1 z.2.1 z.2.2))
    (hg : ContDiffAt ℝ k g x)
    (hh : ContDiffAt ℝ k h x)
    (hi : ContDiffAt ℝ k i x) :
    ContDiffAt ℝ k (fun z => f (g z) (h z) (i z)) x :=
  hf.comp_contDiffAt _ (hg.prodMk (hh.prodMk hi))

end

lemma cd_j2_param {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → V 4 → F} {z}
    (hf : ContDiffAt ℝ (k + 2) (Function.uncurry f) z) :
    ContDiffAt ℝ k (fun z => j2 (f z.1) z.2) z :=
  ((hf.of_le le_self_add).prodMk (contDiffAt_pi.mpr fun i =>
    Jar.cd_pds (l := [i]) (hf.of_le (by gcongr; change (1 : ℕ∞ω) ≤ 2; decide)))).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      Jar.cd_pds (l := [i, j]) hf)

lemma cd_unroll : ContDiff ℝ k (fun z : Rates × V 4 => z.1.unroll 0 z.2) := by
  rw [contDiff_pi]
  intro i
  simp_rw [Rates.unroll_apply, Rates.dil4]
  have h : ContDiff ℝ k Rates.drift4 := contDiff_const.tx Rates.contDiff_speed
  have d := contDiff_pi.mp (contDiff_snd (𝕜 := ℝ) (E := Rates) (F := V 4) (n := k))
  exact (((contDiff_const.sub (d 0)).mul (contDiff_pi.mp (h.comp contDiff_fst) i)).exp).mul (d i)

section
variable {I K : Type} [Fintype I] [DecidableEq I] [NormedRing K] [NormedAlgebra ℝ K]

lemma cd_shear :
    ContDiff ℝ k (fun z : Rates × V 3 × LC I K => shear z.1 z.2.1 z.2.2) := by
  have h : ContDiff ℝ k (fun z : Rates × V 4 => j2 (z.1.unroll 0) z.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_j2_param (f := fun r : Rates => r.unroll 0) cd_unroll.contDiffAt
  exact cd_app₂ LC.push LC.push_cd contDiff_snd.snd
    (cd_app₂ (fun r x => j2 (Rates.unroll r 0) x) h contDiff_fst (contDiff_const.tx contDiff_snd.fst))

lemma lin_shear (r y) : IsLinearMap ℝ (shear (I := I) (K := K) r y) where
  map_add _ _ := LC.add_push ..
  map_smul _ _ := LC.smul_push ..
end

namespace Indicial

lemma cd_record :
    ContDiff ℝ k (fun z : Rates × Copy n => record z.1 z.2) := by
  let f := fun z : Rates × Copy n => fun y => shear z.1 y (Jar.model z.2 0 y)
  have hf : ContDiff ℝ (k + n) (Function.uncurry f) :=
    contDiff_iff_contDiffAt.mpr fun _ => cdAt_app₃ shear cd_shear contDiffAt_fst.fst contDiffAt_snd
      (Jar.cd_model contDiffAt_fst.snd contDiffAt_const contDiffAt_snd)
  have hd : ContDiff ℝ k (fun z : _ × _ => jar n (f z.1) z.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => Jar.cd_param hf.contDiffAt
  exact cd_app₂ (fun z y => jar n (f z) y) hd contDiff_id contDiff_const

lemma cd_code :
    ContDiff ℝ k (fun z : Rates × ℝ × Copy n => code z.1 z.2.1 z.2.2) :=
  cd_app₃ stamp cd_stamp contDiff_fst contDiff_snd.fst
    (cd_app₂ record cd_record contDiff_fst contDiff_snd.snd)

private lemma ready (r) (u : Copy n) :
    ContDiffAt ℝ n (fun y => shear r y (Jar.model u 0 y)) 0 :=
  cdAt_app₃ shear cd_shear contDiffAt_const contDiffAt_id
    (Jar.cd_model contDiffAt_const contDiffAt_const contDiffAt_id)

lemma lin_record (r) : IsLinearMap ℝ (record (n := n) r) where
  map_add x y := by
    unfold record trace
    rw [← Jar.jar_add (ready r x) (ready r y)]
    simp_rw [Jar.model, Taylor.unpack_add, (lin_shear _ _).map_add]
  map_smul c x := by
    unfold record trace
    simp_rw [Jar.model, Taylor.unpack_smul, (lin_shear _ _).map_smul, Jar.jar_smul]

lemma lin_code (r e) : IsLinearMap ℝ (code (n := n) r e) :=
  (((lin_stamp r e).mk' _).comp ((lin_record r).mk' _)).isLinear

lemma trace_eq_record (r) {l : Slice} (h : ContDiffAt ℝ n l 0) :
    trace r n l = record r (jar n l 0) :=
  ((EqJet.refl cd_shear.contDiffAt).comp
    ((EqJet.refl contDiffAt_const).prodMk
      ((EqJet.refl contDiffAt_id).prodMk (Jar.eqJet_model h).symm))).jar_eq

lemma write_eq_code (r d0) {l : Slice} (h : ContDiffAt ℝ n l 0) :
    write r n d0 l = code r d0⁻¹ (jar n l 0) := by
  rw [write, code, trace_eq_record _ h]

lemma write_congr (r n d0) {l m : Slice} (h : l =ᶠ[𝓝 0] m) :
    write r n d0 l = write r n d0 m :=
  congrArg (stamp r d0⁻¹) (Jar.jar_congr (h.mono fun _ hx => congrArg _ hx))

end Indicial

/-! ## Support -/

/-- The gain reserve used for truncation. -/
def reserve (θ : Turf) (n : ℕ) : ℝ := 0.001 * θ.α ^ 2 * n

def High (θ : Turf) (r : Rates) (n : ℕ) (m : Mono) : Prop :=
  reserve θ n ≤ m.gain r.weight

/-- Can work modulo a depth cutoff, provided it's sufficiently large. -/
structure Deep (θ : Turf) (n : ℕ) : Prop where
  large : 100 ≤ reserve θ n
  le : n ≤ N θ

lemma deep (hθ : θ.Valid) : Deep θ (N θ) := by
  refine ⟨?_, le_rfl⟩
  unfold reserve N
  upar at hθ.tower

variable {I J : Type}

/-- Depth truncation. -/
def brief (n : ℕ) : WOp I J →ₗ[ℝ] WOp I J :=
  WOp.cut (fun m => m.depth ≤ n)

open Indicial

class SupportAPI : Prop where
  stamp {a} {r : Rates} (hr : r.Valid a) {n} (u : Copy n) (s e j) :
    (stamp s e u j).On (fun m => -1 ≤ m.gain r.weight)
  overtone {θ : Turf} (hθ : θ.Valid) {r : Rates} (hr : r.Valid θ.a) {n}
      (hna : θ.a ≤ n) (hn : n ≤ N θ) {l : V 4 → LC SymIx ℝ} {t}
      (hc : ContDiffAt ℝ n (fun y => l (tx t y)) 0)
      (hp : Pattern θ.a r l t) (hw : (l (tx t 0)).w ≠ 0) (j) :
    (overtone r n (fun y => l (tx t y)) j).On (Used θ 1)
  dcenter {a} {r : Rates} (hr : r.Valid a) {θ : Turf} (ha : θ.a = a) (w v : View θ) :
    (w.dcenter v).On (fun m => -1 ≤ m.gain r.weight)
  trim {θ : Turf} (hθ : θ.Valid) {r : Rates} (hr : r.Valid θ.a)
      {n} (hn : Deep θ n) (w v : View θ) (s l d0 j) :
    let hi := fun m : Mono => 2 * reserve θ n ≤ m.gain r.weight
    (w.center - brief n w.center).On hi ∧
    (w.dcenter v - brief n (w.dcenter v)).On hi ∧
    (write s (N θ) d0 l j - write s n d0 l j).On hi

/-! ## Correction rows -/

namespace Indicial

def col (r : Rates) (W : Word) : Word :=
  WOp.grading r.speed W + W * WOp.C r.spin

/-- Time derivative with dilation and spin folded in. -/
def diff (r : Rates) (W : ℝ → Word) (t : ℝ) : Word :=
  deriv W t + col r (W t)

def apply (r : Rates) (M : Triple) (W : ℝ → Word) (t : ℝ) : Word :=
  M 0 * W t + M 1 * diff r W t + M 2 * diff r (diff r W) t

end Indicial

namespace Input
open SmoothBranching.Cusp.Input

def row (i : Input θ) (k : ℕ) (t : ℝ) : Word :=
  (i.view t).row k

def M (i : Input θ) (t : ℝ) : Triple :=
  overtone i.r (N θ) (fun y => i.alc (tx t y))

end Input

/-- The slot equation as used in packet calculations.
Row zero is governed by the TT lift equation (`LiftAPI`).
-/
class RowAPI [Engine] : Prop where
  row {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T)
      {i : Input θ} (hi : i.Motion T) {t} (ht : t ∈ T)
      {k : ℕ} (hk : k < N θ) :
    diff i.r (i.row (k + 1)) t =
      WOp.C (i.R t) * i.row (k + 1) t - Indicial.apply i.r (i.M t) (i.row k) t

lemma Used.comp {p q : ℕ} {r s u : Mono} (hp : Used θ p r)
    (hq : Used θ q s) (h : r.Compose s u) : Used θ (p + q) u := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [add_mul]
    exact h.depth_le.trans (Nat.add_le_add hp.1.1 hq.1.1)
  · intro b hb
    obtain ⟨pl, pd⟩ := hp.1.2 b hb
    obtain ⟨ql, qd⟩ := hq.1.2 b hb
    rw [h.gain_eq, Nat.cast_add, mul_add]
    refine ⟨add_le_add pl ql, ?_⟩
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.depth_le) (by positivity)).trans ?_
    rw [Nat.cast_add, mul_add]; exact add_le_add pd qd
  · intro b hb
    rw [h.gain_eq, Nat.cast_add, mul_add]
    exact add_le_add (hp.2 b hb) (hq.2 b hb)

namespace Indicial

lemma col_on {P : Mono → Prop} {W} (h : WOp.On P W) (r) :
    (col r W).On P :=
  (h.grading _).add (h.mul_C _)

lemma diff_on {P : Mono → Prop} {W : ℝ → Word} (h : ∀ t, (W t).On P) (r t) :
    (diff r W t).On P :=
  (WOp.on_deriv (.of_forall h)).add (col_on (h t) _)

lemma used_mul {M : Drum} {W : Word} {j}
    (h : M.On (Used θ 1)) (hw : W.On (Used θ j)) :
    WOp.On (Used θ (j + 1)) (M * W) := by
  rw [Nat.add_comm]
  exact h.mul hw (fun _ _ _ => Used.comp)

lemma used_apply {M : Triple} (h : ∀ i, (M i).On (Used θ 1))
    {j} {W : ℝ → Word} (hw : ∀ t, (W t).On (Used θ j)) (r t) :
    (Indicial.apply r M W t).On (Used θ (j + 1)) :=
  ((used_mul (h _) (hw _)).add (used_mul (h _) (diff_on hw _ _))).add
    (used_mul (h _) (diff_on (diff_on hw _) _ _))

end Indicial

/-! ## Action on a single page -/
variable [Fintype I]

namespace Indicial

/-- Applying at page origin o, stripping off fixed amplitude factors. -/
def induce (r : Rates) (o : ℝ) (M : Triple)
    (W : ℝ → WOp SymIx I) (t : ℝ) : WOp SymIx I :=
  ∑ j : Fin 3, (M j).scale ((o - t) • r.speed) * iteratedDeriv j.val W t

/-- A sufficient seminorm for the Taylor estimate. -/
def cost (n d : ℕ) := 4 * (n + d + 10)

end Indicial

namespace Input
open SmoothBranching.Cusp.Input

def script (i : Input θ) (n : ℕ) (d0 : ℝ → ℝ) (l : V 4 → LC SymIx ℝ) (t : ℝ) : Triple :=
  write i.r n (d0 t) (fun y => i.al l (tx t y))

def playthrough (i : Input θ) (n : ℕ) (o : ℝ) (d0 : ℝ → ℝ)
    (l : V 4 → LC SymIx ℝ) (W : ℝ → WOp SymIx I) (t : ℝ) : WOp SymIx I :=
  induce i.r o (i.script n d0 l t) W t

end Input

def SliceBound (n : ℕ) (l : Slice) (U : Set (V 3)) (M : ℝ) : Prop :=
  ∀ y ∈ U, ContDiffAt ℝ n l y ∧ ∀ j ≤ n, ‖iteratedFDeriv ℝ j l y‖ ≤ M

/-- A Taylor estimate with explicit gain; no alignment required. -/
class PacketAPI : Prop where
  residual (I : Type) [Fintype I]
      (θ : Turf) (hθ : θ.Valid) {cut} (hc : 0 < cut) (n d : ℕ) (A : ℝ) :
    ∃ C > 0, ∀ (i : Input θ), i.r.Valid θ.a → i.r.κ ≤ A →
      ∀ (z : V 4) (o : ℝ), let t := z 0; i.r.d o t ≤ A →
        (i.frame t).OK → ContDiffAt ℝ 2 i.frame t →
        ∀ d0 : ℝ → ℝ, d0 t ≠ 0 →
        ∀ (l : V 4 → LC SymIx ℝ) (M : ℝ), 0 ≤ M →
        (let y := sp (unchart i.frame z)
         ‖y‖ ≤ cut → SliceBound (n + 1) (fun x => i.al l (tx t x)) (segment ℝ 0 y) M) →
        ∀ (W : ℝ → WOp SymIx I), ContDiffAt ℝ 2 W t → (∀ᶠ s in 𝓝 t, (W s).depth ≤ d) →
        ∀ U, (∀ j ≤ 2, ‖iteratedDeriv j W t‖ ≤ U) →
        ∀ f : Profile I, Mom (n + d + 10) f →
        ‖(l z).resid (j2 (i.packet cut o W f) z) -
          i.signal cut o d0 (i.playthrough n o d0 l W) f z‖ ≤
            C * M * U * size (Indicial.cost n d) f * i.r.vol (o - t) *
              i.r.d o t ^ (θ.α * n / 2 - 4)

/-! ## Ward identities

In Eulerian variation one must vary the *Eulerian* coefficients and
the packet itself as a field in Eulerian coordinates. In the statements
below `l` is Eulerian, `al` always taken using the base frame (part of
`script`), and `dcenter` includes the frame variation. We allow any
nonzero normalizer, held fixed in the variation, e.g. from the base.
-/

namespace Input
open SmoothBranching.Cusp.Input

def clip (i : Input θ) (n : ℕ) (trunc : Bool) : ℝ → Word :=
  fun t => if trunc then brief n (i.center t) else i.center t

def dclip (i v : Input θ) (n : ℕ) (trunc : Bool) : ℝ → Word :=
  fun t => if trunc then brief n (i.dcenter v t) else i.dcenter v t

def matchAt (i : Input θ) (t : ℝ) (l m : V 4 → LC SymIx ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (sp (i.tip t)), l (tx t x) = m (tx t x)

end Input

class WardAPI [Engine] : Prop where
  zero {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i : Input θ} (hi : i.Motion T)
      {t} (ht : t ∈ T) {n} (hn : Deep θ n) (trunc : Bool)
      (o : ℝ) (d0 : ℝ → ℝ)
      {l} (hl : i.matchAt t l i.lc) :
    (i.playthrough n o d0 l (i.cam o (i.clip n trunc)) t).On (High θ i.r n)
  dzero {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i v : Input θ} (hi : i.Motion T)
      (hv : i.DMotion v T) (hr : v.r = 0)
      {t} (ht : t ∈ T) {n} (hn : Deep θ n) (trunc : Bool)
      (o : ℝ) (d0 : ℝ → ℝ)
      {l} (hl : i.matchAt t l i.lc)
      {dl} (hd : i.matchAt t dl (i.dlc v)) :
    (i.playthrough n o d0 l (i.cam o (i.dclip v n trunc)) t +
      i.playthrough n o d0 dl (i.cam o (i.clip n trunc)) t).On (High θ i.r n)

class PureAPI [Engine] : Prop where
  /-- Realize a clear component as the excitation hidden by an Eulerian
  symmetry at the tip. There is exact word cancellation through the reserve.
  In the resulting high-gain playback (at a station with a repeating page),
  both field and velocity have abundant spatial derivatives. -/
  pure {θ : Turf} (hθ : θ.Valid) {i : Input θ}
      (hi : i.Motion univ) {P} (hp : i.Prepared P) {cut} (hw : i.Well cut univ)
      {m d} (h : Hue.Clear θ.a m d) :
    let Z := WOp.single m (Hue.color d)
    let z := Real.exp (-m.gain i.r.weight * i.r.κ * P)
    ∃ c : ℝ, (c ≠ 0 → z = 1) ∧
    ∀ f : Ground (Ten ℝ), f.Class (buffer θ) univ →
      (∀ t, f (t + P) = z • f t) →
      (∀ t, ∀ᶠ x in 𝓝 (i.tip t), f.uncurry x = c • Reduced.scale) →
      ∃ q, let v : Input θ := (0, 0, f, q)
           i.DMotion v univ ∧ v.shift P = z • v ∧
           (∀ n, Deep θ n → ∀ trunc t,
             (i.dclip v n trunc t + i.clip n trunc t * i.r.move t Z).On (High θ i.r n)) ∧
           ∀ R > 0, ∀ p, Page.In R p → Mom θ.B p →
             let s := i.dplay v cut P (fun _ => p) (fun j => (i.r.move (j * P) Z).turn θ.L p)
             let k : ℕ := θ.S + 10 ^ 6 * θ.B
             ∀ t, ContDiff ℝ k (s t) ∧ ContDiff ℝ k (s.dt t)

/-! ## Single-page estimates

For arbitrary spatial derivatives of the spacetime 2-jet; and also for
residual values, allowing a spatial germ of matching coefficients at the
tip and a smooth coefficient slice in a spatial neighborhood. This is
useful even at points tending to the tip more slowly than a germ size.
-/

def boost (θ : Turf) : ℝ := θ.S + 10 ^ 7 * (θ.B : ℝ)

class PrismAPI [Engine] : Prop where
  residual {θ : Turf} (hθ : θ.Valid) {cut P R : ℝ} (hc : 0 < cut)
      (hP : 0 < P) (hR : 0 < R)
      {H : Set (Lens θ (focus θ))} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine)
      {δ} (hδ : 0 < δ) :
    ∃ C, ∀ (T : Set ℝ), Span T → ∀ t ∈ T,
      ∀ (i : Input θ), i.Motion T → (i.view t).Well cut → i.lens (focus θ) t ∈ H →
      ∀ j : ℤ, let d := i.r.d (j * P) t; d ≤ 1 →
      let tip := sp (i.tip t)
      ∀ x : V 3, ‖x‖ < 0.6 → dist x tip ≤ δ / 4 →
      ∀ p, Page.In R p →
      let c := C * size (θ.S ^ 4) p * d ^ (boost θ)
      let tape := Pi.single j p
      let z := tx t x
      let jet := j2 (i.play cut P tape).uncurry z
      ∀ l M, i.matchAt t l i.lc →
      SliceBound (depth θ) (fun y => l (tx t y)) (Metric.closedBall tip δ) M →
        ‖(l z).resid jet‖ ≤ (M + 1) * c ∧
        ∀ v, i.DMotion v T →
          ∀ m U, i.matchAt t m (i.dlc v) →
          SliceBound (depth θ) (fun y => m (tx t y)) (Metric.closedBall tip δ) U →
            ‖(l z).resid (j2 (i.dplay v cut P tape 0).uncurry z) + (m z).resid jet‖ ≤
              ((M + 1) * ‖i.dlens v (focus θ) t‖ + U) * c
  spatial {θ : Turf} (hθ : θ.Valid) {cut P R : ℝ} (hc : 0 < cut)
      (hP : 0 < P) (hR : 0 < R)
      {H : Set (Lens θ (focus θ))} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine)
      (A : ℝ) (k : ℕ) :
    ∃ C, ∀ (T : Set ℝ), Span T → ∀ t ∈ T,
      ∀ (i : Input θ), i.Motion T → (i.view t).Well cut → i.lens (focus θ) t ∈ H →
      ∀ j : ℤ, let d := i.r.d (j * P) t; d ≤ A →
      ∀ p, Page.In R p →
      let c := C * size (k + θ.S ^ 4) p * d ^ (i.r.m - k - 5)
      let tape := Pi.single j p
      let F := fun x => j2 (i.play cut P tape).uncurry (tx t x)
      ContDiff ℝ ∞ F ∧ (∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ c) ∧
      ∀ v, i.DMotion v T →
        let G := fun x => j2 (i.dplay v cut P tape 0).uncurry (tx t x)
        ContDiff ℝ ∞ G ∧
        (∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ c * ‖i.dlens v (focus θ) t‖)

/-- With a last page the emitter is smooth even at the tip. -/
class LastAPI [Engine] : Prop where
  smooth {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0 < P)
      {p} (hp : Fed θ P p) (hs : ∀ᶠ j in atTop, p j = 0)
      {w : View θ} (hw : w.Well cut) (z : V 4) :
    ContDiffAt ℝ ∞ (emit θ cut P p) (z, w)

variable [Engine] [EmitAPI] [FlashAPI]
variable {cut P : ℝ} {p : ℤ → Page}

lemma emit_vanish (hθ : θ.Valid) (hP : 0 < P) (hp : Fed θ P p)
    {z : V 4} (hz : ‖sp z‖ ≤ 0.6)
    {w : View θ} (hw : w.Well cut)
    (hs : ∀ j : ℤ, w.r.dil (j * P - z 0) * w.frame.inv (sp z) ∉ tsupport (p j)) :
    emit θ cut P p (z, w) = 0 ∧ fderiv ℝ (emit θ cut P p) (z, w) = 0 := by
  have n (j : ℤ) := FlashAPI.vanish hθ cut _ hw.toFine (hs j)
  have h := EmitAPI.sum hθ hP hp hz hw
  refine ⟨h.1.unique ?_, h.2.unique ?_⟩
  · simp_rw [fun j => (n j).self_of_nhds]
    exact hasSum_zero
  · simp_rw [fun j => (n j).fderiv_eq (𝕜 := ℝ), fderiv_zero]
    exact hasSum_zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp
