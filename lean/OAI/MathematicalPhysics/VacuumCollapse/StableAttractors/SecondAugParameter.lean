module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Polynomial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobRNegl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# PolyAt tools for augmented evolution

For field families depending on parameters and spacetime.

* Calculus: useful pre- and post-compositions, differentiating
  in just one variable.
* Pure finite differences: package a step; commutator with the
  action of a varying operator.
* Regularity with values in fields via test (and finite differences).
  Evaluating fields at moving points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

section
namespace Scale
open Set

/-! ## Calculus -/

variable {K : Scale}

section Composition

variable {E F : ℋ (Type*)}
  [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedAddCommGroup F]
  {x : ℋ E}

theorem negl_sub_origin : K.Negl (x - 0) ↔ K.Negl x :=
  ⟨fun h => h.congr (Ev.all (sub_zero x)), fun h => h.congr (Ev.all (sub_zero x).symm)⟩

variable [∀ [Cur], NormedSpace ℝ E] [∀ [Cur], NormedSpace ℝ F]

theorem PolyAt.on_negl {n : ℕ∞} {f : ℋ (E → F)} (hf : K.PolyAt n f 0) (hx : K.Negl x) :
    K.PolyAt n f x :=
  hf.transfer (negl_sub_origin.mpr hx)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]

theorem PolyAt.fixL {n : ℕ∞} {f : ℋ (E → X)} (hf : K.PolyAt n f x)
    (A : X →L[ℝ] Y) : K.PolyAt n (fun x => A (f x)) x :=
  hf.clm (const_m A)

end Composition

namespace PolyAt

variable {n m : ℕ∞}

/-- Pass a linear compatibility to the tangents. -/
theorem pass {E F G Z : ℋ (Type*)}
    [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedAddCommGroup F]
    [∀ [Cur], NormedAddCommGroup G] [∀ [Cur], NormedAddCommGroup Z]
    [∀ [Cur], NormedSpace ℝ E] [∀ [Cur], NormedSpace ℝ F]
    [∀ [Cur], NormedSpace ℝ G] [∀ [Cur], NormedSpace ℝ Z]
    {f : ℋ (E → F)} {g : ℋ (E → G)} {x : ℋ E}
    (hf : K.PolyAt n f x) (hg : K.PolyAt n g x) (hn : 1 ≤ n)
    (L : ℋ (F →L[ℝ] Z)) (M : ℋ (G →L[ℝ] Z))
    (e : ∀ y : ℋ E, K.Negl (y - x) → Ev (L (f y) = M (g y))) :
    Ev (∀ v, L (_root_.fderiv ℝ f x v) = M (_root_.fderiv ℝ g x v)) := by
  evt [(hf.has hn).1, (hg.has hn).1, monad_nhds (p := fun y => L (f y) = M (g y)) e] with df dg eq
  exact DFunLike.congr_fun ((L.hasFDerivAt.comp x df).unique
    ((M.hasFDerivAt.comp x dg).congr_of_eventuallyEq eq))

section affine

variable {U : Type} {V : ℋ Type} {W : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [∀ [Cur], NormedAddCommGroup V] [∀ [Cur], NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : ℋ (U → V)} {x z : ℋ U}

theorem at_eq (hf : K.PolyAt n f x) (h : Ev (z = x)) : K.PolyAt n f z :=
  hf.transfer (Negl.zero.congr (h.mono fun h => (sub_eq_zero.mpr h).symm))

theorem translate (hf : K.PolyAt n f (x+z)) :
    K.PolyAt n (fun y => f (y+z)) x := by
  intro y hy i hi
  obtain ⟨hc, hm⟩ := hf (y+z) (hy.congr (Ev.all (add_sub_add_right_eq_sub ..).symm)) i hi
  exact ⟨hc.mono (fun h => h.comp y (contDiffAt_id.add contDiffAt_const)),
    hm.congr (Ev.all (iteratedFDeriv_comp_add_right ..).symm)⟩

/-- Precomposition, requiring regular increments rather than moderate values
(useful for affine maps, or large translations in just one component). -/
theorem precompose {w : ℋ W} {g : ℋ (W → U)}
    (hf : K.PolyAt n f (g w)) (hg : K.PolyAt ⊤ (fun y => g y - g w) w) :
    K.PolyAt n (fun y => f (g y)) w := by
  have he : Ev (g w - g w + g w = g w) := .all (sub_add_cancel ..)
  have hb := (hf.at_eq he).translate (x := g w - g w) (z := g w)
  exact (hb.comp_maps (f := fun y => g y - g w) (hg.lower le_top)
    (fun _ => hg.negl le_top)).congr fun _ _ =>
      Ev.all (congrArg f (sub_add_cancel ..))

theorem preL {w : ℋ W} (L : W →L[ℝ] U) (hf : K.PolyAt n f (L w)) :
    K.PolyAt n (fun y => f (L y)) w :=
  hf.precompose ((increment.fixL L).congr fun _ _ => Ev.all (map_sub ..))

theorem preL_zero (L : W →L[ℝ] U) (hf : K.PolyAt n f 0) :
    K.PolyAt n (fun y => f (L y)) 0 :=
  (hf.at_eq (Ev.all L.map_zero)).preL L

theorem via_fst {x : ℋ (U × W)} (hf : K.PolyAt n f x.1) :
    K.PolyAt n (fun y => f y.1) x :=
  hf.preL (w := x) (f := f) (ContinuousLinearMap.fst ..)

theorem via_snd {x : ℋ (W × U)} (hf : K.PolyAt n f x.2) :
    K.PolyAt n (fun y => f y.2) x :=
  hf.preL (w := x) (f := f) (ContinuousLinearMap.snd ..)

variable {f : ℋ (U × W → V)} {w : ℋ W}

theorem fix_left (hf : K.PolyAt n f (x, w)) :
    K.PolyAt n (fun y => f (x, y)) w :=
  hf.precompose ((PolyAt.const (Negl.refl (x := x) |>.modt)).prodMk increment)

theorem fix_right (hf : K.PolyAt n f (x, w)) :
    K.PolyAt n (fun y => f (y, w)) x :=
  hf.precompose (w := x) (increment.prodMk (PolyAt.const (Negl.refl (x := w) |>.modt)))

end affine

section pds

variable {U V F ι : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Axes V ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ (U × V)} {f : ℋ (U × V → F)}

theorem pd_right (hf : K.PolyAt n f x) (i : ι) (hle : m+1 ≤ n) :
    K.PolyAt m (fun y => pd i (fun z => f (y.1, z)) y.2) x := by
  refine ((hf.fderiv hle).clm_apply
    (PolyAt.const (const_m (0, axis V i)))).congr ?_
  intro y hy
  evt [((hf.transfer hy).has ((le_add_self : 1 ≤ m+1).trans hle)).1] with h
  exact (DFunLike.congr_fun
    (h.comp (f := fun z => (y.1, z)) y.2
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).fderiv (axis V i)).symm

theorem pds_right (hf : K.PolyAt n f x) (w : List ι) (hle : m + w.length ≤ n) :
    K.PolyAt m (fun y => pds w (fun z => f (y.1, z)) y.2) x := by
  induction w generalizing m with
  | nil => exact hf.lower (by simpa using hle)
  | cons i w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm] at hle
    exact (ih hle).pd_right i le_rfl

theorem tape_right [Fintype ι] (hf : K.PolyAt n f x) (k : ℕ) (hle : m + k ≤ n) :
    K.PolyAt m (fun y => tape k (fun z => f (y.1, z)) y.2) x :=
  PolyAt.pi fun w => hf.pds_right w.val ((add_le_add_right
    (Nat.cast_le.mpr w.property) m).trans hle)

end pds

end PolyAt

/-! ## Pure finite differences -/

/-- An increment: negligible scalar step times moderate direction. -/
structure FStride (K : Scale) (E : Type) [Norm E] where
  t : ℋ ℝ
  v : ℋ E
  tiny : K.Negl t
  moderate : K.Modt v

namespace FStride

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : FStride K E) {x y : ℋ E} {n : ℕ}

def shift : ℋ (E → E) := fun y => y + L.t • L.v

theorem move (hy : K.Negl (y - x)) : K.Negl (L.shift y - x) :=
  (hy.add ((L.tiny.norm.mul_modt L.moderate.norm).mono_norm
    (Ev.all (norm_smul L.t L.v).le))).congr (Ev.all (sub_add_eq_add_sub ..))

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable [Cur]

/-- Difference quotient iterated. -/
def Q (n : ℕ) (f : E → F) :=
  (fun g : E → F => fun z => L.t⁻¹ • (g (L.shift z) - g z))^[n] f

theorem zero (f : E → F) : L.Q 0 f = f := rfl

theorem step (f : E → F) (y) :
    L.Q (n+1) f y = L.t⁻¹ • (L.Q n f (L.shift y) - L.Q n f y) :=
  congrFun (Function.iterate_succ_apply' _ _ f) y

theorem clm (M : F →L[ℝ] G) (f : E → F) (y) :
    L.Q n (fun z => M (f z)) y = M (L.Q n f y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [step, step, ih, ih, map_smul, map_sub]

theorem add (f g : E → F) (y) :
    L.Q n (fun z => f z + g z) y = L.Q n f y + L.Q n g y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [step, step, step, ih, ih, add_sub_add_comm, smul_add]

private theorem moved (f : E → F) (y) :
    L.Q n (fun z => f (L.shift z)) y = L.Q n f (L.shift y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [step, step, ih, ih]

private theorem action (f : E → F →L[ℝ] G) (g : E → F) :
    L.Q 1 (fun z => f z (g z)) =
      fun z => L.Q 1 f z (g (L.shift z)) + f z (L.Q 1 g z) := by
  funext z
  change L.t⁻¹ • (f (L.shift z) (g (L.shift z)) - f z (g z)) =
    L.t⁻¹ • (f (L.shift z) (g (L.shift z)) - f z (g (L.shift z))) +
    f z (L.t⁻¹ • (g (L.shift z) - g z))
  rw [map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

end

theorem congr {f g : ℋ (E → F)} (e : ∀ y : ℋ E, K.Negl (y - x) → Ev (f y = g y))
    (hy : K.Negl (y - x)) : Ev (L.Q n f y = L.Q n g y) := by
  induction n generalizing y with
  | zero => exact e y hy
  | succ n ih =>
    evt [ih (L.move hy), ih hy] with a b
    rw [step, step, a, b]

/-- In Δⁿ(f g) the only term using Δⁿg is f Δⁿg.

Typical use: controlling a solution operator at lower regularity.
There is no need to list the terms; we just need moderate error. -/
theorem commutator {f : ℋ (E → F →L[ℝ] G)} {g : ℋ (E → F)}
    (hf : ∀ r ≤ n, ∀ z : ℋ E, K.Negl (z - x) → K.Modt (L.Q r f z))
    (hg : ∀ r < n, ∀ z : ℋ E, K.Negl (z - x) → K.Modt (L.Q r g z))
    (hy : K.Negl (y - x)) :
    K.Modt (L.Q n (fun z => f z (g z)) y - f y (L.Q n g y)) := by
  induction n generalizing f g with
  | zero =>
    simp only [zero, sub_self]
    exact .zero
  | succ n ih =>
    -- Δ(f g) = Δf · moved g + f · Δg
    have hb (r) (hr : r ≤ n) (z : ℋ E) (hz : K.Negl (z - x)) :
        K.Modt (L.Q r (fun z => g (L.shift z)) z) :=
      (hg r (by omega) _ (L.move hz)).congr (Ev.all (L.moved g z).symm)
    have first := ih (f := L.Q 1 f) (fun r hr => hf (r+1) (by omega))
      (fun r hr => hb r hr.le)
    have cost := (hf 1 (by omega) y hy).at_modt (hb n le_rfl y hy)
    have second := ih (g := L.Q 1 g) (fun r hr => hf r (by omega))
      (fun r hr => hg (r+1) (by omega))
    refine ((first.add cost).add second).congr ?_
    evt []
    change _ = L.Q n (L.Q 1 (fun z => f z (g z))) y - f y (L.Q n (L.Q 1 g) y)
    rw [sub_add_cancel, L.action, L.add, add_sub_assoc]

end FStride

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℋ E} {n : ℕ∞}

section
variable {F : ℋ (Type)} [∀ [Cur], NormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
  {f : ℋ (E → F)}

theorem PolyAt.stride (h : K.PolyAt n f x) (L : FStride K E) {r : ℕ} (hr : r ≤ n)
    {y : ℋ E} (hy : K.Negl (y - x)) : K.Modt (L.Q r f y) :=
  h.fd hr hy L.tiny L.moderate

theorem poly_stride [∀ [Cur], CompleteSpace F]
    (h : ∀ (L : FStride K E) (r : ℕ), r ≤ n+1 →
      ∀ y : ℋ E, K.Negl (y - x) → K.Modt (L.Q r f y)) :
    K.PolyAt n f x :=
  polyAt_of_fd fun r hr y hy t ht _ v hv => h ⟨t, v, ht, (const_m _).mono_norm hv⟩ r hr y hy

end

/-! ## Tests -/

section Operators
open scoped Sat.Tactic
variable {U V : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem modt_op {L : ℋ (U →L[ℝ] V)}
    (h : ∀ v : ℋ U, Ev (‖v‖ ≤ 1) → K.Modt (L v)) : K.Modt L := by
  obtain ⟨b, hb⟩ := Modt.uniform (f := fun v => L v) (P := fun v => Ev (‖v‖ ≤ 1)) (by sati) h
  have he : Ev (∀ v, ‖v‖ ≤ 1 → ‖L v‖ ≤ K.val ^ b) := Ev.forall_imp.mpr hb
  refine (K.pow_mag b).1.modt.mono_norm ?_
  evt [he]
  exact L.opNorm_le_of_unit_norm (Real.rpow_nonneg K.pos.le _) (fun v hv => he v hv.le)

theorem poly_op [CompleteSpace V] {f : ℋ (E → U →L[ℝ] V)}
    (h : ∀ v : ℋ U, Ev (‖v‖ ≤ 1) → K.PolyAt (n+1) (fun y => f y v) x) :
    K.PolyAt n f x :=
  poly_stride fun L _ hr y hy => modt_op fun v hv =>
    ((h v hv).stride L hr hy).congr (Ev.all (L.clm (ContinuousLinearMap.apply ℝ _ v) f y))

end Operators

section CK
variable {U V ι : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Axes U ι] [Finite ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {k : ℕ} {s : ℋ (Set U)} {a : ℋ (CKSpace k s V)}

private theorem detect :
    Ev (a = 0) ∨ ∃ w : List ι, w.length ≤ k ∧
      ∃ z : ℋ U, Ev (z ∈ interior s) ∧ Ev (‖a‖ ≤ 2 * ‖a.jet w z‖) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  let p : ℋ (List ι → U → Prop) := fun w z => ‖a‖ ≤ 2 * ‖a.jet w z‖
  have e : Ev (∃ w ∈ {w : List ι | w.length ≤ k}, ∃ z ∈ interior s, p w z) := by
    evt [Ev.not_iff.mpr h] with ha
    unfold p
    by_contra! hn
    refine (half_lt_self (norm_pos_iff.mpr ha)).not_ge (a.norm_le_of_interior (by positivity) ?_)
    exact fun w hw z hz => (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr (hn w hw z hz).le
  obtain ⟨w, hw, hz⟩ := (Ev.exists_mem_finite (List.finite_length_le ι k)).mp e
  exact ⟨w, hw, Ev.exists_and.mp hz⟩

theorem modt_ck
    (h : ∀ w : List ι, w.length ≤ k → ∀ z : ℋ U, Ev (z ∈ interior s) → K.Modt (a.jet w z)) :
    K.Modt a := by
  obtain h0 | ⟨w, hw, z, hz, hb⟩ := detect (a := a)
  · exact Modt.zero.congr (h0.mono Eq.symm)
  exact ((const_m _).mul (h w hw z hz).norm).mono_norm hb

theorem negl_ck
    (h : ∀ w : List ι, w.length ≤ k → ∀ z : ℋ U, Ev (z ∈ interior s) → K.Negl (a.jet w z)) :
    K.Negl a := by
  obtain h0 | ⟨w, hw, z, hz, hb⟩ := detect (a := a)
  · exact Negl.zero.congr (h0.mono Eq.symm)
  exact ((const_m _).mul_negl (h w hw z hz).norm).mono_norm hb

/-- Interpolate to get negligible norm one order lower, if values negligible. -/
theorem negl_ck_interp {j : ℕ} (le : j < k) (hm : K.Modt a)
    (cones : ∃ δ > 0, Ev (CommonCones {s} δ))
    (h0 : ∀ z : ℋ U, Ev (z ∈ interior s) → K.Negl (a.val z))
    {b : ℋ (CKSpace j s V)} (e : Ev (EqOn b.val a.val (interior s))) :
    K.Negl b := by
  obtain ⟨δ, hd, hc⟩ := cones
  have hi : Ev (CommonCones {interior s} δ) := hc.mono fun h => h.sandwich (by
    rintro _ rfl; exact ⟨_, rfl, Subset.rfl, interior_subset.trans subset_closure⟩)
  let := Fintype.ofFinite ι
  refine negl_ck fun w hw z hz =>
    (K.negl_interp hd hi (Ev.all a.cOn) ?_ h0 z hz w (hw.trans_lt le)).congr ?_
  · intro y hy v hv
    refine hm.norm.mono_norm ?_
    evt [hy]
    rw [← a.jet_eq_pds v hv hy]
    exact a.bound _ _
  · evt [hz, e]
    rw [b.jet_eq_pds w hw hz]
    exact pds_congr w (e.symm.eventuallyEq_of_mem (isOpen_interior.mem_nhds hz))

/-- Lift interior jet regularity in the parameter to CK-valued
regularity. Costs one parameter derivative. -/
theorem poly_ck [CompleteSpace V] {f : ℋ (E → CKSpace k s V)}
    (h : ∀ w : List ι, w.length ≤ k → ∀ z : ℋ U, Ev (z ∈ interior s) →
      K.PolyAt (n+1) (fun y => (f y).jet w z) x) :
    K.PolyAt n f x :=
  poly_stride fun L _ hr y hy => modt_ck fun w hw z hz =>
    ((h w hw z hz).stride L hr hy).congr (Ev.all (L.clm (CKSpace.eval w z) f y))

end CK

/-! ## Moving evaluations -/

section Fields

open Torus FiniteDifference

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

section
variable {ι : Type} [Axes E ι] [Fintype ι]

theorem poly_cbd {f : ℋ (E → F)} {r : ℋ ℝ} (h : Ev (CBd k f r))
    (hr : K.Modt r) (x : ℋ E) : K.PolyAt k f x := by
  intro y _ m hm
  have g : Ev (CAt m f y) :=
    h.mono fun h => CAt.lower h.reg.contDiffAt hm
  refine ⟨g, ((const_m (factor E^m)).mul hr).mono_norm ?_⟩
  evt [g, h]
  exact iter_bound g h.nonneg (fun w hw => h.bound w (hw.trans_le (Nat.cast_le.mp hm)) y)

theorem poly_ck_eval [CompleteSpace F] (hn : n+1 ≤ k) (x : ℋ E) :
    K.PolyAt n (fun y : E => (CKSpace.eval [] y : CKSpace k univ F →L[ℝ] F)) x :=
  poly_op fun v hv => (poly_cbd (hv.mono fun hv =>
    (ckBd_univ_iff.mp v.ckBd).mono hv) (const_m _) _).lower hn

end

variable [FiniteDimensional ℝ F] {d : ℕ} {s : ℝ}

theorem poly_fld_eval (hs : d/2 + k + 1 < s) (x : ℋ (X d)) :
    K.PolyAt k (fun x => (Fld.eval (by linarith only [hs]) : X d → Fld d s F →L[ℝ] F) x) x := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine poly_op fun v hv => ?_
  have h := hv.mono fun hv => (v.bd.mono hv).embed (k := k+1) (by simpa [add_assoc] using hs)
  exact (poly_cbd h (const_m _) x).lower (by simp)

/-- Evaluate a field on a new spatial argument. No bound required on
the location of this evaluation. -/
theorem PolyAt.fld_right {f : ℋ (E → Fld d s F)} (hf : K.PolyAt k f x)
    (hs : d/2 + k + 1 < s) (z : ℋ (X d)) :
    K.PolyAt k (fun y => (f y.1).val y.2) (x, z) :=
  ((poly_fld_eval hs z).via_snd (x := (x, z))).clm_apply hf.via_fst

/-- From joint estimates (parameter and time; spatial fields) to
joint estimates (parameter and spacetime; values). -/
theorem PolyAt.spacetime {f : ℋ (E × ℝ → Fld d s F)}
    {z : ℋ (X (d+1))} (hf : K.PolyAt k f (x, z 0))
    (hs : d/2 + k + 1 < s) :
    K.PolyAt k (fun y => (f (y.1, y.2 0)).val (X.tail y.2)) (x, z) :=
  (hf.fld_right hs (X.tail z)).preL (w := (x, z))
    (((ContinuousLinearMap.id ℝ E).prodMap (.proj 0)).prod (X.tailL d ∘L ContinuousLinearMap.snd ℝ E _))

end Fields

end Scale
end

/-! ## Lines and threads (API originally developed for Tune) -/

namespace Aug.Tune

open Scale Ode.Polynomial

variable {K : Scale} {r : ℋ ℝ}

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℋ E}

/-- Line test in one real parameter for polynomial regularity. -/
structure Thread (K : Scale) (x : ℋ E) (f : ℋ (ℝ → E)) (r : ℋ ℝ) : Prop where
  near : K.Negl (f r - x)
  poly : K.PolyAt ⊤ f r
  affine : Ev (∀ s, f s = f 0 + s • (f 1 - f 0))

namespace Thread

variable {f : ℋ (ℝ → E)} (h : Thread K x f r)

include h

lemma post {n : ℕ∞} {g : ℋ (E → F)} (hg : K.PolyAt n g x) :
    K.PolyAt n (fun y => g (f y)) r :=
  (hg.transfer h.near).precompose (h.poly.sub (.const h.poly.val))

lemma joint {n : ℕ∞} {g : ℋ (E × F → H)} {y : ℋ F}
    (hg : K.PolyAt n g (x, y)) :
    K.PolyAt n (fun z => g (f z.1, z.2)) (r, y) := by
  have ha := h.poly.sub (.const h.poly.val)
  have hi := (PolyAt.increment (x := (r, y)) (K := K) (n := ⊤)).snd
  exact (hg.transfer (y := (f r, y)) (h.near.prodMk .refl)).precompose (w := (r, y))
    ((ha.via_fst (x := (r, y))).prodMk hi)

lemma move {s : ℋ ℝ} (hs : K.Negl (s - r)) : Thread K x f s :=
  ⟨(h.poly.negl le_top hs).trans h.near, h.poly.transfer hs, h.affine⟩

omit h

lemma fst {x : ℋ (E × F)} {f : ℋ (ℝ → E × F)} (h : Thread K x f r) :
    Thread K x.1 (fun s => (f s).1) r :=
  ⟨h.near.fst, h.poly.fst, h.affine.mono fun he s => congrArg Prod.fst (he s)⟩

lemma const (hx : K.Modt x) {y : ℋ E} (hy : K.Negl (y - x)) :
    Thread K x (fun _ => y) r := by
  have hy' := hx.transfer hy
  exact ⟨hy, .const hy', .all (fun _ => by simp)⟩

lemma test [CompleteSpace F] {n : ℕ∞} {g : ℋ (E → F)} (hx : K.Modt x)
    (h : ∀ f : ℋ (ℝ → E), Thread K x f 0 → K.PolyAt (n + 1) (fun s => g (f s)) 0) :
    K.PolyAt n g x := by
  apply poly_of_line
  intro y hy v hv
  have hy' := hx.transfer hy
  exact h _ ⟨by simpa using hy,
    (.add (.const hy') (.smul (.id .zero) (.const hv))), .all (fun _ => by simp)⟩

end Thread
end Aug.Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
