module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Nick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Wall connection comparison

The tangential tractor connection in a solution is fixed by the
solder and parallel scale tractor. Even for a formal solution, the
same holds to formal order. This is our tool to check that a Nick
realizes the PEC shadow.

* `Same` calculus for formulas used in both the exact and formal
  settings.
* `Compare.unique`: uniqueness of connection for wall systems.
* Pullback lemmas; in particular `Compare.wall_unique`.
* `Port.tracks` and `Port.jets`: comparing to shadow.
* Gauge change on the wall.
* Provider for `WallFrameAPI`.

## Idea

On the wall, the e and γ components of curvature vanish; also the
scale tractor is parallel. Given the solder (covariant derivative
of X) and scale tractor, we recover the connection:

1. The scale and e components are given by the solder.
2. Recover γ by the torsion condition and action on the normal.
3. Recover p by the curvature in the Lorentz component. Here we
   need rank at least three.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Function _root_.Filter _root_.Set CEFE
open Cartan hiding skew
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Same germ or same jets -/

public inductive Lens
  | germ
  | jets

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

@[expose] public def Same (m : Lens) (f g : E → F) (x : E) : Prop :=
  match m with
  | .germ => f =ᶠ[𝓝 x] g
  | .jets => Agree f g x
namespace Same

variable {m : Lens} {f g : E → F} {x : E}

public lemma val (h : Same m f g x) : f x = g x := by
  cases m
  · exact EventuallyEq.eq_of_nhds h
  · exact Agree.val h

public lemma symm (h : Same m f g x) : Same m g f x := by
  cases m
  · exact EventuallyEq.symm h
  · exact Agree.symm h

public lemma trans {i : E → F} (h : Same m f g x) (h' : Same m g i x) :
    Same m f i x := by
  cases m
  · exact EventuallyEq.trans h h'
  · exact Agree.trans h h'

public lemma congr {f' g' : E → F} (h : Same m f g x)
    (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 x] g') :
    Same m f' g' x := by
  cases m
  · exact (hf.symm.trans h).trans hg
  · exact ((Agree.of_eq (Agree.left h) hf).symm.trans h).trans
      (Agree.of_eq (Agree.right h) hg)

public lemma const (a : F) :
    Same m (fun _ => a) (fun _ => a) x := by
  cases m
  · exact EventuallyEq.refl _ _
  · exact Agree.const _

public lemma prodMk {f' g' : E → G} (h : Same m f g x) (h' : Same m f' g' x) :
    Same m (fun y => (f y, f' y)) (fun y => (g y, g' y)) x := by
  cases m
  · exact EventuallyEq.prodMk h h'
  · exact Agree.prodMk h h'

public lemma pi {ι : Type} [Fintype ι] {f g : E → ι → F}
    (h : ∀ i, Same m (fun y => f y i) (fun y => g y i) x) :
    Same m f g x := by
  cases m
  · exact (eventually_all.mpr h).mono (fun _ => funext)
  · exact Agree.pi h

@[elab_without_expected_type]
public lemma post {i : F → G} (h : Same m f g x) (hi : ContDiffAt ℝ ∞ i (f x)) :
    Same m (fun y => i (f y)) (fun y => i (g y)) x := by
  cases m
  · exact EventuallyEq.fun_comp h i
  · exact Agree.post h hi

public lemma apply {ι : Type} [Fintype ι] {f g : E → ι → F} (h : Same m f g x) (i : ι) :
    Same m (fun y => f y i) (fun y => g y i) x :=
  h.post (contDiffAt_pi.mp contDiffAt_id i)

public lemma parts {f g : V 4 → F} {p} (h : Same m f g p) :
    Same m (parts f) (parts g) p := by
  cases m
  · exact (EventuallyEq.eventuallyEq_nhds h).mono fun _ => parts_congr
  · exact Agree.pi fun i => Agree.pd h i

public lemma fst {f g : E → F × G} (h : Same m f g x) :
    Same m (fun y => (f y).1) (fun y => (g y).1) x :=
  h.post contDiffAt_id.fst

public lemma snd {f g : E → F × G} (h : Same m f g x) :
    Same m (fun y => (f y).2) (fun y => (g y).2) x :=
  h.post contDiffAt_id.snd

public lemma add {f' g' : E → F} (h : Same m f g x) (h' : Same m f' g' x) :
    Same m (fun y => f y + f' y) (fun y => g y + g' y) x :=
  (h.prodMk h').post (contDiffAt_id.fst.add contDiffAt_id.snd)

public lemma sub {f' g' : E → F} (h : Same m f g x) (h' : Same m f' g' x) :
    Same m (fun y => f y - f' y) (fun y => g y - g' y) x :=
  (h.prodMk h').post (contDiffAt_id.fst.sub contDiffAt_id.snd)

public lemma smul {a b : E → ℝ} (ha : Same m a b x) (h : Same m f g x) :
    Same m (fun y => a y • f y) (fun y => b y • g y) x :=
  (ha.prodMk h).post (contDiffAt_id.fst.smul contDiffAt_id.snd)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {L : F → G → H}

def cur (h : IsBilinearMap ℝ L) : F →L[ℝ] G →L[ℝ] H :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp h.toLinearMap).toContinuousLinearMap

public lemma bilinear {f' g' : E → G} (h : Same m f g x) (h' : Same m f' g' x)
    (hb : IsBilinearMap ℝ L) :
    Same m (fun y => L (f y) (f' y)) (fun y => L (g y) (g' y)) x :=
  (h.prodMk h').post (((cur hb).contDiff.contDiffAt.comp _ contDiffAt_id.fst).clm_apply
    contDiffAt_id.snd)

variable [FiniteDimensional ℝ H]

lemma recover (hb : IsBilinearMap ℝ L) {z : F} (hi : ∀ w, L z w = 0 → w = 0) :
    ∃ R : F × H → G, (∀ y, ContDiffAt ℝ ∞ R (z, y)) ∧
      ∀ᶠ z' in 𝓝 z, ∀ w, R (z', L z' w) = w := by
  obtain ⟨B, hB⟩ := (hb.toLinearMap z).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr hi)
  let b := B.toContinuousLinearMap
  let a := fun v => b.comp (cur hb v)
  have hc : ContDiffAt ℝ ∞ a z :=
    contDiffAt_const.clm_comp (cur hb).contDiff.contDiffAt
  have ho : a z = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  have := FiniteDimensional.complete ℝ G
  have hi : ContDiffAt ℝ ∞ Ring.inverse (a z) := ho.symm ▸ contDiffAt_ringInverse ℝ 1
  refine ⟨fun v => Ring.inverse (a v.1) (b v.2), fun y =>
    ((hi.comp z hc).comp (z, y) contDiffAt_id.fst).clm_apply
      (b.contDiff.contDiffAt.comp _ contDiffAt_id.snd), ?_⟩
  have hu : ∀ᶠ v in 𝓝 z, IsUnit (a v) :=
    hc.continuousAt.eventually (Units.isOpen.mem_nhds (ho.symm ▸ isUnit_one))
  filter_upwards [hu] with v hv w
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hv) w

public lemma cancel {w w' : E → G} (hb : IsBilinearMap ℝ L)
    (h : Same m f g x) (hf : ContinuousAt f x)
    (hi : ∀ v, L (f x) v = 0 → v = 0)
    (hw : Same m (fun y => L (f y) (w y)) (fun y => L (g y) (w' y)) x) :
    Same m w w' x := by
  have hg : Tendsto g (𝓝 x) (𝓝 (f x)) := by
    cases m
    · exact hf.tendsto.congr' h
    · rw [h.val]
      exact (Agree.right h).continuousAt
  obtain ⟨R, hc, hu⟩ := recover hb hi
  exact ((h.prodMk hw).post (hc _)).congr
    ((hf.eventually hu).mono fun _ e => e _)
    ((hg.eventually hu).mono fun _ e => e _)

end Same
end

namespace Compare
open scoped VRing

open Module

/-! ## Algebraic injectivity -/

lemma skew_apply (u v w : V 4) :
    (skew u v).act w = mdot v w • u - mdot u w • v := by vring

lemma skew_act (a : LorAlg) (v w : V 4) :
    mdot (a.act v) w = -mdot (a.act w) v := by vring

lemma mext {u v : V 4} (h : ∀ w, mdot u w = mdot v w) : u = v := by
  funext i
  simpa only [mdot_eq_bil, bil, Matrix.mulVec_mulVec, eta_mul_eta,
    Matrix.one_mulVec, dotProduct_single, mul_one] using h (eta 4 *ᵥ (Pi.single i 1))

lemma mzero (v : V 4) : mdot 0 v = 0 := by vring
lemma mscale (v w : V 4) (r : ℝ) : mdot (r • v) w = r * mdot v w := by vring

variable {e : Frm (V 4)}

@[expose] public def Rank (e : Frm (V 4)) : Prop :=
  3 ≤ finrank ℝ (Submodule.span ℝ (range e))

lemma Rank.kill (h : Rank e) (u v : V 4) {r : ℝ}
    (hs : ∀ i, ∃ a b : ℝ, r • e i = a • u + b • v) :
    r = 0 := by
  classical
  by_contra hr
  have he : Submodule.span ℝ (range e) ≤ Submodule.span ℝ {u, v} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, b, hab⟩ := hs i
    exact (Submodule.smul_mem_iff _ hr).mp (Submodule.mem_span_pair.mpr ⟨a, b, hab.symm⟩)
  have hc : ({u, v} : Set _).toFinset.card ≤ 2 := by
    rw [toFinset_insert, toFinset_singleton]
    simpa using Finset.card_insert_le u {v}
  exact (by decide : ¬3 ≤ (2:ℕ))
    (le_trans h ((Submodule.finrank_mono he).trans ((finrank_span_le_card _).trans hc)))

lemma Rank.pivot (h : Rank e) : ∃ i w, mdot (e i) w ≠ 0 := by
  by_contra! hw
  have hz (i) : e i = 0 := mext fun w => by rw [mzero, hw]
  apply one_ne_zero (α := ℝ)
  exact h.kill 0 0 fun i => ⟨0, 0, by simp [hz i]⟩

lemma testsym {N : Type} [AddCommGroup N] [Module ℝ N] {r : Fin 4 → Fin 4 → N}
    (h : (two fun i j => r i j - r j i) = 0) (i j : Fin 4) : r i j = r j i := by
  have he := congrArg (fun z => Two.get z i j) h
  have get_zero : Two.get (0 : Two N) i j = 0 :=
    get_two (r := fun _ _ => (0 : N)) (by intros; simp) i j
  rw [get_two (by intros; abel), get_zero] at he
  exact sub_eq_zero.mp he

/-- Readout on the Schouten slot. -/
def testP (e u : Frm (V 4)) : Two LorAlg :=
  two fun i j => skew (u i) (e j) - skew (u j) (e i)

section
variable (h : Rank e) {u : Frm (V 4)} (ht : testP e u = 0)
include ht

/- Contracted test. Regard as constraining linear combinations of
the two vector families (indexed by j). -/

lemma contract (i j : Fin 4) (w : V 4) :
    mdot (u i) w • e j + mdot (e i) w • u j =
      mdot (e j) w • u i + mdot (u j) w • e i := by
  have hp := testsym (r := fun i j => skew (u i) (e j)) ht i j
  have hx := congrArg (fun a => LorAlg.act a w) hp
  simp only [skew_apply] at hx
  linear_combination (norm := abel) -hx

include h

lemma proportional (i k : Fin 4) (w : V 4) :
    mdot (e k) w * mdot (u i) w - mdot (e i) w * mdot (u k) w = 0 := by
  apply h.kill (mdot (e k) w • u i - mdot (e i) w • u k)
    (mdot (e k) w • e i - mdot (e i) w • e k)
  intro j
  refine ⟨mdot (e j) w, mdot (u j) w, ?_⟩
  linear_combination (norm := module)
    mdot (e k) w • contract ht i j w - mdot (e i) w • contract ht k j w

/-- The contracted combination in fact has rank at most one. -/
lemma line (i : Fin 4) (w : V 4) :
    ∃ v : V 4, ∀ j, ∃ a : ℝ, mdot (u i) w • e j + mdot (e i) w • u j = a • v := by
  by_cases hk : ∃ k, mdot (e k) w ≠ 0
  · obtain ⟨k, hk⟩ := hk
    let r := mdot (u k) w / mdot (e k) w
    refine ⟨u i + r • e i, ?_⟩
    intro j
    have hr : mdot (u j) w = mdot (e j) w * r := by
      unfold r
      rw [← mul_div_assoc, eq_div_iff hk, mul_comm]
      exact sub_eq_zero.mp (proportional h ht j k w)
    exact ⟨_, by rw [contract ht i j w, hr, smul_add, smul_smul]⟩
  · push Not at hk
    exact ⟨e i, fun j => ⟨_, by rw [contract ht i j w, hk, zero_smul, zero_add]⟩⟩

lemma proportional_all (i k : Fin 4) (w v : V 4) :
    mdot (e k) v * mdot (u i) w - mdot (e i) w * mdot (u k) v = 0 := by
  obtain ⟨x, hx⟩ := line h ht i w
  obtain ⟨y, hy⟩ := line h ht k v
  apply h.kill x y
  intro j
  obtain ⟨a, ha⟩ := hx j
  obtain ⟨b, hb⟩ := hy j
  refine ⟨mdot (e k) v * a, -mdot (e i) w * b, ?_⟩
  linear_combination (norm := module) mdot (e k) v • ha - mdot (e i) w • hb

lemma inject_p : u = 0 := by
  obtain ⟨k, v, hk⟩ := h.pivot
  let r := mdot (u k) v / mdot (e k) v
  have hi (i) : u i = r • e i := by
    apply mext; intro w
    rw [mscale, mul_comm]
    unfold r
    rw [← mul_div_assoc, eq_div_iff hk, mul_comm]
    exact sub_eq_zero.mp (proportional_all h ht i k w v)
  funext i
  change u i = 0
  apply mext
  intro w
  rw [mzero]
  obtain ⟨x, hx⟩ := line h ht i w
  have hz : mdot (u i) w + mdot (u i) w = 0 := by
    apply h.kill x 0
    intro j
    obtain ⟨a, ha⟩ := hx j
    refine ⟨a, 0, ?_⟩
    rw [zero_smul, add_zero, ← ha, hi j, hi i, mscale, add_smul, smul_smul,
      mul_comm r]
  linarith
end

lemma annihilates {s : Set (V 4)} {v u : V 4} (h : ∀ w ∈ s, mdot w v = 0)
    (hu : u ∈ Submodule.span ℝ s) : mdot u v = 0 :=
  Submodule.span_induction h (mzero _)
    (fun x y _ _ hx hy => by
      rw [show mdot (x+y) v = mdot x v + mdot y v by vring, hx, hy, add_zero])
    (fun _ _ _ hx => by rw [mscale, hx, mul_zero]) hu

/-- Completing the solder with the normal. -/
public structure Rich (n : V 4) (e : Frm (V 4)) : Prop where
  rank : Rank e
  unit : mdot n n = 1
  orth : ∀ i, mdot (e i) n = 0

variable {n : V 4}

lemma Rich.span (h : Rich n e) : Submodule.span ℝ (insert n (range e)) = ⊤ := by
  have hn : n ∉ Submodule.span ℝ (range e) := by
    refine fun he => one_ne_zero (h.unit.symm.trans (annihilates ?_ he))
    rintro _ ⟨i, rfl⟩
    exact h.orth i
  have hl : Submodule.span ℝ (range e) < Submodule.span ℝ (insert n (range e)) :=
    lt_of_le_not_ge (Submodule.span_mono (subset_insert ..))
      (fun hl => hn (hl (Submodule.subset_span (mem_insert ..))))
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact lt_of_le_of_lt h.rank (Submodule.finrank_lt_finrank_of_lt hl)

lemma mcomm (v w : V 4) : mdot v w = mdot w v := by vring

lemma Rich.kill (h : Rich n e) {v : V 4}
    (hn : mdot v n = 0) (he : ∀ i, mdot v (e i) = 0) : v = 0 := by
  apply mext; intro w
  rw [mzero, mcomm]
  apply annihilates _ (h.span.symm ▸ Submodule.mem_top)
  rintro _ (rfl | ⟨i, rfl⟩)
  · rwa [mcomm]
  · rw [mcomm, he]

/-- Readout on the Lorentz slot. -/
def testLor (z : V 4 × Frm (V 4)) (γ : Frm LorAlg) :
    Frm (V 4) × Two (V 4) :=
  (fun i => (γ i).act z.1,
    two fun i j => (γ i).act (z.2 j) - (γ j).act (z.2 i))

lemma inject_lor (h : Rich n e) (γ : Frm LorAlg) (ht : testLor (n, e) γ = 0) :
    γ = 0 := by
  have hn (i) : (γ i).act n = 0 := congrArg (fun z => z.1 i) ht
  have hs : ∀ i j, (γ i).act (e j) = (γ j).act (e i) :=
    testsym (congrArg Prod.snd ht)
  funext i
  have he (j) : (γ i).act (e j) = 0 := by
    apply h.kill (by rw [skew_act, hn, mzero, neg_zero])
    intro k
    rw [← neg_eq_self]
    conv_lhs => rw [skew_act, hs i k, skew_act, hs k j, skew_act, hs j i, neg_neg, neg_neg]
  change γ i = 0
  apply LorAlg.mat_injective
  rw [LorAlg.mat_zero]
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [Matrix.zero_mulVec, LorAlg.mat_mulVec]
  apply h.kill (by rw [skew_act, hn, mzero, neg_zero])
  intro j
  rw [skew_act, he, mzero, neg_zero]

/-! Bilinearity -/

lemma bilinear_lor : IsBilinearMap ℝ testLor := by constructor <;> intros <;> vring
lemma bilinear_p : IsBilinearMap ℝ testP := by constructor <;> intros <;> vring

/-! ## Reading the slots from the equations -/

variable {m : Lens} {u u' : V 4 → Raw} {p : V 4}

/-- First two residuals only; independent of source. -/
@[expose] public def err (u : V 4 → Raw) (p : V 4) :=
  ((unsplitAt u p 0).E, (unsplitAt u p 0).F)

@[expose] public def solder (u : V 4 → Raw) (p : V 4) :=
  Cartan.e (u p).conn

def I (u : V 4 → Raw) (p : V 4) := (u p).I
def leg (u : V 4 → Raw) (p : V 4) := legs (u p).A
def lam (u : V 4 → Raw) (p : V 4) (i : Fin 4) := ((u p).A i).lam
def gam (u : V 4 → Raw) (p : V 4) (i : Fin 4) := ((u p).A i).γ
def sch (u : V 4 → Raw) (p : V 4) (i : Fin 4) := ((u p).A i).p

def nleg (u : V 4 → Raw) (p : V 4) := ((I u p).n, leg u p)

lemma read_normal (h : (u p).I.Ω = 0) (i : Fin 4) :
    (gam u p i).act (I u p).n =
      ((err u p).1 i).n - (parts (I u) p i).n - (I u p).s • leg u p i := by
  have ho : (I u p).Ω = 0 := h
  change _ = ((parts (I u) p i).n +
    ((I u p).Ω • sch u p i + (gam u p i).act (I u p).n + (I u p).s • leg u p i)) - _ - _
  rw [ho, zero_smul]
  abel

def dA (u : V 4 → Raw) := parts (fun q => (u q).A)

section
variable (hu : DifferentiableAt ℝ u p)
include hu

lemma err_get (i j : Fin 4) :
    (err u p).2.get i j =
      dA u p i j - dA u p j i + ((u p).A i).br ((u p).A j) -
      insertJ (u p).I ((u p).r.get i j) := by
  apply TAlg.mat_injective
  unfold err
  dsimp only
  rw [F_mat hu, Cartan.F, pd_rawConn hu, pd_rawConn hu,
    TAlg.mat_sub, TAlg.mat_add, TAlg.mat_sub, TAlg.mat_br, ← add_sub_assoc]
  rfl

lemma project {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (L : TAlg →L[ℝ] N) (i j : Fin 4) :
    parts (fun q k => L ((u q).A k)) p i j = L (dA u p i j) := by
  let K : Frm TAlg →L[ℝ] Frm N :=
    .pi fun k => L.comp (.proj k)
  have dh : DifferentiableAt ℝ (fun q => (u q).A) p := hu.snd.fst
  exact congrFun (pd_clm_comp K dh) j

lemma leg_d (i j : Fin 4) : parts (leg u) p i j = (dA u p i j).e :=
  let L : TAlg →L[ℝ] V 4 := (ContinuousLinearMap.fst ..).comp (.snd ..)
  project hu L i j

lemma gam_d (i j : Fin 4) : parts (gam u) p i j = (dA u p i j).γ :=
  let L : TAlg →L[ℝ] LorAlg :=
    (ContinuousLinearMap.snd ..).comp ((ContinuousLinearMap.snd ..).comp (.snd ..))
  project hu L i j

lemma read_tor (i j : Fin 4) :
    (gam u p i).act (leg u p j) - (gam u p j).act (leg u p i) =
      ((err u p).2.get i j).e - (parts (leg u) p i j - parts (leg u) p j i) -
        (lam u p i • leg u p j - lam u p j • leg u p i) := by
  rw [err_get hu, leg_d hu, leg_d hu]
  vring

lemma read_sch (h : (u p).I.Ω = 0) (i j : Fin 4) :
    skew (sch u p i) (leg u p j) - skew (sch u p j) (leg u p i) =
      parts (gam u) p i j - parts (gam u) p j i +
        (gam u p i).br (gam u p j) - ((err u p).2.get i j).γ := by
  rw [err_get hu, gam_d hu, gam_d hu]
  vring_mod [h]

end

lemma same_two {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {f g : V 4 → Fin 4 → Fin 4 → N}
    (h : ∀ i j, Same m (fun q => f q i j) (fun q => g q i j) p) :
    Same m (fun q => two (f q)) (fun q => two (g q)) p := by
  unfold two
  apply Same.prodMk
  · exact Same.pi fun i => h 0 i.succ
  · apply Same.pi
    intro i
    fin_cases i <;> exact h _ _

/-- Wall system (we keep residuals arbitrary; only their agreement matters). -/
public structure Sys (u : V 4 → Raw) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 1 u p
  wall : ∀ᶠ q in 𝓝 p, (u q).I.Ω = 0

structure Match (m : Lens) (u u' : V 4 → Raw) (p : V 4) : Prop where
  left : Sys u p
  right : Sys u' p
  rich : Rich (I u p).n (leg u p)
  si : Same m (I u) (I u') p
  sold : Same m (solder u) (solder u') p
  se : Same m (err u) (err u') p

lemma Sys.diff (h : Sys u p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
  (h.cd.eventually (by decide)).mono fun _ hc => hc.differentiableAt one_ne_zero

lemma Sys.cleg (h : Sys u p) : ContinuousAt (leg u) p :=
  (contDiffAt_pi.mpr fun i => (cd_rawA h.cd i).snd.fst).continuousAt

lemma leg_mid (u q i) : leg u q i = middle (solder u q i) :=
  (TAlg.middle_mulVec_X _).symm

lemma lam_mid (u q i) : lam u q i = -(solder u q i 1) := by
  change ((u q).A i).lam = -((((u q).A i).mat *ᵥ X) 1)
  rw [TAlg.mulVec_X]
  exact (neg_neg _).symm

namespace Match
variable (h : Match m u u' p)
include h

lemma sleg : Same m (leg u) (leg u') p := by
  apply Same.pi
  intro i
  simp only [leg_mid]
  exact (h.sold.apply i).post (cd_middle contDiffAt_id)

lemma slam : Same m (lam u) (lam u') p := by
  apply Same.pi
  intro i
  simp only [lam_mid]
  exact ((h.sold.apply i).apply 1).post contDiffAt_id.neg

lemma normal (i : Fin 4) :
    Same m (fun q => (gam u q i).act (I u q).n)
      (fun q => (gam u' q i).act (I u' q).n) p :=
  (((h.se.fst.apply i).snd.fst.sub (h.si.parts.apply i).snd.fst).sub
    (h.si.snd.snd.smul (h.sleg.apply i))).congr
      (h.left.wall.mono fun _ hw => (read_normal hw i).symm)
      (h.right.wall.mono fun _ hw => (read_normal hw i).symm)

lemma errSlot (i j : Fin 4) :
    Same m (fun q => (err u q).2.get i j) (fun q => (err u' q).2.get i j) p :=
  h.se.snd.post (slotCd_get contDiffAt_id i j)

lemma tor (i j : Fin 4) :
    Same m (fun q => (gam u q i).act (leg u q j) - (gam u q j).act (leg u q i))
      (fun q => (gam u' q i).act (leg u' q j) - (gam u' q j).act (leg u' q i)) p :=
  have sd := h.sleg.parts
  have hb i j := (h.slam.apply i).smul (h.sleg.apply j)
  (((h.errSlot i j).snd.fst.sub
    (((sd.apply i).apply j).sub ((sd.apply j).apply i))).sub
      ((hb i j).sub (hb j i))).congr
        (h.left.diff.mono fun _ hd => (read_tor hd i j).symm)
        (h.right.diff.mono fun _ hd => (read_tor hd i j).symm)

lemma sgam : Same m (gam u) (gam u') p := by
  have sn : Same m (nleg u) (nleg u') p :=
    h.si.snd.fst.prodMk h.sleg
  have cn : ContinuousAt (nleg u) p :=
    (cd_rawI h.left.cd).snd.fst.continuousAt.prodMk h.left.cleg
  apply Same.cancel bilinear_lor sn cn (inject_lor h.rich)
  unfold testLor
  refine Same.prodMk (Same.pi fun i => h.normal i) ?_
  exact same_two fun i j => h.tor i j

omit h in
lemma bilinear_br : IsBilinearMap ℝ LorAlg.br := by constructor <;> intros <;> vring

lemma ssch : Same m (sch u) (sch u') p := by
  apply Same.cancel bilinear_p h.sleg h.left.cleg (fun _ => inject_p h.rich.rank)
  unfold testP
  apply same_two
  intro i j
  have sd := h.sgam.parts
  have hb := (h.sgam.apply i).bilinear (h.sgam.apply j) bilinear_br
  have he := (((((sd.apply i).apply j).sub ((sd.apply j).apply i)).add hb).sub
    (h.errSlot i j).snd.snd.snd)
  exact he.congr
    ((h.left.diff.and h.left.wall).mono fun _ hw => (read_sch hw.1 hw.2 i j).symm)
    ((h.right.diff.and h.right.wall).mono fun _ hw => (read_sch hw.1 hw.2 i j).symm)

end Match

public lemma unique (hu : Sys u p) (hu' : Sys u' p)
    (hr : Rich (u p).I.n (legs (u p).A))
    (hi : Same m (fun q => (u q).I) (fun q => (u' q).I) p)
    (hs : Same m (solder u) (solder u') p)
    (he : Same m (err u) (err u') p) :
    Same m (fun q => (u q).A) (fun q => (u' q).A) p :=
  have h : Match m u u' p := ⟨hu, hu', hr, hi, hs, he⟩
  Same.pi fun i => (h.slam.apply i).prodMk
    ((h.sleg.apply i).prodMk ((h.ssch.apply i).prodMk (h.sgam.apply i)))

public lemma rich_wall (hu : Sys u p) (he : err u p = 0)
    (hr : Rank (legs (u p).A)) (hn : (u p).I.dot (u p).I = 1) :
    Rich (u p).I.n (legs (u p).A) where
  rank := hr
  unit := by simpa [Tcr.dot, hu.wall.self_of_nhds] using hn
  orth i := by
    have hd : DifferentiableAt ℝ (fun q => (u q).I) p := hu.diff.self_of_nhds.fst
    have ho : (fun q => (u q).I.Ω) =ᶠ[𝓝 p] fun _ => 0 := hu.wall
    have hw : (pd i (fun q => (u q).I) p).Ω = 0 :=
      (pd_fst hd).symm.trans (ho.pd_eq.trans (pd_const ..))
    have hz := congrArg (fun z => (z.1 i).Ω) he
    change (pd i (fun q => (u q).I) p).Ω +
      (((u p).A i).lam * (u p).I.Ω - mdot (legs (u p).A i) (u p).I.n) = 0 at hz
    simpa [hw, hu.wall.self_of_nhds] using hz

/-! ## Wall pullbacks -/

open _root_.Matrix
variable {y : V 4 → V 4}

public lemma rank_pull (hd : (u (y p)).cof.det ≠ 0)
    (hr : 3 ≤ finrank ℝ (fderiv ℝ y p).range) :
    Rank (legs (pullRaw u y p).A) := by
  let A := (u (y p)).cof
  change 3 ≤ finrank ℝ (Submodule.span ℝ (range (pullRaw u y p).cof.col))
  rw [← range_mulVecLin, pullRaw_cof]
  apply hr.trans
  have ho : IsUnit A := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)
  have hm : ∀ v ∈ (fderiv ℝ y p).range, A.mulVecLin v ∈ (A * jacmat y p).mulVecLin.range := by
    rintro _ ⟨w, rfl⟩
    exact ⟨w, (mulVec_mulVec w A _).symm.trans (congrArg _ (jacmat_mulVec y p w))⟩
  exact (A.mulVecLin.restrict hm).finrank_le_finrank_of_injective
    (fun _ _ h => Subtype.ext (mulVec_injective_of_isUnit ho (congrArg Subtype.val h)))

lemma pulled_solder :
    solder (pullRaw u y) p = Cartan.e (pullback (rawConn u) y p) := by
  rw [← pullRaw_conn]; rfl

lemma err_eq (u : V 4 → Raw) (p) (Y) :
    err u p = ((unsplitAt u p Y).E, (unsplitAt u p Y).F) := by
  -- E,F do not depend on Y
  simp only [err, unsplitAt, unsplit, Res.E, Res.F]

variable [TransformAPI]

public lemma err_exact (hu : DifferentiableAt ℝ u (y p)) (hy : ContDiffAt ℝ 2 y p)
    {Y} (he : Exact u 1 (y p) Y) :
    err (pullRaw u y) p = 0 := by
  have hz := unsplit_pullRaw hu hy Y
  rw [he.eqn, (linear_pullRes _).map_zero] at hz
  rw [err_eq _ _ (pull₃ _ Y), hz]
  rfl

public lemma pull_exact (hu : ContDiffAt ℝ 1 u (y p)) (hy : ContDiffAt ℝ 2 y p)
    (he : ∀ᶠ q in 𝓝 p, ∃ Y, Exact u 1 (y q) Y) :
    err (pullRaw u y) =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [hy.continuousAt.eventually (hu.eventually (by decide)),
    hy.eventually (by decide), he] with q hu hy ⟨_, he⟩
  exact err_exact (hu.differentiableAt one_ne_zero) hy he

public lemma wall_unique
    (hu : ContDiffAt ℝ 1 u (y p)) (hu' : ContDiffAt ℝ 1 u' (y p))
    (hy : ContDiffAt ℝ 2 y p)
    (hr : 3 ≤ Module.finrank ℝ (fderiv ℝ y p).range)
    (he : ∀ᶠ q in 𝓝 p, (∃ Y, Exact u 1 (y q) Y) ∧ (∃ Y, Exact u' 1 (y q) Y))
    (ho : ∀ᶠ q in 𝓝 p, (u (y q)).I.Ω = 0)
    (hi : ∀ᶠ q in 𝓝 p, (u (y q)).I = (u' (y q)).I)
    (hs : ∀ᶠ q in 𝓝 p,
      Cartan.e (pullback (rawConn u) y q) = Cartan.e (pullback (rawConn u') y q)) :
    pullback (rawConn u) y p = pullback (rawConn u') y p := by
  have h : Sys (pullRaw u y) p := ⟨cd_pullRaw hu hy, ho⟩
  have h' : Sys (pullRaw u' y) p :=
    ⟨cd_pullRaw hu' hy, (ho.and hi).mono fun _ hw => (congrArg Tcr.Ω hw.2.symm).trans hw.1⟩
  have hz := pull_exact hu hy (he.mono fun _ => And.left)
  have hz' := pull_exact hu' hy (he.mono fun _ => And.right)
  obtain ⟨Y, he₀⟩ := he.self_of_nhds.left
  have hRich := rich_wall h hz.eq_of_nhds (rank_pull he₀.det hr) he₀.normEq
  simp only [← pulled_solder] at hs
  have ha := unique (m := .germ) h h' hRich hi hs (hz.trans hz'.symm)
  rw [← pullRaw_conn, ← pullRaw_conn]
  funext i; exact congrArg (fun a => TAlg.mat (a i)) ha.val

public lemma pull_flat (hu : ContDiffAt ℝ 1 u (y p)) (hy : ContDiffAt ℝ ∞ y p)
    (he : FlatAt (fun q => unsplitAt u q 0) (y p)) :
    FlatAt (err (pullRaw u y)) p := by
  have he' := he.comp hy
  have hj := Agree.refl (hy.jacmat (r := ∞) le_rfl)
  have h := (hj.prodMk he'.agree).post (cd_pullRes contDiffAt_id.fst contDiffAt_id.snd)
  have hz (A : Mat 4 4) : pullRes A 0 = 0 := (linear_pullRes _).map_zero
  simp only [id_eq, hz] at h
  have g : ContDiff ℝ ∞ (fun z : Res => (z.E, z.F)) :=
    contDiff_id.fst.prodMk contDiff_id.snd.fst
  have ha := h.post g.contDiffAt
  apply (Agree.zero ha).congr
  filter_upwards [hy.continuousAt.eventually (hu.eventually (by decide)),
    (hy.of_le (by decide : 2 ≤ (∞ : ℕ∞ω))).eventually (by decide)] with q hu hy
  rw [← unsplit_pullRaw (hu.differentiableAt one_ne_zero) hy]
  exact (err_eq ..).symm

end Compare

/-! ## Comparing to flat shadow -/

open Drum _root_.Matrix ShadowCalc

variable {d : Drum} {u : V 4 → Raw} {p : V 4} {H : V 4 → Mat 6 6}

/-- Shadow-shaped part of pullback to the wall. -/
@[expose] public def mask (d : Drum) (u : V 4 → Raw) (p : V 4) : Shadow :=
  let b := pullRaw u d.retract p
  (b.I, b.A)

public lemma tracks_mask (hp : p ∈ d.wall) (h : mask d u p = shadow d H p) :
    Tracks d H p (u p) := by
  unfold mask at h
  dsimp only at h
  rw [pullRaw_I, pullRaw_A, retract_eq hp, jacmat_retract hp] at h
  constructor
  · rw [← h]; rfl
  · rw [← h]
    change _ = pull₁ _ (pull₁ _ _)
    rw [← pull₁_mul, tang_idem hp]

/-- Identification on the wall. H maps the normalized tractor
to the pole and tangential solder to d(H X). No curvature assumption. -/
public structure Model (d : Drum) (u : V 4 → Raw) (H : V 4 → Mat 6 6) (p : V 4) :
    Prop where
  ortho : IsOrtho (H p)
  scale : (u p).I.Ω = 0
  unit : H p *ᵥ unitTractor (u p) = pole
  maps : ∀ v, d.conormal p ⬝ᵥ v = 0 →
    H p *ᵥ leg (u p) v = (fderiv ℝ (H ∘ d.retract) p v) *ᵥ X

/-- Wall germ for comparing to shadow. -/
public structure Port (d : Drum) (u : V 4 → Raw) (H : V 4 → Mat 6 6) (p : V 4) :
    Prop where
  wall : p ∈ d.wall
  cd : ContDiffAt ℝ 1 u p
  smoothH : ContDiffAt ℝ 2 (H ∘ d.retract) p
  det : (u p).cof.det ≠ 0
  model : ∀ᶠ q in 𝓝[d.wall] p, Model d u H q

public lemma rank_retract (hp : p ∈ d.wall) :
    3 ≤ Module.finrank ℝ (fderiv ℝ d.retract p).range := by
  let L := (fderiv ℝ d.retract p).toLinearMap
  have hk : L.ker ≤ Submodule.span ℝ {d.conormal p} := by
    intro v hv
    change fderiv ℝ d.retract p v = 0 at hv
    rw [fderiv_retract hp] at hv
    exact Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp hv).symm⟩
  have h := Submodule.finrank_mono hk
  rw [finrank_span_singleton (conormal_ne_zero hp)] at h
  have e := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e
  change 3 ≤ Module.finrank ℝ L.range
  omega

public lemma tangent_retract (hp : d.depth (sp p) < d.width) (v : V 4) :
    d.conormal (d.retract p) ⬝ᵥ fderiv ℝ d.retract p v = 0 := by
  have hq := retract_mem hp
  have e := (retract_idem hp).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (differentiableAt_retract hq)
    ((contDiffAt_retract' hp).differentiableAt one_ne_zero)] at e
  rw [← DFunLike.congr_fun e v, ContinuousLinearMap.comp_apply,
    fderiv_retract_eq_tang hq, conormal_dot_tang hq]

lemma isUnit_H {A : Mat 6 6} (h : IsOrtho A) : IsUnit A :=
  (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h.det_ne)

@[expose] public def lengthSq (u : V 4 → Raw) (p : V 4) := (u p).I.dot (u p).I

lemma unit_retract (h : Model d u H (d.retract p)) :
    (field d H p).I =
      (Real.sqrt (lengthSq u (d.retract p)))⁻¹ • (pullRaw u d.retract p).I := by
  apply Tcr.vec_injective
  rw [Tcr.vec_smul, pullRaw_I]
  change (Tcr.ofVec (Cartan.adj (H (d.retract p)) *ᵥ pole)).vec = unitTractor _
  rw [Tcr.vec_ofVec, ← h.unit, mulVec_mulVec, isOrtho_iff_adj.mp h.ortho, one_mulVec]

lemma solder_retract (hp : d.depth (sp p) < d.width)
    (h : Model d u H (d.retract p))
    (ho : ∀ᶠ q in 𝓝 p, IsOrtho ((H ∘ d.retract) q))
    (hd : DifferentiableAt ℝ (H ∘ d.retract) p)
    (hd' : DifferentiableAt ℝ (H ∘ d.retract) (d.retract p)) :
    Compare.solder (pullRaw u d.retract) p = Compare.solder (field d H) p := by
  funext i
  apply mulVec_injective_of_isUnit (isUnit_H h.ortho)
  rw [Compare.pulled_solder, e_pullback]
  change H (d.retract p) *ᵥ leg (u (d.retract p)) (pd i d.retract p) =
    (H ∘ d.retract) p *ᵥ (((shadow d H p).A i).mat *ᵥ X)
  have he : (H ∘ d.retract) ∘ d.retract =ᶠ[𝓝 p] H ∘ d.retract :=
    (retract_idem hp).fun_comp H
  rw [h.maps (pd i _ _) (tangent_retract hp _),
    mulVec_mulVec, ← diff_retract ho hd,
    ← pd_comp hd' ((contDiffAt_retract' hp).differentiableAt one_ne_zero), he.pd_eq]

namespace Port
variable (h : Port d u H p)
include h

lemma retr : ∀ᶠ q in 𝓝 p, Model d u H (d.retract q) :=
  (tendsto_retract h.wall).eventually h.model

lemma ortho : ∀ᶠ q in 𝓝 p, IsOrtho ((H ∘ d.retract) q) :=
  h.retr.mono fun _ => Model.ortho

lemma solder : Compare.solder (pullRaw u d.retract) =ᶠ[𝓝 p] Compare.solder (field d H) := by
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (H ∘ d.retract) q :=
    (h.smoothH.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  filter_upwards [eventually_depth_wall h.wall, h.retr, h.ortho.eventually_nhds,
    hd, (tendsto_retract h.wall).eventually (hd.filter_mono nhdsWithin_le_nhds)]
    with q a b c g i
  exact solder_retract a b c g i

lemma left : Compare.Sys (pullRaw u d.retract) p where
  cd := cd_pullRaw (by rw [retract_eq h.wall]; exact h.cd) (contDiffAt_retract h.wall)
  wall := h.retr.mono fun _ => Model.scale

lemma right : Compare.Sys (field d H) p where
  cd := cd_field h.smoothH
  wall := by
    filter_upwards [h.retr, h.left.wall] with q a b
    rw [unit_retract a]
    exact show _ * (pullRaw u d.retract q).I.Ω = 0 from by rw [b, mul_zero]

variable [GaugeAPI]

lemma err : Compare.err (field d H) =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [h.smoothH.eventually (by decide), h.ortho.eventually_nhds]
    with q hh ho
  obtain ⟨a, b⟩ := field_constraints hh ho
  exact Prod.ext a b

lemma flag {m : Lens}
    (hs : Same m (pullRaw u d.retract) (pullRaw u d.retract) p)
    (hn : Same m (lengthSq u ∘ d.retract) (fun _ => 1) p)
    (he : Same m (Compare.err (pullRaw u d.retract)) (fun _ => 0) p) :
    Same m (mask d u) (shadow d H) p := by
  have hi : Same m (fun q => (pullRaw u d.retract q).I) (fun q => (field d H q).I) p := by
    have hw : ContDiffAt ℝ ∞ (fun r => (Real.sqrt r)⁻¹) 1 :=
      (contDiffAt_id.sqrt (by norm_num)).inv (by norm_num)
    exact ((hn.symm.post hw).smul hs.fst).congr
      (.of_forall fun y => by
        rw [Real.sqrt_one, inv_one]
        exact one_smul ℝ (pullRaw u d.retract y).I)
      (h.retr.mono fun _ g => (unit_retract g).symm)
  have hr := Compare.rank_pull (u := u) (by rw [retract_eq h.wall]; exact h.det)
    (rank_retract h.wall)
  have hh := Compare.rich_wall h.left he.val hr hn.val
  have hb := hs.post (cd_e (cd_rawconn contDiffAt_id))
  have ha := Compare.unique h.left h.right hh hi (hb.congr .rfl h.solder)
    (he.congr .rfl h.err.symm)
  exact hi.prodMk ha

variable [TransformAPI]

/-- Comparing exact solutions to candidate Nick, even with matter. -/
public lemma tracks (he : ∀ᶠ q in 𝓝[d.wall] p, ∃ Y, Exact u 1 q Y) :
    Tracks d H p (u p) := by
  have hu := (tendsto_retract h.wall).eventually he
  have hn : lengthSq u ∘ d.retract =ᶠ[𝓝 p] fun _ => 1 :=
    hu.mono fun _ hu => hu.elim fun _ he => he.normEq
  have hz := Compare.pull_exact (by rw [retract_eq h.wall]; exact h.cd)
    (contDiffAt_retract h.wall) hu
  exact tracks_mask h.wall (h.flag (m := .germ) EventuallyEq.rfl hn hz).val

/-- Comparing to all orders, to check the PEC corner compatibility. -/
public lemma jets (hu : ContDiffAt ℝ ∞ u p)
    (hn : Agree (lengthSq u) (fun _ => 1) p)
    (he : FlatAt (fun q => unsplitAt u q 0) p) :
    Agree (mask d u) (shadow d H) p := by
  have cr := contDiffAt_retract (k := ∞) h.wall
  have hp := retract_eq h.wall
  have hw := cd_pullRaw (k := ∞) (u := u) (by rwa [hp]) cr
  have hz := Compare.pull_flat (u := u) (by rw [hp]; exact h.cd) cr (by rwa [hp])
  have hh : Agree (lengthSq u) (fun _ => 1) (d.retract p) := by rwa [hp]
  exact h.flag (m := .jets) (Agree.refl hw) (hh.comp (Agree.refl cr)) hz.agree

end Port

/-! ## Changing gauge for tracked solutions

The statements are pointwise and don't require the equations
or full-rank coordinate changes.
-/

variable {B B' : Plate} {y : V 4 → V 4} {G : V 4 → Mat 6 6}

lemma diff_prod (hf : DifferentiableAt ℝ H p) (hg : DifferentiableAt ℝ G p)
    (v : V 4) :
    fderiv ℝ (fun q => H q * G q) p v =
      fderiv ℝ H p v * G p + H p * fderiv ℝ G p v := by
  simp only [fderiv_apply_eq_sum_pd, pd_matrix_mul hf hg, Finset.sum_mul, Finset.mul_sum,
    smul_add, Finset.sum_add_distrib, smul_mul_assoc, Matrix.mul_smul]

public lemma tangent_y (hp : p ∈ d.wall) (hy : DifferentiableAt ℝ y p)
    (hw : ∀ᶠ q in 𝓝[d.wall] p, y q ∈ d.wall) {v} (hv : d.conormal p ⬝ᵥ v = 0) :
    d.conormal (y p) ⬝ᵥ fderiv ℝ y p v = 0 := by
  have hq := hw.self_of_nhdsWithin hp
  have hd := differentiableAt_retract hq
  have he : d.retract ∘ y =ᶠ[𝓝[d.wall] p] y := hw.mono fun _ => retract_eq
  rw [← fderiv_congr_wall hp he (hd.comp _ hy) hy hv, fderiv_comp p hd hy,
    ContinuousLinearMap.comp_apply, fderiv_retract_eq_tang hq, conormal_dot_tang hq]

lemma dH (hp : p ∈ d.wall) (h : B.Valid d 1 p) :
    DifferentiableAt ℝ (B.H ∘ d.retract) p :=
  (h.reg_H hp).self_of_nhds.differentiableAt one_ne_zero

lemma tracks_B (hp : p ∈ d.wall) (h : B.Valid d 1 p) (b : Raw) :
    Tracks d B.H p b ↔ B.H p *ᵥ b.I.vec = pole ∧
      ∀ v, d.conormal p ⬝ᵥ v = 0 →
        fderiv ℝ (B.H ∘ d.retract) p v = B.H p * evalOne b.conn v :=
  ShadowCalc.tracks hp ((h.nick hp).mono fun _ h => h.ortho) (dH hp h) _

public lemma temporal_track (hp : p ∈ d.wall) (h : B.Valid d 1 p)
    {b : Raw} (ht : Tracks d B.H p b) :
    b.A 0 = B.a p := by
  have he := (ShadowCalc.pull_eq_iff hp ..).mp ht.A _ (axis_tangent d p)
  rwa [axis, evalOne_single, evalOne_single, h.sync hp] at he

/-- Gauge and coordinate change (agrees with `transform` when full rank). -/
@[expose] public def dye (u : V 4 → Raw) (y : V 4 → V 4) (G : V 4 → Mat 6 6) :=
  gaugeRaw (pullRaw u y) G

section
variable (hd : DifferentiableAt ℝ G p) (hg : ∀ᶠ q in 𝓝 p, IsGauge (G q))
include hd hg

lemma dye_conn : (dye u y G p).conn =
    changeGauge (pullback (rawConn u) y) G p := by
  rw [← pullRaw_conn]
  exact gaugeRaw_conn _ hd hg

lemma dye_eval (v : V 4) :
    evalOne (dye u y G p).conn v * G p =
      G p * evalOne (u (y p)).conn (fderiv ℝ y p v) - fderiv ℝ G p v := by
  have he : evalOne (u (y p)).conn (fderiv ℝ y p v) =
      evalOne (pullback (rawConn u) y p) v := by
    rw [evalOne_pullback, jacmat_mulVec]; rfl
  rw [dye_conn hd hg, he, fderiv_apply_eq_sum_pd]
  simp only [evalOne, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, Matrix.mul_smul,
    changeGauge_mul hg.self_of_nhds.det_ne, smul_sub, Finset.sum_sub_distrib]

public lemma track_dye (hp : p ∈ d.wall) (hy : DifferentiableAt ℝ y p)
    (h : B.Valid d 1 (y p)) (h' : B'.Valid d 1 p)
    (ht : Tracks d B.H (y p) (u (y p)))
    (hw : ∀ᶠ q in 𝓝[d.wall] p, y q ∈ d.wall)
    (hm : ∀ᶠ q in 𝓝[d.wall] p, B'.H q * G q = B.H (y q)) :
    Tracks d B'.H p (dye u y G p) := by
  have hq := hw.self_of_nhdsWithin hp
  have hm₀ := hm.self_of_nhdsWithin hp
  obtain ⟨hi, ha⟩ := (tracks_B hq h _).mp ht
  rw [tracks_B hp h']
  constructor
  · rw [dye, gaugeRaw_I, gaugeI_vec, pullRaw_I, mulVec_mulVec, hm₀, hi]
  · intro v hv
    have he : (fun q => (B'.H ∘ d.retract) q * G q) =ᶠ[𝓝[d.wall] p]
        (B.H ∘ d.retract) ∘ y := by
      filter_upwards [self_mem_nhdsWithin, hw, hm] with q hs hq hm
      simpa only [Function.comp_apply, retract_eq hs, retract_eq hq]
    have hh := fderiv_congr_wall hp he ((dH hp h').matrix_mul hd) ((dH hq h).comp _ hy) hv
    rw [diff_prod (dH hp h') hd, fderiv_comp p (dH hq h) hy,
      ContinuousLinearMap.comp_apply, ha _ (tangent_y hp hy hw hv),
      Function.comp_apply, retract_eq hp] at hh
    apply (isUnit_H hg.self_of_nhds.ortho).mul_left_inj.mp
    rw [Matrix.mul_assoc, dye_eval hd hg, Matrix.mul_sub, ← Matrix.mul_assoc, hm₀]
    exact eq_sub_of_add_eq hh

lemma dyed_middle (i : Fin 4) :
    middle ((Cartan.adj (G p) * (dye u y G p).conn i * G p) *ᵥ X) =
      (u (y p)).cof *ᵥ pd i y p := by
  have ho := hg.self_of_nhds
  rw [dye_conn hd hg, ← mulVec_mulVec, ho.map_X, ← mulVec_mulVec, mulVec_smul]
  change middle (_ *ᵥ (_ • e _ _)) = _
  rw [e_changeGauge hd hg, mulVec_smul, mulVec_mulVec, isOrtho_iff_adj.mp ho.ortho,
    one_mulVec, middle_smul, middle_add, middle_smul, middle_smul, middle_X, smul_zero,
    add_zero, inv_smul_smul₀ ho.factor_ne, e_pullback]
  exact middle_leg ..

public lemma ode_dye (hn : (u (y p)).cof.det ≠ 0) (a : V 4 → TAlg) :
    ThreadODE u a y G p ↔ (dye u y G p).A 0 = a p := by
  let b := u (y p)
  have he := dye_eval (u := u) (y := y) hd hg axis
  rw [axis, evalOne_single] at he
  change ((dye u y G p).A 0).mat * G p =
    G p * evalOne b.conn (pd 0 y p) - pd 0 G p at he
  constructor
  · intro hw
    have hh : pd 0 G p = G p * evalOne b.conn (pd 0 y p) - (a p).mat * G p := by
      rw [show pd 0 y p = _ from congrArg Prod.fst hw]
      exact congrArg Prod.snd hw
    apply TAlg.mat_injective
    apply (isUnit_H hg.self_of_nhds.ortho).mul_left_inj.mp
    rw [he, hh, sub_sub_cancel]
  · intro ha
    have hv : cartanVel (u (y p)).conn ((dye u y G p).conn 0) (G p) = pd 0 y p := by
      rw [cartanVel, Raw.coframe_conn, dyed_middle hd hg, mulVec_mulVec, mat_inv_mul hn, one_mulVec]
    rw [ThreadODE, ← ha]
    unfold cartanField
    change cartanVel _ ((dye u y G p).A 0).mat _ = _ at hv
    rw [hv]
    exact Prod.ext rfl (eq_sub_of_add_eq' (eq_sub_iff_add_eq.mp he))

end

open WallPointCalc

public theorem makeWallFrameAPI [GemAPI] [TransformAPI] : WallFrameAPI where
  wall_unique := Compare.wall_unique
  cd_bridgeNick hp h h' ht ht' hf hf' :=
    cd_bridge (Point.usable ⟨h, hp, ht⟩ hf) (Point.usable ⟨h', hp, ht'⟩ hf')
  tint_eq hp h h' ht ht' := Point.tint_same ⟨h, hp, ht⟩ ⟨h', hp, ht'⟩
  bridgeNick_eq hp h h' ht ht' := Point.bridge_same ⟨h, hp, ht⟩ ⟨h', hp, ht'⟩
  tracks_gaugeRaw := by
    intro B B' d p u G hp h h' ht hg hd hm
    have hu := track_dye (u := u) hd hg hp differentiableAt_id h h' ht self_mem_nhdsWithin hm
    rwa [dye, pullRaw_id] at hu

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeWallFrameAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge
