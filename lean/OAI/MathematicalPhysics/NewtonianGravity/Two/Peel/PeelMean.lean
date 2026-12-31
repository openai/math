module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelVanish
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.NewtonianGravity.Poincare
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Invariant Hamiltonians, averaging and Borel extension

## Hamiltonian invariances; phase averaging

* `Invariant`: smooth (or analytic), translation and symmetry invariant,
  commuting with the angular integrals. `Reversible` adds reversal symmetry.
  API includes integration, differentiation in p.
* Phase average `mean`, periodic primitive `prim`. The latter solves the
  basic homological equation in the normalization.

## Borel lemma along the seam

* Homogeneous smooth functions on a punctured space have finite smoothness
  at zero, controlled by degree.
* The cutoff factor.
* A smooth series criterion on an open set.
* Borel realization: a formal sequence of reversible Hamiltonians along
  the seam, specified to successively higher orders, can be realized on
  a smaller tube by a single reversible smooth Hamiltonian.
  This is used as a completeness lemma for a formal contraction mapping.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

/-! ## Invariance and phase averages -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

/-! ### Two regularity regimes and parametric integrals -/

class High (σ : ℕ∞ω) : Prop where
  le : ∞ ≤ σ

instance : High ∞ := ⟨le_rfl⟩
instance : High ω := ⟨le_top⟩

variable {σ : ℕ∞ω}

theorem high_add [High σ] : σ + 1 ≤ σ := add_one_le High.le

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {x : E}

theorem high_diff [High σ] (h : ContDiffAt ℝ σ f x) : DiffAt f x :=
  (h.of_le High.le).differentiableAt (by decide)

end

local notation "I" => unitInterval

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def avg (u : ℝ → F) : F := ∫ t in (0 : ℝ)..1, u t

variable {u v : ℝ → F}

theorem avg_congr (h : ∀ t ∈ I, u t = v t) : avg u = avg v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact h

omit [NormedSpace ℝ F] in
open MeasureTheory in
theorem avg_integrable (hu : ContinuousOn u I) :
    IntervalIntegrable u volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hu)

theorem avg_add (hu : ContinuousOn u I) (hv : ContinuousOn v I) :
    avg (fun t => u t + v t) = avg u + avg v :=
  intervalIntegral.integral_add (avg_integrable hu) (avg_integrable hv)

theorem avg_sub (hu : ContinuousOn u I) (hv : ContinuousOn v I) :
    avg (fun t => u t - v t) = avg u - avg v :=
  intervalIntegral.integral_sub (avg_integrable hu) (avg_integrable hv)

theorem avg_smul (c : ℝ) : avg (fun t => c • u t) = c • avg u :=
  intervalIntegral.integral_smul c u

theorem avg_neg : avg (fun t => -u t) = -avg u :=
  intervalIntegral.integral_neg

theorem avg_flip : avg (fun t => u (1-t)) = avg u := by
  unfold avg
  rw [intervalIntegral.integral_comp_sub_left u, sub_zero, sub_self]

variable [CompleteSpace F]

theorem avg_const (c : F) : avg (fun _ => c) = c := by
  rw [avg, intervalIntegral.integral_const, sub_zero, one_smul]

theorem avg_ftc (hd : ∀ t ∈ I, HasDerivAt u (v t) t) (hv : ContinuousOn v I) :
    avg v = u 1 - u 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rw [uIcc_of_le zero_le_one]; exact hd) (avg_integrable hv)

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint regularity along a unit interval. -/
def Family (σ : ℕ∞ω) (u : E → ℝ → F) (x : E) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ σ (Function.uncurry u) (x,t)

namespace Family

variable {u v : E → ℝ → F} {x : E}

theorem continuous (hu : Family σ u x) : ContinuousOn (u x) I := fun t ht =>
  ((hu t ht).continuousAt.comp (f := fun s => (x,s)) (x := t)
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem sub (hu : Family σ u x) (hv : Family σ v x) :
    Family σ (fun y t => u y t - v y t) x := fun t ht => (hu t ht).sub (hv t ht)

theorem of_le (hu : Family σ u x) {τ} (h : τ ≤ σ) : Family τ u x :=
  fun t ht => (hu t ht).of_le h

private theorem on_interval (hu : Family σ u x) :
    ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ σ (Function.uncurry u) (x,t) := by
  rw [uIcc_of_le zero_le_one]
  exact hu

variable [CompleteSpace F]

theorem cd (hu : Family σ u x) : ContDiffAt ℝ σ (fun y => avg (u y)) x :=
  contDiffAt_intervalIntegral hu.on_interval

omit [CompleteSpace F] in
theorem df_avg [High σ] (hu : Family σ u x) (w : E) :
    df (fun y => avg (u y)) x w = avg (fun t => df (fun y => u y t) x w) :=
  fderiv_intervalIntegral
    (hu.of_le ((show 1 ≤ ∞ by decide).trans High.le)).on_interval w

theorem dx [High σ] (hu : Family σ u x) {w : E} {a : ℝ → F}
    (hd : ∀ t ∈ I, Dx x w (fun y => u y t) (a t)) :
    Dx x w (fun y => avg (u y)) (avg a) :=
  ((high_diff hu.cd).dx w).congr
    ((hu.df_avg w).trans (avg_congr (fun t ht => (hd t ht).eq)))

end Family
end

/-! ### Hamiltonian invariance -/

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}

/-- Pointwise conditions on an invariant Hamiltonian. -/
structure HAt (P : Problem M Z) (σ : ℕ∞ω) (H : Point M Z → ℝ) (x : Point M Z) : Prop where
  cd : ContDiffAt ℝ σ H x
  deck (n : ℤ) (b : ℝ) : H (x.deck n b) = H x
  sym : ∀ g ∈ P.sym, H (x.mapZ g) = H x
  conserved : ∀ J ∈ P.conserved, Dx x (P.Jdir J x) H 0

variable {H K : Point M Z → ℝ} {x : Point M Z}

namespace HAt

theorem diff [High σ] (h : HAt P σ H x) : DiffAt H x :=
  high_diff h.cd

theorem of_le (h : HAt P σ H x) {τ} (l : τ ≤ σ) : HAt P τ H x :=
  ⟨h.cd.of_le l, h.deck, h.sym, h.conserved⟩

theorem const (c : ℝ) : HAt P σ (fun _ => c) x :=
  ⟨contDiffAt_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Dx.const ..⟩

theorem add (h : HAt P σ H x) (k : HAt P σ K x) :
    HAt P σ (fun y => H y + K y) x where
  cd := h.cd.add k.cd
  deck _ _ := congrArg₂ _ (h.deck ..) (k.deck ..)
  sym _ hm := congrArg₂ _ (h.sym _ hm) (k.sym _ hm)
  conserved _ hm := ((h.conserved _ hm).add (k.conserved _ hm)).congr (by rw [add_zero])

theorem sub (h : HAt P σ H x) (k : HAt P σ K x) :
    HAt P σ (fun y => H y - K y) x where
  cd := h.cd.sub k.cd
  deck _ _ := congrArg₂ _ (h.deck ..) (k.deck ..)
  sym _ hm := congrArg₂ _ (h.sym _ hm) (k.sym _ hm)
  conserved _ hm := ((h.conserved _ hm).sub (k.conserved _ hm)).congr (by rw [sub_zero])

theorem mul (h : HAt P σ H x) (k : HAt P σ K x) :
    HAt P σ (fun y => H y * K y) x where
  cd := h.cd.mul k.cd
  deck _ _ := congrArg₂ _ (h.deck ..) (k.deck ..)
  sym _ hm := congrArg₂ _ (h.sym _ hm) (k.sym _ hm)
  conserved _ hm := ((h.conserved _ hm).mul (k.conserved _ hm)).congr (by rw [zero_mul, mul_zero, add_zero])

theorem independent [High σ] (hc : ContDiffAt ℝ σ H x)
    (hz : ∀ g : Z → Z, H (x.mapZ g) = H x)
    (hd : ∀ n b, H (x.deck n b) = H x) :
    HAt P σ H x where
  cd := hc
  deck := hd
  sym g _ := hz g
  conserved J _ := by
    refine ((high_diff hc).dx _).congr ?_
    let v := P.Jfield J x.z
    have h : Dx x.z v (fun z => x.mapZ fun _ => z) (P.Jdir J x) :=
      (Dx.const ..).prodMk (((Dx.const ..).prodMk (Dx.id ..)).prodMk (Dx.const ..))
    exact dx_eq (dx_post h (high_diff hc)) (Dx.const _ _ (H x))
      (.of_forall fun z => hz (fun _ => z))

theorem integral [High σ] {u : Point M Z → ℝ → ℝ}
    (hu : Family σ u x) (h : ∀ t ∈ I, HAt P σ (fun y => u y t) x) :
    HAt P σ (fun y => avg (u y)) x where
  cd := hu.cd
  deck n b := avg_congr (fun t ht => (h t ht).deck n b)
  sym g hg := avg_congr (fun t ht => (h t ht).sym g hg)
  conserved J hm :=
    (hu.dx (a := fun _ => 0) (fun t ht => (h t ht).conserved J hm)).congr (avg_const _)

theorem field_h_zero [FiniteDimensional ℝ Z] [High σ]
    (h : HAt P σ H x) : (P.field H x).2.2 = 0 :=
  P.field_h_zero h.diff fun b => by
    have hz := h.deck 0 b
    rwa [Point.deck, Int.cast_zero, mul_zero] at hz

theorem conserved_field [FiniteDimensional ℝ Z] [High σ]
    (h : HAt P σ H x) {J} (hm : J ∈ P.conserved) :
    df J x.z (P.field H x).1.2 = 0 := by
  rw [P.Jderiv_field J h.diff, show df H x _ = 0 from (h.conserved J hm).eq, neg_zero]

theorem comp {a : Point M Z → Point M Z}
    (h : HAt P σ H (a x)) (hc : ContDiffAt ℝ σ a x)
    (hd : ∀ n b, a (x.deck n b) = (a x).deck n b)
    (hs : ∀ g ∈ P.sym, a (x.mapZ g) = (a x).mapZ g)
    (hj : ∀ J ∈ P.conserved, Dx x (P.Jdir J x) a (P.Jdir J (a x))) :
    HAt P σ (fun y => H (a y)) x where
  cd := h.cd.comp x hc
  deck n b := (congrArg H (hd n b)).trans (h.deck n b)
  sym g hg := (congrArg H (hs g hg)).trans (h.sym g hg)
  conserved J hm := (h.conserved J hm).comp (hj J hm)

end HAt

namespace Tube

def Invariant (T : Tube P) (σ : ℕ∞ω) (H : Point M Z → ℝ) : Prop :=
  ∀ᶠ x in T.l, HAt P σ H x

structure Reversible (T : Tube P) (σ : ℕ∞ω) (H : Point M Z → ℝ) : Prop where
  inv : T.Invariant σ H
  rev : ∀ᶠ x in T.l, H (P.rev x) = H x

namespace Invariant

theorem reg (h : T.Invariant σ H) : T.Reg σ H :=
  ⟨h.mono fun _ hx => hx.cd, h.mono fun _ hx => hx.deck⟩

theorem of_le (h : T.Invariant σ H) {τ} (l : τ ≤ σ) : T.Invariant τ H :=
  h.mono fun _ hx => hx.of_le l

theorem add (h : T.Invariant σ H) (k : T.Invariant σ K) :
    T.Invariant σ (fun y => H y + K y) :=
  (h.and k).mono fun _ hx => hx.1.add hx.2

theorem sub (h : T.Invariant σ H) (k : T.Invariant σ K) :
    T.Invariant σ (fun y => H y - K y) :=
  (h.and k).mono fun _ hx => hx.1.sub hx.2

end Invariant

namespace Reversible

theorem of_le (h : T.Reversible σ H) {τ} (l : τ ≤ σ) : T.Reversible τ H :=
  ⟨h.inv.of_le l, h.rev⟩

theorem mono (h : T.Reversible σ H) {U : Tube P} (l : U.l ≤ T.l) :
    U.Reversible σ H :=
  ⟨l h.inv, l h.rev⟩

theorem const (c : ℝ) : T.Reversible σ (fun _ => c) :=
  ⟨Eventually.of_forall fun _ => HAt.const _, Eventually.of_forall fun _ => rfl⟩

theorem add (h : T.Reversible σ H) (k : T.Reversible σ K) :
    T.Reversible σ (fun y => H y + K y) :=
  ⟨h.inv.add k.inv, (h.rev.and k.rev).mono fun _ hx => congrArg₂ _ hx.1 hx.2⟩

theorem sub (h : T.Reversible σ H) (k : T.Reversible σ K) :
    T.Reversible σ (fun y => H y - K y) :=
  ⟨h.inv.sub k.inv, (h.rev.and k.rev).mono fun _ hx => congrArg₂ _ hx.1 hx.2⟩

end Reversible
end Tube

/-! ### p derivative -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {z : E}

private theorem cd_dir [High σ] (h : ContDiffAt ℝ σ f z) (w : E) :
    ContDiffAt ℝ σ (fun y => df f y w) z :=
  (h.fderiv_right high_add).clm_apply contDiffAt_const

private theorem dx_swap (h : ContDiffAt ℝ ∞ f z) {v w : E} {b}
    (hd : Dx z v (fun y => df f y w) b) :
    Dx z w (fun y => df f y v) b := by
  have d := high_diff (h.fderiv_right high_add)
  have e (v w : E) : Dx z v (fun y => df f y w) (df (df f) z v w) :=
    (d.dx v).clm_comp (ContinuousLinearMap.apply ℝ ℝ w)
  exact (e w v).congr (((h.isSymmSndFDerivAt (by simp)).eq w v).trans
    ((e v w).eq.symm.trans hd.eq))

end

def partialP (H : Point M Z → ℝ) (x : Point M Z) : ℝ := df H x pDir

private theorem dx_p (h : DiffAt H x)
    (hz : ∀ᶠ s in 𝓝 x.p, H (x.atP s) = 0) :
    Dx x pDir H 0 :=
  (h.dx pDir).congr
    (dx_eq (dx_post (x.dx_atP x.p) h) (Dx.const _ _ _) hz)

theorem DiffAt.deriv_p (h : DiffAt H x) :
    HasDerivAt (fun s => H (x.atP s)) (partialP H x) x.p :=
  (dx_post (x.dx_atP x.p) h).hasDerivAt

private theorem partialP_congr {y : Point M Z}
    (hx : DiffAt H x) (hy : DiffAt H y)
    (e : y.p = x.p) (he : ∀ᶠ s in 𝓝 x.p, H (y.atP s) = H (x.atP s)) :
    partialP H y = partialP H x :=
  (e ▸ hy.deriv_p : HasDerivAt _ _ x.p).unique (hx.deriv_p.congr_of_eventuallyEq he)

namespace Tube

theorem Invariant.derivative [High σ] (h : T.Invariant σ H) :
    T.Invariant σ (partialP H) := by
  filter_upwards [h, T.locally h, T.deck h, T.mapZ h] with x hx hl hd hs
  have hp : ∀ᶠ s in 𝓝 x.p, HAt P σ H (x.atP s) :=
    (x.dx_atP x.p).diff.continuousAt.eventually hl
  refine ⟨cd_dir hx.cd _, ?_, ?_, ?_⟩
  · exact fun n b => partialP_congr hx.diff (hd n b).diff rfl
      (hp.mono fun _ h => h.deck n b)
  · exact fun g hg => partialP_congr hx.diff (hs g).diff rfl
      (hp.mono fun _ h => h.sym g hg)
  · intro J hm
    exact dx_swap (hx.cd.of_le High.le)
      (dx_p (high_diff (cd_dir hx.cd (P.Jdir J x))) (hp.mono fun _ h => (h.conserved J hm).eq))

def Anti (T : Tube P) (H : Point M Z → ℝ) : Prop :=
  ∀ᶠ x in T.l, H (P.rev x) = -H x

theorem Anti.derivative [High σ] (ha : T.Anti H) (h : T.Invariant σ H) :
    T.Reversible σ (partialP H) where
  inv := h.derivative
  rev := by
    filter_upwards [h, T.rev h, T.locally ha] with x hx hk he
    have d := HasDerivAt.scomp (h := fun s => -s) x.p
      hk.diff.deriv_p (hasDerivAt_id' x.p).neg
    rw [neg_one_smul] at d
    exact neg_injective (d.unique (hx.diff.deriv_p.neg.congr_of_eventuallyEq
      ((x.dx_atP x.p).diff.continuousAt.eventually he)))

end Tube

/-! ### Real averaging identities -/

section
variable {u : ℝ → ℝ}

private theorem deriv_avg (hu : Continuous u) (s : ℝ) :
    HasDerivAt (fun r => avg (fun t => u (r+t))) (u (s+1) - u s) s := by
  have h := ((hu.integral_hasStrictDerivAt 0 (s+1)).hasDerivAt.comp
    (h := fun s => s+1) s ((hasDerivAt_id' s).add_const 1)).sub
      (hu.integral_hasStrictDerivAt 0 s).hasDerivAt
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq (.of_forall fun r => ?_)
  dsimp only
  rw [avg, intervalIntegral.integral_comp_add_left, add_zero]
  exact (intervalIntegral.integral_interval_sub_left (hu.intervalIntegrable ..)
    (hu.intervalIntegrable ..)).symm

private theorem avg_shift (hu : Continuous u) (hp : ∀ s, u (s+1) = u s) (r : ℝ) :
    avg (fun t => u (r+t)) = avg u :=
  (is_const_of_deriv_eq_zero (f := fun r => avg (fun t => u (r+t)))
    (fun s => (deriv_avg hu s).differentiableAt)
    (fun s => (deriv_avg hu s).deriv.trans (sub_eq_zero.mpr (hp s))) r 0).trans
      (avg_congr fun _ _ => congrArg u (zero_add _))

private theorem deriv_weighted (hu : Continuous u) (hp : ∀ s, u (s+1) = u s) :
    HasDerivAt (fun r => avg (fun t => (t - 1/2)*u (r+t))) (u 0 - avg u) 0 := by
  let v (s) := (s - 1/2)*u s
  have hv : Continuous v := (continuous_id'.sub continuous_const).mul hu
  have eq : v (0+1) - v 0 = u 0 := by unfold v; rw [hp]; ring
  have h := (deriv_avg hv 0).sub ((hasDerivAt_id' (0 : ℝ)).mul_const (avg u))
  rw [eq, one_mul] at h
  refine h.congr_of_eventuallyEq (.of_forall fun r => ?_)
  show avg _ = avg (fun t => v (r+t)) - r • avg u
  have hc : Continuous (fun t => r+t) := continuous_const.add continuous_id'
  rw [← avg_shift hu hp r, ← avg_smul, ← avg_sub (v := fun t => r • u (r+t))
    (hv.comp' hc).continuousOn ((hu.comp' hc).const_smul r).continuousOn]
  exact avg_congr (fun t _ => by dsimp only [v, smul_eq_mul]; ring)

end

/-! ### Mean and primitive -/

section

def Point.rot (x : Point M Z) (t : ℝ) := x.add (2*π*t) 0

def mean (H : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  avg (fun t => H (x.rot t))

def osc (H : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  H x - mean H x

/-- Periodic primitive of the oscillation with respect to phase in **turns**. -/
def prim (H : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  avg (fun t => (t - 1/2) * H (x.rot t))

namespace Point
variable (x : Point M Z)

omit [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem rot_zero : x.rot 0 = x := by rw [rot, mul_zero, add_zero]

private theorem rot_rot (s t : ℝ) : (x.rot s).rot t = x.rot (s+t) := by
  rw [rot, rot, add_add, rot, mul_add, zero_add]

private theorem rot_one : x.rot 1 = x.deck 1 0 := by rw [deck, Int.cast_one, rot]

end Point
end

private theorem cd_rot (t : ℝ) :
    ContDiffAt ℝ σ (fun p : Point M Z × ℝ => p.1.rot p.2) (x,t) :=
  Point.contDiffAt_add contDiffAt_fst (contDiffAt_const.mul contDiffAt_snd) contDiffAt_const

private theorem cd_rot_fixed (t : ℝ) :
    ContDiffAt ℝ σ (fun y => y.rot t) x :=
  Point.contDiffAt_add contDiffAt_id contDiffAt_const contDiffAt_const

private def Circle (P : Problem M Z) (σ : ℕ∞ω) (H : Point M Z → ℝ) (x : Point M Z) : Prop :=
  ∀ t, HAt P σ H (Point.rot x t)

namespace Circle

private theorem shift (h : Circle P σ H x) (t) :
    HAt P σ (fun y => H (y.rot t)) x :=
  (h t).comp (a := fun y => y.rot t) (cd_rot_fixed _)
    (fun _ _ => x.add_comm ..) (fun _ _ => rfl) (fun _ _ => x.dx_shift ..)

private theorem cd (h : Circle P σ H x) (t) :
    ContDiffAt ℝ σ (fun p : Point M Z × ℝ => H (p.1.rot p.2)) (x,t) :=
  (h t).cd.comp (f := fun p => p.1.rot p.2) (x,t) (cd_rot t)

private theorem weighted (h : Circle P σ H x) (t) :
    ContDiffAt ℝ σ (fun p : Point M Z × ℝ => (p.2 - 1/2) * H (p.1.rot p.2)) (x,t) :=
  (contDiffAt_snd.sub contDiffAt_const).mul (h.cd t)

private theorem mean_at [High σ] (h : Circle P σ H x) :
    HAt P σ (mean H) x :=
  HAt.integral (u := fun y t => H (y.rot t))
    (fun t _ => h.cd t) (fun t _ => h.shift t)

private theorem prim_at [High σ] (h : Circle P σ H x) :
    HAt P σ (prim H) x :=
  HAt.integral (u := fun y t => (t - 1/2)*H (y.rot t))
    (fun t _ => h.weighted t) (fun t _ => (HAt.const _).mul (h.shift t))

private theorem continuous (h : Circle P σ H x) : Continuous (fun t => H (x.rot t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.cd t).continuousAt.comp (f := fun s => (x,s))
      (continuousAt_const.prodMk_nhds continuousAt_id)

private theorem periodic (h : Circle P σ H x) (s) :
    H (x.rot (s+1)) = H (x.rot s) := by
  rw [← x.rot_rot, Point.rot_one]
  exact (h s).deck ..

private theorem mean_phase (h : Circle P σ H x) (a) :
    mean H (x.add a 0) = mean H x := by
  let s := a / (2*π)
  have e : x.rot s = x.add a 0 := by
    rw [Point.rot, mul_div_cancel₀ a Real.two_pi_pos.ne']
  rw [← e]
  exact (avg_congr (fun _ _ => congrArg H (x.rot_rot s _))).trans
    (avg_shift h.continuous h.periodic s)

private theorem deriv (h : Circle P σ H x) :
    HasDerivAt (fun s => prim H (x.rot s)) (osc H x) 0 := by
  have hd := deriv_weighted h.continuous h.periodic
  rw [x.rot_zero] at hd
  exact hd.congr_of_eventuallyEq (.of_forall fun s => avg_congr (fun t _ => by rw [x.rot_rot]))

private theorem flip (h : Circle P σ H x)
    (hr : ∀ t, H (P.rev (x.rot t)) = H (x.rot t)) (t) :
    H ((P.rev x).rot (1-t)) = H (x.rot t) := by
  have e : (P.rev x).rot (1-t) = P.rev (x.rot (t-1)) := by
    rw [Point.rot, Point.rot, P.rev_add, ← mul_neg, neg_zero, neg_sub]
  rw [e, hr, ← h.periodic (t-1), sub_add_cancel]

end Circle

omit [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem mean_eq (h : ∀ a, H (x.add a 0) = H x) : mean H x = H x :=
  (avg_congr (v := fun _ => H x) (fun _ _ => h _)).trans (avg_const _)

namespace Tube

def PhaseFree (T : Tube P) (H : Point M Z → ℝ) : Prop :=
  ∀ᶠ x in T.l, ∀ a, H (x.add a 0) = H x

private theorem Invariant.circle (h : T.Invariant σ H) :
    ∀ᶠ x in T.l, Circle P σ H x :=
  (T.add h).mono fun _ hx _ => hx _ _

theorem Invariant.mean_phase (h : T.Invariant σ H) : T.PhaseFree (mean H) :=
  h.circle.mono fun _ hx => hx.mean_phase

theorem Invariant.prim_inv [High σ] (h : T.Invariant σ H) : T.Invariant σ (prim H) :=
  h.circle.mono fun _ hx => hx.prim_at

theorem Invariant.deriv_prim (h : T.Invariant σ H) :
    ∀ᶠ x in T.l, HasDerivAt (fun s => prim H (x.rot s)) (osc H x) 0 :=
  h.circle.mono fun _ hx => hx.deriv

namespace Reversible

private theorem flip (h : T.Reversible σ H) :
    ∀ᶠ x in T.l, ∀ t, H ((P.rev x).rot (1-t)) = H (x.rot t) :=
  (h.inv.circle.and (T.add h.rev)).mono fun _ hx => hx.1.flip (fun _ => hx.2 _ _)

theorem mean_rev [High σ] (h : T.Reversible σ H) : T.Reversible σ (mean H) where
  inv := h.inv.circle.mono fun _ hx => hx.mean_at
  rev := h.flip.mono fun x hx =>
    (avg_flip (u := fun t => H ((P.rev x).rot t))).symm.trans (avg_congr fun t _ => hx t)

theorem osc_rev [High σ] (h : T.Reversible σ H) : T.Reversible σ (osc H) :=
  h.sub h.mean_rev

theorem prim_anti (h : T.Reversible σ H) : T.Anti (prim H) :=
  h.flip.mono fun x hx => by
    rw [prim, ← avg_flip, prim, ← avg_neg]
    exact avg_congr (fun t _ => by
      rw [hx, show 1-t-1/2 = -(t-1/2) by ring, neg_mul])

end Reversible

/-! ### Preservation of orders -/

variable {n : ℕ}

private theorem Order.rotated (h : T.Order n H) :
    ∀ᶠ x in T.l, P.D x = 0 → ∀ t,
      Vanish n (fun p : Point M Z × ℝ => H (p.1.rot p.2)) (x,t) :=
  (T.add h).mono fun _ hx hd t => (hx _ _ hd).comp_of_eq (cd_rot t) rfl

theorem Order.osc_order (h : T.Order n H) : T.Order n (osc H) :=
  h.sub (h.rotated.mono fun _ hx hd =>
    Vanish.integral' (u := fun (y : Point M Z) t => H (y.rot t)) (fun t _ => hx hd t))

private theorem weighted {x : Point M Z} {t : ℝ}
    (h : Vanish n (fun p : Point M Z × ℝ => H (p.1.rot p.2)) (x,t)) :
    Vanish n (fun p : Point M Z × ℝ => (p.2 - 1/2)*H (p.1.rot p.2)) (x,t) :=
  ((Vanish.order_zero (contDiffAt_snd.sub contDiffAt_const)).mul h).of_le
    (Nat.le_add_left _ _)

theorem Order.prim_order (h : T.Order n H) : T.Order n (prim H) :=
  h.rotated.mono fun _ hx hd =>
    Vanish.integral' (u := fun (y : Point M Z) t => (t-1/2)*H (y.rot t))
      (fun t _ => weighted (hx hd t))

theorem Order.osc_sub (d : T.Order n (fun x => H x - K x))
    (h : T.Invariant σ H) (k : T.Invariant σ K) :
    T.Order n (fun x => osc H x - osc K x) := by
  refine d.osc_order.congr ?_
  filter_upwards [h.circle, k.circle] with x hx kx
  have e : mean (fun y => H y - K y) x = mean H x - mean K x :=
    avg_sub hx.continuous.continuousOn kx.continuous.continuousOn
  rw [osc, e]
  exact sub_sub_sub_comm ..

theorem Order.prim_sub (d : T.Order n (fun x => H x - K x))
    (h : T.Invariant σ H) (k : T.Invariant σ K) :
    T.Order n (fun x => prim H x - prim K x) := by
  refine d.prim_order.congr ?_
  filter_upwards [h.circle, k.circle] with x hx kx
  have w : ContinuousOn (fun t => t-1/2) I :=
    continuousOn_id.sub continuousOn_const
  exact (avg_congr (fun _ _ => mul_sub ..)).trans
    (avg_sub (w.mul hx.continuous.continuousOn)
      (w.mul kx.continuous.continuousOn))

/-! ### Normal form conditions -/

/-- Averaged splitting of order n: difference from a slow reversible Hamiltonian
vanishes to order n along the seam. -/
structure Split (T : Tube P) (σ : ℕ∞ω) (n : ℕ) (R Q : Point M Z → ℝ) : Prop where
  full : T.Reversible σ R
  slow : T.Reversible σ Q
  phase : T.PhaseFree Q
  order : T.Order n (fun y => R y - Q y)

theorem Split.mono (h : T.Split σ n H K) {U : Tube P} (l : U.l ≤ T.l) :
    U.Split σ n H K :=
  ⟨h.full.mono l, h.slow.mono l, l h.phase, l h.order⟩

theorem Split.of_le (h : T.Split σ n H K) {τ} (l : τ ≤ σ) :
    T.Split τ n H K :=
  ⟨h.full.of_le l, h.slow.of_le l, h.phase, h.order⟩

theorem Reg.analyticPeriodic (h : T.Reg ω H) : AnalyticPeriodic P H where
  analytic := T.near_le (h.cd.mono fun _ hx => hx.analyticAt)
  periodic := T.near_le h.per

theorem Split.averaged (h : T.Split ω n H K) : Averaged P n H := by
  have g := h.full.inv.reg.sub h.slow.inv.reg
  refine ⟨K, _, h.slow.inv.reg.analyticPeriodic,
    (g.quotient le_top h.order).analyticPeriodic, T.near_le h.phase, ?_⟩
  filter_upwards [h.order.mul_quotient.filter_mono T.near_le] with x hx
  rw [← smul_eq_mul, hx, add_sub_cancel]

end Tube

/-- Initial splitting from regularity. -/
theorem Regular.split [FiniteDimensional ℝ Z] (h : Regular P H) :
    ∃ T : Tube P, 0 < T.r ∧ T.Split ω 1 H (mean H) := by
  have hi : ∀ᶠ x in P.near, HAt P ω H x := by
    filter_upwards [h.analytic, h.periodic, h.sym, h.conserved]
      with x hx hd hs hc
    have c : ContDiffAt ℝ ω H x := hx.contDiffAt
    refine ⟨c, hd, hs, fun J hm => ((high_diff c).dx _).congr ?_⟩
    exact neg_eq_zero.mp ((P.Jderiv_field J (high_diff c)).symm.trans (hc J hm))
  obtain ⟨T,hp,hT⟩ := Tube.of_near ((hi.and h.rev).and h.constant_phase)
  have g : T.Reversible ω H :=
    ⟨hT.mono fun _ hx => hx.1.1, hT.mono fun _ hx => hx.1.2⟩
  refine ⟨T, hp, g, g.mean_rev, g.inv.mean_phase, ?_⟩
  filter_upwards [hT, g.osc_rev.inv] with x hx ho he
  exact Vanish.order_one (ho.cd.of_le le_top)
    (sub_eq_zero.mpr (mean_eq (hx.2 he)).symm)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-! ## Borel extension -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vanishes at zero; smooth on punctured space; positively homogeneous. -/
structure HomSmooth (n : ℕ) (f : E → F) : Prop where
  zero : f 0 = 0
  cd : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ f x
  scale (r : ℝ) : 0 < r → ∀ x, f (r • x) = r^n • f x

namespace HomSmooth

open Asymptotics

variable [FiniteDimensional ℝ E] {n : ℕ} {f : E → F}

private theorem bound (h : HomSmooth (n+1) f) :
    f =O[𝓝 0] (fun x => ‖x‖^(n+1)) := by
  have hc : ContinuousOn f (Metric.sphere 0 1) := fun x hx =>
    (h.cd x (dist_pos.mp ((Metric.mem_sphere.mp hx).symm ▸ zero_lt_one))).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine isBigO_iff.2 ⟨C, Eventually.of_forall fun x => ?_⟩
  by_cases hz : x = 0
  · rw [hz, h.zero, norm_zero, norm_zero, zero_pow (Nat.succ_ne_zero n), norm_zero, mul_zero]
  have hp := norm_pos_iff.mpr hz
  have hb := hC (‖x‖⁻¹ • x) (by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hz)
  have he := h.scale ‖x‖ hp (‖x‖⁻¹ • x)
  rw [smul_inv_smul₀ hp.ne'] at he
  rw [he, norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

private theorem continuous (h : HomSmooth 1 f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · rw [hx, ContinuousAt, h.zero]
    exact h.bound.trans_tendsto (by simp only [zero_add, pow_one]; exact tendsto_norm_zero)
  · exact (h.cd x hx).continuousAt

private theorem deriv_zero (h : HomSmooth (n+2) f) : HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, h.zero, zero_apply, sub_zero]
  exact h.bound.trans_isLittleO (isLittleO_norm_right.mp
    ((isLittleO_pow_id (show 1 < n+2 from Nat.succ_lt_succ (Nat.succ_pos n))).comp_tendsto
      tendsto_norm_zero))

private theorem diff (h : HomSmooth (n+2) f) : Differentiable ℝ f := by
  intro x
  by_cases hx : x = 0
  · exact hx ▸ h.deriv_zero.differentiableAt
  exact (h.cd x hx).differentiableAt (by decide)

private theorem der (h : HomSmooth (n+2) f) : HomSmooth (n+1) (fderiv ℝ f) where
  zero := h.deriv_zero.fderiv
  cd x hx := (h.cd x hx).fderiv_right (by decide)
  scale r hr x := by
    have e := (h.diff (r • x)).hasFDerivAt.comp (f := fun y => r • y)
      x ((hasFDerivAt_id x).const_smul r)
    have eq : f ∘ (fun y => r • y) = (fun y => r^(n+2) • f y) :=
      funext (h.scale r hr)
    rw [eq] at e
    refine ContinuousLinearMap.ext fun v => ?_
    have he := DFunLike.congr_fun
      (e.unique ((h.diff x).hasFDerivAt.const_smul (r^(n+2)))) v
    change fderiv ℝ f (r • x) (r • v) = r^(n+2) • (fderiv ℝ f x v) at he
    rw [map_smul, pow_succ', mul_smul] at he
    exact smul_right_injective F hr.ne' he

theorem contDiff (h : HomSmooth (n+1) f) : ContDiff ℝ n f := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr h.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨h.diff, (fun e => (WithTop.coe_ne_top e).elim), ih h.der⟩

end HomSmooth

/-! ### Homogeneous cutoff -/

def bump : ContDiffBump (0 : ℝ) :=
  ⟨1/2, 1, one_half_pos, one_half_lt_one⟩

/-- One in the cone `|d| ≤ |r|/2` (except the origin), supported in the
cone `|d| ≤ |r|`. -/
def cut (r d : ℝ) : ℝ := if r = 0 then 0 else bump (d/r)

theorem cut_zero (d) : cut 0 d = 0 := ite_eq_left rfl

theorem cut_eq_one {r d} (hr : r ≠ 0) (hd : |d| ≤ |r|/2) : cut r d = 1 := by
  rw [cut, ite_eq_right hr]
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
    div_le_iff₀ (abs_pos.mpr hr)]
  exact hd.trans_eq (by change _ = 1/2 * _; rw [one_div, div_eq_inv_mul])

theorem cut_eq_zero {r d} (hd : |r| ≤ |d|) : cut r d = 0 := by
  by_cases hr : r = 0
  · rw [hr, cut_zero]
  rw [cut, ite_eq_right hr]
  apply bump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, le_div_iff₀ (abs_pos.mpr hr)]
  exact (one_mul _).trans_le hd

theorem cut_scale {a : ℝ} (ha : a ≠ 0) (r d) :
    cut (a * r) (a * d) = cut r d := by
  rw [cut, cut, mul_div_mul_left _ _ ha]
  exact if_congr (mul_eq_zero_iff_left ha) rfl rfl

theorem cut_eventually_zero {x : ℝ × ℝ} (hx : x ≠ 0) (h : x.1 = 0) :
    ∀ᶠ y in 𝓝 x, cut y.1 y.2 = 0 := by
  have hd : |x.1| < |x.2| :=
    (by rw [h, abs_zero]; exact abs_pos.mpr fun e => hx (Prod.ext h e))
  exact (continuousAt_fst.abs.eventually_lt continuousAt_snd.abs hd).mono fun _ hy =>
    cut_eq_zero hy.le

theorem cut_cd {x : ℝ × ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => cut y.1 y.2) x := by
  by_cases h : x.1 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (cut_eventually_zero hx h)
  exact (bump.contDiff.contDiffAt.comp x (contDiffAt_snd.div contDiffAt_fst h))
    |>.congr_of_eventuallyEq ((continuousAt_fst.eventually_ne h).mono fun _ hy => ite_eq_right hy)

/-- Weighted cutoff is jointly Cⁿ even at zero. -/
theorem cut_weight (n : ℕ) :
    ContDiff ℝ n (fun x : ℝ × ℝ => cut x.1 x.2 * x.2^(n+1)) := by
  apply HomSmooth.contDiff
  refine ⟨?_, fun _ hx => (cut_cd hx).mul (contDiffAt_snd.pow _), ?_⟩
  · rw [Prod.fst_zero, cut_zero, zero_mul]
  · intro r hr x
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      cut_scale hr.ne', mul_pow, smul_eq_mul, mul_left_comm]

/-! ### Summation on an open set -/

/-- Smooth summable series on an open set. -/
structure SmoothSum (U : Set E) (f : ℕ → E → F) : Prop where
  isOpen : IsOpen U
  cd : ∀ n, ∀ x ∈ U, ContDiffAt ℝ ∞ (f n) x
  bound (k : ℕ) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in atTop,
    ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ u n

namespace SmoothSum

variable {U : Set E} {f : ℕ → E → F}

theorem der (h : SmoothSum U f) : SmoothSum U (fun n => fderiv ℝ (f n)) where
  isOpen := h.isOpen
  cd n x hx := (h.cd n x hx).fderiv_right (by decide)
  bound k := by simp only [norm_iteratedFDeriv_fderiv]; exact h.bound _

theorem tail (h : SmoothSum U f) (a : ℕ) : SmoothSum U (fun n => f (n+a)) where
  isOpen := h.isOpen
  cd n := h.cd (n+a)
  bound k :=
    let ⟨_,hu,hb⟩ := h.bound k
    ⟨_, (summable_nat_add_iff a).mpr hu, (tendsto_add_atTop_nat a).eventually hb⟩

private theorem basic (h : SmoothSum U f) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in atTop, ∀ x ∈ U, ‖f n x‖ ≤ u n := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0

variable [CompleteSpace F] {x : E}

theorem summable (h : SmoothSum U f) (hx : x ∈ U) : Summable (fun n => f n x) :=
  let ⟨_,hu,hb⟩ := h.basic
  hu.of_norm_bounded_eventually_nat (hb.mono fun _ hn => hn x hx)

private theorem uniform (h : SmoothSum U f) :
    TendstoUniformlyOn (fun s y => ∑ n ∈ s, f n y) (fun y => ∑' n, f n y) atTop U :=
  let ⟨_,hu,hb⟩ := h.basic
  tendstoUniformlyOn_tsum_of_cofinite_eventually hu (by rwa [Nat.cofinite_eq_atTop])

theorem deriv (h : SmoothSum U f) (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' n, f n y) (∑' n, fderiv ℝ (f n) x) x :=
  hasFDerivAt_of_tendstoUniformlyOn h.isOpen h.der.uniform
    (fun _ y hy => HasFDerivAt.fun_sum fun i _ =>
      ((h.cd i y hy).differentiableAt (by decide)).hasFDerivAt)
    (fun _ hy => (h.summable hy).hasSum) hx

private theorem sum_cd (h : SmoothSum U f) (k : ℕ) :
    ContDiffOn ℝ k (fun y => ∑' n, f n y) U := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hy => (h.deriv hy).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen h.isOpen]
    exact ⟨fun _ hy => (h.deriv hy).differentiableAt.differentiableWithinAt,
      fun e => (WithTop.coe_ne_top e).elim,
      (ih h.der).congr (fun _ hy => (h.deriv hy).fderiv)⟩

theorem contDiffAt (h : SmoothSum U f) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y => ∑' n, f n y) x :=
  (contDiffOn_infty.mpr h.sum_cd).contDiffAt (h.isOpen.mem_nhds hx)

theorem fderiv_apply (h : SmoothSum U f) (hx : x ∈ U) (v : E) :
    fderiv ℝ (fun y => ∑' n, f n y) x v = ∑' n, fderiv ℝ (f n) x v := by
  rw [(h.deriv hx).fderiv]
  exact (ContinuousLinearMap.apply ℝ F v).map_tsum (h.der.summable hx)

theorem vanish (h : SmoothSum U f) (hx : x ∈ U) {k}
    (hv : ∀ n, Vanish k (f n) x) :
    Vanish k (fun y => ∑' n, f n y) x := by
  induction k generalizing F with
  | zero => exact .order_zero (h.contDiffAt hx)
  | succ k ih =>
    refine .succ (h.contDiffAt hx) ?_ ((ih h.der fun n => (hv n).der).congr ?_)
    · exact (tsum_congr fun n => (hv n).eq_succ).trans tsum_zero
    · filter_upwards [h.isOpen.mem_nhds hx] with y hy
      exact (h.deriv hy).fderiv.symm

end SmoothSum

/-! ### Making terms small -/

def SmallJet (n : ℕ) (ε : ℝ) (f : E → F) (x : E) : Prop :=
  ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ ε

private theorem norm_cont {p : ℝ × E} {f : ℝ → E → F} {k : ℕ}
    (h : ContDiffAt ℝ k (Function.uncurry f) p) :
    ContinuousAt (fun q => ‖iteratedFDeriv ℝ k (f q.1) q.2‖) p := by
  induction k generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact h.continuousAt.norm
  | succ k ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    refine ih (f := fun r => fderiv ℝ (f r)) ?_
    exact ContDiffAt.fderiv (f := fun q : ℝ × E => f q.1)
      (h.comp (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) (p,p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by rw [Nat.cast_succ])

theorem eventually_smallJet {x : E} {f : ℝ → E → F} {n : ℕ} {ε : ℝ}
    (h : ContDiffAt ℝ n (Function.uncurry f) (0,x))
    (h0 : f 0 = 0) (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 0 ×ˢ 𝓝 x, SmallJet n ε (f q.1) q.2 := by
  rw [← nhds_prod_eq]
  unfold SmallJet
  refine (eventually_all_finite (finite_Iic n)).2 fun k hk =>
    (norm_cont (h.of_le (Nat.cast_le.mpr hk))).eventually (ge_mem_nhds ?_)
  show ‖iteratedFDeriv ℝ k (f 0) x‖ < ε
  rwa [h0, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]

theorem SmallJet.of_translate {n ε} {f : E → F} {x a : E}
    (h : SmallJet n ε f x) (ha : ∀ᶠ y in 𝓝 x, f (y+a) = f y) :
    SmallJet n ε f (x+a) := by
  have e : (fun y => f (y+a)) =ᶠ[𝓝 x] f := ha
  intro k hk
  rw [← iteratedFDeriv_comp_add_right, (e.iteratedFDeriv ℝ k).self_of_nhds]
  exact h k hk

theorem SmallJet.of_zero {n ε} {f : E → F} {x : E} (hε : 0 < ε)
    (hz : f =ᶠ[𝓝 x] 0) : SmallJet n ε f x := by
  intro k _
  rw [(hz.iteratedFDeriv ℝ k).self_of_nhds,
    iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  exact hε.le

/-! ### Borel lemma -/

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}

namespace Tube
variable {f : Point M Z → ℝ} {n : ℕ} {ε : ℝ}

private def term (P : Problem M Z) (f : Point M Z → ℝ) (r : ℝ) (x : Point M Z) : ℝ :=
  cut r (P.D x) * f x

private theorem term_zero : term P f 0 = 0 := by
  funext x
  rw [term, cut_zero, zero_mul]; rfl

private theorem term_eq {r} (hr : 0 < r) : term P f r =ᶠ[T.l] f := by
  filter_upwards [T.smallD (half_pos (abs_pos.mpr hr.ne'))] with x hx
  rw [term, cut_eq_one hr.ne' hx.le, one_mul]

private theorem joint (hf : T.Reg ∞ f) (ho : T.Order (n+1) f)
    {x} (hx : x ∈ T.core) :
    ContDiffAt ℝ n (Function.uncurry (term P f)) (0,x) := by
  let g := P.quotient (n+1) f
  have hg : ContDiffAt ℝ n g x :=
    (T.on_core (hf.quotient le_rfl ho).cd hx).of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ContDiffAt ℝ n P.D x := (T.on_core T.nice hx).cd_D
  have hw := (cut_weight n).contDiffAt.comp
    ((0:ℝ),x) (contDiffAt_fst.prodMk (hd.comp ((0:ℝ),x) contDiffAt_snd))
  refine (hw.mul (hg.comp ((0:ℝ),x) contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (T.nhds_le hx ho.mul_quotient)]
    with q hq
  show cut _ _ * f q.2 = cut _ _ * _ * _
  rw [← hq, smul_eq_mul, mul_assoc]
  rfl

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

private theorem tiny (hf : T.Reg ∞ f) (ho : T.Order (n+1) f) (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 0 ×ˢ T.l, SmallJet n ε (term P f q.1) q.2 := by
  refine T.uniform_prod fun x hx => ?_
  filter_upwards [eventually_smallJet (joint hf ho hx) term_zero hε,
    tendsto_snd.eventually (T.nhds_le hx (T.locally hf.per))]
    with q hq hp k b
  rw [Point.deck_eq]
  refine hq.of_translate (hp.mono fun y hy => ?_)
  rw [← Point.deck_eq, term, term, hy]
  rfl

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
private theorem hat_cut {r} (hr : 0 < r) {x} (hx : P.Nice x) :
    HAt P ∞ (fun y => cut r (P.D y)) x :=
  HAt.independent
    ((cut_cd (x := (r, P.D x)) (fun e => hr.ne' (congrArg Prod.fst e))).comp
      (f := fun y => (r, P.D y)) x (contDiffAt_const.prodMk hx.cd_D))
    (fun _ => rfl) (fun _ _ => rfl)

private theorem choose_term (hf : T.Reversible ∞ f) (ho : T.Order (n+1) f)
    (hε : 0 < ε) :
    ∃ g, g =ᶠ[T.l] f ∧ ∀ x, P.radius x < T.r →
      HAt P ∞ g x ∧ g (P.rev x) = g x ∧ SmallJet n ε g x := by
  obtain ⟨V,hV,U,hU,h⟩ := mem_prod_iff.mp (tiny hf.inv.reg ho hε)
  obtain ⟨⟨s,d⟩,⟨hs,hd⟩,hsmall⟩ := T.basis.eventually_iff.mp
    (((show ∀ᶠ x in T.l, x ∈ U from hU).and hf.inv).and hf.rev)
  obtain ⟨r, hr, hr', hrV⟩ :=
    ((frequently_gt_nhds (0:ℝ)).and_eventually
      ((gt_mem_nhds hd).and (show ∀ᶠ r in 𝓝 0, r ∈ V from hV))).exists
  refine ⟨term P f r, term_eq hr, fun x hx => ?_⟩
  have nice := T.nice_of_le hx.le
  by_cases he : |P.D x| < d
  · obtain ⟨⟨hxU,hf⟩,hrev⟩ := hsmall ⟨hx.trans hs, he⟩
    exact ⟨(hat_cut hr nice).mul hf,
      by rw [term, term, P.D_rev, hrev], @h (r,x) ⟨hrV,hxU⟩⟩
  · have hb : |r| < |P.D x| :=
      (abs_of_pos hr).trans_lt (hr'.trans_le (not_lt.mp he))
    have hz (y) (hy : |r| < |P.D y|) : term P f r y = 0 := by
      rw [term, cut_eq_zero hy.le, zero_mul]
    have heq (y) (hy : P.D y = P.D x) : term P f r y = term P f r x :=
      (hz y (by rwa [hy])).trans (hz x hb).symm
    have hl : term P f r =ᶠ[𝓝 x] 0 :=
      (nice.continuous_D.abs.eventually (lt_mem_nhds hb)).mono hz
    exact ⟨HAt.independent (contDiffAt_const.congr_of_eventuallyEq hl)
        (fun _ => heq _ rfl) (fun _ _ => heq _ rfl),
      heq _ (P.D_rev _), .of_zero hε hl⟩

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
private theorem hat_tsum {g : ℕ → Point M Z → ℝ} {x : Point M Z} {s}
    (hs : SmoothSum s g) (hx : x ∈ s) (h : ∀ n, HAt P ∞ (g n) x) :
    HAt P ∞ (fun y => ∑' n, g n y) x where
  cd := hs.contDiffAt hx
  deck k b := tsum_congr fun n => (h n).deck k b
  sym a ha := tsum_congr fun n => (h n).sym a ha
  conserved J hm := ((high_diff (hs.contDiffAt hx)).dx _).congr
    ((hs.fderiv_apply hx _).trans
      ((tsum_congr fun n => ((h n).conserved J hm).eq).trans tsum_zero))

/-- Borel lemma along the seam. A formal limit of reversible Hamiltonians
is realized by a smooth, reversible Hamiltonian, on a smaller tube.
Cutoffs are chosen to depend only on D, so commute with all angular integrals. -/
theorem borel {U : Tube P} (hu : U.r < T.r)
    {B : ℕ → Point M Z → ℝ} {m : ℕ} (hm : 0 < m)
    (hr : ∀ n, T.Reversible ∞ (B n))
    (hd : ∀ n, T.Order (m+n) (fun x => B (n+1) x - B n x)) :
    ∃ b, U.Reversible ∞ b ∧ ∀ n, U.Order (m+n) (fun x => b x - B n x) := by
  -- Cut the successive differences off without changing their germs.
  have hle (n : ℕ) : n+1 ≤ m+n := by rw [Nat.add_comm]; exact Nat.add_le_add_right hm n
  choose g eq h using fun n =>
    choose_term ((hr _).sub (hr _)) ((hd n).of_le (hle n))
      (pow_pos one_half_pos n)
  let S := {x | P.radius x < T.r}
  have hs : SmoothSum S g :=
    ⟨isOpen_lt P.continuous_radius continuous_const,
      fun n x hx => (h n x hx).1.cd,
      fun k => ⟨_, summable_geometric_two, (eventually_ge_atTop k).mono
        fun n hn x hx => (h n x hx).2.2 k hn⟩⟩
  let tail (n : ℕ) (x) := ∑' i, g (i+n) x
  have rev : U.Reversible ∞ (tail 0) :=
    ⟨(U.radius hu).mono fun x hx => hat_tsum hs hx (fun n => (h n x hx).1),
      (U.radius hu).mono fun x hx => tsum_congr fun n => (h n x hx).2.1⟩
  let b := fun x => B 0 x + tail 0 x
  refine ⟨b, ((hr 0).mono (mono hu.le)).add rev, fun n => ?_⟩
  -- In germs, undo any finite number of cutoffs.
  have ht : tail n =ᶠ[U.l] fun x => b x - B n x := by
    induction n with
    | zero => exact .of_forall fun _ => (add_sub_cancel_left ..).symm
    | succ n ih =>
      filter_upwards [ih, mono hu.le (eq n), U.radius hu] with x he he' hx
      have e : tail n x = g n x + tail (n+1) x := by
        refine ((hs.tail n).summable hx).tsum_eq_zero_add.trans (congrArg₂ _ ?_ ?_)
        · rw [Nat.zero_add]
        · exact tsum_congr fun i => by rw [Nat.add_right_comm, Nat.add_assoc]
      rw [he, he'] at e
      exact add_left_cancel (e.symm.trans (by
        rw [add_comm, sub_add_sub_cancel]))
  -- On the smaller tube, seam points are in the original core, hence have
  -- the required jets for *every* summand.
  refine Order.congr ?_ ht
  filter_upwards [U.radius hu] with x hx he
  refine (hs.tail n).vanish hx fun i =>
    (((hd (i+n)).congr (eq _).symm).core ⟨hx.le,he⟩).of_le
      (Nat.add_le_add_left (Nat.le_add_left ..) m)

end Tube
end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
