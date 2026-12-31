module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Memory.Normal
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Sharp
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.InverseSquareRoots

/-!
# A substitution criterion for shades

In passing from formulas for kernel and stress atoms to shade claims,
we wish to substitute the memory outputs (mark sums etc.), which vary
on the shade index `I`. Instead of a Taylor expansion through the
formulas simultaneously, we give a scalar criterion for a *moving*
input; the criterion composes and is stable under pairing.

The one angle of unrestricted size in outer formulas is left separate; again there is
just a univariate criterion (`Strums`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField Asymptotic.Wind MovingDomain Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Shade

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀] {sh : Shade I}

/-- Variable admitting free substitution. -/
structure Core (sh : Shade I) (u : I → 𝓡) : Prop where
  fit : sh.fit u 0
  small : ∃ q < 1, ∀ i, ‖u i‖ ≤ q

theorem Core.norm {u} (hu : sh.Core u) (i) : ‖u i‖ < 1 :=
  let ⟨_, lt, h⟩ := hu.small
  (h i).trans_lt lt

theorem Core.mul {u v} (hu : sh.Core u) (hv : sh.Core v) : sh.Core (fun i => u i * v i) := by
  obtain ⟨q, hq, h⟩ := hu.small
  refine ⟨sh.mul0 hu.fit hv.fit, q, hq, fun i => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hv.norm i).le).trans (h i)

theorem Core.apply {u} (hu : sh.Core u) {f : I → 𝓡 → 𝓡} {w A}
    (disc : ∀ i, BDisc (f i) A)
    (spec : ∀ z, ‖z‖ < 1 → sh.fit (fun i => f i z) w) :
    sh.fit (fun i => f i (u i)) w := by
  obtain ⟨q, hq, h⟩ := hu.small
  exact sh.substitute disc (fun n =>
    sh.mul_le (sh.pow0 hu.fit n) (sh.fit_dcoeff disc spec n) (by simp)) hq h

end Shade

namespace Memory

section
variable {I X Y : Type} {R : Filter (I → I)}

/-- Unaffected by transformations eventually in `R` (e.g., all sufficiently late flips).
For `R` top this means constant. -/
def Calm (R : Filter (I → I)) (x : I → X) : Prop :=
  ∀ᶠ g in R, ∀ i, x (g i) = x i

theorem Calm.const (x : X) : Calm R (fun _ => x) :=
  Eventually.of_forall fun _ _ => rfl

theorem Calm.map {x : I → X} (h : Calm R x) (f : X → Y) : Calm R (fun i => f (x i)) :=
  Eventually.mono h fun _ he i => congrArg f (he i)

theorem Calm.pair {x : I → X} {y : I → Y}
    (hx : Calm R x) (hy : Calm R y) : Calm R (fun i => (x i, y i)) :=
  Eventually.mono (Eventually.and hx hy) fun _ h i => Prod.ext (h.1 i) (h.2 i)

theorem Calm.eq {x : I → X} (h : Calm ⊤ x) (i j : I) : x i = x j :=
  (eventually_top.mp h (fun _ => i)) j

end

variable [Scale]
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
section
variable {A : ℝ}
variable {X Y : Type}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Ball maps, tested on analytic curves. -/
def Plays (f : X → Y) (A : ℝ) : Prop :=
  ∀ ⦃x : 𝓡 → X⦄, BDisc x 1 → BDisc (fun z => f (x z)) A

theorem Plays.norm {f : X → Y} (hf : Plays f A) {x} (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ A :=
  (hf (BDisc.const' hx)).norm_zero_le

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- Test for admitting substitution: if a parametrized observable fits
for every calm NI unit-bounded choice of input, it still fits with input x.
Crucially stable under pairing: the observable can itself include other
moving inputs. -/
structure Moves (sh : Shade I) (R : Filter (I → I)) (x : I → X) : Prop where
  ni : NearlyInternal x
  norm (i) : ‖x i‖ ≤ 1
  test {A : ℝ} (f : I → X → 𝓡) (hn : NearlyInternal (Function.uncurry f)) (hd : ∀ i, Plays (f i) A)
    (h : ∀ c, NearlyInternal c → (∀ i, ‖c i‖ ≤ 1) → Calm R c → sh.fit (fun i => f i (c i)) 0) :
    sh.fit (fun i => f i (x i)) 0

variable {sh : Shade I} {R : Filter (I → I)}

theorem Calm.moves {x : I → X} (hc : Calm R x) (hn : NearlyInternal x) (h : ∀ i, ‖x i‖ ≤ 1) :
    Moves sh R x :=
  ⟨hn, h, fun _ _ _ test => test x hn h hc⟩

theorem Moves.const (x : X) (hx : ‖x‖ ≤ 1) : Moves sh R (fun _ => x) :=
  (Calm.const x).moves (by fun_prop) fun _ => hx

theorem Moves.congr {x x' : I → X} (h : Moves sh R x) (he : ∀ i, x i = x' i) :
    Moves sh R x' :=
  (funext he : x = x') ▸ h

theorem Moves.map {x : I → X} (h : Moves sh R x)
    (f : X → Y) (fn : NearlyInternal f) (fd : Plays f 1) :
    Moves sh R (fun i => f (x i)) where
  ni := fn.after h.ni
  norm i := fd.norm (h.norm i)
  test g gn gd gt := h.test (fun i a => g i (f a))
    (gn.after (show NearlyInternal (fun p : I × X => (p.1, f p.2)) by fun_prop))
    (fun i _ hx => gd i (fd hx))
    (fun c cn cb cc => gt _ (fn.after cn) (fun i => fd.norm (cb i)) (cc.map f))

theorem Moves.pair {x : I → X} {y : I → Y} (hx : Moves sh R x) (hy : Moves sh R y) :
    Moves sh R (fun i => (x i, y i)) where
  ni := hx.ni.prod hy.ni
  norm i := max_le (hx.norm i) (hy.norm i)
  test f fn fd ft := by
    have yn := hy.ni
    refine hx.test (fun i a => f i (a, y i))
      (fn.after (show NearlyInternal (fun p : I × X => (p.1, p.2, y p.1)) by fun_prop))
      (fun i _ hd => fd i (hd.prod (BDisc.const' (hy.norm i)))) ?_
    intro c cn cb cc
    refine hy.test (fun i b => f i (c i, b))
      (fn.after (show NearlyInternal (fun p : I × Y => (p.1, c p.1, p.2)) by fun_prop))
      (fun i _ hd => fd i ((BDisc.const' (cb i)).prod hd)) ?_
    intro d dn db dc
    exact ft _ (cn.prod dn) (fun i => max_le (cb i) (db i)) (cc.pair dc)

/-- Criterion for the residual, unrestricted-size input `z` (terminal angle).
We want observables, periodic in this last input, to fit on tuple
`(x i, z i)` where x moves. This reduces to a univariate periodic
observable on `z i` with x replaced by calm data; see `Moves.strum`. -/
structure Strums (sh : Shade I) (R : Filter (I → I)) (z : I → 𝓡) : Prop where
  ni : NearlyInternal z
  test {A : ℝ} (g : I → 𝓡 → 𝓡) (gn : NearlyInternal (Function.uncurry g))
    (gd : ∀ i x, Varies x 1 → BDisc (fun t => g i (x t)) A)
    (gp : ∀ i, Function.Periodic (g i) 1) (gc : Calm R g) :
    sh.fit (fun i => g i (z i)) 0

theorem Moves.strum {x : I → X} (hx : Moves sh R x) {z} (hz : Strums sh R z)
    (g : X → 𝓡 → 𝓡) (gn : NearlyInternal (Function.uncurry g))
    (gd : ∀ x z, BDisc x 1 → Varies z 1 → BDisc (fun t => g (x t) (z t)) A)
    (gp : ∀ a, Function.Periodic (g a) 1) :
    sh.fit (fun i => g (x i) (z i)) 0 := by
  have zn := hz.ni
  refine hx.test (fun i a => g a (z i))
    (gn.after (show NearlyInternal (fun p : I × X => (p.2, z p.1)) by fun_prop))
    (fun i _ hd => gd _ _ hd (Varies.const _ zero_le_one)) ?_
  intro c cn cb cc
  exact hz.test (fun i => g (c i))
    (gn.after (show NearlyInternal (fun p : I × 𝓡 => (c p.1, p.2)) by fun_prop))
    (fun i _ => gd _ _ (BDisc.const' (cb i))) (fun i => gp _) (cc.map g)

theorem Strums.const (z : 𝓡)
    (test : ∀ x, NearlyInternal x → Calm R x → sh.fit x 0) :
    Strums sh R (fun _ => z) where
  ni := by fun_prop
  test _ gn _ _ gc := test _
    (gn.after (show NearlyInternal (fun i : I => (i, z)) by fun_prop))
    (gc.map (fun f => f z))

theorem Moves.smul
    {u : I → 𝓡} (hu : Moves sh R u) {x : I → AsymptoticVector2} (hx : Moves sh R x) :
    Moves sh R (fun i => u i • x i) :=
  (hu.pair hx).map (fun p => p.1 • p.2) (by fun_prop) fun _ h => disc_smul h.fst h.snd

theorem Moves.mul {x y : I → 𝓡} (hx : Moves sh R x) (hy : Moves sh R y) :
    Moves sh R (fun i => x i * y i) :=
  (hx.pair hy).map (fun p => p.1 * p.2) (by fun_prop) fun _ h => disc_mul h.fst h.snd

theorem Moves.add {x y : I → AsymptoticVector2} (hx : Moves sh R x) (hy : Moves sh R y) :
    Moves sh R (fun i => x i + y i) :=
  (hx.pair hy).map (fun p => p.1 + p.2) (by fun_prop) fun _ h => h.fst.add_same h.snd

theorem Moves.vec {x : I → AsymptoticVector2} (h : ∀ k, Moves sh R (fun i => x i k)) :
    Moves sh R x := by
  refine (((h 0).pair (h 1)).map (fun p => ![p.1, p.2]) ?_ ?_).congr ?_
  · refine NearlyInternalOn.pi fun k => ?_
    fin_cases k
    · exact NearlyInternalOn.id.fst
    · exact NearlyInternalOn.id.snd
  · intro _ hd
    refine BDisc.pi zero_le_one fun k => ?_
    fin_cases k
    · exact hd.fst
    · exact hd.snd
  · intro i
    ext k
    fin_cases k <;> rfl

/-- The open-disc criterion: it suffices that a scalar input is a fitted
perturbation of a calm input by a uniformly tiny amount. -/
theorem Moves.perturb {c u : I → 𝓡} (cn : NearlyInternal c) (cb : ∀ i, ‖c i‖ ≤ 1)
    (cc : Calm R c) (un : NearlyInternal u) (hu : sh.Core u) :
    Moves sh R (fun i => c i + u i) where
  ni := cn.add un
  norm i := (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (cb i) (hu.norm i).le)
  test f fn fd ft := by
    have d (i) : BDisc (fun z => f i (c i + z)) _ :=
      fd i ((BDisc.const' (cb i)).add_same BDisc.id)
    have g (z : 𝓡) (hz : ‖z‖ < 1) : sh.fit (fun i => f i (c i + z)) 0 :=
      ft _ (by fun_prop)
        (fun i => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (cb i) hz.le))
        (cc.map (· + z))
    exact hu.apply d g

theorem Moves.tiny {u : I → 𝓡} (un : NearlyInternal u) (hu : sh.Core u) : Moves sh R u :=
  (perturb (by fun_prop) (by simp) (Calm.const 0) un hu).congr fun _ => zero_add _

end

/-! ## Packed outer formulas -/

theorem rad_ni {S : Set I} {F : I → AsymptoticMatrix3} {w : I → AsymptoticVector3} {d : I → 𝓡}
    (hf : NearlyInternalOn F S) (hw : NearlyInternalOn w S) (hd : NearlyInternalOn d S)
    (det : ∀ i ∈ S, (F i).det = 1) (ne : ∀ i ∈ S, (w i, d i) ≠ 0) :
    NearlyInternalOn (fun i => Plummer.rad (d i) (F i *ᵥ w i)) S := by
  change NearlyInternalOn ((Function.uncurry Plummer.rad) ∘ (fun i => (d i, F i *ᵥ w i))) S
  refine Plummer.regularOn_pair.ni.comp (hd.prod (hf.mulVec hw)) fun i hi => ?_
  change F i *ᵥ w i ≠ 0 ∨ d i ≠ 0
  by_cases h : d i = 0
  · left
    exact fun e => ne i hi (Prod.ext
      (mulVec_injective_det_one (det i hi) (e.trans (Matrix.mulVec_zero _).symm)) h)
  exact Or.inr h

variable {sh : Shade I}

/-- Input criterion for a frame family. In particular we need
movement for both echoes (mark and slope). -/
structure Ride (M : Memory) (sh : Shade I) (R : Filter (I → I))
    (μ : I → Mask) (v : I → Visit) : Prop where
  time : ∃ t, ∀ i, (v i).time = t
  wid : Moves sh R (fun i => M.s.wid (v i).depth)
  song (T) : Moves sh R (fun i => M.song T (μ i) (v i).depth (v i).angle (fun _ => 0) 0 0)
  endpt : Strums sh R (fun i => (v i).angle (v i).depth)

variable {M : Memory} {R : Filter (I → I)} {μ : I → Mask} {v : I → Visit}

namespace Ride

variable (ride : M.Ride sh R μ v) (hM : M.Good)
include ride hM

private theorem marks (y) : Moves sh R (fun i => M.mark (μ i) (v i) y) := by
  have small : ‖M.P.sat y‖ ≤ 1 :=
    (disc_unit hM.profile.sat_disc (.const y zero_le_one)).norm_zero_le
  simp_rw [mark_song]
  exact (ride.wid.smul (.const _ small)).add (ride.song _)

private theorem observe (room y) {C : ℝ} {g : AsymptoticMatrix3 → 𝓡}
    (gn : NearlyInternalOn g {A | A.det = 1})
    (gp : ∀ F : 𝓡 → AsymptoticMatrix3, BDisc F 1 →
      (∀ z, (F z).det = 1) → BDisc (fun z => g (F z)) C) :
    sh.fit (fun i => g (M.frame (μ i) (v i) room y)) 0 := by
  obtain ⟨t, ht⟩ := ride.time
  simp_rw [frame, ht]
  have slopes : Moves sh R (fun i => M.slope (μ i) (v i)) := by
    simp_rw [slope_song]
    exact ride.song _
  refine ((ride.marks hM y).pair slopes).strum ride.endpt
    (fun p z => g (M.axes room t p.1 p.2 z)) ?_ (A := C) ?_ ?_
  · exact gn.comp
      (axes_ni hM room (.const _) NearlyInternalOn.id.fst.fst
        NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd)
      (fun _ _ => axes_det hM ..)
  · exact fun _ _ hx hz => gp _ (axes_disc hM room (.const _ hM.backdrop.pos.le)
      (.of_disc hx.fst) hx.snd hz) (fun _ => axes_det hM ..)
  · intro p z
    dsimp only
    rw [axes_periodic hM _ _ _ _ cInt.one_mem]

theorem tags : M.Tags sh μ v where
  frame room y k l :=
    ride.observe hM room y (NearlyInternalOn.id.entry k l) (fun _ h _ => h.entry k l)
  den room y w d := by
    by_cases e : (w, d) = 0
    · simp_rw [show w = 0 from congrArg Prod.fst e, Matrix.mulVec_zero]
      exact sh.const _
    have pos : 0 < max ‖w‖ ‖d‖ := norm_pos_iff.mpr e
    exact ride.observe hM room y
      (rad_ni .id (.const _) (.const _) (fun _ h => h) (fun _ _ => e))
      fun F hf det => rad_disc pos (hf.disc.mulVec (.const _))
        fun z hz => by rw [iso (det z) (hf.norm_le hz)]
  pos room y k := by
    obtain ⟨t, ht⟩ := ride.time
    simp_rw [position, ht]
    refine (ride.marks hM y).strum ride.endpt (fun m z => M.b.ψ room t (mk3 m z) k)
      (((b_arc hM room).ni.after ((NearlyInternalOn.const _).prod
        (NearlyInternalOn.mk3 NearlyInternalOn.id.fst NearlyInternalOn.id.snd))).apply k)
      (fun _ _ hx hz => ((b_arc hM room).plot (.const _ hM.backdrop.pos.le)
        (varies_mk3 (.of_disc hx) hz)).apply k)
      ?_
    intro m z
    dsimp only
    rw [mk3_add_height]
    exact congrFun (hM.backdrop.periodic _ _ 1 cInt.one_mem _) _

theorem kernel_fit (bro obs src) {j : I → Lens} {r d}
    (r_eq : ∀ i, (j i).r = r) (d_eq : ∀ i, (j i).d = d)
    (hr : ‖r‖ ≤ 1) (hd : ‖d‖ = 1)
    {φ : I → Lyre} {τ : 𝓡} (hτ : ‖τ‖ ≤ 1)
    (wid : Moves sh R (fun i => M.s.wid (j i).b))
    (sub : Moves sh R (fun i => M.s.wid ((v i).depth - (j i).b)))
    (diff : Moves sh R (fun i => M.song .diff (μ i) (j i).b (v i).angle (φ i) 0 0))
    (step : Moves sh R (fun i => (j i).rho M.s (v i).depth) →
      Moves sh R (fun i =>
        M.song .step (μ i) (v i).depth (v i).angle (φ i) ((j i).rho M.s (v i).depth) τ))
    (y h k l) :
    sh.fit (fun i => M.kernel (μ i) (v i) bro obs src (j i) (φ i) y h τ k l) 0 := by
  by_cases hh : ‖h‖ ≤ 1
  swap
  · simp_rw [kernel_out hM _ _ _ _ _ _ _ _ hh]
    exact sh.const _
  obtain ⟨t, ht⟩ := ride.time
  have hρ : Moves sh R (fun i => (j i).rho M.s (v i).depth) := by
    simp_rw [Lens.rho, r_eq, d_eq]
    exact (Moves.const _ (by rwa [norm_mul, norm_inv, hd, inv_one, mul_one])).mul sub
  have hΔ : Moves sh R (fun i => M.delta (μ i) (v i) (j i) (φ i) h τ) := by
    simp_rw [delta_song, d_eq]
    exact ((Moves.const _ hd.le).smul ((wid.smul (.const _ hh)).add diff)).add (step hρ)
  simp_rw [kernel_eq, r_eq, d_eq, ht]
  refine ((ride.marks hM y).pair (hΔ.pair hρ)).strum ride.endpt
    (fun p z => M.outer bro obs src r d t y h τ p.1 p.2.1 p.2.2 z k l)
    ((outer_ni hM bro obs src (.const _) (.const _) (.const _) (.const _) (.const _) (.const _)
      NearlyInternalOn.id.fst.fst NearlyInternalOn.id.fst.snd.fst
        NearlyInternalOn.id.fst.snd.snd NearlyInternalOn.id.snd).entry _ _)
    (fun _ _ hx hz => (outer_disc hM bro obs src hr hd.le (.const _ hM.backdrop.pos.le)
      (.const _ zero_le_one) (.const _ zero_le_one) (.const' hτ)
      hx.fst hx.snd.fst hx.snd.snd hz).entry _ _)
    ?_
  intro p z
  dsimp only
  rw [outer_periodic hM _ _ _ _ _ _ _ _ _ _ _ _ cInt.one_mem]

end Ride

/-- Varying angles and masks at fixed time and depth. -/
structure Lineup (M : Memory) (sh : Shade I) (R : Filter (I → I)) (μ : I → Mask)
    (v : I → Visit) (a : Hyper ℕ) : Prop where
  time : ∃ t, ∀ i, (v i).time = t
  depth (i) : (v i).depth = a
  fit : M.s.fits a
  song (T) {k} (fk : M.s.fits k) {φ : Lyre} (hp : NearlyInternal φ)
    {ρ τ} (hr : ‖ρ‖ ≤ 1) (ht : ‖τ‖ ≤ 1) :
    Moves sh R (fun i => M.song T (μ i) k (v i).angle φ ρ τ)
  endpt : Strums sh R (fun i => (v i).angle a)

theorem span_le (hM : M.Good) {bro τ} (h : |τ| ≤ M.P.span bro) : ‖τ‖ ≤ 1 :=
  (norm_le_of_abs_le h).trans (hM.profile.norm_span bro).le

namespace Lineup
variable {a : Hyper ℕ} (hq : M.Lineup sh R μ v a) (hM : M.Good)
include hq hM

omit hM in
theorem ride : M.Ride sh R μ v where
  time := hq.time
  endpt := by simp_rw [hq.depth]; exact hq.endpt
  wid := by simp_rw [hq.depth]; exact Moves.const _ (M.s.norm_wid_le _)
  song T := by
    simp_rw [hq.depth]
    exact hq.song T hq.fit (.const _) (by simp) (by simp)

theorem kernel_fit [Nonempty I] (bro obs src)
    {j : Lens} (fb : M.s.fits j.b) (hr : ‖j.r‖ ≤ 1) (hd : ‖j.d‖ = 1)
    {φ : Lyre} (hp : NearlyInternal φ) {τ} (ht : ‖τ‖ ≤ 1)
    (y h k l) :
    sh.fit (fun i => M.kernel (μ i) (v i) bro obs src j φ y h τ k l) 0 := by
  refine hq.ride.kernel_fit hM bro obs src (fun _ => rfl) (fun _ => rfl) hr hd ht
    (.const _ (M.s.norm_wid_le _)) ?_ (hq.song _ fb hp (by simp) (by simp)) ?_ y h k l
  · simp_rw [hq.depth]
    exact Moves.const _ (M.s.norm_wid_le _)
  · simp_rw [hq.depth]
    exact fun x => hq.song _ hq.fit hp (x.norm (Classical.arbitrary I)) ht

theorem samples [Nonempty I] : M.Samples sh μ v where
  toTags := hq.ride.tags hM
  kernel bro obs src j hf _ hp y h _ ht k l := by
    have hj := hf (Classical.arbitrary I)
    rw [hq.depth] at hj
    exact hq.kernel_fit hM bro obs src (hj.fit hq.fit) hj.r_le
      (hj.d_norm hM.profile) hp (span_le hM ht) y h k l

end Lineup

/-- A summation criterion, used whenever the summation length and damping are fixed. -/
theorem song_fit (M : Memory) (T) (hm : NearlyInternal μ) {k} (fit : M.s.fits k)
    {θ : I → Lyre} {φ : Lyre} (hn : NearlyInternal (Function.uncurry θ)) (hp : NearlyInternal φ)
    {ρ τ} (hr : ‖ρ‖ ≤ 1) (ht : ‖τ‖ ≤ 1) (a : Fin 2)
    (note : ∀ t < k, sh.fit
      (fun i => M.note T (μ i t) (θ i t) (φ t) (M.fade k t) (M.pitch k t) ρ τ a) 0) :
    sh.fit (fun i => M.song T (μ i) k (θ i) φ ρ τ a) 0 := by
  let f i t := M.note T (μ i t) (θ i t) (φ t) (M.fade k t) (M.pitch k t) ρ τ
  have fn : NearlyInternal (Function.uncurry f) :=
    M.note_ni T (NearlyInternalOn.happ (hm.after NearlyInternalOn.id.fst) NearlyInternalOn.id.snd)
      hn (hp.after NearlyInternalOn.id.snd)
      ((M.fade_fixed _).after NearlyInternalOn.id.snd)
        ((M.pitch_fixed fit).after NearlyInternalOn.id.snd)
      (.const _) (.const _)
  refine sh.congr (sh.hsum_range fit.small.poly (f := fun i t => f i t a) (A := 1)
    note ((fn.apply a).mono (subset_univ _))
    (fun i t _ => (norm_le_pi_norm ..).trans
      ((M.norm_note T _ _ _ _ (M.norm_pitch fit t) hr ht).trans (M.norm_fade _ t)))) ?_
  intro i
  have hi : NearlyInternalOn (f i) k.range.carrier := fn.after ((NearlyInternalOn.const _).prod .id)
  exact Hyper.sum_linear fit.small.poly.card_range hi (LinearMap.proj a)

/-! ## Mask semantics -/

omit [Scale] in
private theorem ni_recent (hm : NearlyInternal μ) (u k) :
    NearlyInternal (fun i => recent (μ i) u k) := by
  have f : NearlyInternal (fun m => recent m u k) := by
    unfold recent
    ni_hyper
  exact f.after hm

private theorem mask_song (rule : MaskRule sh M.s.α μ) (T) {k} (fit : M.s.fits k)
    {θ φ : Lyre} (hn : NearlyInternal θ) (hp : NearlyInternal φ)
    {ρ τ} (hr : ‖ρ‖ ≤ 1) (ht : ‖τ‖ ≤ 1) :
    Moves sh (map rule.flips atTop) (fun i => M.song T (μ i) k θ φ ρ τ) := by
  obtain ⟨u, _, cut, stable⟩ := rule.window k
  have close : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (u = 0 ∨ ‖M.s.wid (k - u)‖ ≤ r) := by
    rcases cut with e | e
    · exact ⟨0, le_rfl, zero_lt_one, Or.inl e⟩
    · exact ⟨_, norm_nonneg _, e, Or.inr le_rfl⟩
  obtain ⟨r, r₀, r₁, hu⟩ := close
  refine Moves.vec fun a => ?_
  let f m := M.song T m k θ φ ρ τ a
  have fn : NearlyInternal f :=
    (M.song_ni T .id (.const k) (fun _ _ => fit)
      (array_const hn) (array_const hp) (.const ρ) (.const τ)).apply a
  have fit_f : sh.fit (fun i => f (μ i)) 0 := by
    refine M.song_fit T rule.ni fit (hn.after NearlyInternalOn.id.snd) hp hr ht a fun t _ => ?_
    refine rule.fit
      ((M.note_ni T (NearlyInternalOn.happ rule.ni (.const t)) (.const _) (.const _) (.const _)
      (.const _) (.const _) (.const _)).apply a) ?_
    exact Eventually.mono (rule.quiet t) fun _ eq i => by
      dsimp only at eq ⊢
      rw [eq]
  let c i := f (recent (μ i) u k)
  have cn : NearlyInternal c := fn.after (ni_recent rule.ni _ _)
  have cb (i) : ‖c i‖ ≤ 1 := by
    dsimp only [c, f]
    exact (norm_le_pi_norm ..).trans (M.norm_song T _ fit hn hp hr ht)
  have cc : Quiet rule.flips c := stable.mono fun _ eq i =>
    congrArg f (recent_eq fun t h e => eq i t h e.le)
  have tiny (i) : ‖f (μ i) - c i‖ ≤ r := by
    dsimp only [c, f]
    rw [M.song_split T (μ i) fit u hn hp, Pi.add_apply, add_sub_cancel_right]
    exact (norm_le_pi_norm ..).trans (M.norm_older T _ fit r₀ hu hn hp hr ht)
  exact (Moves.perturb cn cb (R := map rule.flips atTop) cc
    ((fn.after rule.ni).sub cn) ⟨sh.sub fit_f (rule.fit cn cc), _, r₁, tiny⟩).congr
      fun _ => add_sub_cancel ..

theorem Good.mask_samples [Nonempty I] (hM : M.Good) (rule : MaskRule sh M.s.α μ)
    {v : Visit} (fit : M.s.fits v.depth) (ni : NearlyInternal v.angle) :
    M.Samples sh μ (fun _ => v) :=
  Lineup.samples (R := map rule.flips atTop) {
    time := ⟨_, fun _ => rfl⟩
    depth _ := rfl
    fit := fit
    song T _ fk _ hp _ _ hr ht := mask_song rule T fk ni hp hr ht
    endpt := Strums.const _ (fun _ => rule.fit)
  } hM

end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
