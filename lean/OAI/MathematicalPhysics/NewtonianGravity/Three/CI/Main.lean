module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Physical
import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Decode.Inverse
import OAI.MathematicalPhysics.NewtonianGravity.Algebra
import OAI.MathematicalPhysics.NewtonianGravity.Three.Split
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Transport
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.GridNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.NC.List

/-!
# CI: high-precision decoding

This file proves `CI.contract`. The actual algorithm and its
approximation estimates are in `Inverse`; here we prove
low-rate predictability of the result using the supplied predictors.

* Split the hierarchy after deciding the precision and rate, before
  choosing upstream prediction budgets. Thus upstream germs are cheap.
* Reason on tests (inner filter; given context operands and readings).
  Use cheap arithmetic to predict the decoder's final value.
* Estimate rules guarantee lands, moderation, guards on divisions, etc.
  Fiberwise constants and eventual thresholds, even depending arbitrarily
  on the test data (not the instance), are fine.

We then assemble, using the polar estimates on physical measurements
(`Physical`), to prove the readout specification.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Decode

open Set Filter Metric Asymptotics NC
open scoped RealInnerProductSpace Topology FastNormed FastBox FastCoord

open Prony (calibration)
open Prony.Probe

variable {D : Dim}

/-! ## Successful decoding -/

namespace Test
variable {k : Knobs} (w : Test D k)

theorem large : Tendsto w.e.T.n w.e.l atTop :=
  w.raw.big.comp w.e.tends

theorem lands_data {v : w.e.β → D.CF} {q : w.e.β → ℝ} (hv : Lands v w.e.l D.dataDom)
    (hq : Tendsto q w.e.l (𝓝 0)) :
    Lands (fun a => atData (q a) (v a)) w.e.l D.nbDom := by
  intro u hu
  obtain ⟨x, hx, tx⟩ := hv u hu
  exact ⟨atData 0 x, at_mem hx,
    ((hq.mono_left hu).prodMk_nhds tx).prodMk_nhds tendsto_const_nhds⟩

theorem lands_dummy {x : w.e.β → Alpha} (hx : Lands x w.e.l univ) :
    Lands (fun a => (x a, ray D)) w.e.l D.dataDom :=
  hx.map (fun _ _ => continuousAt_id.prodMk_nhds continuousAt_const) (fun _ _ => mem D)

abbrev q (a : w.e.β) := k.qPhys (w.e.T.n a)

theorem tends_q : Tendsto w.q w.e.l (𝓝 0) :=
  (w.tiny (by linarith [w.early.small] : -1 + 10 * k.A < 0)).tendsto_zero_of_tendsto
    tendsto_const_nhds

theorem y_bound : w.y =O[w.e.l] (1 : w.e.β → ℝ) := by
  have y : (fun a => w.Y a (w.v a)) =O[w.e.l] (fun _ => (1 : ℝ)) :=
    isBigO_pi.mpr fun j =>
      (w.loc (w.raw.obs j) (w.lands_data w.lands w.tends_q)).isBigO
  have h : (fun a => w.y a - w.Y a (w.v a)) =O[w.e.l] (fun _ => (1 : ℝ)) := by
    refine .of_bound 1 ?_
    filter_upwards [w.close] with a ha
    rw [one_mul, norm_one, ← dist_eq_norm]
    exact ha.trans (Real.rpow_le_one_of_one_le_of_nonpos (scaleL.one_le _)
      (by have := w.precision.1; exact neg_nonpos.mpr (by positivity)))
  simpa only [sub_add_cancel] using! h.add y

structure Supply : Prop where
  pred : w.P.Pred
  runs : RunsR .nc w.e.T w.y

theorem margin_inv (a : w.e.β) : (w.margin a)⁻¹ ≤ w.L a := by
  unfold margin pow
  rw [← Real.rpow_neg (scaleL.pos _).le]
  exact (Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _)
    (show -(-1.1 * k.η) ≤ 1 by linarith [w.early.angle])).trans (Real.rpow_one _).le

theorem tube {y y' : w.e.β → Prony.Data D.p}
    (hy : (fun a => y a - w.exactData a) =o[w.e.l] w.ρ)
    (he : ∀ᶠ a in w.e.l, dist (y a) (y' a) ≤ (2 ^ w.e.T.n a : ℝ) ^ (-1 : ℝ))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in w.e.l, dist (y' a) (w.exactData a) < c * w.margin a ^ 2 := by
  have d : (fun a => y' a - y a) =O[w.e.l] w.pow (-1) := by
    apply IsBigO.of_bound 1
    filter_upwards [he] with a ha
    rw [← dist_eq_norm, dist_comm, one_mul, Real.norm_of_nonneg (w.pow_pos _ _).le]
    exact ha
  have e := (d.trans_isLittleO (w.strict (by norm_num : (-1 : ℝ) < -0.1))).add hy
  filter_upwards [w.margin_cost hc, e.bound (by norm_num : (0 : ℝ) < 1 / 2)] with a ha he
  rw [sub_add_sub_cancel, Real.norm_of_nonneg (w.pow_pos _ _).le] at he
  rw [dist_eq_norm]
  exact (he.trans_lt (mul_lt_of_lt_one_left (w.pow_pos _ _) (by norm_num))).trans_le ha

def Success :=
  Approx (.rate k.req) w.e.T w.u w.target

theorem success (h : Approx (.rate k.req) w.e.T (w.u + 1) w.final) :
    w.Success := by
  apply h.of_dist w.large
  filter_upwards [w.accurate.bound one_pos] with a ha
  rw [one_mul, Real.norm_of_nonneg (w.pow_pos _ _).le] at ha
  rw [dist_eq_norm]
  exact ha

end Test

/-! ## Cheap linear algebra & filtering -/

section

variable {κ α : Type} {S : Late κ α}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

namespace Linear

theorem cheap_col {f : α → E → F}
    (hf : ∀ i, Cheap S (fun a => f a (Coord.basis E i))) :
    Cheap S (fun a => col (f a)) := by
  apply (Cheap.ofEquiv (Coord.columns E F)).mpr
  simp only [col, ContinuousLinearEquiv.apply_symm_apply]
  refine Cheap.pi fun i => (hf i).congr (.of_forall fun a => ?_)
  rw [Coord.basis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

theorem cheap_flat :
    Cheap S (fun _ => (flat E).toContinuousLinearMap) :=
  .clm fun _ h => h.coord_e.toLp_pi

theorem cheap_flat_symm :
    Cheap S (fun _ => (flat E).symm.toContinuousLinearMap) :=
  .clm fun _ h => (Cheap.clm_coord_symm (E := E)).clm_apply h.ofLp_pi

theorem cheap_adj {M : α → H E →L[ℝ] H F} (h : Cheap S M) :
    Cheap S (fun a => (M a).adjoint) := by
  apply Cheap.clm
  intro x hx
  let y a := (M a).adjoint (x a)
  have hy : Cheap S (fun a => (y a).ofLp) := by
    apply Cheap.pi
    intro i
    let e : H E := PiLp.single 2 i (1 : ℝ)
    have he : Cheap S (fun _ => e) := by
      unfold e
      exact (Cheap.one.single i).toLp_pi
    refine (hx.inner (h.clm_apply he)).congr (.of_forall fun a => ?_)
    beta_reduce
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simp [y, e, EuclideanSpace.inner_single_right]
  exact hy.toLp_pi

theorem cheap_pinv {U : α → E →L[ℝ] F} (h : Cheap S U)
    (hi : ∀ᶠ a in S.l, (gram (mat (U a))).IsInvertible)
    (hm : S.Moderate (fun a => (gram (mat (U a))).inverse)) :
    Cheap S (fun a => pinv (U a)) := by
  have m : Cheap S (fun a => mat (U a)) :=
    cheap_flat.clm_comp (h.clm_comp cheap_flat_symm)
  have a := cheap_adj m
  have p : Cheap S (fun x => pseudo (mat (U x))) :=
    ((a.clm_comp m).clm_inverse hi hm).clm_comp a
  exact cheap_flat_symm.clm_comp (p.clm_comp cheap_flat)

end Linear

theorem cheap_vector {y : α → Readings D} (h : Cheap S y) :
    Cheap S (fun a => vector (y a)) := by
  apply Cheap.pi
  intro i
  simp only [vector, ContinuousLinearMap.pi_apply]
  split
  · exact h.apply _
  · exact (h.apply _).sub (h.apply _)

theorem cheap_project {w : α → ℤ → ℂ} (hw : ∀ i, Cheap S (fun a => w a i)) (l : List ℤ)
    {f : α → ℕ → ℂ} (hf : ∀ i, Cheap S (fun a => f a i)) (r : ℕ) :
    Cheap S (fun a => project (w a) l (f a) r) := by
  induction l generalizing f with
  | nil => exact hf _
  | cons i l ih =>
    exact ih (f := fun a => shift (w a i) (f a)) (fun _ => (hf _).sub ((hw i).mul (hf _)))

theorem cheap_filtered {d : α → ℝ} {y : α → Readings D}
    (hd : Cheap S d) (hy : Cheap S y) (m ℓ : ℕ) :
    Cheap S (fun a => filtered m ℓ (d a) (y a)) := by
  unfold filtered
  apply cheap_project
  · intro; nc
  · intro i
    unfold signal
    split
    · exact (hy.apply _).ofReal.sub (hy.apply _).ofReal
    · exact .zero

theorem cheap_der {o : Outer κ} {ι : κ → Type} {C : ∀ k, Ctx (ι k)}
    {s : κ → Set E} {f : ∀ k, LGerm (C k).l (s k) ℝ}
    {j : α → Σ k, ι k} {x : α → E}
    (hf : GCheap o C f) (big : o.Big C) (r : GCValid o C s S j x) :
    Cheap S (fun a => fderiv ℝ ((f (j a).1).rep (j a).2) (x a)) :=
  ((hf.der big).compute r).congr (r.rep_eq (f := fun k => (f k).der)
    (g := fun k i => fderiv ℝ ((f k).rep i))
    (.of_forall fun k => (f k).rep_ok.der))

omit [NormedSpace ℝ E] [Coord E] in
theorem lands_map {l : Filter α} {i : α → κ} {x : κ → E} {s : Set E}
    (h : Lands (fun a => x (i a)) l s) : Lands x (l.map i) s :=
  let ⟨_, hc, hs, hx⟩ := Lands.iff_compact.mp h
  Lands.iff_compact.mpr ⟨_, hc, hs, tendsto_map'_iff.mpr hx⟩

end

/-! ## Tests while late parameters vary -/

/-- Tests with fixed early encounter parameter, requested rate and maximum requested precision.
The outer index κ varies the test and later knobs; the instance type (`Idx` below)
for the cheap calculus is the dependent sum over κ. -/
abbrev Batch (D : Dim) := SplitBatch 23000 (fun k => {w : Test D k // w.Supply})

namespace Batch

variable {κ : Type} (b : Batch D κ)

abbrev w (j : κ) : Test D (b.k j) := (b.t j).val
theorem supply (j : κ) : (b.w j).Supply := (b.t j).property

abbrev C (k : κ) := (b.w k).C
abbrev family : Late.Family κ where
  α k := (b.w k).e.β
  C k := (b.w k).e.T
  big k := (b.w k).large
  outer := b.o.l
  diag := b.o.diag

abbrev S := b.family.late
abbrev Idx := Sigma b.family.α
abbrev trial (a : b.Idx) := b.w a.1

def j (a : b.Idx) : Σ k, (b.w k).ι := ⟨a.1, (b.trial a).e.i a.2⟩

theorem total {P : b.Idx → Prop} (h : ∀ k, ∀ᶠ a in (b.w k).e.l, P ⟨k, a⟩) :
    ∀ᶠ a in b.S.l, P a :=
  b.family.eventually_l.mpr (.of_forall h)

theorem big : b.o.Big b.C := .of_forall fun k => (b.w k).raw.big

theorem valid : b.o.Valid b.C b.S b.j where
  outer := le_rfl
  rate := rfl
  index := .of_forall fun k => tendsto_map'_iff.mpr (tendsto_map.comp (b.w k).e.tends)
  size := .of_forall fun _ => rfl
  inp := .of_nc (.of_forall fun k => b.family.runs_iff.mpr (b.w k).e.inp)

theorem moderate {E : Type} [NormedAddCommGroup E] {x : b.Idx → E} {d : ℝ}
    (h : ∀ k, (fun a => x ⟨k, a⟩) =O[(b.w k).e.l] (b.w k).pow d) :
    b.S.Moderate x := by
  refine ⟨d + 1, b.total fun k => ?_⟩
  let w := b.w k
  filter_upwards [((h k).trans_isLittleO (w.strict (lt_add_one d))).bound one_pos] with a ha
  rw [one_mul, Real.norm_of_nonneg (w.pow_pos _ _).le] at ha
  exact ha

abbrev bus (a : b.Idx) := (b.trial a).y a.2
abbrev scale (a : b.Idx) := (b.trial a).nb a.2

theorem y : Cheap b.S b.bus :=
  Late.Family.cheap_bounded fun k => ⟨(b.supply k).runs, (b.w k).y_bound⟩

theorem record : Cheap b.S (fun a => (b.scale a).record) :=
  Late.Family.cheap_bounded fun k => by
    let w := b.w k
    obtain ⟨_, h⟩ := w.raw.valid.limit
    have hx : RunsR .nc w.C (fun i => (w.P.nb i).record) := (b.supply k).pred.nb
    exact ⟨hx.lift w.e.ext, (h.record.comp w.e.tends).isBigO_one ℝ⟩

theorem ell : b.S.Safe (fun a => ‖(b.scale a).ell‖) := by
  refine ⟨-1, b.total fun k => ?_⟩
  let w := b.w k
  filter_upwards [w.e.tends.eventually w.raw.ell, w.e.tends.eventually w.raw.valid.pos] with a ha hp
  change (2 ^ w.e.T.n a : ℝ) ^ (-1 : ℝ) ≤ _
  rw [Real.rpow_neg_one]
  exact ((inv_le_comm₀ (scaleL.pos _) hp.ell).mpr ha).trans (le_abs_self _)

theorem q : Cheap b.S (fun a => (b.trial a).q a.2) := by
  have h : Cheap b.S (fun _ => -1 + 10 * b.early.A) := by
    unfold Knobs.A Knobs.lo
    nc
  exact h.L_rpow _ (.of_forall fun _ => le_rfl)

/-! ## Supplied germ predictions -/

theorem obs (j : D.Sensor) : GCheap b.o b.C (fun k => (b.w k).P.obs j) := by
  refine cheap_of_rank (k := b.k) (b.high le_rfl) ⟨0, .of_forall fun k => ?_⟩
    (.of_forall fun k => (b.supply k).pred.obs j)
  simp only [Real.rpow_zero]
  exact (b.w k).raw.obs j

theorem aux : GCheap b.o b.C (fun k => (b.w k).P.aux) := by
  refine cheap_of_rank (k := b.k) (b.high le_rfl) ⟨1, .of_forall fun k => ?_⟩
    (.of_forall fun k => (b.supply k).pred.aux)
  simp only [Real.rpow_one]
  exact (b.w k).raw.aux

structure Arg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    (x : b.Idx → E) (s : Set E) : Prop where
  cheap : Cheap b.S x
  lands : ∀ k, Lands (fun a => x ⟨k, a⟩) (b.w k).e.l s

variable {v : b.Idx → D.CF} {x : b.Idx → Alpha}

theorem dummy (hx : b.Arg x univ) :
    b.Arg (fun a => (x a, ray D)) D.dataDom :=
  ⟨hx.cheap.pair (.const (calibration D).1), fun k => (b.w k).lands_dummy (hx.lands k)⟩

theorem request {q : b.Idx → ℝ} (cq : Cheap b.S q)
    (hq : ∀ k, Tendsto (fun a => q ⟨k, a⟩) (b.w k).e.l (𝓝 0)) (hv : b.Arg v D.dataDom) :
    GCValid b.o b.C (fun _ => D.nbDom) b.S b.j (fun a => atData (q a) (v a)) where
  toValid := b.valid
  lands := .of_forall fun k => lands_map ((b.w k).lands_data (hv.lands k) (hq k))
  cheap := (cq.pair hv.cheap).pair (.const (by nc))

theorem Y (hv : b.Arg v D.dataDom) :
    Cheap b.S (fun a => (b.trial a).Y a.2 (v a)) :=
  .pi fun i => (b.obs i).compute (b.request b.q (fun k => (b.w k).tends_q) hv)

theorem F (hx : b.Arg x univ) :
    Cheap b.S (fun a => (b.trial a).F a.2 (x a)) := by
  have r := b.request .zero (fun _ => tendsto_const_nhds) (b.dummy hx)
  exact cheap_vector (.pi fun i => (b.obs i).compute r)

theorem delta (hx : b.Arg x univ) :
    Cheap b.S (fun a => (b.trial a).delta a.2 (x a)) := by
  have r := b.request .zero (fun _ => tendsto_const_nhds) (b.dummy hx)
  have d := cheap_der b.aux b.big r
  unfold Test.delta Problem.delta
  exact (d.clm_apply (by nc)).div b.record.snd.fst b.ell

/-! ## Running the algorithm -/

theorem U : Cheap b.S (fun a => (b.trial a).U a.2) :=
  Linear.cheap_col fun i => b.F
    ⟨.basis i, fun _ => Lands.of_tendsto tendsto_const_nhds (mem_univ _)⟩

theorem left : Cheap b.S (fun a => (b.trial a).left a.2) :=
  Linear.cheap_pinv b.U (b.total fun k => (b.w k).left_est.2.2.1)
    (b.moderate fun k => (b.w k).left_est.2.2.2)

variable {z : b.Idx → Readings D} {m ℓ : ℕ}

theorem measure (hx : b.Arg x univ) (hz : Cheap b.S z) :
    Cheap b.S (fun a => (b.trial a).measure m ℓ a.2 (x a) (z a)) :=
  (Cheap.L.pow _).smul (cheap_filtered (b.delta hx) hz m ℓ)

structure Safe (z : b.Idx → Readings D) : Prop where
  cheap : Cheap b.S z
  safety : ∀ k, (b.w k).Safe (fun a => z ⟨k, a⟩)

variable {b}

theorem Safe.calib (hz : b.Safe z) (n : ℕ) :
    b.Arg (fun a => (b.trial a).calib a.2 (z a) n) univ := by
  have l (n : ℕ) (k : κ) := (hz.safety k).calib n
  induction n with
  | zero => exact ⟨by simp only [Test.calib]; exact .zero, l 0⟩
  | succ n ih =>
    refine ⟨?_, l (n + 1)⟩
    simp only [Test.calib]
    exact (ih.cheap.sub (b.left.clm_apply (b.F ih))).add
      (b.left.clm_apply (cheap_vector hz.cheap))

theorem Safe.alpha (hz : b.Safe z) :
    b.Arg (fun a => (b.trial a).alpha a.2 (z a)) univ :=
  hz.calib (Test.calibCount b.early)

theorem Safe.denom (hz : b.Safe z) (u : Test.Used D m ℓ) :
    Cheap b.S (fun a => (b.trial a).denom m ℓ a.2 (z a)) :=
  (b.measure hz.alpha (b.Y (b.dummy hz.alpha))).mul
    (.inv_const (.const ((calibration D).2 m ℓ u.order u.spatial).2))

theorem Safe.moment (hz : b.Safe z) (u : Test.Used D m ℓ) :
    Cheap b.S (fun a => (b.trial a).moment m ℓ a.2 (z a)) := by
  let d a := (b.trial a).denom m ℓ a.2 (z a)
  have md : b.S.Moderate (fun a => (d a)⁻¹) :=
    b.moderate fun k => ((hz.safety k).denom u).1
  have p : ∀ᶠ a in b.S.l, 0 < ‖(d a)⁻¹‖ := b.total fun k =>
    ((hz.safety k).denom u).2.mono fun _ h => norm_pos_iff.mpr (inv_ne_zero h)
  have s := md.norm.safe_inv p
  simp only [norm_inv, inv_inv] at s
  exact (b.measure hz.alpha hz.cheap).div (hz.denom u) s

theorem Safe.recovered (hz : b.Safe z) :
    Cheap b.S (fun a => (b.trial a).recovered a.2 (z a)) := by
  refine .pair (.pi fun j => hz.moment (.block₀ j)) (.pair
    (.pi fun j => hz.moment (.block₁ j)) (.pi fun j => ?_))
  split
  · exact hz.moment (.block₂ ‹_› j)
  · exact .zero

/-! ### Applying the Prony decoder

Fiberwise analyticity with power bounds gives joint analyticity estimates
with safe radius. Thus near inputs have near outputs. In each fiber we
can run the local algorithm on the perturbed input as it's still in
the allowed tube (the safety margin doesn't need to be computable).
-/

variable (b)
abbrev decode (a : b.Idx) := (b.trial a).decode
abbrev margin (a : b.Idx) := (b.trial a).margin a.2

variable {y : b.Idx → Prony.Data D.p}

def Close (y : b.Idx → Prony.Data D.p) :=
  ∀ k, (fun a => y ⟨k, a⟩ - (b.w k).exactData a) =o[(b.w k).e.l] (b.w k).ρ

theorem decode_est (hy : b.Close y) :
    AEst b.S.l y (fun a => b.S.L a ^ (-1 : ℝ)) b.decode (fun a => b.S.L a ^ (1 : ℝ)) := by
  apply Late.aEst_of_fiber_pow _ (by norm_num : (-1 : ℝ) < -0.1) (by norm_num : (0 : ℝ) < 1)
  simp only [Real.rpow_zero]
  refine .of_forall fun k => ?_
  let w := b.w k
  have h := w.decode_est.move (hy k)
  exact ⟨h.1, h.2⟩

theorem decoding (hy : b.Close y) (cy : Cheap b.S y) :
    Cheap b.S (fun a => b.decode a (y a)) := by
  refine Cheap.transfer (Free.const (0 : ℕ)) cy ?_ ?_
  · exact b.moderate (d := 0) fun k => by
      rw [Test.zero]
      exact ((b.w k).decode_est.move (hy k)).isBigO
  intro y' he
  refine ⟨fun a => b.decode a (y' a),
    he.aEst (b.decode_est hy) (.rpow _) (.rpow _), ?_⟩
  filter_upwards [b.family.eventually_l.mp (he 1)] with k hk
  intro z h C _ hnc
  let w := b.w k
  have mod : Moderate C (fun a => (b.margin a)⁻¹) := by
    refine (Moderate.two_pow (C := C) NC.IsPoly.self).mono (eventually_map.mpr ?_)
    exact .of_forall fun a => w.margin_inv a
  obtain ⟨c, _, hs⟩ := w.stable
  refine (hs.nc C b.margin mod y' hnc ?_).congr (eventually_map.mpr (.of_forall fun _ => rfl))
  refine eventually_map.mpr ?_
  exact (w.margin_good.and (w.tube (hy k) hk hs.pos)).mono fun a h =>
    ⟨h.1.1, _, h.1.2.1, h.1.2.2, h.2⟩

variable {b}
theorem Safe.rough (hz : b.Safe z) :
    Cheap b.S (fun a => (b.trial a).rough a.2 (z a)) :=
  hz.alpha.cheap.pair (b.decoding (fun k => (hz.safety k).recovered) hz.recovered)

/-! ### Final value -/

variable (b)

theorem step (n : ℕ) :
    Cheap b.S (fun a => (b.trial a).step n a.2) := by
  have hy : b.Safe b.bus := ⟨b.y, fun k => (b.w k).safe_bus⟩
  induction n with
  | zero => simp only [Test.step]; exact hy.rough
  | succ n ih =>
    have hz : b.Safe (fun a => (b.trial a).Y a.2 ((b.trial a).step n a.2)) :=
      ⟨b.Y ⟨ih, fun k => (b.w k).step_lands n⟩, fun k => (b.w k).safe_step n⟩
    simp only [Test.step]
    exact ih.add (hy.rough.sub hz.rough)

theorem rawCF (hv : Cheap b.S v) :
    Cheap b.S (fun a => (b.scale a).rawCF (v a)) :=
  (b.record.fst.add ((b.record.snd.fst.mul hv.fst.fst).pair
      (b.record.snd.snd.fst.smul hv.fst.snd))).pair hv.snd

theorem final : Cheap b.S (fun a => (b.trial a).final a.2) :=
  (b.step (Test.count b.early)).pair (b.rawCF (b.step (Test.count b.early)))

theorem succeeds : ∀ᶠ k in b.o.l, (b.w k).Success := by
  have hr : 0 < b.early.req := b.early.lo_pos _
  refine (b.final.approx _ hr (b.early.PM + 1)).mono fun k hk => (b.w k).success ?_
  have h : b.S.rate k = 1 := rfl
  rw [h, mul_one] at hk
  exact (b.family.approx_iff.mp hk).mono (by gcongr; exact (b.w k).precision.2)

end Batch

/-! ## Splitting the hierarchy -/

theorem small (i : ℕ) : Tendsto (fun k => k.lo i) hierarchy (𝓝 0) := by
  simp only [Knobs.lo_eq_inv]
  exact tendsto_inv_atTop_zero.comp (tendsto_knob_hi _)

theorem all_tests (D : Dim) :
    ∀ᶠ k in hierarchy, ∀ t : {w : Test D k // w.Supply}, t.val.Success :=
  hierarchy_test 23000 fun _ b => Batch.succeeds b

theorem early (D : Dim) : ∀ᶠ k in hierarchy, Early D k := by
  have bits : ∀ᶠ k in hierarchy, k.PM + (D.maxMoment : ℝ) + 7 ≤ k.bin :=
    (hierarchy_split 6000).mpr (.of_forall fun u =>
      (tendsto_knob_hi 6000).eventually (eventually_ge_atTop (u.PM + D.maxMoment + 7)))
  have h (i : ℕ) : ∀ᶠ k in hierarchy, k.lo i ≤ 0.01 :=
    (small i).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [h 1000, h 2000, bits] with _ using Early.mk

end OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Decode

/-!
## Observation decoder

Decoding from the observation bus (CI). Uses the computational
reconstruction theorem assuming the polar estimates.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI

open Filter NC Cal
open scoped Topology
open scoped FastNormed
set_option maxSynthPendingDepth 3

variable {D : Dim} {k : Knobs} {ι β : Type} {C : Ctx ι}

/-! ### Unpacking the bus -/

private def unpack (D : Dim) (d bus : ℕ) : Readings D :=
  fun a => (Bus.word d bus (D.sensorEquiv.symm a)).toInt / (2 : ℝ) ^ d

private theorem error (y : Readings D) (hy : ∀ a, ‖y a‖ < 1)
    (k : Knobs) (n : ℕ) :
    dist (unpack D (k.binDepth n)
      (Bus.encode (k.binDepth n) (fun j : Fin D.sensorCount => y (D.sensor j)))) y
      ≤ scaleL n ^ (-k.bin) := by
  rw [dist_comm]
  apply le_trans _ (grain_le k.bin n)
  apply (dist_pi_le_iff (grain_pos _ _).le).mpr
  intro a
  have e : D.sensor (D.sensorEquiv.symm a) = a := by
    rw [Dim.sensor_fin, Equiv.apply_symm_apply]
  have h : y a ∈ Set.Ico (-1) 1 :=
    ⟨(abs_lt.mp (hy a)).1.le, (abs_lt.mp (hy a)).2⟩
  have u := Bus.error_word_encode (k.binDepth n) (fun j : Fin D.sensorCount => y (D.sensor j))
    (D.sensorEquiv.symm a) (e.symm ▸ h)
  rw [e, one_div] at u
  exact u.le

private theorem compute {b : ι → ℕ} (hb : Runs .nc C b) (D : Dim) (k : Knobs) :
    RunsR .nc C (fun a => unpack D (k.binDepth (C.n a)) (b a)) := by
  refine RunsR.pi fun j => RunsQ.runsR ?_
  simp only [unpack, Bus.word, BitVec.toInt, BitVec.toNat_ofNat]
  nc

/-! ### Canonical readings on admissible inputs -/

private def fixed (x : D.NB) : D.NB := atData x.q x.data

section
variable {l : Filter ι} {u : Filter β} {p : β → D.NB}
variable (land : Lands p u D.nbDom) {i : β → ι} (hi : Tendsto i u l)
variable {M : Model D l} {f : NGerm D l ℝ} (hf : M.Unitless (-0.0009) f)
include land hi hf

private theorem small : Tendsto (fun a => f.rep (i a) (p a)) u (𝓝 0) :=
  (LocEst.move hf.est.gest hi land).isBigO.trans_tendsto
    ((M.scale.tendsto_w_neg (by norm_num : (-0.0009 : ℝ) < 0)).comp hi)

private theorem canonical (spin : ∀ᶠ a in u, (p a).spin ≠ 0) :
    ∀ᶠ a in u, f.rep (i a) (fixed (p a)) = f.rep (i a) (p a) := by
  have lf : Lands (fun a => fixed (p a)) u D.nbDom :=
    land.map (f := fixed) (fun _ _ => continuousAt_fst.prodMk continuousAt_const)
      (fun _ hx => ⟨hx.1, hx.2, canonical_ne D⟩)
  filter_upwards [spin, ((land.prodMk lf).tendsto_local hi).eventually hf.invariant]
    with a ha he
  obtain ⟨g, hg, e⟩ := D.exists_spinor ha (canonical_ne D)
  specialize he g hg (Prod.ext rfl e.symm)
  rwa [zpow_zero, one_smul] at he

end

section
variable {P : Problem D k C} {M : Model D C.l}
variable (unit : ∀ b, M.Unitless (-0.0009) (P.obs b))
variable (tiny : Tendsto (fun i => k.qPhys (C.n i)) C.l (𝓝 0))
variable {K : Set D.NB} (hK : IsCompact K) (sub : K ⊆ D.nbDom)
include unit tiny hK sub

private theorem uniform :
    ∀ᶠ i in C.l, ∀ p : D.NB, p.q = k.qPhys (C.n i) → ((0, p.data), p.spin) ∈ K →
      (P.Y i p.data = fun b => (P.obs b).rep i p) ∧ ∀ b, ‖(P.obs b).rep i p‖ < 1 := by
  let i : ι × D.NB → ι := Prod.fst
  let p : ι × D.NB → D.NB := Prod.snd
  let v (a) : D.NB := ((0, (p a).data), (p a).spin)
  let S i := {x : D.NB | x.q = k.qPhys (C.n i) ∧ v (i, x) ∈ K}
  let l := wide C.l S
  have hi : Tendsto i l C.l := wide_fst
  have mem : ∀ᶠ a in l, (p a).q = k.qPhys (C.n (i a)) ∧ v a ∈ K := wide_mem
  have land : Lands p l D.nbDom := by
    have center := (Lands.of_mem hK (mem.mono fun _ r => r.2)).mono sub
    have q : Tendsto (fun a => (p a).q) l (𝓝 0) :=
      (tiny.comp hi).congr' (mem.mono fun _ r => r.1.symm)
    intro u hu
    obtain ⟨x, hx, e⟩ := center u hu
    rw [← hx.1] at q
    have t := ((q.mono_left hu).prodMk_nhds e.fst_nhds.snd_nhds).prodMk_nhds e.snd_nhds
    exact ⟨x, hx, t⟩
  let y (a) (b) := (P.obs b).rep (i a) (p a)
  have sm : ∀ᶠ a in l, ∀ b, ‖y a b‖ < 1 :=
    eventually_all.mpr fun b =>
      (small land hi (unit b)).norm.eventually
        (gt_mem_nhds (by rw [norm_zero]; exact zero_lt_one))
  have eq : ∀ᶠ a in l, ∀ b, (P.obs b).rep (i a) (fixed (p a)) = y a b :=
    eventually_all.mpr fun b =>
      canonical land hi (unit b) (mem.mono fun _ r => (sub r.2).3)
  filter_upwards [eventually_wide.mp (eq.and sm)] with j hj x hx m
  obtain ⟨e, s⟩ := hj x ⟨hx, m⟩
  unfold Problem.Y
  rw [← hx]
  exact ⟨funext e, s⟩

end

/-! ### Applying the decoder -/

private theorem byLabel {J E : Type} [Finite J] [Encode J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {o : ι → J} {m : NC.Mode} {x : ι → E} {p : ℝ}
    (ho : Runs m C o) (h : ∀ j, Approx m (C.on {a | o a = j}) p x) :
    Approx m C p x := by
  choose z hz he using h
  refine ⟨fun a => z (o a) a, ho.finite_cases fun j => (hz j).congr
    (C.mem_on.mono fun a h => congrArg (fun k => z k a) h.symm), ?_⟩
  exact (eventually_all.mpr fun j => C.eventually_on.mp (he j)).mono
    fun a e => e (o a) rfl

private theorem approx_snd {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [Coord A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Coord B]
    {m : NC.Mode} {x : ι → A × B} {p : ℝ}
    (h : Approx m C p x) : Approx m C p (fun a => (x a).2) := by
  obtain ⟨z, hz, he⟩ := h
  have snd (w) : unword B (List.drop (Coord.d A) w) = (unword (A × B) w).2 := by
    apply (Coord.e B).injective
    funext i
    rw [← Coord.e_prod_right]
    simp only [unword, ContinuousLinearEquiv.apply_symm_apply, List.getElem?_drop]
    rfl
  refine ⟨_, hz.drop (.const (Coord.d A)), he.mono fun _ ha => ?_⟩
  rw [snd]
  exact (le_max_right _ _).trans ha

open Decode

section
variable (early : Early D k)
variable {P : Problem D k C} {M : Model D C.l} (unit : ∀ b, M.Unitless (-0.0009) (P.obs b))
  (tiny : Tendsto (fun i => k.qPhys (C.n i)) C.l (𝓝 0))
include early unit tiny

private theorem observe (dec : ∀ t : {w : Test D k // w.Supply}, t.val.Success)
    (raw : P.Raw) (K : Set D.NB) (hK : IsCompact K) (sub : K ⊆ D.nbDom) (B : ℝ) (hB : 1 ≤ B) :
    P.Observation K B := by
  have canon := uniform unit tiny hK sub
  have cp : IsCompact (Dim.NB.data '' K) := hK.image continuous_fst.snd
  have hs : Dim.NB.data '' K ⊆ D.dataDom :=
    Set.image_subset_iff.mpr fun _ hp => (sub hp).2
  constructor
  · apply eventually_all.mpr
    intro o
    filter_upwards [separates early raw cp hs hB o, canon] with i sep canon
    intro p p' hp hp'
    have d := sep p.data ⟨⟨_, hp.mem, rfl⟩, hp.geometry⟩ p'.data ⟨⟨_, hp'.mem, rfl⟩, hp'.geometry⟩
    rw [(canon _ hp.q hp.mem).1, (canon _ hp'.q hp'.mem).1] at d
    exact d
  intro pred u hu e p o y had hy ho
  apply byLabel ho.up
  intro j
  let U := e.T.on {a | o a = j}
  have le : U.l ≤ e.l := inf_le_left
  let e' : Extension C :=
    ⟨_, e.i, U.l, U.inp, U.small, e.tends.mono_left le, e.inp.on _⟩
  refine dec ⟨⟨early, _, C, P, raw, _, cp, hs, B, hB, j, e', fun a => (p a).data, y, u, hu,
    ?_, ?_⟩, pred, hy.on _⟩
  · apply e.T.eventually_on.mpr
    filter_upwards [had] with a ha
    intro (hj : o a = j)
    refine ⟨⟨_, ha.1.mem, rfl⟩, ?_⟩
    change (p a).data.Geometry B (scaleL (e.T.n a) ^ _) j
    rw [← hj]
    exact ha.1.geometry
  · apply Eventually.filter_mono le
    filter_upwards [had, e.tends.eventually canon] with a ha h
    change dist _ (P.Y (e.i a) _) ≤ _
    rw [(h _ ha.1.q ha.1.mem).1]
    exact ha.2

private theorem readout
    (obs : ∀ K, IsCompact K → K ⊆ D.nbDom → ∀ B, 1 ≤ B → P.Observation K B)
    (pred : P.Pred) : P.Readout := by
  intro K hK sub B hB e p o ha hb ho
  let y (a : e.β) := unpack D (k.binDepth (e.T.n a)) (bus k C P.obs (e.i a) (p a))
  have hy : RunsR .nc e.T y := compute hb D k
  refine approx_snd ((obs K hK sub B hB).recover pred k.PM ⟨k.hi_pos _, le_rfl⟩ e p o y ?_ hy ho)
  filter_upwards [ha, e.tends.eventually (uniform unit tiny hK sub)] with a ha h
  refine ⟨ha, (error (P.readings _ _) (h _ ha.q ha.mem).2 _ _).trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) (neg_le_neg early.bits)

end

public theorem contract : Contract := by
  intro D
  filter_upwards [eventually_slow D, early D, all_tests D] with k slow er dec
  intro ι C M H f large scale coupling inp
  obtain ⟨s⟩ := inp.setup
  have h : Fit k C M := ⟨slow, large, scale, coupling⟩
  have obs := observe er s.unitless h.q_tiny dec (h.raw s)
  exact ⟨s.unitless, fun a => s.slope a _, obs, readout er s.unitless h.q_tiny obs⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CI
