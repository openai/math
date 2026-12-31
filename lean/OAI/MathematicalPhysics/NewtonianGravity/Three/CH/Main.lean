module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Panel
import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Segment
import OAI.MathematicalPhysics.NewtonianGravity.Three.GPredFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.Budget
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Certificate: virtual gate compiler

Given the auxiliary theorems (`Tools`), here we discharge the scheduler
assumptions and provide the prediction
guarantees on observations and frames. We use the universal kit after
the formal degree bound is fixed. Besides making the scheduler independent
of all private settings beyond its explicit inputs, universality gives a simple
way to prove low-rate computability: evaluate the formal coefficients directly into a Poisson
algebra of predictables.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH
open Filter NC Cal CHwords
open scoped FastNormed FastCore FastCLM

/-! ## Bridge to CG notation -/

namespace World
variable {D : Dim} {k : Knobs} {M : Machine D k} {ι : Type} {l : Filter ι}
  (W : World M l)

theorem E_nominal (a) :
    W.E (nominal M.c a) * W.E (small M.c a) =
      W.exp (W.fixed W.eta (.letter a)) := by
  rw [small, Model.fixed, Cmd.time, Cmd.shape]
  split
  next h =>
    subst a
    rw [nominal, Letter.time_small, Shape.ham_zero, E_zero, one_mul]
    rw [E, phi, ham, Shape.map_ham, W.seeds.s, W.eta_eq]
    simp only [Letter.time_small]
  next h =>
    rw [E_zero, mul_one, E, phi, ham_nominal]
    simp only [Letter.time, ite_eq_right h]

theorem step_map {t : CG.Letters D l}
    (h : ∀ a, W.ham (M.I.err a) = t.H a) :
    W.step.model = t.map W.toModel W.eta := by
  funext a
  simp only [step, CG.Letters.map, ← Units.val_mul, ← mul_assoc]
  rw [W.E_nominal, E, phi, h]

end World

/-! ## Plugging the universal templates into the analysis -/

structure Tools : Prop where
  words : CHwords.Contract.{1}
  bch : BCH.Results
  sk : SK.Contract
  virtual : VirtualTheorem

/-- Kit with universal coefficient algebra. -/
structure Plan (D : Dim) where
  K : ℕ
  Kpos : 0 < K
  h : ℕ
  hpos : 0 < h
  bound : ℕ
  tools : Tools

variable {D : Dim}

namespace Plan

variable (P : Plan D)

def U : Universal D.d P.bound := Classical.choice inferInstance

def cut : Cut P.U.c D.d ⟨P.h, some P.h⟩ := Classical.choice inferInstance

theorem exists_table : ∃ T : Table D.d P.U.R, T.Valid P.U.I P.cut :=
  P.tools.words P.U.I P.cut D.two_le P.hpos (Option.some_ne_none _)

abbrev kit : Kit D where
  K := P.K
  Kpos := P.Kpos
  h := P.h
  hpos := P.hpos
  R := P.U.R
  c := P.U.c
  I := P.U.I
  J := P.cut
  T := P.exists_table.choose
  valid := P.exists_table.choose_spec

def machine (k : Knobs) : Machine D k where
  toKit := P.kit
  sk := Classical.choice (P.tools.sk _ _ D.two_le P.kit.valid.words.k _ _
    (div_pos (mul_pos (k.lo_pos _) (ε_pos k)) (by est)))

end Plan

/-- Compilation problem after knobs chosen. -/
structure Task (P : Plan D) (k : Knobs) where
  degree : k.ord 14000 = P.bound
  rates : Rates k
  meter : Meter P.kit k
  ι : Type
  C : Ctx ι
  B : Model D C.l
  t : CG.Letters D C.l
  accurate : B.Accurate C k
  good : t.Good C k B

variable {P : Plan D}

namespace Task

variable {k : Knobs} (A : Task P k)

def site : Site D k A.C.l where
  toModel := A.B
  n := A.C.n
  large := A.accurate.tends
  levels := A.accurate.X
  rates := A.rates

def Goal : Prop :=
  ∃ R : Runtime D k A.C A.B,
    R.OK (P.machine k).compiler (A.t.map A.B A.site.eta) ∧ R.Pred

theorem count : CI.Count A.B (fun i => A.t.m i) :=
  ⟨A.good.pos.mono fun _ h => Nat.one_le_cast.mpr h, A.good.size⟩

theorem degree_ok (a) : (A.t.H a).totalDegree ≤ P.bound := A.degree ▸ A.good.deg a

def edge (b : Bool) (i) := if b then k.pulses (A.C.n i) else 0

def hour (b : Bool) (i) := (P.machine k).start (A.C.n i) (A.edge b i)

theorem hour_nc (b) : Runs .nc A.C (A.hour b) := by
  unfold hour Machine.start Machine.cap edge
  nc

theorem edge_ok (b) : ∀ᶠ i in A.C.l, A.edge b i ≤ k.pulses (A.C.n i) :=
  .of_forall fun _ => by unfold edge; split; exact le_rfl; exact Nat.zero_le _

theorem hour_time (b) : A.site.Time (A.hour b) :=
  A.site.start_time (P.machine k) (A.edge_ok b)

/-- One specialization from the formal algebra. -/
structure Plug where
  π : P.U.R →+* NGerm D A.C.l ℝ
  pb_map (x y) : π (pb x y) = A.B.tensor.pb (π x) (π y)
  s : Units.map π P.U.c.s = A.B.s
  eta : π P.U.c.eta = AGerm.const A.site.eta
  errors (a) : MvPolynomial.map π (P.U.I.err a) = A.t.H a

namespace Plug

variable {A} (u : Plug A)

theorem tick (a) :
    A.B.Tick 1 (PolyHam.scale (fun i => (A.t.m i : ℝ)⁻¹)
      (MvPolynomial.map u.π (P.U.I.err a))) := by
  rw [u.errors]
  exact A.good.tick a

theorem seeds : A.B.Realizes P.U.c u.π (ε k) := by
  refine .of_universal P.U (ε_pos _) (by est [A.rates.rules]) u.pb_map u.s ?_ A.count u.tick
  rw [u.eta]
  exact .const A.site.eta_size.big

theorem exists_unit :
    ∃ v : (NGerm D A.C.l ℝ)ˣ,
      v.val = u.π P.kit.T.d3 ∧ A.B.Unitless 0 v⁻¹.val := by
  have h := u.seeds.A0 P.kit.valid.bounds.d3
  rw [map_sub, map_one, Nat.cast_one, mul_one] at h
  exact h.unit_near_one (by est)

def W : World (P.machine k) A.C.l where
  toSite := A.site
  meter := A.meter
  π := u.π
  seeds := u.seeds
  eta_eq := u.eta
  mult := u.exists_unit.choose⁻¹
  inv_mult := u.exists_unit.choose_spec.1
  unitless_mult := u.exists_unit.choose_spec.2
  bch := P.tools.bch
  virtual := P.tools.virtual

theorem input : CI.Input A.B u.W.drift u.W.blank := by
  apply u.seeds.ci P.kit.valid A.count u.tick
  rw [u.errors]
  exact A.good.mark

-- Given prediction, put together semantics, soundness and gauge results.
theorem finish
    (obs : ∀ a, GPred A.C (k.lo 23000) (k.hi 23000) (u.W.panel.obs a))
    (aux : GPred A.C (k.lo 23000) (k.hi 23000) (A.B.valid.scInv * u.W.drift))
    (mult : GPred A.C (k.lo 23000) (k.hi 23000) u.W.mult.val)
    (ends : ∀ b, GPred A.C (k.lo 23000) (k.hi 23000) (u.W.frame (A.hour b)).val.toG) :
    A.Goal := by
  let r i p := u.W.rv i * u.W.mult.val.rep i p
  have hr : u.W.panel.ratio.Rep r :=
    (AGerm.const_rep u.W.rv).mul u.W.mult.val.rep_ok
  let measurements := CI.observations A.B u.W.drift u.W.blank
  have he : u.W.panel.obs = measurements := u.W.obs
  have hm (a) : (u.W.panel.obs a).Rep (measurements a).rep := by
    rw [he]; exact (measurements a).rep_ok
  obtain ⟨shift, sensor, h⟩ := (u.W.virtual u.W.toSite).2 _ u.W.good hr hm
  let R : Runtime D k A.C A.B :=
    ⟨u.W.drift, u.W.blank, u.W.mult.val, u.W.gateGauge, shift, sensor⟩
  rw [he] at obs
  refine ⟨R, ⟨u.input, u.W.mult_close.est, u.W.unitless_mult.invariant, ?_, h.nominal, ?_⟩,
    ⟨obs, aux, mult, ?_⟩⟩
  · exact fun h' => u.W.gauge_ok h'
  · have hs := u.W.sound hr h
    rw [u.W.step_map u.errors] at hs
    exact hs
  · intro b
    have h' := u.W.gauge_rep tendsto_id (A.edge_ok b)
    rw [u.W.reindex_id] at h'
    have he' := (AGerm.safe_rep h'.analytic).eq' h'
    exact (congrArg (GPred A.C _ _) he').mpr (ends b)

end Plug
end Task

/-! ## The prediction cut

We may fix all plans/templates and the requested prediction budget
before sending late ranks (including the ranks for letter prediction
and for the calibrated model) to infinity.
-/

variable {κ : Type}

/-- Run a batch of tasks after the early knobs are fixed.
Goal: satisfy the guarantee (including prediction)
*eventually* on the batch. -/
abbrev Batch (P : Plan D) := SplitBatch 24000 (Task P)

namespace Batch

variable (b : Batch P κ)

abbrev C (j) := (b.t j).C
abbrev B (j) := (b.t j).B

theorem budget : Model.OnBudget b.o b.C b.B :=
  Model.OnBudget.of_accurate (.of_forall fun j => (b.t j).accurate)
    b.early (fun _ => rfl) (b.high (by decide))

theorem big : b.o.Big b.C := b.budget.big

theorem cheap_eta :
    b.o.Cheap b.C (fun j => (b.t j).site.eta) :=
  Outer.cheap_eta b.big b.k

theorem cheap_hour (c : Bool) :
    b.o.Cheap b.C (fun j i => ((b.t j).hour c i : ℝ)) := by
  refine .natCast (.of_nc (.of_forall fun j => (b.t j).hour_nc c)) ?_ b.big
  refine ⟨1, .of_forall (fun j => ?_)⟩
  let A := b.t j
  apply ((A.hour_time c).size.eventually_le
    (show σ (b.k j) < 1 by est [A.rates.rules])).mono
  intro i h
  apply h.trans
  rw [← A.site.Lw]
  rw [mul_one]
  exact Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) ((b.k j).lo_le_one _)

theorem cheap_error (a m) :
    GCheap b.o b.C (fun j => ((b.t j).t.H a).coeff m) :=
  cheap_of_rank (b.high (by decide : 24000 ≤ 24500))
    (b.budget.scale.moderate (.of_forall fun j =>
      (Model.Weight.coeff_est
        (Model.Realizes.of_tick (b.t j).count ((b.t j).good.tick a)) m).gest))
    (.of_forall fun j => (b.t j).good.pred a m)

/-! ### Algebra of predictable families -/

abbrev Coeff (j : κ) := NGerm D (b.C j).l ℝ

def algebra : Subalgebra ℚ (∀ j, b.Coeff j) where
  carrier := {f | GCheap b.o b.C f}
  add_mem' h k := GCheap.add h k b.big
  mul_mem' h k := GCheap.mul h k b.big
  algebraMap_mem' q := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hq : NCConst (q : ℝ) := by
      intro _ _
      exact .real_ratCast q
    apply GCheap.congr (GCheap.const_smul (GCheap.one b.big) (fun _ => hq) b.big)
    exact .of_forall fun _ => Rat.cast_smul_eq_qsmul ..

def proj (j) : b.algebra →+* b.Coeff j :=
  (Pi.evalRingHom b.Coeff j).comp b.algebra.val.toRingHom

@[implicit_reducible] def poisson : Poisson b.algebra where
  pb x y := ⟨_, GCheap.pb b.budget.tensor x.property y.property b.big⟩
  pb_add x y z := Subtype.ext <| funext fun j =>
    (b.B j).tensor.poisson.pb_add (x.val j) (y.val j) (z.val j)
  add_pb x y z := Subtype.ext <| funext fun j =>
    (b.B j).tensor.poisson.add_pb (x.val j) (y.val j) (z.val j)
  pb_self x := Subtype.ext <| funext fun j =>
    (b.B j).tensor.poisson.pb_self (x.val j)
  pb_mul x y z := Subtype.ext <| funext fun j =>
    (b.B j).tensor.poisson.pb_mul (x.val j) (y.val j) (z.val j)
  jacobi x y z := Subtype.ext <| funext fun j =>
    (b.B j).tensor.poisson.jacobi (x.val j) (y.val j) (z.val j)

open MvPolynomial hiding C

theorem errors :
    ∃ H : Letter D.d → PolyHam D.d b.algebra,
      (∀ a, (H a).totalDegree ≤ P.bound) ∧
      ∀ j a, map (b.proj j) (H a) = (b.t j).t.H a := by
  let c a m : b.algebra := ⟨_, b.cheap_error a m⟩
  let box := (Finsupp.finite_of_degree_le (σ := Axis D.d) P.bound).toFinset
  have mem (m) : m ∈ box ↔ m.degree ≤ P.bound := Set.Finite.mem_toFinset _
  refine ⟨fun a => ∑ m ∈ box, monomial m (c a m), fun a => ?_, fun j a => ?_⟩
  · exact totalDegree_finsetSum_le (fun m hm =>
      (totalDegree_monomial_le ..).trans ((mem m).mp hm))
  · apply MvPolynomial.ext; intro m
    simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem]
    split
    · rfl
    next h =>
      rw [map_zero]
      exact (coeff_eq_zero_of_totalDegree_lt
        (((b.t j).degree_ok a).trans_lt (lt_of_not_ge h))).symm

/-- Specialize simultaneously, within the algebra of predictables.
Thus we can ensure *all* specialized formal coefficients are predictable,
without having to trace the specific expressions used to build them. -/
theorem specialize :
    ∃ u : ∀ j, (b.t j).Plug,
      ∀ x, GCheap b.o b.C (fun j => (u j).π x) := by
  let := b.poisson
  obtain ⟨H, hd, he⟩ := b.errors
  let unit : (b.algebra)ˣ := {
    val := ⟨_, b.budget.s⟩
    inv := ⟨_, b.budget.inv⟩
    val_inv := Subtype.ext (funext fun j => (b.B j).s.val_inv)
    inv_val := Subtype.ext (funext fun j => (b.B j).s.inv_val)
  }
  let eta : b.algebra := ⟨_, GCheap.const b.cheap_eta b.big⟩
  obtain ⟨φ, pbφ, hs, hη, hH⟩ := P.U.eval b.algebra unit eta H hd
  let plugs j : (b.t j).Plug := {
    π := (b.proj j).comp φ
    pb_map x y := congrArg (b.proj j) (pbφ x y)
    s := congrArg (Units.map (b.proj j).toMonoidHom) hs
    eta := congrArg (b.proj j) hη
    errors a := by rw [← MvPolynomial.map_map, hH, he]
  }
  exact ⟨plugs, fun x => (φ x).property⟩

/-! ### Apply to frames -/

theorem cheap_frame {u : ∀ j, (b.t j).Plug}
    (h : ∀ x, GCheap b.o b.C (fun j => (u j).π x)) (c : Bool) :
    GCheap b.o b.C (fun j => ((u j).W.frame ((b.t j).hour c)).val.toG) := by
  have ham (X : P.kit.Ham) : PolyCheap b.o b.C (fun j => (u j).W.ham X) :=
    ⟨⟨X.totalDegree, .of_forall fun j =>
      Finset.sup_mono (support_map_subset _ _)⟩, fun m =>
        (h (X.coeff m)).congr (.of_forall fun _ => (coeff_map ..).symm)⟩
  have h1 := b.budget.exp (ham (-P.kit.T.frame)) (by est)
    (fun j => (u j).W.weight0 (Submodule.neg_mem _ P.kit.valid.bounds.frame))
  have h2 := b.budget.exp ((ham P.kit.drift).scale (b.cheap_hour c) b.big) (by est)
    (fun j => (u j).W.wind_weight ((b.t j).hour_time c))
  exact h1.comp h2 b.big

/-! ### Restore the requested budget -/

theorem pred {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {S : Set E} {f : ∀ j, LGerm (b.C j).l S F}
    (h : GCheap b.o b.C f) :
    ∀ᶠ j in b.o.l,
      GPred (b.C j) ((b.k j).lo 23000) ((b.k j).hi 23000) (f j) :=
  h.pred _ (b.early.lo_pos 23000) (b.early.hi 23000)

theorem finish : ∀ᶠ j in b.o.l, (b.t j).Goal := by
  obtain ⟨u, h⟩ := b.specialize
  have obs := eventually_all.mpr fun a => b.pred (h (P.kit.obs a))
  have aux := b.pred (b.budget.scInv.mul (h P.kit.T.D) b.big)
  have mult : GCheap b.o b.C (fun j => (u j).W.mult.val) :=
    GCheap.unit_inv (h P.kit.T.d3)
      (b.budget.scale.moderate (.of_forall fun j => (u j).W.unitless_mult.est.gest)) b.big
      (.of_forall fun j => (mul_comm ..).trans (u j).W.mult_d3)
  have ends := eventually_all.mpr fun c => b.pred (b.cheap_frame h c)
  filter_upwards [obs, aux, b.pred mult, ends] with j
  exact (u j).finish

end Batch

/-! ## Hierarchy -/

def Tools.plan (t : Tools) (D : Dim) (k : Knobs) : Plan D :=
  ⟨k.ord 10100, k.ord_pos _, k.ord 10300, k.ord_pos _, k.ord 14000, t⟩

theorem Tools.solve (t : Tools) : CH.Contract := by
  intro D
  have ok := rates.and (meter (fun k => (t.plan D k).kit)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl))
  have all : ∀ᶠ k in hierarchy, ∀ A : Task (t.plan D k) k, A.Goal := by
    apply hierarchy_test 24000
    intro κ b
    let b' : Batch (t.plan D b.early) κ := ⟨b.o, b.early, b.late, b.tend, b.t⟩
    exact b'.finish
  filter_upwards [ok, all] with k ok all
  let M := (t.plan D k).machine k
  refine ⟨M.compiler, M.easy, ?_⟩
  intro ι C B v accurate good
  exact all ⟨rfl, ok.1, ok.2, ι, C, B, v, accurate, good⟩

/-- Algebraic words, BCH, SK and ideal-gate theorems imply the
virtual gate compilation theorem. -/
public theorem contract :
    CHwords.Contract.{1} → BCH.Results → SK.Contract → VirtualTheorem → CH.Contract :=
  fun w b s v => Tools.solve ⟨w, b, s, v⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
