module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.VectorField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APIScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric.Orders
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Bondi rectangle: the vacuum spacetime

Putting the calculation together. The compact metric on the end chart
is given, specified by its components on our frames.

Fix a rectangle, also fixing the parameter and keeping only orthonormal frames.
We use an algebra of smooth functions on this space: represented by ambient functions
smooth through all points in question, but identifying functions that agree there.
Radial, time, and horizontal angular differentiation make this a `Stage`.

Then we produce the abstract `Scene` with all the hypotheses on the Bondi data,
using `Canonical`. In that step the equations transfer neatly by `AngRel`.

We can now realize the frame projection and the torsion and vertical bracket identities.

Then:
* Verify Lorentz signature, and finish the interpretation of the physical
  frame; thus we have the vacuum metric.
* At scri, the compact Weyl tensor has the null normal in its kernel by
  the conformal identities and continuity. Thus by algebra, to see it vanishes
  it's enough to check one screen block: W(L,i,L,j). But this vanishes by the
  low-coefficient analysis, using that we worked through scri in the physical
  frame algebra as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
open scoped TensorLinear

section
noncomputable section

open Filter Set
open scoped Topology ContDiff FastInstances

structure Arena where
  t : ℝ
  p : V 4
  edge : Edge Base
  g : Pack Bulk
  m : V 4 → Mat 4 4
  can : Canonical t edge g
  fr : Framed t p g m

namespace Arena

variable (b : Arena)

abbrev ok := Fits b.t b.p

def Soft (f : Bulk) := ∀ ⦃y⦄, b.ok y → ContDiffAt ℝ ∞ f y

def algebra : Subalgebra ℝ ({y // b.ok y} → ℝ) where
  carrier := {x | ∃ f : Bulk, b.Soft f ∧ x = fun y => f y.1}
  algebraMap_mem' c := ⟨_, fun _ _ => contDiffAt_const (c := c), rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,j,rfl⟩
    exact ⟨f+g, fun _ p => (h p).add (j p), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,j,rfl⟩
    exact ⟨f*g, fun _ p => (h p).mul (j p), rfl⟩

def A : Type := b.algebra

instance : CommRing b.A := inferInstanceAs (CommRing b.algebra)
instance : Algebra ℝ b.A := inferInstanceAs (Algebra ℝ b.algebra)

def eval {y} (h : b.ok y) : b.A →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ _ ⟨y,h⟩).comp b.algebra.val

def reg {f} (h : b.Soft f) : b.A := ⟨fun y => f y.1, f, h, rfl⟩

variable {b}

lemma ext {x z : b.A} (h : ∀ ⦃y⦄ (hy : b.ok y), b.eval hy x = b.eval hy z) : x = z :=
  Subtype.ext (funext fun y => h y.2)

structure Models (x : b.A) (f : Bulk) : Prop where
  soft : b.Soft f
  val ⦃y⦄ (hy : b.ok y) : b.eval hy x = f y

lemma models_reg {f} (h : b.Soft f) : Models (b.reg h) f := ⟨h, fun _ _ => rfl⟩

lemma exists_models (x : b.A) : ∃ f, Models x f := by
  obtain ⟨f,h,r⟩ := x.2
  exact ⟨f, h, fun y hy => congrFun r ⟨y,hy⟩⟩

def rep (x : b.A) : Bulk := (exists_models x).choose
lemma models (x : b.A) : Models x (rep x) := (exists_models x).choose_spec

variable {x z : b.A} {f g : Bulk} {y : Y}

lemma Models.eq (h : Models x f) (j : Models z g) (e : ∀ ⦃y⦄, b.ok y → f y = g y) : x = z :=
  ext fun _ hy => by rw [h.val, j.val, e hy]

lemma Models.real (b : Arena) (c) : Models (algebraMap ℝ b.A c) (algebraMap ℝ Bulk c) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => rfl⟩

lemma Models.add (h : Models x f) (j : Models z g) : Models (x+z) (f+g) :=
  ⟨fun _ p => (h.soft p).add (j.soft p), fun _ _ => by rw [map_add, h.val, j.val]; rfl⟩

lemma Models.mul (h : Models x f) (j : Models z g) : Models (x*z) (f*g) :=
  ⟨fun _ p => (h.soft p).mul (j.soft p), fun _ _ => by rw [map_mul, h.val, j.val]; rfl⟩

lemma Models.diff (h : Models x f) (p : b.ok y) : DifferentiableAt ℝ f y :=
  (h.soft p).differentiableAt (by simp)

/-! ## Tangent derivations -/

structure Tang (d : Y → Y) (b : Arena) : Prop where
  cd : ContDiff ℝ ∞ d
  path {y : Y} : b.ok y → ∃ c : ℝ → Y, c 0 = y ∧ HasDerivAt c (d y) 0 ∧ ∀ᶠ t in 𝓝 0, b.ok (c t)

def df (d : Y → Y) (f : Bulk) : Bulk := fun y => fderiv ℝ f y (d y)

namespace Tang

variable {d : Y → Y} (q : Tang d b)

include q in
lemma smooth (h : b.Soft f) : b.Soft (df d f) :=
  fun _ hy => ((h hy).fderiv_right le_rfl).clm_apply q.cd.contDiffAt

def act (x : b.A) := b.reg (q.smooth (models x).soft)

lemma models_act (h : Models x f) : Models (q.act x) (df d f) := by
  refine ⟨q.smooth h.soft, fun y p => ?_⟩
  obtain ⟨c,e,hc,hp⟩ := q.path p
  have t := (models x).diff p |>.hasFDerivAt.comp_hasDerivAt_of_eq _ hc e.symm
  have s := (h.diff p).hasFDerivAt.comp_hasDerivAt_of_eq _ hc e.symm
  refine t.unique (s.congr_of_eventuallyEq ?_)
  exact hp.mono fun _ a => ((models x).val a).symm.trans (h.val a)

lemma act_mul (x z) : q.act (x*z) = q.act x*z + x*q.act z := by
  obtain ⟨f,h⟩ := exists_models x
  obtain ⟨g,j⟩ := exists_models z
  apply (q.models_act (h.mul j)).eq (((q.models_act h).mul j).add (h.mul (q.models_act j)))
  intro y p
  simp [df, fderiv_mul (h.diff p) (j.diff p)]
  ring

def diff : Diff b.A where
  toFun := q.act
  prod := q.act_mul
  map_add' x z := by
    obtain ⟨f,h⟩ := exists_models x
    obtain ⟨g,j⟩ := exists_models z
    apply (q.models_act (h.add j)).eq ((q.models_act h).add (q.models_act j))
    intro y p
    rw [df, fderiv_add (h.diff p) (j.diff p)]
    rfl
  map_smul' c x := by
    have h : q.act (algebraMap ℝ b.A c) = 0 := ext fun _ p => by
      rw [map_zero, (q.models_act (Models.real b c)).val p]
      change fderiv ℝ (fun _ => c) _ _ = _
      simp
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, q.act_mul, h, zero_mul, zero_add]

lemma models_df (h : Models x f) : Models (q.diff x) (df d f) := q.models_act h

end Tang

variable (b)

/-- Points away from scri. -/
abbrev Interior := { y : Y // b.ok y ∧ y.v ≠ 0 }
def atInt (i : b.Interior) := b.eval i.2.1

variable {b}

lemma Tang.tangent {d : Y → Y} (q : Tang d b) : Tangent b.atInt q.diff := by
  classical
  refine .path fun i => ?_
  obtain ⟨c,e,hc,hp⟩ := q.path i.2.1
  let C (t) : b.Interior := if h : b.ok (c t) ∧ (c t).v ≠ 0 then ⟨_,h⟩ else i
  have he : ∀ᶠ t in 𝓝 0, (C t).1 = c t := by
    have hv : ∀ᶠ t in 𝓝 0, (c t).v ≠ 0 := hc.continuousAt.snd.eventually_ne (by rw [e]; exact i.2.2)
    exact (hp.and hv).mono fun _ h => by dsimp only [C]; rw [dite_eq_left h]
  refine ⟨C, Subtype.ext (he.self_of_nhds.trans e), fun x => ?_⟩
  obtain ⟨f,h⟩ := exists_models x
  rw [atInt, (q.models_df h).val i.2.1]
  refine ((h.diff i.2.1).hasFDerivAt.comp_hasDerivAt_of_eq _ hc e.symm).congr_of_eventuallyEq ?_
  exact he.mono fun t ht => (h.val (C t).2.1).trans (congrArg f ht)

variable {d d' : Y → Y}

lemma comm_eval (q : Tang d b) (r : Tang d' b)
    (h : Models x f) (p : b.ok y) :
    b.eval p (q.diff (r.diff x) - r.diff (q.diff x)) =
      fderiv ℝ f y (fderiv ℝ d' y (d y) - fderiv ℝ d y (d' y)) := by
  rw [map_sub, (q.models_df (r.models_df h)).val, (r.models_df (q.models_df h)).val]
  exact (VectorField.fderiv_apply_lieBracket (h.soft p)
    (by simp)
    (r.cd.differentiable (by simp) _) (q.cd.differentiable (by simp) _)).symm

lemma commute (q : Tang d b) (r : Tang d' b)
    (he : ∀ y, fderiv ℝ d' y (d y) = fderiv ℝ d y (d' y)) (x) :
    q.diff (r.diff x) = r.diff (q.diff x) := sub_eq_zero.mp <|
  ext fun _ p => by rw [comm_eval _ _ (models x) p, he, sub_self, map_zero, map_zero]

/-! ## Sections -/

structure Stable (a : Y → Y) (b : Arena) : Prop where
  cd : ContDiff ℝ ∞ a
  ok ⦃u⦄ : b.ok u → b.ok (a u)

namespace Stable

variable {a : Y → Y} (s : Stable a b)

include s in
lemma soft (h : b.Soft f) : b.Soft (f ∘ a) :=
  fun _ p => (h (s.ok p)).comp _ s.cd.contDiffAt

def go (x : b.A) := b.reg (s.soft (models x).soft)

lemma go_val (p : b.ok y) (x) : b.eval p (s.go x) = b.eval (s.ok p) x :=
  ((models x).val _).symm

def cut : b.A →ₐ[ℝ] b.A where
  toFun := s.go
  map_mul' _ _ := ext fun _ _ => by rw [go_val, map_mul, map_mul, go_val, go_val]
  map_add' _ _ := ext fun _ _ => by rw [go_val, map_add, map_add, go_val, go_val]
  map_one' := ext fun _ _ => by rw [go_val, map_one, map_one]
  map_zero' := ext fun _ _ => by rw [go_val, map_zero, map_zero]
  commutes' _ := ext fun _ _ => by rw [go_val]; rfl

lemma val (p : b.ok y) (x) : b.eval p (s.cut x) = b.eval (s.ok p) x := s.go_val p x

lemma mdl (h : Models x f) : Models (s.cut x) (f ∘ a) :=
  ⟨s.soft h.soft, fun _ _ => (s.val _ _).trans (h.val _)⟩

lemma commute (q : Tang d b) (he : ∀ y, fderiv ℝ a y (d y) = d (a y)) (x) :
    s.cut (q.diff x) = q.diff (s.cut x) := by
  obtain ⟨f,h⟩ := exists_models x
  apply (s.mdl (q.models_df h)).eq (q.models_df (s.mdl h))
  intro y p
  simp only [Function.comp_apply, df, fderiv_comp y (h.diff (s.ok p))
    (s.cd.differentiable (by simp) _), ContinuousLinearMap.comp_apply, he]

end Stable

structure Track (b : Arena) where
  s : Set ℝ
  dir : Y
  here : Y → ℝ
  line : Y → ℝ → Y
  here_mem ⦃y₀⦄ : b.ok y₀ → here y₀ ∈ s
  zero : 0 ∈ s
  op : IsOpen s
  conn : IsPreconnected s
  eq (y₀) : line y₀ (here y₀) = y₀
  ok ⦃y₀ t⦄ : b.ok y₀ → t ∈ s → b.ok (line y₀ t)
  der (y₀ t) : HasDerivAt (line y₀) dir t
  cd : ContDiff ℝ ∞ (fun y₀ => line y₀ 0)

namespace Track

variable (s : Track b)

lemma stable : Stable (fun y => s.line y 0) b :=
  ⟨s.cd, fun _ p => s.ok p s.zero⟩

lemma tang : Tang (fun _ => s.dir) b := by
  refine ⟨contDiff_const, fun {y} p => ?_⟩
  have h := (hasDerivAt_id' (0 : ℝ)).add_const (s.here y)
  refine ⟨_, ?_, ((s.der y _).scomp _ h).congr_deriv (one_smul ..), ?_⟩
  · simp [s.eq]
  · exact (h.continuousAt.eventually (s.op.mem_nhds (by simpa using s.here_mem p))).mono
      fun _ a => s.ok p a

lemma const (hd : s.tang.diff x = 0) (h0 : s.stable.cut x = 0) : x = 0 := by
  obtain ⟨f,h⟩ := exists_models x
  refine Eq.trans (h.eq (s.stable.mdl h) (fun y p => ?_)) h0
  have hy {t} (ht : t ∈ s.s) : HasDerivAt (f ∘ s.line y) 0 t := by
    refine ((h.diff (s.ok p ht)).hasFDerivAt.comp_hasDerivAt _ (s.der y t)).congr_deriv ?_
    exact ((s.tang.models_df h).val (s.ok p ht)).symm.trans (by rw [hd, map_zero])
  have he := s.op.is_const_of_deriv_eq_zero s.conn
    (fun _ a => (hy a).differentiableAt.differentiableWithinAt)
    (fun _ a => (hy a).deriv) (s.here_mem p) s.zero
  simpa only [Function.comp_apply, s.eq] using he

end Track

variable (b)

def time : Track b where
  s := Iio b.t
  dir := ((1, 0), 0)
  here := Y.u
  line y t := ((t, y.frame, y.par), y.v)
  here_mem _ p := p.box.1.1
  zero := b.can.pos
  op := isOpen_Iio
  conn := isPreconnected_Iio
  eq _ := rfl
  ok _ _ p a := ⟨⟨⟨a, p.box.1.2⟩, p.box.2⟩, p.valid, p.par⟩
  der y t :=
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y.1.2)).prodMk (hasDerivAt_const t y.v)
  cd := (contDiff_const.prodMk (Y.cd_frame.prodMk Y.cd_par)).prodMk Y.cd_v

def depth : Track b where
  s := Ioo (-(2/3)) (2/3)
  dir := (0, 1)
  here := Y.v
  line y t := (y.1,t)
  here_mem _ p := abs_lt.mp p.box.2
  zero := ⟨by norm_num, by norm_num⟩
  op := isOpen_Ioo
  conn := isPreconnected_Ioo
  eq _ := rfl
  ok _ _ p a := ⟨⟨p.box.1, abs_lt.mpr a⟩, p.valid, p.par⟩
  der y t := (hasDerivAt_const t y.1).prodMk (hasDerivAt_id' t)
  cd := contDiff_fst.prodMk contDiff_const

variable {b}

lemma int_ext (h : ∀ i, b.atInt i x = b.atInt i z) : x = z := by
  obtain ⟨f,hf⟩ := exists_models x
  obtain ⟨g,hg⟩ := exists_models z
  refine hf.eq hg fun y p => ?_
  have e {w} (q : b.ok w) (n : w.v ≠ 0) : f w = g w := by
    rw [← hf.val q, ← hg.val q]
    exact h ⟨_, q, n⟩
  by_cases n : y.v ≠ 0
  · exact e p n
  have hc : Tendsto (b.depth.line y) (𝓝[≠] y.v) (𝓝 y) :=
    (b.depth.der y y.v).continuousAt.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hf.soft p).continuousAt.tendsto.comp hc)
    ((hg.soft p).continuousAt.tendsto.comp hc) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (b.depth.op.mem_nhds (b.depth.here_mem p))] with t ht tt
  exact e (b.depth.ok p tt) (ne_of_mem_of_not_mem ht (by simp [not_ne_iff.mp n]))

/-! ## Great circle motion -/

def tilt (R : Fr) (i : Fin 2) (t : ℝ) : Fr :=
  Fin.cons (Real.cos t • R 0 + Real.sin t • R i.succ)
    (fun j => if i = j then Real.cos t • R i.succ - Real.sin t • R 0 else R j.succ)

lemma tilt_zero (R i) : tilt R i 0 = R := by
  funext k
  cases k using Fin.cases with
  | zero => simp [tilt]
  | succ j => by_cases h : i = j <;> simp [tilt, h]

lemma tilt_valid {R : Fr} (h : R.Valid) (i t) : (tilt R i t).Valid := by
  have rev (j : Fin 2) : R j.succ ⬝ᵥ R 0 = 0 := by rw [dotProduct_comm, h.head]
  have hh : R 0 ⬝ᵥ R 0 = 1 := h 0 0
  refine .mk ?_ (fun j => ?_) (fun j k => ?_)
  all_goals
    simp only [tilt, Fin.cons_zero, Fin.cons_succ]
    try split_ifs <;> subst_vars
    all_goals
      simp [add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
        dotProduct_smul, h.head, h.dot_screen, rd, *,
        show ∀ j k : Fin 2, k ≠ j → ¬j = k from fun _ _ => Ne.symm]
      <;> nlinarith [Real.sin_sq_add_cos_sq t]

lemma tilt_deriv (R i) : HasDerivAt (tilt R i) (frAng R i) 0 := by
  refine hasDerivAt_pi.mpr fun j => ?_
  have c := Real.hasDerivAt_cos 0
  have s := Real.hasDerivAt_sin 0
  cases j using Fin.cases with
  | zero =>
    simpa [tilt, frAng_head] using
      (c.smul_const (R 0)).fun_add (s.smul_const (R i.succ))
  | succ j =>
    by_cases h : i = j
    · simpa [tilt, frAng_screen, rd, h] using
        (c.smul_const (R i.succ)).fun_sub (s.smul_const (R 0))
    · simpa [tilt, frAng_screen, rd, h] using hasDerivAt_const (0 : ℝ) (R j.succ)

def changeFrame (y : Y) (R : Fr) : Y := ((y.u, R, y.par), y.v)

lemma change_deriv (y : Y) {f : ℝ → Fr} {R : Fr} (h : HasDerivAt f R 0) :
    HasDerivAt (fun r => changeFrame y (f r)) ((0, R, 0), 0) 0 :=
  ((hasDerivAt_const (0 : ℝ) y.u).prodMk (h.prodMk (hasDerivAt_const (0 : ℝ) y.par))).prodMk
    (hasDerivAt_const (0 : ℝ) y.v)

lemma change_ok (p : b.ok y) {R : Fr} (h : R.Valid) : b.ok (changeFrame y R) :=
  ⟨⟨⟨p.box.1.1, h.norm_lt, p.box.1.2.2⟩, p.box.2⟩, h, p.par⟩

lemma angular (b : Arena) (i) : Tang (Y.ray i) b := by
  refine ⟨Y.cd_ray _, fun {y} p => ⟨fun r => changeFrame y (tilt y.frame i r),
    by dsimp only; rw [tilt_zero]; rfl, ?_,
    .of_forall fun r => change_ok p (tilt_valid p.valid i r)⟩⟩
  exact change_deriv y (tilt_deriv ..)

/-! ## Concrete stage -/

def radius (b : Arena) := b.reg (fun _ _ => Y.cd_v.contDiffAt)

lemma eval_radius (p : b.ok y) : b.eval p b.radius = y.v := rfl

lemma eval_d_radius (q : Tang d b) (p : b.ok y) :
    b.eval p (q.diff b.radius) = (d y).v := by
  have h : Models b.radius Y.v := models_reg _
  rw [(q.models_df h).val p, df]
  exact DFunLike.congr_fun (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).fderiv _

lemma df_ray (i y z) : fderiv ℝ (Y.ray i) y z = Y.ray i z :=
  DFunLike.congr_fun (Y.rayL i).toContinuousLinearMap.hasFDerivAt.fderiv _

lemma df_scri (b : Arena) (y z) :
    fderiv ℝ (fun w => b.depth.line w 0) y z = (z.1, 0) :=
  DFunLike.congr_fun
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk (hasFDerivAt_const (0 : ℝ) y)).fderiv z

lemma comm_ray {k : Y} (q : Tang (fun _ => k) b) (hk : k.frame = 0) (i) (x) :
    q.diff ((b.angular i).diff x) = (b.angular i).diff (q.diff x) := by
  refine commute _ _ (fun y => ?_) x
  rw [df_ray, fderiv_fun_const]
  change ((0, frAng k.frame i, 0), 0) = (0 : Y)
  rw [hk, show frAng 0 i = 0 from map_zero (frAngL i)]
  rfl

instance (b : Arena) : Stage b.A where
  v := b.radius
  R := b.depth.tang.diff
  U := b.time.tang.diff
  D i := (b.angular i).diff
  c0 := b.depth.stable.cut
  start := b.time.stable.cut
  c0_v := ext fun _ _ => by rw [Stable.val, map_zero]; rfl
  R_v := ext fun _ _ => by rw [eval_d_radius, map_one]; rfl
  U_v := ext fun _ _ => by rw [eval_d_radius, map_zero]; rfl
  D_v i := ext fun _ _ => by rw [eval_d_radius, map_zero]; rfl
  RU := commute _ _ (by simp)
  RD x i := comm_ray _ rfl i x
  UD x i := comm_ray _ rfl i x
  c0_U := Stable.commute _ _ (fun _ => df_scri ..)
  c0_D _ := Stable.commute _ _ (fun _ => df_scri ..)
  radial := b.depth.const
  time := b.time.const
  cancel h := int_ext fun i => by
    have e := congrArg (b.atInt i) h
    rw [map_mul, map_mul] at e
    exact mul_left_cancel₀ i.2.2 e

open Stage

lemma eval_v (p : b.ok y) : b.eval p v = y.v := rfl

lemma Models.v (b : Arena) : Models (v : b.A) Y.v :=
  models_reg (fun _ _ => Y.cd_v.contDiffAt)

lemma Models.dv (h : Models x f) : Models (R x) (dv f) :=
  b.depth.tang.models_df h

lemma Models.dt (h : Models x f) : Models (U x) (dt' f) :=
  b.time.tang.models_df h

lemma Models.ang (h : Models x f) (i) : Models (D i x) (ang f i) :=
  (b.angular i).models_df h

lemma transfer (b : Arena) : AngRel rd (Models (b := b)) :=
  .of_id (Models.real b) (fun _ _ _ _ => Models.add)
    (fun _ _ _ _ => Models.mul) (fun _ _ => Models.ang)

lemma Models.neg (h : Models x f) : Models (-x) (-f) := b.transfer.lin.neg h

lemma Models.sub (h : Models x f) (j : Models z g) : Models (x-z) (f-g) :=
  b.transfer.lin.sub h j

lemma Models.P (h : Models x f) : Models (P x) (Cassette.P f) := by
  rw [P_apply]
  exact ((Models.v b).mul h.dv).neg

lemma Models.c0 (h : Models x f) (p : b.ok y) :
    b.eval p (c0 x) = f (y.1,0) := (b.depth.stable.mdl h).val p

lemma Models.c1 (h : Models x f) (p : b.ok y) :
    b.eval p (c1 x) = Cassette.dv f (y.1,0) := h.dv.c0 p

lemma Models.c2 (h : Models x f) (p : b.ok y) :
    b.eval p (c2 x) = Cassette.dv (Cassette.dv f) (y.1,0) / 2 := by
  rw [c2_def, map_mul, h.dv.dv.c0]
  change (1/2:ℝ) * _ = _
  ring

lemma Models.exact1 (h : Models x f) (he : ∀ ⦃y⦄, b.ok y → linearAt y f) : Exact1 x := by
  rintro ⟨a,c⟩
  exact ext fun y p => by rw [h.val, he p, ← h.c0 p, ← h.c1 p, a, c, map_zero, mul_zero, add_zero]

lemma Models.exact2 (h : Models x f) (he : ∀ ⦃y⦄, b.ok y → quadraticAt y f) : Exact2 x := by
  rintro ⟨⟨a,c⟩,d⟩
  exact ext fun y p => by
    rw [h.val, he p, ← h.c0 p, ← h.c1 p, ← h.c2 p, a, c, d, map_zero, mul_zero, mul_zero,
      add_zero, add_zero]

/-! ## Transfer for the edge -/

structure Based (x : b.A) (g : Base) : Prop where
  cd : ContDiff ℝ ∞ g
  val ⦃y₀⦄ (p : b.ok y₀) : b.eval p x = g y₀.1

variable {g₀ g₁ g₂ : Base} {z₀ z₁ z₂ : b.A}

lemma Based.models (h : Based x g₀) : Models x (liftBase g₀) :=
  ⟨fun _ _ => (h.cd.comp contDiff_fst).contDiffAt, fun _ p => h.val p⟩

lemma Based.der (q : Tang d b) (h : Based x g₀) (p : b.ok y) :
    b.eval p (q.diff x) = fderiv ℝ g₀ y.1 (d y).1 := by
  rw [(q.models_df h.models).val, df, show liftBase g₀ = g₀ ∘ Prod.fst from rfl,
    fderiv_comp _ (h.cd.differentiable (by simp) _) differentiableAt_fst,
    hasFDerivAt_fst.fderiv]
  rfl

lemma Based.dt (h : Based x g₀) (p : b.ok y) : b.eval p (U x) = dt g₀ y.1 :=
  h.der b.time.tang p

lemma based_transfer (b : Arena) : AngRel rd (Based (b := b)) := by
  refine .of_id (fun _ => ⟨contDiff_const, fun _ _ => rfl⟩)
    (fun _ _ _ _ h j => ⟨h.cd.add j.cd, fun _ _ => by rw [map_add, h.val, j.val]; rfl⟩)
    (fun _ _ _ _ h j => ⟨h.cd.mul j.cd, fun _ _ => by rw [map_mul, h.val, j.val]; rfl⟩)
    (fun _ _ h i => ⟨X.cd_ang h.cd i, fun _ => h.der (b.angular i)⟩)

lemma Models.jet1 (h : Models x f) (hz₀ : Based z₀ g₀) (hz₁ : Based z₁ g₁)
    (he : ∀ ⦃y⦄, b.ok y → Line f y.1 (g₀ y.1) (g₁ y.1)) : Jet1 x z₀ z₁ :=
  ⟨ext fun _ p => by rw [h.c0, hz₀.val, (he p).val],
   ext fun _ p => by rw [h.c1, hz₁.val, (he p).d1]⟩

lemma Models.jet2 (h : Models x f) (hz₀ : Based z₀ g₀) (hz₁ : Based z₁ g₁)
    (hz₂ : Based z₂ g₂) (he : ∀ ⦃y⦄, b.ok y → Quad f y.1 (g₀ y.1) (g₁ y.1) (g₂ y.1)) :
    Jet2 x z₀ z₁ z₂ :=
  ⟨h.jet1 hz₀ hz₁ fun _ p => (he p).toLine,
   ext fun _ p => by rw [h.c2, hz₂.val, (he p).d2]; ring⟩

variable (b)

def base {g₀ : Base} (h : ContDiff ℝ ∞ g₀) :=
  b.reg (fun _ _ => (h.comp contDiff_fst).contDiffAt)

lemma based {g₀ : Base} (h : ContDiff ℝ ∞ g₀) : Based (b.base h) g₀ :=
  ⟨h, fun _ _ => rfl⟩

/-! ## The Bondi data here -/

lemma smooth (p : b.ok y) : SmoothPack b.g y := b.can.smooth p.box

def s : Scene b.A where
  H i j := b.reg (fun _ p => (b.smooth p).H i j)
  b := b.reg (fun _ p => (b.smooth p).b)
  E := b.reg (fun _ p => (b.smooth p).E)
  z i := b.reg (fun _ p => (b.smooth p).z i)
  Q i := b.reg (fun _ p => (b.smooth p).Q i)
  y := b.reg (fun _ p => (b.smooth p).y_)
  T i j := b.reg (fun _ p => (b.smooth p).T i j)
  e := {
    C i j := b.base (b.can.smoothC i j)
    t i j := b.base (b.can.smoothT i j)
    n := b.base (b.can.smoothN)
    j i := b.base (b.can.smoothJ i) }
  a := b.reg (fun _ p => (b.smooth p).b.neg.exp)

lemma mH (i j) : Models (b.s.H i j) (b.g.H i j) :=
  models_reg (fun _ p => (b.smooth p).H i j)

lemma mb : Models (b.s.b) (b.g.b) :=
  models_reg (fun _ p => (b.smooth p).b)

lemma mE : Models (b.s.E) (b.g.E) :=
  models_reg (fun _ p => (b.smooth p).E)

lemma mz (i) : Models (b.s.z i) (b.g.z i) :=
  models_reg (fun _ p => (b.smooth p).z i)

lemma mQ (i) : Models (b.s.Q i) (b.g.Q i) :=
  models_reg (fun _ p => (b.smooth p).Q i)

lemma my : Models (b.s.y) (b.g.y) :=
  models_reg (fun _ p => (b.smooth p).y_)

lemma mT (i j) : Models (b.s.T i j) (b.g.T i j) :=
  models_reg (fun _ p => (b.smooth p).T i j)

lemma ma : Models b.s.a (fun y => Real.exp (-b.g.b y)) :=
  models_reg (fun _ p => (b.smooth p).b.neg.exp)

lemma mC (i j) : Based (b.s.e.C i j) (b.edge.C i j) :=
  b.based (b.can.smoothC i j)

lemma mt (i j) : Based (b.s.e.t i j) (b.edge.t i j) :=
  b.based (b.can.smoothT i j)

lemma mn : Based (b.s.e.n) (b.edge.n) :=
  b.based (b.can.smoothN)

lemma mj (i) : Based (b.s.e.j i) (b.edge.j i) :=
  b.based (b.can.smoothJ i)

open scoped LoomFast

section
variable {α β : Type} [AddCommGroup α] [Module ℝ α] {r : α → β → Prop}

lemma tie {i : Row α} {j : Row β} :
    (∀ k, r (i k) (j k)) → rowsRel rd r i j := rowsRel_rd.mpr

lemma knot {i : Two α} {j : Two β} (h : ∀ k l, r (i k l) (j k l)) :
    rowsRel rd (rowsRel rd r) i j := tie fun k => tie (h k)

lemma free {i : Row α} {j : Row β} :
    rowsRel rd r i j → ∀ k, r (i k) (j k) := rowsRel_rd.mp

lemma loose {i : Two α} {j : Two β} (h : rowsRel rd (rowsRel rd r) i j) (k l) :
    r (i k l) (j k l) := free (free h k) l

end

lemma mEdge : Edge.Match rd Based b.s.e b.edge :=
  ⟨knot b.mC, knot b.mt, b.mn, tie b.mj⟩

lemma mc (i) : Based (b.s.e.c i) (b.edge.c i) :=
  free (b.based_transfer.littleC b.mEdge.C_) i

lemma mS (i j) : Models (b.s.S i j) (b.g.S i j) :=
  Models.mul b.transfer.half (b.mH i j).P

lemma mF : Models b.s.F b.g.F :=
  b.transfer.packF (tie b.mQ) b.my

lemma mW : rowsRel rd Models b.s.W b.g.W :=
  b.transfer.tors b.mb (tie b.mz)

lemma law (p : b.ok y) : Law b.edge y.1 :=
  b.can.law p.box.1 p.valid

lemma low (p : b.ok y) : Low b.edge b.g y.1 := b.can.low p.box.1

lemma high (p : b.ok y) : High b.g y := b.can.high p.box

lemma da (q : Tang d b) :
    q.diff b.s.a = -(q.diff b.s.b * b.s.a) := by
  refine ext fun y p => ?_
  rw [map_neg, map_mul, (q.models_df b.mb).val, (q.models_df b.ma).val, b.ma.val]
  rw [df, (b.mb.diff p).hasFDerivAt.fun_neg.exp.fderiv, df]
  simp
  ring

lemma eval_rd (i j) (p : b.ok y) : b.eval p (rd i j) = rd i j := by
  unfold rd
  split <;> simp

lemma based_rd (i j) : Based (rd i j : b.A) (fun _ => rd i j) :=
  ⟨contDiff_const, fun _ => b.eval_rd i j⟩

lemma sync : b.s.Sync := by
  have A := b.based_transfer
  have B := b.transfer
  have H := knot b.mH
  have S := knot b.mS
  exact {
    sym i j := ext fun _ p => by rw [(b.mC i j).val, (b.mC j i).val, (b.law p).symm]
    trace := ext fun _ p => by
      rw [sumD, map_add, map_zero, (b.mC ..).val, (b.mC ..).val]
      exact (b.law p).trace
    news i j := ext fun _ p => by
      rw [map_mul, map_ofNat, (b.mC ..).dt, (b.mt ..).val, (b.law p).news]
    mass := ext fun _ p => by rw [b.mn.dt, (b.law p).mass, (A.rhsMass b.mEdge.t).val]
    spin i := ext fun _ p => by rw [(b.mj i).dt, (b.law p).spin, (free (A.rhsJ b.mEdge) i).val]
    lowH i j := (b.mH i j).jet2 (b.based_rd i j) (b.mC i j) (loose (A.H2 b.mEdge) i j)
      fun _ p => (b.low p).H i j
    lowB := b.mb.jet2 A.zero A.zero (A.b2 b.mEdge) fun _ p => (b.low p).b
    lowE := b.mE.jet2 A.one A.zero (A.b2 b.mEdge) fun _ p => (b.low p).E
    lowZ i := (b.mz i).jet2 A.zero (b.mc i) (b.mj i) fun _ p => (b.low p).z i
    lowQ i := (b.mQ i).jet1 A.zero (A.lin.neg (b.mc i)) fun _ p => (b.low p).Q i
    lowY := b.my.jet1 (A.lin.neg A.half) b.mn fun _ p => (b.low p).y
    lowT i j := (b.mT i j).jet1 (b.mt i j) (loose (A.T1 b.mEdge) i j)
      fun _ p => (b.low p).T i j
    highH i j :=
      ((b.mH i j).dt.sub
        ((Models.v b).mul (loose (B.rhsH H S (tie b.mQ) b.mF (knot b.mT)) i j))).exact2
          fun _ p => (b.high p).H i j
    highB := (b.mb.P.sub (B.rhsB H S)).exact2 fun _ p => (b.high p).b
    highE := (b.mE.P.sub (b.mE.mul (B.rhsB H S))).exact2 fun _ p => (b.high p).E
    highZ i :=
      (((b.mz i).P.add (B.mul B.two (b.mz i))).sub (free (B.rhsZ H S b.mb) i)).exact2
        fun _ p => (b.high p).z i
    highQ i :=
      (((b.mQ i).P.sub (b.mQ i)).sub (free (B.rhsQ H b.mE (tie b.mz) b.mW) i)).exact1
        fun _ p => (b.high p).Q i
    highY := ((b.my.P.add b.my).sub (B.rhsY H b.mE b.mW)).exact1 fun _ p => (b.high p).y_
    highT i j :=
      ((b.mT i j).P.sub (loose (B.rhsT H S b.mE b.my b.mW (knot b.mT)) i j)).exact1
        fun _ p => (b.high p).T i j
    startH i j := ext fun _ p => by
      rw [eval_rd]
      exact ((b.time.stable.mdl (b.mH i j)).val p).trans
        ((b.can.still (b.time.stable.ok p).box le_rfl).H i j)
    a0 := ext fun _ p => by rw [map_one, b.ma.c0, (b.low p).b.val, neg_zero, Real.exp_zero]
    aR := b.da b.depth.tang
    aU := b.da b.time.tang
    aD i := b.da (b.angular i)
  }

/-! ## Projected frame

`bar` is the compact frame here; `row` the projected physical frame.
-/

def bar (y : Y) : Vct (V 4) :=
  cells ((- Real.exp (-b.g.b y)) • tv y.frame)
    (tu + (y.v ^ 2 * b.g.F y) • tv y.frame +
      y.v • (b.g.Q 0 y • leg y 0 + b.g.Q 1 y • leg y 1))
    (leg y)

def factor (y : Y) : Vct ℝ := cells (y.v^2) 1 (fun _ => y.v)

def point (i : Fin 4) : b.A :=
  b.reg (fun _ _ => (contDiff_pi.mp cd_project i).contDiffAt)

lemma mpoint (i) : Models (b.point i) (fun y => project y i) :=
  models_reg (fun _ _ => (contDiff_pi.mp cd_project i).contDiffAt)

lemma point_der (q : Tang d b) (i) (p : b.ok y) :
    b.eval p (q.diff (b.point i)) = fderiv ℝ project y (d y) i := by
  rw [(q.models_df (b.mpoint i)).val p, df]
  exact DFunLike.congr_fun
    ((hasFDerivAt_apply i _).comp y
      ((cd_project (k := ∞)).differentiable (by simp) y).hasFDerivAt).fderiv _

lemma point_R (p : b.ok y) (i) :
    b.eval p (R (b.point i)) = tv y.frame i :=
  (b.point_der b.depth.tang i p).trans (congrFun (df_project_v y) i)

lemma point_U (p : b.ok y) (i) : b.eval p (U (b.point i)) = tu i :=
  (b.point_der b.time.tang i p).trans (congrFun (df_project_u y) i)

lemma point_D (p : b.ok y) (j i) : b.eval p (D j (b.point i)) = leg y j i :=
  (b.point_der (b.angular j) i p).trans (congrFun (df_project_ray y j) i)

abbrev w := b.s.wing.web
abbrev row := b.w.rows b.point

lemma eval_row (p : b.ok y) (a i) :
    b.eval p (b.row a i) = factor y a * b.bar y a i := by
  cases a using cases4 <;>
    simp only [row, Web.rows, w, Wing.web_table, Scene.plate, bar, factor,
      cells_L, cells_N, cells_E, Scene.incoming_apply, Diff.smul_apply, P_apply, Scene.θ,
      Fin.sum_univ_two, map_add, map_sub, map_mul, map_neg, eval_v, point_R, point_U,
      point_D, b.ma.val, b.mF.val, (b.mQ _).val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  all_goals ring

lemma tan (a) : Tangent b.atInt (b.w.d a) := by
  have p : Tangent b.atInt P := .smul _ b.depth.tang.tangent
  have d (i) : Tangent b.atInt (D i) := (b.angular i).tangent
  cases a using cases4
  · exact .smul _ p
  · exact .add b.time.tang.tangent (.smul _ (.add (.add (.smul _ (d 0)) (.smul _ (d 1)))
      (.smul _ p)))
  · exact .smul _ (d _)

/-! ## Vertical bracket on these columns -/

def rot (t : ℝ) : Two ℝ :=
  ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]

lemma rot_zero : rot 0 = rd := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [rot, rd]

lemma rot_ok (t) : OrthB (rot t) := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rot, mm, outer, innerR_eq, flp, rd]
  all_goals linarith [Real.sin_sq_add_cos_sq t]

def roll (y : Y) (t : ℝ) := changeFrame y (turn (rot t) y.frame)

lemma roll_zero (y) : roll y 0 = y := by rw [roll, rot_zero, turn_rd]; rfl

lemma roll_ok (p : b.ok y) (t) : b.ok (roll y t) :=
  change_ok p (p.valid.turn_valid (rot_ok t))

lemma roll_match (p : b.ok y) (t) :
    Pack.MatchAt (rot t) y (roll y t) b.g b.g :=
  b.can.turn _ (rot_ok t) _ _ _ _ p.box p.valid

lemma turn_deriv (R : Fr) : HasDerivAt (fun t => turn (rot t) R)
    (frAng (frAng R 0) 1 - frAng (frAng R 1) 0) 0 := by
  refine hasDerivAt_pi.mpr fun k => ?_
  cases k using Fin.cases with
  | zero =>
    simp only [turn_head, Pi.sub_apply, frAng_head, frAng_screen]
    simpa [rd] using hasDerivAt_const (0 : ℝ) (R 0)
  | succ i =>
    have s := Real.hasDerivAt_sin 0
    have c := Real.hasDerivAt_cos 0
    simp only [turn_screen, Pi.sub_apply, frAng_screen, frAng_head]
    fin_cases i
    · simpa [rot, rd] using (c.smul_const (R 1)).fun_add (s.smul_const (R 2))
    · simpa [rot, rd] using (s.fun_neg.smul_const (R 1)).fun_add (c.smul_const (R 2))

lemma roll_deriv (y) : HasDerivAt (roll y)
    (Y.ray 1 (Y.ray 0 y) - Y.ray 0 (Y.ray 1 y)) 0 := by
  simp only [Y.ray, X.ray, Prod.mk_sub_mk, sub_self]
  exact change_deriv y (turn_deriv _)

lemma twist_deriv (p : b.ok y) (x) :
    HasDerivAt (fun t => b.eval (b.roll_ok p t) x) (b.eval p (twist 0 1 x)) 0 := by
  obtain ⟨f,h⟩ := exists_models x
  have e := comm_eval (b.angular 0) (b.angular 1) h p
  rw [df_ray, df_ray] at e
  simp_rw [h.val]
  exact ((h.diff p).hasFDerivAt.comp_hasDerivAt_of_eq _ (roll_deriv y)
    (roll_zero y).symm).congr_deriv e.symm

lemma inverse (p : b.ok y) : Real.exp (-b.g.b y) * b.g.E y = 1 := by
  have h := congrArg (b.eval p) b.sync.inverse
  rwa [map_mul, b.ma.val, b.mE.val, map_one] at h

lemma roll_leg (y t i) :
    leg (roll y t) i = (rot t) 0 i • leg y 0 + (rot t) 1 i • leg y 1 := by
  apply same_vec
  · simp [leg]
  rw [sp_add, sp_smul, sp_smul, leg, leg, leg, sp_tx, sp_tx, sp_tx]
  change (1 + y.v) • turn (rot t) y.frame i.succ = _
  rw [turn_screen, smul_add, smul_comm (1 + y.v), smul_comm (1 + y.v)]
  rfl

lemma roll_L (p : b.ok y) (t) : b.bar (roll y t) L = b.bar y L := by
  have h := b.inverse (b.roll_ok p t)
  rw [← (b.roll_match p t).E] at h
  have j : b.g.E y * Real.exp (-b.g.b y) = 1 := by rw [mul_comm]; exact b.inverse p
  rw [bar, bar, cells_L, cells_L, left_inv_eq_right_inv h j]
  rfl

lemma roll_mix (p : b.ok y) (t) :
    (b.g.Q 0 (roll y t) • leg (roll y t) 0 + b.g.Q 1 (roll y t) • leg (roll y t) 1) =
      b.g.Q 0 y • leg y 0 + b.g.Q 1 y • leg y 1 := by
  rw [roll_leg, roll_leg, ← (b.roll_match p t).Q, ← (b.roll_match p t).Q]
  funext i
  simp [rot]
  tensor_linear [Real.sin_sq_add_cos_sq t]

lemma roll_N (p : b.ok y) (t) : b.bar (roll y t) N = b.bar y N := by
  rw [bar, bar, cells_N, cells_N, ← (b.roll_match p t).F, b.roll_mix p]
  rfl

lemma vert (a c x) :
    b.w.vert a c x = b.s.turn a c 0 1 * twist 0 1 x := by
  rw [b.sync.vert, Scene.turn]
  simp only [Fin.sum_univ_two, twist]
  ring

lemma twist_zero (x)
    (h : ∀ ⦃y⦄ (p : b.ok y) t, b.eval (b.roll_ok p t) x = b.eval p x) :
    twist 0 1 x = 0 := by
  refine ext fun y p => ?_
  have j := b.twist_deriv p x
  rw [funext (h p)] at j
  rw [map_zero]
  exact j.unique (hasDerivAt_const _ _)

lemma torsion (a c i) : b.w.vert a c (b.point i) = 0 := by
  rw [vert, b.twist_zero _ (fun _ _ _ => rfl), mul_zero]

lemma twist_L (i) : twist 0 1 (b.row L i) = 0 :=
  b.twist_zero _ fun _ p t => by rw [eval_row, eval_row, b.roll_L p]; rfl

lemma twist_N (i) : twist 0 1 (b.row N i) = 0 :=
  b.twist_zero _ fun _ p t => by rw [eval_row, eval_row, b.roll_N p]; rfl

lemma roll_E (p : b.ok y) (t j i) :
    b.eval (b.roll_ok p t) (b.row (E j) i) =
      rot t 0 j * b.eval p (b.row (E 0) i) + rot t 1 j * b.eval p (b.row (E 1) i) := by
  simp only [eval_row, factor, bar, cells_E]
  rw [roll_leg, show (roll y t).v = y.v from rfl]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma twist_E (i) :
    twist 0 1 (b.row (E 0) i) = b.row (E 1) i ∧
    twist 0 1 (b.row (E 1) i) = -b.row (E 0) i := by
  have c := Real.hasDerivAt_cos 0
  have s := Real.hasDerivAt_sin 0
  constructor
  · refine ext fun y p => (b.twist_deriv p _).unique ?_
    simp_rw [b.roll_E p]
    exact ((c.mul_const _).add (s.mul_const _)).congr_deriv (by simp)
  · refine ext fun y p => (b.twist_deriv p _).unique ?_
    simp_rw [b.roll_E p]
    exact ((s.neg.mul_const _).add (c.mul_const _)).congr_deriv (by simp)

lemma rotation (a c d i) :
    b.w.vert a c (b.row d i) = ∑ k, b.w.rot a c d k * b.row k i := by
  rw [vert, sum4, Fin.sum_univ_two]
  cases d using cases4 <;>
    simp only [w, Wing.web_table, Scene.plate, blocks, cells_L, cells_N, cells_E,
      Pi.zero_apply, twist_L, twist_N, zero_mul, mul_zero, zero_add]
  rename_i j
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  all_goals
    simp only [twist_E, Scene.turn]
    ring

end Arena
end
end

section
noncomputable section

open Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise

/-! ## Lorentz signature of the null matrix -/

section

variable {H : Two ℝ}

lemma null_bil (x : V 4) : bil (Matrix.of (nullMat H)) x x =
    -2*x L*x N + ∑ i, ∑ j, H i j * x (E i) * x (E j) := by
  simp only [bil, Matrix.mulVec, dotProduct, sum4, Matrix.of_apply,
    nullMat, blocks, cells_L, cells_N, cells_E, Pi.zero_apply]
  tensor_linear

lemma Surface.head (h : Surface H) : H 0 0 ≠ 0 := by
  have d := h.det
  rw [det_formula, h.symm 0 1] at d
  intro e
  rw [e, zero_mul] at d
  nlinarith only [d]

lemma Surface.lorentz (h : Surface H) (hp : 0 < H 0 0) : Lorentz (Matrix.of (nullMat H)) := by
  let p : V 4 := cells 1 1 0
  refine SpacelikeKer.lorentz (p := p) ?ker
    (Matrix.IsSymm.ext fun i j => nullMat_symm h.symm ..) ⟨p, ?neg⟩
  case neg => simp [null_bil, p, cells_L, cells_N, cells_E]
  case ker =>
    intro x hx hn
    have s : x L + x N = 0 := by
      simpa [dotProduct, sum4, p, cells_L, cells_N, cells_E] using hx
    rw [null_bil, show x N = -x L by linarith only [s]]
    have d := h.det
    rw [det_formula, h.symm 0 1] at d
    rw [← mul_pos_iff_of_pos_left hp]
    have e : H 0 0 * (-2*x L*-x L + ∑ i, ∑ j, H i j * x (E i) * x (E j)) =
        2*H 0 0 * (x L)^2 + (H 0 0 * x (E 0) + H 1 0 * x (E 1))^2 + x (E 1)^2 := by
      simp only [Fin.sum_univ_two, h.symm 0 1]
      linear_combination x (E 1)^2 * d
    rw [e]
    by_cases a : x L = 0
    · by_cases c : x (E 1) = 0
      · have f : x (E 0) ≠ 0 := by
          intro z
          apply hn
          funext i; cases i using cases4
          · exact a
          · change x N = 0; linarith only [a, s]
          · rename_i i; fin_cases i; exact z; exact c
        rw [c, mul_zero, add_zero]; positivity
      · positivity
    · positivity

end

namespace Arena

variable (b : Arena) {y : Y} {z : V 4}

lemma surface (p : b.ok y) : Surface (b.g.hereH y) where
  symm i j := by
    have h := congrArg (b.eval p) (b.sync.Hsym i j)
    rw [(b.mH ..).val, (b.mH ..).val] at h
    exact h
  det := by
    have h := congrArg (b.eval p) b.sync.surface.det
    simp only [det_formula, map_sub, map_mul, map_one, (b.mH _ _).val] at h
    rw [det_formula]
    exact h

lemma positive (p : b.ok y) : 0 < b.g.E y :=
  pos_of_mul_pos_right (by rw [b.inverse p]; exact one_pos) (Real.exp_pos _).le

lemma head (p : b.ok y) : 0 < b.g.hereH y 0 0 := by
  by_contra! hn
  let f := b.g.H 0 0 ∘ b.depth.line y
  have c : ContinuousOn f b.depth.s := fun t ht =>
    (((b.smooth (b.depth.ok p ht)).H 0 0).continuousAt.comp
      (b.depth.der y t).continuousAt).continuousWithinAt
  have h : 0 ≤ f 0 := by
    have k : f 0 = 1 := ((b.low p).H 0 0).val
    rw [k]; exact zero_le_one
  obtain ⟨t,ht,e⟩ := b.depth.conn.intermediate_value
    (b.depth.here_mem p) b.depth.zero c ⟨hn,h⟩
  exact (b.surface (b.depth.ok p ht)).head e

/-! ## Compact frame -/

lemma bar_time (y a) : b.bar y a 0 = cells 0 1 0 a := by
  cases a using cases4 <;> simp [bar, cells_L, cells_N, cells_E, tv, tu, leg]

lemma bar_radial (p : b.ok y) (a) :
    radial y.frame (b.bar y a) =
      cells (-Real.exp (-b.g.b y)) (y.v ^ 2 * b.g.F y) 0 a := by
  have a' (x z) : radial y.frame (x+z) = radial y.frame x + radial y.frame z := by
    simp [radial, sp_add, dotProduct_add]
  have m (c : ℝ) (x) : radial y.frame (c • x) = c * radial y.frame x := by
    simp [radial, sp_smul, dotProduct_smul]
  cases a using cases4 <;>
    simp [bar, cells_L, cells_N, cells_E, -neg_smul, a', m, radial_tu, radial_tv p.valid,
      radial_leg p.valid]

lemma bar_slip (p : b.ok y) (a) :
    slip y (b.g.hereQ y) (b.bar y a) = cells 0 0 rd a := by
  cases a using cases4 <;>
    simp only [bar, cells_L, cells_N, cells_E, slip_smul, slip_add, slip_tv p.valid,
      slip_tu, slip_leg p.valid p.pos.ne', smul_zero, add_zero]
  funext i
  fin_cases i <;> simp [Pack.hereQ, rd]

lemma compact_bil (p : b.ok y) (a c) :
    bil (b.m (project y)) (b.bar y a) (b.bar y c) = nullMat (b.g.hereH y) a c := by
  have z (x : Row ℝ) : innerR 0 x = 0 := by rw [innerR_comm, innerR_zero]
  rw [b.fr.pair p, Pack.pair, blanket]
  simp only [b.bar_slip p, b.bar_time, b.bar_radial p]
  cases a using cases4 <;> cases c using cases4 <;>
    simp [nullMat, blocks, cells_L, cells_N, cells_E, z, rd_innerR, mv_rd, flp, mv_zero,
      innerR_zero, -mul_eq_zero]
  all_goals tensor_linear [b.inverse p]

lemma compact_gram (p : b.ok y) :
    Gram (Matrix.of (b.bar y)) (b.m (project y))
      (Matrix.of (nullMat (b.g.hereH y))) (Matrix.of (nullMat (adjB (b.g.hereH y)))) where
  pull := by
    tensor_linear unfolding [bil] [b.compact_bil p]
  inv := by
    ext i j
    rw [Matrix.one_apply]
    exact (b.surface p).null_inv i j

lemma lorentz (hz : z ∈ strip b.t) : Lorentz (b.m z) := by
  obtain ⟨y,p,rfl⟩ := exists_fits hz b.fr.norm_lt
  have h : Lorentz (pull (b.m (project y)) (Matrix.of (b.bar y))ᵀ) := by
    rw [pull, Matrix.transpose_transpose, ← (b.compact_gram p).pull]
    exact (b.surface p).lorentz (b.head p)
  exact (lorentz_pull_iff.mp h).1

open Coord

lemma met (hz : z ∈ strip b.t) : IsMetricAt ∞ b.m z :=
  ⟨b.fr.smooth hz, ((open_strip _).eventually_mem hz).mono fun _ hx => (b.lorentz hx).isSymm,
    (b.lorentz hz).det_ne⟩

/-! ## Physical metric -/

abbrev phys := Align.endPhys b.m

lemma phys_eq (hv : Align.v z ≠ 0) :
    ∀ᶠ x in 𝓝 z, b.m x = Align.v x ^ 2 • b.phys x :=
  (Align.continuous_v.continuousAt.eventually_ne hv).mono fun _ h =>
    (smul_inv_smul₀ (pow_ne_zero _ h) _).symm

lemma loc_at (i) : loc (b.atInt i) b.point = project i.1 := rfl

lemma at_ne (i : b.Interior) : Align.v (project i.1) ≠ 0 := i.2.1.project_v.symm ▸ i.2.2

lemma eval_g (p : b.ok y) (a c) :
    b.eval p (b.w.g a c) = nullMat (b.g.hereH y) a c := by
  cases a using cases4 <;> cases c using cases4 <;>
    simp only [w, Wing.web_table, Scene.plate, nullMat, blocks, cells_L, cells_N, cells_E,
      Pi.zero_apply, map_zero, map_neg, map_one]
  exact (b.mH ..).val p

lemma factor_g (y a c) :
    factor y a * factor y c * nullMat (b.g.hereH y) a c =
      y.v ^ 2 * nullMat (b.g.hereH y) a c := by
  cases a using cases4 <;> cases c using cases4 <;>
    simp [factor, nullMat, blocks, cells_L, cells_N, cells_E, pow_two]

variable [Align.EndAPI]

lemma v_cd (hz : z ∈ strip b.t) : ContDiffAt ℝ ∞ Align.v z :=
  Align.EndAPI.smooth_v (strip_rad hz)

lemma phys_met (hz : z ∈ strip b.t) (hv : Align.v z ≠ 0) : IsMetricAt 3 b.phys z :=
  ⟨((((b.v_cd hz).pow 2).inv (pow_ne_zero _ hv)).smul (b.fr.smooth hz)).of_le (by decide),
    ((b.met hz).eventually_isSymm).mono fun _ hx => hx.smul _,
    ((b.lorentz hz).smul (inv_pos.mpr (sq_pos_of_ne_zero hv))).det_ne⟩

lemma projects : b.w.Projects b.point b.atInt b.phys where
  toFits := b.sync.fits.fits
  dense := int_ext
  met i := b.phys_met i.2.1.mem (b.at_ne i)
  tan := b.tan
  torsion := b.torsion
  rotation := b.rotation
  gram := by
    rintro ⟨y,p,n⟩ a c
    rw [b.loc_at]
    change b.eval p (b.w.g a c) = ∑ i, ∑ j,
      b.phys (project y) i j * b.eval p (b.row a i) * b.eval p (b.row c j)
    simp only [b.eval_g p, b.eval_row p, phys, Align.endPhys, p.project_v, Matrix.smul_apply,
      smul_eq_mul]
    tensor_linear unfolding [bil] [b.compact_bil p a c, b.factor_g y a c,
      inv_mul_cancel₀ (pow_ne_zero 2 n)]

variable [CurvatureAPI]

lemma wing_sound : b.s.wing.Sound :=
  ⟨b.sync.fits, b.projects.sound⟩

lemma ricci_zero (hz : z ∈ strip b.t) (hv : Align.v z ≠ 0) : ricci b.phys z = 0 := by
  obtain ⟨y,p,rfl⟩ := exists_fits hz b.fr.norm_lt
  rw [p.project_v] at hv
  exact b.projects.vacuum ⟨y,p,hv⟩ (b.sync.vacuum b.wing_sound)

lemma weyl_riemann [ConformalAPI] (hz : z ∈ strip b.t) (hv : Align.v z ≠ 0) :
    weyl b.m z = Align.v z ^ 2 • riemann b.phys z := by
  have hc : IsMetricAt 2 b.m z := (b.met hz).of_le (by decide)
  have hp := (b.phys_met hz hv).of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have hr := b.ricci_zero hz hv
  have hs := (hp.schouten_eq_iff 0).mpr (by simpa only [zero_smul] using hr)
  rw [zero_div, zero_smul] at hs
  rw [ConformalAPI.conformal_weyl hc hp ((b.v_cd hz).of_le (by decide)) hv (b.phys_eq hv)]
  rw [weyl, hs, kulkarni_zero, sub_zero]

end Arena

/-! ## Weyl algebra

A Weyl tensor in a null frame, with N in its kernel, vanishes if one screen
block W(E,L,L,E) vanishes.
-/

lemma screen_pairs (f : Fin 4 → Fin 4 → ℝ) (sk : ∀ i j, f i j = -f j i)
    (hn : ∀ a, f N a = 0) (line : ∀ i, f (E i) L = 0)
    (both : ∀ i j, f (E i) (E j) = 0) (i j) : f i j = 0 := by
  have h : f L L = 0 := by linarith only [sk L L]
  cases i using cases4 <;> cases j using cases4 <;>
    first | assumption | apply hn | apply line | apply both
          | rw [sk, hn, neg_zero]
          | rw [sk, line, neg_zero]

lemma weyl_zero {H : Two ℝ} (h : Surface H)
    (w : T4 4)
    (left : ∀ a b c d, w a b c d = -w b a c d)
    (pair : ∀ a b c d, w a b c d = w c d a b)
    (trace : ∀ b d, ∑ a, ∑ c, w a b c d * nullMat (adjB H) a c = 0)
    (kernel : ∀ b c d, w N b c d = 0)
    (ray : ∀ i j, w (E i) L L (E j) = 0) :
    w = 0 := by
  have right (a b c d) : w a b c d = -w a b d c := by rw [pair, left, pair]
  have k (a b d) : w a b N d = 0 := by rw [pair, kernel]
  have zero (i j l d) : w (E i) (E j) (E l) d = 0 := by
    have tr (b) : ∑ a, ∑ c, w (E a) b (E c) d * adjB H a c = 0 := by
      simpa [sum4, nullMat, blocks, cells_E, cells_L, cells_N, kernel, k] using trace b d
    refine (h.skew (fun a b c => w (E a) (E b) (E c) d) (fun _ _ _ => left ..) i j l).trans ?_
    simp only [tr, zero_mul, sub_self]
  funext a b c d
  refine screen_pairs (fun a b => w a b c d) (fun _ _ => left ..) (fun _ => kernel ..)
    (fun i => ?_) (fun i j => ?_) a b
  · refine screen_pairs _ (right _ _) (k _ _) (fun j => ?_) (fun j l => ?_) c d
    · rw [right, ray, neg_zero]
    · rw [pair, zero]
  · exact screen_pairs _ (right _ _) (k _ _) (fun _ => zero ..) (fun _ _ => zero ..) c d

def shift (w : T4 4) (r : Mat 4 4) : T4 4 :=
  fun a b c d => ∑ i, ∑ j, ∑ k, ∑ l, w i j k l * r a i * r b j * r c k * r d l

lemma shift_detects {w : T4 4} {r : Mat 4 4} (hr : r⁻¹ * r = 1)
    (hz : shift w r = 0) : w = 0 := by
  calc
    w = shift (shift w r) r⁻¹ := by tensor_linear unfolding [shift] [hr]
    _ = 0 := by rw [hz]; tensor_linear unfolding [shift]

namespace Arena
open Coord

variable (b : Arena) {y : Y}

/-- Compact Weyl in compact frame. -/
def W (y : Y) : T4 4 := shift (weyl b.m (project y)) (Matrix.of (b.bar y))

lemma bar_cd (p : b.ok y) (a) :
    ContDiffAt ℝ ∞ (fun y => b.bar y a) y := by
  have hv := Y.cd_v.contDiffAt (n := ∞) (x := y)
  have tv := (cd_tv.comp Y.cd_frame).contDiffAt (n := ∞) (x := y)
  have f := b.smooth p
  cases a using cases4
  · exact f.b.neg.exp.neg.smul tv
  · exact (contDiffAt_const.add (((hv.pow 2).mul f.F).smul tv)).add
      (hv.smul (((f.Q 0).smul (cd_leg 0).contDiffAt).add ((f.Q 1).smul (cd_leg 1).contDiffAt)))
  · exact (cd_leg _).contDiffAt

lemma soft_W (a c d e) : b.Soft (fun y => b.W y a c d e) := by
  intro y p
  have h := ((b.met p.mem).weyl_contDiffAt (s := ∞) (by decide)).comp y cd_project.contDiffAt
  simp only [contDiffAt_pi] at h
  have r (i j) := contDiffAt_pi.mp (b.bar_cd p i) j
  simp only [W, shift, Matrix.of_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
      ((((h i j k l).mul (r a i)).mul (r c j)).mul (r d k)).mul (r e l)

variable [Align.EndAPI] [CurvatureAPI]

/-- At scri the ray block vanishes. -/
lemma ray [ConformalAPI] (p : b.ok y) (hy : y.v = 0) (i j) :
    b.W y (E j) L L (E i) = 0 := by
  have h := models_reg (b.soft_W (E j) L L (E i))
  have z := h.c0 p
  rw [show (y.1, (0 : ℝ)) = y by rw [← hy]] at z
  rw [← z, b.sync.ray_scri (i := i) (j := j) _, map_zero]
  apply int_ext
  rintro ⟨x,q,n⟩
  rw [b.projects.lo_pull ⟨x,q,n⟩ L (E i) L (E j)]
  have er (a c) :
      evMatrix (b.atInt ⟨x,q,n⟩) b.row a c = factor x a * b.bar x a c :=
    b.eval_row q a c
  change b.eval q _ = _
  rw [map_mul, map_pow, eval_v, h.val, W,
    b.weyl_riemann q.mem (by rwa [q.project_v]), q.project_v, b.loc_at]
  simp only [er, factor, cells_E, cells_L]
  tensor_linear unfolding [shift]

omit [CurvatureAPI] in
lemma normal (p : b.ok y) (hy : y.v = 0) :
    gradUp b.m Align.v (project y) = b.bar y N := by
  have hr (a) :
      fderiv ℝ Align.v (project y) (b.bar y a) =
        bil (b.m (project y)) (b.bar y a) (b.bar y N) := by
    have hb : b.g.b y = 0 := by
      exact (show (y.1, (0 : ℝ)) = y by rw [← hy]) ▸ (b.low p).b.val
    rw [b.compact_bil p, Align.EndAPI.fderiv_v (strip_rad p.mem), p.project_dir,
      ← radial, b.bar_radial p, hb, hy]
    cases a using cases4 <;>
      simp [cells_L, cells_N, cells_E, nullMat, blocks]
  apply sub_eq_zero.mp
  funext i
  exact (b.compact_gram p).detects _ (fun a => by
    simp_rw [fderiv_apply_eq_sum_pd] at hr
    tensor_linear unfolding [bil]
      [hr a, (b.met p.mem).lower_gradUp Align.v, (b.met p.mem).isSymm.apply]) i

omit [Align.EndAPI] [CurvatureAPI] in
lemma extend {f : V 4 → ℝ}
    (c : ∀ z ∈ strip b.t, ContDiffAt ℝ ∞ f z)
    (h : ∀ z ∈ strip b.t, Align.v z ≠ 0 → f z = 0)
    (p : b.ok y) : f (project y) = 0 := by
  have h0 : b.reg (fun _ q => (c _ q.mem).comp _ cd_project.contDiffAt) = 0 :=
    int_ext fun i => (h _ i.2.1.mem (b.at_ne i)).trans (map_zero (b.atInt i)).symm
  exact (congrArg (b.eval p) h0).trans (map_zero _)

lemma einstein {z} (hz : z ∈ strip b.t) (hv : Align.v z ≠ 0) :
    EinsteinScaleAt b.m Align.v (scaleSlot b.m Align.v 0) z :=
  ((b.met hz).of_le (by decide)).einsteinScaleAt
    ((b.phys_met hz hv).of_le (by decide)) ((b.v_cd hz).of_le (by decide)) hv
    (b.phys_eq hv)
    (by
      filter_upwards [(open_strip _).eventually_mem hz,
        Align.continuous_v.continuousAt.eventually_ne hv] with x hx hn
      rw [zero_smul, b.ricci_zero hx hn])

variable [BianchiAPI]

lemma kernel (p : b.ok y) (hy : y.v = 0) (j k l) : b.W y N j k l = 0 := by
  have kern (r s t) :
      ∑ i, weyl b.m (project y) i r s t * b.bar y N i = 0 := by
    let f z := Align.v z * cotton b.m z r s t -
      ∑ i, weyl b.m z i r s t * gradUp b.m Align.v z i
    have h : f (project y) = 0 := b.extend
      (fun z hz => by
        have cv := b.v_cd hz
        have cg := (b.met hz).gradUp_contDiffAt cv
        have cc := (b.met hz).cotton_contDiffAt (t := ∞) (by decide)
        have cw := (b.met hz).weyl_contDiffAt (s := ∞) (by decide)
        simp only [contDiffAt_pi] at cg cc cw
        exact (cv.mul (cc r s t)).sub (ContDiffAt.sum fun i _ => (cw i r s t).mul (cg i)))
      (fun z hz hn => sub_eq_zero.mpr ((b.einstein hz hn).cotton_eq ..)) p
    simpa only [f, p.project_v, hy, zero_mul, zero_sub, neg_eq_zero, b.normal p hy] using h
  tensor_linear unfolding [W, shift] [kern]

variable [ConformalAPI]

lemma scri (p : b.ok y) (hy : y.v = 0) : weyl b.m (project y) = 0 := by
  have h := (b.met p.mem).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  apply shift_detects (b.compact_gram p).fr
  refine weyl_zero (b.surface p) (b.W y) ?_ ?_ ?_ (b.kernel p hy)
    (fun i j => b.ray p hy j i)
  · tensor_linear unfolding [W, shift] [h.weyl_skew_left]
  · tensor_linear unfolding [W, shift] [h.weyl_swap]
  · tensor_linear unfolding [W, shift]
      [(b.compact_gram p).inverse, h.isSymm.inv.apply, h.trace_weyl]

lemma sound : Sound b.t b.p b.g b.m where
  pos := b.positive
  lorentz := b.lorentz
  ricci := b.ricci_zero
  weyl hz hv := by
    obtain ⟨y,p,rfl⟩ := exists_fits hz b.fr.norm_lt
    exact b.scri p (p.project_v.symm.trans hv)

end Arena

theorem ricAPI [Align.EndAPI] [CurvatureAPI] [ConformalAPI] [BianchiAPI] : RicAPI where
  sound c f := Arena.sound ⟨_, _, _, _, _, c, f⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Cassette.Ric.ricAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric
