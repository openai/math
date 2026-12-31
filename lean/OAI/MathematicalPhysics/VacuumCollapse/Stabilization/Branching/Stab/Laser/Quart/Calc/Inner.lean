module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc.Calc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini.PalatiniGeom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc

/-!
# The inner column equations

Part of the laser computation ([V, K5/K6]). Smooth expansions on the inner
spacetime, differentiated also in a variation parameter. We express the
columns in the spacetime complex differential algebra with variation.
We pass from the physical Palatini equations to the inner column equations
in that algebra, and derive the interaction identities to third order.
Then we deduce these equations from `Quart.Match` in the station variables
(`inner`); also derive the polarization dictionary.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart.Calc

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.EAlg.Palatini SmoothBranching.Stab.Laser.Columns _root_.Filter Finset
open scoped SmoothBranching.FastInstances Topology _root_.ContDiff

abbrev Space := Var (Sm 4)

/-- Spacetime derivatives with variation. -/
def sd : Diff4 Space := varDiff Sm.diffOp

theorem sd_comm : Commuting sd :=
  Commuting.var Sm.diffOp_comm

theorem part_sd (i : Ix) (j : Bool) (a : Space) :
    part j (sd i a) = Sm.diffOp i (part j a) :=
  part_varDiff ..

local notation "X" => V 4
abbrev Tile := (ℝ × ℝ) × X

variable {I J K : Type}

theorem part_const (r : ℝ) (j : Bool) (x : X) :
    part j (algebraMap ℝ Space r) x = if j then 0 else r := by
  cases j <;> rfl

attribute [local irreducible] sd Sm.toFun

/-! ## Spacetime columns -/

def Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Tile → E) : Prop :=
  ∀ x, ContDiffAt ℝ ∞ F (0,x)

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : Tile → E}

lemma Smooth.cut (h : Smooth F) (x : X) :
    ContDiffAt ℝ ∞ (fun p => F (p,x)) 0 :=
  (h x).fun_comp (f := fun p => (p,x)) 0 (contDiffAt_id.prodMk contDiffAt_const)

lemma Smooth.col (h : Smooth F) (j : Bool) (n : ℕ) :
    ContDiff ℝ ∞ (column F j n) :=
  contDiff_iff_contDiffAt.mpr fun x => column_cd (h x)

lemma Smooth.comp (h : Smooth F) {g : E → G}
    (hg : ∀ x, ContDiffAt ℝ ∞ g (F (0,x))) :
    Smooth (fun z => g (F z)) :=
  fun x => (hg x).fun_comp _ (h x)

/-- Spatial or temporal partial derivative at fixed parameters. -/
def op (i : Ix) (F : Tile → E) : Tile → E :=
  fun z => pd i (fun x => F (z.1,x)) z.2

lemma Smooth.op (h : Smooth F) (i : Ix) :
    Smooth (op i F) := by
  intro x
  exact (ContDiffAt.fderiv (f := fun z : Tile => fun y => F (z.1,y))
    ((h x).fun_comp (f := fun z : Tile × X => (z.1.1,z.2)) _
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd
    (by simp)).clm_apply contDiffAt_const

def db (F : Tile → E) : Tile → E :=
  fun z => deriv (fun b => F ((b,z.1.2),z.2)) z.1.1

lemma Smooth.db (h : Smooth F) :
    Smooth (db F) := by
  intro x
  exact (ContDiffAt.fderiv (f := fun z : Tile => fun b => F ((b,z.1.2),z.2))
    ((h x).fun_comp (f := fun z : Tile × ℝ => ((z.2,z.1.1.2),z.1.2)) _
      ((contDiffAt_snd.prodMk contDiffAt_fst.fst.snd).prodMk contDiffAt_fst.snd))
    contDiffAt_fst.fst (by simp)).clm_apply contDiffAt_const

end

structure Series (f : Tile → ℝ) (a : ℕ → Space) : Prop where
  smooth : Smooth f
  eqn (j : Bool) (n : ℕ) (x : X) :
    part j (a n) x = column f j n x

section

variable {f g : Tile → ℝ} {a b : ℕ → Space}

set_option backward.isDefEq.respectTransparency.types false in
lemma Smooth.series (h : Smooth f) : ∃ a, Series f a := by
  let a : ℕ → Space := fun n => withVar fun j =>
    Sm.make (fun x => (column f j n x : ℝ)) (Complex.ofRealCLM.contDiff.comp (h.col j n))
  refine ⟨a, h, fun j n x => ?_⟩
  simp only [a, part_withVar, Sm.make_apply]

namespace Series

lemma congr (h : Series f a) (e : ∀ x, g =ᶠ[𝓝 (0,x)] f) :
    Series g a where
  smooth x := (h.smooth x).congr_of_eventuallyEq (e x)
  eqn j n x := by
    rw [h.eqn]
    exact congrArg _ (jetCol_congr ((tendsto_id.prodMk_nhds
      tendsto_const_nhds).eventually (e x).symm))

lemma uniq (h : Series f a) (k : Series f b) (n : ℕ) : a n = b n :=
  var_ext fun _ => Sm.ext fun _ => by rw [h.eqn, k.eqn]

lemma zero : Series (fun _ => 0) (fun _ => 0) where
  smooth _ := contDiffAt_const
  eqn _ _ _ := by simp [column, jetCol_const]

lemma eq_zero (h : Series f a) (e : ∀ x, f =ᶠ[𝓝 (0,x)] (fun _ => 0)) (n : ℕ) :
    a n = 0 :=
  h.uniq (zero.congr e) _

lemma add (h : Series f a) (k : Series g b) :
    Series (fun z => f z + g z) (fun n => a n + b n) where
  smooth x := (h.smooth x).add (k.smooth x)
  eqn j n x := by
    rw [map_add, Sm.add_apply, h.eqn, k.eqn]
    simp only [column, jetCol_add (h.smooth.cut x) (k.smooth.cut x), Complex.ofReal_add]

lemma smul (h : Series f a) (r : ℝ) :
    Series (fun z => r • f z) (fun n => r • a n) where
  smooth x := contDiffAt_const.mul (h.smooth x)
  eqn j n x := by
    rw [map_smul, Sm.smul_apply, h.eqn, Complex.real_smul, ← Complex.ofReal_mul]
    exact congrArg _ (jetCol_clm (r • ContinuousLinearMap.id ℝ _) (h.smooth.cut x)).symm

lemma neg (h : Series f a) : Series (fun z => -f z) (fun n => -(a n)) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sub (h : Series f a) (k : Series g b) :
    Series (fun z => f z - g z) (fun n => a n - b n) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma sum (s : Finset I) {f : I → Tile → ℝ} {a : I → ℕ → Space}
    (h : ∀ i, Series (f i) (a i)) :
    Series (fun z => ∑ i ∈ s, f i z) (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [sum_empty]
      exact zero
  | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact (h i).add ih

end Series

def conv (a b : ℕ → Space) (n : ℕ) : Space :=
  ∑ p ∈ antidiagonal n, a p.1 * b p.2

lemma Series.mul (h : Series f a) (k : Series g b) :
    Series (fun z => f z * g z) (conv a b) where
  smooth x := (h.smooth x).mul (k.smooth x)
  eqn j n x := by
    simp only [conv, map_sum, Sm.sum_apply]
    have he : column (fun z => f z * g z) j n x =
        ∑ p ∈ antidiagonal n, tangent (· * ·)
          (fun i => column f i p.1 x) (fun i => column g i p.2 x) j :=
      jetCol_bilinear (.mul ℝ ℝ) (h.smooth.cut x) (k.smooth.cut x)
    rw [he, Complex.ofReal_sum]
    refine sum_congr rfl fun _ _ => ?_
    cases j <;> simp only [base_mul, var_mul, tangent, Sm.add_apply, Sm.mul_apply, h.eqn, k.eqn,
      Complex.ofReal_add, Complex.ofReal_mul]
    rw [add_comm]

lemma Series.op (h : Series f a) (i : Ix) :
    Series (op i f) (fun n => sd i (a n)) where
  smooth := h.smooth.op i
  eqn j n x := by
    rw [part_sd, Sm.diffOp_apply]
    have e : (part j (a n)).toFun = fun y => Complex.ofRealCLM (column f j n y) :=
      funext fun _ => h.eqn ..
    rw [e, pd_clm_comp Complex.ofRealCLM ((h.smooth.col j n).differentiable (by decide) x),
      column_pd (h.smooth x)]
    rfl

lemma Series.db (h : Series f a) :
    Series (db f) (fun n => ((n : ℝ)+1) • a (n+1)) where
  smooth := h.smooth.db
  eqn j n x := by
    rw [map_smul, Sm.smul_apply, h.eqn, Complex.real_smul, ← Complex.ofReal_mul]
    exact congrArg _ (jetCol_deriv (h.smooth.cut x)).symm

lemma conv_head (m n : ℕ) (hn : n ≤ m) (hb : ∀ i, i < m → b i = 0) :
    conv a b n = a 0 * b n := by
  rw [conv, sum_eq_single (0,n)]
  · rintro ⟨i,j⟩ h hne
    simp only [mem_antidiagonal] at h
    simp only [ne_eq, Prod.mk.injEq] at hne
    show a i * b j = 0
    rw [hb j (by omega), mul_zero]
  · simp

end

/-! ## Arrays and fiber maps -/

def Table (U : Tile → I → ℝ) (u : ℕ → I → Space) : Prop :=
  ∀ i, Series (fun z => U z i) (fun n => u n i)

variable {U U' : Tile → I → ℝ} {u u' : ℕ → I → Space}

lemma Smooth.table [Fintype I] (h : Smooth U) : ∃ u, Table U u := by
  have hs : ∀ i, Smooth (fun z => U z i) :=
    fun i x => contDiffAt_pi.mp (h x) i
  choose s h using fun i => (hs i).series
  exact ⟨fun n i => s i n, h⟩

namespace Table

lemma smooth [Fintype I] (h : Table U u) : Smooth U :=
  fun x => contDiffAt_pi.mpr fun i => (h i).smooth x

lemma eqn [Fintype I] (h : Table U u) (j : Bool) (n : ℕ) (x : X) (i : I) :
    part j (u n i) x = column U j n x i :=
  ((h i).eqn ..).trans (congrArg _ (jetCol_clm (n := n) (j := j)
    (.proj i : (I → ℝ) →L[ℝ] ℝ) (h.smooth.cut x)))

lemma add (h : Table U u) (k : Table U' u') :
    Table (fun z => U z + U' z) (fun n => u n + u' n) :=
  fun i => (h i).add (k i)

lemma sub (h : Table U u) (k : Table U' u') :
    Table (fun z => U z - U' z) (fun n => u n - u' n) :=
  fun i => (h i).sub (k i)

lemma neg (h : Table U u) :
    Table (fun z => -U z) (fun n => -u n) :=
  fun i => (h i).neg

lemma eq_of (h : Table U u) (k : Table U' u')
    (e : ∀ x, U =ᶠ[𝓝 (0,x)] U') (n : ℕ) :
    u n = u' n :=
  funext fun i => (h i).uniq ((k i).congr
    (fun x => (e x).mono fun _ he => congrFun he i)) _

lemma bil [Fintype I] [Fintype J] {V : Tile → J → ℝ} {v : ℕ → J → Space}
    (h : Table U u) (k : Table V v) (B : K → I × J → ℝ) :
    Table (fun z => Palatini.bil B (U z) (V z))
      (fun n => ∑ p ∈ antidiagonal n, Palatini.bil B (u p.1) (v p.2)) := by
  intro l
  have t := Series.sum univ fun q : I × J => ((h q.1).mul (k q.2)).smul (B l q)
  refine (congrArg (Series _) ?_).mp t
  funext n
  simp only [conv, smul_sum, Finset.sum_apply, Palatini.bil, bil₀, lin₀]
  rw [sum_comm]

lemma apply_db [Fintype I] (h : Table U u) (i : I) :
    Series (fun z => db U z i) (fun n => ((n : ℝ)+1) • u (n+1) i) where
  smooth x := contDiffAt_pi.mp (h.smooth.db x) i
  eqn j n x := by
    rw [map_smul, Sm.smul_apply, h.eqn, Complex.real_smul, ← Complex.ofReal_mul]
    refine congrArg _ (Eq.symm ?_)
    refine (jetCol_clm (.proj i : (I → ℝ) →L[ℝ] ℝ)
      (h.smooth.db.cut x)).trans ?_
    unfold db
    rw [jetCol_deriv (h.smooth.cut x)]
    rfl

end Table

/-! ## Low columns after a smooth change of variables -/

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Constant base with no zeroth variation. -/
structure Based (F : Tile → E) (p : E) : Prop where
  smooth : Smooth F
  col (j : Bool) (x : X) : column F j 0 x = if j then 0 else p

variable {F : Tile → E} {p : E}

lemma Based.value (h : Based F p) (x : X) : F (0,x) = p := by
  simpa [column, jetCol_zero] using h.col false x

lemma Based.atBase (h : Based F p) {g : E → G}
    (hg : ContDiffAt ℝ ∞ g p) (x : X) :
    ContDiffAt ℝ ∞ g (F (0,x)) :=
  h.value x ▸ hg

lemma Based.comp (h : Based F p) {g : E → G}
    (hg : ContDiffAt ℝ ∞ g p) :
    Based (fun z => g (F z)) (g p) where
  smooth := h.smooth.comp (h.atBase hg)
  col j x := by
    cases j
    · simp [column, jetCol_zero, h.value]
    change jetCol 0 (fun q => g (F (q,x))) true = 0
    rw [jetCol_comp_true (h.smooth.cut x) (h.atBase hg x), Nat.antidiagonal_zero, sum_singleton]
    have hh : jetCol 0 (fun q => F (q,x)) true = 0 := h.col true x
    simp only [hh, map_zero]

end

lemma Series.base {f : Tile → ℝ} {a : ℕ → Space} (ha : Series f a)
    {r : ℝ} (hf : Based f r) :
    a 0 = algebraMap ℝ Space r :=
  var_ext fun j => Sm.ext fun _ => by
    rw [ha.eqn, hf.col, part_const]

lemma Table.base [Fintype I] (hu : Table U u) {p : I → ℝ} (hp : Based U p) (i : I) :
    u 0 i = algebraMap ℝ Space (p i) :=
  (hu i).base (hp.comp (ContinuousLinearMap.proj i).contDiff.contDiffAt)

lemma diff_near {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} {x : E} (hg : ContDiffAt ℝ ∞ g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
  ((hg.of_le (m := 1) (by decide)).eventually (by decide)).mono fun _ h =>
    h.differentiableAt (by decide)

section

variable [Fintype I] [DecidableEq I] {p : I → ℝ} {g : (I → ℝ) → ℝ}

/-- A scalar component and its series after a smooth change. -/
structure Change (U : Tile → I → ℝ) (p : I → ℝ) (u : ℕ → I → Space)
    (g : (I → ℝ) → ℝ) (a : ℕ → Space) : Prop where
  based : Based U p
  arr : Table U u
  cd : ContDiffAt ℝ ∞ g p
  series : Series (fun z => g (U z)) a

namespace Change

variable {a : ℕ → Space}

omit [DecidableEq I] in
lemma base (h : Change U p u g a) :
    a 0 = algebraMap ℝ Space (g p) :=
  h.series.base (h.based.comp h.cd)

private lemma child (h : Change U p u g a) (i : I) :
    ∃ b, Change U p u (pd i g) b := by
  have c : ContDiffAt ℝ ∞ (pd i g) p := h.cd.pd i (by simp)
  obtain ⟨b,hb⟩ := (h.based.comp c).smooth.series
  exact ⟨b, h.based, h.arr, c, hb⟩

private lemma db_eq (hp : Based U p) (cg : ContDiffAt ℝ ∞ g p) (x : X) :
    db (fun z => g (U z)) =ᶠ[𝓝 (0,x)] fun z => ∑ i, pd i g (U z) * db U z i := by
  have hu := hp.smooth x
  filter_upwards [diff_near hu, hu.continuousAt.eventually (diff_near (hp.atBase cg x))]
    with z hz dg
  have dz : DifferentiableAt ℝ (fun b => U ((b,z.1.2),z.2)) z.1.1 :=
    hz.comp (f := fun b => ((b,z.1.2),z.2)) _
      ((differentiableAt_id.prodMk (differentiableAt_const _)).prodMk (differentiableAt_const _))
  have d : db (fun w => g (U w)) z = fderiv ℝ g (U z) (db U z) :=
    (dg.hasFDerivAt.comp_hasDerivAt _ dz.hasDerivAt).deriv
  rw [d, fderiv_apply_eq_sum_pd]
  exact sum_congr rfl fun _ _ => mul_comm ..

private lemma rem_mem (h : Change U p u g a) (n : ℕ) (S : Submodule ℝ Space)
    (step : ∀ i b, Change U p u (pd i g) b →
      ∀ j k : ℕ, j + k = n → j ≠ 0 → b j * u (k+1) i ∈ S) :
    a (n+1) - lin₀ (fun i => pd i g p) (u (n+1)) ∈ S := by
  choose b hb using h.child
  have hs := Series.sum univ fun i => (hb i).series.mul (h.arr.apply_db i)
  have e : ((n : ℝ)+1) • a (n+1) =
      ∑ i, ∑ q ∈ antidiagonal n, b i q.1 * (((q.2 : ℝ)+1) • u (q.2+1) i) :=
    h.series.db.uniq (hs.congr (db_eq h.based h.cd)) n
  suffices hm : ((n : ℝ)+1) • (a (n+1) - lin₀ (fun i => pd i g p) (u (n+1))) ∈ S by
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    simpa only [inv_smul_smul₀ hn] using S.smul_mem ((n : ℝ)+1)⁻¹ hm
  rw [smul_sub, e, lin₀, smul_sum, ← sum_sub_distrib]
  refine S.sum_mem fun i _ => ?_
  have m : (0,n) ∈ antidiagonal n := by simp
  rw [← sum_erase_add _ _ m, (hb i).base, mul_smul_comm, ← Algebra.smul_def, add_sub_cancel_right]
  refine S.sum_mem ?_
  rintro ⟨j,k⟩ hm
  simp only [mem_erase, ne_eq, Prod.mk.injEq, mem_antidiagonal] at hm
  rw [mul_smul_comm]
  exact S.smul_mem _ (step i _ (hb i) j k hm.2 (by omega))

lemma one (h : Change U p u g a) :
    a 1 = lin₀ (fun i => pd i g p) (u 1) :=
  sub_eq_zero.mp (Submodule.mem_bot ℝ |>.mp (h.rem_mem 0 ⊥
    (fun _ _ _ _ _ he hn => by omega)))

lemma two (h : Change U p u g a) (S : Submodule ℝ Space)
    (step : ∀ i j, u 1 i * u 1 j ∈ S) :
    a 2 - lin₀ (fun i => pd i g p) (u 2) ∈ S := by
  refine h.rem_mem 1 S fun i b hb j k he hn => ?_
  obtain ⟨rfl,rfl⟩ : j = 1 ∧ k = 0 := by omega
  rw [hb.one, lin₀, sum_mul]
  refine S.sum_mem fun l _ => ?_
  rw [smul_mul_assoc]
  exact S.smul_mem _ (step l i)

lemma three (h : Change U p u g a) (S : Submodule ℝ Space)
    (mixed : ∀ i j, u 1 i * u 2 j ∈ S)
    (cubic : ∀ i j k, u 1 i * (u 1 j * u 1 k) ∈ S) :
    a 3 - lin₀ (fun i => pd i g p) (u 3) ∈ S := by
  refine h.rem_mem 2 S fun i b hb j k he hn => ?_
  rcases show j = 1 ∧ k = 1 ∨ j = 2 ∧ k = 0 from by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hb.one, lin₀, sum_mul]
    refine S.sum_mem fun l _ => ?_
    rw [smul_mul_assoc]
    exact S.smul_mem _ (mixed l i)
  rw [mul_comm]
  let T := S.comap (LinearMap.mul ℝ Space (u 1 i))
  show b 2 ∈ T
  have r := hb.two T (fun l m => cubic i l m)
  rw [← sub_add_cancel (b 2) (lin₀ (fun l => pd l (pd i g) p) (u 2))]
  exact T.add_mem r (T.sum_mem fun l _ => T.smul_mem _ (mixed i l))

end Change

end

/-! ## Vanishing through given order -/

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ}

def Through (m : ℕ) (F : Tile → E) : Prop :=
  ∀ j n, n ≤ m → ∀ x, column F j n x = 0

lemma Through.apply {F : Tile → E} {L : Tile → E →L[ℝ] G}
    (h : Through m F) (hf : Smooth F) (hl : Smooth L) :
    Through m (fun z => L z (F z)) := by
  intro j n hn x
  rw [column, jetCol_apply (hl.cut x) (hf.cut x)]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have e : jetCol p.2 (fun q => F (q,x)) = fun _ => 0 :=
    funext fun _ => h _ _ (by omega) x
  rw [e]
  cases j <;> simp [tangent]

lemma Through.congr {F F' : Tile → E} (h : Through m F)
    (e : ∀ x, F' =ᶠ[𝓝 (0,x)] F) :
    Through m F' :=
  fun j n hn x => Eq.trans
    (jetCol_congr ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (e x)))
    (h j n hn x)

lemma Table.eq_zero [Fintype I] (hu : Table U u)
    (h : Through m U) {n : ℕ} (hn : n ≤ m) : u n = 0 := by
  exact funext fun _ => var_ext fun _ => Sm.ext fun _ => by
    simp only [hu.eqn, h _ _ hn, Pi.zero_apply, Complex.ofReal_zero, map_zero, Sm.zero_apply]

end

lemma sd_base (i : Ix) (s : SymIx) : sd i (base s) = 0 := by
  induction s using ix_induction
  rename_i k l
  rw [base_ix, η]
  refine var_ext fun j => ?_
  rw [part_sd, map_zero]
  have e : part j (algebraMap ℝ Space (mink k l)) =
      Sm.konst ↑(if j then 0 else mink k l) :=
    Sm.ext fun _ => by rw [part_const, Sm.konst_apply]
  rw [e, Sm.diffOp_konst]

lemma hdiv_base : hdiv sd base = 0 :=
  funext fun j => sum_eq_zero (s := univ) fun i _ => sd_base i (ix i j)

lemma grade_base : grade sd base = 0 :=
  funext fun (_,_) => sd_base ..

/-! ## Column equations by expanding in Palatini variables

Physical variables: densitized inverse metric H, its inverse B, affine
variable A. We take their compatibility equation, reduced equation (to
given order) and Bianchi identity, and derive the equations on H columns.
-/

namespace Raw

abbrev Field := Tile → Ten ℝ

def compat (H : Field) (A : Tile → Conn ℝ) (z : Tile) : Conn ℝ :=
  (fun p => op p.1 (fun w => H w p.2) z) + mom (H z) (A z)

def div (H : Field) (z : Tile) (j : Ix) :=
  ∑ i, op i (fun w => H w (ix i j)) z

def lowered (H B : Field) (z : Tile) (i : Ix) :=
  ∑ j, B z (ix i j) * div H z j

def grad (v : Tile → X) : Field := fun z =>
  pack (fun i j => (1/2 : ℝ) • (op i (fun w => v w j) z + op j (fun w => v w i) z))
    (fun _ _ => by rw [add_comm])

lemma grad_ix (v : Tile → X) (z : Tile) (i j : Ix) :
    grad v z (ix i j) = (1/2 : ℝ) • (op i (fun w => v w j) z + op j (fun w => v w i) z) :=
  pack_ix _ _ _

def ric (A : Tile → Conn ℝ) : Field := fun z =>
  (fun s => ∑ i, op i (fun w => A w (i,s)) z) - quad (A z) (A z)

def reduced (H B : Field) (A : Tile → Conn ℝ) : Field := fun z =>
  ric A z + grad (lowered H B) z

def bianchi (j : Ix) (H R : Field) (z : Tile) : ℝ :=
  (∑ i, ∑ k, H z (ix i k) *
    (op i (fun w => R w (ix k j)) z -
      (2⁻¹ : ℝ) • op j (fun w => R w (ix i k)) z)) +
  ∑ k, div H z k * R z (ix k j)

structure Equations (m : ℕ) (H B : Field) (A : Tile → Conn ℝ) : Prop where
  dens : Based H base
  inv : Based B base
  aff : Smooth A
  comp (x : X) : compat H A =ᶠ[𝓝 (0,x)] 0
  red : Through m (reduced H B A)
  bi (j : Ix) (x : X) : bianchi j H (ric A) =ᶠ[𝓝 (0,x)] (fun _ => 0)

abbrev Stress := ℕ → Ten Space
abbrev Affine := ℕ → Conn Space

variable {m n : ℕ} {H B : Field} {A : Tile → Conn ℝ}
  {h b : Stress} {a : Affine}

lemma base_eq (hh : Table H h) (hb : Based H base) : h 0 = base := by
  apply ten_ext
  intro i j
  rw [hh.base hb, base_ix, base_ix]
  rfl

lemma comp (he : Equations m H B A) (hh : Table H h) (ha : Table A a) (n : ℕ) :
    grade sd (h n) + ∑ q ∈ antidiagonal n, mom (h q.1) (a q.2) = 0 := by
  have hg : Table (fun z (p : ConnIx) => op p.1 (fun w => H w p.2) z) (fun n => grade sd (h n)) :=
    fun p => (hh p.2).op p.1
  exact (hg.add (hh.bil ha momCoeff)).eq_of
    (show Table 0 (fun _ => 0) from fun _ => Series.zero) he.comp n

def rc (a : Affine) (n : ℕ) : Ten Space :=
  cdiv sd (a n) - ∑ q ∈ antidiagonal n, quad (a q.1) (a q.2)

lemma tab_rc (ha : Table A a) :
    Table (ric A) (rc a) := by
  have hd : Table (fun z s => ∑ i, op i (fun w => A w (i,s)) z)
      (fun n => cdiv sd (a n)) :=
    fun s => Series.sum univ fun i => (ha (i,s)).op i
  exact hd.sub (ha.bil ha quadCoeff)

lemma tab_div (hh : Table H h) :
    Table (div H) (fun n => hdiv sd (h n)) :=
  fun j => Series.sum univ fun i => (hh (ix i j)).op i

def low (h b : Stress) (n : ℕ) (i : Ix) : Space :=
  ∑ j, conv (fun k => b k (ix i j)) (fun k => hdiv sd (h k) j) n

lemma tab_low (hh : Table H h) (hb : Table B b) :
    Table (lowered H B) (low h b) :=
  fun i => Series.sum univ fun j => (hb (ix i j)).mul (tab_div hh j)

lemma tab_grad {v : Tile → X} {w : ℕ → Ix → Space} (hv : Table v w) :
    Table (grad v) (fun n => Calc.sym sd (w n)) := by
  intro s
  induction s using ix_induction
  rename_i i j
  simp only [grad_ix, sym_ix]
  exact (((hv j).op i).add ((hv i).op j)).smul _

def Prior (h : Stress) (n : ℕ) : Prop :=
  ∀ k, k < n → hdiv sd (h k) = 0

lemma Prior.mono (hp : Prior h n) {k : ℕ} (hk : k ≤ n) : Prior h k :=
  fun _ hl => hp _ (hl.trans_le hk)

lemma ri (he : Equations m H B A) (hh : Table H h) (ha : Table A a)
    (hn : n ≤ m) (hp : Prior h n) :
    rc a n = -Calc.gauge sd (h n) := by
  obtain ⟨b,hb⟩ := he.inv.smooth.table
  have e := ((tab_rc ha).add (tab_grad (tab_low hh hb))).eq_zero he.red hn
  have l : low h b n = lower (hdiv sd (h n)) := by
    funext i
    rw [low, lower]
    refine sum_congr rfl fun j _ => ?_
    rw [conv_head n n le_rfl (by intro k hk; rw [hp k hk]; rfl),
      base_eq hb he.inv, base_ix, η_smul]
  rw [Calc.gauge, ← l]
  exact eq_neg_of_add_eq_zero_left e

lemma ri_low (he : Equations m H B A) (hh : Table H h) (ha : Table A a)
    (hn : n ≤ m) (hp : Prior h n) (k : ℕ) (hk : k < n) :
    rc a k = 0 := by
  rw [ri he hh ha (hk.le.trans hn) (hp.mono hk.le), Calc.gauge, hp k hk]
  apply ten_ext
  intro i j
  simp [sym_ix, lower]

/-! ### Bianchi -/

section
open scoped SmoothBranching.TensorRing.Gen

variable {R : Type} [CommRing R] [Algebra ℝ R] {d : Diff4 R}

def shift (d : Diff4 R) (r : Ten R) (i k j : Ix) : R :=
  d i (r (ix k j)) - (2⁻¹ : ℝ) • d j (r (ix i k))

lemma gauge_wave (hd : Commuting d) (g : Ten R)
    (e : ∀ j, ∑ i, ∑ k, η i k * shift d (-Calc.gauge d g) i k j = 0) (l : Ix) :
    box d (hdiv d g l) = 0 := by
  have t : box d (hdiv d g l) = (-2 : ℝ) •
      ∑ j, η l j * ∑ i, ∑ k, η i k * shift d (-Calc.gauge d g) i k j := by
    simp only [box_eq, shift, Pi.neg_apply, map_neg, Calc.gauge, sym_ix, lower, map_smul, map_add,
      map_sum]
    simp only [η_smul, neg_smul, two_smul]
    unfold Commuting at hd
    tensor_ring over ℝ [hd, η_symm (R := R), η_sq (R := R)]
  rw [t]
  simp only [e, mul_zero, sum_const_zero, smul_zero]

end

lemma tab_bi (hh : Table H h) {R : Field} {r : Stress} (hr : Table R r) (j : Ix) :
    Series (bianchi j H R) (fun n =>
      (∑ i, ∑ k, conv (fun l => h l (ix i k)) (fun l => shift sd (r l) i k j) n) +
      ∑ k, conv (fun l => hdiv sd (h l) k) (fun l => r l (ix k j)) n) :=
  (Series.sum univ fun i => Series.sum univ fun k =>
    (hh (ix i k)).mul (((hr (ix k j)).op i).sub (((hr (ix i k)).op j).smul 2⁻¹))).add
    (Series.sum univ fun k => (tab_div hh k).mul (hr (ix k j)))

lemma wave (he : Equations m H B A) (hh : Table H h) (ha : Table A a)
    (hn : n ≤ m) (hp : Prior h n) (l : Ix) :
    box sd (hdiv sd (h n) l) = 0 := by
  refine gauge_wave sd_comm _ (fun j => ?_) l
  rw [← (tab_bi hh (tab_rc ha) j).eq_zero (he.bi j) n, sum_eq_zero
    (f := fun k => conv (fun q => hdiv sd (h q) k) (fun q => rc a q (ix k j)) n),
    add_zero]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [conv_head n n le_rfl, base_eq hh he.dens, base_ix, ri he hh ha hn hp]
    intro q hq
    rw [ri_low he hh ha hn hp q hq]
    simp [shift]
  · intro k _
    rw [conv_head n n le_rfl, base_eq hh he.dens, hdiv_base, Pi.zero_apply, zero_mul]
    intro q hq
    rw [ri_low he hh ha hn hp q hq]
    rfl

/-! ### Elimination -/

lemma at_zero (he : Equations m H B A) (hh : Table H h) (ha : Table A a) :
    a 0 = 0 := by
  have e := comp he hh ha 0
  simp only [Nat.antidiagonal_zero, sum_singleton, base_eq hh he.dens,
    grade_base, zero_add] at e
  rw [← cOp_mom (a 0), e, cOp, lin_zero]

private lemma mom_zero (v : Ten Space) : mom v 0 = 0 :=
  Palatini.bil_zero_right _ _

private lemma quad_zero (v : Conn Space) : quad v 0 = 0 :=
  Palatini.bil_zero_right _ _

private lemma zero_quad (v : Conn Space) : quad 0 v = 0 :=
  Palatini.bil_zero_left _ _

lemma at_one (he : Equations m H B A) (hh : Table H h) (ha : Table A a) :
    a 1 = conn sd (h 1) := by
  have e := comp he hh ha (0+1)
  rw [Nat.sum_antidiagonal_succ, Nat.antidiagonal_zero, sum_singleton,
      base_eq hh he.dens, at_zero he hh ha, mom_zero, add_zero] at e
  have g : mom base (a 1) = -grade sd (h 1) := eq_neg_of_add_eq_zero_right e
  rw [← cOp_mom (a 1), g]
  exact lin_neg _ _

lemma ri' (he : Equations m H B A) (hh : Table H h) (ha : Table A a)
    (hn : n ≤ m) (hp : Prior h n) :
    -cdiv sd (a n) + (∑ q ∈ antidiagonal n, quad (a q.1) (a q.2))
      - Calc.gauge sd (h n) = 0 := by
  have e := ri he hh ha hn hp
  unfold rc at e
  rw [add_comm, ← sub_eq_add_neg, ← neg_sub (cdiv sd (a n)), e, neg_neg, sub_self]

def auxTwo (h : Stress) : Conn Space :=
  conn sd (h 2) - cOp (N sd sd (h 1) (h 1))

private lemma N_self (f : Ten Space) :
    N sd sd f f = mom f (conn sd f) := by
  rw [N, ← two_smul ℝ, smul_smul]
  norm_num

lemma at_two (he : Equations m H B A) (hh : Table H h) (ha : Table A a)
    (hn : 2 ≤ m) (hp : Prior h 2) :
    a 2 = auxTwo h ∧ P sd (h 2) = -Q sd sd sd (h 1) (h 1) := by
  refine eliminate sd_comm (h 2) (a 2) (N sd sd (h 1) (h 1))
    (quad (conn sd (h 1)) (conn sd (h 1))) ?_ ?_
  · have e := comp he hh ha (0+1+1)
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ, Nat.antidiagonal_zero,
      sum_singleton, base_eq hh he.dens, at_zero he hh ha, mom_zero, add_zero,
      at_one he hh ha] at e
    rw [N_self]
    exact e
  · have e := ri' he hh ha (n := 0+1+1) hn hp
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ, Nat.antidiagonal_zero,
      sum_singleton, at_zero he hh ha, quad_zero, zero_quad, add_zero,
      zero_add (M := Ten Space), at_one he hh ha] at e
    exact e

lemma at_three (he : Equations m H B A) (hh : Table H h) (ha : Table A a)
    (hn : 3 ≤ m) (hp : Prior h 3) :
    P sd (h 3) = -source sd sd (h 1) (h 2) (auxTwo h) := by
  rw [← (at_two he hh ha (by omega) (hp.mono (by decide))).1]
  refine (eliminate sd_comm (h 3) (a 3) (Calc.cross sd (h 1) (h 2) (a 2))
    ((2 : ℝ) • quad (conn sd (h 1)) (a 2)) ?_ ?_).2
  · have e := comp he hh ha (0+1+1+1)
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ,
      Nat.antidiagonal_zero, sum_singleton, base_eq hh he.dens, at_zero he hh ha,
      mom_zero, add_zero, at_one he hh ha] at e
    exact e
  · have e := ri' he hh ha (n := 0+1+1+1) hn hp
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ,
      Nat.antidiagonal_zero, sum_singleton, at_zero he hh ha, quad_zero, zero_quad,
      add_zero, zero_add (M := Ten Space), at_one he hh ha, quad_symm (a 2)] at e
    rw [two_smul]
    exact e

/-- Inner column equations needed to compute the response. -/
structure Dynamics (m : ℕ) (h : Stress) : Prop where
  flat : h 0 = base
  wave {n : ℕ} (hn : n ≤ m) (hp : Prior h n) (l : Ix) : box sd (hdiv sd (h n) l) = 0
  two (hn : 2 ≤ m) (hp : Prior h 2) :
    P sd (h 2) = -Q sd sd sd (h 1) (h 1)
  three (hn : 3 ≤ m) (hp : Prior h 3) :
    P sd (h 3) = -source sd sd (h 1) (h 2) (auxTwo h)

theorem Equations.dynamics (he : Equations m H B A) (hh : Table H h) :
    Dynamics m h := by
  obtain ⟨a,ha⟩ := he.aff.table
  exact ⟨base_eq hh he.dens, wave he hh ha, fun hn hp => (at_two he hh ha hn hp).2,
    at_three he hh ha⟩

lemma Dynamics.prior_two (hd : Dynamics m h) (h1 : hdiv sd (h 1) = 0) : Prior h 2 := by
  intro i hi
  rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl
  · rw [hd.flat, hdiv_base]
  · exact h1

lemma prior_three (hp : Prior h 2) (h2 : hdiv sd (h 2) = 0) : Prior h 3 := by
  intro i hi
  rcases show i < 2 ∨ i = 2 from by omega with hi|rfl
  · exact hp _ hi
  · exact h2

end Raw

end

/-!
## Change of variables for the inner equations

Part of quartic response ([V, K5/K6]). From `Quart.Match` to the column equations
in Palatini variables. Also relate the polarizations to these variables.
-/

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart.Calc

open _root_.Filter _root_.Matrix SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.EAlg.Palatini SmoothBranching.Stab.Laser.Columns
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "Z" => Ten ℂ
local notation "M" => Mat 4 4

/-! ## Palatini equations on physical metrics -/

namespace Physical

open SmoothBranching.PDE

def dual (g : G) : G := (dvol g)⁻¹ • g

def H (g : Raw.Field) : Raw.Field := fun z => hdens (g z)
def B (g : Raw.Field) : Raw.Field := fun z => dual (g z)

def slice {E : Type} (g : Tile → E) (p : ℝ × ℝ) (x : X) : E := g (p,x)

def A (g : Raw.Field) (z : Tile) := gamma (j1 (slice g z.1) z.2)

def geo (g : Raw.Field) (p : ℝ × ℝ) (x : X) := mat (g (p,x))

lemma mat_base : mat base = eta 4 := by
  ext i j
  rw [mat_apply, base_ix, η, mink_eq]
  rfl

lemma det_base : (mat base).det ≠ 0 := by
  rw [mat_base, det_eta]
  exact neg_ne_zero.mpr one_ne_zero

lemma dvol_base : dvol base = 1 := by
  simp [dvol, mat_base, det_eta]

lemma dual_base : dual base = base := by
  rw [dual, dvol_base, inv_one, one_smul]

lemma hdens_base : hdens base = base := by
  apply mat_injective
  rw [mat_hdens, mat_base, inv_eta, dvol_base, one_smul]

variable {g : Raw.Field} {p : ℝ × ℝ} {x : X}

lemma dens_based (hg : Based g base) : Based (H g) base := by
  have e := hg.comp (hdens_cd contDiffAt_id det_base)
  rwa [id_eq, hdens_base] at e

lemma inv_based (hg : Based g base) : Based (B g) base := by
  have cd : ContDiffAt ℝ ∞ dual base :=
    ((dvol_cd contDiffAt_id det_base).inv (dvol_pos det_base).ne').smul contDiffAt_id
  have e := hg.comp cd
  rwa [dual_base] at e

lemma aff_smooth (hg : Based g base) : Smooth (A g) := by
  intro x
  have cd : ContDiffAt ℝ ∞ (fun z : Tile => j1 (slice g z.1) z.2) (0,x) :=
    (hg.smooth x).prodMk (contDiffAt_pi.mpr fun i => hg.smooth.op i x)
  have d : (mat (g (0,x))).det ≠ 0 := by rw [hg.value]; exact det_base
  exact gamma_cd cd d

structure Reg (g : Raw.Field) (p : ℝ × ℝ) (x : X) : Prop where
  cd : ContDiffAt ℝ 3 (slice g p) x
  det : (mat (g (p,x))).det ≠ 0

lemma reg_near (hg : Based g base) (x : X) :
    ∀ᶠ z : Tile in 𝓝 (0,x), Reg g z.1 z.2 := by
  have d : ContinuousAt (fun z => (mat (g z)).det) (0,x) :=
    (mat.continuous.continuousAt.comp (hg.smooth x).continuousAt).matrix_det
  filter_upwards [((hg.smooth x).of_le (m := 3) (by decide)).eventually (by decide),
    d.eventually_ne (by rw [hg.value]; exact det_base)] with z h k
  exact ⟨h.fun_comp (f := fun y => (z.1,y)) z.2 (contDiffAt_const.prodMk contDiffAt_id), k⟩

namespace Reg

lemma metric (h : Reg g p x) : Coord.IsMetricAt 3 (geo g p) x :=
  mat_isMetricAt h.cd h.det

lemma near (h : Reg g p x) : ∀ᶠ y in 𝓝 x, Reg g p y := by
  filter_upwards [h.cd.eventually (by decide),
    h.metric.contDiffAt.continuousAt.matrix_det.eventually_ne h.det] with y h₁ h₂ using ⟨h₁,h₂⟩

lemma diff (h : Reg g p x) : DifferentiableAt ℝ (slice g p) x :=
  h.cd.differentiableAt (by decide)

lemma dh (h : Reg g p x) : DifferentiableAt ℝ (slice (H g) p) x :=
  (hdens_cd h.cd h.det).differentiableAt (by decide)

lemma da (h : Reg g p x) : DifferentiableAt ℝ (slice (A g) p) x :=
  (gamma_cd (j1_cd (m := 1) h.cd (by decide)) h.det).differentiableAt (by decide)

lemma compat (h : Reg g p x) :
    Raw.compat (H g) (A g) (p,x) = 0 := by
  funext ⟨i,s⟩
  have e : mom (H g (p,x)) (A g (p,x)) (i,s) =
      -pd i (slice (H g) p) x s :=
    congrFun (compatibility_j1 h.diff h.det i) s
  show pd i (fun y => slice (H g) p y s) x + _ = 0
  rw [pd_apply h.dh, e, add_neg_cancel]

lemma c_lorenz (h : Reg g p x) :
    Ein.C 0 (geo g p) x =
      ∑ i, lorenz (g (p,x)) (Pi.single i 1) *ᵥ pd i (slice g p) x := by
  rw [Ein.C, show (0 : X → Ein.Settings) x = Ein.target 0 from rfl, Ein.gauge_target, add_zero]
  rw [show grad (geo g p) x = fun i => mat (pd i (slice g p) x) from
    funext fun _ => pd_clm_comp mat h.diff]
  exact Reduced.gaugePrincipal_eq_sum h.det (fun i => pd i (slice g p) x)

lemma div_eq (h : Reg g p x) :
    Raw.div (H g) (p,x) =
      -(dvol (g (p,x)) • ((mat (g (p,x)))⁻¹ *ᵥ Ein.C 0 (geo g p) x)) := by
  rw [h.c_lorenz]
  refine Eq.trans ?_ (div_hdens (g := j1 (slice g p) x) h.det)
  funext j
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [op]
  show pd i (fun y => slice (H g) p y (ix i j)) x = _
  rw [pd_apply h.dh]
  have dd : DifferentiableAt ℝ hdens (slice g p x) :=
    (hdens_cd (n := 1) contDiffAt_id h.det).differentiableAt (by decide)
  exact congrFun (pd_fun_comp dd h.diff) _

lemma lowered (h : Reg g p x) :
    Raw.lowered (H g) (B g) (p,x) = -Ein.C 0 (geo g p) x := by
  change mat (dual (g (p,x))) *ᵥ Raw.div (H g) (p,x) = _
  rw [dual, map_smul, smul_mulVec, h.div_eq, mulVec_neg, smul_neg, mulVec_smul,
    inv_smul_smul₀ (dvol_pos h.det).ne', mv_inv h.det]

lemma gradient (h : Reg g p x) :
    mat (Raw.grad (Raw.lowered (H g) (B g)) (p,x)) =
      -Ein.symGrad (grad (Ein.C 0 (geo g p)) x) := by
  let c := Ein.C 0 (geo g p)
  have dc : DifferentiableAt ℝ c x :=
    (Ein.C_regular (k := 2) (S := 0) contDiffAt_const h.metric.contDiffAt
      h.det).differentiableAt (by decide)
  have e (i j : Ix) :
      op i (fun z => Raw.lowered (H g) (B g) z j) (p,x) = -grad c x i j := by
    have t : (fun y => Raw.lowered (H g) (B g) (p,y) j) =ᶠ[𝓝 x] fun y => -c y j :=
      h.near.mono fun _ k => congrFun k.lowered j
    refine (t.pd i).eq_of_nhds.trans ?_
    rw [pd_fun_neg, pd_apply dc]
    rfl
  ext i j
  rw [mat_apply, Raw.grad_ix, e, e, Matrix.neg_apply, Ein.symGrad_apply,
    ← neg_add, smul_eq_mul, mul_neg, one_div, div_eq_inv_mul]

variable [CurvatureAPI]

lemma ric (h : Reg g p x) :
    mat (Raw.ric (A g) (p,x)) = Coord.ricci (geo g p) x := by
  ext i j
  have e := Palatini.ricci (h.cd.of_le (by decide)) h.det i j
  have hs := (h.metric.of_le (s := 2) (by decide)).isSymm_ricci
  change (Coord.ricci (geo g p) x i j + Coord.ricci (geo g p) x j i) / 2 = _ at e
  rw [hs.apply i j, add_self_div_two] at e
  rw [e, mat_apply, Raw.ric, Pi.sub_apply]
  refine congrArg (· - _) (Finset.sum_congr rfl fun k _ => ?_)
  have dd : DifferentiableAt ℝ (fun y => Palatini.slice (slice (A g) p y) k) x :=
    (sliceL k).differentiableAt.comp x h.da
  exact pd_apply dd _

lemma reduced [Ein.Reduction] (h : Reg g p x) :
    Raw.reduced (H g) (B g) (A g) (p,x) =
      (-(1/2) : ℝ) • ten (Ein.FΛ 0 0 (geo g p) x) := by
  have f : ∀ m c, Ein.feed ((0 : X → Ein.Settings) x) m c = 0 :=
    Ein.feed_target 0
  rw [← ten_mat (Raw.reduced _ _ _ _), Raw.reduced, map_add mat, h.ric, h.gradient,
    Ein.FΛ_zero, Ein.Reduction.ricci_eq (S := 0) contDiffAt_const (h.metric.of_le (by decide)),
    Ein.ricExpr, f, sub_zero, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add,
    map_neg, map_smul, neg_smul]

lemma bianchi (h : Reg g p x) (j : Ix) :
    Raw.bianchi j (H g) (Raw.ric (A g)) (p,x) = 0 := by
  let m := geo g p x
  let v := dvol (g (p,x))
  let r := Coord.ricci (geo g p)
  have dr : DifferentiableAt ℝ r x :=
    (h.metric.ricci_contDiffAt (s := 1) le_rfl).differentiableAt (by decide)
  have ei (i k l : Ix) :
      op i (fun z => Raw.ric (A g) z (ix k l)) (p,x) = grad r x i k l := by
    have e : (fun y => Raw.ric (A g) (p,y) (ix k l)) =ᶠ[𝓝 x] fun y => r y k l := by
      filter_upwards [h.near] with y hy
      rw [← mat_apply (Raw.ric _ _), hy.ric]
    exact (e.pd i).eq_of_nhds.trans (pd_matrix_elem dr k l)
  have ec : Raw.div (H g) (p,x) =
      -(v • Ein.contractGamma m (Ein.gamma m (grad (geo g p) x))) := by
    rw [h.div_eq, Ein.C, show (0 : X → Ein.Settings) x = Ein.target 0 from rfl,
      Ein.gauge_target, add_zero, Ein.gaugePrincipal_mulVec h.metric.isSymm h.metric.det_ne]
    change -(v • (m⁻¹ *ᵥ m *ᵥ _)) = _
    rw [inv_mv h.metric.det_ne]
  have es : (∑ k, Raw.div (H g) (p,x) k * Raw.ric (A g) (p,x) (ix k j)) =
      (Coord.ricci (geo g p) x *ᵥ Raw.div (H g) (p,x)) j := by
    rw [← h.ric, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [ix_swap, mat_apply, mul_comm]
  have hi (i k : Ix) : H g (p,x) (ix i k) = v * m⁻¹ i k := by
    rw [← mat_apply (H g _), H, mat_hdens]
    rfl
  rw [Raw.bianchi, es, ec, mulVec_neg, mulVec_smul]
  unfold m
  rw [← Ein.bianchi h.metric, Pi.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  simp only [hi, ei, Ein.gaugePrincipal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    div_eq_inv_mul, mul_assoc]
  rfl

end Reg

def defect (g : Raw.Field) (z : Tile) :=
  (-(1/2) : ℝ) • ten (Ein.FΛ 0 0 (geo g z.1) z.2)

lemma equations [CurvatureAPI] [Ein.Reduction] {m : ℕ}
    (hg : Based g base) (hr : Through m (defect g)) :
    Raw.Equations m (H g) (B g) (A g) where
  dens := dens_based hg
  inv := inv_based hg
  aff := aff_smooth hg
  comp x := (reg_near hg x).mono fun _ h => h.compat
  red := hr.congr fun x => (reg_near hg x).mono fun _ h => h.reduced
  bi j x := (reg_near hg x).mono fun _ h => h.bianchi j

end Physical

/-! ## Transfer of the equation in the frame -/

open SmoothBranching.PDE

def metric (f : Frame) (v : G) : G :=
  pullMat f.2 *ᵥ Reduced.phys 0 v

def density (f : Frame) (v : G) : G :=
  hdens (metric f v)

variable {m : ℕ} {f : Frame} {U : Probe}

lemma mat_metric (f : Frame) (v : G) :
    mat (metric f v) = pull (Reduced.decode v) f.2 := by
  rw [metric, mat_pullMat, Reduced.mat_phys, Real.exp_zero, one_smul]
  rfl

lemma metric_base (hf : Valid f) : metric f f.1 = base :=
  mat_injective (by rw [mat_metric, hf.pull, Physical.mat_base])

lemma metric_cd (f : Frame) : ContDiffAt ℝ ∞ (metric f) f.1 :=
  contDiffAt_const.matrix_mulVec (Reduced.phys_cd contDiffAt_const contDiffAt_id)

lemma metric_based (hf : Valid f) (hu : Based U f.1) :
    Based (fun z => metric f (U z)) base := by
  rw [← metric_base hf]
  exact hu.comp (metric_cd f)

lemma metric_det (hf : Valid f) : (mat (metric f f.1)).det ≠ 0 :=
  (metric_base hf).symm ▸ Physical.det_base

lemma density_cd (hf : Valid f) : ContDiffAt ℝ ∞ (density f) f.1 :=
  hdens_cd (metric_cd f) (metric_det hf)

namespace Transfer

def station (f : Frame) (U : Probe) : Probe :=
  fun z => U (z.1, f.2⁻¹ *ᵥ z.2)

lemma stationed (hf : Valid f) (U : Probe) (p : ℝ × ℝ) (x : X) :
    station f U (p,f.2 *ᵥ x) = U (p,x) := by
  rw [station, inv_mv hf.det]

lemma station_smooth (hu : Smooth U) (f : Frame) :
    Smooth (station f U) :=
  fun x => (hu _).fun_comp (f := fun z : Tile => (z.1,f.2⁻¹ *ᵥ z.2)) (0,x)
    (contDiffAt_fst.prodMk (contDiffAt_const.matrix_mulVec contDiffAt_snd))

lemma jet_smooth (hu : Smooth U) :
    Smooth (fun z => j2 (Physical.slice U z.1) z.2) :=
  fun x => ((hu x).prodMk (contDiffAt_pi.mpr fun i => hu.op i x)).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hu.op j).op i x)

lemma resid_smooth (hf : Valid f) (hu : Based U f.1) :
    Smooth (frResidual f.2 U) := by
  intro x
  have s := jet_smooth (station_smooth hu.smooth f)
  refine Reduced.form_resid_cd (contDiffAt_const.prodMk
    ((s _).fun_comp (f := fun z : Tile => (z.1,f.2 *ᵥ z.2)) (0,x)
      (contDiffAt_fst.prodMk (contDiffAt_const.matrix_mulVec contDiffAt_snd)))) ?_
  change Reduced.Good (station f U (0,f.2 *ᵥ x))
  rw [stationed hf, hu.value]
  exact hf.good

def chart (f : Frame) := matCL 4 4 f.2

lemma jac (f : Frame) (x : X) : jacmat (chart f) x = f.2 :=
  ext_mulVec fun _ => by rw [jacmat_mulVec, (chart f).fderiv, chart, matCL_apply]

lemma settings (f : Frame) : Reduced.pullSettings (chart f) 0 = 0 := by
  funext x
  have h : hess (chart f) x = 0 := by
    funext i j
    have e : pd j (chart f) = (fun _ => chart f (Pi.single j 1)) :=
      funext fun _ => by rw [pd, (chart f).fderiv]
    rw [hess, e, pd_const]
    rfl
  rw [Reduced.pullSettings, h, Pi.zero_apply, Reduced.pullS_zero]
  rfl

def coeff (f : Frame) (u : G) : G →L[ℝ] G :=
  matCL 10 10 (((1/2 : ℝ) * Reduced.den u) • (pullMat f.2 * Reduced.lift u))

lemma coeff_cd (hf : Valid f) : ContDiffAt ℝ ∞ (coeff f) f.1 :=
  (matCL 10 10).contDiff.contDiffAt.fun_comp _
    ((contDiffAt_const.mul (Reduced.den_cd contDiffAt_id hf.good)).smul
      (contDiffAt_const.matrix_mul (Reduced.lift_cd contDiffAt_id)))

lemma pull_ten (f : Frame) {m : M} (hm : m.IsSymm) :
    ten (pull m f.2) = pullMat f.2 *ᵥ ten m := by
  rw [pullMat_mulVec, mat_ten_of_isSymm hm]; rfl

variable [Reduced.ReducedAPI]

lemma ric_map (hf : Valid f) (x : X) (u : X → G)
    (hu : ContDiffAt ℝ 2 u (chart f x)) (hg : Reduced.Good (u (chart f x))) :
    (-(1/2) : ℝ) • ten (Ein.FΛ 0 0 (Coord.pullback (chart f)
      (fun y => mat (Reduced.phys ((0 : X → ℝ) y) (u y)))) x) =
      coeff f (u (chart f x)) (Reduced.form.resid (0,j2 u (chart f x))) := by
  have hm := mat_isMetricAt (Reduced.phys_cd (σ := 0) contDiffAt_const hu) (hg.phys_det 0)
  have det : (jacmat (chart f) x).det ≠ 0 := by rw [jac]; exact hf.det
  have e := Reduced.F_pull (chart f).contDiff.contDiffAt det hm (s := 0) contDiffAt_const 0
  rw [settings, jac] at e
  rw [e, pull_ten f (Ein.FΛ_symm 0 0 hm.eventually_isSymm),
    Reduced.ten_FΛ (σ := 0) rfl contDiffAt_const hu hg]
  rw [Reduced.params_zero, Pi.zero_apply, mulVec_smul, mulVec_mulVec, smul_smul, neg_mul_neg,
    coeff, matCL_apply, smul_mulVec]

lemma defect (hf : Valid f) (hu : Based U f.1) (x : X) :
    Physical.defect (fun z => metric f (U z)) =ᶠ[𝓝 (0,x)]
      fun z => coeff f (U z) (frResidual f.2 U z) := by
  have c := hu.smooth x
  have g0 : Reduced.Good (U (0,x)) := by rw [hu.value]; exact hf.good
  filter_upwards [c.continuousAt.eventually (Reduced.isOpen_good.eventually_mem g0),
    (c.of_le (m := 2) (by decide)).eventually (by decide)] with z hg cz
  let u := Physical.slice (station f U) z.1
  have e (y : X) : u (chart f y) = U (z.1,y) := stationed hf U z.1 y
  have d : ContDiffAt ℝ 2 u (chart f z.2) := by
    let q := fun y => (z.1,f.2⁻¹ *ᵥ y)
    have r : q (chart f z.2) = z :=
      Prod.ext rfl (inv_mv hf.det z.2)
    exact (show ContDiffAt ℝ 2 U (q (chart f z.2)) from by rw [r]; exact cz).fun_comp
      (f := q) _ (contDiffAt_const.prodMk (contDiffAt_const.matrix_mulVec contDiffAt_id))
  have h : Physical.geo (fun z => metric f (U z)) z.1 =
      Coord.pullback (chart f) (fun y => mat (Reduced.phys ((0 : X → ℝ) y) (u y))) := by
    funext y
    rw [Physical.geo, metric, mat_pullMat, Coord.pullback, jac, e]
    rfl
  rw [Physical.defect, h, ric_map hf z.2 u d (by rw [e]; exact hg), e]
  rfl

end Transfer

def push (f : Frame) (s i : SymIx) : ℝ :=
  pd i (fun v => density f v s) f.1

/-- Series data for the inner spacetime. `u`: probe; `h`: density. -/
structure Inner (m : ℕ) (f : Frame) (U : Probe) (u h : Raw.Stress) : Prop where
  table : Table U u
  dynamics : Raw.Dynamics m h
  one : h 1 = lin (push f) (u 1)
  rem2 (S : Submodule ℝ Space)
    (step : ∀ i j, u 1 i * u 1 j ∈ S) (s : SymIx) :
    h 2 s - lin (push f) (u 2) s ∈ S
  rem3 (S : Submodule ℝ Space)
    (mixed : ∀ i j, u 1 i * u 2 j ∈ S)
    (cubic : ∀ i j k, u 1 i * (u 1 j * u 1 k) ∈ S) (s : SymIx) :
    h 3 s - lin (push f) (u 3) s ∈ S

theorem inner [CurvatureAPI] [Ein.Reduction] [Reduced.ReducedAPI]
    {A : V 3 → Z} {y : V 3 → ℝ} (hm : Match m f A y U) :
    ∃ u h, Inner m f U u h := by
  have hf := hm.valid
  have b : Based U f.1 := ⟨hm.sm_U, hm.base⟩
  have r : Through m (frResidual f.2 U) := hm.resid
  have e := (r.apply (Transfer.resid_smooth hf b) (b.comp (Transfer.coeff_cd hf)).smooth).congr
    (Transfer.defect hf b)
  have eqs := Physical.equations (metric_based hf b) e
  obtain ⟨u,hu⟩ := b.smooth.table
  obtain ⟨h,hh⟩ := eqs.dens.smooth.table
  have ch (s : SymIx) : Change U f.1 u (fun v => density f v s) (fun n => h n s) :=
    ⟨b, hu, contDiffAt_pi.mp (density_cd hf) s, hh s⟩
  exact ⟨u, h, hu, eqs.dynamics hh, funext fun s => (ch s).one,
    fun S step s => (ch s).two S step, fun S mixed cubic s => (ch s).three S mixed cubic⟩

/-! ## Polarization dictionary for this variable change -/

lemma push_diff (hf : Valid f) (a : G) :
    lin (push f) a = fderiv ℝ (density f) f.1 a := by
  have d := (density_cd hf).differentiableAt (by decide)
  funext s
  rw [fderiv_apply_eq_sum_pd, Finset.sum_apply]
  simp only [Pi.smul_apply, lin, lin₀, push, pd_apply d, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

namespace Fiber

open Physical

lemma eta_real (i j : Ix) : η i j = eta 4 i j := by
  rw [η, mink_eq]; rfl

lemma flip_mat (h : G) :
    mat (flipTen h) = (mat base)⁻¹ * mat (rev base h) * (mat base)⁻¹ := by
  rw [rev, map_sub, map_smul, mul_sub, sub_mul, Matrix.mul_smul, inv_mul_mat det_base,
    Matrix.smul_mul, one_mul]
  ext i j
  rw [mat_apply, flipTen_ix, EAlg.tr_eq, mat_base, inv_eta]
  simp only [eta_real, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, mat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun m _ => ?_
    -- Symmetry of η
    rw [← eta_real m j, η_symm, eta_real, mul_comm (eta 4 j m)]
  · ring

lemma dh_base (h : G) :
    fderiv ℝ hdens base h = -flipTen h :=
  mat_injective (by rw [mat_fderiv_hdens det_base, dvol_base, one_smul, map_neg, flip_mat])

/-- Conversion from body-units to the metric in the frame. -/
def move (f : Frame) (h : G) :=
  pullMat f.2 *ᵥ (Real.exp (Reduced.theta 0 f.1) • h)

lemma move_body (hf : Valid f) : move f (Reduced.body f.1) = base :=
  metric_base hf

lemma d_metric (f : Frame) (a : G) :
    fderiv ℝ (metric f) f.1 a = move f (Reduced.lift f.1 *ᵥ a) := by
  have d : DifferentiableAt ℝ (Reduced.phys 0) f.1 :=
    (Reduced.phys_cd (n := 1) contDiffAt_const contDiffAt_id).differentiableAt (by decide)
  have e : fderiv ℝ (metric f) f.1 a =
      pullMat f.2 *ᵥ fderiv ℝ (Reduced.phys 0) f.1 a :=
    DFunLike.congr_fun (((matCL 10 10 (pullMat f.2)).hasFDerivAt).comp _ d.hasFDerivAt).fderiv a
  rw [e, Reduced.fderiv_phys]
  rfl

lemma push_eq (hf : Valid f) (a : G) :
    lin (push f) a = -flipTen (move f (Reduced.lift f.1 *ᵥ a)) := by
  have d : DifferentiableAt ℝ hdens (metric f f.1) :=
    (hdens_cd (n := 1) contDiffAt_id (metric_det hf)).differentiableAt (by decide)
  rw [push_diff hf]
  change fderiv ℝ (hdens ∘ metric f) f.1 a = _
  rw [fderiv_comp _ d ((metric_cd f).differentiableAt (by decide)), ContinuousLinearMap.comp_apply,
    d_metric, metric_base hf, dh_base]

lemma push_injective (hf : Valid f) :
    Function.Injective (lin (push f) : G → G) := by
  intro a b e
  rw [push_eq hf, push_eq hf, neg_inj] at e
  have e' := congrArg flipTen e
  rw [flipTen_flipTen, flipTen_flipTen, move, move] at e'
  exact mv_inj (Reduced.lift_det hf.good) (smul_right_injective _ (Real.exp_ne_zero _)
    (mv_inj (pullMat_det hf.det) e'))

/-! ### Invariance -/

def endo (g h : G) := mat h * (mat g)⁻¹

def score (g h k : G) := trace (endo g h * endo g (rev g k))

lemma tr_endo (g h : G) : EAlg.tr g h = trace (endo g h) := by
  rw [tr_trace, trace_mul_comm]; rfl

lemma mat_move (f : Frame) (h : G) :
    mat (move f h) = Real.exp (Reduced.theta 0 f.1) • (f.2ᵀ * mat h * f.2) := by
  rw [move, mulVec_smul, map_smul, mat_pullMat]

lemma endo_move (hf : Valid f) (g h : G) :
    endo (move f g) (move f h) = f.2ᵀ * endo g h * (f.2ᵀ)⁻¹ := by
  rw [endo, endo, mat_move, mat_move, mat_inv_real_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_inv_smul₀ (Real.exp_ne_zero _), Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ f.2 _, mul_inv_mat hf.det, mul_one]
  simp only [Matrix.mul_assoc]

lemma detT (hf : Valid f) : f.2ᵀ.det ≠ 0 := by
  rw [det_transpose]
  exact hf.det

lemma rev_move (hf : Valid f) (g h : G) :
    rev (move f g) (move f h) = move f (rev g h) := by
  rw [rev, rev, tr_endo, endo_move hf, trace_mul_cycle, inv_mul_mat (detT hf), one_mul, ← tr_endo]
  rw [move, move, move, smul_sub, mulVec_sub, smul_comm, ← mulVec_smul]

lemma score_move (hf : Valid f) (g h k : G) :
    score (move f g) (move f h) (move f k) = score g h k := by
  rw [score, score, rev_move hf, endo_move hf, endo_move hf]
  let S := f.2ᵀ
  calc
    _ = trace (S * ((endo g h * (S⁻¹ * S)) * endo g (rev g k)) * S⁻¹) := by
      simp only [S, Matrix.mul_assoc]
    _ = _ := by
      have e : S⁻¹ * S = 1 := inv_mul_mat (detT hf)
      rw [trace_mul_cycle, e, mul_one, one_mul]

lemma lor_move (hf : Valid f) (g h : G) (ζ : X) :
    lorenz (move f g) (f.2ᵀ *ᵥ ζ) *ᵥ move f h =
      f.2ᵀ *ᵥ lorenz g ζ *ᵥ h := by
  rw [lorenz_mulVec, lorenz_mulVec, rev_move hf, mulVec_mulVec, ← endo,
    endo_move hf, ← mulVec_mulVec, inv_mv (detT hf), ← mulVec_mulVec, endo,
    ← mulVec_mulVec]

lemma trace_pair (m : M) (h : G) :
    trace (mat h * m) = ∑ i, ∑ j, h (ix i j) * m i j := by
  rw [trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, mat_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ix_swap]

lemma score_base (h k : G) : score base h k = pair h (flipTen k) := by
  rw [score, endo, endo, Matrix.mul_assoc (mat h), ← Matrix.mul_assoc _ (mat (rev _ _)),
    ← flip_mat, trace_pair]
  rfl

lemma dewitt_score (g h k : G) :
    h ⬝ᵥ dewitt g *ᵥ k = 2⁻¹ * (dvol g * score g h k) := by
  rw [dewitt_mulVec, raise_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_comm, dualTen_dot, score, endo, endo, Matrix.mul_assoc (mat h),
    ← Matrix.mul_assoc _ (mat (rev _ _)), trace_pair]
  simp only [smul_eq_mul, mul_comm (h _)]

lemma pair_real (hf : Valid f) (a b : G) :
    pair (lin (push f) a) (flipTen (lin (push f) b)) =
      2 * (a ⬝ᵥ Reduced.tt f.1 *ᵥ b) := by
  rw [push_eq hf, push_eq hf, show ∀ x : G, flipTen (-x) = -flipTen x from lin_neg _,
    flipTen_flipTen, pair_neg_left, pair_neg_right, neg_neg,
    pair_symm, pair_flipTen, ← score_base, ← move_body hf, score_move hf,
    Reduced.tt, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mv_dot, dewitt_score, smul_eq_mul]
  rw [mul_left_comm _ (dvol _)⁻¹, mul_inv_cancel_left₀ two_ne_zero,
    inv_mul_cancel_left₀ (dvol_pos hf.good.det_ne).ne']

private lemma mv_zero_iff {S : M} (hs : S.det ≠ 0) (v : X) :
    S *ᵥ v = 0 ↔ v = 0 := by rw [← mulVec_zero S, (mv_inj hs).eq_iff, mulVec_zero]

lemma lor_real (hf : Valid f) (a : G) (ζ : X) :
    Reduced.sC f.1 ζ *ᵥ a = 0 ↔
      Transverse (f.2ᵀ *ᵥ ζ) (lin (push f) a) := by
  have t (q : X) (h : G) : Transverse q h ↔ mat h *ᵥ q = 0 := by
    rw [Transverse, funext_iff]
    refine forall_congr' fun j => ?_
    have e : (mat h *ᵥ q) j = ∑ i, q i * h (ix i j) := by
      rw [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, ix_swap, mat_apply]
    rw [e]
    rfl
  rw [t, push_eq hf, ← dh_base, hdens_lorenz det_base, dvol_base, one_smul, neg_eq_zero,
    mat_base, inv_eta, mv_zero_iff (by rw [det_eta]; simp),
    ← move_body hf, lor_move hf, mv_zero_iff (detT hf), Reduced.sC, mulVec_mulVec]

end Fiber

/-! ### Complex polarizations -/

section

variable {I J : Type} [Fintype I]

lemma re_lin (L : J → I → ℝ) (v : I → ℂ) :
    reVec (lin L v) = lin L (reVec v) :=
  funext fun _ => map_lin₀ Complex.reCLM.toLinearMap _ _

lemma im_lin (L : J → I → ℝ) (v : I → ℂ) :
    imVec (lin L v) = lin L (imVec v) :=
  funext fun _ => map_lin₀ Complex.imCLM.toLinearMap _ _

end

def send (f : Frame) : Z →L[ℂ] Z :=
  cmul (of (push f))

lemma send_eq (f : Frame) (v : Z) : send f v = lin (push f) v :=
  funext fun _ => cmul_coord ..

lemma send_star (f : Frame) (v : Z) : send f (star v) = star (send f v) :=
  cmul_star ..

lemma send_inj (hf : Valid f) : Function.Injective (send f) := by
  intro v w h
  rw [send_eq, send_eq] at h
  apply vec_ext
  · exact Fiber.push_injective hf (by rw [← re_lin, ← re_lin, h])
  · exact Fiber.push_injective hf (by rw [← im_lin, ← im_lin, h])

lemma transverse_parts (q : X) (v : Z) :
    Transverse (cVec q) v ↔ Transverse q (reVec v) ∧ Transverse q (imVec v) := by
  simp [Transverse, Complex.ext_iff, forall_and]

lemma send_lor (hf : Valid f) (d : V 3) (v : Z) :
    lorOK f.1 (cov f d) v ↔ Transverse (cVec (tx 1 (-d))) (send f v) := by
  rw [lorOK_parts_iff, Fiber.lor_real hf, Fiber.lor_real hf, hf.cov_eq, send_eq,
    transverse_parts, re_lin, im_lin]

lemma re_pair (v w : Z) :
    (pair v w).re = pair (reVec v) (reVec w) - pair (imVec v) (imVec w) := by
  simp [pair, Finset.sum_sub_distrib]

lemma im_pair (v w : Z) :
    (pair v w).im = pair (reVec v) (imVec w) + pair (imVec v) (reVec w) := by
  simp [pair, Finset.sum_add_distrib]

lemma send_pair (hf : Valid f) (v w : Z) :
    pair (send f v) (flipTen (send f w)) = pairTT f.1 v w := by
  rw [send_eq, send_eq, flipTen]
  apply Complex.ext
  · simp only [re_pair, re_lin, im_lin]
    rw [pairTT_re, mul_sub, ← Fiber.pair_real hf, ← Fiber.pair_real hf]
  · simp only [im_pair, re_lin, im_lin]
    rw [pairTT_im, mul_add, ← Fiber.pair_real hf, ← Fiber.pair_real hf]

lemma send_intensity (hf : Valid f) (v w : Z) :
    (pair (star (send f v)) (flipTen (send f w))).re = intensity f.1 v w := by
  rw [← send_star, send_pair hf, pairTT_sym hf.good, intensity_sym hf.good]
  rfl

lemma push_cd (hf : Valid f) :
    ContDiffAt ℝ ∞ (fun F => of (push F)) f := by
  have d : ContDiffAt ℝ ∞ (fun z : Frame × G => density z.1 z.2) (f,f.1) :=
    hdens_cd ((pullMat_cd contDiffAt_fst.snd).matrix_mulVec
      (Reduced.phys_cd contDiffAt_const contDiffAt_snd)) (metric_det hf)
  refine contDiffAt_matrix.mpr fun s i => ?_
  exact (ContDiffAt.fderiv (f := fun F v => density F v s)
    (contDiffAt_pi.mp d s) contDiffAt_fst (by simp)).clm_apply contDiffAt_const

lemma send_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {F : E → Frame} {v : E → Z}
    (hF : ContDiffAt ℝ ∞ F x) (hv : ContDiffAt ℝ ∞ v x) (hf : Valid (F x)) :
    ContDiffAt ℝ ∞ (fun y => send (F y) (v y)) x :=
  cmul_cd ((push_cd hf).fun_comp x hF) hv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc
