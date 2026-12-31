module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APILoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series.Book

/-!
# Scores: building shear and solving mass and spin laws

Second step for prescribing the radiation profile (cf. ADS, Black hole formation
with a complete exterior..., aseed). Building on the moment construction of `Wave`,
we give a recipe (`Score`) for solving the scri laws of `Cassette.API.Hierarchy`,
keeping control of the moments in doing so.

## Basic mechanism

Take a shear C = ∑ aᵢ(u) Eᵢ, with Eᵢ the fixed polarizations `panel` (the nine
fields `facet` and one precursor field `beacon`). Suppose there are moments

* a primitive of each amplitude aᵢ
* a double primitive of aᵢ' aⱼ' − 4 M' δ'ᵢⱼ (`mat`)
* a primitive of aᵢ aⱼ' − S'ᵢⱼ (`jac`)

where M(u) is desired mass loss, δ' the diagonal on the nine-component band, S a
skew coupling on the same band following the pattern in `drag_moment` of `Wave`.

Then the laws are solved by explicit formulas:
* Feed `mat` into a potential W (`warp`, contraction of Eᵢ and Eⱼ weighted by the
  moments). The corrected mass in the laws is then 1−M−W'.
* Feed the other moments into j, through linear combinations of angular fields
  (linear spin source applied to Eᵢ, quadratic source applied to Eᵢ,Eⱼ). Also
  include −grad W for the mass-gradient term. This leaves just the contribution
  of S', accounted for by an explicit rotational term in j (`carry`).
* `Score.good_law`. The laws require orthonormal angular frames, formulas on all frames.
  We use smooth function algebras to work without constantly checking regularity.
  `Played`: helper predicate for expanding angular operations on such combinations.
* Equivariance: `Link` and its `Compare.frames` (condition for the series engine).

## Building scores

First we may play a precursor alone with any amplitude (`introScore`).
Then build any number of fast kicks (`Kick`), producing prescribed mass
losses and angular momentum. This follows by scaling from `Wave`; duration
of order eps² and shear of order eps makes energy of order 1. A waveform
can be layered into any score on a plateau of the existing shear amplitudes
(`Score.layer_good`, accounting for cross terms).

Once the moments are compact or small outside the kicks, this construction
allows the resulting data to have small tails. And since the formulas are
on all frames, we can also do estimates off the orthonormal locus. The part
of W from the kicks (`gauge`) will help remove angular mass anisotropy even
during the kicks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith
open Set Filter
open scoped Topology ContDiff
open scoped FastInstances

abbrev Cue := ℝ × V 4
abbrev Track := Yarn Cue

def rate := strand (v := fun _ : Cue => (1, 0)) contDiff_const

def seek (x : X) : Cue := (x.u, x.par)
def seekL : X →ₗ[ℝ] Cue where
  toFun := seek
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def run : Track →ₐ[ℝ] Fabric := preY seekL.toContinuousLinearMap.contDiff

lemma run_deriv (q : Track) (x d) :
    fderiv ℝ (run q).fn x d = fderiv ℝ q.fn (seek x) (seek d) :=
  DFunLike.congr_fun ((q.diff _).hasFDerivAt.comp x
    seekL.toContinuousLinearMap.hasFDerivAt).fderiv d

lemma rot_run (q : Track) (i) : rot i (run q) = 0 := Yarn.ext fun x =>
  (run_deriv q x (X.ray i x)).trans (map_zero _)

lemma time_run (q : Track) : time (run q) = run (rate q) :=
  Yarn.ext fun _ => run_deriv ..

lemma at_run (q : Track) (x) : atY x (run q) = atY (seek x) q := rfl

abbrev Mode := Option Pin

def panel : Mode → Two Fabric
  | none => beacon
  | some k => facet k

abbrev Duo := Mode × Mode

structure Score where
  arc : Mode → Track
  loss : Track
  momentum : Spin Track
  mat : Duo → Track
  jac : Duo → Track

def pairCoef {I J : Type} (s : I → Track) (t : J → Track) (p : I × J) :=
  s p.1 * t p.2

def mono (m : Track) : Duo → Track
  | (some k, some l) => if k = l then m else 0
  | _ => 0

def hookup (A : Spin Track) : Duo → Track
  | (some k, some l) => if k.2 = l.2 then A k.1 l.1 else 0
  | _ => 0

namespace Score

variable (s : Score)

def amp (k) := rate (s.arc k)
def dot (k) := rate (s.amp k)
def slip (d) := rate (s.mat d)

structure Good : Prop where
  mat_rate (d) : rate (s.slip d) = pairCoef s.dot s.dot d -
    (4 : ℝ) • mono (rate s.loss) d
  jac_rate (d) : rate (s.jac d) =
    pairCoef s.amp s.dot d - hookup (fun i j => rate (s.momentum i j)) d

end Score

/-! ## Playing a score -/

variable {I J : Type} [Fintype I] [Fintype J]

def play (a : I → Track) (f : I → Fabric) := ∑ i, run (a i) * f i
def playR (a : I → Track) (f : I → Row Fabric) : Row Fabric :=
  ∑ i, run (a i) • f i
def playB (a : I → Track) (f : I → Two Fabric) : Two Fabric :=
  ∑ i, run (a i) • f i

def massTone (d : Duo) := contract (panel d.1) (panel d.2)
def spinTone (d : Duo) := jQuad (panel d.1) (panel d.2)
def linTone (k : Mode) := jLin (littleC (panel k))
def carry (A : Spin Track) := (3 / 8 : ℝ) • drag (fun i j => run (A i j))

def warp (a : Duo → Track) := (1 / 8 : ℝ) • play a massTone

namespace Score

variable (s : Score)

def warpBase : Duo → Track
  | (none, none) => s.mat (none, none)
  | _ => 0

/-- Potential for a radial gauge change, absorbing the anisotropic mass during the kicks. -/
def gauge := warp (s.mat - s.warpBase)

def echo :=
  -ang (warp s.mat) + playR s.arc linTone + (1 / 2 : ℝ) • playR s.jac spinTone

def mesh : Edge Fabric where
  C := playB s.amp panel
  t := playB (fun k => (1 / 2 : ℝ) • s.dot k) panel
  n := 1 - run s.loss - warp s.slip
  j := s.echo + carry s.momentum

def edge : Edge Base where
  C i j := (s.mesh.C i j).fn
  t i j := (s.mesh.t i j).fn
  n := s.mesh.n.fn
  j i := (s.mesh.j i).fn

end Score

lemma playR_apply (a : I → Track) (f i) :
    playR a f i = play a (fun k => f k i) := by
  simp [playR, Finset.sum_apply, play]

lemma playB_apply (a : I → Track) (f i j) :
    playB a f i j = play a (fun k => f k i j) := by
  simp [playB, Finset.sum_apply, play]

lemma play_sub (a b : I → Track) (f) : play (a - b) f = play a f - play b f := by
  simp [play, sub_mul, Finset.sum_sub_distrib]

lemma play_smul (c : ℝ) (a : I → Track) (f) : play (c • a) f = c • play a f := by
  simp [play, Finset.smul_sum]

/-! ### Superposition -/

def Played (a : I → Track) (x : Fabric) (f : I → Fabric) :=
  x = play a f

def PlayedR (a : I → Track) (x : Row Fabric) (f : I → Row Fabric) :=
  ∀ i, Played a (x i) (fun k => f k i)

def PlayedB (a : I → Track) (x : Two Fabric) (f : I → Two Fabric) :=
  ∀ i j, Played a (x i j) (fun k => f k i j)

lemma playedB (a : I → Track) (f : I → Two Fabric) : PlayedB a (playB a f) f :=
  playB_apply a f

section
variable {a : I → Track} {b : J → Track}

section
variable {x y : Fabric} {f g : I → Fabric}

lemma Played.add (hx : Played a x f) (hy : Played a y g) :
    Played a (x + y) (fun k => f k + g k) := by
  subst x y
  simp [Played, play, mul_add, Finset.sum_add_distrib]

lemma Played.sub (hx : Played a x f) (hy : Played a y g) :
    Played a (x - y) (fun k => f k - g k) := by
  subst x y
  simp [Played, play, mul_sub, Finset.sum_sub_distrib]

lemma Played.left (hx : Played a x f) (r : Fabric) : Played a (r * x) (fun k => r * f k) := by
  subst x
  rw [Played, play, Finset.mul_sum, play]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma Played.right (hx : Played a x f) (r : Fabric) : Played a (x * r) (fun k => f k * r) := by
  subst x
  simp [Played, play, Finset.sum_mul, mul_assoc]

end
lemma Played.mul {x y f g} (hx : Played a x f) (hy : Played b y g) :
    Played (pairCoef a b) (x * y) (fun d => f d.1 * g d.2) := by
  subst x y
  rw [Played, play, play, play, Finset.sum_mul, Fintype.sum_prod_type]
  simp only [pairCoef, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma Played.diff {x f} (hx : Played a x f) (i) :
    Played a (rot i x) (fun k => rot i (f k)) := by
  subst x
  simp [Played, play, rot_mul, rot_run]

section
variable {x y : Two Fabric} {f : I → Two Fabric} {g : J → Two Fabric}

lemma PlayedB.div (hx : PlayedB a x f) : PlayedR a (divB x) (fun k => divB (f k)) :=
  fun i => ((hx 0 i).diff 0).add ((hx 1 i).diff 1)

lemma PlayedB.contract (hx : PlayedB a x f) (hy : PlayedB b y g) :
    Played (pairCoef a b) (contract x y) (fun d => contract (f d.1) (g d.2)) :=
  (((hx 0 0).mul (hy 0 0)).add ((hx 0 1).mul (hy 0 1))).add
    (((hx 1 0).mul (hy 1 0)).add ((hx 1 1).mul (hy 1 1)))

lemma PlayedB.shear (hx : PlayedB a x f) : PlayedR a (littleC x) (fun k => littleC (f k)) :=
  fun i => (hx.div i).left half

lemma PlayedB.tf (hx : PlayedB a x f) : PlayedB a (tf rd x) (fun k => tf rd (f k)) := by
  have s : PlayedB a (symB x) (fun k => symB (f k)) :=
    fun i j => ((hx i j).add (hx j i)).left half
  have c (p) : Played a (Cassette.contract p (symB x))
      (fun k => Cassette.contract p (symB (f k))) :=
    (((s 0 0).left (p 0 0)).add ((s 0 1).left (p 0 1))).add
      (((s 1 0).left (p 1 0)).add ((s 1 1).left (p 1 1)))
  exact fun i j => ((s i j).left (detB rd)).sub
    (((c (adjB rd)).left half).right (symB rd i j))

lemma PlayedB.spin (hx : PlayedB a x f) (hy : PlayedB b y g) :
    PlayedR (pairCoef a b) (jQuad x y) (fun d => jQuad (f d.1) (g d.2)) := by
  have m : PlayedB (pairCoef a b) (mm x y) (fun d => mm (f d.1) (g d.2)) :=
    fun i j => ((hx i 0).mul (hy 0 j)).add ((hx i 1).mul (hy 1 j))
  intro i
  have d : PlayedB a (angB x i) (fun k => angB (f k) i) :=
    fun j l => (hx j l).diff i
  exact ((((hx.contract hy).diff i).left (3 * half * half)).sub (m.div i)).sub
    ((d.contract hy).left half)

end

lemma PlayedR.lin {x f} (hx : PlayedR a x f) : PlayedR a (jLin x) (fun k => jLin (f k)) := by
  have d : PlayedB a (angR x) (fun k => angR (f k)) :=
    fun i j => (hx j).diff i
  exact fun i => ((((d 0 0).add (d 1 1)).diff i).add (hx i)).sub (d.tf.div i)

end

/-! ### Fixed wave bands -/

def Static (f : Fabric) := time f = 0

lemma Static.add {f g} (hf : Static f) (hg : Static g) : Static (f + g) := by
  rw [Static, map_add, hf, hg, zero_add]

lemma Static.mul {f g} (hf : Static f) (hg : Static g) : Static (f * g) := by
  rw [Static, time_mul, hf, hg, mul_zero, mul_zero, zero_add]

lemma static_const (c) : Static (algebraMap ℝ Fabric c) :=
  Yarn.ext fun _ => DFunLike.congr_fun (congrFun (fderiv_fun_const c) _) _

def idle (f _ : Fabric) := Static f
lemma staticRel : AngRel rd idle :=
  .of_id static_const (fun _ _ _ _ => Static.add) (fun _ _ _ _ => Static.mul)
    (fun _ _ hf i => by rw [rot_eq, idle, Static, ← rot_time, hf, map_zero])

section
variable {O : Two ℝ} {r : Fabric → Fabric → Prop} (h : AngRel O r)

include h

lemma prism_match {p q p' q'} (hp : rowsRel O r p p') (hq : rowsRel O r q q') :
    rowsRel O (rowsRel O r) (prism p q) (prism p' q') :=
  h.block.smul _ (h.block.sub
    (h.block.add ((h.compares_mul.outer h.lin h.lin h.orth).app hp hq)
      ((h.compares_mul.outer h.lin h.lin h.orth).app hq hp))
    (h.timesBlock.app (h.compares_innerR.app hp hq) h.rd))

end

lemma light_idle (a) : rowsRel rd idle (light a) (light a) :=
  rowsRel_rd.mpr fun _ => time_beam ..

lemma sky_idle (a) : idle (sky a) (sky a) := time_beam ..

lemma hoop_idle (a c) : rowsRel rd idle (hoop a c) (hoop a c) :=
  staticRel.row.sub (staticRel.timesRow.app (sky_idle a) (light_idle c))
    (staticRel.timesRow.app (sky_idle c) (light_idle a))

lemma panel_idle (k) : rowsRel rd (rowsRel rd idle) (panel k) (panel k) := by
  cases k with
  | none =>
    exact staticRel.timesBlock.app (staticRel.lin.smul _ (sky_idle 2))
      (prism_match staticRel (hoop_idle _ _) (light_idle _))
  | some k => exact prism_match staticRel (light_idle _) (light_idle _)

lemma panel_static (k i j) : Static (panel k i j) :=
  (rowsRel_rd.mp (rowsRel_rd.mp (panel_idle k) i)) j

lemma massTone_static (d) : Static (massTone d) :=
  staticRel.contract (panel_idle d.1) (panel_idle d.2)

lemma spinTone_static (d i) : Static (spinTone d i) :=
  rowsRel_rd.mp (staticRel.jQuad (panel_idle d.1) (panel_idle d.2)) i

lemma linTone_static (k i) : Static (linTone k i) :=
  rowsRel_rd.mp (staticRel.jLin (staticRel.littleC (panel_idle k))) i

lemma time_play (a : I → Track) {f} (hf : ∀ k, Static (f k)) :
    time (play a f) = play (fun k => rate (a k)) f := by
  rw [play, map_sum, play]
  exact Finset.sum_congr rfl fun k _ => by rw [time_mul, hf, mul_zero, zero_add, time_run, mul_comm]

lemma time_carry (A : Spin Track) (i) :
    time (carry A i) = carry (fun a c => rate (A a c)) i := by
  have h (a c) : time (hoop a c i) = 0 := rowsRel_rd.mp (hoop_idle a c) i
  simp only [carry, drag, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_smul, map_sum,
    time_mul, h,
    mul_zero, zero_add, time_run]
  simp only [mul_comm]

variable {x : X}

lemma play_pulse (a : Duo → Track) (f) (h : ∀ k, a (none, k) = 0) (h' : ∀ k, a (k, none) = 0) :
    play a f = ∑ k, ∑ l, run (a (some k, some l)) * f (some k, some l) := by
  rw [play, Fintype.sum_prod_type]
  simp [Fintype.sum_option, h, h']

lemma play_mono (hx : x.frame.Valid) (m) :
    atY x (play (mono m) massTone) = atY x (run m) * 2 := by
  rw [play_pulse]
  · simp only [mono, apply_ite run, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, map_sum, map_mul, massTone, panel,
      ← Finset.mul_sum, contract_sum hx]
  · rintro (_|k) <;> rfl
  · rintro (_|k) <;> rfl

lemma play_hookup (hx : x.frame.Valid) (A : Spin Track) (i) :
    atY x (play (hookup A) (fun d => spinTone d i)) = 2 * atY x (carry A i) := by
  rw [play_pulse]
  · have h (k l) : atY x (run (hookup A (some k, some l))) =
        hook (fun a c => atY x (run (A a c))) k l := by
      rw [hookup, hook]; split
      · rfl
      · simp
    simp only [map_sum, map_mul, h, spinTone, panel]
    rw [drag_moment hx (fun a c => run (A a c)), carry, Pi.smul_apply, map_smul, smul_eq_mul]
    rarith
  · rintro (_|k) <;> rfl
  · rintro (_|k) <;> rfl

omit [Fintype I] [Fintype J] in
lemma pairCoef_scale (a : I → Track) (b : J → Track) (c : ℝ) :
    pairCoef (c • a) (c • b) = (c * c) • pairCoef a b := by
  funext d
  simp only [pairCoef, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]

omit [Fintype I] [Fintype J] in
lemma pairCoef_right (a : I → Track) (b : J → Track) (c : ℝ) :
    pairCoef a (c • b) = c • pairCoef a b :=
  funext fun d => mul_smul_comm c (a d.1) (b d.2)

namespace Score

variable (s : Score)

lemma mesh_c (i) : s.mesh.c i = play s.amp (fun k => littleC (panel k) i) :=
  (playedB s.amp panel).shear i

lemma mesh_lin (i) : jLin s.mesh.c i = play s.amp (fun k => linTone k i) :=
  (playedB s.amp panel).shear.lin i

lemma mesh_t (i j) :
    s.mesh.t i j = (1 / 2 : ℝ) • play s.dot (fun k => panel k i j) :=
  (playB_apply ((1 / 2 : ℝ) • s.dot) panel i j).trans (play_smul ..)

lemma mesh_mass :
    contract s.mesh.t s.mesh.t = (1 / 4 : ℝ) • play (pairCoef s.dot s.dot) massTone := by
  have h := playedB ((1 / 2 : ℝ) • s.dot) panel
  refine Eq.trans (h.contract h) ?_
  rw [pairCoef_scale, play_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]; rfl

lemma mesh_quad (i) :
    jQuad s.mesh.C s.mesh.t i =
      (1 / 2 : ℝ) • play (pairCoef s.amp s.dot) (fun d => spinTone d i) := by
  refine Eq.trans ((playedB _ panel).spin (playedB ((1 / 2 : ℝ) • s.dot) panel) i) ?_
  rw [pairCoef_right, play_smul]; rfl

lemma edge_c (i) : s.edge.c i = (s.mesh.c i).fn := rfl

lemma panel_symm (k i j) : panel k i j = panel k j i := by
  cases k with
  | none => exact beacon_symm ..
  | some _ => exact prism_symm ..

lemma panel_trace (k) : panel k 1 1 = -panel k 0 0 := by
  apply eq_neg_of_add_eq_zero_right
  cases k with
  | none => exact beacon_trace
  | some _ => exact prism_trace ..

lemma time_warp (a) : time (warp a) = warp (fun d => rate (a d)) := by
  rw [warp, map_smul, time_play _ massTone_static, warp]

lemma rot_one (i) : rot i 1 = 0 := by rw [← map_one run, rot_run]

lemma time_one : time 1 = 0 := staticRel.one

def raws (f : Fabric) (g : Base) := f.fn = g

lemma raw_rel : AngRel rd raws := by
  apply AngRel.of_id
  · intro; rfl
  all_goals unfold raws; intros; subst_vars; rfl

lemma rhs_raw (i) : (rhsJ s.mesh i).fn = rhsJ s.edge i := by
  have h : Edge.Match rd raws s.mesh s.edge := by
    constructor <;> simp only [rowsRel_rd, raws] <;> intros <;> rfl
  exact rowsRel_rd.mp (raw_rel.rhsJ h) i

lemma good_law (h : s.Good) (hx : x.frame.Valid) : Law s.edge x := by
  constructor
  · intro i j
    change atY x (playB s.amp panel i j) = atY x (playB s.amp panel j i)
    rw [playB_apply, playB_apply,
      show (fun k => panel k i j) = _ from funext (fun k => panel_symm k i j)]
  · change atY x (playB s.amp panel 0 0 + playB s.amp panel 1 1) = 0
    simp [playB_apply, panel_trace, play]
  · intro i j
    change atY x (time (playB s.amp panel i j)) = 2 * atY x (s.mesh.t i j)
    rw [mesh_t, map_smul, smul_eq_mul, playB_apply, time_play _ (fun _ => panel_static ..)]
    rw [← mul_assoc]; norm_num; rfl
  · change atY x (time (1 - run s.loss - warp s.slip)) =
      atY x (-(half * contract s.mesh.t s.mesh.t))
    have hm : (fun d => rate (s.slip d)) =
      pairCoef s.dot s.dot - (4 : ℝ) • mono (rate s.loss) := funext h.mat_rate
    rw [map_sub, map_sub time, time_one, time_run, time_warp, hm, warp, play_sub,
      play_smul, mesh_mass]
    simp only [map_zero, map_sub, map_neg, map_mul, map_smul, smul_eq_mul, play_mono hx,
      half, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rarith
  · intro i
    rw [← rhs_raw]
    change atY x (time (s.echo i + carry s.momentum i)) =
      atY x (rot i (1 - run s.loss - warp s.slip) + jLin s.mesh.c i + jQuad s.mesh.C s.mesh.t i)
    have hj : (fun d => rate (s.jac d)) =
      pairCoef s.amp s.dot - hookup (fun a c => rate (s.momentum a c)) :=
      funext h.jac_rate
    rw [mesh_lin, mesh_quad, map_sub, map_sub, rot_one, rot_run, map_add, time_carry]
    simp only [echo, Pi.add_apply, Pi.neg_apply, rot_eq, playR_apply, Pi.smul_apply, map_add,
      map_neg,
      map_smul, ← rot_time, time_warp, map_sub, map_zero]
    rw [time_play _ (fun _ => linTone_static ..), time_play _ (fun _ => spinTone_static ..),
      hj, play_sub, map_sub, play_hookup hx]
    rw [show (fun d => rate (s.mat d)) = s.slip from rfl,
      show (fun k => rate (s.arc k)) = s.amp from rfl]
    simp only [smul_eq_mul]; rarith

end Score

/-! ## Equivariance and changing scores -/

lemma sum_rel {E : Type} [AddCommGroup E] [Module ℝ E] {r : E → E → Prop}
    (h : IsLinRel r) {f g : I → E} (hh : ∀ i, r (f i) (g i)) : r (∑ i, f i) (∑ i, g i) := by
  classical
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact h.add (hh i) ih

lemma rate_deriv (m : Track) (u p) :
    HasDerivAt (fun t => atY (t, p) m) (atY (u, p) (rate m)) u :=
  ((m.diff _).hasFDerivAt).comp_hasDerivAt u
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const u p))

structure Link where
  A : V 3 →ₗ[ℝ] V 3
  O : Two ℝ
  orth : OrthB O
  p : V 4
  q : V 4
  t : ℝ
  pos : 0 < t

namespace Link

variable (l : Link)

def rel (f g : Fabric) := ∀ u (R : Fr), u < l.t →
  atY (u, R, l.p) f = atY (reframe l.A l.O l.q (u, R, l.p)) g

def agrees (f g : Track) := ∀ u, u < l.t → atY (u, l.p) f = atY (u, l.q) g

lemma angRel : AngRel l.O l.rel where
  orth := l.orth
  real _ _ _ _ := rfl
  add _ _ _ _ hf hg u R hu := congrArg₂ (·+·) (hf u R hu) (hg u R hu)
  mul _ _ _ _ hf hg u R hu := congrArg₂ (·*·) (hf u R hu) (hg u R hu)
  linear _ _ _ _ _ _ _ _ _ := by
    funext
    simp only [rot_eq, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  ang f g h i u R hu := by
    -- Use covariance of the angular derivative along a comparison of parameter slices.
    let s : Series.Seam := ⟨l.A, l.O, l.orth, l.p, l.q, max 0 u, le_max_left ..⟩
    have hj : s.Joins f.fn g.fn :=
      ⟨f.cd, g.cd, fun _ _ hv => h _ _ (hv.trans_lt (max_lt l.pos hu))⟩
    exact (hj.ang i).eq u R (le_max_right ..)

/-- Scalar coefficients agree; both vanish unless `P`. -/
def weight (P : Prop) (a b : Track) := l.agrees a b ∧ (P ∨ l.agrees a 0)

def pairTest (P : Mode → Prop) (d : Duo) := P d.1 ∧ P d.2

structure Compare (s r : Score) (P : Mode → Prop) (Q : Prop) : Prop where
  panel (k) : P k →
    rowsRel l.O (rowsRel l.O l.rel) (panel k) (panel k)
  hoop (i j) : Q → rowsRel l.O l.rel (hoop i j) (hoop i j)
  arc (k) : l.weight (P k) (s.arc k) (r.arc k)
  mat (d) : l.weight (pairTest P d) (s.mat d) (r.mat d)
  jac (d) : l.weight (pairTest P d) (s.jac d) (r.jac d)
  loss : l.agrees s.loss r.loss
  momentum (i j) : l.weight Q (s.momentum i j) (r.momentum i j)

variable {l}

section
variable {a b : Track} {P : Prop}

lemma agrees.rate (h : l.agrees a b) : l.agrees (rate a) (rate b) :=
  fun u hu => (rate_deriv _ u _).unique
    ((rate_deriv b u _).congr_of_eventuallyEq ((gt_mem_nhds hu).mono h))

lemma weight.next (h : l.weight P a b) : l.weight P (rate a) (rate b) :=
  ⟨h.1.rate, h.2.imp_right (fun h => map_zero rate ▸ h.rate)⟩

lemma agrees.scale (h : l.agrees a b) (c : ℝ) : l.agrees (c • a) (c • b) :=
  fun u hu => congrArg (c • ·) (h u hu)

lemma weight.scale (h : l.weight P a b) (c : ℝ) : l.weight P (c • a) (c • b) :=
  ⟨h.1.scale c, h.2.imp_right (fun h => by simpa using h.scale c)⟩

lemma agrees.run (h : l.agrees a b) : l.rel (run a) (run b) :=
  fun _ _ hu => h _ hu

lemma weight.scalar (h : l.weight P a b) {x y} (hx : P → l.rel x y) :
    l.rel (run a * x) (run b * y) := by
  rcases h.2 with hp|hz
  · exact l.angRel.mul h.1.run (hx hp)
  intro u R hu
  rw [map_mul, map_mul, ← h.1.run u R hu, hz.run u R hu, map_zero, map_zero, zero_mul, zero_mul]

lemma weight.row (h : l.weight P a b) {x y} (hx : P → rowsRel l.O l.rel x y) :
    rowsRel l.O l.rel (run a • x) (run b • y) := by
  intro i
  simp only [Pi.smul_apply, smul_comm (l.O _ _) (run a), ← smul_add]
  exact h.scalar fun hp => hx hp i

lemma weight.block (h : l.weight P a b) {x y}
    (hx : P → rowsRel l.O (rowsRel l.O l.rel) x y) :
    rowsRel l.O (rowsRel l.O l.rel) (run a • x) (run b • y) := by
  intro i
  simp only [Pi.smul_apply, smul_comm (l.O _ _) (run a), ← smul_add]
  exact h.row fun hp => hx hp i

end

namespace Compare

variable {P : Mode → Prop} {Q : Prop} {s r : Score}
variable (h : l.Compare s r P Q)
include h

lemma warp_rel {a b} (hh : ∀ d, l.weight (pairTest P d) (a d) (b d)) :
    l.rel (warp a) (warp b) :=
  l.angRel.lin.smul _ (sum_rel l.angRel.lin fun d =>
    (hh d).scalar fun hd => l.angRel.contract (h.panel _ hd.1) (h.panel _ hd.2))

lemma echo : rowsRel l.O l.rel s.echo r.echo :=
  l.angRel.row.add (l.angRel.row.add
    (l.angRel.row.neg (l.angRel.ang (h.warp_rel h.mat)))
    (sum_rel l.angRel.row fun k =>
      (h.arc k).row fun hp => l.angRel.jLin (l.angRel.littleC (h.panel k hp))))
    (l.angRel.row.smul _ (sum_rel l.angRel.row fun d =>
      (h.jac d).row fun hd => l.angRel.jQuad (h.panel _ hd.1) (h.panel _ hd.2)))

lemma carry_rel : rowsRel l.O l.rel (carry s.momentum) (carry r.momentum) :=
  l.angRel.row.smul _ (sum_rel l.angRel.row fun i => sum_rel l.angRel.row fun j =>
    (h.momentum i j).row (h.hoop i j))

lemma mesh : Edge.Match l.O l.rel s.mesh r.mesh where
  C_ := sum_rel l.angRel.block fun k => (h.arc k).next.block (h.panel k)
  t := sum_rel l.angRel.block fun k => ((h.arc k).next.next.scale _).block (h.panel k)
  n := l.angRel.lin.sub (l.angRel.lin.sub l.angRel.one h.loss.run)
    (h.warp_rel fun d => (h.mat d).next)
  j := l.angRel.row.add h.echo h.carry_rel

lemma frames : FrameRelation (reframe l.A l.O l.q) l.O l.t l.p s.edge r.edge :=
  fun u R hu => ⟨fun i j => h.mesh.C_ i j u R hu, fun i j => h.mesh.t i j u R hu,
    h.mesh.n u R hu, fun i => h.mesh.j i u R hu⟩

lemma gauge : l.rel s.gauge r.gauge := by
  have ee (a b) : warp (a - b) = warp a - warp b := by rw [warp, play_sub, smul_sub]; rfl
  rw [Score.gauge, Score.gauge, ee, ee]
  refine l.angRel.lin.sub (h.warp_rel h.mat) (h.warp_rel fun d => ?_)
  rcases d with ⟨_|i, _|j⟩
  · exact h.mat _
  all_goals exact ⟨fun _ _=>rfl, .inr (fun _ _ => rfl)⟩

end Compare

lemma beacon_rel (h : l.rel (sky 2) (sky 2))
    (g : rowsRel l.O l.rel (light 2) (light 2))
    (y : rowsRel l.O l.rel (hoop 0 1) (hoop 0 1)) :
    rowsRel l.O (rowsRel l.O l.rel) beacon beacon :=
  l.angRel.timesBlock.app (l.angRel.lin.smul _ h) (prism_match l.angRel y g)

variable {t : ℝ}

lemma self_compare (s : Score) (ep : l.p = l.q)
    (h : ∀ k, rowsRel l.O (rowsRel l.O l.rel) (panel k) (panel k))
    (g : ∀ i j, rowsRel l.O l.rel (hoop i j) (hoop i j)) :
    l.Compare s s (fun _ => True) True := by
  have e (a) : l.agrees a a := fun _ _ => by rw [ep]
  exact ⟨fun k _ => h k, fun i j _ => g i j, fun _ => ⟨e _, .inl trivial⟩,
    fun _ => ⟨e _, .inl ⟨trivial, trivial⟩⟩, fun _ => ⟨e _, .inl ⟨trivial, trivial⟩⟩,
    e _, fun _ _ => ⟨e _, .inl trivial⟩⟩

def right (ht : 0 < t) (p : V 4) {O} (ho : OrthB O) : Link :=
  ⟨.id, O, ho, p, p, t, ht⟩

def left (ht : 0 < t) (p q : V 4) (A : V 3 →ₗ[ℝ] V 3) : Link :=
  ⟨A, rd, .rd_orth, p, q, t, ht⟩

lemma right_compare (s : Score) (ht : 0 < t) (p) {O} (ho : OrthB O) :
    (right ht p ho).Compare s s (fun _ => True) True := by
  let l := right ht p ho
  have h (a) : l.rel (sky a) (sky a) := fun _ _ _ => rfl
  have g (a) : rowsRel l.O l.rel (light a) (light a) := by
    intro i u R hu
    change _ = turn O R i.succ a
    rw [turn_screen]; rfl
  have y (a b) : rowsRel l.O l.rel (hoop a b) (hoop a b) :=
    l.angRel.row.sub (l.angRel.timesRow.app (h a) (g b)) (l.angRel.timesRow.app (h b) (g a))
  refine self_compare s rfl (fun k => ?_) y
  cases k with
  | none => exact beacon_rel (h _) (g _) (y _ _)
  | some _ => exact prism_match l.angRel (g _) (g _)

variable {ht : 0 < t} {p q : V 4} {A : V 3 →ₗ[ℝ] V 3}

lemma left_rel {f g} (h : ∀ u (R : Fr), u < t →
    atY (u, R, p) f = atY (u, (fun i => A (R i)), q) g) : (left ht p q A).rel f g := by
  intro u R hu
  change _ = atY (u, (fun i => A (turn rd R i)), q) g
  rw [turn_rd]; exact h u R hu

lemma prism_neg (x y) : prism (-x) (-y) = prism x y := by
  funext i j
  simp [prism, outer, innerR_eq]

lemma prism_neg_right (x y) : prism x (-y) = -prism x y := by
  funext i j
  simp [prism, outer, innerR_eq]
  rw [← smul_neg]; congr 1; ring

lemma parity_compare (s : Score) (ht : 0 < t) (p) :
    (left ht p p (-LinearMap.id)).Compare s s (fun _ => True) True := by
  let l := left ht p p (-LinearMap.id)
  have h (a) : l.rel (sky a) (-sky a) := left_rel fun _ R _ => (neg_neg (R 0 a)).symm
  have g (a) : rowsRel l.O l.rel (light a) (-light a) :=
    rowsRel_rd.mpr fun i => left_rel fun _ R _ => (neg_neg (R i.succ a)).symm
  have w (a b) := l.angRel.timesRow.app (h a) (g b)
  simp only [neg_smul, smul_neg, neg_neg] at w
  have y (a b) : rowsRel l.O l.rel (hoop a b) (hoop a b) :=
    l.angRel.row.sub (w a b) (w b a)
  refine self_compare s rfl (fun k => ?_) y
  cases k with
  | none =>
    have r := l.angRel.timesBlock.app (l.angRel.lin.smul (-4) (h 2))
      (prism_match l.angRel (y 0 1) (g 2))
    rw [prism_neg_right, smul_neg (-4 : ℝ), neg_smul ((-4 : ℝ) • sky 2), smul_neg, neg_neg] at r
    exact r
  | some k =>
    have r := prism_match l.angRel (g k.1) (g k.2)
    rw [prism_neg] at r
    exact r

end Link

def Mute (t : ℝ) (p : V 4) (a : Track) := ∀ u, u < t → atY (u, p) a = 0

variable {t : ℝ} {p : V 4}

lemma Mute.zero : Mute t p 0 := fun _ _=>rfl

lemma Mute.next {a} (h : Mute t p a) : Mute t p (rate a) :=
  fun u hu => (rate_deriv a u p).unique
    ((hasDerivAt_const u 0).congr_of_eventuallyEq ((gt_mem_nhds hu).mono h))

namespace Score

abbrev introD : Duo := (none, none)

structure Solo (s : Score) (t : ℝ) (p : V 4) : Prop where
  arc (k) : Mute t p (s.arc (some k))
  mat (d) : d ≠ introD → Mute t p (s.mat d)
  jac (d) : d ≠ introD → Mute t p (s.jac d)
  loss : Mute t p s.loss
  mom (i j) : Mute t p (s.momentum i j)

structure Quiet (s : Score) (t : ℝ) (p : V 4) : Prop where
  arc (k) : Mute t p (s.arc k)
  mat (d) : Mute t p (s.mat d)
  jac (d) : Mute t p (s.jac d)
  loss : Mute t p s.loss
  mom (i j) : Mute t p (s.momentum i j)

end Score

namespace Link
variable {l : Link} {s r : Score}

lemma mute_agrees {a b} (ha : Mute l.t l.p a) (hb : Mute l.t l.q b) : l.agrees a b :=
  fun _ hu => (ha _ hu).trans (hb _ hu).symm

lemma mute_weight {a b P} (ha : Mute l.t l.p a) (hb : Mute l.t l.q b) : l.weight P a b :=
  ⟨mute_agrees ha hb, .inr (mute_agrees ha .zero)⟩

lemma solo_compare (hs : s.Solo l.t l.p) (hr : r.Solo l.t l.q)
    (hp : rowsRel l.O (rowsRel l.O l.rel) beacon beacon)
    (ha : l.agrees (s.arc none) (r.arc none))
    (hm : l.agrees (s.mat Score.introD) (r.mat Score.introD))
    (hj : l.agrees (s.jac Score.introD) (r.jac Score.introD)) :
    l.Compare s r (· = none) False where
  panel _ h := h.symm ▸ hp
  hoop _ _ h := h.elim
  arc
    | none => ⟨ha, .inl rfl⟩
    | some _ => mute_weight (hs.arc _) (hr.arc _)
  mat d := by
    by_cases h : d = Score.introD
    · subst d; exact ⟨hm, .inl ⟨rfl, rfl⟩⟩
    · exact mute_weight (hs.mat d h) (hr.mat d h)
  jac d := by
    by_cases h : d = Score.introD
    · subst d; exact ⟨hj, .inl ⟨rfl, rfl⟩⟩
    · exact mute_weight (hs.jac d h) (hr.jac d h)
  loss := mute_agrees hs.loss hr.loss
  momentum _ _ := mute_weight (hs.mom _ _) (hr.mom _ _)

lemma beacon_axis {A : V 3 →ₗ[ℝ] V 3} (hz : ∀ v, A v 2 = v 2)
    (hr : ∀ v w, A v 0 * A w 1 - A v 1 * A w 0 = v 0 * w 1 - v 1 * w 0)
    (ht : 0 < t) (p q) :
    rowsRel rd (rowsRel rd (left ht p q A).rel) beacon beacon :=
  beacon_rel (left_rel fun _ _ _ => (hz _).symm)
    (rowsRel_rd.mpr fun _ => left_rel fun _ _ _ => (hz _).symm)
    (rowsRel_rd.mpr fun _ => left_rel fun _ _ _ => (hr ..).symm)

lemma axial_compare {A : V 3 →ₗ[ℝ] V 3} (hz : ∀ v, A v 2 = v 2)
    (hr : ∀ v w, A v 0 * A w 1 - A v 1 * A w 0 = v 0 * w 1 - v 1 * w 0)
    (ht : 0 < t) (h : s.Solo t p) :
    (left ht p p A).Compare s s (· = none) False :=
  solo_compare h h (beacon_axis hz hr ht p p) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Link

lemma play_at (a : I → Track) (f) :
    atY x (play a f) = ∑ i, atY (seek x) (a i) * atY x (f i) := by
  simp [play, at_run]

lemma play_off {a : I → Track} (h : ∀ k, atY (seek x) (a k) = 0) (f) :
    atY x (play a f) = 0 := by simp [play_at, h]

lemma warp_off {a} (h : ∀ d, atY (seek x) (a d) = 0) : atY x (warp a) = 0 := by
  simp [warp, play_off h]

namespace Score

variable {s : Score}

lemma Solo.gauge_off (h : s.Solo t x.par) (hx : x.u < t) : atY x s.gauge = 0 := by
  refine warp_off fun d => ?_
  rw [Pi.sub_apply, map_sub]
  by_cases hd : d = introD
  · subst d; exact sub_self _
  have e : s.warpBase d = 0 := by
    rcases d with ⟨_|i, _|j⟩
    · exact (hd rfl).elim
    all_goals rfl
  rw [e, map_zero, sub_zero]
  exact h.mat _ hd _ hx

lemma Solo.shear (h : s.Solo t x.par) (hx : x.u < t) (i) :
    s.edge.c i x = atY (seek x) (s.amp none) * atY x (littleC beacon i) := by
  change atY x (s.mesh.c i) = _
  have off (k) : atY (seek x) (s.amp (some k)) = 0 := (h.arc _).next _ hx
  rw [mesh_c, play_at, Fintype.sum_option]
  simp [off, panel]

lemma seeded (ht : 0 < t) (h : ∀ p, s.Quiet t p) : Seeded s.edge where
  smoothC i j := (s.mesh.C i j).cd
  smoothT i j := (s.mesh.t i j).cd
  smoothN := s.mesh.n.cd
  smoothJ i := (s.mesh.j i).cd
  quietC x hx i j := by
    change atY x (playB _ panel i j) = 0
    rw [playB_apply]
    exact play_off (fun k => ((h _).arc k).next _ (hx.trans_lt ht)) _
  quietT x hx i j := by
    change atY x (s.mesh.t i j) = 0
    rw [mesh_t, map_smul, play_off, smul_zero]
    exact fun k => ((h _).arc k).next.next _ (hx.trans_lt ht)
  quietN x hx := by
    change atY x (1 - run s.loss - warp s.slip) = 1
    rw [map_sub, map_sub, map_one, warp_off, sub_zero, at_run]
    · have z : atY (seek x) s.loss = 0 := (h _).loss _ (hx.trans_lt ht)
      rw [z, sub_zero]
    exact fun d => ((h _).mat d).next _ (hx.trans_lt ht)
  quietJ x hx i := by
    change atY x (s.echo i + carry s.momentum i) = 0
    have mom (a c) : atY x (run (s.momentum a c)) = 0 := (h _).mom _ _ _ (hx.trans_lt ht)
    have w : atY x (rot i (warp s.mat)) = 0 := by
      rw [warp, map_smul, map_smul]
      have a : rot i (play s.mat massTone) = _ :=
        Played.diff (a := s.mat) rfl i
      rw [a, play_off, smul_zero]
      exact fun d => (h _).mat d _ (hx.trans_lt ht)
    have a (k) : atY (seek x) (s.arc k) = 0 := (h _).arc k _ (hx.trans_lt ht)
    have b (d) : atY (seek x) (s.jac d) = 0 := (h _).jac d _ (hx.trans_lt ht)
    simp [echo, carry, drag, Finset.sum_apply, mom, playR_apply, rot_eq, w, play_off a, play_off b]

end Score

/-! ## Layering waveforms -/

lemma rate_mul (a b) : rate (a * b) = a * rate b + b * rate a := strand_mul ..

lemma mono_add (m n d) : mono (m + n) d = mono m d + mono n d := by
  rcases d with ⟨_|_, _|_⟩ <;> simp [mono]
  split <;> simp

lemma hookup_add (a b d) : hookup (a + b) d = hookup a d + hookup b d := by
  rcases d with ⟨_|_, _|_⟩ <;> simp [hookup]
  split <;> simp

namespace Score

def layer (s r : Score) : Score where
  arc := s.arc + r.arc
  loss := s.loss + r.loss
  momentum := s.momentum + r.momentum
  mat := s.mat + r.mat
  jac := s.jac + r.jac + pairCoef s.amp r.amp

variable (s r : Score)

lemma amp_layer (k) : (s.layer r).amp k = s.amp k + r.amp k := map_add _ _ _
lemma dot_layer (k) : (s.layer r).dot k = s.dot k + r.dot k := by
  rw [dot, amp_layer, map_add]; rfl
lemma slip_layer (d) : (s.layer r).slip d = s.slip d + r.slip d := map_add _ _ _

variable {s r}

/-- Layer in a waveform supported on plateaus of the previous one. -/
lemma layer_good (hs : s.Good) (hr : r.Good)
    (hd : ∀ y : Cue, (∀ k, atY y (s.dot k) = 0) ∨
      (∀ k, atY y (r.amp k) = 0 ∧ atY y (r.dot k) = 0)) : (s.layer r).Good := by
  constructor
  · intro d
    rw [slip_layer, map_add, hs.mat_rate, hr.mat_rate,
      show (s.layer r).loss = s.loss + r.loss from rfl, map_add, mono_add]
    refine Yarn.ext fun y => ?_
    simp only [pairCoef, dot_layer, map_add, map_mul, map_sub, map_smul, smul_eq_mul]
    rcases hd y with h|h
    · simp only [h]; rarith
    · simp only [fun k => (h k).2]; rarith
  · intro d
    have e : (fun i j => rate ((s.layer r).momentum i j)) =
        (fun i j => rate (s.momentum i j)) + (fun i j => rate (r.momentum i j)) :=
      funext fun _ => funext fun _ => map_add _ _ _
    rw [e, hookup_add]
    change rate (s.jac d + r.jac d + s.amp d.1 * r.amp d.2) = _
    rw [map_add, map_add, hs.jac_rate, hr.jac_rate, rate_mul, ← dot, ← dot]
    refine Yarn.ext fun y => ?_
    simp only [pairCoef, dot_layer, amp_layer, map_add, map_mul, map_sub]
    rcases hd y with h|h
    · simp only [h]; rarith
    · simp only [fun k => (h k).1]; rarith

end Score

def windup (b : Track) : Track := Yarn.of
  ((Silk.primitive (run b).cd).comp
    (contDiff_fst.prodMk ((contDiff_const (c:= (0 : Fr))).prodMk contDiff_snd)))

lemma run_windup (b) : (run (windup b)).fn = primitive (run b).fn := rfl

lemma run_injective : Function.Injective run := by
  intro a b h
  refine Yarn.ext fun y => ?_
  exact congrArg (atY (y.1, (0 : Fr), y.2)) h

lemma rate_windup (b) : rate (windup b) = b := by
  apply run_injective
  rw [← time_run]
  exact Subtype.ext (dt_primitive (run b).cd)

lemma Link.agrees.wind {l : Link} {a b} (h : l.agrees a b) :
    l.agrees (windup a) (windup b) :=
  fun _ hu => intervalIntegral.integral_congr
    (f := fun v => atY (v, l.p) a) (g := fun v => atY (v, l.q) b)
    (fun _ hv => h _ (hv.2.trans_lt (max_lt l.pos hu)))

def pad (b : Track) : Mode → Track
  | none => b
  | some _ => 0

def padD (b : Track) (d : Duo) := if d = Score.introD then b else 0

def cost (b : Track) := windup (rate b * rate b)

def introScore (b : Track) : Score where
  arc := pad (windup b)
  loss := 0
  momentum := 0
  mat := padD (windup (cost b))
  jac := padD ((1 / 2 : ℝ) • (b * b))

lemma intro_amp (b) : (introScore b).amp = pad b := by
  ext k
  cases k <;> simp [introScore, Score.amp, pad, rate_windup]

lemma intro_dot (b) : (introScore b).dot = pad (rate b) := by
  funext k
  cases k <;> simp [Score.dot, intro_amp, pad]

lemma intro_slip (b) : (introScore b).slip = padD (cost b) := by
  funext d
  by_cases h : d = Score.introD <;> simp [Score.slip, introScore, padD, h, rate_windup]

lemma intro_good (b) : (introScore b).Good := by
  constructor
  · intro d
    rw [intro_slip, intro_dot]
    rcases d with ⟨_|_, _|_⟩ <;>
      simp [padD, Score.introD, pairCoef, pad, cost, rate_windup, introScore, mono]
  · intro d
    rw [intro_amp, intro_dot]
    rcases d with ⟨_|_, _|_⟩ <;>
      simp [padD, Score.introD, pairCoef, pad, introScore, hookup]
    refine Yarn.ext fun _ => ?_
    rw [rate_mul]
    simp only [map_add, map_mul, map_smul, smul_eq_mul]
    rarith

structure Lead (s : Score) (b : Track) : Prop where
  arc : s.arc none = windup b
  mat : s.mat Score.introD = windup (cost b)
  jac : s.jac Score.introD = (1 / 2 : ℝ) • (b * b)

lemma intro_lead (b) : Lead (introScore b) b :=
  by constructor <;> simp [introScore, pad, padD]

lemma Lead.amp {s b} (h : Lead s b) : s.amp none = b := by rw [Score.amp, h.arc, rate_windup]
lemma Lead.dot {s b} (h : Lead s b) : s.dot none = rate b := by rw [Score.dot, h.amp]
lemma Lead.slip {s b} (h : Lead s b) : s.slip Score.introD = cost b := by
  rw [Score.slip, h.mat, rate_windup]

lemma intro_solo (b t p) : (introScore b).Solo t p where
  arc _ := .zero
  mat _ hd := by simp only [introScore, padD, ite_eq_right hd]; exact .zero
  jac _ hd := by simp only [introScore, padD, ite_eq_right hd]; exact .zero
  loss := .zero
  mom _ _ := .zero

lemma Link.agrees.mul {l : Link} {a b c d} (h : l.agrees a b) (h' : l.agrees c d) :
    l.agrees (a * c) (b * d) :=
  fun _ hu => congrArg₂ (·*·) (h _ hu) (h' _ hu)

lemma Link.causality {s r : Score} {a b} {q : V 4} (ht : 0 < t)
    (hs : s.Solo t p) (hr : r.Solo t q)
    (ha : Lead s a) (hb : Lead r b)
    (h : (left ht p q .id).agrees a b) :
    (left ht p q .id).Compare s r (·=none) False := by
  refine solo_compare hs hr (beacon_axis (fun _ => rfl) (fun _ _ => rfl) ht p q) ?_ ?_ ?_
  · rw [ha.arc, hb.arc]; exact h.wind
  · rw [ha.mat, hb.mat]; exact (h.rate.mul h.rate).wind.wind
  · rw [ha.jac, hb.jac]; exact (h.mul h).scale _

lemma Mute.wind {a} (h : Mute t p a) (ht : 0 < t) : Mute t p (windup a) :=
  fun u hu => (intervalIntegral.integral_congr (f := fun v => atY (v, p) a)
    (a := 0) (b := u) (μ := MeasureTheory.volume) (g := fun _ => 0)
    (fun _ hv => h _ (hv.2.trans_lt (max_lt ht hu)))).trans (by simp)

lemma Mute.add {a b} (ha : Mute t p a) (hb : Mute t p b) : Mute t p (a + b) :=
  fun _ hu => by rw [map_add, ha _ hu, hb _ hu, zero_add]

lemma Mute.mul {b} (h : Mute t p b) (a) : Mute t p (a * b) :=
  fun _ hu => by rw [map_mul, h _ hu, mul_zero]

lemma Lead.quiet {s b} (h : Lead s b) (ht : 0 < t)
    (hs : s.Solo t p) (hb : Mute t p b) : s.Quiet t p where
  loss := hs.loss
  mom := hs.mom
  arc
    | none => by rw [h.arc]; exact hb.wind ht
    | some _ => hs.arc _
  mat d := by
    by_cases hd : d = Score.introD
    · subst d
      rw [h.mat]
      exact ((hb.next.mul _).wind ht).wind ht
    exact hs.mat d hd
  jac d := by
    by_cases hd : d = Score.introD
    · subst d
      rw [h.jac]
      intro u hu
      rw [map_smul, map_mul, hb u hu, zero_mul, smul_zero]
    exact hs.jac d hd

lemma Score.Solo.layer {s r : Score} (hs : s.Solo t p) (hr : r.Quiet t p) :
    (s.layer r).Solo t p where
  loss := hs.loss.add hr.loss
  mom i j := (hs.mom i j).add (hr.mom i j)
  arc k := (hs.arc k).add (hr.arc _)
  mat d hd := (hs.mat d hd).add (hr.mat _)
  jac d hd := ((hs.jac d hd).add (hr.jac _)).add ((hr.arc d.2).next.mul _)

/-! ## A fast kick -/

abbrev Key := Yarn (V 4)
def repeatKey : Key →ₐ[ℝ] Track := preY contDiff_snd

lemma rate_repeat (a) : rate (repeatKey a) = 0 :=
  Yarn.ext fun (u, p) => (rate_deriv _ u p).unique (hasDerivAt_const u (atY p a))

structure Kick where
  eps : ℝ
  center : ℝ
  drop : Key
  spin : Spin Key

namespace Kick
variable (k : Kick)

def tune (p : V 4) : Tune := (atY p k.drop, hook (fun a c => atY p (k.spin a c)))

lemma tune_cd : ContDiff ℝ ∞ k.tune :=
  k.drop.cd.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => by
    by_cases h : i.2 = j.2
    · simp only [hook, ite_eq_left h]; exact (k.spin _ _).cd
    · simp only [hook, ite_eq_right h]; exact contDiff_const)

def beat (u : ℝ) := (u - k.center) / k.eps ^ 2

lemma beat_deriv (u) : HasDerivAt k.beat (k.eps ^ 2)⁻¹ u := by
  rw [← one_div]; exact ((hasDerivAt_id' u).sub_const k.center).div_const (k.eps ^ 2)

def Fits := k.eps ≠ 0 ∧ ∀ p, (k.tune p).Fits

def strike {f : Tune → Shape} (hf : Joint f) : Track :=
  Yarn.of (ContDiff.comp hf (f := fun y : Cue => (k.beat y.1, k.tune y.2))
    (((contDiff_fst.sub contDiff_const).div_const _).prodMk (k.tune_cd.comp contDiff_snd)))

lemma at_strike {f : Tune → Shape} (hf : Joint f) (u p) :
    atY (u, p) (k.strike hf) = atY (k.beat u) (f (k.tune p)) := rfl

lemma rate_strike {f : Tune → Shape} (hf : Joint f) :
    rate (k.strike hf) = (k.eps ^ 2)⁻¹ • k.strike hf.diff := by
  refine Yarn.ext fun (u, p) => ?_
  rw [map_smul, at_strike, smul_eq_mul, mul_comm]
  exact (rate_deriv _ _ _).unique
    (((f (k.tune p)).deriv _).comp u (k.beat_deriv u))

def signal := k.strike (Joint.const ramp)

def score : Score where
  arc
    | none => 0
    | some i => (k.eps ^ 2) • k.eps • k.strike (Tune.joint_lift i)
  loss := k.signal * repeatKey k.drop
  momentum a c := (k.eps ^ 2) • (k.signal * repeatKey (k.spin a c))
  mat
    | (some i, some j) => (k.eps ^ 2) • k.strike (Tune.joint_satin i j)
    | _ => 0
  jac
    | (some i, some j) => (k.eps ^ 2) • k.strike (Tune.joint_knot i j)
    | _ => 0

variable {k}

lemma rate_square (h : k.eps ≠ 0) {f : Tune → Shape} (hf : Joint f) :
    rate ((k.eps ^ 2) • k.strike hf) = k.strike hf.diff := by
  rw [map_smul, rate_strike, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ h), one_smul]

lemma amp_some (h : k.eps ≠ 0) (i) :
    k.score.amp (some i) = k.eps • k.strike (Tune.joint_loop i) := by
  rw [Score.amp]
  simp only [score]
  rw [smul_comm, map_smul, rate_square h]
  congr 1
  exact Yarn.ext fun (u, p) => by rw [at_strike, at_strike, Tune.D_lift]

lemma amp_none : k.score.amp none = 0 := map_zero _

lemma dot_some (h : k.eps ≠ 0) (i) :
    k.score.dot (some i) = k.eps⁻¹ • k.strike (Tune.joint_loop i).diff := by
  rw [Score.dot, amp_some h, map_smul, rate_strike, smul_smul, ← inv_pow,
    sq, mul_inv_cancel_left₀ h]

lemma dot_none : k.score.dot none = 0 := by rw [Score.dot, amp_none, map_zero]

lemma slip_some (h : k.eps ≠ 0) (i j) :
    k.score.slip (some i, some j) = k.strike (Tune.joint_satin i j).diff :=
  rate_square h _

lemma rate_loss :
    rate k.score.loss = repeatKey k.drop * ((k.eps ^ 2)⁻¹ • k.strike (Joint.const (D ramp))) := by
  simp only [score, signal, rate_mul, rate_repeat, mul_zero, zero_add, rate_strike]

lemma rate_mom (h : k.eps ≠ 0) (a c) :
    rate (k.score.momentum a c) =
      repeatKey (k.spin a c) * k.strike (Joint.const (D ramp)) := by
  simp only [score, signal, map_smul, rate_mul, rate_repeat, mul_zero, zero_add, rate_strike]
  rw [← mul_smul_comm, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ h), one_smul]

lemma good (h : k.eps ≠ 0) : k.score.Good := by
  constructor
  · rintro ⟨_|i, _|j⟩
    all_goals simp only [pairCoef, mono]
    any_goals rw [dot_none, Score.slip]; simp [score]
    rw [dot_some h, dot_some h, slip_some h, rate_loss, rate_strike]
    refine Yarn.ext fun (u, p) => ?_
    have q : atY (u, p) (repeatKey k.drop) = (k.tune p).1 := rfl
    by_cases e : i = j
    all_goals
      simp only [map_smul, map_sub, map_mul, at_strike, Tune.D_satin, Tune.weight,
        e, ↓reduceIte, q, map_zero, smul_eq_mul, ← inv_pow]
      rarith
  · rintro ⟨_|i, _|j⟩
    all_goals simp only [pairCoef, hookup]
    · rw [amp_none, zero_mul, sub_self]; exact map_zero _
    · rw [amp_none, zero_mul, sub_self]; exact map_zero _
    · rw [dot_none, mul_zero, sub_self]; exact map_zero _
    rw [rate_mom h, amp_some h, dot_some h]
    simp only [score]
    rw [rate_square h]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ h, one_smul]
    refine Yarn.ext fun (u, p) => ?_
    have q : (k.tune p).2 i j = if i.2 = j.2 then atY (u, p) (repeatKey (k.spin i.1 j.1)) else 0 :=
      rfl
    by_cases e : i.2 = j.2 <;>
      simp only [map_sub, map_mul, at_strike, Tune.D_knot, q, e, ↓reduceIte, map_smul, smul_eq_mul]
    rw [map_zero, zero_mul]

lemma arc_off {y : Cue} (hy : 1 / 4 < |k.beat y.1|) (i) :
    atY y (k.score.arc i) = 0 := by
  rcases y with ⟨u, p⟩
  cases i with
  | none => rfl
  | some i =>
    simp only [score, map_smul, at_strike, Tune.short_lift _ _ _ hy, smul_zero]

lemma mat_off (g : k.Fits) {y : Cue} (hy : 1 / 4 < |k.beat y.1|) (d) :
    atY y (k.score.mat d) = 0 := by
  rcases y with ⟨u, p⟩
  rcases d with ⟨_|i, _|j⟩ <;>
    simp [score, at_strike, Tune.short_satin (g.2 _) _ _ _ hy]

lemma jac_off (g : k.Fits) {y : Cue} (hy : 1 / 4 < |k.beat y.1|) (d) :
    atY y (k.score.jac d) = 0 := by
  rcases y with ⟨u, p⟩
  rcases d with ⟨_|i, _|j⟩ <;>
    simp [score, at_strike, Tune.short_knot (g.2 _) _ _ _ hy]

lemma amp_off (h : k.eps ≠ 0) {y : Cue} (hy : 1 / 4 < |k.beat y.1|) (i) :
    atY y (k.score.amp i) = 0 := by
  rcases y with ⟨u, p⟩
  cases i with
  | none => rw [amp_none, map_zero]
  | some i => rw [amp_some h, map_smul, at_strike, Tune.short_loop _ _ _ hy, smul_zero]

lemma dot_off (h : k.eps ≠ 0) {y : Cue} (hy : 1 / 4 < |k.beat y.1|) (i) :
    atY y (k.score.dot i) = 0 := by
  rcases y with ⟨u, p⟩
  cases i with
  | none => rw [dot_none, map_zero]
  | some i => rw [dot_some h, map_smul, at_strike, (Tune.short_loop _ _).diff _ hy, smul_zero]

lemma slip_off (g : k.Fits) {y : Cue} (hy : 1 / 4 < |k.beat y.1|) (d) :
    atY y (k.score.slip d) = 0 := by
  rcases y with ⟨u, p⟩
  rcases d with ⟨_|i, _|j⟩
  any_goals exact congrArg (atY _) (map_zero rate)
  rw [slip_some g.1, at_strike, (Tune.short_satin (g.2 _) _ _).diff _ hy]

lemma quiet (g : k.Fits) (early : ∀ u, u < t → k.beat u < -(1 / 4)) :
    k.score.Quiet t p := by
  have h (u) (hu : u < t) : 1 / 4 < |k.beat (u, p).1| := lt_abs.mpr (.inr (by
    simpa only [lt_neg] using early u hu))
  refine ⟨fun _ u hu => arc_off (h u hu) _, fun _ u hu => mat_off g (h u hu) _,
    fun _ u hu => jac_off g (h u hu) _, ?_, ?_⟩
  · intro u hu; simp [score, signal, at_strike, ramp_low (early u hu).le]
  · intro i j u hu; simp [score, signal, at_strike, ramp_low (early u hu).le]

lemma layer_good {s : Score} (hs : s.Good) (g : k.Fits)
    (plateau : ∀ y : Cue, |k.beat y.1| ≤ 1 / 4 → ∀ i, atY y (s.dot i) = 0) :
    (s.layer k.score).Good :=
  Score.layer_good hs (good g.1) fun y =>
    (le_or_gt |k.beat y.1| (1 / 4)).imp (plateau y)
      (fun h _ => ⟨amp_off g.1 h _, dot_off g.1 h _⟩)

lemma layer_lead {s b} (h : Lead s b) (k : Kick) :
    Lead (s.layer k.score) b := by
  constructor
  · simpa [Score.layer, score] using h.arc
  · simpa [Score.layer, score, Score.introD] using h.mat
  simpa [Score.layer, pairCoef, Score.introD, amp_none, score, Score.amp] using h.jac

end Kick

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile
