module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Pieces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# From division to the nonlinear velocity and force

* We first add the frame coefficients and use the cancellation in
  the drift, arriving at estimates on the full correction and its
  lag.
* We work also in sharp mode: enhanced setting, testing against
  vectors orthogonal to momentum.
* The important parts of the nonlinear change of tang and aff are
  controlled by two fields that have good estimates even in sharp
  mode: the transverse part of beta and the velocity-slot part of h.
* We estimate the corrected force, assuming the equation.
* Checking regularity of `corr`.
* The force equation.
* Scans of the derivative of the error; for the projectivized
  error in the enhanced setting, with improved size too.
* `Device.Basic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Bichar Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open scoped ChartNotation

open Hue ContinuousLinearMap Radial
open Function (uncurry)

open Tier Mode

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section Velocity

variable {S : Stage}

local notation "P" => S.P
local notation "B" => S.P.B
local notation "q₀" => S.q₀
local notation "k" => S.k
local notation "ε" => S.ε
local notation "A" => S.A
local notation "τ" => S.τ
local notation "η" => S.η

variable {n m : ℕ} {c : Hue} {a : Hy ℝ} {r : Tier} {u : Mode}

/-! ## Detecting scans -/

namespace Scan

variable {f : Hy (Q → F)} {q : Hy Q}

lemma val (h : Scan S n c a f) (hq : Here S q) :
    ‖f q‖ ≲[B] a := by
  obtain ⟨j,t,ht,e⟩ := hq
  have d : Ev (‖f q‖ = ‖f (pulse S j t)‖) :=
    e.mono fun e => congrArg (fun z => ‖f z‖) e.symm
  ugrow [d,h.reg.val j ht]

lemma little (h : Scan S n tiny a f) (hq : Here S q) :
    ‖f q‖ ≺₀[B] a := by
  obtain ⟨j,t,ht,e⟩ := hq
  have d : Ev (‖f q‖ = ‖f (pulse S j t)‖) :=
    e.mono fun e => congrArg (fun z => ‖f z‖) e.symm
  ugrow [d,(h.reg.color ht).little j]

lemma apply {f : Hy (Q → E →L[ℝ] F)} (h : Scan S n c a f) (v : E) :
    Scan S n c a (fun q => f q v) :=
  h.map (ContinuousLinearMap.apply ℝ F v)

lemma clm [FiniteDimensional ℝ E] {f : Hy (Q → E →L[ℝ] F)}
    (h : ∀ v : E, Scan S n c a (fun q => f q v)) :
    Scan S n c a f := by
  let e := Module.finBasis ℝ E
  let L (i) : F →L[ℝ] E →L[ℝ] F :=
    smulRightL ℝ _ _ ((e.coord i).toContinuousLinearMap)
  refine (Scan.sum Finset.univ _ (fun i _ => (h (e i)).map (L i))).congr fun q _ => ?_
  apply Ev.of_forall
  intro
  apply DFunLike.ext
  intro v
  rw [sum_apply]
  change ∑ i, e.repr v i • f q (e i) = _
  simp only [← map_smul, ← map_sum, e.sum_repr]

end Scan

namespace Track

lemma pi {ι : Type} [Fintype ι] {f : Hy (Q → ι → F)}
    (h : ∀ i, Track S n r u (fun q => f q i)) :
    Track S n r u f := by
  classical
  let L (i : ι) := ContinuousLinearMap.single ℝ (fun _ => F) i
  refine (Track.sum Finset.univ _ (fun i _ => (h i).map (L i))).congr
    fun _ _ => .of_forall ?_
  intro
  funext i
  simp [L,Finset.sum_apply,Pi.single_apply]

lemma dots {f : Hy (Q → V₃)}
    (h : ∀ v, Track S n r u (fun q => f q ⬝ᵥ v)) :
    Track S n r u f :=
  .pi fun i => (h (Pi.single i 1)).congr fun _ _ => .of_forall (dotProduct_single_one ..)

lemma smul {f : Hy (Q → F)} {g : Hy (Q → ℝ)}
    (hf : Track S n r u f) (hg : Slow S.R m 1 g q₀) (hm : n+2 ≤ m) :
    Track S n r u (fun q => g q • f q) :=
  hf.left (lsmul ℝ ℝ) hg hm

lemma act {f : Hy (Q → ℝ)} {g : Hy (Q → F)}
    (hf : Track S n r u f) (hg : Slow S.R m 1 g q₀) (hm : n+2 ≤ m) :
    Track S n r u (fun q => f q • g q) :=
  hf.right (lsmul ℝ ℝ) hg hm

end Track

/-! ## h and its slot -/

lemma BoostJet.affine {b : Budget} {d : Hy ℝ} {f : Hy (F → G)}
    {x : Hy F} {t : Hy E} (ht : ‖t‖ ≲[b] 1) (L : E →L[ℝ] F)
    (h : BoostJet b n d a f (x + d • L t)) :
    JetAt b n a (fun z => f (x + d • L z)) t := by
  have v : JetAt b n 1 (fun z => L z - L t) t :=
    (JetAt.of_clm (.const _) (by vgrow [ht])).sub (.const (by vgrow [ht]))
  have w : JetAt b n a (boost d f (x + d • L t)) (L t - L t) := by
    simpa only [sub_self] using h.jet
  have e := v.comp_left w (.const _)
  unfold boost at e
  simpa only [smul_sub, add_assoc, add_sub_cancel] using e

lemma Stage.increment (S : Stage) :
    Scan S (S.k+31) linear (S.A*S.ε) (fun q => S.s.h q.1) where
  reg := {
    jet := fun j ht => BoostJet.affine ht (ContinuousLinearMap.fst ..)
      (S.h_jet (Here.instance_of (j := j) ht).close.fst)
    color := fun {t} ht => S.test_h.short (S.ε • t.1) (by vgrow [S.seed,ht]) }

section

variable (S)

/-- Whether sharp mode is available. -/
def Enabled (u : Mode) : Prop := u = sharp → S.Enhanced

lemma Enabled.normal : Enabled S normal := fun h => nomatch h

lemma Stage.d_increment :
    Scan S (k+30) linear A (fun q => fderiv ℝ S.s.h q.1) := by
  refine .clm fun v => ((S.increment.direction (v,0)).mono (by ugrow [])).congr
    fun q hq => ?_
  filter_upwards [S.h_diff hq.close.fst] with _ h
  exact DFunLike.congr_fun (h.hasFDerivAt.comp q hasFDerivAt_fst).fderiv (v,0)

def Scene.slot (s : Scene) (q : Q) : X :=
  s.h q.1 *ᵥ s.L q

lemma Stage.slot_dir (e : Enabled S u) (v : Q) :
    Scan S (k+30) (u.sharpen linear) A (dir S.s.slot v) := by
  have main : Scan S (k+30) (u.sharpen linear) A
      (fun q => fderiv ℝ S.s.h q.1 v.1 *ᵥ S.s.L q) := by
    have h := (S.d_increment.apply v.1).right mulVecB (.slow S.L (by omega))
    cases u
    · exact h
    · exact h.negligible fun q hq => by
        have d := (e rfl).slot (v := v.1) (.const _) hq.close
        change ‖fderiv ℝ S.s.h q.1 v.1 *ᵥ S.s.L q‖ ≺₀[B] _
        ugrow [d,(e rfl).A_one]
  have other := (S.increment.cut (show k+30 ≤ _ by omega)).right mulVecB
    (.slow (S.L.deriv.apply (.fixed v)) le_rfl)
  refine (main.add (other.small (by ugrow [S.small]))).congr fun q hq => ?_
  filter_upwards [S.h_diff hq.close.fst, (S.L.move hq.close).diff (by omega)] with _ h g
  have h' : HasTan q v (fun z => S.s.h z.1) (fderiv ℝ S.s.h q.1 v.1) :=
    HasTan.comp (HasTan.id q v).fst (.of_diff h)
  exact ((h'.clm mulVecB).clm_apply (.of_diff g)).eq.symm

lemma Stage.slot (e : Enabled S u) :
    Track S (k+30) fine u S.s.slot :=
  ⟨S.increment.right (mulVecB (m := I) (n := I)) (.slow S.L le_rfl), S.slot_dir e⟩

end

/-! ## Test vector fields -/

section

variable (S)

/-- A slow vector field, testing force. In sharp mode we insist that
it is transverse to momentum. -/
structure Stroke (u : Mode) (v : Hy (Q → V₃)) : Prop where
  slow : Slow S.R (k+20) 1 v q₀
  mode : Enabled S u
  orth : u = sharp → ∀ q : Hy Q, S.R.Close q q₀ → Ev (q.2 ⬝ᵥ v q = 0)

end

namespace Stroke

lemma const (S : Stage) (v : V₃) : Stroke S normal (fun _ => v) :=
  ⟨.fixed _, .normal S, fun h => nomatch h⟩

def lift (v : Q → V₃) (q : Q) : X := tx 0 (v q)

variable {v : Hy (Q → V₃)} (h : Stroke S u v)
include h

lemma raised : Slow S.R (k+20) 1 (lift v) q₀ :=
  ((Slow.fixed 0).prod h.slow).map (txCLE 3).toContinuousLinearMap

lemma orth_center (e : u = sharp) :
    Ev (bil (S.s.refg q₀.1) (S.s.L q₀) (lift v q₀) = 0) := by
  filter_upwards [(S.sound .rfl).sliced, S.nonzero .rfl, h.orth e _ .rfl] with _ g p t
  have l := (wav_dot g p (tx 0 (v q₀))).symm
  rw [dot_tx_zero, sp_wav, t] at l
  exact (mul_eq_zero.mp l).resolve_left (aff_neg g p).ne

lemma d_increment :
    Scan S (k+19) (u.sharpen linear) A (fun q => fderiv ℝ S.s.h q.1 (lift v q)) := by
  have d := (S.d_increment.cut (show k+19 ≤ _ by omega)).right (.id ..)
    (.slow h.raised le_rfl)
  cases u
  · exact d
  apply d.negligible
  intro q hq
  have t := (h.mode rfl).transv h.raised.val (h.orth_center rfl)
    (h.raised.close (by omega) hq.close).touch hq.close.fst
  change ‖fderiv ℝ S.s.h q.1 (lift v q)‖ ≺₀[B] _
  ugrow [t.1,(h.mode rfl).A_one]

/-! ### Coefficient controlling a charge -/

section

variable {i : Fin 3} (hi : S.Active i)
include hi

lemma coeff : Slow S.R (k+20) 1 (S.s.coeff i v) q₀ :=
  ((S.premul i).cut (by omega)).scale
    (((S.E_inv hi).cut (by omega)).left mulVecB h.raised)

lemma coeff_dir : Slow S.R (k+19) 1
    (fun q => fderiv ℝ (S.s.coeff i v) q (S.s.d q)) q₀ :=
  (h.coeff hi).deriv.apply (S.d.cut (by omega))

lemma coeff_zero (e : u = sharp) {q : Hy Q} (hq : S.R.Close q q₀) :
    Ev (S.s.coeff i v q Flat.v = 0) := by
  filter_upwards [(S.sound hq.fst).sliced,S.on hi hq,h.orth e _ hq]
    with _ g p t using S.s.coeff_v i g p t

lemma coeff_dir_zero (e : u = sharp) {q : Hy Q} (hq : S.R.Close q q₀) :
    Ev (fderiv ℝ (S.s.coeff i v) q (S.s.d q) Flat.v = 0) := by
  filter_upwards [((h.coeff hi).move hq).diff (by omega),
    hq.nhds (fun z => S.s.coeff i v z Flat.v = 0) (fun _ hz => h.coeff_zero hi e hz)]
    with _ d t
  refine ((HasTan.of_diff d).clm (ContinuousLinearMap.proj Flat.v)).eq.symm.trans ?_
  change fderiv ℝ (fun z => S.s.coeff i v z Flat.v) q _ = _
  have t' : (fun z => S.s.coeff i v z Flat.v) =ᶠ[𝓝 q] fun _ => 0 := t
  rw [t'.fderiv_eq, fderiv_const_apply, zero_apply]

omit hi in
lemma weighted (f : Hy (I → Q → ℝ))
    (hf : ∀ j, (u = sharp → S.Good j) → Track S (k+15) r u (f j))
    {w : Hy (Q → X)} (hw : Slow S.R m 1 w q₀) (hm : k+17 ≤ m)
    (he : u = sharp → ∀ q : Hy Q, S.R.Close q q₀ → Ev (w q Flat.v = 0)) :
    Track S (k+15) r u (fun q => ∑ j, w q j * f j q) := by
  refine .sum _ (fun j q => w q j * f j q) fun j _ => ?_
  by_cases hj : u = sharp ∧ j = Flat.v
  · obtain ⟨e,rfl⟩ := hj
    exact Track.zero.congr fun _ hq => (he e _ hq.close).mono fun z => by rw [z,zero_mul]
  exact (hf j (fun e => ⟨h.mode e,fun t => hj ⟨e,t⟩⟩)).smul
    (hw.map (ContinuousLinearMap.proj j)) hm

lemma term_active : Track S (k+15) charge u (fun q => S.s.term i q ⬝ᵥ v q) :=
  (h.weighted (S.s.charge i) (fun _ g => S.charged hi g)
    (h.coeff hi) (by omega) (fun e _ => h.coeff_zero hi e)).congr
      fun _ _ => .of_forall (S.s.term_dot ..).symm

lemma lower : Track S (k+15) fine u
    (fun q => 2 * bil (S.s.h q.1)
      (S.s.bend i q (S.s.coeff i v q) *ᵥ Flat.axis Flat.u) (S.s.L q)) := by
  have g := (((S.bend hi).cut (show k+20 ≤ _ by omega)).apply (h.coeff hi)).left mulVecB
    (.fixed (Flat.axis Flat.u))
  exact (((S.slot h.mode).cut (show k+15 ≤ _ by omega)).left dotProductB g (by omega)).smul
    (.fixed 2) le_rfl

lemma balance_active : Track S (k+15) error u (S.s.balance i v) := by
  have d := h.weighted (S.s.deficit i) (fun _ g => S.costed hi g)
    (h.coeff hi) (by omega) (fun e _ => h.coeff_zero hi e)
  have b := h.weighted (S.s.charge i) (fun _ g => S.charged hi g)
    (h.coeff_dir hi) (by omega) (fun e _ => h.coeff_dir_zero hi e)
  refine (((d.sub b.fine_of.error_of).sub (h.lower hi).error_of).smul S.D_inv
    (by omega)).congr fun q hq => ?_
  have t := hq.close
  filter_upwards [S.D_ne t,S.E_ne hi t,S.h_diff t.fst,S.h_symm t.fst,
    ((h.coeff hi).move t).diff (by omega),
    S.fetch hi t] with _ d e g s c f
  exact (S.s.balance_eq i d e g s.self_of_nhds c
    (fun j => (S.s.charge_cd i f j).differentiableAt (by simp))).symm

end

lemma term (i : Fin 3) : Track S (k+15) charge u (fun q => S.s.term i q ⬝ᵥ v q) := by
  by_cases hi : S.Active i
  · exact h.term_active hi
  exact Track.zero.congr fun _ hq => (S.term_dead hi hq.close).mono fun e => by
    rw [e.self_of_nhds,Pi.zero_apply,zero_dotProduct]

lemma balance (i : Fin 3) : Track S (k+15) error u (S.s.balance i v) := by
  by_cases hi : S.Active i
  · exact h.balance_active hi
  refine Track.zero.congr fun q hq => ?_
  filter_upwards [S.term_dead hi hq.close,S.dormant hi hq.close] with _ e d
  have z : (fun z => S.s.term i z ⬝ᵥ v z) =ᶠ[𝓝 q] fun _ => 0 :=
    e.mono fun _ ez => by beta_reduce; rw [ez,Pi.zero_apply,zero_dotProduct]
  rw [Scene.balance,d,zero_mul,z.fderiv_eq,fderiv_const_apply,zero_apply,sub_zero]

lemma beta : Track S (k+15) charge u (fun q => S.s.beta q ⬝ᵥ v q) :=
  (Track.sum Finset.univ _ (fun i _ => h.term i)).congr fun _ _ =>
    .of_forall (by intro; rw [Scene.beta,sum_dotProduct])

lemma lag : Track S (k+15) error u (S.s.remainderLag v) := by
  refine (Track.sum Finset.univ _ (fun i _ => h.balance i)).congr fun q hq => ?_
  have z : Ev (∀ i, DifferentiableAt ℝ (fun z => S.s.term i z ⬝ᵥ v z) q) :=
    Filter.eventually_all.mpr fun i => (h.term i).diff hq
  filter_upwards [S.nonzero hq.close,z] with _ p e using (S.s.sum_balance p e).symm

end Stroke

section

variable (S)

lemma Stage.beta : Track S (k+15) charge normal S.s.beta :=
  .dots fun v => (Stroke.const S v).beta

end

/-! ## Adapted tests -/

def parallel (p x : V₃) : ℝ := (p ⬝ᵥ p)⁻¹ * (x ⬝ᵥ p)

def project (p x : V₃) : V₃ := x - parallel p x • p

lemma project_dot (p x y : V₃) : project p x ⬝ᵥ y = x ⬝ᵥ project p y := by
  rw [project,project,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    parallel,parallel,dotProduct_comm p y]
  simp only [smul_eq_mul]
  ring

lemma dot_project {p : V₃} (hp : p ⬝ᵥ p ≠ 0) (x : V₃) :
    p ⬝ᵥ project p x = 0 := by
  rw [project,dotProduct_sub,dotProduct_smul,parallel,smul_eq_mul,mul_right_comm,
    inv_mul_cancel₀ hp, one_mul,dotProduct_comm,sub_self]

def Scene.frac (s : Scene) (q : Q) : ℝ := parallel q.2 (s.beta q)

def Scene.cross (s : Scene) (q : Q) : V₃ := project q.2 (s.beta q)

section

variable (S)

lemma Stage.norm_inv :
    Slow S.R (k+20) 1 (fun q => (q.2 ⬝ᵥ q.2)⁻¹) q₀ :=
  S.p.post (((Tame.id S.momentum.1).dot (Tame.id S.momentum.1)).inv
    (dot_size S.momentum).2) (by omega)

lemma Stage.frac : Track S (k+15) charge normal S.s.frac :=
  (S.beta.right dotProductB S.p le_rfl).smul S.norm_inv (by omega)

lemma Stage.stroke (e : Enabled S u) (x : V₃) :
    Stroke S u (fun q => project q.2 x) where
  slow :=
    (Slow.fixed _).sub ((S.norm_inv.scale ((Slow.fixed x).left dotProductB S.p)).scale S.p)
  mode := e
  orth _ q hq := by
    have d : Ev (q.2 ⬝ᵥ q.2 ≠ 0) := by ugrow [dot_size (S.moment hq)]
    exact d.mono fun d => dot_project d _

lemma Stage.cross (e : Enabled S u) :
    Track S (k+15) charge u S.s.cross :=
  .dots fun x => (S.stroke e x).beta.congr fun _ _ => .of_forall (project_dot ..).symm

end

/-! ## A class of coefficients

Tied to a fixed central value throughout all scans. This handles all
ordinary smooth operations on the perturbed quantities.
-/

section

variable (S)

structure Tied (n : ℕ) (x : Hy F) (f : Hy (Q → F)) : Prop where
  center : ‖x‖ ≲[B] 1
  scan : Scan S n steady 1 f
  touch {q : Hy Q} : Here S q → Touch B (f q) x

end

namespace Tied

variable {x y : Hy F} {f g : Hy (Q → F)}

lemma cut (h : Tied S n x f) (hm : m ≤ n) : Tied S m x f :=
  ⟨h.center, h.scan.cut hm, h.touch⟩

lemma slow (h : Slow S.R m 1 f q₀) (hm : n+1 ≤ m) :
    Tied S n (f q₀) f :=
  ⟨h.val, .slow h hm, fun hq => (h.close (by omega) hq.close).touch⟩

lemma const (hx : ‖x‖ ≲[B] 1) : Tied S n x (fun _ => x) :=
  ⟨hx,.const hx,fun _ => .rfl⟩

lemma fixed (x : F) : Tied S n x (fun _ => x) := const (.const _)

lemma diff (h : Tied S n x f) : Scan S n tiny 1 (fun q => f q - x) :=
  (h.scan.sub (.const h.center)).negligible fun _ hq => .inr (h.touch hq).small

lemma post {g : Hy (F → G)} (h : Tied S n x f) (hg : Tame B g x) :
    Tied S n (g x) (fun q => g (f q)) where
  center := hg.val
  scan := ⟨h.scan.reg.post fun _ _ ht => hg.move (h.touch (.instance_of ht))⟩
  touch hq := hg.touch (h.touch hq)

lemma prod {g : Hy (Q → G)} {y : Hy G}
    (hf : Tied S n x f) (hg : Tied S n y g) :
    Tied S n (x,y) (fun q => (f q,g q)) where
  center := by vgrow [hf.center,hg.center]
  scan := hf.scan.prod hg.scan
  touch hq := (hf.touch hq).prod (hg.touch hq)

lemma map (L : F →L[ℝ] G) (h : Tied S n x f) :
    Tied S n (L x) (fun q => L (f q)) :=
  h.post ((Tame.id h.center).map L)

lemma add (hf : Tied S n x f) (hg : Tied S n y g) :
    Tied S n (x+y) (fun q => f q + g q) := by
  have t := Tame.id (hf.prod hg).center
  exact (hf.prod hg).post (t.fst.add t.snd)

lemma bilin (L : F →L[ℝ] G →L[ℝ] E) {g : Hy (Q → G)} {y : Hy G}
    (hf : Tied S n x f) (hg : Tied S n y g) :
    Tied S n (L x y) (fun q => L (f q) (g q)) := by
  have t := Tame.id (hf.prod hg).center
  exact (hf.prod hg).post (t.fst.bilin L t.snd)

lemma smul {g : Hy (Q → ℝ)} {y : Hy ℝ} (hg : Tied S n y g) (hf : Tied S n x f) :
    Tied S n (y • x) (fun q => g q • f q) :=
  hg.bilin (lsmul ℝ ℝ) hf

lemma inv {f : Hy (Q → ℝ)} {x : Hy ℝ} (h : Tied S n x f) (hx : 1 ≲[B] x) :
    Tied S n x⁻¹ (fun q => (f q)⁻¹) :=
  h.post ((Tame.id h.center).inv hx)

lemma shift (hf : Tied S n x f) (hg : Scan S n c a (fun q => g q - f q))
    (ha : a ≺[B] 1) :
    Tied S n x g where
  center := hf.center
  scan := (hf.scan.add (hg.small (.inr ha))).congr fun _ _ => .of_forall (add_sub_cancel ..)
  touch hq := .trans ⟨by ugrow [hg.val hq,ha]⟩ (hf.touch hq)

lemma bump (hf : Tied S n x f) (hg : Scan S n c a g) (ha : a ≺[B] 1) :
    Tied S n x (fun q => f q + g q) :=
  hf.shift (hg.congr fun _ _ => .of_forall (by intro; abel)) ha

end Tied

/-! ### Fine tier tolerates multiplication by such coefficients -/

namespace Track

variable {f : Hy (Q → F)}

lemma fine_tiny (h : Scan S (n+1) tiny (A*ε) f) : Track S n fine u f :=
  ⟨h.relax (by decide),
    fun v => ((h.direction v).mono (show _ ≲[B] A from by ugrow [])).relax (tiny_le _)⟩

lemma coeff [FiniteDimensional ℝ G] (L : G →L[ℝ] F →L[ℝ] E)
    (hf : Track S n fine u f) {g : Hy (Q → G)} {x : Hy G}
    (hg : Tied S (n+1) x g) :
    Track S n fine u (fun q => L (g q) (f q)) := by
  have h := hf.left L (.const hg.center) le_rfl
  have t := hg.diff.bilin L hf.val
  simp only [one_mul] at t
  exact (h.add (.fine_tiny t)).congr fun _ _ => .of_forall
    (by intro; rw [map_sub, sub_apply, add_sub_cancel])

lemma scale (hf : Track S n fine u f)
    {g : Hy (Q → ℝ)} {x : Hy ℝ} (hg : Tied S (n+1) x g) :
    Track S n fine u (fun q => g q • f q) :=
  hf.coeff (lsmul ℝ ℝ) hg

end Track

/-! ## Exact change of velocity

Compare the new raw velocity data (subscript 1) to rescaled old
data (factor w). The spatial covector discrepancy is the transverse
correction. To recover the whole discrepancy, test against the sum
of the two raised vectors: by nullity and symmetry this reduces
exactly to testing the metric slot.
-/

namespace Scene

variable (s : Scene)

def raw (q : Q) : V₃ := q.2 + s.beta q

def k₁ (q : Q) : X := wav (s.newg q.1) (s.raw q)

def a₁ (q : Q) : ℝ := aff (s.newg q.1) (s.raw q)

def L₁ (q : Q) : X := tang (s.newg q.1) (s.raw q)

def w (q : Q) : ℝ := 1 + s.frac q

def U₁ (q : Q) : X := s.a₁ q • s.L₁ q

def astar (q : Q) : ℝ := s.w q * s.a q

def Ustar (q : Q) : X := s.astar q • s.L q

def tester (q : Q) : X := s.U₁ q + s.Ustar q

def slip (q : Q) : X := s.astar q • s.slot q

def δk (q : Q) : X := s.k₁ q - s.w q • s.k q

def δU (q : Q) : X := s.U₁ q - s.Ustar q

def δa (q : Q) : ℝ := s.a₁ q - s.astar q

def δL (q : Q) : X := s.L₁ q - s.L q

lemma spatial (q : Q) : sp (s.δk q) = s.cross q := by
  rw [δk,k₁,Scene.k,sp_sub,sp_smul,sp_wav,sp_wav,raw,w,add_smul,one_smul,
    add_sub_add_left_eq_sub,cross,project,frac]

lemma slip_eq (q : Q) :
    s.slip q = s.newg q.1 *ᵥ s.Ustar q - s.refg q.1 *ᵥ s.Ustar q := by
  rw [← Matrix.sub_mulVec, Ustar, Matrix.mulVec_smul]
  rfl

lemma time (q : Q) : s.δU q 0 = s.δa q := by
  simp only [δa,δU,U₁,Ustar,L₁,L,Pi.sub_apply,Pi.smul_apply,tang_time,smul_eq_mul,mul_one]

structure Live (q : Q) : Prop where
  ref_ok : Regular s.refg q.1
  new_ok : Regular s.newg q.1
  p : q.2 ≠ 0
  raw : s.raw q ≠ 0
  w : 0 < s.w q

namespace Live

variable {s} {q : Q} (h : s.Live q)
include h

lemma ref_slice : Sliced (s.refg q.1) := h.ref_ok.2.self_of_nhds
lemma new_slice : Sliced (s.newg q.1) := h.new_ok.2.self_of_nhds

lemma a₁ : s.a₁ q < 0 := aff_neg h.new_slice h.raw

lemma tester : s.tester q 0 ≠ 0 := by
  simp only [Scene.tester,U₁,Ustar,L₁,L,Pi.add_apply,Pi.smul_apply,tang_time,smul_eq_mul,mul_one]
  exact (add_neg h.a₁ (mul_neg_of_pos_of_neg h.w (aff_neg h.ref_slice h.p))).ne

lemma raised :
    s.newg q.1 *ᵥ s.U₁ q = s.k₁ q := by
  change _ *ᵥ (aff _ _ • tang _ _) = _
  rw [← raise_wav h.new_slice h.raw, mulVec_inv_mulVec₀ h.new_slice.det_ne]
  rfl

lemma starred :
    s.refg q.1 *ᵥ s.Ustar q = s.w q • s.k q := by
  rw [Ustar,astar,mul_smul,Matrix.mulVec_smul,L,Scene.a,
    ← raise_wav h.ref_slice h.p, mulVec_inv_mulVec₀ h.ref_slice.det_ne]
  rfl

lemma test : s.δk q ⬝ᵥ s.tester q = s.U₁ q ⬝ᵥ s.slip q := by
  have n : s.k₁ q ⬝ᵥ s.U₁ q = 0 := by
    rw [k₁,U₁,L₁,dotProduct_smul,wav_tang h.new_slice h.raw,smul_zero]
  have m : (s.w q • s.k q) ⬝ᵥ s.Ustar q = 0 := by
    rw [Scene.k,Ustar,L,dotProduct_smul,smul_dotProduct,wav_tang h.ref_slice h.p,
      smul_zero,smul_zero]
  rw [δk,Scene.tester,sub_dotProduct,dotProduct_add,dotProduct_add,n,m,zero_add,add_zero,
    slip_eq,dotProduct_sub,h.starred,dotProduct_comm (s.w q • _), ← h.raised,
    dotProduct_comm (_ *ᵥ _)]
  exact congrArg (· - _) (bil_comm h.new_slice.isSymm _ _)

lemma wave :
    tx ((s.tester q 0)⁻¹ *
      (s.U₁ q ⬝ᵥ s.slip q - s.cross q ⬝ᵥ sp (s.tester q))) (s.cross q) = s.δk q := by
  have e : s.δk q ⬝ᵥ s.tester q = s.δk q 0 * s.tester q 0 +
      sp (s.δk q) ⬝ᵥ sp (s.tester q) :=
    (congrArg ((s.δk q) ⬝ᵥ ·) (tx_sp _).symm).trans (dot_tx ..)
  rw [← h.test,e,← spatial,add_sub_cancel_right,mul_comm (s.δk q 0),
    inv_mul_cancel_left₀ h.tester,tx_sp]

lemma raised_diff :
    (s.newg q.1)⁻¹ *ᵥ (s.δk q - s.slip q) = s.δU q := by
  have e : s.δk q - s.slip q = s.newg q.1 *ᵥ s.δU q := by
    rw [δk,slip_eq,h.starred,δU,Matrix.mulVec_sub,h.raised]
    abel
  rw [e,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr h.new_slice.det_ne),Matrix.one_mulVec]

lemma tangent_diff :
    (s.a₁ q)⁻¹ • (s.δU q - s.δa q • s.L q) = s.δL q := by
  rw [inv_smul_eq_iff₀ h.a₁.ne, δa,δU,U₁,Ustar,δL,sub_smul,smul_sub]
  abel

end Live

end Scene

section

variable (S)

lemma Stage.t_raw : Tied S (k+16) q₀.2 S.s.raw :=
  (Tied.slow S.p le_rfl).bump S.beta.val S.h_small

lemma Stage.t_w : Tied S (k+16) 1 S.s.w :=
  (Tied.fixed 1).bump S.frac.val S.h_small

lemma Stage.t_g₁ : Tied S (k+16) (S.s.refg q₀.1) (fun q => S.s.newg q.1) :=
  (Tied.slow S.g.fst_pre (by omega)).shift (S.increment.cut (by omega)) S.h_small

lemma Stage.t_inv : Tied S (k+16) (S.s.refg q₀.1)⁻¹ (fun q => (S.s.newg q.1)⁻¹) :=
  S.t_g₁.post ((Tame.id S.t_g₁.center).minv (S.sound .rfl).det.2)

lemma Stage.t_a : Tied S (k+16) (S.s.a q₀) S.s.a :=
  Tied.slow S.a (by omega)

lemma Stage.t_L : Tied S (k+16) (S.s.L q₀) S.s.L :=
  Tied.slow S.L (by omega)

lemma Stage.t_a₁ : Tied S (k+16) (S.s.a q₀) S.s.a₁ :=
  (S.t_g₁.prod S.t_raw).post S.aff_tame

lemma Stage.t_L₁ : Tied S (k+16) (S.s.L q₀) S.s.L₁ :=
  (S.t_g₁.prod S.t_raw).post S.tang_tame

lemma Stage.t_astar : Tied S (k+16) (S.s.a q₀) S.s.astar := by
  have h := S.t_w.smul S.t_a
  simp only [one_smul] at h
  exact h

lemma Stage.t_U : Tied S (k+16) (S.s.a q₀ • S.s.L q₀) S.s.U₁ :=
  S.t_a₁.smul S.t_L₁

lemma Stage.t_test : Tied S (k+16) (S.s.a q₀ • S.s.L q₀ + S.s.a q₀ • S.s.L q₀)
    S.s.tester :=
  S.t_U.add (S.t_astar.smul S.t_L)

lemma Stage.t_time : Tied S (k+16) (2*S.s.a q₀) (fun q => S.s.tester q 0) := by
  have h := S.t_test.map (ContinuousLinearMap.proj 0)
  have l [UIdx] : S.s.L q₀ 0 = 1 := rfl
  simpa only [proj_apply,Pi.add_apply,Pi.smul_apply,l,smul_eq_mul,mul_one,two_mul] using h

lemma Stage.raw_size {q : Hy Q} (hq : Here S q) : ‖S.s.raw q‖ ≐[B] 1 := by
  ugrow [(S.t_raw.touch hq).norm,S.momentum]

lemma Stage.w_pos {q : Hy Q} (hq : Here S q) : Ev (0 < S.s.w q) := by
  have d := S.t_w.touch hq
  exact d.positive (.of_forall zero_lt_one) .rfl

lemma Stage.live {q : Hy Q} (hq : Here S q) : Ev (S.s.Live q) := by
  filter_upwards [S.regular hq.close.fst,S.regular₁ hq.close.fst,S.nonzero hq.close,
    norm_span (S.raw_size hq), S.w_pos hq] with _ g h p r w using ⟨g,h,p,r,w⟩

variable (e : Enabled S u)
include e

lemma Stage.slip : Track S (k+15) fine u S.s.slip :=
  ((S.slot e).cut (by omega)).scale S.t_astar

lemma Stage.δk : Track S (k+15) fine u S.s.δk := by
  have c := (S.cross e).fine_of
  have t := (((S.slip e).coeff dotProductB S.t_U).sub
    (c.coeff dotProductB.flip (S.t_test.map (spCLM 3)))).scale
      (S.t_time.inv (by ugrow [S.a_size]))
  exact ((t.prod c).map (txCLE 3).toContinuousLinearMap).congr fun _ hq =>
    (S.live hq).mono fun h => h.wave

lemma Stage.δU : Track S (k+15) fine u S.s.δU :=
  (((S.δk e).sub (S.slip e)).coeff mulVecB S.t_inv).congr
    fun _ hq => (S.live hq).mono fun h => h.raised_diff

lemma Stage.δa : Track S (k+15) fine u S.s.δa :=
  ((S.δU e).map (ContinuousLinearMap.proj 0)).congr fun _ _ => .of_forall (S.s.time _)

lemma Stage.δL : Track S (k+15) fine u S.s.δL :=
  (((S.δU e).sub ((S.δa e).act S.L (by omega))).scale (S.t_a₁.inv S.a_size.2)).congr
    fun _ hq => (S.live hq).mono fun h => h.tangent_diff

end

/-! ## The force estimate

We look at the error bill left after moving the transport and velocity
error terms to the force side of the corrected equation:

    δForce + ∂pβ δForce = bill.

We estimate the bill first, against test vector fields as usual.
The last step is solving this equation.
-/

/-- Quadratic interactions we can pay by direct differentiation. -/
lemma Track.quadratic [FiniteDimensional ℝ E] (L : E →L[ℝ] F →L[ℝ] G)
    {f : Hy (Q → E)} {g : Hy (Q → F)} {b : Hy ℝ}
    (hf : Scan S (n+1) (u.sharpen linear) a f) (hg : Scan S (n+1) linear b g)
    (p : a*b ≲[B] A*A*ε) :
    Track S n error u (fun q => L (f q) (g q)) where
  val := (hf.bilin L hg).small (by
    simp only [Tier.value]
    ugrow [p,S.amp_gap])
  pay v := by
    have c : (u.sharpen linear).product linear ≤ u.sharpen error.quality := by
      cases u <;> decide
    exact (((hf.bilin L hg).direction v).relax c).mono
      (show _ ≲[B] A * swell S from by ugrow [p,S.pos,swell_amp S])

def flux : X →L[ℝ] X →L[ℝ] M →L[ℝ] ℝ :=
  (1/2 : ℝ) • ((compL ℝ M X ℝ).bilinearComp dotProductB mulVecB.flip)

lemma flux_pair (d : ℝ) (x : X) (m : M) :
    flux x (d • x) m = (d/2) * bil m x x := by
  rw [map_smul, smul_apply]
  change d * ((1/2) * bil m x x) = _
  ring

namespace Scene

variable (s : Scene)

def F₀ (q : Q) : V₃ := force s.refg q.1 q.2

def F₁ (q : Q) : V₃ := force s.newg q.1 (s.raw q)

def flux₀ (q : Q) : M →L[ℝ] ℝ := flux (s.L q) (s.a q • s.L q)

def flux₁ (q : Q) : M →L[ℝ] ℝ := flux (s.L₁ q) (s.U₁ q)

def δflux (q : Q) : M →L[ℝ] ℝ := s.flux₁ q - s.w q • s.flux₀ q

def bill (q : Q) : V₃ :=
  s.F₁ q - s.F₀ q - fderiv ℝ s.beta q (s.pathV q) -
    fderiv ℝ s.beta q (s.δL q,0)

/-- Derivative of correction tested on spatial vector field v. -/
def rate (v : Q → V₃) (q : Q) : Q →L[ℝ] ℝ :=
  (dotProductB.flip (v q)).comp (fderiv ℝ s.beta q)

/-- Its vertical part. -/
def rateP (v : Q → V₃) (q : Q) : V₃ →L[ℝ] ℝ :=
  (s.rate v q).comp (inr ..)

def turn (v : Q → V₃) (q : Q) : V₃ :=
  fderiv ℝ v q (s.pathV q)

def radial (v : Q → V₃) (q : Q) : ℝ :=
  s.F₀ q ⬝ᵥ v q + q.2 ⬝ᵥ s.turn v q

lemma both (L : E →L[ℝ] F →L[ℝ] G) (x y : E) (v w : F) (c : ℝ) :
    L (x-y) v + L y (v - c • w) = L x v - c • L y w := by
  rw [map_sub L, sub_apply, map_sub (L y), map_smul]
  abel

lemma flux_eq (q : Q) :
    flux (s.δL q) (s.U₁ q) + flux (s.L q) (s.δU q) = s.δflux q := by
  have e : s.δU q = s.U₁ q - s.w q • (s.a q • s.L q) := by
    rw [δU,Ustar,astar,mul_smul]
  exact e.symm ▸ both flux (s.L₁ q) (s.L q) (s.U₁ q) (s.a q • s.L q) (s.w q)

lemma force_diff {q : Q} (h : s.Live q) (z : V₃) :
    (s.F₁ q - s.F₀ q) ⬝ᵥ z =
      s.frac q * (s.F₀ q ⬝ᵥ z) + s.δflux q (fderiv ℝ s.refg q.1 (tx 0 z)) +
      (s.flux₁ q - s.flux₀ q) (fderiv ℝ s.h q.1 (tx 0 z)) + s.lead q z := by
  have d₀ : s.F₀ q ⬝ᵥ z = s.flux₀ q (fderiv ℝ s.refg q.1 (tx 0 z)) := by
    rw [F₀,h.ref_ok.force h.p,flux₀,flux_pair,hamVar,neg_mul,neg_neg]
    rfl
  have d₁ : s.F₁ q ⬝ᵥ z = s.flux₁ q (fderiv ℝ s.newg q.1 (tx 0 z)) := by
    rw [F₁,h.new_ok.force h.raw,flux₁,U₁,flux_pair,hamVar,neg_mul,neg_neg]
    rfl
  have l : s.lead q z = s.flux₀ q (fderiv ℝ s.h q.1 (tx 0 z)) := (flux_pair ..).symm
  rw [sub_dotProduct,d₀,d₁,l,sub_apply,δflux,sub_apply,smul_apply,w,smul_eq_mul,
    add_assoc _ (_ - _) _, sub_add_cancel, Scene.h,
    fderiv_sub (h.new_ok.1.differentiableAt (by decide)) (h.ref_ok.1.differentiableAt (by decide)),
    sub_apply,map_sub,add_mul,one_mul]
  abel

lemma rate_eq {v : Q → V₃} {q : Q} (hb : DifferentiableAt ℝ s.beta q)
    (hv : DifferentiableAt ℝ v q) (d : Q) :
    fderiv ℝ (fun z => s.beta z ⬝ᵥ v z) q d - s.beta q ⬝ᵥ fderiv ℝ v q d =
      s.rate v q d :=
  sub_eq_iff_eq_add.mpr (((HasTan.of_diff hb).clm dotProductB).clm_apply (.of_diff hv)).eq

lemma radial_eq {v : Q → V₃} {q : Q} (hv : DifferentiableAt ℝ v q) :
    fderiv ℝ (fun z => z.2 ⬝ᵥ v z) q (s.pathV q) = s.radial v q :=
  (((HasTan.id q (s.pathV q)).snd.clm dotProductB).clm_apply (.of_diff hv)).eq

lemma bill_eq {v : Q → V₃} {q : Q} (h : s.Live q) (hb : DifferentiableAt ℝ s.beta q)
    (hv : DifferentiableAt ℝ v q) :
    s.bill q ⬝ᵥ v q =
      s.remainderLag v q + s.δflux q (fderiv ℝ s.refg q.1 (Stroke.lift v q)) +
      (s.flux₁ q - s.flux₀ q) (fderiv ℝ s.h q.1 (Stroke.lift v q)) +
      s.frac q * s.radial v q + s.cross q ⬝ᵥ s.turn v q -
      s.rate v q (s.δL q,0) := by
  have e : fderiv ℝ s.beta q (s.pathV q) ⬝ᵥ v q = _ :=
    (s.rate_eq hb hv (s.pathV q)).symm
  have t : s.cross q = s.beta q - s.frac q • q.2 := rfl
  rw [bill,sub_dotProduct,sub_dotProduct,s.force_diff h,e]
  refine congrArg₂ (· - ·) ?_ rfl
  rw [t, sub_dotProduct, smul_dotProduct, smul_eq_mul, radial,mul_add,
    remainderLag,turn,Stroke.lift]
  abel

end Scene

section

variable (S)

lemma Stage.t_flux₀ :
    Tied S (k+16) (flux (S.s.L q₀) (S.s.a q₀ • S.s.L q₀)) S.s.flux₀ :=
  S.t_L.bilin flux (S.t_a.smul S.t_L)

lemma Track.finalCoeff [FiniteDimensional ℝ G] (L : F →L[ℝ] G →L[ℝ] E)
    {f : Hy (Q → F)} (hf : Track S n fine u f) {g : Hy (Q → G)} {x : Hy G}
    (hg : Tied S (n+1) x g) :
    Track S n fine u (fun q => L (f q) (g q)) :=
  hf.coeff L.flip hg

lemma Stage.δflux (e : Enabled S u) :
    Track S (k+15) fine u S.s.δflux :=
  (((S.δL e).finalCoeff S flux S.t_U).add ((S.δU e).coeff flux S.t_L)).congr
    fun _ _ => .of_forall (S.s.flux_eq _)

lemma Stage.flux_diff :
    Track S (k+15) fine normal (fun q => S.s.flux₁ q - S.s.flux₀ q) :=
  ((S.δflux (.normal S)).add
    (S.frac.fine_of.finalCoeff S (lsmul ℝ ℝ) S.t_flux₀)).congr
      fun _ _ => .of_forall (by
        intro
        change S.s.δflux _ + S.s.frac _ • S.s.flux₀ _ = _
        rw [Scene.δflux,Scene.w,add_smul,one_smul,← sub_sub,sub_add_cancel])

end

namespace Stroke

variable {v : Hy (Q → V₃)} (h : Stroke S u v)
include h

lemma turn : Slow S.R (k+19) 1 (S.s.turn v) q₀ :=
  h.slow.deriv.apply (S.pathV.cut (by omega))

lemma radial : Slow S.R (k+19) 1 (S.s.radial v) q₀ :=
  ((S.force_slow.cut (by omega)).left dotProductB (h.slow.cut (by omega))).add
    (S.p.left dotProductB h.turn)

lemma diff {q : Hy Q} (hq : Here S q) : Ev (DifferentiableAt ℝ v q) :=
  (h.slow.move hq.close).diff (by omega)

lemma radial_term :
    Track S (k+15) fine u (fun q => S.s.frac q * S.s.radial v q) := by
  cases u
  · exact S.frac.fine_of.act h.radial (by omega)
  · refine Track.zero.congr fun q hq => ?_
    filter_upwards [h.diff hq,hq.nhds (fun z => z.2 ⬝ᵥ v z = 0) (fun _ hz => h.orth rfl _ hz.close)]
      with _ d t
    have t' : (fun z => z.2 ⬝ᵥ v z) =ᶠ[𝓝 q] fun _ => 0 := t
    rw [← S.s.radial_eq d,t'.fderiv_eq,fderiv_const_apply,zero_apply,mul_zero]

lemma rate_dir (z : Q) :
    Scan S (k+15) (u.sharpen linear) (charge.fee S z) (fun q => S.s.rate v q z) :=
  ((h.beta.pay z).sub
    (((S.beta.val.cut (by omega)).right dotProductB
      (.slow (h.slow.deriv.apply (.fixed z)) (by omega))).small (Tier.separation charge z))).congr
        fun _ hq => ((S.beta.diff hq).and (h.diff hq)).mono fun ⟨b,d⟩ => S.s.rate_eq b d _

lemma rate : Scan S (k+15) (u.sharpen linear) A (S.s.rate v) :=
  .clm fun z => (h.rate_dir z).mono (by
    simp only [Tier.fee]
    split
    · ugrow [S.root_small]
    · exact .rfl)

lemma rateP : Scan S (k+15) (u.sharpen linear) (A*Real.sqrt ε) (S.s.rateP v) :=
  .clm fun z => by
    have d := h.rate_dir (0,z)
    simp only [Tier.fee, ite_true] at d
    exact d

lemma velocity_term :
    Track S (k+14) error u (fun q => S.s.rate v q (S.s.δL q,0)) :=
  .quadratic (.id ℝ (Q →L[ℝ] ℝ)) h.rate
    (((S.δL h.mode).val.cut (by omega)).prod .zero)
    (show A*(A*ε) ≲[B] _ from by ugrow [])

lemma background_term :
    Track S (k+15) fine u
      (fun q => S.s.δflux q (fderiv ℝ S.s.refg q.1 (lift v q))) :=
  (S.δflux h.mode).right (.id ..)
    (((S.g.deriv.cut (by omega)).fst_pre (x := q₀)).apply h.raised) (by omega)

lemma h_term :
    Track S (k+14) error u
      (fun q => (S.s.flux₁ q - S.s.flux₀ q) (fderiv ℝ S.s.h q.1 (lift v q))) :=
  .quadratic (ContinuousLinearMap.apply ℝ ℝ) (h.d_increment.cut (by omega))
    (S.flux_diff.val.cut (by omega)) (show A*(A*ε) ≲[B] _ from by ugrow [])

lemma cross_term :
    Track S (k+15) fine u (fun q => S.s.cross q ⬝ᵥ S.s.turn v q) :=
  (S.cross h.mode).fine_of.right dotProductB h.turn (by omega)

lemma bill :
    Track S (k+14) error u (fun q => S.s.bill q ⬝ᵥ v q) := by
  have t : k+14 ≤ k+15 := by omega
  have lo := ((h.lag.add h.background_term.error_of).cut t).add h.h_term
  refine (((lo.add (h.radial_term.error_of.cut t)).add (h.cross_term.error_of.cut t)).sub
    h.velocity_term).congr fun _ hq => ?_
  filter_upwards [S.live hq,S.beta.diff hq,h.diff hq] with _ l b d using (S.s.bill_eq l b d).symm

end Stroke

section

variable (S)

lemma Stage.bill : Track S (k+14) error normal S.s.bill :=
  .dots fun v => (Stroke.const S v).bill

end

/-! ## Solving for force error -/

lemma Tame.of_analytic [CompleteSpace F] [FiniteDimensional ℝ E] {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (b : Budget) :
    Tame b f x where
  around {y} h := by
    obtain ⟨r,p,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
    have := FiniteDimensional.proper_real E
    refine .of_compact (isCompact_closedBall x r)
      (fun z hz => (t hz).contDiffAt) ?_
    simp only [Metric.mem_closedBall,dist_eq_norm]
    ugrow [h.small,p]

def Scene.paid (s : Scene) (q : Q) : V₃ →L[ℝ] V₃ :=
  (fderiv ℝ s.beta q).comp (inr ..)

section

variable (S)

lemma Stage.paid :
    Scan S (k+15) linear (A*Real.sqrt ε) S.s.paid :=
  .clm fun v => by
    have h := S.beta.pay (0,v)
    simp only [Tier.fee,ite_true] at h
    exact h

lemma Stage.recover :
    Scan S (k+15) steady 1 (fun q => Ring.inverse (1 + S.s.paid q)) :=
  (((Tied.fixed 1).bump S.paid S.vert_small).post
    (Tame.of_analytic (analyticAt_inverse 1) B)).scan

lemma Stage.solvent {q : Hy Q} (hq : Here S q) :
    Ev (IsUnit (1 + S.s.paid q)) := by
  have t : Ev (‖S.s.paid q‖ < 1) := by ugrow [S.vert_small,S.paid.val hq]
  filter_upwards [t] with _ h
  exact (Units.add 1 (S.s.paid q) (by simpa using h)).isUnit

/-- Corrected force error solves this equation. -/
structure Payment (f : Hy (Q → V₃)) : Prop where
  eqn {q : Hy Q} : Here S q → Ev (f q + S.s.paid q (f q) = S.s.bill q)

end

namespace Payment

variable {f : Hy (Q → V₃)} (hf : Payment S f)
include hf

lemma value :
    Scan S (k+15) linear (A*τ) f := by
  refine (S.bill.val.left (.id ..) S.recover).congr fun q hq => ?_
  filter_upwards [hf.eqn hq,S.solvent hq] with _ e s
  rw [← e]
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ s) (f q)

lemma dot {v : Hy (Q → V₃)} (h : Stroke S u v) :
    Track S (k+14) error u (fun q => f q ⬝ᵥ v q) := by
  have p : Track S (k+14) error u (fun q => S.s.rateP v q (f q)) :=
    .quadratic (.id ..) h.rateP hf.value (by ugrow [S.hi,S.pos])
  refine (h.bill.sub p).congr fun q hq => ?_
  filter_upwards [hf.eqn hq] with _ e
  rw [← e,add_dotProduct]
  exact add_sub_cancel_right _ _

lemma force :
    Track S (k+14) error normal f :=
  .dots fun v => hf.dot (Stroke.const S v)

lemma projected (e : Enabled S u) :
    Track S (k+14) error u (fun q => project q.2 (f q)) :=
  .dots fun v => (hf.dot (S.stroke e v)).congr fun _ _ =>
    .of_forall (project_dot ..).symm

end Payment

end Velocity

local notation "Z" => ℝ × Phase

/-! ## Regularity of the correction -/

namespace Scene

variable (s : Scene)

/-- Corrected momentum to raw momentum. -/
def back (x : X) (p : V₃) : V₃ := s.raw (x,p)

lemma corr_eq : s.corr = (Corr.ofMap s.back).symm := by
  simp only [corr, Device.corr, tool_beta]
  rfl

lemma beta_zero (x : X) : s.beta (x,0) = 0 := by
  have h := s.beta_smul x 0 (show (0:ℝ) < 2 from zero_lt_two)
  rw [smul_zero,two_smul ℝ] at h
  exact (add_eq_left.mp h.symm)

lemma homog (x : X) : Corr.Homog (s.back x) := by
  intro r hr p
  change r • p + s.beta (x,r • p) = r • (p + s.beta (x,p))
  obtain rfl|hr := hr.eq_or_lt
  · rw [zero_smul,beta_zero,zero_smul,add_zero]
  · rw [beta_smul _ _ _ hr,smul_add]

variable {x : X} {p : V₃} {m : ℕ∞ω}

lemma vertical_tan (h : DifferentiableAt ℝ s.beta (x,p)) :
    HasFDerivAt (fun p => s.beta (x,p)) (s.paid (x,p)) p :=
  h.hasFDerivAt.comp p ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p))

lemma vertical_eq {q : Q} (h : DifferentiableAt ℝ s.beta q) :
    vertical s.corr q = s.paid q := by
  rw [vertical,s.correction_eq]
  exact (s.vertical_tan h).fderiv

lemma small (hm : 1 ≤ m) (h : ContDiffAt ℝ m s.beta (x,p))
    (hv : ‖s.paid (x,p)‖ ≤ 1/2) :
    Corr.Small s.back m x p := by
  refine ⟨contDiffAt_snd.add h, ?_⟩
  have d : fderiv ℝ (s.back x) p = .id ℝ _ + s.paid (x,p) :=
    ((hasFDerivAt_id p).add (s.vertical_tan (h.of_le hm).differentiableAt_one)).fderiv
  rwa [d,add_sub_cancel_left]

lemma regular (hm : 1 ≤ m)
    (h : ∀ᶠ y in 𝓝 x, ∀ p ∈ Metric.sphere 0 1, Corr.Small s.back m y p) :
    s.corr.Regular m x := by
  rw [corr_eq]
  exact (Corr.regular_ofMap_sphere hm (.of_forall s.homog) h).symm

end Scene

section

variable {S : Stage}

local notation "P" => S.P
local notation "B" => S.P.B
local notation "q₀" => S.q₀
local notation "k" => S.k
local notation "ε" => S.ε
local notation "A" => S.A
local notation "τ" => S.τ
local notation "η" => S.η

lemma Stage.here_test (S : Stage) (j : Hy Ω) : Here S (S.test j) :=
  ⟨j,0,.const _,.of_forall (by intro; simp only [pulse,smul_zero,add_zero])⟩

lemma one_le_step (n : ℕ) : (1 : ℕ∞ω) ≤ ↑(n+1 : ℕ) := by
  exact_mod_cast (show 1 ≤ n+1 by omega)

namespace Stage.Higher

variable {m : Hy ℕ} (h : S.Higher m)
include h

lemma small_here {q : Hy Q} (hq : Here S q) :
    Ev (Corr.Small S.s.back (m+1 : ℕ) q.1 q.2) := by
  have v : Ev (‖S.s.paid q‖ ≤ 1/2) := by
    ugrow [S.paid.val hq,S.vert_small]
  exact (h.beta_cd hq.close).mp (v.mono fun h cd => Scene.small _ (one_le_step _) cd h)

lemma small_all {x : Hy X} (hx : S.R.Close x q₀.1)
    {p : Hy V₃} (hp : ‖p‖ ≐[B] 1) :
    Ev (Corr.Small S.s.back (m+1 : ℕ) x p) := by
  let T := single S.s (q₀.1,p) S.input hp (x,p) (hx.prod .rfl).bound
  have ht : T.Higher m := ⟨fun hx => h.cd hx⟩
  exact ht.small_here (T.here_test (true,0))

lemma regular {x : Hy X} (hx : S.R.Close x q₀.1) :
    Ev (S.s.corr.Regular (m+1 : ℕ) x) := by
  let goal : Hy (X → Prop) :=
    fun y => ∀ p ∈ Metric.sphere 0 1, Corr.Small S.s.back (m+1 : ℕ) y p
  have a : Ev (∀ᶠ y in 𝓝 x, goal y) := by
    refine hx.nhds goal fun y hy => ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    simp only [Metric.mem_sphere,dist_zero_right] at hp
    exact h.small_all hy (by ugrow [hp])
  exact a.mono fun h => Scene.regular _ (one_le_step _) h

end Stage.Higher

variable (S)

lemma Stage.corr_regular {x : Hy X} (hx : S.R.Close x q₀.1) :
    Ev (S.s.corr.Regular 1 x) :=
  (S.higher.regular hx).mono fun h => h.of_le (one_le_step _)

end

/-! ## The equation for corrected force -/

def pack : Q ≃L[ℝ] Z :=
  ((txCLE 3).symm.prodCongr (.refl ..)).trans (.prodAssoc ..)

def posCLM : Z →L[ℝ] X := (fst ..).comp pack.symm.toContinuousLinearMap

lemma pos_pack (q : Q) : posCLM (pack q) = q.1 :=
  congrArg Prod.fst (pack.symm_apply_apply q)

lemma field_pack (g : Met) (q : Q) :
    field g (pack q) = (sp (tang (g q.1) q.2), force g q.1 q.2) := by
  change (Bichar.vel (g (posCLM (pack q))) q.2, force g (posCLM (pack q)) q.2) = _
  rw [pos_pack,tang,sp_tx]

namespace Scene

variable (s : Scene)

def err : Z → Phase := fieldError s.refg s.newg s.corr
def perr : Z → Phase := projError s.refg s.newg s.corr

def lift (z : Z) : Q := (posCLM z,(s.corr.dress z.1 z.2).2)

def start (q : Q) : Z :=
  ((pack q).1, s.corr.undress (pack q).1 (pack q).2)

def vel₁ (q : Q) : Z := (1,field s.newg (s.start q))

def corrected (q : Q) : Phase := cField s.newg s.corr (pack q)

def δF (q : Q) : V₃ := (s.corrected q).2 - s.F₀ q

lemma pos_start (q : Q) : posCLM (s.start q) = q.1 := pos_pack q

lemma start_raw (q : Q) : (s.start q).2.2 = s.raw q := by
  change s.corr.bwd (posCLM (pack q)) q.2 = _
  rw [pos_pack,bwd]
  rfl

lemma pos_vel₁ (q : Q) : posCLM (s.vel₁ q) = s.L₁ q := by
  change tang (s.newg (posCLM (s.start q))) (s.start q).2.2 = _
  rw [pos_start,start_raw]
  rfl

lemma snd_vel₁ (q : Q) : (s.vel₁ q).2.2 = s.F₁ q := by
  change force s.newg (posCLM (s.start q)) (s.start q).2.2 = _
  rw [pos_start,start_raw]
  rfl

structure Active (q : Q) : Prop where
  nz : s.raw q ≠ 0
  reg : s.corr.Regular 1 q.1
  diff : DifferentiableAt ℝ s.beta q

namespace Active

variable {s} {q : Q} (h : s.Active q)
include h

lemma here : s.corr.Regular 1 (posCLM (s.start q)) := by
  rw [pos_start]
  exact h.reg

lemma val : s.lift (s.start q) = q := by
  have hc : s.corr.Fiber (tx (pack q).1 (pack q).2.1) := h.here.fiber
  exact Prod.ext (pos_start s q) (congrArg Prod.snd hc.dress_undress :)

lemma dress :
    HasTan (s.start q) (s.vel₁ q) (fun z => s.corr.dress z.1 z.2) (s.corrected q) := by
  have hn : (s.start q).2.2 ≠ 0 := by rw [start_raw]; exact h.nz
  exact .of_diff (Corr.Regular.cd_dress h.here hn).differentiableAt_one

lemma spatial : (s.corrected q).1 = sp (s.L₁ q) := by
  rw [← pos_vel₁, show sp (posCLM _) = _ from sp_tx _ _]
  exact h.dress.fst.eq.symm.trans (HasTan.id (s.start q) (s.vel₁ q)).snd.fst.eq

lemma tan :
    HasTan (s.start q) (s.vel₁ q) s.lift (s.L₁ q,(s.corrected q).2) := by
  rw [← pos_vel₁]
  exact ((HasTan.id _ _).clm posCLM).prod h.dress.snd

lemma left :
    (fun z => (s.lift z).2 + s.beta (s.lift z)) =ᶠ[𝓝 (s.start q)] (fun z => z.2.2) := by
  filter_upwards [posCLM.continuous.continuousAt.eventually h.here] with z hz
  have he := hz.1.left z.2.2
  rw [s.bwd] at he
  exact he

lemma momentum :
    (s.corrected q).2 + fderiv ℝ s.beta q (s.L₁ q,(s.corrected q).2) = s.F₁ q := by
  have d : HasTan (s.lift (s.start q)) (s.L₁ q,(s.corrected q).2) s.beta
      (fderiv ℝ s.beta q (s.L₁ q,(s.corrected q).2)) := by
    rw [h.val]
    exact .of_diff h.diff
  rw [← (h.tan.snd.add (h.tan.comp d)).eq,h.left.fderiv_eq]
  exact (HasTan.id (s.start q) (s.vel₁ q)).snd.snd.eq.trans (s.snd_vel₁ q)

lemma eqn :
    s.δF q + s.paid q (s.δF q) = s.bill q := by
  have e : (s.L₁ q,(s.corrected q).2) = s.pathV q + (s.δL q,0) + (0,s.δF q) :=
    Prod.ext (show _ = s.L q + (s.L₁ q - s.L q) + 0 by abel)
      (show _ = s.F₀ q + 0 + ((s.corrected q).2 - s.F₀ q) by abel)
  rw [bill,← h.momentum,e,map_add,map_add]
  change ((s.corrected q).2 - s.F₀ q) + fderiv ℝ s.beta q (0,s.δF q) = _
  abel

lemma err : (sp (s.δL q), s.δF q) = s.err (pack q) := by
  change _ = s.corrected q - field _ _
  rw [field_pack]
  exact Prod.ext (show _ = (s.corrected q).1 - sp (s.L q) by rw [h.spatial]; rfl) rfl

end Active

lemma perr_eq (q : Q) :
    s.perr (pack q) = fderiv ℝ normed (pack q).2 (s.err (pack q)) := by
  simp only [perr,projError,err,fieldError,Pi.sub_apply,pcField,map_sub,cField_unit]

lemma project_fderiv {p : V₃} (hp : p ≠ 0) (v : V₃) :
    fderiv ℝ SmoothBranching.dir p v = (rad p)⁻¹ • project p v := by
  rw [fderiv_dir hp,SmoothBranching.dir,smul_dotProduct,smul_eq_mul,← mul_smul,project,
      parallel,← rad_sq,← inv_pow,dotProduct_comm p v,mul_right_comm,← sq]

lemma Active.perr {s : Scene} {q : Q} (h : s.Active q) (hp : q.2 ≠ 0) :
    (sp (s.δL q), (rad q.2)⁻¹ • project q.2 (s.δF q)) = s.perr (pack q) := by
  rw [perr_eq,← h.err,fderiv_normed (show (pack q).2.2 ≠ 0 from hp),← project_fderiv hp]
  rfl

end Scene

/-! ## Error scans -/

section

variable {S : Stage}

local notation "P" => S.P
local notation "B" => S.P.B
local notation "q₀" => S.q₀
local notation "k" => S.k
local notation "ε" => S.ε
local notation "A" => S.A
local notation "τ" => S.τ
local notation "η" => S.η

variable {n : ℕ} {u : Mode}

namespace Stage

variable (S)

lemma active_here {q : Hy Q} (hq : Here S q) :
    Ev (S.s.Active q) := by
  filter_upwards [S.live hq,S.corr_regular hq.close.fst,S.beta_diff hq.close]
    with _ h r d using ⟨h.raw,r,d⟩

lemma payment : Payment S S.s.δF where
  eqn hq := (S.active_here hq).mono fun h => h.eqn

lemma speed (e : Enabled S u) :
    Track S (k+14) error u (fun q => sp (S.s.δL q)) :=
  ((S.δL e).error_of.cut (by omega)).map (spCLM 3)

lemma err : Track S (k+14) error normal (S.s.err ∘ pack) :=
  ((S.speed (.normal _)).prod S.payment.force).congr fun _ hq =>
    (S.active_here hq).mono fun h => h.err

lemma inv_rad : Slow S.R (k+20) 1 (fun q => (rad q.2)⁻¹) q₀ :=
  S.p.post (((Tame.id S.momentum.1).length S.momentum).inv
    (S.momentum.2.trans (rad_size _).2)) (by omega)

lemma perr (e : Enabled S u) : Track S (k+14) error u (S.s.perr ∘ pack) :=
  ((S.speed e).prod ((S.payment.projected e).smul S.inv_rad (by omega))).congr
    fun _ hq => ((S.active_here hq).and (S.nonzero hq.close)).mono fun ⟨h,p⟩ => h.perr p

end Stage

lemma fee_bound (S : Stage) : S.A * swell S ≲[S.P.B] S.A + S.A^2 := by
  have h : Ev (S.A * swell S ≤ S.A + S.A^2) := by
    filter_upwards [S.A_pos] with _ p
    unfold swell
    rcases max_choice 1 S.A with e|e
    · rw [e,mul_one]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [e,← sq]; exact le_add_of_nonneg_left p.le
  ugrow [h,S.A_pos,show Ev (0 < swell S) from .of_forall (lt_max_of_lt_left zero_lt_one)]

lemma Track.deriv_scan {f : Hy (Z → F)}
    (h : Track S n error u (f ∘ pack)) :
    Scan S n (u.sharpen weak) (A + A^2) (fderiv ℝ f ∘ pack) := by
  refine .clm fun v => (((h.pay (pack.symm v)).mono (fee_bound S)).congr fun _ _ => ?_)
  exact .of_forall (by
    intro
    rw [dir,pack.comp_right_fderiv]
    simp)

variable (S)

lemma Stage.d_err :
    Scan S (k+14) weak (A + A^2) (fderiv ℝ S.s.err ∘ pack) :=
  S.err.deriv_scan

lemma Stage.d_perr (e : S.Enhanced) :
    Scan S (k+14) tiny 1 (fderiv ℝ S.s.perr ∘ pack) :=
  (S.perr (u := sharp) fun _ => e).deriv_scan.mono (by ugrow [e.A_one])

lemma Stage.small_scan :
    Scan S (k+16) linear (A*ε) (correction S.s.corr) := by
  simp only [Scene.correction_eq]
  exact S.beta.val

lemma Stage.vertical_scan :
    Scan S (k+15) linear (A*Real.sqrt ε) (vertical S.s.corr) :=
  S.paid.congr fun _ hq =>
    (S.beta_diff hq.close).mono fun d => (Scene.vertical_eq _ d).symm

/-! ## Consequences -/

namespace Scan

variable {S} {c : Hue} {a : Hy ℝ}

lemma color {f : Hy (Q → F)} (h : Scan S n c a f) :
    Color P c a (fun j => f (S.test j)) := by
  simpa only [pulse,smul_zero,add_zero] using h.reg.color (x := 0) (.const _)

lemma boost_at {f : Hy (Q → F)} (h : Scan S n c a f) (j : Hy Ω) :
    BoostJet B (n+1) ε a f (S.test j) :=
  h.reg.jet j (.const _)

variable {f : Hy (Z → F)} (h : Scan S n c a (f ∘ pack))
include h

lemma packed :
    Reg P (n+1) c a (fun j => boost ε f (pack (S.test j))) :=
  (h.reg.comp (Reg.self.map pack.symm.toContinuousLinearMap) (by omega)).congr
    fun _ _ _ => .of_forall (by intro; simp [pulse,boost])

lemma packed_at (j : Hy Ω) :
    BoostJet B (n+1) ε a f (pack (S.test j)) :=
  h.packed.jet j (.const _)

end Scan

namespace Stage

lemma bounds (j : Hy Ω) :
    Bounds B k ε A τ S.s.refg S.s.newg S.s.corr (S.test j).1 (S.test j).2 where
  small := (S.small_scan.boost_at j).cut (by omega)
  vert := (S.vertical_scan.boost_at j).cut (by omega)
  value := (S.err.val.packed_at j).cut (by omega)
  deriv := (S.d_err.packed_at j).cut (by omega)

lemma enhanced (e : S.Enhanced) (j : Hy Ω) :
    jnorm k (boost ε (fderiv ℝ S.s.perr) (pack (S.test j))) 0 ≺[B] 1 := by
  have h := ((S.d_perr e).cut (show k ≤ _ by omega)).packed.tiny_jet j (x := 0) (.const _)
  ugrow [h]

lemma reg : Ev (S.s.corr.Regular (k+2 : ℕ) q₀.1) :=
  (S.higher.regular .rfl).mono fun h =>
    h.of_le (by exact_mod_cast (show k+2 ≤ k+26+1 by omega))

lemma high {m : Hy ℕ}
    (hm : ∀ y : Hy X, Within ε q₀.1 y → Ev (High m S.s.refg S.s.newg S.s.width S.s.wave y)) :
    Ev (S.s.corr.Regular m q₀.1) := by
  have h : S.Higher m := ⟨fun hx => hm _ (S.within hx)⟩
  exact (h.regular .rfl).mono fun h => h.of_le (by exact_mod_cast Nat.le_succ _)

end Stage

end

section

variable {b : Budget} {k : ℕ} {ε A τ : Hy ℝ} {g₀ g₁ : Hy Met}
    {D e : Hy (X → ℝ)} {x : Hy X}
    (h : Input b k ε A τ g₀ g₁ D e x)

def Input.stage {p : Hy V₃} (hp : ‖p‖ ≐[b] 1) : Stage :=
  single ⟨g₀,g₁,D,e⟩ (x,p) h hp (x,p) (by simp only [sub_self,norm_zero]; ugrow [])

def Input.center : Stage :=
  h.stage (p := Pi.single 0 (1:ℝ)) (by simp only [Pi.norm_single,norm_one]; ugrow [])

end

theorem tool_basic : Scene.tool.Basic where
  reg h := h.center.reg
  high h hm := h.center.high hm
  bounds h := fun {_} hp => (h.stage hp).bounds (true,0)
  enhanced h := fun {_} hp hg =>
    (h.stage hp).enhanced ⟨.of_forall rfl,.of_forall rfl,hg⟩ (true,0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
