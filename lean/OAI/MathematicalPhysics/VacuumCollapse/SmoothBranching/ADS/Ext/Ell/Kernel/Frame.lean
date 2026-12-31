module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp

/-!
# Stationary Schwarzschild equations

The two domains (screen and bolt); redundantly framed component expressions for
the rough vector and Lichnerowicz equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Two stationary Schwarzschild problems

We work in a differential ring `F` of smooth stationary scalars on
the exterior (including the screen when appropriate). Radial
profiles form a similar ring `I`, with ordinary coordinate derivative.
A function on the half-closed domain here is smooth if it has a smooth
extension; derivatives are independent of the extension.

We set up both rings, evaluation, differentiation, and radial profiles.
We introduce the stationary tetrad (with redundant angular slots):
timelike `T`, radial `R`, angular `E i` obtained from projecting the
Cartesian axes. Also `δ v`, derivative of scalars along a vector, and
`bil h`, evaluation of a (0,2)-tensor.
-/

section

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Region with a specified translation direction. -/
structure Page (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  region : Set E
  axis : E
  unique : UniqueDiffOn ℝ region
  shift {x} (hx : x ∈ region) (t : ℝ) : x + t • axis ∈ region

structure Page.Prints (p : Page E) (f : E → ℝ) : Prop where
  smooth {x} (hx : x ∈ p.region) : Cal.SmoothNear f x
  shift {x} (hx : x ∈ p.region) (t : ℝ) : f (x + t • p.axis) = f x

variable {p : Page E} {f g : E → ℝ} {x : E}

namespace Page.Prints

lemma const (c : ℝ) : p.Prints (fun _ => c) :=
  ⟨fun _ => Cal.SmoothNear.of_contDiff contDiff_const, fun _ _ => rfl⟩

lemma add (hf : p.Prints f) (hg : p.Prints g) : p.Prints (fun y => f y + g y) :=
  ⟨fun hx => (Eventually.and (hf.smooth hx) (hg.smooth hx)).mono fun _ h => h.1.add h.2,
   fun hx t => congrArg₂ _ (hf.shift hx t) (hg.shift hx t)⟩

lemma mul (hf : p.Prints f) (hg : p.Prints g) : p.Prints (fun y => f y * g y) :=
  ⟨fun hx => (Eventually.and (hf.smooth hx) (hg.smooth hx)).mono fun _ h => h.1.mul h.2,
   fun hx t => congrArg₂ _ (hf.shift hx t) (hg.shift hx t)⟩

lemma diff (hf : p.Prints f) (hx : x ∈ p.region) : DifferentiableAt ℝ f x :=
  (hf.smooth hx).differentiableAt

lemma partialAlong (hf : p.Prints f) (v : E) :
    p.Prints (fun y => fderiv ℝ f y v) := by
  constructor
  · intro y hy
    exact Eventually.mono (hf.smooth hy).fderiv_right
      (fun _ h => h.clm_apply contDiffAt_const)
  · intro y hy t
    have d : HasFDerivAt (fun y => f (y + t • p.axis))
        (fderiv ℝ f (y + t • p.axis)) y :=
      (hf.diff (p.shift hy t)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const _)
    rw [p.unique.eq hy d.hasFDerivWithinAt ((hf.diff hy).hasFDerivAt.hasFDerivWithinAt.congr
      (fun _ h => hf.shift h t) (hf.shift hy t))]

end Page.Prints

def onPage (p : Page E) : Subalgebra ℝ (p.region → ℝ) where
  carrier := {h | ∃ f, p.Prints f ∧ (fun x : p.region => f x) = h}
  add_mem' := by rintro _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩; exact ⟨_,hf.add hg,rfl⟩
  mul_mem' := by rintro _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩; exact ⟨_,hf.mul hg,rfl⟩
  algebraMap_mem' c := ⟨_,Page.Prints.const c,rfl⟩

def Script (p : Page E) := ↥(onPage p)

instance : CommRing (Script p) := inferInstanceAs (CommRing ↥(onPage p))
instance : Algebra ℝ (Script p) := inferInstanceAs (Algebra ℝ ↥(onPage p))

instance : Algebra ℚ (Script p) := Algebra.compHom _ (algebraMap ℚ ℝ)

def ev (hx : x ∈ p.region) : Script p →ₐ[ℝ] ℝ where
  toFun a := a.1 ⟨x,hx⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {a b : Script p}

@[ext]
lemma Script.ext (h : ∀ {x} (hx : x ∈ p.region), ev hx a = ev hx b) : a = b :=
  Subtype.ext (funext fun x => h x.property)

/-- A particular smooth extension. -/
structure Rep (a : Script p) (f : E → ℝ) : Prop extends p.Prints f where
  eval {x : E} (hx : x ∈ p.region) : ev hx a = f x

lemma Script.exists_rep (a : Script p) : ∃ f, Rep a f := by
  obtain ⟨f,hf,h⟩ := a.2
  exact ⟨f,hf,fun hx => congrFun h.symm ⟨_,hx⟩⟩

def Script.lift (a : Script p) : E → ℝ := a.exists_rep.choose

lemma Script.rep (a : Script p) : Rep a a.lift := a.exists_rep.choose_spec

def Page.Prints.script (h : p.Prints f) : Script p := ⟨_,f,h,rfl⟩

lemma Page.Prints.rep (h : p.Prints f) : Rep h.script f := ⟨h,fun _ => rfl⟩

namespace Rep

lemma shift_ev (hx : x ∈ p.region) (t : ℝ) (a : Script p) :
    ev (p.shift hx t) a = ev hx a := by
  rw [a.rep.eval, a.rep.eval]
  exact a.rep.shift hx t

lemma of_smooth (h : ∀ {x}, x ∈ p.region → Cal.SmoothNear f x)
    (e : ∀ {x} (hx : x ∈ p.region), ev hx a = f x) : Rep a f :=
  ⟨⟨h, fun hx t => by rw [← e (p.shift hx t), ← e hx, shift_ev]⟩, e⟩

lemma add (hf : Rep a f) (hg : Rep b g) :
    Rep (a+b) (fun x => f x + g x) :=
  ⟨hf.toPrints.add hg.toPrints, fun hx => by rw [map_add, hf.eval, hg.eval]⟩

lemma mul (hf : Rep a f) (hg : Rep b g) :
    Rep (a*b) (fun x => f x * g x) :=
  ⟨hf.toPrints.mul hg.toPrints, fun hx => by rw [map_mul, hf.eval, hg.eval]⟩

lemma smul (r : ℝ) (hf : Rep a f) : Rep (r • a) (fun x => r * f x) :=
  ⟨(Page.Prints.const r).mul hf.toPrints, fun hx => by
    rw [map_smul, hf.eval, smul_eq_mul]⟩

lemma one : Rep (1 : Script p) (fun _ => 1) := ⟨Page.Prints.const _, fun _ => rfl⟩

end Rep

def along (v : E) (a : Script p) : Script p :=
  (a.rep.partialAlong v).script

lemma Rep.along_eval (hf : Rep a f) (v : E) (hx : x ∈ p.region) :
    ev hx (along v a) = fderiv ℝ f x v := by
  have e : Set.EqOn a.lift f p.region := fun _ hy =>
    (a.rep.eval hy).symm.trans (hf.eval hy)
  rw [p.unique.eq hx ((hf.diff hx).hasFDerivAt.hasFDerivWithinAt.congr e (e hx))
    (a.rep.diff hx).hasFDerivAt.hasFDerivWithinAt]
  rfl

def derivAlong (v : E) : Derivation ℝ (Script p) (Script p) where
  toFun := along v
  map_add' a b := Script.ext fun hx => by
    rw [map_add, (a.rep.add b.rep).along_eval, a.rep.along_eval, b.rep.along_eval,
      fderiv_fun_add (a.rep.diff hx) (b.rep.diff hx)]
    rfl
  map_smul' r a := Script.ext fun hx => by
    rw [map_smul, (a.rep.smul r).along_eval, a.rep.along_eval, fderiv_const_mul (a.rep.diff hx)]
    rfl
  map_one_eq_zero' := show along v _ = _ from Script.ext fun hx => by
    rw [Rep.one.along_eval, map_zero]
    simp
  leibniz' a b := show along v _ = a * along v b + b * along v a from Script.ext fun hx => by
    rw [map_add, map_mul, map_mul, (a.rep.mul b.rep).along_eval, a.rep.along_eval,
      b.rep.along_eval, fderiv_fun_mul (a.rep.diff hx) (b.rep.diff hx),
      a.rep.eval, b.rep.eval]
    rfl

lemma Rep.deriv (hf : Rep a f) (v : E) :
    Rep (derivAlong v a) (fun x => fderiv ℝ f x v) :=
  ⟨hf.partialAlong v, fun hx => hf.along_eval v hx⟩

lemma deriv_axis (a : Script p) : derivAlong p.axis a = 0 := by
  apply Script.ext; intro x hx
  rw [(a.rep.deriv _).eval, map_zero]
  have ht : HasDerivAt (fun t : ℝ => x + t • p.axis) p.axis 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const p.axis).const_add x
  have e := (a.rep.diff hx).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ht (by simp)
  simp only [Function.comp_def, a.rep.shift hx] at e
  exact e.unique (hasDerivAt_const ..)

end

/-! ### Domains -/

open Ax

class inductive Problem
  | screen
  | bolt

def radial (p : Problem) : Page ℝ where
  region := match p with
    | .screen => Set.Ici 3
    | .bolt => Set.Ioi 2
  axis := 0
  unique := by
    cases p
    · exact uniqueDiffOn_Ici _
    · exact uniqueDiffOn_Ioi _
  shift hx t := by simpa using hx

abbrev ray (p : Problem) := (radial p).region

lemma slide (x : V 4) (t : ℝ) :
    x + t • (Pi.single 0 1 : V 4) = shiftT t x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [shiftT, sp]

def exterior (p : Problem) : Page (V 4) where
  region := srad ⁻¹' ray p
  axis := Pi.single 0 1
  unique := by
    cases p
    · have : Engine.screenDom 0 = srad ⁻¹' ray .screen := by ext; simp [Engine.screenDom]; rfl
      exact this ▸ Engine.uniqueDiffOn_screenDom (.inl rfl)
    · exact (isOpen_Ioi.preimage continuous_srad).uniqueDiffOn
  shift hx t := by
    simpa only [Set.mem_preimage, slide, srad_shiftT] using hx

abbrev dom (p : Problem) := (exterior p).region

variable {p : Problem} {s : ℝ} {x : V 4}

lemma ray_high (hs : s ∈ ray p) : 2 < s := by
  cases p
  · exact lt_of_lt_of_le (by norm_num : (2:ℝ)<3) hs
  · exact hs

lemma ray_pos (hs : s ∈ ray p) : 0 < s := lt_trans (by norm_num) (ray_high hs)

lemma dom_ray (hx : x ∈ dom p) : srad x ∈ ray p := hx

variable [q : Problem]

abbrev I := Script (radial q)
abbrev F := Script (exterior q)

def d : Derivation ℝ I I := derivAlong 1

lemma Rep.hasDerivAt {a : I} {f : ℝ → ℝ} (hf : Rep a f) (hs : s ∈ ray q) :
    HasDerivAt f (ev hs (d a)) s := by
  rw [d, (hf.deriv _).eval hs]
  exact (hf.diff hs).hasFDerivAt.hasDerivAt

def coord : EE.CoordD (Fin 4) F where
  der i := (derivAlong (Pi.single i 1)).restrictScalars ℚ
  commute i j a := by
    apply Script.ext; intro x hx
    exact (((a.rep.deriv _).deriv _).eval hx).trans
      ((Cal.real_D_comm (a.rep.smooth hx) i j).trans (((a.rep.deriv _).deriv _).eval hx).symm)

lemma coord_time (a : F) : coord 0 a = 0 := deriv_axis a

lemma Rep.pd {a : F} {f : V 4 → ℝ} (hf : Rep a f) (i : Fin 4) :
    Rep (coord i a) (Cal.D i f) := hf.deriv _

lemma rad_smooth (hx : x ∈ dom q) : Cal.SmoothNear srad x :=
  (continuous_srad.continuousAt.eventually (lt_mem_nhds (ray_pos (dom_ray hx)))).mono
    fun _ h => contDiffAt_srad h

lemma field {f : V 4 → ℝ} (hf : ∀ x ∈ dom q, Cal.SmoothNear f x)
    (ht : ∀ x ∈ dom q, StationaryAt f x) : (exterior q).Prints f :=
  ⟨fun hx => hf _ hx, fun {x} hx t => by
    change f (x + t • Pi.single 0 1) = _
    rw [slide]
    exact ht _ hx t⟩

lemma radialPrints {f : ℝ → ℝ} (hf : (radial q).Prints f) :
    (exterior q).Prints (f ∘ srad) :=
  field (fun _ hx => (hf.smooth (dom_ray hx)).comp (rad_smooth hx))
    (fun _ _ _ => congrArg f (srad_shiftT ..))

def sprout (a : I) : F := (radialPrints a.rep.toPrints).script

lemma ev_sprout (hx : x ∈ dom q) (a : I) :
    ev hx (sprout a) = ev (dom_ray hx) a := (a.rep.eval _).symm

/-- Radial inclusion. -/
def σ : I →ₐ[ℝ] F where
  toFun := sprout
  map_zero' := Script.ext fun _ => by rw [ev_sprout, map_zero, map_zero]
  map_one' := Script.ext fun _ => by rw [ev_sprout, map_one, map_one]
  map_add' _ _ := Script.ext fun _ => by simp only [map_add, ev_sprout]
  map_mul' _ _ := Script.ext fun _ => by simp only [map_mul, ev_sprout]
  commutes' _ := Script.ext fun _ => by simp only [ev_sprout, AlgHom.commutes]

lemma ev_rad (hx : x ∈ dom q) (a : I) :
    ev hx (σ a) = ev (dom_ray hx) a := ev_sprout ..

lemma ev_rad_pd (hx : x ∈ dom q) (i : Fin 4) (a : I) :
    ev hx (coord i (σ a)) = ev (dom_ray hx) (d a) * dr x i := by
  have h : Rep (σ a) (a.lift ∘ srad) := (radialPrints a.rep.toPrints).rep
  rw [(h.pd i).eval, Cal.D_real,
    ((a.rep.hasDerivAt (dom_ray hx)).comp_hasFDerivAt x
      (rad_smooth hx).differentiableAt.hasFDerivAt).fderiv]
  simp [fderiv_srad (ray_pos (dom_ray hx)), mul_comm]

/-! ### Radial coefficients -/

lemma profile {f : ℝ → ℝ} (hf : ∀ s ∈ ray q, Cal.SmoothNear f s) :
    (radial q).Prints f :=
  ⟨fun hs => hf _ hs, fun _ _ => by simp [radial]⟩

def r : I := (profile (f := id) (fun _ _ => Cal.SmoothNear.of_contDiff contDiff_id)).script

lemma ev_r (hs : s ∈ ray q) : ev hs r = s := rfl

lemma d_r : d r = 1 := by
  have h : Rep r id := (profile (fun _ _ => Cal.SmoothNear.of_contDiff contDiff_id)).rep
  exact Script.ext fun hs => (h.hasDerivAt hs).unique (hasDerivAt_id _)

def c : I := (profile (f := fun s => s⁻¹) (fun _ hs =>
  (lt_mem_nhds (ray_pos hs)).mono fun _ hy => contDiffAt_id.inv hy.ne')).script

def X : I := r - 2
def A : I := r * X

omit q in
lemma lapse_pos (h : 2 < s) : 0 < 1 - 2/s :=
  sub_pos.mpr ((div_lt_one (lt_trans (by norm_num) h)).mpr h)

omit q in
lemma lapse_smooth (h : 2 < s) : ContDiffAt ℝ ∞ (fun t => √(1-2/t)) s :=
  (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id (by change s ≠ 0; linarith))).sqrt
    (lapse_pos h).ne'

lemma printsN : (radial q).Prints (fun s => √(1-2/s)) :=
  profile fun _ hs => (lt_mem_nhds (ray_high hs)).mono fun _ => lapse_smooth

def N : I := printsN.script

def M : I := (profile (f := fun s => (√(1-2/s))⁻¹) (fun _ hs =>
  (lt_mem_nhds (ray_high hs)).mono fun _ h =>
    (lapse_smooth h).inv (Real.sqrt_pos.mpr (lapse_pos h)).ne')).script

def b : I := N * c
def u : I := c ^ 2 * M
def κ : I := u * b

lemma ev_N (hs : s ∈ ray q) : ev hs N = √(1-2/s) := rfl
lemma ev_M (hs : s ∈ ray q) : ev hs M = (√(1-2/s))⁻¹ := rfl
lemma ev_c (hs : s ∈ ray q) : ev hs c = s⁻¹ := rfl

lemma N_pos (hs : s ∈ ray q) : 0 < ev hs N := Real.sqrt_pos.mpr (lapse_pos (ray_high hs))

lemma NM : N * M = 1 := Script.ext fun hs => mul_inv_cancel₀ (N_pos hs).ne'
lemma rc : r * c = 1 := Script.ext fun hs => mul_inv_cancel₀ (ray_pos hs).ne'

lemma lapse : N^2 = 1-2*c := Script.ext fun {s} hs => by
  rw [map_pow, ev_N, Real.sq_sqrt (lapse_pos (ray_high hs)).le, div_eq_mul_inv]
  rfl

lemma d_N : d N = u := by
  apply Script.ext; intro s hs
  have h := printsN.rep.hasDerivAt hs
  have t := ((hasDerivAt_const s 1).sub ((hasDerivAt_const s 2).div (hasDerivAt_id s)
    (ray_pos hs).ne')).sqrt (lapse_pos (ray_high hs)).ne'
  refine (h.unique t).trans ?_
  rw [u, map_mul, map_pow, ev_c, ev_M]
  simp only [Pi.sub_apply, Pi.div_apply, id_eq]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

lemma d_M : d M = -(u * M^2) := by
  have h := congrArg d NM
  rw [Derivation.leibniz, d_N, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
  linear_combination M * h - d M * NM

lemma d_c : d c = -(c^2) := by
  have h := congrArg d rc
  rw [Derivation.leibniz, d_r, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
  linear_combination c * h - d c * rc

lemma d_X : d X = 1 := by simp [X, d_r, show (2:I)=1+1 by norm_num]

lemma d_A : d A = 2*r-2 := by
  rw [A, Derivation.leibniz, d_r, d_X, smul_eq_mul, smul_eq_mul, X]
  ring

lemma D_b : N * d b = κ - b^2 := by
  rw [κ, b, Derivation.leibniz, d_N, d_c, smul_eq_mul, smul_eq_mul]
  ring

lemma D_u : N * d u = -2*κ - u^2 := by
  rw [κ, b, u, sq c, Derivation.leibniz, Derivation.leibniz, d_c, d_M, u]
  simp only [smul_eq_mul]
  linear_combination -(c^4 * M^2) * NM

lemma spheres : b^2 = c^2 - 2*κ := by
  unfold κ u b
  linear_combination c^2 * lapse + 2*c^3 * NM

lemma r_lapse : r * N^2 = X := by
  rw [lapse, X]
  linear_combination -2*rc

lemma area : r^2 * N^2 = A := by rw [sq r, mul_assoc, r_lapse]; rfl

/-! ### Redundant angular frame -/

lemma printPos (i : Fin 3) : (exterior q).Prints (fun x => x i.succ) :=
  field (fun _ _ => Cal.SmoothNear.of_contDiff (contDiff_apply ..))
    (fun _ _ _ => tx_succ ..)

def pos (i : Fin 3) : F := (printPos i).script

def n (i : Fin 3) : F := σ c * pos i

lemma ev_n (hx : x ∈ dom q) (i : Fin 3) : ev hx (n i) = dir (sp x) i := by
  rw [n, map_mul, ev_rad, ev_c]
  rfl

lemma coord_rad (i : Fin 3) (a : I) : coord i.succ (σ a) = n i * σ (d a) := by
  apply Script.ext; intro x hx
  rw [ev_rad_pd, map_mul, ev_n, ev_rad, dr, tx_succ, mul_comm]
  rfl

lemma coord_pos (i j : Fin 3) : coord i.succ (pos j) = if j = i then 1 else 0 := by
  apply Script.ext; intro x hx
  rw [pos, ((printPos j).rep.pd i.succ).eval, Cal.D_real]
  rw [(hasFDerivAt_apply ..).fderiv]
  simp [Pi.single_apply, apply_ite (ev hx)]

lemma nn : ∑ i, n i * n i = 1 := by
  apply Script.ext; intro x hx
  simp only [map_sum, map_mul, ev_n, map_one]
  have h := rad_dir (rad_pos_iff.mp (ray_pos (dom_ray hx)))
  exact (rad_sq _).symm.trans (by rw [h, one_pow])

variable (i j : Fin 3)

def P (i j : Fin 3) : F := (if j = i then 1 else 0) - n i * n j

lemma P_symm : P i j = P j i := by simp [P, eq_comm, mul_comm]

lemma Pn : ∑ j, P i j * n j = 0 := by unfold P; tensor_ring over ℚ [nn]

lemma PP : ∑ k, P i k * P j k = P i j := by unfold P; tensor_ring over ℚ [nn]

lemma trP : ∑ i, P i i = 2 := by unfold P; tensor_ring over ℚ [nn]

lemma coord_n : coord i.succ (n j) = σ c * P i j := by
  rw [n, Derivation.leibniz, coord_rad, coord_pos, d_c, map_neg, map_pow,
    smul_eq_mul, smul_eq_mul, P]
  unfold n
  ring

abbrev VF := Fin 4 → F
abbrev MF := Matrix (Fin 4) (Fin 4) F

/-- Coordinate radial vector. -/
def Y : VF := Fin.cases 0 n

def T : VF := Fin.cases (σ M) fun _ => 0
def R : VF := σ N • Y
def E : VF := Fin.cases 0 (P i)

lemma Y0 : Y 0 = 0 := rfl
lemma Ys : Y i.succ = n i := by simp [Y]
lemma T0 : T 0 = σ M := rfl
lemma Ts : T i.succ = 0 := by simp [T]
lemma R0 : R 0 = 0 := by simp [R, Y0]
lemma Rs : R i.succ = σ N * n i := by simp [R, Ys]
lemma E0 : E i 0 = 0 := rfl
lemma Es : E i j.succ = P i j := by simp [E]

lemma nE (l : Fin 4) : ∑ i, n i * E i l = 0 := by
  cases l using Fin.cases
  · simp [E0]
  · simp only [Es]
    tensor_ring over ℚ [P_symm, Pn]

def δ (v : VF) : Derivation ℚ F F := ∑ a, v a • coord a

lemma δ_apply (v : VF) (f : F) : δ v f = ∑ a, v a * coord a f := by
  unfold δ
  induction (Finset.univ : Finset (Fin 4)) using Finset.induction_on
  · rw [Finset.sum_empty, Finset.sum_empty]; rfl
  · rename_i a t h ih
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    rfl

lemma δ_prod (v : VF) (f g : F) : δ v (f*g) = δ v f * g + f * δ v g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma δ_T (f : F) : δ T f = 0 := by
  simp [δ_apply, Fin.sum_univ_succ, coord_time, Ts]

lemma δ_Y_rad (f : I) : δ Y (σ f) = σ (d f) := by
  rw [δ_apply, Fin.sum_univ_succ]
  simp only [Y0, Ys, coord_rad]
  tensor_ring over ℚ [nn]

lemma δ_Y_n : δ Y (n i) = 0 := by
  rw [δ_apply, Fin.sum_univ_succ]
  simp only [Y0, Ys, coord_n]
  tensor_ring over ℚ [P_symm, Pn]

lemma δ_R (f : F) : δ R f = σ N * δ Y f := by
  simp only [R, δ_apply, Pi.smul_apply]
  tensor_ring over ℚ

lemma δ_R_rad (f : I) : δ R (σ f) = σ (N * d f) := by rw [δ_R, δ_Y_rad, map_mul]
lemma δ_R_n : δ R (n i) = 0 := by rw [δ_R, δ_Y_n, mul_zero]

lemma δ_E_rad (f : I) : δ (E i) (σ f) = 0 := by
  rw [δ_apply, Fin.sum_univ_succ]
  simp only [E0, Es, coord_rad]
  tensor_ring over ℚ [Pn]

lemma δ_E_n : δ (E i) (n j) = σ c * P i j := by
  rw [δ_apply, Fin.sum_univ_succ]
  simp only [E0, Es, coord_n]
  tensor_ring over ℚ [P_symm, PP]

lemma nδ (f : F) : ∑ i, n i * δ (E i) f = 0 := by
  simp only [δ_apply]
  tensor_ring over ℚ [nE]

lemma δ_P (v : VF) : δ v (P i j) = -(δ v (n i)*n j + n i*δ v (n j)) := by
  rw [P, map_sub, δ_prod]
  split <;> simp

lemma δ_R_P : δ R (P i j) = 0 := by simp [δ_P, δ_R_n]

lemma δ_E_P (k : Fin 3) :
    δ (E i) (P j k) = -(σ c * (P i j * n k + P i k * n j)) := by
  rw [δ_P, δ_E_n, δ_E_n]
  ring

lemma δ_comm (v w : VF) (f : F) :
    δ v (δ w f) - δ w (δ v f) = δ (fun a => δ v (w a) - δ w (v a)) f := by
  simp only [δ_apply, map_sum, Derivation.leibniz, smul_eq_mul]
  tensor_ring over ℚ [fun i j => coord.commute i j f]

def evV (hx : x ∈ dom q) (v : VF) : V 4 := fun i => ev hx (v i)
def evM (hx : x ∈ dom q) (h : MF) : Mat 4 4 := h.map (ev hx)

lemma Rep.direction {a : F} {f : V 4 → ℝ} (hf : Rep a f)
    (hx : x ∈ dom q) (v : VF) : ev hx (δ v a) = fderiv ℝ f x (evV hx v) := by
  have e : evV hx v = ∑ i, ev hx (v i) • (Pi.single i 1 : V 4) := by
    funext j; simp [evV, Pi.single_apply]
  simp only [δ_apply, map_sum, map_mul, (hf.pd _).eval hx, Cal.D_real, e, map_smul, smul_eq_mul]

lemma ev_Y (hx : x ∈ dom q) : evV hx Y = dr x := by
  funext a; cases a using Fin.cases
  · simp [evV, Y0, dr]
  · simp [evV, Ys, ev_n, dr, dir]

/-! ### Lie brackets -/

def br (v w : VF) : VF :=
  fun a => δ v (w a) - δ w (v a)

lemma br_self (v : VF) : br v v = 0 := funext fun _ => sub_self _
lemma br_swap (v w : VF) : br v w = -br w v := funext fun _ => (neg_sub ..).symm

lemma nm : σ N * σ M = 1 := by rw [← map_mul, NM, map_one]

lemma br_TR : br T R = σ u • T := by
  funext a
  simp only [br, δ_T, zero_sub, Pi.smul_apply, smul_eq_mul]
  cases a using Fin.cases
  · rw [T0, δ_R_rad, d_M]
    simp only [map_neg, map_mul, map_pow]
    tensor_ring over ℚ [nm]
  · rw [Ts, map_zero, neg_zero, mul_zero]

lemma br_TE : br T (E i) = 0 := by
  funext a
  cases a using Fin.cases <;> simp [br, δ_T, T0, Ts, δ_E_rad]

lemma br_RE : br R (E i) = -σ b • E i := by
  funext a
  cases a using Fin.cases
  · simp [br, R0, E0]
  · simp only [br, Es, Rs, δ_R_P, δ_prod, δ_E_rad, δ_E_n,
      Pi.smul_apply, smul_eq_mul, b, map_mul]
    ring

lemma br_EE : br (E i) (E j) = (σ c * n i) • E j - (σ c * n j) • E i := by
  funext a
  cases a using Fin.cases
  · simp [br, E0]
  · simp only [br, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Es, δ_E_P]
    tensor_ring over ℚ [P_symm]

/-! ### Schwarzschild metric -/

def g : MF :=
  Matrix.of (Fin.cases (Fin.cases (-(σ N ^ 2)) fun _ => 0)
    fun i => Fin.cases 0 fun j => σ M ^ 2 * n i * n j + P i j)

lemma g00 : g 0 0 = -(σ N ^ 2) := rfl
lemma g0s : g 0 i.succ = 0 := by simp [g]
lemma gs0 : g i.succ 0 = 0 := by simp [g]
lemma gss : g i.succ j.succ = σ M ^ 2 * n i * n j + P i j := by simp [g]

lemma g_symm (a d : Fin 4) : g a d = g d a := by
  cases a using Fin.cases <;> cases d using Fin.cases
    <;> simp only [g00, g0s, gs0, gss]
  tensor_ring over ℚ [P_symm]

def clock : VF := Fin.cases (σ N) fun _ => 0

lemma gT : g *ᵥ T = -clock := by
  funext a
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  cases a using Fin.cases <;> simp [g00, g0s, gs0, T0, Ts, clock]
  tensor_ring over ℚ [nm]

lemma gR : g *ᵥ R = σ M • Y := by
  funext a
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  cases a using Fin.cases <;> simp [R0, Rs, Y0, Ys, g0s, gss]
  tensor_ring over ℚ [nn, Pn, nm]

lemma gE : g *ᵥ E i = E i := by
  funext a
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  cases a using Fin.cases <;> simp [E0, Es, g0s, gss]
  tensor_ring over ℚ [P_symm, Pn, PP]

def upper : MF :=
  Matrix.of fun a d => -(T a * T d) + R a * R d + ∑ i, E i a * E i d

lemma lower_upper : g * upper = 1 := by
  ext a d : 1
  calc
    _ = -((g *ᵥ T) a * T d) + (g *ᵥ R) a * R d + ∑ i, (g *ᵥ E i) a * E i d := by
      simp only [upper, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
      tensor_ring over ℚ
    _ = _ := by
      simp only [gT, gR, gE, Matrix.one_apply]
      cases a using Fin.cases <;> cases d using Fin.cases <;>
        simp [clock, T0, Ts, R0, Rs, Y0, Ys, E0, Es, nm, Ne.symm (Fin.succ_ne_zero _)]
      unfold P; tensor_ring over ℚ [nm, nn]

lemma metric : EE.IsMetric g :=
  ⟨Matrix.IsSymm.ext (fun a d => g_symm d a),
    Matrix.isUnit_det_of_right_inverse lower_upper⟩

lemma inverse (i j : Fin 4) :
    g⁻¹ i j = -(T i * T j) + R i * R j + ∑ l, E l i * E l j := by
  rw [Matrix.inv_eq_right_inv lower_upper]
  rfl

section
omit q
variable {S : Type} [CommRing S] (h : Matrix (Fin 4) (Fin 4) S)
  (v w z : Fin 4 → S) (a : S)

def bil (v w : Fin 4 → S) : S := v ⬝ᵥ (h *ᵥ w)

lemma bil_zero_left : bil h 0 v = 0 := zero_dotProduct _
lemma bil_zero_right : bil h v 0 = 0 := by simp [bil]

lemma bil_smul_left : bil h (a • v) w = a * bil h v w := smul_dotProduct ..
lemma bil_smul_right : bil h v (a • w) = a * bil h v w := by simp [bil, Matrix.mulVec_smul]

lemma bil_add_left : bil h (v+w) z = bil h v z + bil h w z := add_dotProduct ..
lemma bil_add_right : bil h v (w+z) = bil h v w + bil h v z := by simp [bil, Matrix.mulVec_add]
lemma bil_sub_left : bil h (v-w) z = bil h v z - bil h w z := sub_dotProduct ..
lemma bil_sub_right : bil h v (w-z) = bil h v w - bil h v z := by simp [bil, Matrix.mulVec_sub]
lemma bil_neg_left : bil h (-v) w = -bil h v w := neg_dotProduct ..
lemma bil_neg_right : bil h v (-w) = -bil h v w := by simp [bil, Matrix.mulVec_neg]

variable {h}

lemma bil_symm (hh : h.IsSymm) (v w : Fin 4 → S) :
    bil h v w = bil h w v := by
  rw [bil, bil, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hh.eq, dotProduct_comm]

end

lemma bil_g (v w : VF) : bil g v w = bil g w v := bil_symm metric.isSymm _ _

lemma TT : bil g T T = -1 := by
  rw [bil, gT, dotProduct, Fin.sum_univ_succ]
  simp [T0, Ts, clock, mul_comm (σ M), nm]

lemma RT : bil g R T = 0 := by
  rw [bil, gT, dotProduct, Fin.sum_univ_succ]
  simp [R0, clock]

lemma ET : bil g (E i) T = 0 := by
  rw [bil, gT, dotProduct, Fin.sum_univ_succ]
  simp [E0, clock]

lemma RR : bil g R R = 1 := by
  rw [bil, gR, dotProduct, Fin.sum_univ_succ]
  simp only [Pi.smul_apply, R0, Rs, Ys]
  tensor_ring over ℚ [nn, nm]

lemma ER : bil g (E i) R = 0 := by
  rw [bil, gR, dotProduct, Fin.sum_univ_succ]
  simp only [Pi.smul_apply, E0, Es, Ys]
  tensor_ring over ℚ [Pn]

lemma angMetric : bil g (E i) (E j) = P i j := by
  rw [bil, gE, dotProduct, Fin.sum_univ_succ]
  simp [E0, Es, PP]

lemma TR : bil g T R = 0 := (bil_g ..).trans RT
lemma TE : bil g T (E i) = 0 := (bil_g ..).trans (ET _)
lemma RE : bil g R (E i) = 0 := (bil_g ..).trans (ER _)

lemma expand_v (v : VF) (a : Fin 4) :
    v a = -bil g T v * T a + bil g R v * R a + ∑ i, bil g (E i) v * E i a := by
  calc
    v a = (g⁻¹ *ᵥ (g *ᵥ v)) a := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ metric.isUnit_det, Matrix.one_mulVec]
    _ = _ := by
      simp only [bil, Matrix.mulVec, dotProduct, inverse]
      tensor_ring over ℚ

end

/-!
## Stationary frame geometry

Coordinate covariant differentiation comes from the metric in the
`CoordD` calculus. We evaluate the connection on frame vectors by
Koszul, curvature by commuting frame derivatives. This gives the
components needed for the rough wave and Lichnerowicz operators.
-/

section
open scoped PlainSimp TensorLinear

section

variable [q : Problem] (v w z : VF)

def conn : VF := fun a =>
  δ v (w a) + ∑ i, ∑ j, coord.christ g a i j * v i * w j

lemma dg_symm (i : Fin 4) : (coord.dm g i).IsSymm :=
  Matrix.IsSymm.ext fun a d => congrArg (coord i) (g_symm d a)

lemma christ_symm (i j k : Fin 4) :
    coord.christ g i j k = coord.christ g i k j :=
  EE.christ_symm _ dg_symm i j k

lemma torsion : br v w = conn v w - conn w v := by
  funext a
  plain simp only [br, conn, Pi.sub_apply]
  tensor_ring over ℚ [christ_symm]

lemma pd_metric (a i j : Fin 4) :
    coord a (g i j) = ∑ k, (coord.christ g k a i * g k j + coord.christ g k a j * g i k) :=
  metric.eq_sum_christ dg_symm a i j

lemma compat : δ v (bil g w z) = bil g (conn v w) z + bil g w (conn v z) := by
  plain simp only [bil, Matrix.mulVec, dotProduct, map_sum, conn, δ_apply,
    Derivation.leibniz, smul_eq_mul, pd_metric]
  tensor_ring over ℚ

def koszul : F :=
  δ v (bil g w z) + δ w (bil g z v) - δ z (bil g v w) +
  bil g z (br v w) - bil g w (br v z) - bil g v (br w z)

lemma conn_test : 2 * bil g z (conn v w) = koszul v w z := by
  plain simp only [koszul, compat, torsion, bil_sub_right]
  tensor_ring over ℚ [bil_g]

lemma half_id (a : F) : EE.half * (2 * a) = a := by
  unfold EE.half
  tensor_ring over ℚ

lemma conn_eq (y : VF)
    (ht : koszul v w T = 2 * bil g T y)
    (hr : koszul v w R = 2 * bil g R y)
    (he : ∀ i, koszul v w (E i) = 2 * bil g (E i) y) :
    conn v w = y := by
  have l (s : VF) (h : koszul v w s = 2 * bil g s y) :
      bil g s (conn v w) = bil g s y := by
    rw [← half_id (bil g s (conn v w)), conn_test, h, half_id]
  funext a
  rw [expand_v (conn v w) a, expand_v y a]
  plain simp only [l _ ht, l _ hr, l _ (he _)]

local macro "frame_conn" : tactic =>
  `(tactic|
    (apply conn_eq
     all_goals try intro _
     all_goals
       plain simp only [koszul,
         br_swap R T, br_swap (E _) T, br_swap (E _) R, br_self,
         br_TR, br_TE, br_RE, br_EE,
         bil_neg_right, bil_smul_right, bil_sub_right, bil_add_right, bil_zero_right,
         TT, TR, TE, RT, RR, RE, ET, ER, angMetric,
         δ_T, δ_R_P, δ_E_P, map_neg, Derivation.map_one_eq_zero, map_zero]
     all_goals tensor_ring over ℚ [P_symm]))

lemma conn_TT : conn T T = σ u • R := by frame_conn
lemma conn_TR : conn T R = σ u • T := by frame_conn

variable (i j k : Fin 3)

lemma conn_TE : conn T (E i) = 0 := by frame_conn
lemma conn_RT : conn R T = 0 := by frame_conn
lemma conn_RR : conn R R = 0 := by frame_conn
lemma conn_RE : conn R (E i) = 0 := by frame_conn
lemma conn_ET : conn (E i) T = 0 := by frame_conn
lemma conn_ER : conn (E i) R = σ b • E i := by frame_conn
lemma conn_EE : conn (E i) (E j) =
    -(σ b * P i j) • R - (σ c * n j) • E i := by frame_conn

lemma conn_zero_right : conn v 0 = 0 := by
  funext a; simp [conn]

lemma conn_zero_left : conn 0 v = 0 := by
  funext a; simp [conn, δ_apply]

lemma conn_smul_left (f : F) : conn (f • v) w = f • conn v w := by
  funext a
  plain simp only [conn, δ_apply, Pi.smul_apply]
  tensor_ring over ℚ

lemma conn_smul_right (f : F) :
    conn v (f • w) = δ v f • w + f • conn v w := by
  funext a
  plain simp only [conn, Pi.smul_apply, smul_eq_mul, Pi.add_apply, δ_prod]
  tensor_ring over ℚ

lemma conn_sub_left : conn (v-w) z = conn v z - conn w z := by
  funext a
  plain simp only [conn, δ_apply, Pi.sub_apply]
  tensor_ring over ℚ

lemma conn_sub_right : conn v (w-z) = conn v w - conn v z := by
  funext a
  plain simp only [conn, Pi.sub_apply, map_sub]
  tensor_ring over ℚ

lemma conn_trace (a : Fin 4) :
    -conn T T a + conn R R a + ∑ i, conn (E i) (E i) a =
      -(σ u + 2*σ b) * R a := by
  plain simp only [conn_TT, conn_RR, conn_EE, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]
  tensor_ring over ℚ [trP, nE]

/-! ### Curvature -/

def curv : VF := conn v (conn w z) - conn w (conn v z) - conn (br v w) z

lemma riemannUp_formula (a d i j : Fin 4) :
    coord.riemannUp g a d i j =
      coord.dChrist g i a j d - coord.dChrist g j a i d +
        ∑ k, (coord.christ g a i k * coord.christ g k j d -
          coord.christ g a j k * coord.christ g k i d) := rfl

lemma curv_eq (a : Fin 4) :
    curv v w z a = ∑ i, ∑ j, ∑ k, coord.riemannUp g a k i j * z k * v i * w j := by
  plain simp only [curv, Pi.sub_apply, conn, br, δ_apply, map_add, map_sum,
    Derivation.leibniz, coord.deriv_christ metric.isUnit_det, riemannUp_formula]
  tensor_ring over ℚ [fun i j => coord.commute i j (z a)]

lemma curv_same : curv v v z = 0 := by simp [curv, br_self, conn_zero_left]

lemma curv_symm : curv v w z = -curv w v z := by
  funext a
  plain simp only [Pi.neg_apply, curv_eq, riemannUp_formula]
  tensor_ring over ℚ

lemma ub : σ u * σ b = σ κ := (map_mul ..).symm

lemma cc : σ c * σ c = σ b ^ 2 + 2 * σ κ := by
  have h := congrArg σ spheres
  rw [map_sub, map_pow, map_pow, map_mul, map_ofNat] at h
  rw [h]
  ring

lemma δ_R_c : δ R (σ c) = -(σ b * σ c) := by
  rw [δ_R_rad, d_c, mul_neg, sq, ← mul_assoc, map_neg, map_mul]
  rfl

lemma δ_R_b : δ R (σ b) = σ κ - σ b ^ 2 := by rw [δ_R_rad, D_b, map_sub, map_pow]

lemma δ_R_u : δ R (σ u) = -2 * σ κ - σ u ^ 2 := by
  rw [δ_R_rad, D_u, map_sub, map_pow, map_mul, map_neg, map_ofNat]

local macro "frame_curv" : tactic =>
  `(tactic|
    (funext a
     plain simp only [curv, br_TR, br_TE, br_RE, br_EE,
       conn_TT, conn_TR, conn_TE, conn_RT, conn_RR, conn_RE,
       conn_ET, conn_ER, conn_EE, conn_zero_left, conn_zero_right,
       conn_smul_left, conn_smul_right, conn_sub_left, conn_sub_right,
       Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
       δ_T, δ_prod, δ_E_rad, δ_E_n, δ_E_P,
       δ_R_n, δ_R_P, δ_R_u, δ_R_b, δ_R_c, map_neg]
     tensor_ring over ℚ [P_symm, ub, cc]))

lemma TRT : curv T R T = (2 * σ κ) • R := by frame_curv
lemma TRR : curv T R R = (2 * σ κ) • T := by frame_curv
lemma TRE : curv T R (E i) = 0 := by frame_curv

lemma TET : curv T (E i) T = -σ κ • E i := by frame_curv
lemma TER : curv T (E i) R = 0 := by frame_curv
lemma TEE : curv T (E i) (E j) = -(σ κ * P i j) • T := by frame_curv

lemma RET : curv R (E i) T = 0 := by frame_curv
lemma RER : curv R (E i) R = σ κ • E i := by frame_curv
lemma REE : curv R (E i) (E j) = -(σ κ * P i j) • R := by frame_curv

lemma EET : curv (E i) (E j) T = 0 := by frame_curv
lemma EER : curv (E i) (E j) R = 0 := by frame_curv
lemma EEE : curv (E i) (E j) (E k) =
    (2 * σ κ * P j k) • E i - (2 * σ κ * P i k) • E j := by frame_curv

variable (h : MF)

def act : MF := EE.riemannAct g⁻¹ (coord.riemann g) h

lemma act_apply (a d : Fin 4) :
    act h a d =
      -(∑ k, ∑ i, ∑ j, coord.riemannUp g k a d i * h k j * g⁻¹ j i) := by
  have r : EE.IsCurv (coord.riemann g) :=
    (coord.isMetricJet metric).riemann_isCurv
  have t (i j) : coord.riemann g a i d j =
      -∑ k, g i k * coord.riemannUp g k a d j :=
    r.skew_left ..
  plain simp only [act, EE.riemannAct, EE.raise, Matrix.of_apply, t, Matrix.mul_apply]
  tensor_ring! over ℚ [metric.inv_isSymm.apply, metric.inv_mul']

lemma act_frame : bil (act h) v w =
    bil h (curv w T v) T - bil h (curv w R v) R -
      ∑ i, bil h (curv w (E i) v) (E i) := by
  plain simp only [bil, Matrix.mulVec, dotProduct, act_apply, curv_eq, inverse]
  tensor_ring over ℚ

lemma n_bil_left : ∑ i, n i * bil h (E i) v = 0 := by
  plain simp only [bil, Matrix.mulVec, dotProduct]
  tensor_ring over ℚ [nE]

lemma n_bil_right : ∑ i, n i * bil h v (E i) = 0 := by
  plain simp only [bil, Matrix.mulVec, dotProduct]
  tensor_ring over ℚ [nE]

lemma P_bil_left : ∑ j, P i j * bil h (E j) v = bil h (E i) v := by
  unfold P; tensor_ring over ℚ [n_bil_left v h]

lemma P_bil_right : ∑ j, P i j * bil h v (E j) = bil h v (E i) := by
  unfold P; tensor_ring over ℚ [n_bil_right v h]

def sphereTr := ∑ i, bil h (E i) (E i)

lemma act_TT : bil (act h) T T = -(σ κ * (2 * bil h R R - sphereTr h)) := by
  plain simp only [act_frame, curv_same, TRT, TET, bil_zero_left, bil_smul_left, sphereTr]
  tensor_ring over ℚ

lemma act_RR : bil (act h) R R = σ κ * (-2 * bil h T T - sphereTr h) := by
  plain simp only [act_frame, curv_same, curv_symm R T, TRR, RER,
    bil_zero_left, bil_neg_left, bil_smul_left, sphereTr]
  tensor_ring over ℚ

lemma act_TR : bil (act h) T R = -2 * σ κ * bil h R T := by
  plain simp only [act_frame, curv_same, curv_symm R T, TRT, RET,
    bil_zero_left, bil_neg_left, bil_smul_left]
  tensor_ring over ℚ

lemma act_TE : bil (act h) T (E i) = σ κ * bil h (E i) T := by
  plain simp only [act_frame, curv_symm (E _) T, curv_symm (E _) R, TET, RET, EET,
    bil_zero_left, bil_neg_left, bil_smul_left]
  tensor_ring over ℚ

lemma act_RE : bil (act h) R (E i) = σ κ * bil h (E i) R := by
  plain simp only [act_frame, curv_symm (E _) T, curv_symm (E _) R, TER, RER, EER,
    bil_zero_left, bil_neg_left, bil_smul_left]
  tensor_ring over ℚ

lemma act_EE : bil (act h) (E i) (E j) =
    σ κ * ((bil h T T - bil h R R + 2 * sphereTr h) * P i j - 2 * bil h (E j) (E i)) := by
  plain simp only [act_frame, curv_symm (E _) T, curv_symm (E _) R, TEE, REE, EEE,
    bil_neg_left, bil_sub_left, bil_smul_left, sphereTr]
  tensor_ring over ℚ [P_symm, P_bil_right (E j) i h]

/-! ### Covariant derivatives on frame arguments -/

def grad (f : VF) : MF := Matrix.of (coord.nablaCov g f)

def nab (h : MF) (v : VF) : MF :=
  Matrix.of fun i j => ∑ k, v k * coord.nabla g h k i j

lemma grad_eq (f : VF) :
    bil (grad f) v w = δ v (f ⬝ᵥ w) - f ⬝ᵥ conn v w := by
  plain simp only [grad, EE.CoordD.nablaCov, EE.nablaCov, EE.CoordD.dv, bil,
    Matrix.mulVec, dotProduct, Matrix.of_apply, conn, δ_apply, map_sum,
    Derivation.leibniz]
  tensor_ring over ℚ

lemma nab_eq :
    bil (nab h v) w z =
      δ v (bil h w z) - bil h (conn v w) z - bil h w (conn v z) := by
  plain simp only [nab, EE.CoordD.nabla, EE.nabla, EE.CoordD.dm_apply, bil,
    Matrix.mulVec, dotProduct, Matrix.of_apply, conn, δ_apply, map_sum,
    Derivation.leibniz]
  tensor_ring over ℚ

lemma square_nab (a d : Fin 4) :
    nab (nab h v) v a d =
      (∑ i, ∑ j, v i * v j * coord.second g h i j a d) + nab h (conn v v) a d := by
  conv_lhs =>
    rw [nab, Matrix.of_apply]
    simp only [EE.CoordD.nabla, EE.nabla, EE.CoordD.dm_apply, Matrix.of_apply]
  plain simp only [EE.CoordD.second, EE.CoordD.nablaThree, EE.nablaThree, nab,
    conn, δ_apply, Matrix.of_apply, EE.CoordD.dm_apply, map_sum, Derivation.leibniz]
  tensor_ring over ℚ

def drift : F := σ u + 2*σ b

lemma wave_as_nab :
    coord.wave g h =
    -nab (nab h T) T + nab (nab h R) R +
      (∑ i, nab (nab h (E i)) (E i)) + drift • nab h R := by
  ext a d : 1
  plain simp only [EE.CoordD.wave, Matrix.sum_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, square_nab, inverse]
  plain simp only [nab, Matrix.of_apply]
  tensor_linear over ℚ unfolding [drift] [conn_trace]

lemma div_entry (a : Fin 4) :
    coord.divCov g h a = ∑ i, ∑ j, g⁻¹ i j * coord.nabla g h i j a := rfl

lemma wave_grad (f : VF) : coord.waveCov g f = coord.divCov g (grad f) := by
  funext a
  plain simp only [EE.CoordD.waveCov, Finset.sum_apply, div_entry]
  rfl

lemma div_frame :
    coord.divCov g h ⬝ᵥ v =
      δ R (bil h R v) + bil h T (conn T v) - bil h R (conn R v) +
      (∑ i, (δ (E i) (bil h (E i) v) - bil h (E i) (conn (E i) v))) +
      drift * bil h R v := by
  have f : coord.divCov g h ⬝ᵥ v =
      -bil (nab h T) T v + bil (nab h R) R v +
        ∑ i, bil (nab h (E i)) (E i) v := by
    plain simp only [bil, Matrix.mulVec, dotProduct, div_entry, inverse, nab, Matrix.of_apply]
    tensor_ring over ℚ
  have t : -bil h (conn T T) v + bil h (conn R R) v +
        ∑ i, bil h (conn (E i) (E i)) v = -drift * bil h R v := by
    tensor_linear over ℚ unfolding [bil, drift] [conn_trace]
  rw [f]
  plain simp only [nab_eq, δ_T]
  tensor_linear over ℚ [t]

lemma wave_frame :
    bil (coord.wave g h) v w =
      bil (nab h T) (conn T v) w + bil (nab h T) v (conn T w) +
      (δ R (bil (nab h R) v w) - bil (nab h R) (conn R v) w - bil (nab h R) v (conn R w)) +
      (∑ i, (δ (E i) (bil (nab h (E i)) v w) -
        bil (nab h (E i)) (conn (E i) v) w - bil (nab h (E i)) v (conn (E i) w))) +
      drift * bil (nab h R) v w := by
  have f : bil (coord.wave g h) v w =
      -bil (nab (nab h T) T) v w + bil (nab (nab h R) R) v w +
      (∑ i, bil (nab (nab h (E i)) (E i)) v w) +
      drift * bil (nab h R) v w := by
    rw [wave_as_nab]; tensor_linear over ℚ unfolding [bil]
  rw [f]
  plain simp only [nab_eq _ _ _ (nab h _), δ_T]
  tensor_ring over ℚ

def tr : MF →ₗ[F] F where
  toFun := EE.pair g⁻¹
  map_add' _ _ := by tensor_linear over ℚ unfolding [EE.pair]
  map_smul' _ _ := by
    rw [RingHom.id_apply]
    tensor_linear over ℚ unfolding [EE.pair]

lemma tr_def : tr h = EE.pair g⁻¹ h := rfl

lemma tr_frame : tr h = -bil h T T + bil h R R + sphereTr h := by
  plain simp only [tr_def, EE.pair, inverse, sphereTr, bil, Matrix.mulVec, dotProduct]
  tensor_ring over ℚ

lemma tr_act : tr (act h) = 0 := by
  rw [tr_frame]
  plain simp only [sphereTr, act_TT, act_RR, act_EE]
  tensor_ring over ℚ [trP]

lemma tr_nab : tr (nab h v) = δ v (tr h) := by
  have d (i a b) : coord i (g⁻¹ a b) = EE.linInv g⁻¹ (coord.dm g i) a b :=
    congrArg (fun m : MF => m a b) (coord.dm_inv metric.isUnit_det i)
  plain simp only [tr_def, EE.pair, δ_apply, map_sum, Derivation.leibniz, d, EE.linInv,
    EE.raise, Matrix.neg_apply, Matrix.mul_apply, nab, EE.CoordD.nabla, EE.nabla,
    Matrix.of_apply, EE.CoordD.dm_apply, pd_metric]
  tensor_ring over ℚ [metric.inv_mul', metric.mul_inv']

/-- Stationary scalar wave operator. -/
def S (f : F) :=
  δ R (δ R f) + (∑ i, δ (E i) (δ (E i) f)) + drift * δ R f

lemma tr_wave : tr (coord.wave g h) = S (tr h) := by
  rw [wave_as_nab]
  plain simp only [map_add, map_neg, map_sum, map_smul, tr_nab, δ_T, neg_zero, zero_add]
  rfl

lemma S_zero : S 0 = 0 := by simp [S]

lemma S_neg (f : F) : S (-f) = -S f := by
  plain simp only [S, map_neg]
  tensor_ring over ℚ

end

/-! ### Component equations

Angular differential operators here refer to the sphere of actual
radius `r`; `divK` includes the projection correction for tensors.
-/

variable [game : Problem]

abbrev Spins := Fin 3 → F

def sdiv (o : Spins) := ∑ i, δ (E i) (o i)

def spinLap (o : Spins) (i : Fin 3) :=
  S (o i) + σ c ^ 2 * o i + 2 * σ c * n i * sdiv o

def Harm (f : VF) : Prop := coord.waveCov g f = 0

def fT (f : VF) := f ⬝ᵥ T
def fR (f : VF) := f ⬝ᵥ R
def fE (f : VF) : Spins := fun i => f ⬝ᵥ E i

def p (h : MF) := -bil h T T
def q (h : MF) := bil h R R
def z (h : MF) := bil h T R
def v (h : MF) : Spins := fun i => bil h T (E i)
def w (h : MF) : Spins := fun i => bil h R (E i)
def k (h : MF) (i j : Fin 3) := bil h (E i) (E j)

lemma tr_eq (h : MF) : tr h = p h + q h + sphereTr h := tr_frame h

def divK (h : MF) (i : Fin 3) :=
  (∑ j, δ (E j) (k h j i)) + σ c * n i * sphereTr h

/-- Gauge defect. -/
def B (h : MF) : VF := coord.divCov g h -
  (EE.half : F) • coord.ds (tr h)

structure KernelPDE (h : MF) : Prop where
  symm : h.IsSymm
  wave : coord.wave g h + (2 : F) • act h = 0
  gauge : Harm (B h)

lemma B_dot (h : MF) (s : VF) :
    B h ⬝ᵥ s = coord.divCov g h ⬝ᵥ s - EE.half * δ s (tr h) := by
  plain simp only [B, dotProduct, Pi.sub_apply, Pi.smul_apply, EE.CoordD.ds, δ_apply]
  tensor_ring over ℚ

variable {h : MF} (i : Fin 3)

lemma B_T (hs : h.IsSymm) :
    fT (B h) =
      δ R (z h) + 2*(σ u + σ b)*z h + sdiv (v h) := by
  rw [fT, B_dot, div_frame]
  plain simp only [conn_TT, conn_RT, conn_ET, bil_zero_right, bil_smul_right,
    δ_T, drift, z, sdiv, v, bil_symm hs R T, bil_symm hs (E _) T]
  tensor_ring over ℚ

lemma B_R (hs : h.IsSymm) :
    fR (B h) =
      δ R (q h) + σ u * (q h - p h) + σ b * (2*q h - sphereTr h) +
        sdiv (w h) - EE.half * δ R (tr h) := by
  rw [fR, B_dot, div_frame]
  plain simp only [conn_TR, conn_RR, conn_ER, bil_zero_right, bil_smul_right,
    drift, q, p, sdiv, w, sphereTr, bil_symm hs (E _) R]
  tensor_ring over ℚ

lemma B_E (hs : h.IsSymm) :
    fE (B h) i =
      δ R (w h i) + (σ u + 3*σ b)*w h i + divK h i -
        EE.half * δ (E i) (tr h) := by
  rw [fE, B_dot, div_frame]
  plain simp only [conn_TE, conn_RE, conn_EE, bil_zero_right, bil_sub_right, bil_smul_right,
    drift, w, divK, k, sphereTr, bil_symm hs (E _) R]
  tensor_ring over ℚ [P_symm, P_bil_right R i h]

lemma Pδ (f : F) : ∑ j, P i j * δ (E j) f = δ (E i) f := by
  unfold P; tensor_ring over ℚ [nδ f]

namespace KernelPDE
variable (he : KernelPDE h)
include he

lemma trace : S (tr h) = 0 := by
  have eq := congrArg tr he.wave
  simpa only [map_add, tr_wave, map_smul, tr_act, map_zero, smul_zero, add_zero] using eq

lemma eq (s t : VF) : bil (coord.wave g h) s t + 2 * bil (act h) s t = 0 := by
  tensor_linear over ℚ unfolding [bil] [he.wave]

local macro "wave_simp " hs:term : tactic =>
  `(tactic|
    (rw [wave_frame]
     plain simp only [act_TT, act_RR, act_TR, act_TE, act_RE, act_EE,
       conn_TT, conn_TR, conn_TE, conn_RT, conn_RR, conn_RE, conn_ET, conn_ER, conn_EE,
       bil_zero_left, bil_zero_right, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right]
     plain simp only [nab_eq,
       conn_TT, conn_TR, conn_TE, conn_RT, conn_RR, conn_RE, conn_ET, conn_ER, conn_EE,
       p, q, z, v, w, divK, k, sphereTr, spinLap, sdiv, S,
       bil_zero_left, bil_zero_right, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right,
       bil_symm $hs R T, bil_symm $hs (E _) T, bil_symm $hs (E _) R,
       δ_T, δ_prod, δ_E_rad, δ_E_n, δ_E_P, map_zero, map_neg, map_sub,
       sub_zero, zero_mul]))

lemma p_eq :
    S (p h) + 2*σ u ^ 2 * (q h - p h) + 2*σ κ * (2*q h - sphereTr h) = 0 := by
  rw [← neg_zero, ← he.eq T T]
  wave_simp he.symm
  tensor_ring over ℚ

lemma q_eq :
    S (q h) + 2*σ u ^ 2 * (p h - q h) + σ b ^ 2 * (2*sphereTr h - 4*q h) -
      4*σ b*sdiv (w h) + 2*σ κ * (2*p h - sphereTr h) = 0 := by
  rw [← he.eq R R]
  wave_simp he.symm
  tensor_ring over ℚ [trP, n_bil_right R h]

lemma z_eq :
    S (z h) - (4*σ u ^ 2 + 2*σ b ^ 2 + 4*σ κ)*z h - 2*σ b*sdiv (v h) = 0 := by
  rw [← he.eq T R]
  wave_simp he.symm
  tensor_ring over ℚ [trP, n_bil_right T h]

lemma v_eq :
    spinLap (v h) i - (σ u - σ b)^2 * v h i + 2*σ b*δ (E i) (z h) = 0 := by
  rw [← he.eq T (E i)]
  wave_simp he.symm
  tensor_ring over ℚ [trP, P_symm, Pn, n_bil_right T h, P_bil_right T i h, ub,
    Pδ i (bil h T R)]

lemma w_eq :
    spinLap (w h) i - (σ u ^ 2 + 5*σ b ^ 2 - 2*σ κ)*w h i +
      2*σ b*(δ (E i) (q h) - divK h i) = 0 := by
  rw [← he.eq R (E i)]
  wave_simp he.symm
  tensor_ring over ℚ [trP, P_symm, Pn, n_bil_right R h, P_bil_right R i h,
    n_bil_left (E i) h, Pδ i (bil h R R)]

lemma k_eq (hp : p h = 0) (hq : q h = 0) (hw : ∀ l, w h l = 0)
    (ht : sphereTr h = 0) (hd : ∀ l, divK h l = 0) (j : Fin 3) :
    S (k h i j) = 0 := by
  plain simp only [p, neg_eq_zero] at hp
  unfold q at hq; unfold w at hw
  plain simp only [divK, k, ht, mul_zero, add_zero] at hd
  have hd' (l) : ∑ a, δ (E a) (bil h (E l) (E a)) = 0 := by
    rw [← hd l]
    exact Finset.sum_congr rfl (fun a _ => by rw [bil_symm he.symm])
  unfold sphereTr at ht
  rw [← he.eq (E i) (E j)]
  wave_simp he.symm
  plain simp only [hp, hq, hw, ht, map_zero, mul_zero, sub_zero]
  tensor_ring over ℚ [P_symm, cc, hd, hd', ht, bil_symm he.symm,
    P_bil_left (E i) j h, P_bil_left (E j) i h,
    n_bil_left (E i) h, n_bil_left (E j) h]

end KernelPDE

lemma dotT (f : VF) : f ⬝ᵥ T = fT f := rfl
lemma dotR (f : VF) : f ⬝ᵥ R = fR f := rfl
lemma dotE (f : VF) : f ⬝ᵥ E i = fE f i := rfl

lemma n_fE (f : VF) : ∑ i, n i * fE f i = 0 := by
  unfold fE dotProduct; tensor_ring over ℚ [nE]

namespace Harm
variable {f : VF} (hf : Harm f)
include hf

lemma eq (s : VF) : coord.divCov g (grad f) ⬝ᵥ s = 0 := by
  rw [← wave_grad, hf, zero_dotProduct]

local macro "div_simp" : tactic =>
  `(tactic|
    (rw [div_frame]
     plain simp only [conn_TT, conn_TR, conn_TE, conn_RT, conn_RR, conn_RE, conn_ET, conn_ER, conn_EE,
       bil_zero_right, bil_sub_right, bil_smul_right]
     plain simp only [grad_eq,
       conn_TT, conn_TR, conn_TE, conn_RT, conn_RR, conn_RE, conn_ET, conn_ER, conn_EE,
       spinLap, sdiv, S,
       dotProduct_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotT, dotR, dotE,
       δ_T, δ_prod, δ_E_rad, δ_E_n, δ_E_P, map_zero, map_neg, map_sub, sub_zero, zero_mul]))

lemma T_eq : S (fT f) - σ u ^ 2 * fT f = 0 := by
  rw [← hf.eq T]
  div_simp
  tensor_ring over ℚ

lemma R_eq :
    S (fR f) - (σ u ^ 2 + 2*σ b ^ 2)*fR f - 2*σ b*sdiv (fE f) = 0 := by
  rw [← hf.eq R]
  div_simp
  tensor_ring over ℚ [trP, n_fE f]

lemma E_eq :
    spinLap (fE f) i - σ b ^ 2 * fE f i + 2 * σ b * δ (E i) (fR f) = 0 := by
  have e : ∑ j, P i j * fE f j = fE f i := by unfold P; tensor_ring over ℚ [n_fE f]
  rw [← hf.eq (E i)]
  div_simp
  tensor_ring over ℚ [P_symm, Pn, e, n_fE f, Pδ i (fR f)]

end Harm

lemma slope_fE (f : VF) :
    ∑ j, n j * δ (E i) (fE f j) = -(σ c * fE f i) := by
  have h₁ := congrArg (δ (E i)) (n_fE f)
  plain simp only [map_sum, δ_prod, δ_E_n, map_zero] at h₁
  unfold P at h₁
  apply sub_eq_zero.mp
  rw [← h₁]
  tensor_ring over ℚ [n_fE f]

def energy (f : VF) : F :=
  fT f ^ 2 + fR f ^ 2 + ∑ i, fE f i ^ 2

lemma S_add (f g : F) : S (f + g) = S f + S g := by
  plain simp only [S, map_add]; tensor_ring over ℚ

lemma S_sum (f : Spins) : S (∑ i, f i) = ∑ i, S (f i) := by
  plain simp only [S, map_sum]; tensor_ring over ℚ

lemma S_sq (a : F) :
    S (a^2) = 2 * (a*S a + δ R a ^ 2 + ∑ i, δ (E i) a ^ 2) := by
  plain simp only [S, sq, δ_prod, map_add]; tensor_ring over ℚ

lemma Harm.bochner {f : VF} (hf : Harm f) :
    S (energy f) = 2 * (
      σ u ^ 2 * (fT f ^ 2 + fR f ^ 2) +
      δ R (fT f) ^ 2 + δ R (fR f) ^ 2 +
      ∑ i, (δ R (fE f i) ^ 2 + δ (E i) (fT f) ^ 2 +
        (δ (E i) (fR f) - σ b * fE f i) ^ 2 +
        ∑ j, (δ (E i) (fE f j) + σ c * n j * fE f i + σ b * P i j * fR f) ^ 2)) := by
  have et := sub_eq_zero.mp hf.T_eq
  have er := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hf.R_eq)
  have ee (i) := hf.E_eq i
  unfold spinLap at ee
  plain simp only [← sub_neg_eq_add, sub_eq_iff_eq_add] at ee
  plain simp only [energy, S_add, S_sum, S_sq, et, er, ee, P, sdiv]
  tensor_ring over ℚ [nn, n_fE f, fun i => slope_fE i f]

lemma Harm.energy_sub {f : VF} (hf : Harm f) {x} (hx : x ∈ dom game) :
    0 ≤ ev hx (S (energy f)) := by
  rw [hf.bochner]
  plain simp only [map_add, map_sum, map_mul, map_pow, map_ofNat]
  positivity

lemma energy_nonneg (f : VF) {x} (hx : x ∈ dom game) :
    0 ≤ ev hx (energy f) := by
  plain simp only [energy, map_add, map_pow, map_sum]
  positivity

lemma cov_expand (f : VF) :
    g⁻¹ *ᵥ f = -(fT f) • T + fR f • R + ∑ i, fE f i • E i := by
  funext a
  plain simp only [Matrix.mulVec, dotProduct, inverse, fT, fR, fE,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  tensor_ring over ℚ

lemma cov_zero {f : VF} (ht : f ⬝ᵥ T = 0) (hr : f ⬝ᵥ R = 0)
    (he : ∀ i, f ⬝ᵥ E i = 0) : f = 0 := by
  have eq := cov_expand f
  simp [fT, fR, fE, ht, hr, he] at eq
  rw [← Matrix.one_mulVec f, ← Matrix.mul_nonsing_inv g metric.isUnit_det,
    ← Matrix.mulVec_mulVec, eq, Matrix.mulVec_zero]

lemma energy_zero {f : VF} (hf : energy f = 0) : f = 0 := by
  have e {x} (hx : x ∈ dom game) := congrArg (ev hx) hf
  simp (disch := (intros; positivity)) only [energy, map_add, map_pow, map_sum, map_zero,
    add_eq_zero_iff_of_nonneg, Finset.sum_eq_zero_iff_of_nonneg,
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff] at e
  apply cov_zero
  · exact Script.ext fun hx => (e hx).1.1
  · exact Script.ext fun hx => (e hx).1.2
  · exact fun i => Script.ext fun hx => (e hx).2 i

lemma tensor_zero (hs : h.IsSymm)
    (hp : p h = 0) (hq : q h = 0) (hz : z h = 0)
    (hv : ∀ i, v h i = 0) (hw : ∀ i, w h i = 0) (hk : ∀ i j, k h i j = 0) :
    h = 0 := by
  have rule (s : VF) (ht : bil h T s = 0) (hr : bil h R s = 0)
      (he : ∀ i, bil h s (E i) = 0) : h *ᵥ s = 0 := by
    apply cov_zero
    · rw [dotProduct_comm]; exact ht
    · rw [dotProduct_comm]; exact hr
    · intro i; rw [dotProduct_comm]; exact (bil_symm hs ..).trans (he _)
  have t := rule T (neg_eq_zero.mp hp) ((bil_symm hs ..).trans hz) hv
  have r' := rule R hz hq hw
  have e (i) := rule (E i) (hv _) (hw _) (hk _)
  ext a d : 1
  exact congrFun (cov_zero (f := h a) (congrFun t a) (congrFun r' a)
    (fun i => congrFun (e i) a)) d

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel
