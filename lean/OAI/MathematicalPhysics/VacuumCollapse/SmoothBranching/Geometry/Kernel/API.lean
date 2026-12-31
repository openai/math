module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly

/-!
# A kernel device for ray correction

Main estimates and comparison interface.

* `Device`: makes a momentum correction from metrics and scales.
* `Device.Basic`: local boosted-jet estimates of the correction and of
  the corrected-field error, also an enhanced estimate with grazing.
* `Device.Statistical`: application of straight segment moment tests
  (`Test`) to get C¹ corrected flow convergence, all inputs, including
  frequency.
* `Ho`: C¹ comparison also for raw rays, in a low-amplitude regime.

The statements use `Ultra`. They can be used
with `[API]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Ultra Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

local notation "X" => V 4
local notation "P" => V 3

/-! ## Device -/

def box (g : Met) (x : X) (d : ℝ) : Met := fun y => g (x + d • y)

structure Device where
  kernel : Met → Met → ℝ → P → P

namespace Device

variable (d : Device)

/-- Maps corrected momentum to raw momentum by adding this term.
The kernel sees the metrics in a box centered at x. -/
def beta (g₀ g₁ : Met) (D e : X → ℝ) (x : X) : P → P :=
  d.kernel (box g₀ x (D x)) (box g₁ x (D x)) (e x)

def corr (g₀ g₁ : Met) (D e : X → ℝ) : Corr :=
  (Corr.ofMap fun x p => p + d.beta g₀ g₁ D e x p).symm

theorem corr_bwd (g₀ g₁ : Met) (D e : X → ℝ) (x : X) (p : P) :
    (d.corr g₀ g₁ D e).bwd x p = p + d.beta g₀ g₁ D e x p := rfl

variable {g₀ g₁ f₀ f₁ : Met} {D e D' e' : X → ℝ} {x z : X} {R : ℝ}

lemma beta_box (h₀ : f₀ = box g₀ z R) (h₁ : f₁ = box g₁ z R)
    (hD : R * D' x = D (z + R • x)) (he : e' x = e (z + R • x)) :
    d.beta f₀ f₁ D' e' x = d.beta g₀ g₁ D e (z + R • x) := by
  have h (g : Met) :
      box (box g z R) x (D' x) = box g (z + R • x) (D (z + R • x)) := by
    funext y
    simp only [box, smul_add, ← mul_smul, hD, add_assoc]
  rw [h₀, h₁, beta, beta, he, h, h]

lemma corr_box (h₀ : f₀ = box g₀ z R) (h₁ : f₁ = box g₁ z R)
    (hD : R * D' x = D (z + R • x)) (he : e' x = e (z + R • x)) :
    (d.corr f₀ f₁ D' e').bwd x = (d.corr g₀ g₁ D e).bwd (z + R • x) ∧
      (d.corr f₀ f₁ D' e').fwd x = (d.corr g₀ g₁ D e).fwd (z + R • x) := by
  simp only [corr, Corr.ofMap, Corr.symm, d.beta_box h₀ h₁ hD he, and_self]

end Device

/-! ## Local estimates -/

/-- Boost derivatives (all coordinates at the same scale). -/
def boost {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ)
    (f : E → F) (x : E) : E → F := fun z => f (x + r • z)

def BoostJet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Budget) (k : ℕ) (ε A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  JetAt b k A (boost ε f x) 0

def source (g₀ g₁ : Met) : Met :=
  Coord.linRic g₀ (g₁ - g₀)

/-- Footprint for applying the local estimate. -/
def Within (ε : Hy ℝ) (x y : Hy X) : Prop :=
  Ev (‖y - x‖ ≤ ε ^ (0.09 : ℝ))

section

variable (b : Budget) (k : ℕ) (ε A τ : Hy ℝ)
  (g₀ g₁ : Hy Met) (D e : Hy (X → ℝ)) (x : Hy X)

/-- Assumptions at a point of the footprint.
Slicing is uniformly good in the given budget; the increment is small;
use linearized Ricci as source. -/
structure Data : Prop where
  sliced₀ : Ev (Sliced (g₀ x))
  sliced₁ : Ev (Sliced (g₁ x))
  det : (g₀ x).det ≐[b] 1
  inv : (g₀ x)⁻¹ 0 0 ≐[b] 1
  reg : JetAt b k 1 g₀ x
  incr : BoostJet b k ε (A * ε) (g₁ - g₀) x
  src : BoostJet b k ε (A * τ ^ 2 / ε) (source g₀ g₁) x
  D_pos : Ev (0 < D x)
  e_pos : Ev (0 < e x)
  D_size : D x ≐[b] 1
  e_size : e x ≐[b] ε
  D_jet : JetAt b k 1 D x
  e_jet : JetAt b k ε e x

/-- Local hypotheses in box-normalized units.
Here ε measures wavelength and e is allowed to vary comparably to ε.
A can be very small or fairly large.
τ is usually √ε, but here there's a tradeoff: when linearized
Ricci is smaller we can get better estimates on field value. -/
structure Input : Prop where
  ε_pos : Ev (0 < ε)
  small : ε ≺[b] 1
  log : Real.log ε ≲[b] 1
  A_pos : Ev (0 < A)
  amp : A * ε ^ (0.2 : ℝ) ≺[b] 1
  τ_pos : Ev (0 < τ)
  lo : ε ^ (0.8 : ℝ) ≲[b] τ
  hi : τ ≲[b] Real.sqrt ε
  data : ∀ y : Hy X, Within ε x y → Data b (k + 32) ε A τ g₀ g₁ D e y

end

/-- Pack a spacetime-momentum point for `Bichar`. -/
def atPhase (x : X) (p : P) : ℝ × Phase := (x 0, sp x, p)

def fieldError (g₀ g₁ : Met) (c : Corr) : ℝ × Phase → Phase :=
  cField g₁ c - field g₀

def projError (g₀ g₁ : Met) (c : Corr) : ℝ × Phase → Phase :=
  pcField g₁ c - pcField g₀ Corr.unit

def correction (c : Corr) (z : X × P) : P := c.bwd z.1 z.2 - z.2

def vertical (c : Corr) (z : X × P) : P →L[ℝ] P :=
  fderiv ℝ (fun p => correction c (z.1, p)) z.2

/-- Gain in corrected field value, and through one derivative, at momentum p
(and boosted jets thereof). -/
structure Bounds (b : Budget) (k : ℕ) (ε A τ : Hy ℝ) (g₀ g₁ : Hy Met)
    (c : Hy Corr) (x : Hy X) (p : Hy P) : Prop where
  small : BoostJet b k ε (A * ε) (correction c) (x, p)
  vert : BoostJet b k ε (A * Real.sqrt ε) (vertical c) (x, p)
  value : BoostJet b k ε (A * τ) (fieldError g₀ g₁ c) (atPhase x p)
  deriv : BoostJet b k ε (A + A ^ 2) (fderiv ℝ (fieldError g₀ g₁ c)) (atPhase x p)

def tangent (g : Met) (x : X) (p : P) : X := tang (g x) p

def average (f : Met) (y V : X) (l : ℝ) : Mat 4 4 :=
  ∫ t in (0:ℝ)..1, f (y + (t * l) • V)

/-- Additional hypotheses giving enhanced smallness of derivatives of
the projectivized field error. Orthogonality is in the background metric
at x, against the reference ray direction.
For averaging it suffices to have one direction. -/
structure Grazing (b : Budget) (ε : Hy ℝ) (g₀ g₁ : Hy Met)
    (x : Hy X) (p : Hy P) : Prop where
  transv : ∀ V : Hy X, ‖V‖ ≲[b] 1 → Ev (bil (g₀ x) (tangent g₀ x p) V = 0) →
    ∀ y : Hy X, Within ε x y →
      ‖fderiv ℝ (g₁ - g₀) y V‖ ≺[b] 1 ∧
      ε * ‖fderiv ℝ (source g₀ g₁) y V‖ ≺[b] 1
  slot : ∀ V : Hy X, ‖V‖ ≲[b] 1 →
    ∀ y : Hy X, Within ε x y →
      ‖(fderiv ℝ (g₁ - g₀) y V) *ᵥ tangent g₀ x p‖ ≺[b] 1
  avg : ∃ V : Hy X, ‖V‖ ≲[b] 1 ∧
    ∀ l : Hy ℝ, Ev (0 < l) → ε ≺[b] l → l ≲[b] ε ^ (0.99 : ℝ) →
    ∀ y : Hy X, Within ε x y →
      ‖average (source g₀ g₁) y V l‖ ≺[b] 1

/-- Optional hypothesis for qualitative regularity at high orders. -/
def High (k : ℕ) (g₀ g₁ : Met) (D e : X → ℝ) (x : X) : Prop :=
  ContDiffAt ℝ (k + 6 : ℕ) g₀ x ∧ ContDiffAt ℝ (k + 6 : ℕ) g₁ x ∧
  ContDiffAt ℝ (k + 6 : ℕ) D x ∧ ContDiffAt ℝ (k + 6 : ℕ) e x

namespace Device

variable (d : Device)

structure Basic : Prop where
  reg {b : Budget} {k : ℕ} {ε A τ : Hy ℝ} {g₀ g₁ : Hy Met}
    {D e : Hy (X → ℝ)} {x : Hy X}
    (h : Input b k ε A τ g₀ g₁ D e x) :
    Ev ((d.corr g₀ g₁ D e).Regular (k + 2 : ℕ) x)
  high {b : Budget} {k : ℕ} {ε A τ : Hy ℝ} {g₀ g₁ : Hy Met}
    {D e : Hy (X → ℝ)} {x : Hy X} {m : Hy ℕ}
    (h : Input b k ε A τ g₀ g₁ D e x)
    (hm : ∀ y : Hy X, Within ε x y → Ev (High m g₀ g₁ D e y)) :
    Ev ((d.corr g₀ g₁ D e).Regular m x)
  bounds {b : Budget} {k : ℕ} {ε A τ : Hy ℝ} {g₀ g₁ : Hy Met}
    {D e : Hy (X → ℝ)} {x : Hy X}
    (h : Input b k ε A τ g₀ g₁ D e x) {p : Hy P} (hp : ‖p‖ ≐[b] 1) :
    Bounds b k ε A τ g₀ g₁ (d.corr g₀ g₁ D e) x p
  enhanced {b : Budget} {k : ℕ} {ε : Hy ℝ} {g₀ g₁ : Hy Met}
    {D e : Hy (X → ℝ)} {x : Hy X}
    (h : Input b k ε 1 (Real.sqrt ε) g₀ g₁ D e x) {p : Hy P} (hp : ‖p‖ ≐[b] 1)
    (hg : Grazing b ε g₀ g₁ x p) :
    jnorm k (boost ε (fderiv ℝ (projError g₀ g₁ (d.corr g₀ g₁ D e))) (atPhase x p)) 0 ≺[b] 1

end Device

/-! ## Comparison results -/

def Halo (U : Set X) (y : Hy X) : Prop := ∃ x ∈ U, Near (𝓝 x) y

/-- Regularity and convergence hypotheses in the comparison setting. -/
structure Background (U : Set X) (g : Met) (g₀ g₁ : Hy Met) : Prop where
  op : IsOpen U
  sliced : ∀ x ∈ U, Sliced (g x)
  tends : TendsCOn 60 uf (@g₀) g U
  inputs : ∀ y : Hy X, Halo U y →
    Ev (Sliced (g₀ y) ∧ Sliced (g₁ y) ∧ ContDiffAt ℝ 60 g₁ y)

/-- Statistical test hypotheses. -/
structure Stat (m : ℕ) (U : Set X) (g : Met) (g₀ g₁ : Hy Met)
    (s : Hy Scale) (D : Hy (X → ℝ)) : Prop
    extends Background U g g₀ g₁ where
  good : Ev (s.Good m)
  large : Near atTop s.K
  test : ∀ y : Hy X, Halo U y → Ev (Test s g₀ g₁ y)
  scale : ∀ y : Hy X, Halo U y →
    Ev (0 < D y ∧ ContDiffAt ℝ 60 D y) ∧
      1 ≲ D y ∧ jnorm 60 D y ≲ 1

/-- Low-amplitude regime for stronger comparison (`Ho`). -/
structure Small (U : Set X) (g : Met) (g₀ g₁ : Hy Met)
    (r : Hy ℝ) (δ : ℝ) : Prop
    extends Background U g g₀ g₁ where
  pos : Ev (0 < r)
  small : r ≺ 1
  gain : 0 < δ
  osc : ∀ y : Hy X, Halo U y →
    jnorm 50 (boost r (g₁ - g₀) y) 0 ≲ r ^ (1 + δ)
  ric : ∀ y : Hy X, Halo U y →
    jnorm 50 (boost r (ricDiff g₀ g₁) y) 0 ≲ r ^ δ

def Device.statCorr (d : Device) (g₀ g₁ : Met) (s : Scale) (D : X → ℝ) : Corr :=
  d.corr g₀ g₁ D (fun _ => s.r)

structure Device.Statistical (d : Device) (m : ℕ) : Prop where
  plus {U : Set X} {g : Met} {g₀ g₁ : Hy Met} {s : Hy Scale} {D : Hy (X → ℝ)}
    (h : Stat m U g g₀ g₁ s D) :
    Plus uf (@g₁) (fun i => d.statCorr (@g₀ i) (@g₁ i) (@s i) (@D i)) g U
  high {U : Set X} {g : Met} {g₀ g₁ : Hy Met} {s : Hy Scale} {D : Hy (X → ℝ)} {k : Hy ℕ}
    (h : Stat m U g g₀ g₁ s D)
    (hk : ∀ y : Hy X, Halo U y → Ev (High k g₀ g₁ D (fun _ => s.r) y)) :
    ∀ y : Hy X, Halo U y → Ev ((d.statCorr g₀ g₁ s D).Regular k y)

def Ho : Prop :=
  ∀ {U : Set X} {g : Met} {g₀ g₁ : Hy Met} {r : Hy ℝ} {δ : ℝ},
    Small U g g₀ g₁ r δ →
    Plus uf (@g₁) (fun _ => Corr.unit) g U

/-! ## API -/

class API : Prop where
  works : ∃ d : Device, d.Basic ∧ ∃ m, d.Statistical m
  ho : Ho

instance : Nonempty Device := ⟨⟨fun _ _ _ _ => 0⟩⟩

/-- One universal device. -/
def device : Device :=
  Classical.epsilon (fun d => d.Basic ∧ ∃ m, d.Statistical m)

/-- The absolute order of gain requested in `Scale.Good`. -/
def order : ℕ := Classical.epsilon device.Statistical

section Use
variable [API]

theorem basic : device.Basic :=
  (Classical.epsilon_spec API.works).1

theorem statistical : device.Statistical order :=
  Classical.epsilon_spec ((Classical.epsilon_spec API.works).2)

theorem Stat.plus {U : Set X} {g : Met} {g₀ g₁ : Hy Met}
    {s : Hy Scale} {D : Hy (X → ℝ)}
    (h : Stat order U g g₀ g₁ s D) :
    Plus uf (@g₁) (fun i => device.statCorr (@g₀ i) (@g₁ i) (@s i) (@D i)) g U :=
  statistical.plus h

theorem Small.plus {U : Set X} {g : Met} {g₀ g₁ : Hy Met}
    {r : Hy ℝ} {δ : ℝ} (h : Small U g g₀ g₁ r δ) :
    Plus uf (@g₁) (fun _ => Corr.unit) g U :=
  API.ho h

end Use

/-! ## Using local estimates in other units

Positions in `box g z R` map to positions in `g` via
`x ↦ z + R • x`; momentum coordinate is kept unchanged.
There are exact relations for the correction, field, corrected
field, errors. Scaling formulas for derivatives can be obtained
by differentiating. No analytic hypotheses are needed since these
are just invertible affine reparametrizations.
-/

namespace Box

local notation "Q" => ℝ × Phase

structure Match (z : X) (R : ℝ) (c c' : Corr) : Prop where
  fwd (x : X) : c'.fwd x = c.fwd (z + R • x)
  bwd (x : X) : c'.bwd x = c.bwd (z + R • x)

variable (z : X) (R : ℝ) {c c' : Corr}

lemma match_corr (d : Device) (g₀ g₁ : Met)
    {D D' e e' : X → ℝ}
    (hD : ∀ x, R * D' x = D (z + R • x))
    (he : ∀ x, e' x = e (z + R • x)) :
    Match z R (d.corr g₀ g₁ D e)
      (d.corr (box g₀ z R) (box g₁ z R) D' e') :=
  ⟨fun x => (d.corr_box rfl rfl (hD x) (he x)).2,
   fun x => (d.corr_box rfl rfl (hD x) (he x)).1⟩

lemma match_unit : Match z R Corr.unit Corr.unit :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Position lift on time + phase (box → original). -/
def point (q : Q) : Q :=
  (z 0 + R * q.1, sp z + R • q.2.1, q.2.2)

lemma tx_point (q : Q) :
    tx (point z R q).1 (point z R q).2.1 = z + R • tx q.1 q.2.1 := by
  have h := (txCLE 3).map_add (z 0, sp z) (R • (q.1, q.2.1))
  rw [map_smul] at h
  exact h.trans (congrArg (· + R • tx q.1 q.2.1) (tx_sp z))

lemma point_atPhase (x : X) (p : P) :
    point z R (atPhase x p) = atPhase (z + R • x) p := rfl

/-- Scaling of a phase field value (original → box). -/
def scale : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ..).prod (R • ContinuousLinearMap.snd ..)

lemma scale_apply (v : Phase) : scale R v = (v.1, R • v.2) := rfl

lemma force_eq (g : Met) (x : X) (p : P) :
    force (box g z R) x p = R • force g (z + R • x) p := by
  unfold force
  rw [smul_neg]
  congr 1
  change sp (grad _ _) = sp (R • grad _ _)
  congr 1
  ext i
  let f y := ham (g y) p
  have h := fderiv_comp_smul (f := fun y => f (z + y)) (x := x) R
  rw [fderiv_comp_add_left] at h
  exact DFunLike.congr_fun h (Pi.single i 1)

lemma field_eq (g : Met) (q : Q) :
    field (box g z R) q = scale R (field g (point z R q)) := by
  simp only [field, scale_apply, force_eq, tx_point]
  rfl

section

open ContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma inter {f f' : E → F} (A : E ≃L[ℝ] E) (B : F ≃L[ℝ] F) (a : E) (b : F)
    (he : ∀ x, f (a + A x) = b + B (f' x)) (x v : E) :
    B (fderiv ℝ f' x v) = fderiv ℝ f (a + A x) (A v) := by
  have h := congrArg (fun g => fderiv ℝ g x) (funext he)
  rw [show (fun x => f (a + A x)) = (fun y => f (a + y)) ∘ A from rfl,
      fderiv_const_add, show (fun x => B (f' x)) = B ∘ f' from rfl,
      B.comp_fderiv, A.comp_right_fderiv, fderiv_comp_add_left] at h
  exact DFunLike.congr_fun h.symm v

variable {R}

private def mulEquiv (h : R ≠ 0) : E ≃L[ℝ] E :=
  Units.mk0 R h • ContinuousLinearEquiv.refl ℝ E

end

variable {z R}

private def lin (hR : R ≠ 0) : Phase ≃L[ℝ] Phase :=
  (mulEquiv hR).prodCongr (ContinuousLinearEquiv.refl ..)

private def qlin (hR : R ≠ 0) : Q ≃L[ℝ] Q :=
  (mulEquiv hR).prodCongr (lin hR)

private lemma affine (z : X) (hR : R ≠ 0) (q : Q) :
    atPhase z 0 + qlin hR q = point z R q :=
  Prod.ext rfl (Prod.ext rfl (zero_add _))

private lemma phase_affine (z : X) (hR : R ≠ 0) (e : Phase) :
    (sp z, 0) + lin hR e = (sp z + R • e.1, e.2) :=
  Prod.ext rfl (zero_add _)

private lemma lin_scale (hR : R ≠ 0) (v : Phase) :
    lin hR (scale R v) = R • v := rfl

private lemma dress_affine (hR : R ≠ 0) (hc : Match z R c c') (q : Q) :
    c.dress (point z R q).1 (point z R q).2 =
      (sp z, 0) + lin hR (c'.dress q.1 q.2) := by
  rw [phase_affine, Corr.dress, Corr.dress, tx_point, hc.fwd]
  rfl

private lemma undress (hc : Match z R c c') (q : Q) :
    point z R (q.1, c'.undress q.1 q.2) =
      ((point z R q).1, c.undress (point z R q).1 (point z R q).2) := by
  simp only [Corr.undress, Corr.dress, Corr.symm, tx_point, hc.bwd]
  rfl

lemma cField_eq (hR : R ≠ 0) (hc : Match z R c c') (g : Met) (q : Q) :
    cField (box g z R) c' q = scale R (cField g c (point z R q)) := by
  have h := inter (f := fun a => c.dress a.1 a.2) (f' := fun a => c'.dress a.1 a.2)
    (qlin hR) (lin hR) (atPhase z 0) (sp z, 0)
    (fun x => by rw [affine, dress_affine hR hc])
    (q.1, c'.undress q.1 q.2) (1, field (box g z R) (q.1, c'.undress q.1 q.2))
  have lift (a : Q) :
      qlin hR (1, field (box g z R) a) = R • ((1, field g (point z R a)) : Q) := by
    rw [field_eq]
    rfl
  rw [affine, lift, map_smul, undress hc] at h
  apply (lin hR).injective
  rw [lin_scale]
  exact h

lemma pcField_eq (hR : R ≠ 0) (hc : Match z R c c') (g : Met) (q : Q) :
    pcField (box g z R) c' q = scale R (pcField g c (point z R q)) := by
  apply (lin hR).injective
  have h (x : Phase) :
      normed ((sp z, 0) + lin hR x) = (sp z, 0) + lin hR (normed x) := by
    rw [phase_affine, phase_affine]
    rfl
  rw [lin_scale, pcField, inter _ _ _ _ h, phase_affine, cField_eq hR hc, lin_scale, map_smul]
  rfl

lemma fieldError_eq (hR : R ≠ 0) (hc : Match z R c c') (g₀ g₁ : Met) (q : Q) :
    fieldError (box g₀ z R) (box g₁ z R) c' q =
      scale R (fieldError g₀ g₁ c (point z R q)) := by
  simp only [fieldError, Pi.sub_apply, field_eq, cField_eq hR hc, map_sub]

lemma projError_eq (hR : R ≠ 0) (hc : Match z R c c') (g₀ g₁ : Met) (q : Q) :
    projError (box g₀ z R) (box g₁ z R) c' q =
      scale R (projError g₀ g₁ c (point z R q)) := by
  simp only [projError, Pi.sub_apply, pcField_eq hR hc, pcField_eq hR (match_unit z R), map_sub]

lemma Match.symm (hc : Match z R c c') (hR : R ≠ 0) :
    Match (-(R⁻¹ • z)) R⁻¹ c' c := by
  constructor
  · intro x
    rw [hc.fwd, smul_add, smul_neg, smul_inv_smul₀ hR, smul_inv_smul₀ hR,
      add_neg_cancel_left]
  · intro x
    rw [hc.bwd, smul_add, smul_neg, smul_inv_smul₀ hR, smul_inv_smul₀ hR,
      add_neg_cancel_left]

lemma Match.regular (hc : Match z R c c') {x : X} {k : ℕ∞ω}
    (hr : c.Regular k (z + R • x)) : c'.Regular k x := by
  let f (y : X) := z + R • y
  have h : ContDiff ℝ k f := by unfold f; fun_prop
  filter_upwards [((h.continuous.tendsto x).eventually hr)] with y hy
  constructor
  · constructor
    · rw [hc.bwd, hc.fwd]; exact hy.1.left
    · rw [hc.bwd, hc.fwd]; exact hy.1.right
    · intro r hr
      rw [hc.fwd]
      exact hy.1.smul hr
  · intro p hp
    have hd : ContDiffAt ℝ k (fun a => (f a.1, a.2)) (y, p) :=
      (h.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    simp only [hc.fwd, hc.bwd]
    have h₁ := (hy.2 p hp).1.comp (y, p) hd
    have h₂ := (hy.2 p hp).2.comp (y, p) hd
    exact ⟨h₁, h₂⟩

lemma Match.regular_iff (hc : Match z R c c') (hR : R ≠ 0) {x : X} {k : ℕ∞ω} :
    c'.Regular k x ↔ c.Regular k (z + R • x) := by
  refine ⟨fun h => (hc.symm hR).regular ?_, hc.regular⟩
  rwa [smul_add, inv_smul_smul₀ hR, neg_add_cancel_left]

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
