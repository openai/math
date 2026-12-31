module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.SitesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Pairs
public import OAI.MathematicalPhysics.NewtonianGravity.StickDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Packing
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Scene
public import OAI.MathematicalPhysics.NewtonianGravity.PassDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open ContinuousLinearMap

namespace Dim

variable (D : Dim)

/-- Sticking data in flight units. -/
abbrev Stick := Y D.Ext D.d

/-- Base space: sticking and spinor. Spinor in encounter units, not triple
units; it gives a frame and the magnitude of the triple angular momentum. -/
abbrev Base := D.Stick × Spinor D.d

/-- Section coordinates. The last `d` pairs have different interpretations.
In particular we call them *standard* when in encounter action units (x),
and *virtual* (z) for dimensionless rescaled coordinates in the processor. -/
abbrev Box := D.Base × D.Z

/-- Physical states in encounter units (ambient phase space). -/
abbrev State := Phase D.Body D.d

/-- Mass ratios of the first two bodies in the triple and of each exterior
body, all relative to total mass of the triple. -/
abbrev Weights := (ℝ × ℝ) × (D.Ext → ℝ)

/-- Field parameters λ, U, δ. -/
abbrev Field := ℝ × (V D.d →L[ℝ] V D.d) × ℝ

/-- Parameters: field, weights, energy. -/
abbrev Inputs := D.Field × D.Weights × ℝ

abbrev Args := D.Inputs × D.Box

/-- Continuous inputs for the action unit at one scale and setting. -/
abbrev ActPt := (D.Weights × ℝ) × D.Base

/-- With physical coupling parameters omitted (at fixed scale,
they are not unknowns). The last block is dimensionless, invariant. -/
abbrev Coords (P : Type) := (D.Weights × ℝ) × D.Base × P

abbrev WArgs := D.Coords D.Z

abbrev baseData {D : Dim} {P : Type} (x : D.Coords P) : D.ActPt := (x.1, x.2.1)

def phys (lam : ℝ) (w : D.Weights) (e : ℝ) : D.Inputs :=
  ((lam, lam • 1, lam), w, e)

namespace Inputs
variable {D} (θ : D.Inputs)
abbrev lam : ℝ := θ.1.1
abbrev U : V D.d →L[ℝ] V D.d := θ.1.2.1
abbrev delta : ℝ := θ.1.2.2
abbrev w : D.Weights := θ.2.1
abbrev e : ℝ := θ.2.2
end Inputs

/-- Standard symplectic form on the base; parameter λ = 1/L. -/
def baseForm (lam : ℝ) : Symp.Bil D.Base :=
  Symp.prodForm (lam⁻¹ • Y.omega _ _) (Symp.canon _)

/-- Section symplectic form with pairs in standard coordinates. -/
def boxForm (lam : ℝ) : Symp.Bil D.Box :=
  Symp.prodForm (D.baseForm lam) (pairsForm D.d)

/-- Total angular momentum on the base. -/
def J (lam : ℝ) (b : D.Base) : Biv D.d :=
  lam⁻¹ • Y.angular b.1 + b.2.J

/-- Lifted yaw rotation (meridian change). -/
def yaw (θ : ℝ) : D.Base →L[ℝ] D.Base :=
  prodMap 1 (Spinor.yaw θ)

def deckBase : D.Base →L[ℝ] D.Base :=
  prodMap 1 (-1)

def deckBox : D.Box →L[ℝ] D.Box :=
  prodMap D.deckBase 1

/-- Scaling and independent internal/external rotations. For the physical
problem, use the diagonal subgroup (including the spinor deck transformation).
Scale via the positive spinor scale factor, the fourth root of length factor. -/
structure Symmetry where
  factor : ℝ
  pos : 0 < factor
  extR : V D.d →L[ℝ] V D.d
  rot : IsRot extR
  intF : Spinor D.d
  unit : Spinor.dot intF intF = 1

namespace Symmetry

variable {D} (g : D.Symmetry)

def action : ℝ := g.factor ^ 2
def length : ℝ := g.action ^ 2
def speed : ℝ := g.action⁻¹
def energy : ℝ := g.length⁻¹
def time : ℝ := g.action ^ 3
def intR : V D.d →L[ℝ] V D.d := g.intF.frame

/-- Diagonal rotations preserve physical coupling. -/
def Diag : Prop := g.extR = g.intR

def mat : (V D.d →L[ℝ] V D.d) →L[ℝ] V D.d →L[ℝ] V D.d :=
  (compL ℝ _ _ _ g.extR).comp ((compL ℝ _ _ _).flip (adjoint g.intR))

def fieldMap : D.Field →L[ℝ] D.Field :=
  prodMap 1 (prodMap g.mat 1)

def inputs : D.Inputs →L[ℝ] D.Inputs :=
  prodMap g.fieldMap (prodMap 1 (g.energy • 1))

def spinor : Spinor D.d →L[ℝ] Spinor D.d :=
  g.factor • Spinor.mul g.intF

def stick : D.Stick →L[ℝ] D.Stick :=
  (Y.scale g.length g.speed).comp (Y.act g.extR)

def base : D.Base →L[ℝ] D.Base :=
  prodMap g.stick g.spinor

def z : D.Z →L[ℝ] D.Z :=
  g.factor • 1

/-- For standard pairs. -/
def box : D.Box →L[ℝ] D.Box :=
  prodMap g.base g.z

/-- For virtual pairs or other dimensionless coordinates. -/
def vbox : D.Box →L[ℝ] D.Box :=
  prodMap g.base 1

def coords {P : Type} (x : D.Coords P) : D.Coords P :=
  ((x.1.1, g.energy * x.1.2), g.base x.2.1, x.2.2)

def args : D.Args →L[ℝ] D.Args :=
  prodMap g.inputs g.box

def vargs : D.Args →L[ℝ] D.Args :=
  prodMap g.inputs g.vbox

/-- Action on physical states, for diagonal symmetries. -/
def state : D.State →L[ℝ] D.State :=
  (similarity g.action).comp (rotatePhase g.extR)

end Symmetry

end Dim

namespace Harmonic

variable {d : ℕ}

/-- In standard axes: one complex multiplier horizontally, one real multiplier vertically. -/
def axial (d : ℕ) : ℂ × ℝ →L[ℝ] V d →L[ℝ] V d :=
  let v := snd ℝ ℂ ℝ
  let z := fst ℝ ℂ ℝ
  let m := (mul ℝ ℂ).comp (z - Complex.ofRealCLM.comp v)
  v.smulRight 1 + (compL ℝ _ _ _ (plane d)).comp (((compL ℝ _ _ _).flip plus).comp m)

/-- Same, but relative to the frame axes. -/
def horiz (w : Spinor d) (z : ℂ) (v : ℝ) : V d →L[ℝ] V d :=
  w.frame.comp ((axial d (z, v)).comp w.frame.adjoint)

end Harmonic

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

abbrev Alpha := Two.Final.Param

namespace Dim

abbrev Idx (D : Dim) := StickIdx D.Body D.Ext

variable {D : Dim}

namespace Weights

/-- Mass ratios of the isolated triple. -/
def mu (w : D.Weights) : Triple.M := Two.Final.Param.mass (0, w.1)

structure Pos (w : D.Weights) : Prop where
  mu : w.mu.Pos
  beta : ∀ i, 0 < w.2 i

/-- Triple mass. -/
def M (w : D.Weights) : ℝ := (1 + ∑ i, w.2 i)⁻¹

def mass (w : D.Weights) (I : D.Idx) : Mass D.Body :=
  fun i => w.M * I.bodies w.mu w.2 i

/-- Masses on the sticking sites. -/
def site (w : D.Weights) (I : D.Idx) : Mass (Option D.Ext) :=
  I.site (w.mass I)

/-- Weight parameters from a vector of masses. Inverse of `mass` if total mass one. -/
def ofMass (I : D.Idx) (m : Mass D.Body) : D.Weights :=
  ((m (I.body 0) / I.M m, m (I.body 1) / I.M m),
    fun i => m (I.ext i) / I.M m)

end Weights

/-- Normalized data in §CF.1. -/
abbrev CF (D : Dim) := Alpha × Prony.Scene D.p D.d

namespace Inputs

variable (θ : D.Inputs) (I : D.Idx) (y : D.Stick)

/-- Binding energy of the isolated triple, in encounter units. -/
def B : ℝ := I.Ho (θ.w.mass I) θ.lam y - θ.e

/-- Speed unit. -/
def c : ℝ := √(2 * θ.B I y / θ.w.M)

/-- Action unit. -/
def sc : ℝ := θ.w.M ^ 2 / θ.c I y

/-- Length unit. -/
def len : ℝ := θ.w.M / θ.c I y ^ 2

/-- Time unit. -/
def time : ℝ := θ.w.M / θ.c I y ^ 3

def units : Triple.Scale := (θ.w.M, θ.c I y)

variable (b : D.Base)

/-- Normalized spin. -/
def j : ℝ := b.2.I / θ.sc I b.1

/-- Spin and two mass parameters in the isolated problem. -/
def α : Alpha := (θ.j I b, θ.w.1)

/-- Regular domain for using the normalized units. -/
structure Good (θ : D.Inputs) (I : D.Idx) (b : D.Base) : Prop where
  pos : θ.w.Pos
  dom : b.1 ∈ Y.dom _ _
  spin : b.2 ≠ 0
  B_pos : 0 < θ.B I b.1

/-- Normalized data of a sticking configuration, in triple-frame coordinates. -/
def cf : D.CF :=
  (θ.α I b, θ.w.2,
    fun i => (θ.len I b.1)⁻¹ • b.2.frame.adjoint (Y.relPos I.visit b.1 i),
    fun i => (θ.c I b.1)⁻¹ • b.2.frame.adjoint (Y.relVel (θ.w.site I) I.visit b.1 i))

end Inputs

open Two Two.Final in
def Args.loc (a : D.Args) (I : D.Idx) : Loc D.d :=
  (a.1.α I a.2.1, pairsPC _ a.2.2)

abbrev Env (D : Dim) := Set (D.Inputs × D.Base)

/-- Good locus. -/
def region (I : D.Idx) : D.Env := {p | p.1.Good I p.2}

/-- A compact environment. Quantification over arbitrary such environments
lets us shrink, enlarge, etc. as needed, as long as we stay in the good locus. -/
structure Bounded (I : D.Idx) (K : D.Env) : Prop where
  compact : IsCompact K
  good : ∀ p ∈ K, p.1.Good I p.2

abbrev Order (D : Dim) := Prony.Labels D.p

namespace CF

variable (p : D.CF)

abbrev j := p.1.1
abbrev scene := p.2
abbrev X : Config D.Ext D.d := p.scene.X
abbrev T : Config D.Ext D.d := p.scene.T
abbrev w : D.Weights := (p.1.2, p.2.1)

structure Good (p : D.CF) : Prop extends Prony.Scene.Mem p.scene where
  valid : p.1.Valid

/-- Similar, but allowing arbitrary triple parameter (e.g. an offset). -/
abbrev Mem : Prop := p.scene.Mem

abbrev Geometry (C r : ℝ) (o : D.Order) : Prop := p.scene.Geometry C r o

lemma Good.pos {p : D.CF} (h : p.Good) : p.w.Pos := ⟨h.valid.2, h.beta⟩

lemma Good.j_pos {p : D.CF} (h : p.Good) : 0 < p.j := h.valid.1

/-- Spinor of a representative with `c = 1` and frame identity. -/
def refSpinor : Spinor D.d :=
  (2 * √p.j * p.w.M) • Spinor.one D.d

/-! Reconstruction from the normalized data, given the spinor and field parameters. -/

variable (I : D.Idx) (ξ : D.Field) (s : Spinor D.d)

def c : ℝ := p.j * p.w.M ^ 2 / s.I

def len : ℝ := p.w.M / p.c s ^ 2

def base : D.Base :=
  (Y.ofRel (p.w.site I) I.visit
    (fun i => p.len s • s.frame (p.X i), fun i => p.c s • s.frame (p.T i)),
   s)

def inputs : D.Inputs :=
  (ξ, p.w, I.Ho (p.w.mass I) ξ.1 (p.base I s).1 - p.w.M * p.c s ^ 2 / 2)

end CF

end Dim

/-- Initial fixed data for an installation. -/
structure Setup (D : Dim) where
  idx : D.Idx
  w : D.Weights
  pos : w.Pos
  ordered : Monotone w.mu
  sidePow : Axis D.d → ℤ

abbrev Setup.m {D : Dim} (s : Setup D) : Mass D.Body :=
  s.w.mass s.idx

end OAI.MathematicalPhysics.NewtonianGravity.Three

end

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

open Set

variable (D : Dim) (i : StickIdx D.Body D.Ext) (m : Mass D.Body) (lam : ℝ)

/-- Positions of the triple relative to its own center of mass. -/
noncomputable def internalPos (x : D.State) : Config (Fin 3) D.d :=
  (i.triple m).central (i.sub x.1)

noncomputable def sticking (x : D.State) : D.Stick :=
  (i.read .A m lam x).2

/-- Triple angular momentum (split B, encounter units). -/
noncomputable def internalJ (x : D.State) : Biv D.d :=
  Triple.J (i.read .B m lam x).1

abbrev Slow := D.Stick × Biv D.d

/-- Sticking data and triple angular momentum, actual and abstract. -/
noncomputable def slowActual (x : D.State) : D.Slow :=
  (D.sticking i m lam x, D.internalJ i m lam x)

noncomputable def slowData (b : D.Base) : D.Slow := (b.1, b.2.J)

/-- Recover normalized parameter from slow data. -/
noncomputable def recover (p : D.Inputs × D.Slow) : Alpha :=
  (‖p.2.2‖ / p.1.sc i p.2.1, p.1.w.1)

/-- Like `SinglePass`, without an orientation requirement. -/
structure PaidPass (cost : ℝ) (x y : D.State) (t : ℝ) : Prop where
  pos : m.Pos
  lam_pos : 0 < lam
  duration : |t| ≤ cost
  pass : m.Pass t x y
  bounds {s : ℝ} {z : D.State} : s ∈ uIcc 0 t → m.Pass s x z →
    ‖D.internalPos i m z‖ ≤ cost ∧
    dist (D.sticking i m lam z) (D.sticking i m lam x) ≤ lam * cost ∧
    dist (D.sticking i m lam z) (D.sticking i m lam y) ≤ lam * cost

/-- A single regularized passage of bounded cost. -/
structure SinglePass (cost : ℝ) (fwd : Bool) (x y : D.State) (t : ℝ) : Prop
    extends PaidPass D i m lam cost x y t where
  sign : if fwd then 0 < t else t < 0

/-- Physical passage between two ordinary states, as described above. -/
def Pass (cost : ℝ) (fwd : Bool) (x y : D.State) : Prop :=
  ∃ t, D.SinglePass i m lam cost fwd x y t

/-- Composition rule. See `PassComposition` for this and reversibility. -/
def Pass.Composable : Prop :=
  ∀ {D : Dim} {i m lam a b fwd x y z},
    D.Pass i m lam a fwd x y → D.Pass i m lam b fwd y z → D.Pass i m lam (a + b) fwd x z

variable {D i m lam} {a b : ℝ} {x y : D.State} {t : ℝ} {fwd : Bool}

namespace PaidPass

theorem nonneg (h : D.PaidPass i m lam a x y t) : 0 ≤ a :=
  (abs_nonneg _).trans h.duration

theorem stick (h : D.PaidPass i m lam a x y t) :
    dist (D.sticking i m lam y) (D.sticking i m lam x) ≤ lam * a :=
  (h.bounds right_mem_uIcc h.pass).2.1

theorem mono (h : D.PaidPass i m lam a x y t) (hab : a ≤ b) :
    D.PaidPass i m lam b x y t := by
  refine ⟨h.pos, h.lam_pos, h.duration.trans hab, h.pass, ?_⟩
  intro s z hs hp
  obtain ⟨h₁, h₂, h₃⟩ := h.bounds hs hp
  have hab' := mul_le_mul_of_nonneg_left hab h.lam_pos.le
  exact ⟨h₁.trans hab, h₂.trans hab', h₃.trans hab'⟩

end PaidPass

theorem SinglePass.mono (h : D.SinglePass i m lam a fwd x y t) (hab : a ≤ b) :
    D.SinglePass i m lam b fwd x y t :=
  ⟨h.toPaidPass.mono hab, h.sign⟩

theorem Pass.mono (h : D.Pass i m lam a fwd x y) (hab : a ≤ b) :
    D.Pass i m lam b fwd x y := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.mono hab⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

/-!
## Weight parameters and units

Elementary API for the parameters of the encounter.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

namespace Dim

variable {D : Dim}

namespace Weights

variable (w : D.Weights) (I : D.Idx) (m : Mass D.Body)

lemma mu_zero : w.mu 0 = w.1.1 := rfl
lemma mu_one : w.mu 1 = w.1.2 := rfl
lemma mu_two : w.mu 2 = 1 - w.1.1 - w.1.2 := rfl

lemma total_mu : w.mu.total = 1 := Two.Final.Param.mass_total (0, w.1)

lemma mass_body (a : Fin 3) : w.mass I (I.body a) = w.M * w.mu a := by
  dsimp only [mass, StickIdx.body, StickIdx.bodies]
  rw [Equiv.symm_apply_apply]
  rfl

lemma mass_ext (i : D.Ext) : w.mass I (I.ext i) = w.M * w.2 i := by
  dsimp only [mass, StickIdx.ext, StickIdx.bodies]
  rw [Equiv.symm_apply_apply]
  rfl

lemma triple_mass : I.triple (w.mass I) = w.M • w.mu := funext (w.mass_body I)

lemma M_mass : I.M (w.mass I) = w.M := by
  change ∑ a, w.mass I (I.body a) = _
  simp_rw [mass_body]
  rw [← Finset.mul_sum]
  change w.M * w.mu.total = _
  rw [total_mu, mul_one]

private lemma sum_split : m.total = I.M m + ∑ i, m (I.ext i) := by
  refine (I.lab.sum_comp m).symm.trans ?_
  exact Fintype.sum_sum_type _

lemma site_merged : w.site I (I.station none) = w.M := by
  dsimp only [site, StickIdx.site, StickIdx.stations]
  rw [Equiv.symm_apply_apply]
  exact w.M_mass I

lemma site_ext (i : D.Ext) : w.site I (I.station (some i)) = w.M * w.2 i := by
  dsimp only [site, StickIdx.site, StickIdx.stations]
  rw [Equiv.symm_apply_apply]
  exact w.mass_ext I i

lemma site_visit : w.site I I.visit = w.M := by
  have hv : I.station none = I.visit := by simp only [StickIdx.station, Y.swap, Equiv.swap_apply_right]
  rw [← hv, site_merged]

variable {w}

namespace Pos

lemma den_pos (h : w.Pos) : 0 < 1 + ∑ i, w.2 i :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (h.beta i).le)

lemma M_pos (h : w.Pos) : 0 < w.M := inv_pos.mpr h.den_pos

lemma mass_pos (h : w.Pos) : (w.mass I).Pos := by
  intro i
  obtain ⟨a | j, rfl⟩ := I.lab.surjective i
  · rw [show I.lab (.inl a) = I.body a from rfl, mass_body]
    exact mul_pos h.M_pos (h.mu a)
  · rw [show I.lab (.inr j) = I.ext j from rfl, mass_ext]
    exact mul_pos h.M_pos (h.beta j)

lemma site_pos (h : w.Pos) : (w.site I).Pos := by
  intro i
  obtain ⟨_ | j, rfl⟩ := I.station.surjective i
  · rw [site_merged]
    exact h.M_pos
  · rw [site_ext]
    exact mul_pos h.M_pos (h.beta j)

lemma unitMass_mass (h : w.Pos) : I.unitMass (w.mass I) = w.mu := by
  rw [StickIdx.unitMass, M_mass, triple_mass, inv_smul_smul₀ h.M_pos.ne']

lemma total_mass (h : w.Pos) : (w.mass I).total = 1 := by
  rw [sum_split I, M_mass]
  simp_rw [mass_ext]
  rw [← Finset.mul_sum, ← mul_one_add]
  exact inv_mul_cancel₀ h.den_pos.ne'

lemma ofMass_mass (h : w.Pos) : ofMass I (w.mass I) = w := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
  · change w.mass I (I.body 0) / _ = _
    rw [mass_body, M_mass, mul_div_cancel_left₀ _ h.M_pos.ne', mu_zero]
  · change w.mass I (I.body 1) / _ = _
    rw [mass_body, M_mass, mul_div_cancel_left₀ _ h.M_pos.ne', mu_one]
  · change w.mass I (I.ext i) / _ = _
    rw [mass_ext, M_mass, mul_div_cancel_left₀ _ h.M_pos.ne']

end Pos

private lemma M_pos_of_pos (hm : m.Pos) : 0 < I.M m :=
  Finset.sum_pos (fun a _ => hm (I.body a)) Finset.univ_nonempty

lemma mu_ofMass (hm : m.Pos) (a : Fin 3) : (ofMass I m).mu a = m (I.body a) / I.M m := by
  let v : Triple.M := fun i => m (I.body i) / I.M m
  have hv : v.total = 1 := by
    change ∑ i, m (I.body i) / I.M m = 1
    rw [← Finset.sum_div]
    exact div_self (M_pos_of_pos I m hm).ne'
  exact congrFun (Two.Final.Param.mass_ofMass 0 hv) a

lemma pos_ofMass (hm : m.Pos) : (ofMass I m).Pos where
  mu a := (mu_ofMass I m hm a).symm ▸ div_pos (hm (I.body a)) (M_pos_of_pos I m hm)
  beta i := div_pos (hm (I.ext i)) (M_pos_of_pos I m hm)

lemma M_ofMass (hm : m.Pos) (h1 : m.total = 1) : (ofMass I m).M = I.M m := by
  have h : (1 + ∑ i, m (I.ext i) / I.M m) = (I.M m)⁻¹ := by
    rw [← Finset.sum_div, ← div_self (M_pos_of_pos I m hm).ne', ← add_div,
      ← sum_split I, h1, one_div]
  exact (congrArg Inv.inv h).trans (inv_inv _)

lemma mass_ofMass (hm : m.Pos) (h1 : m.total = 1) : (ofMass I m).mass I = m := by
  funext i
  obtain ⟨a | j, rfl⟩ := I.lab.surjective i
  · change (ofMass I m).mass I (I.body a) = m (I.body a)
    rw [mass_body, M_ofMass I m hm h1, mu_ofMass I m hm]
    exact mul_div_cancel₀ _ (M_pos_of_pos I m hm).ne'
  · change (ofMass I m).mass I (I.ext j) = m (I.ext j)
    rw [mass_ext, M_ofMass I m hm h1]
    exact mul_div_cancel₀ _ (M_pos_of_pos I m hm).ne'

end Weights

namespace Inputs.Good

variable {θ : D.Inputs} {I : D.Idx} {b : D.Base} (h : θ.Good I b)
include h

lemma M_pos : 0 < θ.w.M := h.pos.M_pos

lemma c_pos : 0 < θ.c I b.1 :=
  Real.sqrt_pos_of_pos (div_pos (mul_pos zero_lt_two h.B_pos) h.M_pos)

lemma sc_pos : 0 < θ.sc I b.1 :=
  div_pos (pow_pos h.M_pos _) h.c_pos

lemma len_pos : 0 < θ.len I b.1 :=
  div_pos h.M_pos (pow_pos h.c_pos _)

lemma time_pos : 0 < θ.time I b.1 :=
  div_pos h.M_pos (pow_pos h.c_pos _)

lemma c_sq : θ.c I b.1 ^ 2 = 2 * θ.B I b.1 / θ.w.M :=
  Real.sq_sqrt (div_pos (mul_pos zero_lt_two h.B_pos) h.M_pos).le

lemma M_mul_c_sq : θ.w.M * θ.c I b.1 ^ 2 = 2 * θ.B I b.1 := by
  rw [h.c_sq, mul_div_cancel₀ _ h.M_pos.ne']

lemma j_mul_sc : θ.j I b * θ.sc I b.1 = b.2.I :=
  div_mul_cancel₀ _ h.sc_pos.ne'

lemma units_pos : (θ.units I b.1).Pos := ⟨h.M_pos, h.c_pos⟩

end Inputs.Good

lemma Inputs.units_eq (θ : D.Inputs) (I : D.Idx) (y : D.Stick) :
    θ.units I y = I.units (θ.w.mass I) (θ.c I y) :=
  Prod.ext (θ.w.M_mass I).symm rfl

end Dim

namespace Setup

variable {D : Dim} (s : Setup D)

lemma m_pos : s.m.Pos := s.pos.mass_pos _

lemma m_total : s.m.total = 1 := s.pos.total_mass _

lemma triple_monotone : Monotone (s.idx.triple s.m) := by
  intro i j hij
  rw [show s.idx.triple s.m = _ from s.w.triple_mass _]
  exact mul_le_mul_of_nonneg_left (s.ordered hij) s.pos.M_pos.le

end Setup

end OAI.MathematicalPhysics.NewtonianGravity.Three
