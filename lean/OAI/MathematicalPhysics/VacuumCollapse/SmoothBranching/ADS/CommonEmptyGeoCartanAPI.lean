module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Reflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIExterior

/-!
# Geometry of the cylinder Cartan background

The standard tractor trivialization is especially simple and globally periodic:
identify a tractor with a vector in the ambient model via `ESU.embed`. Then

* Cartan covariant exterior derivative ↔ ordinary exterior derivative
* infinity tractor ↔ constant last spatial coordinate vector
* canonical tractor ↔ the position vector on the cone
* both reflection operations ↔ fixed reflections in ambient space

Via conjugacy, this also trivializes the adjoint bundle (and respects the
subbundle stabilizing the infinity tractor).

Interfaces:

* `GeoCart` parallel maps `ESU.par`, `ESU.parT`
* `GeoExterior` exterior derivative properties and reflection covariance

Connection and form conventions are;
see also ADS `xlocal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter CEFE Reflection Action
open scoped Topology Matrix Real ContDiff FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise

namespace ESU

def basePt : ESU := (0, 1)

/-- Last null vector. -/
def canonical : Tcr := (0, 0, 1)

/-- Ambient model of signature (−−++++). -/
abbrev Ambient := V 2 × V 4

def ambientDot (V W : Ambient) := -(V.1 ⬝ᵥ W.1) + V.2 ⬝ᵥ W.2

def dial (t : ℝ) : V 2 := arr2 (Real.cos t) (Real.sin t)
def dial' (t : ℝ) : V 2 := arr2 (-Real.sin t) (Real.cos t)

/-- Null vector presenting a point in the projective model. -/
def position (p : ESU) : Ambient := (dial p.1, p.2.1)

def embed (p : ESU) (I : Tcr) : Ambient :=
  ((I.s - I.Ω / 2) • dial p.1 + (I.n 0) • dial' p.1,
   (I.s + I.Ω / 2) • p.2.1 + S3.basisAt p.2 (ADS.space I.n))

/-- Frame Jacobian for maps from four flat coordinates. -/
def frameJac (f : V 4 → ESU) (x : V 4) : Mat 4 4 :=
  coframe (f x) * jac (flat 4) ESU f x

/-- Projection onto the wall tangent space (at wall points). -/
def tanProj (p : ESU) : Mat 4 4 :=
  ((1 : ℝ) / 2) • (1 + rot4 p.2)

/-- Frame correction in `connGrad`. -/
def gammaTerm {E : Type} [AddCommGroup E] [Module ℝ E] (a : Frm E) : Frm (Frm E) :=
  fun i j => sum4 fun l => gamma i j l • a l

end ESU

open ESU

set_option genSizeOf false in
set_option genInjectivity false in
class GeoCart where
  /-- Parallel map to a fixed copy of the tractor fiber (at the basepoint). -/
  parT : ESU → Tcr ≃ₗ[ℝ] Tcr
  /-- Parallel map for adjoint tractors. -/
  par : ESU → TAlg ≃ₗ[ℝ] TAlg
  /-- Reflection in parallel representation. -/
  parRef : Reflection → TAlg ≃ₗ[ℝ] TAlg

  embed_linear (p) : IsLinearMap ℝ (embed p)
  embed_bijective (p) : Function.Bijective (embed p)
  embed_dot (p I J) : ambientDot (embed p I) (embed p J) = I.dot J
  embed_canonical (p) : embed p canonical = position p
  embed_I₀ (p) : embed p (I₀ p) = (0, oneQ)
  embed_parT (p I) : embed basePt (parT p I) = embed p I

  par_act (p a I) : (par p a).act (parT p I) = parT p (a.act I)
  parT_dot (p I J) : (parT p I).dot (parT p J) = I.dot J
  par_br (p a b) : (par p a).br (par p b) = par p (a.br b)
  parT_I₀ (p) : parT p (I₀ p) = I₀ basePt
  par_act_I₀ (p a) : (par p a).act (I₀ basePt) = parT p (a.act (I₀ p))

  parT_basePt (I) : parT basePt I = I
  par_basePt (a) : par basePt a = a
  parT_per (p) : parT (shift (2 * π) p) = parT p
  par_per (p) : par (shift (2 * π) p) = par p
  parT_shift (t p I) : parT (shift t p) I = parT (t,1) (parT p I)
  par_shift (t p a) : par (shift t p) a = par (t,1) (par p a)

  cm_parT (I) : Cm ESU ∞ (fun p => parT p I)
  cm_parT_symm (I) : Cm ESU ∞ (fun p => (parT p).symm I)
  cm_par (a) : Cm ESU ∞ (fun p => par p a)
  cm_par_symm (a) : Cm ESU ∞ (fun p => (par p).symm a)

  Ed_parT {I : ESU → Tcr} {p} (h : CmAt ESU 1 I p) (i) :
    Ed (fun q => parT q (I q)) p i = parT p (Ed I p i + (A₀ i).act (I p))
  Ed_par {a : ESU → TAlg} {p} (h : CmAt ESU 1 a p) (i) :
    Ed (fun q => par q (a q)) p i = par p (connDiff₀ a p i)
  Ed₁_par {a : ESU → Frm TAlg} {p} (h : CmAt ESU 1 a p) :
    Ed₁ (fun q i => par q (a q i)) p = map₂ (par p) (connDiff a p)
  Ed₂_par {a : ESU → Two TAlg} {p} (h : CmAt ESU 1 a p) (i) :
    Ed₂ (fun q => map₂ (par q) (a q)) p i = par p (connDiff₂ a p i)
  par_turnAlg (r : Reflection) (p : ESU) (a) :
    par p (turnAlg p.2 a) = parRef r (par (r.map p) a)
  parRef_wall {a : TAlg} (ha : a.act (I₀ basePt) = 0) : parRef .wall a = a

  act_injective : Function.Injective TAlg.act
  act_skew (a : TAlg) (I J) : (a.act I).dot J + I.dot (a.act J) = 0
  exists_act {f : Tcr → Tcr} (hf : IsLinearMap ℝ f)
      (h : ∀ I J : Tcr, (f I).dot J + I.dot (f J) = 0) :
    ∃ a : TAlg, a.act = f

namespace ESU
export GeoCart
  (parT par parRef embed_linear embed_bijective embed_dot embed_canonical embed_I₀ embed_parT
   par_act parT_dot par_br parT_I₀ par_act_I₀ parT_basePt par_basePt parT_per par_per
   parT_shift par_shift cm_parT cm_parT_symm cm_par cm_par_symm
   Ed_parT Ed_par Ed₁_par Ed₂_par par_turnAlg parRef_wall)
end ESU

/-! ## Exterior calculus

Regularity here is local and (except for smoothness propagation results) at
most `C²`. We work with finite-dimensional normed vector spaces.
-/

local macro "∀ᴱ " E:ident ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ {$E : Type} [NormedAddCommGroup $E] [NormedSpace ℝ $E]
      [FiniteDimensional ℝ $E] $bs:bracketedBinder*, $t)

set_option genSizeOf false in
set_option genInjectivity false in
class GeoExterior : Prop where
  /- Exterior calculus in canonical frame. -/
  Ed_congr : ∀ᴱ E {f g : ESU → E} {p}, f =ᶠ[𝓝 p] g → Ed f p = Ed g p
  Ed₁_congr : ∀ᴱ E {f g : ESU → Frm E} {p}, f =ᶠ[𝓝 p] g → Ed₁ f p = Ed₁ g p
  Ed₂_congr : ∀ᴱ E {f g : ESU → Two E} {p}, f =ᶠ[𝓝 p] g → Ed₂ f p = Ed₂ g p
  Ed₃_congr : ∀ᴱ E {f g : ESU → Tri E} {p}, f =ᶠ[𝓝 p] g → Ed₃ f p = Ed₃ g p

  cmAt_Ed : ∀ᴱ E {f : ESU → E} {p : ESU} {k}, k ≤ ∞ →
    CmAt ESU (k + 1) f p → CmAt ESU k (Ed f) p
  cmAt_Ed₁ : ∀ᴱ E {f : ESU → Frm E} {p : ESU} {k}, k ≤ ∞ →
    CmAt ESU (k + 1) f p → CmAt ESU k (Ed₁ f) p
  cmAt_Ed₂ : ∀ᴱ E {f : ESU → Two E} {p : ESU} {k}, k ≤ ∞ →
    CmAt ESU (k + 1) f p → CmAt ESU k (Ed₂ f) p
  cmAt_Ed₃ : ∀ᴱ E {f : ESU → Tri E} {p : ESU} {k}, k ≤ ∞ →
    CmAt ESU (k + 1) f p → CmAt ESU k (Ed₃ f) p

  Ed_add : ∀ᴱ E {f g : ESU → E} {p}, CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed (f + g) p = Ed f p + Ed g p
  Ed₁_add : ∀ᴱ E {f g : ESU → Frm E} {p}, CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₁ (f + g) p = Ed₁ f p + Ed₁ g p
  Ed₂_add : ∀ᴱ E {f g : ESU → Two E} {p}, CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₂ (f + g) p = Ed₂ f p + Ed₂ g p
  Ed₃_add : ∀ᴱ E {f g : ESU → Tri E} {p}, CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₃ (f + g) p = Ed₃ f p + Ed₃ g p

  Ed_linear : ∀ᴱ E, ∀ᴱ F {b : E → F} {f : ESU → E} {p},
    IsLinearMap ℝ b → CmAt ESU 1 f p →
    Ed (fun x => b (f x)) p = fun i => b (Ed f p i)
  Ed₁_linear : ∀ᴱ E, ∀ᴱ F {b : E → F} {f : ESU → Frm E} {p},
    IsLinearMap ℝ b → CmAt ESU 1 f p →
    Ed₁ (fun x => fun i => b (f x i)) p = map₂ b (Ed₁ f p)
  Ed₂_linear : ∀ᴱ E, ∀ᴱ F {b : E → F} {f : ESU → Two E} {p},
    IsLinearMap ℝ b → CmAt ESU 1 f p →
    Ed₂ (fun x => map₂ b (f x)) p = fun i => b (Ed₂ f p i)
  Ed₃_linear : ∀ᴱ E, ∀ᴱ F {b : E → F} {f : ESU → Tri E} {p},
    IsLinearMap ℝ b → CmAt ESU 1 f p →
    Ed₃ (fun x => fun i => b (f x i)) p = b (Ed₃ f p)

  Ed_bilinear : ∀ᴱ E, ∀ᴱ F, ∀ᴱ G {b : E → F → G} {f : ESU → E} {g : ESU → F} {p},
    IsBilinearMap ℝ b → CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed (fun x => b (f x) (g x)) p = fun i => b (Ed f p i) (g p) + b (f p) (Ed g p i)
  Ed₁_bilinear : ∀ᴱ E, ∀ᴱ F, ∀ᴱ G {b : E → F → G} {f : ESU → E} {g : ESU → Frm F} {p},
    IsBilinearMap ℝ b → CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₁ (fun x i => b (f x) (g x i)) p = w11 b (Ed f p) (g p) + map₂ (b (f p)) (Ed₁ g p)
  Ed₂_bilinear : ∀ᴱ E, ∀ᴱ F, ∀ᴱ G {b : E → F → G} {f : ESU → E} {g : ESU → Two F} {p},
    IsBilinearMap ℝ b → CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₂ (fun x => map₂ (b (f x)) (g x)) p =
      w12 b (Ed f p) (g p) + fun i => b (f p) (Ed₂ g p i)
  Ed₃_bilinear : ∀ᴱ E, ∀ᴱ F, ∀ᴱ G {b : E → F → G} {f : ESU → E} {g : ESU → Tri F} {p},
    IsBilinearMap ℝ b → CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₃ (fun x i => b (f x) (g x i)) p = w13 b (Ed f p) (g p) + b (f p) (Ed₃ g p)
  Ed₂_w11 : ∀ᴱ E, ∀ᴱ F, ∀ᴱ G {b : E → F → G} {f : ESU → Frm E} {g : ESU → Frm F} {p},
    IsBilinearMap ℝ b → CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₂ (fun x => w11 b (f x) (g x)) p = w21 b (Ed₁ f p) (g p) - w12 b (f p) (Ed₁ g p)
  Ed₃_w12 : ∀ᴱ E, ∀ᴱ F, ∀ᴱ G {b : E → F → G} {f : ESU → Frm E} {g : ESU → Two F} {p},
    IsBilinearMap ℝ b → CmAt ESU 1 f p → CmAt ESU 1 g p →
    Ed₃ (fun x => w12 b (f x) (g x)) p = w22 b (Ed₁ f p) (g p) - w13 b (f p) (Ed₂ g p)

  Ed₁_Ed : ∀ᴱ E {f : ESU → E} {p}, CmAt ESU 2 f p → Ed₁ (Ed f) p = 0
  Ed₂_Ed₁ : ∀ᴱ E {f : ESU → Frm E} {p}, CmAt ESU 2 f p → Ed₂ (Ed₁ f) p = 0
  Ed₃_Ed₂ : ∀ᴱ E {f : ESU → Two E} {p}, CmAt ESU 2 f p → Ed₃ (Ed₂ f) p = 0

  /- Pullback to coordinates in the CEFE conventions. -/
  contDiffAt_frameJac {g : V 4 → ESU} {x k} (hk : k ≤ ∞)
      (h : CdAt (flat 4) ESU (k+1) g x) :
    ContDiffAt ℝ k (frameJac g) x
  parts_comp_frameJac : ∀ᴱ E {f : ESU → E} {g : V 4 → ESU} {x},
    CmAt ESU 1 f (g x) → CdAt (flat 4) ESU 1 g x →
    parts (fun y => f (g y)) x = pull₁ (frameJac g x) (Ed f (g x))
  parts_pull₁_frameJac : ∀ᴱ E {f : ESU → Frm E} {g : V 4 → ESU} {x},
    CmAt ESU 1 f (g x) → CdAt (flat 4) ESU 2 g x →
    d₁ (parts (fun y => pull₁ (frameJac g y) (f (g y))) x) =
      pull₂ (frameJac g x) (Ed₁ f (g x))
  parts_pull₂_frameJac : ∀ᴱ E {f : ESU → Two E} {g : V 4 → ESU} {x},
    CmAt ESU 1 f (g x) → CdAt (flat 4) ESU 2 g x →
    d₂ (parts (fun y => pull₂ (frameJac g y) (f (g y))) x) =
      pull₃ (frameJac g x) (Ed₂ f (g x))

  tanProj_eq {p : ESU} (hz : z p = 0) :
    tanProj p = 1 - Matrix.vecMulVec (Ed z p) (Ed z p)
  tangent_Ed : ∀ᴱ E {f : ESU → E} {p}, CmAt ESU 1 f p → z p = 0 →
    (∀ᶠ q in 𝓝 p, z q = 0 → f q = 0) → pull₁ (tanProj p) (Ed f p) = 0
  tangent_Ed₁ : ∀ᴱ E {f : ESU → Frm E} {p}, CmAt ESU 1 f p → z p = 0 →
    (∀ᶠ q in 𝓝 p, z q = 0 → pull₁ (tanProj q) (f q) = 0) →
    pull₂ (tanProj p) (Ed₁ f p) = 0

  /- Reflection covariance. -/
  Ed_reflect : ∀ᴱ E (r : Reflection) {f : ESU → E} {p}, CmAt ESU 1 f (r.map p) →
    Ed (fun q => f (r.map q)) p =
      pull₁ (rot4 p.2) (Ed f (r.map p))
  Ed₁_reflect : ∀ᴱ E (r : Reflection) {f : ESU → Frm E} {p}, CmAt ESU 1 f (r.map p) →
    Ed₁ (fun q => pull₁ (rot4 q.2) (f (r.map q))) p =
      pull₂ (rot4 p.2) (Ed₁ f (r.map p))
  Ed₂_reflect : ∀ᴱ E (r : Reflection) {f : ESU → Two E} {p}, CmAt ESU 1 f (r.map p) →
    Ed₂ (fun q => pull₂ (rot4 q.2) (f (r.map q))) p =
      pull₃ (rot4 p.2) (Ed₂ f (r.map p))
  Ed₃_reflect : ∀ᴱ E (r : Reflection) {f : ESU → Tri E} {p}, CmAt ESU 1 f (r.map p) →
    Ed₃ (fun q => pull₃ (rot4 q.2) (f (r.map q))) p =
      -Ed₃ f (r.map p)

  connDiff₀_reflect (r : Reflection) {a : ESU → TAlg} {p}
      (h : CmAt ESU 1 a (r.map p)) :
    connDiff₀ (r.pull turnAlg a) p =
      r.pull (turnOne turnAlg) (connDiff₀ a) p
  connDiff_reflect (r : Reflection) {a : ESU → Frm TAlg} {p}
      (h : CmAt ESU 1 a (r.map p)) :
    connDiff (r.pull (turnOne turnAlg) a) p =
      r.pull (turnTwo turnAlg) (connDiff a) p
  connDiff₂_reflect (r : Reflection) {a : ESU → Two TAlg} {p}
      (h : CmAt ESU 1 a (r.map p)) :
    connDiff₂ (r.pull (turnTwo turnAlg) a) p =
      r.pull (turnTri turnAlg) (connDiff₂ a) p

  highDiff₀_reflect (r : Reflection) {a : ESU → LorAlg} {p}
      (h : CmAt ESU 1 a (r.map p)) :
    highDiff₀ (r.pull turnLor a) p =
      r.pull (turnOne turnLor) (highDiff₀ a) p
  highDiff_reflect (r : Reflection) {a : ESU → Frm LorAlg} {p}
      (h : CmAt ESU 1 a (r.map p)) :
    highDiff (r.pull (turnOne turnLor) a) p =
      r.pull (turnTwo turnLor) (highDiff a) p
  highDiff₂_reflect (r : Reflection) {a : ESU → Two LorAlg} {p}
      (h : CmAt ESU 1 a (r.map p)) :
    highDiff₂ (r.pull (turnTwo turnLor) a) p =
      r.pull (turnTri turnLor) (highDiff₂ a) p

  connGrad_reflect (r : Reflection) {a : ESU → Frm TAlg} {p}
      (h : CmAt ESU 1 a (r.map p)) :
    connGrad (r.pull (turnOne turnAlg) a) p =
      r.pull (turnOne (turnOne turnAlg)) (connGrad a) p
  gammaTerm_turnAlg (q : S3) (a : Frm TAlg) :
    gammaTerm (turnOne turnAlg q a) = -(turnOne (turnOne turnAlg) q (gammaTerm a))

  connDiff_connDiff₀ {a : ESU → TAlg} {p} (h : CmAt ESU 2 a p) :
    connDiff (connDiff₀ a) p = 0
  connDiff₂_connDiff {a : ESU → Frm TAlg} {p} (h : CmAt ESU 2 a p) :
    connDiff₂ (connDiff a) p = 0

  /- Background identities. -/
  flat_A₀ (p : ESU) :
    Ed₁ (fun _ => A₀) p + tSquare A₀ = 0
  par_I₀ (p : ESU) : CEFE.par (I₀ p) A₀ (Ed I₀ p) = 0
  dot_I₀ (p : ESU) : (I₀ p).dot (I₀ p) = 1
  cm_I₀ : Cm ESU ∞ I₀
  cm_I₀_snd : Cm S3 ∞ (fun q => I₀ (0, q))

export GeoExterior
  (Ed_congr Ed₁_congr Ed₂_congr Ed₃_congr cmAt_Ed cmAt_Ed₁ cmAt_Ed₂ cmAt_Ed₃
   Ed_add Ed₁_add Ed₂_add Ed₃_add Ed_linear Ed₁_linear Ed₂_linear Ed₃_linear
   Ed_bilinear Ed₁_bilinear Ed₂_bilinear Ed₃_bilinear Ed₂_w11 Ed₃_w12 Ed₁_Ed
   Ed₂_Ed₁ Ed₃_Ed₂ parts_comp_frameJac parts_pull₁_frameJac parts_pull₂_frameJac
   contDiffAt_frameJac tanProj_eq tangent_Ed tangent_Ed₁ Ed_reflect Ed₁_reflect Ed₂_reflect Ed₃_reflect
   connDiff₀_reflect connDiff_reflect connDiff₂_reflect highDiff₀_reflect
   highDiff_reflect highDiff₂_reflect connGrad_reflect gammaTerm_turnAlg
   connDiff_connDiff₀ connDiff₂_connDiff flat_A₀ par_I₀ dot_I₀ cm_I₀ cm_I₀_snd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
