module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Shear
public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Field

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups Analytic
open Pink AG
open Set Filter Topology
open scoped ComplexOrder

/-- Boundary data at group and domain level. -/
structure Cell (J S B : PointedDomain) where
  -- Group maps
  I : J.P.Hom B.P
  p : J.P.Hom S.P
  lev : J.P.Hom J.P
  m : J.P →* ℂˣ
  w : ℂˣ →* J.P
  n : ℂ → J.P
  opp : ℂ → B.P
  D : QGrp
  j : D.Hom J.P
  -- Domain maps
  r : J.dom → S.dom
  zero : S.dom → J.dom
  tube : Set (J.dom × ℂ)
  arc : J.dom → ℂ → B.dom

variable {s : System} {J S B : PointedDomain}
variable {KJ : J.Level} {KS : S.Level} {KB : B.Level}

namespace Cell

/-- Group structure. -/
structure GroupsOk (c : Cell J S B) : Prop where
  I_inj : Function.Injective c.I
  -- Weights
  w_reg : Regular c.w
  w_gal (σ t) : c.w (twist σ t) = J.P.gal σ (c.w t)
  m_reg : Regular c.m
  m_gal (σ g) : c.m (J.P.gal σ g) = twist σ (c.m g)
  m_w (t) : c.m (c.w t) = t ^ 2
  -- Levi
  lev_lev (g) : c.lev (c.lev g) = c.lev g
  p_lev (g) : c.p (c.lev g) = c.p g
  m_lev (g) : c.m (c.lev g) = c.m g
  lev_w (t) : c.lev (c.w t) = c.w t
  p_w (t) : c.p (c.w t) = 1
  commute_w (g t) : Commute (c.lev g) (c.w t)
  ker_lev (g : J.P) : c.lev g = 1 ↔ g.val ∈ J.P.W
  shrink (g) : ∃ f : ℂ → J.P, Regular f ∧ f 0 = c.lev g ∧
    ∀ t : ℂˣ, f t = c.w t * g * (c.w t)⁻¹
  -- Semisimple part of Levi
  D_conn : c.D.Conn
  D_red : c.D.Red
  D_center : (Subgroup.center c.D : Set c.D).Finite
  j_inj : Function.Injective c.j
  range_j (g) : g ∈ range c.j ↔ c.lev g = g ∧ c.m g = 1
  pj_adj : (c.p.comp c.j).Adjoint
  -- Central line
  n_reg : Regular c.n
  n_gal (σ z) : c.n (σ z) = J.P.gal σ (c.n z)
  n_inj : Function.Injective c.n
  n_zero : c.n 0 = 1
  n_add (x y) : c.n (x+y) = c.n x * c.n y
  conj_n (g z) : g * c.n z * g⁻¹ = c.n (c.m g * z)
  range_n (g : J.P) : g ∈ range c.n ↔ g.val ∈ J.D.U
  lev_n (z) : c.lev (c.n z) = 1
  normalizer (b : B.P) (a : ℂˣ) :
    (∀ z, b * c.I (c.n z) * b⁻¹ = c.I (c.n (a*z))) → b ∈ range c.I
  normal (H : Subgroup J.P) : H.Normal → H ≠ ⊥ → ∀ z, c.n z ∈ H
  -- SL₂ identities
  opp_reg : Regular c.opp
  opp_zero : c.opp 0 = 1
  opp_add (x y) : c.opp (x+y) = c.opp x * c.opp y
  conj_opp (t z) : c.I (c.w t) * c.opp z * (c.I (c.w t))⁻¹ = c.opp (z / (t:ℂ)^2)
  cell (x y) (t : ℂˣ) : (t:ℂ) = 1+x*y →
    c.I (c.n x) * c.opp y = c.opp (y/t) * c.I (c.w t) * c.I (c.n (x/t))

/-- Maps on domains. -/
structure DomOk (c : Cell J S B) : Prop where
  -- Projection
  r_hol (x) : HolAt c.r x
  r_act {g} : g ∈ J.moves → ∀ x, c.r (J.act g x) = S.act (c.p g) (c.r x)
  p_moves {g} : g ∈ J.moves → c.p g ∈ S.moves
  p_h (x u) : c.p (J.h x u) = S.h (c.r x) u
  -- Zero
  zero_hol (y) : HolAt c.zero y
  r_zero (y) : c.r (c.zero y) = y
  lev_h (x u) : c.lev (J.h x u) = J.h (c.zero (c.r x)) u
  lev_moves {g} : g ∈ J.moves → c.lev g ∈ J.moves
  zero_act {g} : g ∈ J.moves → ∀ y, c.zero (S.act (c.p g) y) = J.act (c.lev g) (c.zero y)
  zero_real (y) : (J.h (c.zero y)).Real
  h_zero (y t) : J.h (c.zero y) (t,t) = c.w t
  m_h (x u) : c.m (J.h x u) = u.1 * u.2
  -- Unipotent motions
  n_moves (z) : c.n z ∈ J.moves
  W_moves {g} : c.lev g = 1 → g ∈ J.P.pts ℝ → g ∈ J.moves
  IW_moves {g} : c.lev g = 1 → g ∈ J.P.pts ℝ → c.I g ∈ B.moves
  w_moves {t : ℂˣ} : 0 < (t:ℂ) → c.w t ∈ J.moves
  Iw_moves {t : ℂˣ} : 0 < (t:ℂ) → c.I (c.w t) ∈ B.moves
  split (x) : ∃ z g, c.lev g = 1 ∧ g ∈ J.P.pts ℝ ∧
    x = J.act (c.n z) (J.act g (c.zero (c.r x)))
  mover (x) : ∃ a : J.dom → J.P,
    (∀ i j, HolAt (fun y => J.P.mat (a y) i j) x) ∧
    ∀ᶠ y in 𝓝 x, c.lev (a y) = 1 ∧ Hodge.Align (a y) (J.h (c.zero (c.r y))) (J.h y)
  -- Arc
  tube_open : IsOpen c.tube
  arc_hol : HolOn (fun x => c.arc x.1 x.2) c.tube
  tube_zero (y) {z : ℂ} : 0 < z.im → (c.zero y, z) ∈ c.tube
  tube_high (x) : ∃ t : ℝ, ∀ᶠ y in 𝓝 x, ∀ z : ℂ, t < z.im → (y,z) ∈ c.tube
  arc_flag {x z} : (x,z) ∈ c.tube →
    Hodge.Align (c.I (c.n z)) ((J.h x).map c.I) (B.h (c.arc x z))
  shift (u) {x z} : (x,z+u) ∈ c.tube →
    (J.act (c.n u) x, z) ∈ c.tube ∧ c.arc (J.act (c.n u) x) z = c.arc x (z+u)
  arc_act {g} : g ∈ J.moves → c.I g ∈ B.moves → ∀ {x z}, (x,z) ∈ c.tube →
    (J.act g x, c.m g * z) ∈ c.tube ∧ c.arc (J.act g x) (c.m g * z) = B.act (c.I g) (c.arc x z)
  arc_inj {x y z} : (x,z) ∈ c.tube → (y,z) ∈ c.tube → c.arc x z = c.arc y z → x = y

/-- Level and transfer to quotients. -/
structure LevelOk (c : Cell J S B) (R : J.Base s KJ → S.Base s KS) (KB : B.Level) : Prop where
  morph : Morph R
  proj (x) : R (J.proj s KJ x) = S.proj s KS (c.r x)
  p_mem {g} : g ∈ J.Gamma KJ → c.p g ∈ S.Gamma KS
  lev_mem {g} : g ∈ J.Gamma KJ → c.lev g ∈ J.Gamma KJ
  m_eq {g} : g ∈ J.Gamma KJ → c.m g = 1
  I_mem {g} : g ∈ J.Gamma KJ → c.I g ∈ B.Gamma KB
  n_mem : c.n 1 ∈ J.Gamma KJ
  proj_eq {b x y z} : b ∈ B.Gamma KB → Commute b (c.I (c.n 1)) →
    (x,z) ∈ c.tube → (y,z) ∈ c.tube → B.act b (c.arc x z) = c.arc y z →
    J.proj s KJ x = J.proj s KJ y
  centralizer (g) : (∀ h ∈ J.Gamma KJ, Commute g h) → g ∈ range c.n
  p_centralizer (a) : (∀ h ∈ J.Gamma KJ, Commute a (c.p h)) → a = 1

/-- Input to the descent lemma: a family of holomorphic forms on the Jacobi
domain. Homogeneous and with algebraic values at rational sections. -/
structure Frames (c : Cell J S B) (KJ : J.Level) [QForm (S.Base s KS)]
    (O : Set (S.Base s KS)) {ι : Type} (f : ι → J.dom → ℂ) : Prop where
  nonempty : O.Nonempty
  opens : ZO O
  defined : Defined O
  hol (i) {x} : S.proj s KS (c.r x) ∈ O → HolAt (f i) x
  invariant (i) {x} : S.proj s KS (c.r x) ∈ O →
    ∀ g ∈ J.Gamma KJ, f i (J.act g x) = f i x
  homogeneous (i) : ∃ d : ℕ, ∀ x, S.proj s KS (c.r x) ∈ O →
    ∀ z, f i (J.act (c.n z) x) = Complex.exp (tatePeriod * z) ^ d * f i x
  algebraic (i) {y} : S.proj s KS y ∈ O →
    ∀ g ∈ J.P.pts ℚ, c.lev g = 1 →
      IsAlgebraic (fld (S.proj s KS y)) (f i (J.act g (c.zero y)))
  sep {x x'} : S.proj s KS (c.r x) ∈ O → S.proj s KS (c.r x) = S.proj s KS (c.r x') →
    (∀ i, f i x = f i x') → J.proj s KJ x = J.proj s KJ x'

/-- Descent lemma: given Frames we obtain a model of an open set in the Jacobi
quotient, with compatibility for CM, projection and frames. -/
def Descends (c : Cell J S B) (R : J.Base s KJ → S.Base s KS) : Prop :=
  ∀ [QForm (S.Base s KS)], (∀ y : S.Base s KS, S.CM y → QPt y) →
    ∀ {O : Set (S.Base s KS)} {ι : Type} {f : ι → J.dom → ℂ}, c.Frames KJ O f →
    ∃ V : Set (J.Base s KJ), V.Nonempty ∧ ZO V ∧ V ⊆ R ⁻¹' O ∧
    ∃ (_ : Fact (ZLC V)) (_ : QForm V),
      (∀ x : V, J.CM x.val → QPt x) ∧
      QMorph (fun x : V => R x.val) ∧
      ∀ i, ∃ a : V → ℂ, QMorph a ∧ ∀ x hx, a ⟨J.proj s KJ x, hx⟩ = f i x

end Cell

/-- The entire boundary interface. -/
structure Table (s : System) (J S B : PointedDomain) (KJ : J.Level) (KS : S.Level) (KB : B.Level)
    extends Cell J S B where
  primeS : S.Prime
  primeB : B.Prime
  crispJ : J.IntegralNeat KJ
  crispS : S.IntegralNeat KS
  crispB : B.IntegralNeat KB
  R : J.Base s KJ → S.Base s KS
  grp : toCell.GroupsOk
  dom : toCell.DomOk
  level : toCell.LevelOk R KB
  arc_dep [QForm (S.Base s KS)] [QForm (B.Base s KB)] :
    (∀ y : S.Base s KS, S.CM y → QPt y) →
    (∀ b : B.Base s KB, B.CM b → QPt b) →
    ∀ (y) {z : ℂ}, 0 < z.im →
      FldDep (S.proj s KS y) (B.proj s KB (arc (zero y) z)) 1
  descends : toCell.Descends R

/-- Existence for each test input, realizing the shear. Allows choice of
levels after knowing the seats. -/
def Supply : Prop :=
  ∀ (s : System) (A : Shear), ∃ J S B : PointedDomain,
    A.Realized J ∧ J.P.Centerless ∧ S.Prime ∧ B.Prime ∧
    ∀ (KJ₀ : J.Level) (KS : S.Level) (KB₀ : B.Level),
      J.IntegralNeat KJ₀ → S.IntegralNeat KS → B.IntegralNeat KB₀ →
      ∃ (KJ : J.Level) (KB : B.Level),
        KJ.val ≤ KJ₀.val ∧ KB.val ≤ KB₀.val ∧ Nonempty (Table s J S B KJ KS KB)

end OAI.AlgebraicGeometry.ZilberPink.Boundary
