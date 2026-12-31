module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core

/-!
# Einstein symbol, four dimensions

Vocabulary for the six tested equations and wave propagation; cf. F, Sec. A2,
and ADS bchirp. No price analysis.

* We work with a nonzero momentum `p`, and a vector `v` with $p(v)=1$.
  We test against symmetric tensors annihilating `v` (the **slice**).
* Metric `g`, inverse `u`. We are especially interested in null momenta,
  i.e. $p·(u p)=0$.
* The principal symbol (with volume factored out) is `EE.symbol`.
  We define its virtual inverse (off the cone) and complementary inverse (on it).
* `mid` codes the subprincipal term, after stripping the oscillation. Pairing
  this with a TT tensor is important on the null cone.
* Screen frame. Rosen background notation for special cases.

API contract: `SW.Theory`. Also a few elementary helpers at file end.

Most definitions are polynomials over any commutative ℚ-algebra. For instance,
the virtual inverse takes the reciprocal of the square as an **input**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW

set_option autoImplicit false

@[expose] public section

noncomputable section

open EE
open scoped Matrix

abbrev Vec (R : Type) := Fin 4 → R
abbrev Mat (R : Type) := Matrix (Fin 4) (Fin 4) R
abbrev Lane (R : Type) := Fin 2 → R

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- Vector projection $I-v ⊗ p$. -/
def proj (p v : Vec R) : Mat R :=
  1 - Matrix.vecMulVec v p

def symm (y : Mat R) : Mat R :=
  (half : R) • (y + yᵀ)

/-- The field slice. -/
def Slice (v : Vec R) (y : Mat R) : Prop :=
  y.IsSymm ∧ y *ᵥ v = 0

/-- Projection to the field slice. -/
def cut (p v : Vec R) (y : Mat R) : Mat R :=
  (proj p v)ᵀ * symm y * proj p v

/-- Tested part of a source. `test p v f = 0` says the source vanishes
against the slice. -/
def test (p v : Vec R) (f : Mat R) : Mat R :=
  proj p v * symm f * (proj p v)ᵀ

def sq (u : Mat R) (p : Vec R) : R :=
  p ⬝ᵥ (u *ᵥ p)

/-- Transverse traceless. We represent such tensors in the slice. -/
def TT (u : Mat R) (p v : Vec R) (y : Mat R) : Prop :=
  Slice v y ∧ y *ᵥ (u *ᵥ p) = 0 ∧ pair u y = 0

/-- Null partner covector (in the null momentum case):
lower the slice vector `v`, adjusting by a multiple of `p`. -/
def partner (g : Mat R) (p v : Vec R) : Vec R :=
  g *ᵥ v - (half * sq g v) • p

/-- Screen metric. -/
def screen (g : Mat R) (p v : Vec R) : Mat R :=
  g - sym p (partner g p v)

/-- Invert the tested symbol at **virtual** momentum, up to the
Lorentz-square divisor. -/
def virtualTop (g : Mat R) (p v : Vec R) (f : Mat R) : Mat R :=
  let z := test p v f
  cut p v (raise g z - (half * pair g z) • g)

/-- Invert the tested symbol at virtual momentum. Pass inverse Lorentz-square. -/
def virtual (g : Mat R) (p v : Vec R) (iq : R) (f : Mat R) : Mat R :=
  iq • virtualTop g p v f

/-- Complementary inverse, at null momentum.

Explicitly: project the source, solve in a null coframe for the four
complementary components (the other two are TT), and return in our gauge.
Equivalent gauges are obtained via `cut`.
-/
def complement (g : Mat R) (p v : Vec R) (f : Mat R) : Mat R :=
  let r := partner g p v
  let e := screen g p v
  let z := test p v f
  cut p v <|
    (half * pair e z) • Matrix.vecMulVec r r
    - sym r (e *ᵥ (z *ᵥ r))
    + (half * sq z r) • e

/-! ## Polarizations -/

/-- A screen coframe for null momentum. Includes completeness to simplify
algebra (no need to extract it from a dimension argument).
-/
structure Coframe (g u : Mat R) (p v : Vec R)
    (c : Fin 2 → Vec R) : Prop where
  v_dot (i) : c i ⬝ᵥ v = 0
  ray_dot (i) : c i ⬝ᵥ (u *ᵥ p) = 0
  pair (i j) : c i ⬝ᵥ (u *ᵥ c j) = if i = j then 1 else 0
  sum : ∑ i, Matrix.vecMulVec (c i) (c i) = screen g p v

/-- The plus and cross polarizations of a screen coframe. -/
def pols (c : Fin 2 → Vec R) (j : Fin 2) : Mat R :=
  if j = 0 then
    Matrix.vecMulVec (c 0) (c 0) - Matrix.vecMulVec (c 1) (c 1)
  else sym (c 0) (c 1)

def readTT (u : Mat R) (h : Fin 2 → Mat R) (y : Mat R) : Lane R :=
  fun j => half * pair (raise u (h j)) y

def writeTT (h : Fin 2 → Mat R) (t : Lane R) : Mat R :=
  ∑ j, (t j) • h j

/-- TT frame. The raised tensors (times 1/2) are the
dual frame under `EE.pair`. -/
structure Frame (u : Mat R) (p v : Vec R)
    (h : Fin 2 → Mat R) : Prop where
  tt (i) : TT u p v (h i)
  read (i j) : readTT u h (h j) i = if i = j then 1 else 0
  of_tt {y} : TT u p v y → writeTT h (readTT u h y) = y

/-- Pointwise setup: metric with inverse and normalized gauge. -/
structure Setup (g u : Mat R) (p v : Vec R) : Prop where
  g_symm : g.IsSymm
  inv : g * u = 1
  gauge : p ⬝ᵥ v = 1

/-! ## Transverse transport algebra -/

/-- Subprincipal operator in the expansion
`e⁻¹ L(e y) = L y + N² μ symbol + i N μ mid`
where $e$ is a scalar phase satisfying $e^{-1} d e = i N p$. Here `L`
is the linearization at the background, and $N$ constant.

Off symmetric jets, define using the reversed indices (`dp j i`) to
make the TT transport formula exact even if `p` isn't closed.
-/
def mid (g u : Mat R) (dg : Fin 4 → Mat R) (p : Vec R)
    (dp : Fin 4 → Vec R) (y : Mat R) (dy : Fin 4 → Mat R) : Mat R :=
  linDensity 0 1 g u dg 0 0 (fun i => p i • y)
    (fun i j => dp j i • y + p i • dy j + p j • dy i)

/-- Geometric transport on tensors: twice the covariant derivative along
the ray (`u *ᵥ p`), plus the scalar divergence term. -/
def transport (u : Mat R) (dg : Fin 4 → Mat R) (p : Vec R) (dp : Fin 4 → Vec R)
    (y : Mat R) (dy : Fin 4 → Mat R) : Mat R :=
  let Γ := christ u dg
  (∑ i, (2 * (u *ᵥ p) i) • nabla Γ y dy i) +
    (∑ i, ∑ j, u i j * nablaCov Γ p dp i j) • y

/-- Derivative of the ray vector. -/
def dRay (u : Mat R) (dg : Fin 4 → Mat R) (p : Vec R)
    (dp : Fin 4 → Vec R) (i : Fin 4) : Vec R :=
  (linInv u (dg i)) *ᵥ p + u *ᵥ dp i

/-- First order staying transverse: variation of `y *ᵥ (u *ᵥ p)` vanishes. -/
def stays (u : Mat R) (dg : Fin 4 → Mat R)
    (p : Vec R) (dp : Fin 4 → Vec R) (y : Mat R) (dy : Fin 4 → Mat R) : Prop :=
  ∀ i, (dy i) *ᵥ (u *ᵥ p) + y *ᵥ dRay u dg p dp i = 0

/--
Screen connection term read off in a rescaled TT frame $d h_j$.
Here $r$ is the reciprocal of $d$, and $b$ normalizes the
ray direction.

If $y = ∑_j t_j d h_j$, pairing $h_i$ with the subprincipal term
$mid$ gives (under the transverse hypotheses)
$-4 (d/b) (b \partial_ℓ t_i + ∑_j conn_{ij} t_j)$.
-/
def conn (u : Mat R) (dg : Fin 4 → Mat R) (p : Vec R) (dp : Fin 4 → Vec R)
    (h : Fin 2 → Mat R) (dh : Fin 4 → Fin 2 → Mat R)
    (d : R) (dd : Vec R) (r b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j =>
    r * b * half * readTT u h (transport u dg p dp (d • h j)
      (fun k => dd k • h j + d • dh k j)) i

/-! ## Rosen backgrounds

Coordinates $(U,Y_1,Y_2,s)$, metric $−2dU ds + Γ_{ij} dY_i dY_j$.

For a constant velocity $v$ and multiplier $l$, an optical momentum is
$l·(1,v,Ω)$ where $Ω = v^T Γ^{-1} v / 2$.
Here $v$ is unrelated to the variable for the slice vector above. -/

namespace Rosen

abbrev Vec2 (R : Type) := Fin 2 → R
abbrev Mat2 (R : Type) := Matrix (Fin 2) (Fin 2) R

def vec (x : R) (y : Vec2 R) (z : R) : Vec R := ![x, y 0, y 1, z]

def block (A : Mat2 R) : Mat R :=
  Matrix.of ![0, vec 0 (A 0) 0, vec 0 (A 1) 0, 0]

/-- Also used for $g^{-1}$, passing $G = Γ^{-1}$. -/
def metric (Γ : Mat2 R) : Mat R :=
  Matrix.of ![vec 0 0 (-1), vec 0 (Γ 0) 0, vec 0 (Γ 1) 0, vec (-1) 0 0]

def omega (G : Mat2 R) (v : Vec2 R) : R :=
  half * (v ⬝ᵥ (G *ᵥ v))

def mom (G : Mat2 R) (v : Vec2 R) (l : R) : Vec R :=
  l • vec 1 v (omega G v)

/-- Null gauge vector $∂_U/l$. -/
def gauge (il : R) : Vec R := vec il 0 0

/-- Co-frame from orthonormal vectors, given as columns of `pol`. -/
def co (Γ pol : Mat2 R) (v : Vec2 R) (i : Fin 2) : Vec R :=
  let w := polᵀ i
  vec 0 (Γ *ᵥ w) (w ⬝ᵥ v)

/-- Log derivative of an amplitude-normalizing factor.
For `r` the fourth root of `det Γ`, this is `∂s r / r`. -/
def slope (G Γ' : Mat2 R) : R := half * half * pair G Γ'

/-- Polarization equation, RHS for `∂_s pol`. -/
def evolve (G Γ' pol : Mat2 R) : Mat2 R :=
  -((half : R) • (G * Γ' * pol))

/-- Directional selector at $s$. -/
def atS {α : Type} [Zero α] (a : α) (i : Fin 4) : α :=
  if i = 3 then a else 0

def dMom (G Γ' : Mat2 R) (v : Vec2 R) (l : R) : Vec R :=
  l • vec 0 0 (omega (linInv G Γ') v)

def dCo (Γ pol : Mat2 R) (v : Vec2 R) (Γ' pol' : Mat2 R)
    (i : Fin 2) : Vec R :=
  vec 0 (Γ' *ᵥ polᵀ i + Γ *ᵥ pol'ᵀ i) (pol'ᵀ i ⬝ᵥ v)

end Rosen

/-- Variation of plus and cross polarizations. -/
def dPols (c dc : Fin 2 → Vec R) (j : Fin 2) : Mat R :=
  if j = 0 then
    sym (c 0) (dc 0) - sym (c 1) (dc 1)
  else sym (dc 0) (c 1) + sym (c 0) (dc 1)

end

/-! ## API for symbol identities -/

open Rosen

local macro "∀alg " R:ident ", " e:term : term =>
  `(∀ {$R : Type} [CommRing $R] [Algebra ℚ $R], $e)

local macro "∀setup " R:ident "; " g:ident ppSpace u:ident ppSpace p:ident ppSpace v:ident ", "
    e:term : term =>
  `(∀alg $R, ∀ {$g $u : Mat $R} {$p $v : Vec $R}, Setup $g $u $p $v → $e)

local macro "∀null " R:ident "; " g:ident ppSpace u:ident ppSpace p:ident ppSpace v:ident ", "
    e:term : term =>
  `(∀setup $R; $g $u $p $v, sq $u $p = 0 → $e)

class Theory : Prop where
  -- Projections and tests. `test` and `cut` are dual.
  slice_cut : ∀alg R, ∀ {p v : Vec R}, p ⬝ᵥ v = 1 → ∀ y, Slice v (cut p v y)
  cut_slice : ∀alg R, ∀ (p : Vec R) {v y}, Slice v y → cut p v y = y
  pair_cut : ∀alg R, ∀ (p : Vec R) v y f, pair (cut p v y) f = pair y (test p v f)
  cut_decomp : ∀alg R, ∀ (p v : Vec R) (y : Mat R), y.IsSymm →
    cut p v y + sym p (y *ᵥ v - (half * sq y v) • p) = y
  test_decomp : ∀alg R, ∀ (p v : Vec R) (f : Mat R), f.IsSymm →
    test p v f + sym v (f *ᵥ p - (half * sq f p) • v) = f

  -- Principal symbol.
  symbol_pair : ∀alg R, ∀ {g u : Mat R}, g.IsSymm → g * u = 1 →
    ∀ (p : Vec R) {y z : Mat R}, y.IsSymm → z.IsSymm →
    pair (symbol g u p y) z = pair y (symbol g u p z)
  symbol_gauge : ∀alg R, ∀ {g u : Mat R}, g.IsSymm → g * u = 1 →
    ∀ p w, symbol g u p (sym p w) = 0
  symbol_slice : ∀alg R, ∀ {g u : Mat R}, g.IsSymm → g * u = 1 →
    ∀ p {y : Mat R}, y.IsSymm → Slice p (symbol g u p y)
  symbol_cut : ∀alg R, ∀ {g u : Mat R}, g.IsSymm → g * u = 1 →
    ∀ p v {y : Mat R}, y.IsSymm → symbol g u p (cut p v y) = symbol g u p y
  test_symbol : ∀alg R, ∀ {g u : Mat R}, g.IsSymm → g * u = 1 →
    ∀ p v {y : Mat R}, y.IsSymm → test p v (symbol g u p y) = symbol g u p y

  -- Virtual inverse.
  symbol_virtualTop : ∀setup R; g u p v,
    ∀ f, symbol g u p (virtualTop g p v f) = sq u p • test p v f
  virtualTop_symbol : ∀setup R; g u p v,
    ∀ {y : Mat R}, y.IsSymm →
    virtualTop g p v (symbol g u p y) = sq u p • cut p v y
  symbol_virtual : ∀setup R; g u p v, ∀ {iq}, iq * sq u p = 1 →
    ∀ f, symbol g u p (virtual g p v iq f) = test p v f
  virtual_symbol : ∀setup R; g u p v, ∀ {iq}, iq * sq u p = 1 →
    ∀ {y : Mat R}, y.IsSymm → virtual g p v iq (symbol g u p y) = cut p v y
  slice_virtual : ∀alg R, ∀ {p v : Vec R}, p ⬝ᵥ v = 1 →
    ∀ g iq f, Slice v (virtual g p v iq f)
  virtual_pair : ∀setup R; g u p v,
    ∀ iq f f', pair (virtual g p v iq f) f' = pair f (virtual g p v iq f')

  -- Kernel and complementary inverse.
  symbol_eq_zero : ∀null R; g u p v,
    ∀ {y}, Slice v y → (symbol g u p y = 0 ↔ TT u p v y)
  pair_tt_symbol : ∀null R; g u p v,
    ∀ {w} {y : Mat R}, TT u p v w → y.IsSymm → pair w (symbol g u p y) = 0
  slice_complement : ∀alg R, ∀ {p v : Vec R}, p ⬝ᵥ v = 1 →
    ∀ g f, Slice v (complement g p v f)
  complement_pair : ∀null R; g u p v,
    ∀ f f', pair (complement g p v f) f' = pair f (complement g p v f')
  tt_sub_complement : ∀null R; g u p v,
    ∀ {y : Mat R}, y.IsSymm →
    TT u p v (cut p v y - complement g p v (symbol g u p y))
  pair_tt_complement : ∀null R; g u p v, ∀ {w}, TT u p v w →
    ∀ f, pair (raise u w) (complement g p v f) = 0
  frame_pols : ∀null R; g u p v, ∀ {c}, Coframe g u p v c →
    Frame u p v (pols c)
  complement_symbol : ∀null R; g u p v, ∀ {h}, Frame u p v h →
    ∀ {y : Mat R}, y.IsSymm →
    complement g p v (symbol g u p y) = cut p v y - writeTT h (readTT u h y)
  symbol_complement : ∀null R; g u p v, ∀ {h}, Frame u p v h →
    ∀ f, symbol g u p (complement g p v f) =
      test p v f - ∑ j, (half * pair (h j) f) • raise u (h j)

  -- Residues.
  symbol_zero_iff_gauge : ∀null R; g u p v, ∀ y,
    symbol g u p y = 0 ↔ gaugeSymbol u p y = 0
  virtualTop_null : ∀null R; g u p v, ∀ {h}, Frame u p v h →
    ∀ f, virtualTop g p v f = ∑ j, (half * pair (h j) f) • h j
  residue : ∀null R; g u p v, ∀ {h}, Frame u p v h →
    ∀ {f f'}, Slice p f → Slice p f' →
    pair (raise g (rev u g f)) f' = ∑ j, half * pair f (h j) * pair f' (h j)

  -- Derivative of the symbol pairing between kernel vectors is
  -- d(sq) times the screen pairing. Written using a square-zero variation.
  symbol_tt_variation : ∀null R; g u p v,
    ∀ {y z}, TT u p v y → TT u p v z →
    ∀ {ε : R}, ε * ε = 0 →
    ∀ (dg du dy dz : Mat R) (dp : Vec R),
    dg.IsSymm → du.IsSymm → dy.IsSymm → dz.IsSymm →
    (g + ε • dg) * (u + ε • du) = 1 →
    pair (z + ε • dz) (symbol (g + ε • dg) (u + ε • du)
        (p + ε • dp) (y + ε • dy)) =
      sq (u + ε • du) (p + ε • dp) * pair (raise u z) y

  -- Oscillatory expansion and subprincipal transport identity.
  mid_transport : ∀null R; g u p v,
    ∀ {dg}, (∀ i, (dg i : Mat R).IsSymm) →
    ∀ {dp w y dy}, TT u p v w → TT u p v y →
    (∀ i, (dy i : Mat R).IsSymm) → stays u dg p dp y dy →
    pair w (mid g u dg p dp y dy) =
      - pair (raise u w) (transport u dg p dp y dy)
  expanding : ∀alg R, ∀ (Λ μ : R) {g u : Mat R}, g.IsSymm → g * u = 1 →
    ∀ dg ddg (p : Vec R) (dp : Fin 4 → Vec R), (∀ i j, dp i j = dp j i) →
    ∀ {y : Mat R}, y.IsSymm → ∀ dy ddy (e t : R),
    linDensity Λ μ g u dg ddg (e • y)
      (fun i => e • (dy i + (t * p i) • y))
      (fun i j => e • (ddy i j +
        t • (dp i j • y + p i • dy j + p j • dy i) +
        (t ^ 2 * p i * p j) • y)) =
    e • (linDensity Λ μ g u dg ddg y dy ddy +
      (t * μ) • mid g u dg p dp y dy -
      (t ^ 2 * μ) • symbol g u p y)
  mid_conn : ∀null R; g u p v,
    ∀ {h}, Frame u p v h →
    ∀ {dg}, (∀ i, (dg i : Mat R).IsSymm) →
    ∀ {dp y dy}, TT u p v y → (∀ i, (dy i : Mat R).IsSymm) → stays u dg p dp y dy →
    ∀ {r d}, r * d = 1 →
    ∀ dd dh t (dt : Fin 4 → Lane R), y = d • writeTT h t →
    (∀ i, dy i = dd i • writeTT h t + d • (writeTT (dh i) t + writeTT h (dt i))) →
    ∀ b j,
    (-(half * half) * r * b) * pair (h j) (mid g u dg p dp y dy) =
      b * (∑ i, (u *ᵥ p) i * dt i j) +
      ((conn u dg p dp h dh d dd r b) *ᵥ t) j

  -- Parallel frames in Rosen geometry.
  setup_rosen : ∀alg R, ∀ {Γ G : Mat2 R}, Γ.IsSymm → Γ * G = 1 →
    ∀ {l il}, il * l = 1 → ∀ v,
    Setup (metric Γ) (metric G) (mom G v l) (gauge il)
  sq_rosen : ∀alg R, ∀ (G : Mat2 R) v l,
    sq (metric G) (mom G v l) = 0
  coframe_rosen : ∀alg R, ∀ {Γ G pol : Mat2 R}, Γ.IsSymm → Γ * G = 1 →
    polᵀ * Γ * pol = 1 → ∀ {l il}, il * l = 1 → ∀ v,
    Coframe (metric Γ) (metric G) (mom G v l) (gauge il) (co Γ pol v)
  conn_rosen : ∀alg R, ∀ {Γ G pol Γ' : Mat2 R}, Γ.IsSymm → Γ * G = 1 →
    polᵀ * Γ * pol = 1 → Γ'.IsSymm → ∀ v l d r b,
    conn (metric G) (atS (block Γ')) (mom G v l) (atS (dMom G Γ' v l))
      (pols (co Γ pol v)) (atS (dPols (co Γ pol v)
        (dCo Γ pol v Γ' (evolve G Γ' pol))))
      d (atS (-slope G Γ' * d)) r b = 0

/-! ## Basic linearity helpers -/

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem lin_symm : IsLinearMap R (symm (R := R)) where
  map_add y z := by
    rw [symm, symm, symm, Matrix.transpose_add, add_add_add_comm, smul_add]
  map_smul c y := by
    rw [symm, symm, Matrix.transpose_smul, ← smul_add, smul_comm]

theorem lin_cut (p v : Vec R) : IsLinearMap R (cut p v) where
  map_add y z := by rw [cut, cut, cut, lin_symm.map_add, mul_add, add_mul]
  map_smul c y := by rw [cut, cut, lin_symm.map_smul, mul_smul_comm, smul_mul_assoc]

theorem lin_test (p v : Vec R) : IsLinearMap R (test p v) where
  map_add y z := by rw [test, test, test, lin_symm.map_add, mul_add, add_mul]
  map_smul c y := by rw [test, test, lin_symm.map_smul, mul_smul_comm, smul_mul_assoc]

omit [Algebra ℚ R] in
theorem lin_pair (y : Mat R) : IsLinearMap R (pair y) where
  map_add x z := by simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul c x := by simp [pair, Finset.mul_sum, mul_left_comm]

omit [Algebra ℚ R] in
theorem lin_raise (g : Mat R) : IsLinearMap R (raise g) where
  map_add x z := by rw [raise, raise, raise, mul_add, add_mul]
  map_smul c x := by rw [raise, raise, mul_smul_comm, smul_mul_assoc]

theorem lin_virtualTop (g : Mat R) (p v : Vec R) : IsLinearMap R (virtualTop g p v) where
  map_add x z := by
    unfold virtualTop
    dsimp
    rw [(lin_test p v).map_add, (lin_raise g).map_add, (lin_pair g).map_add, mul_add,
      add_smul, add_sub_add_comm, (lin_cut p v).map_add]
  map_smul c x := by
    unfold virtualTop
    dsimp
    rw [(lin_test p v).map_smul, (lin_raise g).map_smul, (lin_pair g).map_smul,
      mul_smul_comm, smul_eq_mul, mul_smul, ← smul_sub, (lin_cut p v).map_smul]

theorem lin_virtual (g : Mat R) (p v : Vec R) (iq : R) : IsLinearMap R (virtual g p v iq) where
  map_add x z := by
    rw [virtual, virtual, virtual, (lin_virtualTop g p v).map_add, smul_add]
  map_smul c x := by
    rw [virtual, virtual, (lin_virtualTop g p v).map_smul, smul_comm]

omit [Algebra ℚ R] in
theorem lin_sym (r : Vec R) : IsLinearMap R (sym r) where
  map_add v w := by
    ext i j
    simp [sym, mul_add, add_mul, add_add_add_comm]
  map_smul c v := by
    ext i j
    simp [sym, mul_add, mul_assoc, mul_left_comm]

omit [Algebra ℚ R] in
theorem lin_sq (r : Vec R) : IsLinearMap R (fun y => sq y r) where
  map_add x z := by rw [sq, sq, sq, Matrix.add_mulVec, dotProduct_add]
  map_smul c x := by rw [sq, sq, Matrix.smul_mulVec, dotProduct_smul]

theorem lin_complement (g : Mat R) (p v : Vec R) : IsLinearMap R (complement g p v) where
  map_add x z := by
    unfold complement
    dsimp
    rw [(lin_test p v).map_add, (lin_pair _).map_add, (lin_sq _).map_add, mul_add,
      mul_add, add_smul, add_smul, Matrix.add_mulVec, Matrix.mulVec_add, (lin_sym _).map_add,
      add_sub_add_comm, add_add_add_comm, (lin_cut p v).map_add]
  map_smul c x := by
    unfold complement
    dsimp
    rw [(lin_test p v).map_smul, (lin_pair _).map_smul, (lin_sq _).map_smul,
      mul_smul_comm, mul_smul_comm, smul_eq_mul, smul_eq_mul, mul_smul,
      mul_smul c, Matrix.smul_mulVec, Matrix.mulVec_smul, (lin_sym _).map_smul,
      ← smul_sub, ← smul_add, (lin_cut p v).map_smul]

theorem lin_readTT (u : Mat R) (h : Fin 2 → Mat R) : IsLinearMap R (readTT u h) where
  map_add x z := by
    ext i
    rw [Pi.add_apply, readTT, readTT, readTT, (lin_pair _).map_add, mul_add]
  map_smul c x := by
    ext i
    rw [Pi.smul_apply, readTT, readTT, (lin_pair _).map_smul, mul_smul_comm]

omit [Algebra ℚ R] in
theorem lin_writeTT (h : Fin 2 → Mat R) : IsLinearMap R (writeTT h) where
  map_add x z := by simp [writeTT, add_smul, Finset.sum_add_distrib]
  map_smul c x := by simp [writeTT, mul_smul]

omit [Algebra ℚ R] in
theorem slice_zero (v : Vec R) : Slice v 0 := by
  simp [Slice, Matrix.IsSymm]

omit [Algebra ℚ R] in
theorem Slice.add {v : Vec R} {x y : Mat R}
    (a : Slice v x) (b : Slice v y) : Slice v (x + y) :=
  ⟨a.1.add b.1, by rw [Matrix.add_mulVec, a.2, b.2, add_zero]⟩

omit [Algebra ℚ R] in
theorem Slice.smul {v : Vec R} {x : Mat R}
    (a : Slice v x) (c : R) : Slice v (c • x) :=
  ⟨a.1.smul _, by rw [Matrix.smul_mulVec, a.2, smul_zero]⟩

omit [Algebra ℚ R] in
theorem Slice.neg {v : Vec R} {x : Mat R}
    (a : Slice v x) : Slice v (-x) := by
  simpa using a.smul (-1)

omit [Algebra ℚ R] in
theorem Slice.sub {v : Vec R} {x y : Mat R}
    (a : Slice v x) (b : Slice v y) : Slice v (x - y) :=
  sub_eq_add_neg x y ▸ a.add b.neg

omit [Algebra ℚ R] in
theorem TT.slice {p v : Vec R} {u x : Mat R} (a : TT u p v x) : Slice v x := a.1

omit [Algebra ℚ R] in
theorem tt_zero (u : Mat R) (p v) : TT u p v 0 :=
  ⟨slice_zero v, Matrix.zero_mulVec _, (lin_pair u).map_zero⟩

omit [Algebra ℚ R] in
theorem TT.add {p v : Vec R} {u x y : Mat R}
    (a : TT u p v x) (b : TT u p v y) : TT u p v (x + y) :=
  ⟨a.1.add b.1, by rw [Matrix.add_mulVec, a.2.1, b.2.1, add_zero],
    by rw [(lin_pair u).map_add, a.2.2, b.2.2, add_zero]⟩

omit [Algebra ℚ R] in
theorem TT.smul {p v : Vec R} {u x : Mat R}
    (a : TT u p v x) (c : R) : TT u p v (c • x) :=
  ⟨a.1.smul c, by rw [Matrix.smul_mulVec, a.2.1, smul_zero],
    by rw [(lin_pair u).map_smul, a.2.2, smul_zero]⟩

theorem Frame.tt_writeTT {p v : Vec R} {u : Mat R} {h : Fin 2 → Mat R}
    (a : Frame u p v h) (t : Lane R) : TT u p v (writeTT h t) := by
  rw [writeTT, Fin.sum_univ_two]
  exact ((a.tt 0).smul _).add ((a.tt 1).smul _)

theorem Frame.read_write {p v : Vec R} {u : Mat R} {h : Fin 2 → Mat R}
    (a : Frame u p v h) (t : Lane R) : readTT u h (writeTT h t) = t := by
  rw [writeTT, Fin.sum_univ_two, (lin_readTT u h).map_add,
    (lin_readTT u h).map_smul, (lin_readTT u h).map_smul]
  ext i
  fin_cases i <;> simp [a.read]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW
