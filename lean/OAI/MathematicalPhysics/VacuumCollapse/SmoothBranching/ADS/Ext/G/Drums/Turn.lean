module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Panel

/-!
# Constructing the rotor

We construct the connection and gauge prescription. We prove compatibility
with the moving frame, vanishing of torsion (in the form of a curl
identity), prescribed edge value and slope, and extra vanishing order in
radial gauge. We check cuts along the way.

All calculations are in the function ring of the panel; descent to an operation
on input metrics will be by covariance.
We complete the collection of estimates and prove RotorTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped TensorLinear

section

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

namespace Panel

variable [AxK.Theory] [ArcTheory] [ElemTheory] (s : Panel)

/-! ## The contortion

Here is the construction, in the six-dimensional frame (so augment X,
E, U by the sixth components Ω, q, σ throughout this description).
The lowercase indices here range over the four spacetime coordinates and are raised
with the blank metric b. Use the rise r, face f = 1+r.

Write the connection change Aᵢ at its columns:

    Aᵢ X = rᵢʲ Eⱼ + aᵢ X
    Aᵢ Eⱼ = -rᵢⱼ U + Wᵢⱼ X + Lᵢⱼᵏ Eₖ
    Aᵢ U = -aᵢ U - Wᵢʲ Eⱼ

This is skew provided Lᵢⱼₖ is skew in the last two indices.
Vanishing of the sixth components fixes a directly and W in terms of L.
To find L we ask that the moving frame

    eⱼ = Eⱼ + Aⱼ X = fⱼᵏ Eₖ + aⱼ X

have vanishing covariant curl. This amounts to symmetry in i,j of

    tangᵢⱼₖ = ∇ᵢ rⱼₖ + aⱼ fᵢₖ + fⱼˡ Lᵢₗₖ,

where ∇ here uses blank Levi-Civita. We start with a leading term of L
and invert a contortion equation to get exact symmetry.
-/

def a (i) := s.divide (-s.b.sn * s.radialLow i)

def flat (i j) := s.b.blank i j + s.low i j

def dLow (i j k) :=
  ∂[i] (s.low j k) -
    ∑ l, (s.b.lc l i j * s.low l k + s.b.lc l i k * s.low j l)

def lead (i j k) := s.dLow j i k - s.dLow k i j

def excess (i j k) := s.a j * s.flat i k + ∑ l, s.rise j l * s.lead i l k

def err (i j k) := ∑ r, ∑ t, s.back i r * s.back j t * (s.excess t r k - s.excess r t k)

def twist (i j k) := ½ * (s.err i j k + s.err k i j - s.err j k i)

def fixup (i j k) := ∑ l, s.face i l * s.twist l j k

def L (i j k) := s.lead i j k + s.fixup i j k

def rawW (i j) := s.b.σ * s.low i j - ∑ k, s.L i j k * s.b.q k

def W (i j) := s.divide (s.rawW i j)

def tang (i j k) := s.dLow i j k + s.a j * s.flat i k + ∑ l, s.face j l * s.L i l k

theorem flat_sym (i j) : s.flat i j = s.flat j i := by
  tensor_linear over ℚ [formula% s.flat, s.low_sym, s.b.blank_sym]

theorem dLow_sym (i j k) : s.dLow i j k = s.dLow i k j := by
  tensor_linear over ℚ [formula% s.dLow, s.low_sym, dd% s.low_sym]

theorem err_alt (i j k) : s.err i j k = -s.err j i k := by
  tensor_linear over ℚ [formula% s.err]

theorem twist_alt (i j k) : s.twist i j k = -s.twist i k j := by
  tensor_linear over ℚ [formula% s.twist, s.err_alt]

theorem L_alt (i j k) : s.L i j k = -s.L i k j := by
  tensor_linear over ℚ [formula% s.L, formula% s.lead, formula% s.fixup, s.twist_alt]

theorem twist_skew (i j k) : s.twist i j k - s.twist j i k = s.err i j k := by
  tensor_linear over ℚ [formula% s.twist, s.err_alt]

theorem cancel_excess (i j k) :
    (∑ l, s.face j l * s.fixup i l k) - (∑ l, s.face i l * s.fixup j l k) =
      s.excess j i k - s.excess i j k := by
  tensor_linear over ℚ [formula% s.fixup, s.twist_skew, formula% s.err, s.face_back]

theorem tang_sym (i j k) : s.tang i j k = s.tang j i k := by
  tensor_linear over ℚ
    [formula% s.tang, formula% s.L, s.cancel_excess, formula% s.excess, formula% s.face,
     formula% s.lead, s.dLow_sym]

theorem scale_radialLow (i) : s.scale.cost 0 (s.radialLow i) := by
  unfold radialLow
  billing [s.scale_fixed, s.b.fixed_n, s.scale_low]

theorem scale_a (i) : s.scale.cost 1 (s.a i) := by
  unfold a
  billing [s.scale_divide, s.scale_fixed, s.b.fixed_sn, s.scale_radialLow]

theorem scale_flat (i j) : s.scale.cost 0 (s.flat i j) := by
  unfold flat
  billing [s.scale_fixed, s.b.fixed_blank, s.scale_low]

theorem scale_dLow (i j k) : s.scale.cost 1 (s.dLow i j k) := by
  unfold dLow
  billing [s.scale_low, s.scale_diff, s.scale_fixed, s.b.fixed_lc]

theorem scale_lead (i j k) : s.scale.cost 1 (s.lead i j k) := by
  unfold lead
  billing [s.scale_dLow]

theorem scale_excess (i j k) : s.scale.cost 1 (s.excess i j k) := by
  unfold excess
  billing [s.scale_a, s.scale_flat, s.scale_rise, s.scale_lead]

theorem scale_err (i j k) : s.scale.cost 1 (s.err i j k) := by
  unfold err
  billing [s.scale_back, s.scale_excess]

theorem scale_twist (i j k) : s.scale.cost 1 (s.twist i j k) := by
  unfold twist
  billing [s.scale_err]

theorem scale_fixup (i j k) : s.scale.cost 1 (s.fixup i j k) := by
  unfold fixup
  billing [s.scale_face, s.scale_twist]

theorem scale_L (i j k) : s.scale.cost 1 (s.L i j k) := by
  unfold L
  billing [s.scale_lead, s.scale_fixup]

theorem scale_rawW (i j) : s.scale.cost 1 (s.rawW i j) := by
  unfold rawW
  billing [s.scale_low, s.scale_L, s.scale_fixed, s.b.fixed_σ, s.b.fixed_q]

theorem scale_W (i j) : s.scale.cost 2 (s.W i j) := by
  unfold W
  billing [s.scale_divide, s.scale_rawW]

theorem face_low (i j) : ∑ k, s.face i k * s.b.blank k j = s.flat i j := by
  tensor_linear over ℚ [formula% s.flat, formula% s.face, formula% s.low]

theorem flat_up (i j) : ∑ k, s.flat i k * s.b.inv k j = s.face i j := by
  tensor_linear over ℚ
    [formula% s.flat, formula% s.face, s.low_up => [1], s.b.blank_inv, s.b.inv_sym]

theorem d_face (i j k) :
    ∂[i] (s.face j k) + (∑ l, s.b.lc k i l * s.face j l) -
      (∑ l, s.b.lc l i j * s.face l k) =
      ∑ l, s.dLow i j l * s.b.inv l k := by
  tensor_linear over ℚ
    [dd% formula% s.face, formula% s.face, dd% s.low_up, s.low_up, s.b.d_inv, s.b.inv_sym,
     formula% s.dLow]

theorem q_n (i) : s.b.q i = s.b.sn * s.b.n i := by
  tensor_linear over ℚ [formula% s.b.q, formula% s.b.n]

theorem q_up (i) : ∑ j, s.b.inv i j * s.b.q j = s.b.q i := by
  tensor_linear over ℚ [s.q_n, s.b.inv_n]

theorem ord_dLow (i j k) : s.b.ord.cost (-2) (s.dLow i j k) := by
  unfold dLow
  billing [s.b.ord_diff, s.ord_low, s.b.ord_free]

theorem ord_lead (i j k) : s.b.ord.cost (-2) (s.lead i j k) := by
  unfold lead
  billing [s.ord_dLow]

variable [ZoomTheory]

theorem ord_a (i) : s.b.ord.cost (-3) (s.a i) := by
  unfold a
  billing [s.ord_divide, s.ord_radialLow, s.b.ord_free]

theorem ord_excess (i j k) : s.b.ord.cost (-3) (s.excess i j k) := by
  unfold excess
  billing [s.ord_a, s.ord_rise, s.ord_lead, s.b.ord_free]

theorem ord_err (i j k) : s.b.ord.cost (-3) (s.err i j k) := by
  unfold err
  billing [s.ord_excess, s.b.ord_free]

theorem ord_twist (i j k) : s.b.ord.cost (-3) (s.twist i j k) := by
  unfold twist
  billing [s.ord_err]

theorem ord_fixup (i j k) : s.b.ord.cost (-3) (s.fixup i j k) := by
  unfold fixup
  billing [s.ord_twist, s.b.ord_free]

theorem ord_L (i j k) : s.b.ord.cost (-2) (s.L i j k) := by
  unfold L
  billing [s.ord_lead, s.ord_fixup]

theorem ord_rawW (i j) : s.b.ord.cost (-2) (s.rawW i j) := by
  unfold rawW
  billing [s.ord_low, s.ord_L, s.b.ord_free]

theorem ord_W (i j) : s.b.ord.cost (-1) (s.W i j) := by
  unfold W
  billing [s.ord_divide, s.ord_rawW]

theorem mul_a (i) : s.b.Ω * s.a i = -s.b.sn * s.radialLow i :=
  s.mul_divide (by
    have e := s.b.edge_ord (s.ord_radialLow i) (by decide)
    intro p h
    rw [p.mul,e p h,p.zero,mul_zero])

theorem mul_W (i j) : s.b.Ω * s.W i j = s.rawW i j :=
  s.mul_divide (s.b.edge_ord (s.ord_rawW i j) (by decide))

theorem six_X (i) : (∑ j, s.rise i j * s.b.q j) + s.a i * s.b.Ω = 0 := by
  tensor_linear over ℚ [s.low_up, s.q_up, s.mul_a, s.q_n, formula% s.radialLow]

theorem six_E (i j) :
    -s.low i j * s.b.σ + s.W i j * s.b.Ω +
      (∑ k, s.L i j k * s.b.q k) = 0 := by
  tensor_linear over ℚ [s.mul_W, formula% s.rawW]

theorem six_U (i) : s.a i * s.b.σ + (∑ j, s.W i j * s.b.q j) = 0 := by
  apply s.cancel_Ω
  tensor_linear over ℚ [s.six_E, s.L_alt, s.mul_a, s.q_n, formula% s.radialLow]

theorem face_q (i) : s.b.q i = (∑ j, s.face i j * s.b.q j) + s.a i * s.b.Ω := by
  tensor_linear over ℚ [formula% s.face, s.six_X]

section
omit [ZoomTheory]

def raised (i a) := ∑ j, s.b.inv i j * s.b.E j a

def colX (i a) := s.a i * s.b.X a + ∑ j, s.low i j * s.raised j a

def colU (i a) := -s.a i * s.b.U a - ∑ j, s.W i j * s.raised j a

def colE (i j a) :=
  -s.low i j * s.b.U a + s.W i j * s.b.X a + ∑ k, s.L i j k * s.raised k a

def wedge (i a c) :=
  s.colX i a * s.b.U c + s.colU i a * s.b.X c +
    ∑ j, s.colE i j a * s.raised j c

def A (i a c) := ∑ d, s.wedge i a d * s.b.η d c

theorem wedge_skew (i a c) : s.wedge i a c = -s.wedge i c a := by
  tensor_linear over ℚ
    [formula% s.wedge, formula% s.colX, formula% s.colU, formula% s.colE, s.L_alt]

theorem anti_A (i a c) : anti[s.b; s.A i; a,c] := by
  tensor_linear over ℚ [formula% s.A, s.wedge_skew, s.b.η_sym]

theorem scale_raised (i a) : s.scale.cost 0 (s.raised i a) := by
  unfold raised
  billing [s.scale_fixed, s.b.fixed_inv, s.b.fixed_E]

theorem scale_colX (i a) : s.scale.cost 1 (s.colX i a) := by
  unfold colX
  billing [s.scale_fixed, s.b.fixed_X, s.scale_a, s.scale_low, s.scale_raised]

theorem scale_colU (i a) : s.scale.cost 2 (s.colU i a) := by
  unfold colU
  billing [s.scale_fixed, s.b.fixed_U, s.scale_a, s.scale_W, s.scale_raised]

theorem scale_colE (i j a) : s.scale.cost 2 (s.colE i j a) := by
  unfold colE
  billing [s.scale_fixed, s.b.fixed_U, s.b.fixed_X, s.scale_low, s.scale_W, s.scale_L,
    s.scale_raised]

theorem scale_wedge (i a c) : s.scale.cost 2 (s.wedge i a c) := by
  unfold wedge
  billing [s.scale_fixed, s.b.fixed_U, s.b.fixed_X, s.scale_colX, s.scale_colU, s.scale_colE,
    s.scale_raised]

theorem scale_A (i a c) : s.scale.cost 2 (s.A i a c) := by
  unfold A
  billing [s.scale_fixed, s.b.fixed_η, s.scale_wedge]

theorem colX_eq (i a) : s.colX i a = s.a i * s.b.X a + ∑ j, s.rise i j * s.b.E j a := by
  tensor_linear over ℚ [formula% s.colX, formula% s.raised, s.low_up]

theorem raised_X (i) : ip[s.b; s.raised i,s.b.X] = -s.b.q i * s.b.Ω := by
  tensor_linear over ℚ [formula% s.raised, s.b.EX, s.q_up]

theorem raised_E (i j) : ip[s.b; s.raised i,s.b.E j] = δ[i,j] - s.b.q i * s.b.q j := by
  tensor_linear over ℚ [formula% s.raised, s.b.EE, s.q_up, s.b.blank_inv, s.b.blank_sym]

theorem raised_U (i) : ip[s.b; s.raised i,s.b.U] = -s.b.q i * s.b.σ := by
  tensor_linear over ℚ [formula% s.raised, s.b.EU, s.q_up]

end

theorem six (i a) :
    s.colX i a * s.b.σ + s.colU i a * s.b.Ω +
      (∑ j, s.colE i j a * s.b.q j) = 0 := by
  tensor_linear over ℚ
    [formula% s.colX, formula% s.colU, formula% s.colE, s.six_U, s.mul_a, s.six_E, s.L_alt, s.q_n,
     formula% s.radialLow]

theorem AX (i a) : ∑ c, s.A i a c * s.b.X c = s.colX i a := by
  tensor_linear over ℚ
    [formula% s.A, formula% s.wedge, s.raised_X, s.b.XU, s.b.η_sym, s.b.XX, s.six => [1]]

theorem AE (i j a) : ∑ c, s.A i a c * s.b.E j c = s.colE i j a := by
  tensor_linear over ℚ
    [formula% s.A, formula% s.wedge, s.raised_E, s.b.EX, s.b.EU, s.b.η_sym, s.six => [1]]

theorem AU (i a) : ∑ c, s.A i a c * s.b.U c = s.colU i a := by
  tensor_linear over ℚ [formula% s.A, formula% s.wedge, s.raised_U, s.b.XU, s.b.UU, s.six => [1]]

def frame := s.b.frame s.A

theorem frame_add (i a) : s.frame i a = s.b.E i a + s.colX i a := by
  tensor_linear over ℚ [formula% s.frame, formula% s.b.frame s.A, s.AX]

theorem frame_eq (i a) : s.frame i a = (∑ j, s.face i j * s.b.E j a) + s.a i * s.b.X a := by
  tensor_linear over ℚ [s.frame_add, s.colX_eq, formula% s.face]

theorem metric_eq (i j) : ip[s.b; s.frame i, s.frame j] + s.b.q i * s.b.q j = s.m i j := by
  tensor_linear over ℚ [s.frame_eq, s.b.EX, s.b.EE, s.b.XX, s.b.η_sym, s.face_q => [1], s.pull]

/-! ## Torsion -/

def connection (i a c) := s.b.P i a c + s.A i a c

def lambda (i j) := s.b.sch i j + s.W i j

def normal (i j) :=
  ∂[i] (s.a j) - (∑ k, s.b.lc k i j * s.a k) +
    s.a i * s.a j + ∑ k, s.face j k * s.lambda i k

theorem D_X (i a) : ∂[i] (s.b.X a) + (∑ c, s.connection i a c * s.b.X c) = s.frame i a := by
  tensor_linear over ℚ [formula% s.connection, s.AX, s.frame_add, s.b.d_X]

theorem D_E (i j a) :
    ∂[i] (s.b.E j a) + (∑ c, s.connection i a c * s.b.E j c) -
      (∑ k, s.b.lc k i j * s.b.E k a) =
      s.lambda i j * s.b.X a - s.flat i j * s.b.U a +
      (∑ k, s.L i j k * s.raised k a) := by
  tensor_linear over ℚ
    [formula% s.connection, s.AE, formula% s.colE, s.b.d_E, formula% s.flat, formula% s.lambda]

theorem D_q (i j) :
    ∂[i] (s.b.q j) - (∑ k, s.b.lc k i j * s.b.q k) =
      s.lambda i j * s.b.Ω - s.flat i j * s.b.σ +
      (∑ k, s.L i j k * s.b.q k) := by
  tensor_linear over ℚ [s.b.d_q, formula% s.flat, formula% s.lambda, s.six_E]

theorem D_frame (i j a) :
    ∂[i] (s.frame j a) + (∑ c, s.connection i a c * s.frame j c) -
      (∑ k, s.b.lc k i j * s.frame k a) =
      s.normal i j * s.b.X a - s.m i j * s.b.U a +
      (∑ k, s.tang i j k * s.raised k a) := by
  tensor_linear over ℚ
    [dd% s.frame_eq, s.D_E, s.D_X, s.frame_eq, s.d_face, formula% s.normal, formula% s.tang,
     formula% s.raised, s.flat_up, s.face_low, s.pull]

theorem flat_q (i) : (∑ k, s.flat i k * s.b.q k) + s.a i * s.b.Ω = s.b.q i := by
  have e := s.face_q i
  calc
    _ = (∑ k, s.face i k * s.b.q k) + s.a i * s.b.Ω := by
      tensor_linear over ℚ [s.flat_up => [1], s.q_up]
    _ = _ := e.symm

theorem six_frame_aux
    (v : i4 → s.site.R) (e : ∀ j, v j = (∑ k, s.face j k * s.b.q k) + s.a j * s.b.Ω)
    (i j) :
    ∂[i] (v j) - (∑ k, s.b.lc k i j * v k) =
      s.normal i j * s.b.Ω - s.m i j * s.b.σ +
      (∑ k, s.tang i j k * s.b.q k) := by
  tensor_linear over ℚ
    [dd% e, e, s.D_q, s.b.q_eq, s.flat_q, s.d_face, formula% s.normal, formula% s.tang,
     s.face_low, s.q_up, s.pull]

theorem six_frame (i j) :
    ∂[i] (s.b.q j) - (∑ k, s.b.lc k i j * s.b.q k) =
      s.normal i j * s.b.Ω - s.m i j * s.b.σ +
      (∑ k, s.tang i j k * s.b.q k) :=
  s.six_frame_aux _ s.face_q i j

theorem normal_sym (i j) : s.normal i j = s.normal j i := by
  apply s.cancel_Ω
  tensor_linear over ℚ
    [s.six_frame => [2], s.b.d_q, s.b.sch_sym, s.b.blank_sym, s.m_sym, s.tang_sym]

theorem curl (i j a) :
    ∂[i] (s.frame j a) + (∑ c, s.connection i a c * s.frame j c) =
      ∂[j] (s.frame i a) + (∑ c, s.connection j a c * s.frame i c) := by
  tensor_linear over ℚ [s.D_frame, s.normal_sym, s.m_sym, s.tang_sym, s.b.lc_sym]

/-! ## Radial estimates

For the edge slope of W, contracting the leading term of L with q
leaves just the normal derivative of low (times the sine and a sign),
up to errors of order three. For A in the normal direction, under the
stronger radial hypothesis FG5, we use order four vanishing of Lₙ
and order five in the column Lₙ(–,n).
-/

def radialDiff (i j) := ∑ k, s.b.n k * s.dLow i j k

def normalLc (i k) := ∑ j, s.b.n j * s.b.lc k j i

def normalLcLow (i j) :=
  ∑ k, (s.normalLc i k * s.low k j + s.normalLc j k * s.low i k)

section
omit [ZoomTheory]

theorem radialDiff_eq (i j) :
    s.radialDiff i j = ∂[i] (s.radialLow j) -
      ∑ k, (s.b.lc k i j * s.radialLow k + s.b.shape i k * s.low j k) := by
  tensor_linear over ℚ
    [formula% s.radialDiff, formula% s.dLow, dd% formula% s.radialLow, formula% s.radialLow,
     formula% s.b.shape]

theorem normal_lead (i j) :
    ∑ k, s.b.n k * s.lead i j k =
      s.radialDiff j i - s.b.Nd (s.low i j) + s.normalLcLow i j := by
  tensor_linear over ℚ
    [formula% s.lead, formula% s.dLow, formula% s.radialDiff, formula% s.b.Nd (s.low i j),
     formula% s.normalLcLow, formula% s.normalLc]

theorem ord_normalLcLow (i j) : s.b.ord.cost (-3) (s.normalLcLow i j) := by
  unfold normalLcLow
  billing [s.ord_low, s.b.ord_free]

theorem W_error_eq (i j) :
    s.rawW i j - s.b.Nd (s.low i j) =
      s.b.σ * s.low i j +
      (s.b.sn - 1) * s.b.Nd (s.low i j) -
      s.b.sn * (s.radialDiff j i + s.normalLcLow i j) -
      (∑ k, s.fixup i j k * s.b.q k) := by
  tensor_linear over ℚ [formula% s.rawW, formula% s.L, s.q_n, s.normal_lead]

end

theorem ord_radialDiff (i j) : s.b.ord.cost (-3) (s.radialDiff i j) := by
  rw [s.radialDiff_eq]
  billing [s.b.ord_diff, s.ord_radialLow, s.ord_low, s.b.ord_free]

theorem W_error (i j) : s.b.ord.cost (-3)
    (s.b.Ω * s.W i j - s.b.Nd (s.low i j)) := by
  have g : s.b.ord.cost (-1) (s.b.sn - 1) := s.b.ord_edge (by edge_linear [s.b.wall_sn])
  rw [s.mul_W,s.W_error_eq,Ground.Nd]
  billing [g,s.ord_radialDiff,s.ord_normalLcLow,s.ord_fixup,s.b.ord_diff,s.ord_low,s.b.ord_free]

theorem edge_W (i j) : s.W i j =ₑ 0 := s.b.edge_ord (s.ord_W i j) le_rfl

theorem slope_W (i j) : s.b.Nd (s.W i j) =ₑ (3 * ½) * s.τ i j := by
  have e := (s.b.ord_jet 3 _).mp (s.W_error i j) 2 (by decide)
  rw [map_sub, show s.b.jet 2 (s.b.Nd (s.low i j)) = s.b.jet 3 (s.low i j) from rfl, s.b.jet_succ,
    s.b.jet_one,s.b.Nd_mul,s.b.Nd_add,s.b.Nd_mul,s.b.Nd_mul] at e
  have q : s.b.Nd s.b.Ω =ₑ 1 := (s.b.rho_edge s.b.Ω).symm.trans s.b.rho_Ω
  edge_linear [e => [3],s.jet3_low => [1],s.edge_W,q,s.b.wall_Ω]

def wVec (i a) := ∑ j, s.W i j * s.raised j a

def letter (i a) := ∑ j, ((3 * ½) * s.τ j i) * s.raised j a

def simple (i a c) := ∑ d, (s.b.X a * s.wVec i d - s.wVec i a * s.b.X d) * s.b.η d c

theorem edge_vec (i a) : s.wVec i a =ₑ 0 := by
  unfold wVec
  edge_linear [s.edge_W]

theorem slope_vec (i a) : s.b.Nd (s.wVec i a) =ₑ s.letter i a := by
  unfold wVec letter
  change s.b.NdHom _ =ₑ _
  rw [map_sum]
  change ∑ j, s.b.Nd (s.W i j * _) =ₑ _
  simp only [Ground.Nd_mul]
  edge_linear [s.slope_W,s.edge_W,s.τ_sym]

theorem edge_simple (i a c) : s.simple i a c =ₑ 0 := by
  unfold simple
  edge_linear [s.edge_vec]

theorem slope_simple (i a c) : s.b.Nd (s.simple i a c) =ₑ
    ∑ d, (s.b.X a * s.letter i d - s.letter i a * s.b.X d) * s.b.η d c := by
  unfold simple
  change s.b.NdHom _ =ₑ _
  rw [map_sum]
  have e (u) : s.b.NdHom u = s.b.Nd u := rfl
  simp only [e,Ground.Nd_mul,Ground.Nd_sub]
  edge_linear [s.slope_vec,s.edge_vec]

theorem ord_rest (i a c) : s.b.ord.cost (-2) (s.A i a c - s.simple i a c) := by
  have e : s.A i a c - s.simple i a c =
      ∑ d, (s.colX i a * s.b.U d - s.a i * s.b.U a * s.b.X d +
        (∑ j, (-s.low i j * s.b.U a + ∑ k, s.L i j k * s.raised k a) * s.raised j d))
        * s.b.η d c := by
    tensor_linear over ℚ unfolding [A,simple,wVec,wedge,colU,colE]
  rw [e]
  unfold colX
  billing [s.ord_a,s.ord_low,s.ord_L,s.b.ord_free]

theorem edge_A (i a c) : s.A i a c =ₑ 0 := by
  intro p hp
  have e := s.b.edge_ord (s.ord_rest i a c) (by decide) p hp
  rw [p.sub,s.edge_simple i a c p hp,p.zero,sub_zero] at e
  exact e.trans p.zero.symm

theorem slope_A (i a c) : s.b.Nd (s.A i a c) =ₑ
    ∑ d, (s.b.X a * s.letter i d - s.letter i a * s.b.X d) * s.b.η d c := by
  apply Along.trans _ (s.slope_simple i a c)
  intro p hp
  have e := ((s.b.ord_two _).mp (s.ord_rest i a c)).2 p hp
  rwa [Ground.Nd_sub,p.sub,p.zero,sub_eq_zero] at e

def radialA (a c) := ∑ i, s.b.n i * s.A i a c
def radialW (j) := ∑ i, s.b.n i * s.W i j
def radialL (j k) := ∑ i, s.b.n i * s.L i j k
def radialAcoef := ∑ i, s.b.n i * s.a i

def radialErr (j k) :=
  ∂[j] (s.radialLow k) - ∂[k] (s.radialLow j) + ∑ i, s.b.n i * s.fixup i j k

omit [ZoomTheory] in
theorem radialL_eq (j k) :
    s.radialL j k = s.radialErr j k +
      ∑ l, (s.b.shape k l * s.low j l - s.b.shape j l * s.low k l) := by
  tensor_linear over ℚ unfolding [radialL,L,lead,radialErr]
    [formula% s.radialDiff => [1], s.radialDiff_eq, s.dLow_sym, s.b.lc_sym]

theorem radialW_eq (j) :
    s.b.Ω * s.radialW j = s.b.σ * s.radialLow j - s.b.sn *
      (∑ k, (s.b.n k * s.radialErr j k - s.b.shape j k * s.radialLow k)) := by
  tensor_linear over ℚ unfolding [radialW]
    [s.mul_W, formula% s.rawW, s.q_n, formula% s.radialLow, s.low_sym,
     formula% s.radialL => [1], s.radialL_eq, s.b.n_shape]

omit [ZoomTheory] in
theorem radialA_eq (a c) :
    s.radialA a c =
      ∑ d, ((s.radialAcoef * s.b.X a + ∑ j, s.radialLow j * s.raised j a) * s.b.U d -
        (s.radialAcoef * s.b.U a + ∑ j, s.radialW j * s.raised j a) * s.b.X d +
        ∑ j, (-s.radialLow j * s.b.U a + s.radialW j * s.b.X a +
          ∑ k, s.radialL j k * s.raised k a) * s.raised j d) * s.b.η d c := by
  tensor_linear over ℚ unfolding
    [radialA,A,wedge,colX,colU,colE,radialLow,radialL,radialW,radialAcoef] [s.low_sym]

theorem ord_shape (i j) : s.b.ord.cost (-1) (s.b.shape i j) :=
  s.b.ord_edge (s.b.wall_shape i j)

namespace FG

variable {s} (h : s.FG)
include h

theorem rad_a (i) : s.b.ord.cost (-5) (s.a i) := by
  unfold a
  billing [s.ord_divide, s.ord_radialLow_fg h, s.b.ord_free]

theorem rad_excess (i j k) : s.b.ord.cost (-5) (s.excess i j k) := by
  unfold excess
  billing [h.rad_a, s.ord_rise, s.ord_lead, s.b.ord_free]

theorem rad_err (i j k) : s.b.ord.cost (-5) (s.err i j k) := by
  unfold err
  billing [h.rad_excess, s.b.ord_free]

theorem rad_twist (i j k) : s.b.ord.cost (-5) (s.twist i j k) := by
  unfold twist
  billing [h.rad_err]

theorem rad_fixup (i j k) : s.b.ord.cost (-5) (s.fixup i j k) := by
  unfold fixup
  billing [h.rad_twist, s.b.ord_free]

theorem rad_radialErr (j k) : s.b.ord.cost (-5) (s.radialErr j k) := by
  unfold radialErr
  billing [s.b.ord_diff, s.ord_radialLow_fg h, h.rad_fixup, s.b.ord_free]

theorem rad_radialL (j k) : s.b.ord.cost (-4) (s.radialL j k) := by
  rw [s.radialL_eq]
  billing [h.rad_radialErr, s.ord_shape, s.ord_low]

theorem rad_radialW (j) : s.b.ord.cost (-4) (s.radialW j) := by
  apply s.ord_cancel (-5)
  rw [s.radialW_eq]
  billing [s.ord_radialLow_fg h,h.rad_radialErr,s.b.ord_free]

theorem rad_radialAcoef : s.b.ord.cost (-5) (s.radialAcoef) := by
  unfold radialAcoef
  billing [h.rad_a, s.b.ord_free]

theorem rad_radialA (a c) : s.b.ord.cost (-4) (s.radialA a c) := by
  rw [s.radialA_eq]
  billing [h.rad_radialAcoef, h.rad_radialW, h.rad_radialL, s.ord_radialLow_fg h, s.b.ord_free]

end FG

/-! ## Ink

We want the target obtained by subtracting from div A its normal Taylor
polynomial of degree two. Thus choose the ink by three applications of rho;
the final skew projection will have no effect.
-/

omit [ZoomTheory]

def div (a c) := ∑ i, ∑ j, s.upper i j * s.b.B s.A i j a c

def ink (a c) := rho (rho (rho (s.div a c)))

theorem scale_div (a c) : s.scale.cost 3 (s.div a c) := by
  unfold div Ground.B
  billing [s.scale_diff,s.scale_A,s.scale_upper,s.scale_fixed,s.b.fixed_P,s.b.fixed_lc]

theorem scale_ink (a c) : s.scale.cost 6 (s.ink a c) := by
  unfold ink
  billing [s.scale_rho,s.scale_div]

end Panel

/-! ## Comparing panels -/

theorem foot_rotate (R : Rigid) (x) : R.φ (foot x) = foot (R.φ x) := by
  unfold foot
  rw [R.dr_φ,R.z_φ,← sub_eq_iff_eq_add',R.φ_sub_φ,add_sub_cancel_left,
    Matrix.mulVec_smul, Matrix.mulVec_neg]

namespace Ground

open Classical in
def wallWeight (v : K) : K := if v = 0 then 1 else 0

theorem rho_eval [Edge S] [AxK.Theory] [ArcTheory] (b : Ground S) (p : S.Point) (u : S.R) :
    p.ev (rho u) = wallWeight (z p.x) * p.ev (b.Nd u) +
      (z p.x)⁻¹ * (p.ev u - p.root.ev u) := by
  by_cases h : z p.x = 0
  · simpa [wallWeight,h] using b.rho_edge u p h
  rw [wallWeight, ite_eq_right h, zero_mul, zero_add, eq_inv_mul_iff_mul_eq₀ h,
    ← ev_takeEdge, ← b.ev_depth p, ← p.mul, ← p.sub]
  exact congrArg p.ev (eq_sub_of_add_eq' (b.rho_eq u).symm)

end Ground

namespace Link

variable [AxK.Theory] [ArcTheory] [ElemTheory]
variable {s t : Panel}

structure Match (l : Link s.site t.site) : Prop where
  d : s.d = t.d
  high : High l.r (z l.x)
  metric (p : l.Mark) : s.g l.a p = l.R.cloth (t.g l.b (l.R.φ p))

variable {l : Link s.site t.site}
local notation "O" => l.R.mat4
local notation "N" => l.R.mat5

theorem depth : l.scalar s.b.depth t.b.depth := Aligned.depth
theorem Ω : l.scalar s.b.Ω t.b.Ω := Aligned.Ω
theorem form : l.two N N s.b.η t.b.η := Aligned.form
theorem X : l.one N s.b.X t.b.X := Aligned.X
theorem q : l.one O s.b.q t.b.q := Aligned.q

theorem sn : l.scalar s.b.sn t.b.sn := by
  intro p
  rw [Ground.ev_sn, Ground.ev_sn]
  exact congrArg K.sin (l.R.srad_φ _).symm

theorem σ : l.scalar s.b.σ t.b.σ := by
  rotates l using [Ground.σ] [Ω (l := l)]

theorem n : l.one O s.b.n t.b.n := by
  rotates l using [← Ground.d_depth] [(depth (l := l)).diff]

theorem U : l.one N s.b.U t.b.U := by
  have g : l.one N s.b.T t.b.T := by
    intro p i
    induction i using Fin.cases <;> simp [Ground.T,Rigid.mat5,Rigid.extend]
  rotates l using [Ground.U] [X (l := l),g]

theorem cosecant : l.scalar s.cosecant t.cosecant := by
  intro p
  rw [Panel.ev_cosecant,Panel.ev_cosecant]
  exact congrArg csc (l.R.z_φ _).symm

namespace Match
variable (h : l.Match)
include h

theorem aligned : l.Aligned s.b t.b := h.d

omit [ArcTheory] [ElemTheory] in
theorem anchors (p : l.Mark) :
    ∃ y : l.Mark, (l.src p).root = l.src y ∧ (l.tgt p).root = l.tgt y := by
  have hp : High l.r (z p) := by
    simpa only [sub_add_cancel] using (z_high p.2).add h.high
  have hm : foot p ∈ disc l.r l.x := disc_subset p.2 (mem_disc.mpr <| by
    rw [foot, add_sub_cancel_left]
    simpa only [add_zero] using hp.neg.smul_price (price_dr p).neg)
  refine ⟨⟨_,hm⟩,rfl,?_⟩
  have e {x y hx hy} (g : x = y) : Point.mk l.b x hx = Point.mk l.b y hy := by cases g; rfl
  exact e (foot_rotate _ _).symm

theorem rho_one {u v} (g : l.one O u v) :
    l.one O (fun i => rho (u i)) (fun i => rho (v i)) := by
  have d : l.one O (fun i => s.b.Nd (u i)) (fun i => t.b.Nd (v i)) := by
    rotates l using [Ground.Nd] [n (l := l),g.diff]
  intro p
  obtain ⟨y,a,b⟩ := h.anchors p
  simp only [s.b.rho_eval (l.src p), t.b.rho_eval (l.tgt p), a, b,
    show z (l.tgt p).x = z (l.src p).x from l.R.z_φ p]
  tensor_linear [g p,g y,d p]

theorem rho_two {u v} (g : l.two O O u v) :
    l.two O O (fun i j => rho (u i j)) (fun i j => rho (v i j)) := by
  have d : l.two O O (fun i j => s.b.Nd (u i j)) (fun i j => t.b.Nd (v i j)) := by
    rotates l using [Ground.Nd] [n (l := l),g.diff]
  intro p
  obtain ⟨y,a,b⟩ := h.anchors p
  simp only [s.b.rho_eval (l.src p), t.b.rho_eval (l.tgt p), a, b,
    show z (l.tgt p).x = z (l.src p).x from l.R.z_φ p]
  tensor_linear [g p,g y,d p]

theorem rho_ink {u v} (g : l.two N N u v) :
    l.two N N (fun i j => rho (u i j)) (fun i j => rho (v i j)) := by
  have d : l.two N N (fun i j => s.b.Nd (u i j)) (fun i j => t.b.Nd (v i j)) := by
    rotates l using [Ground.Nd] [n (l := l),g.diff]
  intro p
  obtain ⟨y,a,b⟩ := h.anchors p
  simp only [s.b.rho_eval (l.src p), t.b.rho_eval (l.tgt p), a, b,
    show z (l.tgt p).x = z (l.src p).x from l.R.z_φ p]
  tensor_linear [g p,g y,d p]

omit [AxK.Theory] [ArcTheory] [ElemTheory] in
theorem m : l.two O O s.m t.m := by
  intro p i j
  simp only [s.ev_m,t.ev_m,← cloth_rule]
  exact congrArg (· i j) (h.metric p)

theorem centered : l.two O O s.h t.h := by
  rotates l using [Panel.h] [h.m,h.aligned.blank]

theorem highPart : l.two O O s.highPart t.highPart := by
  rotates l using [Panel.highPart] [h.centered,h.aligned.inv]

omit h [AxK.Theory] [ArcTheory] [ElemTheory] in
theorem cloth_iff (u : Grid s.site) (v : Grid t.site) :
    l.two O O u v ↔ ∀ p, (l.src p).pix u = l.R.cloth ((l.tgt p).pix v) := by
  constructor
  · intro e p
    ext i j
    rw [cloth_rule]
    exact e p i j
  · intro e p i j
    have q := congrArg (· i j) (e p)
    rw [cloth_rule] at q
    exact q

theorem rise : l.two O O s.rise t.rise := by
  rw [cloth_iff]
  intro p
  have e := (cloth_iff _ _).mp h.highPart p
  rw [Rigid.cloth_apply] at e ⊢
  have f : O * (l.src p).pix s.rise = (l.tgt p).pix t.rise * O := by
    apply Root.intertwine (s.rise_small _) (t.rise_small _)
    rw [s.pix_square,t.pix_square,e,← mul_assoc,← mul_assoc,l.R.mat4_mul_transpose,one_mul]
  rw [mul_assoc,← f,← mul_assoc,l.R.transpose_mul_mat4,one_mul]

theorem face : l.two O O s.face t.face := by
  rw [cloth_iff]
  intro p
  rw [s.pix_face,t.pix_face,(cloth_iff _ _).mp h.rise p,map_add]
  simp [Rigid.cloth_apply, l.R.transpose_mul_mat4]

theorem back : l.two O O s.back t.back := by
  rw [cloth_iff]
  intro p
  rw [s.pix_back,t.pix_back,(cloth_iff _ _).mp h.face p,Motion.inv_cloth]

theorem upper : l.two O O s.upper t.upper := by
  rotates l using [Panel.upper] [h.back, h.aligned.inv]

theorem low : l.two O O s.low t.low := by
  rotates l using [Panel.low] [h.rise, h.aligned.blank]

theorem flat : l.two O O s.flat t.flat := by
  rotates l using [Panel.flat] [h.low, h.aligned.blank]

theorem radialLow : l.one O s.radialLow t.radialLow := by
  rotates l using [Panel.radialLow] [h.low, n (l := l)]

theorem dLow : l.three O O O s.dLow t.dLow := by
  rotates l using [Panel.dLow] [h.low.diff, h.low, h.aligned.lc]

theorem lead : l.three O O O s.lead t.lead := by
  rotates l using [Panel.lead] [h.dLow]

theorem a : l.one O s.a t.a := by
  have g : l.one O (fun i => -s.b.sn * s.radialLow i)
      (fun i => -t.b.sn * t.radialLow i) := by
    intro p
    simp only [Point.mul,Point.neg]
    tensor_linear [sn (l := l) p, h.radialLow p]
  rotates l using [↓Panel.a, Panel.divide] [cosecant (l := l),h.rho_one g]

theorem excess : l.three O O O s.excess t.excess := by
  rotates l using [Panel.excess] [h.a, h.flat, h.rise, h.lead]

theorem err : l.three O O O s.err t.err := by
  rotates l using [Panel.err] [h.back, h.excess]

theorem twist : l.three O O O s.twist t.twist := by
  rotates l using [Panel.twist] [h.err]

theorem fixup : l.three O O O s.fixup t.fixup := by
  rotates l using [Panel.fixup] [h.face, h.twist]

theorem L : l.three O O O s.L t.L := by
  rotates l using [Panel.L] [h.lead, h.fixup]

theorem rawW : l.two O O s.rawW t.rawW := by
  rotates l using [Panel.rawW] [h.L, h.low, σ (l := l), q (l := l)]

theorem W : l.two O O s.W t.W := by
  rotates l using [↓Panel.W, Panel.divide] [cosecant (l := l),h.rho_two h.rawW]

theorem raised : l.two O N s.raised t.raised := by
  rotates l using [Panel.raised] [h.aligned.inv, h.aligned.E]

theorem colX : l.two O N s.colX t.colX := by
  rotates l using [Panel.colX] [h.a, X (l := l), h.low, h.raised]

theorem colU : l.two O N s.colU t.colU := by
  rotates l using [Panel.colU] [h.a, U (l := l), h.W, h.raised]

theorem colE : l.three O O N s.colE t.colE := by
  rotates l using [Panel.colE] [h.low, U (l := l), h.W, X (l := l), h.L, h.raised]

theorem wedge : l.three O N N s.wedge t.wedge := by
  rotates l using [Panel.wedge] [h.colX, h.colU, h.colE, U (l := l), X (l := l), h.raised]

theorem A : l.three O N N s.A t.A := by
  rotates l using [Panel.A] [h.wedge, form (l := l)]

theorem div : l.two N N s.div t.div := by
  rotates l using [Panel.div] [h.upper,h.aligned.B h.A]

theorem ink : l.two N N s.ink t.ink := h.rho_ink (h.rho_ink (h.rho_ink h.div))

end Match
end Link

/-! ## Descending to a rotor -/

variable [AxK.Theory] [ArcTheory] [ElemTheory]

namespace Panel

def readout (s : Panel) (p : s.site.Point) : Paint K × Sq 5 K :=
  (fun i => Matrix.of (fun a c => p.ev (s.A i a c)),
    Matrix.of (fun a c => p.ev (s.ink a c)))

theorem rotate {s t : Panel} (R : Rigid) (o : s.Obj) (q : t.Obj) (x : KV 4)
    (hx : x ∈ s.site.discAt o) (hy : R.φ x ∈ t.site.discAt q)
    (d : s.d = t.d) (e : ∀ y ∈ s.site.discAt o, s.g o y = R.cloth (t.g q (R.φ y))) :
    s.readout ⟨o,x,hx⟩ = Prod.map R.paint R.ink (t.readout ⟨q,_,hy⟩) := by
  let l : Link s.site t.site :=
    { R, x, a := o, b := q, r := max s.r t.r
      here := (disc_anti (le_max_left ..)).trans (disc_subset hx)
      there := fun _ hz => disc_subset hy (R.mapsTo_φ _ _ (disc_anti (le_max_right ..) hz)) }
  have g : High t.r (z x) := R.z_φ x ▸ Edge.high' hy
  have hi : High (max s.r t.r) (z x) := by
    rcases max_choice s.r t.r with f|f
    · rw [f]; exact Edge.high' hx
    · rw [f]; exact g
  have h : l.Match := ⟨d, hi, fun p => e _ (l.here p.2)⟩
  rw [Prod.map_apply]
  ext
  · simp only [Link.paint_rule]
    exact h.A l.center _ _ _
  · simp only [Link.ink_rule]
    exact h.ink l.center _ _

def value (d : Drum K) (g : Cloth) (x : KV 4) : Paint K × Sq 5 K :=
  Classical.epsilon (fun a => ∃ (s : Panel) (p : s.site.Point),
    d = s.d ∧ g = s.g p.obj ∧ x = p.x ∧ a = s.readout p)

def machine : Rotor := fun d g =>
  ⟨fun x => (value d g x).1, fun x => (value d g x).2⟩

omit [Zoom] [AxK.Theory] [ArcTheory] [ElemTheory] in
private theorem unique {Y : Type} [Nonempty Y] {p : Y → Prop} {y} (h : p y)
    (g : ∀ a, p a → a = y) : Classical.epsilon p = y :=
  g _ (Classical.epsilon_spec ⟨_,h⟩)

theorem value_eq (s : Panel) (p : s.site.Point) :
    value s.d (s.g p.obj) p.x = s.readout p := by
  unfold value
  apply unique ⟨s,p,rfl,rfl,rfl,rfl⟩
  rintro _ ⟨t,⟨o,x,hx⟩,d,g,e,rfl⟩
  dsimp at g e
  subst x
  have hy : (1 : Rigid).φ p.x ∈ t.site.discAt o := by simpa using hx
  have f := rotate 1 _ _ _ p.mem hy d (by simp [g])
  rw [Prod.map_apply,Rigid.paint_one,Rigid.ink_one] at f
  simpa using f.symm

variable (s : Panel)

theorem ev_A (p : s.site.Point) (i a c) :
    p.ev (s.A i a c) = (machine s.d (s.g p.obj)).A p.x i a c :=
  congrArg (fun y => y.1 i a c) (s.value_eq p).symm

theorem ev_ink (p : s.site.Point) (a c) :
    p.ev (s.ink a c) = (machine s.d (s.g p.obj)).ink p.x a c :=
  congrArg (fun y => y.2 a c) (s.value_eq p).symm

variable [ZoomTheory]

def song : Score s.site where
  toGround := s.b
  paint o := (machine s.d (s.g o)).A
  dye o := (machine s.d (s.g o)).ink
  A := s.A
  ink := s.ink
  τ := s.τ
  u := s.upper
  paint_eq := s.ev_A
  dye_eq := s.ev_ink
  mul i j := by
    have e (i k) : s.b.metric s.A i k = s.m i k := s.metric_eq ..
    simp only [e]
    exact s.mul_upper ..

theorem song_g (i j) : s.song.g i j = s.m i j := s.metric_eq ..

theorem song_show : s.song.Shows (fun o => cubic s.d (s.g o)) := s.ev_τ

theorem letter_eq (i a) : s.letter i a = s.song.ℓ i a := by
  change _ = ∑ j, ∑ k, s.b.E j a * s.b.inv j k * (3 * ½ * s.τ k i)
  tensor_linear over ℚ unfolding [letter,raised] [s.b.inv_sym]

theorem prepared : s.song.Prepared where
  skilled := ⟨s.anti_A⟩
  t_sym i j := Along.of_eq (congrArg (3 * ½ * ·) (s.τ_sym i j))
  t_n i := by
    change ∑ j, 3 * ½ * s.τ i j * s.b.n j =ₑ 0
    edge_linear [s.τ_n]
  A := s.edge_A
  slope i a c := by
    have e := s.slope_A i a c
    simp only [s.letter_eq] at e
    exact e

theorem free : s.song.TorsionFree where
  toSkilled := s.prepared.skilled
  tor i j a := by
    have e : s.song.Dvec i (s.song.e j) a = s.song.Dvec j (s.song.e i) a :=
      s.curl i j a
    rw [s.song.tor_eq, Studio.II, Studio.II, e]
    simp only [s.song.Γ_sym _ i j, sub_self]

theorem radial (h : s.FG) : s.song.Radial where
  toPrepared := s.prepared
  metric i j := by rw [s.song_g]; exact s.ord_h ..
  radial := h.rad_radialA

omit [ZoomTheory] in
theorem blank (h : ∀ o, s.g o = s.d.blank) : s.A = 0 ∧ s.ink = 0 := by
  have mh (i j) : s.h i j = 0 := Site.ext (fun p => by
    erw [Panel.h,p.sub,s.ev_m,h,s.b.ev_blank,p.zero,sub_eq_zero]; rfl)
  have hp (i j) : s.highPart i j = 0 := by simp [highPart,mh]
  have r (i j) : s.rise i j = 0 := by
    apply Site.ext
    intro p
    have u : p.pix s.highPart = 0 := by ext; simp [Point.pix,hp]
    have e := s.pix_rise p
    rw [u,Root.zero] at e
    rw [p.zero]
    exact congrArg (· i j) e
  have l (i j) : s.low i j = 0 := by simp [low,r]
  have d (i j k) : s.dLow i j k = 0 := by simp [dLow,l,diff_zero]
  have divide : s.divide 0 = 0 := by simpa using s.divide_mul 0
  have ac (i) : s.a i = 0 := by simp [a,radialLow,l,divide]
  have t (i j k) : s.twist i j k = 0 := by simp [twist,err,excess,ac,r]
  have e (i j k) : s.L i j k = 0 := by simp [L,lead,d,fixup,t]
  have w (i j) : s.W i j = 0 := by simp [W,rawW,e,l,divide]
  have v (i a c) : s.wedge i a c = 0 := by simp [wedge,colX,colU,colE,w,l,e,ac]
  have g (i a c) : s.A i a c = 0 := by simp [A,v]
  have f (a c) : s.div a c = 0 := by simp [div,Ground.B,g,diff_zero]
  have z : rho (0 : s.site.R) = 0 := by simpa using s.b.rho_depth 0
  constructor
  · funext i a c; exact g ..
  · funext a c; rw [ink,f,z,z,z]; rfl

def origin (o : s.Obj) : s.site.Point := ⟨o,s.center o,mem_disc_self⟩

theorem song_metric : s.song.dynamic.Shows s.g := by
  intro p i j
  change p.ev (s.song.g i j) = _
  rw [s.song_g, s.ev_m]

theorem made (o) :
    (machine s.d (s.g o)).Made s.d (s.g o) s.r (s.center o) := by
  let p := s.origin o
  exact
    { A := s.song.hol_A o
      ink := s.song.hol_ink o
      sound := s.song.sound p s.prepared.skilled
      g_eq := by
        ext i j
        exact (s.song.ev_g p i j).symm.trans (s.song_metric p i j)
      zero := by
        intro h
        ext i a c
        exact (s.ev_A p i a c).symm.trans ((s.edge_A i a c p h).trans p.zero)
      slope := by
        intro h
        ext i a c
        exact (s.song.Nd_A p i a c).symm.trans
          ((s.prepared.slope i a c p h).trans (s.song_show.β p ..))
      det := s.shows.det p
      cubic_hol := hol2 (S := s.site) (fun o => cubic s.d (s.g o)) s.ev_τ o
      cubic_symm := Matrix.IsSymm.ext (fun i j =>
        (s.ev_τ p _ _).symm.trans ((congrArg p.ev (s.τ_sym j i)).trans (s.ev_τ p _ _))) }

namespace machine

omit [ZoomTheory]
variable {d : Drum K} {g g' : Cloth} {p r : ℝ} {x : KV 4}

theorem empty (h : Canvas d d.blank r x) :
    (machine d d.blank).A x = 0 ∧ (machine d d.blank).ink x = 0 := by
  let s := one h
  have z := s.blank (fun _ => rfl)
  have e := s.value_eq (s.origin ())
  simp only [readout,z.1,z.2,Pi.zero_apply,Point.zero] at e
  exact Prod.mk.inj e

theorem rigid (R : Rigid) (h : Canvas d g r x) (h' : Canvas d g' r (R.φ x))
    (e : ∀ y ∈ disc r x, g y = R.cloth (g' (R.φ y))) :
    (machine d g).A x = R.paint ((machine d g').A (R.φ x)) ∧
    (machine d g).ink x = R.ink ((machine d g').ink (R.φ x)) := by
  have a := rotate (s := one h) (t := one h') R () () x
    ((one h).origin ()).mem ((one h').origin ()).mem rfl e
  rw [← value_eq, ← value_eq] at a
  exact Prod.mk.inj a

theorem change (h : Canvas d g r x) (h' : Canvas d g' r x)
    (hc : ∀ y ∈ disc r x, Price p (g y - g' y)) :
    Price (p - 2*r) ((machine d g).A x - (machine d g').A x) ∧
    Price (p - 6*r) ((machine d g).ink x - (machine d g').ink x) := by
  let s : Panel := ⟨Bool,r,d,(cond · g g'),fun _ => x,by rintro (_|_); exact h'; exact h⟩
  have e {n u} (a : s.scale.cost n u) :=
    s.change_cost (o := true) (o' := false) rfl hc a x mem_disc_self mem_disc_self
  constructor
  · intro i a c
    have f := e (s.scale_A i a c)
    rw [ev_A,ev_A,fee,Int.cast_ofNat] at f
    exact f
  · intro a c
    have f := e (s.scale_ink a c)
    rw [ev_ink,ev_ink,fee,Int.cast_ofNat] at f
    exact f

variable {X : Type} {U : Set X} {T : Thread U}

theorem family (s : Panel) {o : X → s.Obj} (h : s.Tube T o)
    (hx : ∀ i, T.ok (fun a => s.center (o a) i)) :
    (∀ i b c, T.ok (fun a => (machine s.d (s.g (o a))).A (s.center (o a)) i b c)) ∧
    (∀ b c, T.ok (fun a => (machine s.d (s.g (o a))).ink (s.center (o a)) b c)) := by
  let y : s.Spot T o := ⟨_,fun _ => mem_disc_self,hx⟩
  exact ⟨fun i b c => T.congr (h.ok (s.scale_A i b c) y) (fun _ _ => s.ev_A _ _ _ _),
    fun b c => T.congr (h.ok (s.scale_ink b c) y) (fun _ _ => s.ev_ink _ _ _)⟩

omit [Zoom] [AxK.Theory] [ArcTheory] [ElemTheory] in
private theorem retract (h : U.Nonempty) : ∃ k : X → U, ∀ a ∈ U, (k a).val = a := by
  classical
  exact ⟨fun a => if g : a ∈ U then ⟨a,g⟩ else ⟨_,h.some_mem⟩, fun _ ha => by simp [ha]⟩

theorem arc {g : K → Cloth} {x : K → KV 4}
    (h : ∀ a ∈ delta, Canvas d (g a) r (x a)) (hx : Arc x)
    (hg : ∀ v, High r v → Arc (fun a => g a (x a + v))) :
    Arc (fun a => (machine d (g a)).A (x a)) ∧ Arc (fun a => (machine d (g a)).ink (x a)) := by
  let s : Panel := ⟨delta,r,d,fun a => g a,fun a => x a, fun a => h a a.2⟩
  obtain ⟨o,e⟩ := retract (show (@delta _).Nonempty from ⟨_,zero_mem_delta⟩)
  have f {Y : Type} (u : K → Y) : delta.EqOn u (fun a => u (o a)) :=
    fun a ha => congrArg u (e a ha).symm
  have a : Arc (fun t => s.center (o t)) := hx.congr (f x)
  have b : s.Tube Thread.arc o := arc_tube a (fun v hv => (hg v hv).congr (f _))
  obtain ⟨ha,hb⟩ := family s b a
  exact ⟨(show Arc _ from ha).congr (f _).symm, (show Arc _ from hb).congr (f _).symm⟩

theorem lifts {I R : Type} [Reps I R] {g : I → Cloth} {U : Set (I × KV 4)}
    (h : ∀ a ∈ U, Canvas d (g a.1) r a.2)
    (hu : ∀ a ∈ U, ∀ y ∈ disc r a.2, (a.1,y) ∈ U)
    (hg : LiftsOn (fun a => g a.1 a.2) U) :
    LiftsOn (fun a => (machine d (g a.1)).A a.2) U ∧
    LiftsOn (fun a => (machine d (g a.1)).ink a.2) U := by
  by_cases n : U.Nonempty
  swap
  · constructor <;> exact (LiftsOn.const 0).congr (fun _ ha => (n ⟨_,ha⟩).elim)
  let s : Panel := ⟨U,r,d,fun a => g a.val.1,fun a => a.val.2,fun a => h a a.2⟩
  obtain ⟨o,e⟩ := retract n
  have f {Y : Type} (u : (I × KV 4) → Y) : U.EqOn u (fun a => u (o a)) :=
    fun a ha => congrArg u (e a ha).symm
  have k : LiftsOn (fun a => (o a).val) U := LiftsOn.id.congr (f _)
  have b : s.Tube (Thread.lift U) o :=
    lift_tube (h _ n.some_mem).framed (fun _ m l => hg.comp (k.fst.pair l)
      (fun a ha => hu _ (o a).prop _ (m a ha)))
  obtain ⟨ha,hb⟩ := family s b k.snd.apply
  constructor
  · exact (LiftsOn.pi (fun i => .matrix (ha i))).congr
      (f (fun a => (machine d (g a.1)).A a.2)).symm
  · exact (LiftsOn.matrix hb).congr (f (fun a => (machine d (g a.1)).ink a.2)).symm

end machine

end Panel

end

/-!
## Charges on recollecting the bundle

The torsion has been killed. Now the Gauss contraction prices
⟨v,E⟩ and the Ward identity prices the E/E block of the Yang residual.
Pair against the fixed frame (to track costs even when the moving-frame
shift is expensive); use the parallel sixth vector to get remaining
components by removable division.

Next use an order-two radial identity from Edge. Under FG5,
the first two normal coefficients of gauge are controlled by Yang;
higher ones have already been killed in choosing the ink. Thus gauge, and
hence wave, have controlled price.

This completes the proof of RotorTheory.
-/

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

namespace Panel

variable [AxK.Theory] [ArcTheory] [ElemTheory] [ZoomTheory] (s : Panel)

def J := s.song.J
def v := s.song.v

theorem v_eq (i a) : s.v i a = -∑ c, s.J i a c * s.b.X c := s.free.v_eq ..

theorem anti_J (i a c) : anti[s.b; s.J i; a,c] := s.free.toSkilled.J ..

theorem anti_connection (i a c) : anti[s.b; s.connection i; a,c] := s.free.toSkilled.conn ..

def vx (i) := ip[s.b; s.v i,s.b.X]
def vu (i) := ip[s.b; s.v i,s.b.U]
def ve (i j) := ip[s.b; s.v i,s.frame j]
def vE (i j) := ip[s.b; s.v i,s.b.E j]

theorem vx_zero (i) : s.vx i = 0 := by
  tensor_linear over ℚ [formula% s.vx, s.v_eq, s.anti_J, s.b.η_sym]

theorem ve_eq (i j) : s.ve i j = ∑ k, s.face j k * s.vE i k := by
  tensor_linear over ℚ [formula% s.ve, s.frame_eq, formula% s.vE, formula% s.vx => [1], s.vx_zero]

theorem vE_eq (i j) : s.vE i j = ∑ k, s.back j k * s.ve i k := by
  tensor_linear over ℚ [s.ve_eq, s.back_face]

theorem vu_eq (i) : s.b.Ω * s.vu i = -∑ j, ∑ k, s.b.inv j k * s.b.q k * s.vE i j := by
  tensor_linear over ℚ
    [formula% s.vu, formula% s.vE, s.b.splitFrame6 => [1], formula% s.vx => [1], s.vx_zero]

theorem v_expand (i a) :
    s.v i a = s.vu i * s.b.X a +
      ∑ j, ∑ k, s.b.inv j k * s.vE i j * s.b.E k a := by
  tensor_linear over ℚ
    [s.b.expand (s.v i) 0, formula% s.vx => [1], s.vx_zero, formula% s.vu, formula% s.vE]

def curlV (i j a) :=
  ∂[i] (s.v j a) - ∂[j] (s.v i a) +
    ∑ c, (s.connection i a c * s.v j c - s.connection j a c * s.v i c)

theorem curlV_eq (i j a) : s.song.dv i j a = s.curlV i j a := by
  unfold curlV connection v
  change _ = ∂[i] (s.song.v j a) - ∂[j] (s.song.v i a) +
    ∑ c, (s.song.conn i a c * s.song.v j c - s.song.conn j a c * s.song.v i c)
  rw [s.song.dv_plain]
  unfold Studio.action₁ Studio.action
  tensor_linear over ℚ [s.song.Γ_sym]

def cross (i j k) :=
  -s.m i k * s.vu j +
    (∑ l, ∑ r, s.tang i k l * s.b.inv l r * s.vE j r) +
    ∑ l, s.b.lc l i k * s.ve j l

def DV (i j k) := ip[s.b; s.curlV i j,s.frame k]

theorem cross_eq (i j k) :
    s.cross i j k =
      ip[s.b; s.v j,(fun a => ∂[i] (s.frame k a) +
        ∑ c, s.connection i a c * s.frame k c)] := by
  tensor_linear over ℚ
    [s.D_frame, formula% s.cross, formula% s.raised, formula% s.vx => [1], s.vx_zero, formula% s.vu,
     formula% s.vE, formula% s.ve]

theorem DV_eq (i j k) :
    s.DV i j k = ∂[i] (s.ve j k) - ∂[j] (s.ve i k) - (s.cross i j k - s.cross j i k) := by
  tensor_linear over ℚ
    [formula% s.DV, formula% s.curlV, dd% formula% s.ve, s.cross_eq, s.anti_connection, s.b.η_sym,
     s.b.d_η]

def Je (i j a) := ∑ c, s.J i a c * s.frame j c
def Jee (i j k) := ip[s.b; s.Je i j,s.frame k]

theorem ward (i j a) : s.Je i j a - s.Je j i a = -s.curlV i j a := by
  rw [← s.curlV_eq]
  exact s.free.ward_eq ..

theorem Jee_alt (i j k) : s.Jee i j k = -s.Jee i k j := by
  tensor_linear over ℚ [formula% s.Jee, formula% s.Je, s.anti_J, s.b.η_sym]

theorem ward_pair (i j k) : s.Jee i j k - s.Jee j i k = -s.DV i j k := by
  tensor_linear over ℚ [formula% s.Jee, formula% s.DV, s.ward]

theorem Jee_eq (i j k) : s.Jee i j k = -(½ * (s.DV i j k - s.DV j k i + s.DV k i j)) := by
  tensor_linear over ℚ [s.ward_pair => [0,2], s.Jee_alt]

def JE (i j a) := ∑ c, s.J i a c * s.b.E j c
def JEe (i j k) := ip[s.b; s.JE i j,s.frame k]
def JEE (i j k) := ip[s.b; s.JE i j,s.b.E k]
def JEU (i j) := ip[s.b; s.JE i j,s.b.U]
def JU (i a) := ∑ c, s.J i a c * s.b.U c

theorem back_eq_E (j a) : s.b.E j a = ∑ k, s.back j k * (s.frame k a - s.a k * s.b.X a) := by
  tensor_linear over ℚ [s.frame_eq, s.back_face]

theorem JEe_eq (i j k) : s.JEe i j k = ∑ l, s.back j l * (s.Jee i l k + s.a l * s.ve i k) := by
  tensor_linear over ℚ
    [formula% s.JEe, formula% s.Jee, formula% s.ve, formula% s.JE, formula% s.Je, s.back_eq_E,
     s.v_eq]

theorem JEX (i j) : ip[s.b; s.JE i j,s.b.X] = s.vE i j := by
  tensor_linear over ℚ [formula% s.JE, formula% s.vE, s.v_eq, s.anti_J, s.b.η_sym]

theorem JEE_eq (i j k) : s.JEE i j k = ∑ l, s.back k l * (s.JEe i j l - s.a l * s.vE i j) := by
  tensor_linear over ℚ [formula% s.JEE, formula% s.JEe, s.back_eq_E, s.JEX]

theorem JEU_eq (i j) :
    s.b.Ω * s.JEU i j =
      -(s.b.σ * s.vE i j + ∑ k, ∑ l, s.b.inv k l * s.b.q l * s.JEE i j k) := by
  tensor_linear over ℚ [formula% s.JEU, s.b.splitFrame6 => [1], s.JEX, formula% s.JEE]

theorem JE_eq (i j a) :
    s.JE i j a =
      s.JEU i j * s.b.X a + s.vE i j * s.b.U a +
        ∑ k, ∑ l, s.b.inv k l * s.JEE i j k * s.b.E l a := by
  tensor_linear over ℚ [s.b.expand (s.JE i j) 0, formula% s.JEU, formula% s.JEE, s.JEX]

theorem JU_eq (i a) :
    s.JU i a = s.vu i * s.b.U a -
      (∑ j, ∑ k, s.b.inv j k * s.JEU i j * s.b.E k a) := by
  tensor_linear over ℚ
    [formula% s.JU, formula% s.vu, s.b.sk_U (s.J i) (s.anti_J i), s.v_eq, formula% s.JEU,
     formula% s.JE, s.b.η_sym]

theorem J_eq (i a c) :
    s.J i a c =
      ∑ d, s.b.η c d *
        (-s.v i a * s.b.U d + s.JU i a * s.b.X d +
          ∑ j, ∑ k, s.b.inv j k * s.JE i j a * s.b.E k d) := by
  tensor_linear over ℚ [s.b.split_row (s.J i a), s.v_eq, formula% s.JU, formula% s.JE]

/-! ### Yang estimate -/

omit [ZoomTheory] in
theorem scale_tang (i j k) : s.scale.cost 1 (s.tang i j k) := by
  unfold tang
  billing [s.scale_dLow, s.scale_a, s.scale_flat, s.scale_face, s.scale_L]

omit [ZoomTheory] in
theorem scale_connection (i a c) : s.scale.cost 2 (s.connection i a c) := by
  unfold connection
  billing [s.scale_fixed, s.b.fixed_P, s.scale_A]

theorem scale_g (i j) : s.scale.cost 0 (s.song.g i j) :=
  (s.song_g i j).symm ▸ s.scale_m ..

theorem scale_u (i j) : s.scale.cost 0 (s.song.u i j) := s.scale_upper ..

structure Balance (p : ℝ) : Prop where
  ein (i j) : (s.claim p).cost 0 (s.song.ein i j)

namespace Balance

variable {s} {p} (h : s.Balance p)

include h

theorem defect (i j) : (s.claim p).cost 0 (s.song.defect i j) := by
  rw [← s.song.reverse_ein]
  unfold Studio.reverse Studio.contract
  billing [h.ein, s.scale_u, s.scale_g]

theorem fee_ve (i j) : (s.claim p).cost 2 (s.ve i j) := by
  apply s.claim_cancel p 1
  apply s.claim_cancel p 0
  have e : s.song.defect j i = s.b.Ω ^ 2 * -s.ve i j := s.free.defect ..
  rw [show s.b.Ω * (s.b.Ω * s.ve i j) = -s.song.defect j i by rw [e]; ring]
  exact (s.claim p).neg (h.defect _ _)

theorem fee_vE (i j) : (s.claim p).cost 2 (s.vE i j) := by
  rw [s.vE_eq]
  billing [s.scale_back, h.fee_ve]

theorem fee_vu (i) : (s.claim p).cost 3 (s.vu i) := by
  apply s.claim_cancel p 2; rw [s.vu_eq]
  billing [s.scale_fixed, s.b.fixed_inv, s.b.fixed_q, h.fee_vE]

theorem fee_v (i a) : (s.claim p).cost 3 (s.v i a) := by
  rw [s.v_expand]
  billing [s.scale_fixed, s.b.fixed_inv, s.b.fixed_E, s.b.fixed_X, h.fee_vE, h.fee_vu]

theorem fee_cross (i j k) : (s.claim p).cost 3 (s.cross i j k) := by
  unfold cross
  billing [s.scale_fixed, s.b.fixed_inv, s.b.fixed_lc, s.scale_tang, s.scale_m, h.fee_vE,
    h.fee_ve, h.fee_vu]

theorem fee_DV (i j k) : (s.claim p).cost 3 (s.DV i j k) := by
  rw [s.DV_eq]
  billing [s.claim_diff p, h.fee_ve, h.fee_cross]

theorem fee_Jee (i j k) : (s.claim p).cost 3 (s.Jee i j k) := by
  rw [s.Jee_eq]
  billing [h.fee_DV]

theorem fee_JEe (i j k) : (s.claim p).cost 3 (s.JEe i j k) := by
  rw [s.JEe_eq]
  billing [s.scale_back, s.scale_a, h.fee_Jee, h.fee_ve]

theorem fee_JEE (i j k) : (s.claim p).cost 3 (s.JEE i j k) := by
  rw [s.JEE_eq]
  billing [s.scale_back, s.scale_a, h.fee_JEe, h.fee_vE]

theorem fee_JEU (i j) : (s.claim p).cost 4 (s.JEU i j) := by
  apply s.claim_cancel p 3; rw [s.JEU_eq]
  billing [s.scale_fixed, s.b.fixed_σ, s.b.fixed_inv, s.b.fixed_q, h.fee_vE, h.fee_JEE]

theorem fee_JE (i j a) : (s.claim p).cost 4 (s.JE i j a) := by
  rw [s.JE_eq]
  billing [s.scale_fixed, s.b.fixed_inv, s.b.fixed_X, s.b.fixed_U, s.b.fixed_E, h.fee_JEU,
    h.fee_vE, h.fee_JEE]

theorem fee_JU (i a) : (s.claim p).cost 4 (s.JU i a) := by
  rw [s.JU_eq]
  billing [s.scale_fixed, s.b.fixed_inv, s.b.fixed_E, s.b.fixed_U, h.fee_vu, h.fee_JEU]

theorem fee_J (i a c) : (s.claim p).cost 4 (s.J i a c) := by
  rw [s.J_eq]
  billing [s.scale_fixed, s.b.fixed_η, s.b.fixed_X, s.b.fixed_U, s.b.fixed_inv, s.b.fixed_E,
    h.fee_v, h.fee_JU, h.fee_JE]

end Balance

end Panel

/-! ## Radial reconstruction -/

namespace Site

variable [Edge S] [AxK.Theory] {u v : S.R}

theorem Along.trace (h : u =ₑ v) : takeEdge u = takeEdge v :=
  Site.ext fun p => by rw [ev_takeEdge, ev_takeEdge]; exact h _ (Edge.on p.mem)

end Site

namespace Ground

variable [Edge S] [AxK.Theory] [ArcTheory] (b : Ground S)

theorem rho_shift (u v) : rho (u - b.depth * v) = rho u - v := by
  have h : u - b.depth * v =ₑ u := by edge_linear [b.edge_depth v]
  apply b.cancel_depth
  tensor_linear over ℚ [b.rho_eq (u - b.depth * v) => [3], b.rho_eq u, h.trace]

theorem restore {u j} (cut : rho (rho (rho u)) = 0)
    (zero : u =ₑ 0) (h : b.ord.cost (-2) (b.Nd u + j)) :
    u = b.depth * (takeEdge (-j) + b.depth * takeEdge (-(½ * b.Nd j))) := by
  obtain ⟨h₁,h₂⟩ := (b.ord_two _).mp h
  have e₁ : rho u =ₑ -j := by edge_linear [b.rho_edge u, h₁]
  rw [b.Nd_add] at h₂
  have e : b.Nd (b.Nd u) =ₑ 2 * b.Nd (rho u) := by
    simpa only [← b.rho_exact zero, show b.jet 2 u = b.Nd (b.Nd u) from
      (b.jet_succ 1 u).trans (by rw [b.jet_one])] using b.jet2 (rho u)
  have e₂ : rho (rho u) =ₑ -(½ * b.Nd j) := by
    edge_linear [b.rho_edge (rho u), e => [1], h₂]
  calc
    _ = b.depth * rho u := b.rho_exact zero
    _ = _ := by
      rw [b.rho_eq (rho u), e₁.trace, b.rho_eq (rho (rho u)), cut, e₂.trace, mul_zero, add_zero]

omit [ArcTheory] in
theorem anti_trace {M : i5 → i5 → S.R} (h : ∀ a c, anti[b; M; a,c]) (a c) :
    anti[b; (fun i j => takeEdge (M i j)); a,c] := by
  refine Site.ext fun p => ?_
  simpa only [Point.sum, Point.mul, Point.neg, ev_takeEdge, b.ev_η]
    using congrArg p.root.ev (h a c)

theorem anti_rho {M : i5 → i5 → S.R} (h : ∀ a c, anti[b; M; a,c]) (a c) :
    anti[b; (fun i j => rho (M i j)); a,c] := by
  apply b.cancel_depth
  tensor_linear over ℚ [(fun i j => b.rho_eq (M i j)) => [2], h, b.anti_trace h]

end Ground

namespace Panel

variable [AxK.Theory] [ArcTheory] [ElemTheory] [ZoomTheory] (s : Panel)

def C := s.song.C
def wave := s.song.W

theorem anti_ink (a c) : anti[s.b; s.ink; a,c] :=
  s.b.anti_rho (s.b.anti_rho (s.b.anti_rho s.prepared.skilled.div)) a c

theorem C_eq (a c) : s.C a c = s.div a c - s.b.depth ^ 3 * s.ink a c := by
  rw [← s.b.sk_id s.anti_ink a c]
  rfl

theorem cut_C (a c) : rho (rho (rho (s.C a c))) = 0 := by
  rw [s.C_eq, pow_succ, pow_two, mul_assoc, mul_assoc, s.b.rho_shift,
    s.b.rho_shift, s.b.rho_shift, ink, sub_self]

def Jn (a c) := ∑ i, s.b.n i * s.J i a c

theorem C_small (f : s.FG) (a c) :
    s.C a c =
      s.b.depth * (takeEdge (-s.Jn a c) +
        s.b.depth * takeEdge (-(½ * s.b.Nd (s.Jn a c)))) :=
  s.b.restore (s.cut_C a c) (s.prepared.C a c) ((s.radial f).gauge ..)

theorem wave_eq (i a c) :
    s.wave i a c = s.J i a c + (∂[i] (s.C a c) + br[s.connection i,s.C; a,c]) := rfl

/-! ## Final estimates -/

local notation "⅔" => algebraMap ℚ _ (2/3)

def trEcho :=
  ⅔ * ∑ i, s.b.n i * ip[s.b; (fun a => ∑ c, s.J i a c * s.b.X c),s.b.U]

def divEcho (k) :=
  ⅔ * (-∑ i, s.b.n i * ip[s.b; (fun a => ∑ c, s.J i a c * s.b.E k c),s.b.U])

namespace Balance

variable {s} {p} (h : s.Balance p)

include h

theorem fee_trEcho : (s.claim p).cost 4 (s.trEcho) := by
  unfold trEcho
  billing [s.scale_fixed, s.b.fixed_η, s.b.fixed_n, s.b.fixed_U, s.b.fixed_X, h.fee_J]

theorem fee_divEcho (k) : (s.claim p).cost 4 (s.divEcho k) := by
  unfold divEcho
  billing [s.scale_fixed, s.b.fixed_η, s.b.fixed_n, s.b.fixed_U, s.b.fixed_E, h.fee_J]

theorem fee_Jn (a c) : (s.claim p).cost 4 (s.Jn a c) := by
  unfold Jn
  billing [s.scale_fixed, s.b.fixed_n, h.fee_J]

section

variable (f : s.FG)

include f

theorem fee_C (a c) : (s.claim p).cost 3 (s.C a c) := by
  rw [s.C_small f]; unfold Ground.Nd
  billing [s.scale_depth, s.claim_edge p, s.scale_fixed, s.b.fixed_n, s.claim_diff p, h.fee_Jn]

theorem fee_wave (i a c) : (s.claim p).cost 5 (s.wave i a c) := by
  rw [s.wave_eq]
  billing [s.scale_connection, h.fee_J, h.fee_C f, s.claim_diff p]

end

end Balance

theorem trEcho_spec {p : s.site.Point} (hp : z p.x = 0) :
    p.ev s.trEcho = s.d.wallTrace (cubic s.d (s.g p.obj)) p.x := by
  rw [trEcho, p.mul, p.coeff]
  change _ * p.ev (∑ i, s.song.n i *
    ip[s.song; (fun a => ∑ c, s.song.J i a c * s.song.X c),s.song.U]) =
    (s.song.d p.obj).wallTrace _ _
  rw [← s.prepared.trace_J p hp, s.song_show.trace]
  rw [map_div₀, map_ofNat, map_ofNat]
  ring

theorem divEcho_spec {p : s.site.Point} (hp : z p.x = 0) (k) :
    p.ev (s.divEcho k) = s.d.wallDiv (cubic s.d (s.g p.obj)) p.x k := by
  rw [divEcho, p.mul, p.coeff]
  change _ * p.ev (-∑ i, s.song.n i *
    ip[s.song; (fun a => ∑ c, s.song.J i a c * s.song.E k c),s.song.U]) =
    (s.song.d p.obj).wallDiv _ _ _
  rw [← s.prepared.div_J k p hp, s.song_show.div]
  rw [map_div₀, map_ofNat, map_ofNat]
  ring

namespace Balance

variable {s} {p} (h : s.Balance p)
include h

theorem yang (q : s.site.Point) :
    Price (p - 4*s.r) ((s.song.kit q.obj).yang q.x) := by
  intro i a c
  rw [← s.song.ev_J]
  simpa only [fee, Int.cast_ofNat] using! h.fee_J i a c q

theorem tone (q : s.site.Point) :
    Price (p - 4*s.r) ((s.song.kit q.obj).tone q.x) := by
  constructor
  · intro i j a
    rw [← s.song.ev_tor, s.free.tor, q.zero]
    exact .zero
  · intro i a
    rw [← s.song.ev_v]
    have m := (s.claim p).mono (h.fee_v i a) (show (3 : ℤ) ≤ 4 by decide)
    simpa only [fee, Int.cast_ofNat] using! m q

theorem gauge (f : s.FG) (q : s.site.Point) :
    Price (p - 3*s.r) ((s.song.kit q.obj).gauge q.x) := by
  intro a c
  rw [← s.song.ev_C]
  simpa only [fee, Int.cast_ofNat] using! h.fee_C f a c q

theorem wave (f : s.FG) (q : s.site.Point) :
    Price (p - 5*s.r) ((s.song.kit q.obj).wave q.x) := by
  intro i a c
  rw [← s.song.ev_W]
  simpa only [fee, Int.cast_ofNat] using! h.fee_wave f i a c q

theorem paid (o : s.Obj) (g : FG5 s.d (s.g o) s.r (s.center o) → s.FG) :
    (machine s.d (s.g o)).Paid s.d (s.g o) s.r (s.center o) p where
  trace e := by
    have k := h.fee_trEcho (s.origin o)
    rw [s.trEcho_spec e] at k
    simpa only [fee, Int.cast_ofNat] using! k
  div e i := by
    have k := h.fee_divEcho i (s.origin o)
    rw [s.divEcho_spec e] at k
    simpa only [fee, Int.cast_ofNat] using! k
  yang := h.yang (s.origin o)
  tone := h.tone (s.origin o)
  gauge e := h.gauge (g e) (s.origin o)
  wave e := h.wave (g e) (s.origin o)

end Balance

variable [WAction.Theory]

theorem balance {p} (h : ∀ q : s.site.Point, Price p (WAction.B omega (s.g q.obj) q.x)) :
    s.Balance p where
  ein i j q := by
    rw [s.fee_zero, s.song.ev_ein s.song_metric]
    exact h q i j

theorem laws : RotorLaws machine where
  made h := (one h).made ()
  paid h hp := ((one h).balance (fun q => hp q.x q.mem)).paid () (fun e _ => e)
  blank := machine.empty
  price_sub := machine.change
  rigid R := machine.rigid R
  arc := machine.arc
  lifts := machine.lifts

omit [Zoom] in
theorem rotorProvider : RotorTheory where
  build := ⟨machine, laws⟩

end Panel

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Drums.Panel.rotorProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
