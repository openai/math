module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal

/-!
# Interior identities for the compact Einstein operators

Interface. Includes, besides their relation to the physical operators
and their covariance properties, two sorts of divergence identities:

* The Bianchi identity and its descendants for variations through
  cubic order, given vanishing of lower orders.
* The Green identity (formal symmetry) for the linearization of
  `S`, as well as its higher variations, **without** imposing
  vanishing at lower orders. The density in the divergence can be
  chosen to be the presymplectic current (the exterior derivative
  of the boundary term), respectively its higher variations.

These are local statements, primarily in the interior. Relevant to
the variational formulas, Ward identities and gauge independence in
the reflecting problem (ADS qecho, qscreen, qres).

Use `[WAction.Theory]`. For instance under the hypotheses below,

* `have int := Theory.interior hd hz hg hn`
* `int.bianchiB.base`, `int.bianchiB.third`, etc.
* `(int.ward hμ).div_d2W`
* `(int.motion hμ hX ha hrate).lie_d2T`

Here `hd` is dimension four, `hz` smoothness of the defining function,
`hg` the metric predicate (`EE.Spot.IsMetricAt`), `hn` nonvanishing
of the defining function at the point, `hμ` volume compatibility
(`EE.Spot.IsVolumeAt`). The metric is symmetric in a **neighborhood**;
the variations used in many statements are similarly symmetric
(`SymAt`). For the coordinate change statements see
`Theory.covariant`, and for the Lie identities see `Interior.motion`.

Other algebraic, smoothness and variation lemmas in `Action.Local`
are available independently of `Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Cal Ext
open Ext.EE.Spot
open scoped Matrix

section

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
  [Field F] [Streets F] [Spots F F]
  [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]

local notation "Sp" => (ι → F)
local notation "Vec" => (ι → E)
local notation "Mat" => Matrix ι ι E
local notation "Ten" => Tensor ι F E

section Ops

/-- Ordinary coordinate divergence. -/
def div (V : Sp → Vec) (x : Sp) : E :=
  ∑ i, D i (fun y => V y i) x

variable (z : (ι → F) → F)

/-- Compact divergence for a physical current `z⁻³ V`. -/
def divW (V : Sp → Vec) (x : Sp) : E :=
  z x • div V x - 3 * (dz E z x ⬝ᵥ V x)

/-- Covariant source compatibility. -/
def BalanceC (g : Ten) (x : Sp) (H : Ten) : Prop :=
  divC z g H x = (4 : E) • (H x *ᵥ ((g x)⁻¹ *ᵥ dz E z x))

/-- Density source compatibility. -/
def BalanceB (g : Ten) (x : Sp) (H : Ten) : Prop :=
  divB z g H x = (4 : E) • (H x *ᵥ dz E z x)

/-- Hessian of the defining function. -/
def hessZ (g : Ten) (x : Sp) : Mat :=
  Matrix.of fun i j => ddz E z x i j - ∑ k, christ g x k i j * dz E z x k

end Ops

/-! ## Packages of identities -/

/-- A family of conservation laws, through cubic order when lower
orders vanish. Notation as for `p3T`. -/
structure Conservation (z : Sp → F) (μ : Sp → E) (g : Ten) (x : Sp)
    (o : Kind) (P : Ten → Prop) : Prop where
  base : P (T o z μ g)
  first {h} (hh : SymAt h x) :
    T o z μ g =ᶠ[hood x] 0 →
    P (dT o z μ g h)
  second {h k c} (hh : SymAt h x) (hk : SymAt k x) (hc : SymAt c x) :
    T o z μ g =ᶠ[hood x] 0 →
    dT o z μ g h =ᶠ[hood x] 0 →
    dT o z μ g k =ᶠ[hood x] 0 →
    P (p2T o z μ g h k c)
  third {h k l a b c}
      (hh : SymAt h x) (hk : SymAt k x) (hl : SymAt l x)
      (ha : SymAt a x) (hb : SymAt b x) (hc : SymAt c x) :
    T o z μ g =ᶠ[hood x] 0 →
    dT o z μ g h =ᶠ[hood x] 0 →
    dT o z μ g k =ᶠ[hood x] 0 →
    dT o z μ g l =ᶠ[hood x] 0 →
    p2T o z μ g h k c =ᶠ[hood x] 0 →
    p2T o z μ g h l b =ᶠ[hood x] 0 →
    p2T o z μ g k l a =ᶠ[hood x] 0 →
    P (p3T o z μ g h k l a b c)

structure WardLaws (z : Sp → F) (μ : Sp → E) (g : Ten) (x : Sp) : Prop where
  div_W {h k} (hh : SymAt h x) (hk : SymAt k x) :
    divW z (W z μ g h k) x =
      EE.pair (dS z μ g k x) (h x) - EE.pair (dS z μ g h x) (k x)
  div_dW {l h k} (hl : SymAt l x) (hh : SymAt h x) (hk : SymAt k x) :
    divW z (dW z μ g l h k) x =
      EE.pair (d2S z μ g l k x) (h x) - EE.pair (d2S z μ g l h x) (k x)
  div_d2W {l m h k} (hl : SymAt l x) (hm : SymAt m x) (hh : SymAt h x) (hk : SymAt k x) :
    divW z (d2W z μ g l m h k) x =
      EE.pair (d3S z μ g l m k x) (h x) - EE.pair (d3S z μ g l m h x) (k x)

/-- Infinitesimal covariance, and some related pairing identities. -/
structure MotionLaws (z : Sp → F) (μ : Sp → E) (g : Ten) (x : Sp)
    (X : Sp → Vec) (a : Sp → E) : Prop where
  lie_T (o) :
    wLie o X a (T o z μ g) x =
      dT o z μ g (wLie .ric X a g) x
  lie_dT (o) {h} (hh : SymAt h x) :
    wLie o X a (dT o z μ g h) x =
      d2T o z μ g (wLie .ric X a g) h x +
      dT o z μ g (wLie .ric X a h) x
  lie_d2T (o) {h k} (hh : SymAt h x) (hk : SymAt k x) :
    wLie o X a (d2T o z μ g h k) x =
      d3T o z μ g (wLie .ric X a g) h k x +
      d2T o z μ g (wLie .ric X a h) k x +
      d2T o z μ g h (wLie .ric X a k) x
  lie_d3T (o) {h k l} (hh : SymAt h x) (hk : SymAt k x) (hl : SymAt l x)
      (hX : wLie .ric X a g =ᶠ[hood x] 0) :
    wLie o X a (d3T o z μ g h k l) x =
      d3T o z μ g (wLie .ric X a h) k l x +
      d3T o z μ g h (wLie .ric X a k) l x +
      d3T o z μ g h k (wLie .ric X a l) x
  gauge_pair {H} (hH : SymAt H x) (he : divB z g H x = 0) :
    EE.pair (H x) (wLie .ric X a g x) =
      2 * div (fun y => H y *ᵥ (g y *ᵥ X y)) x
  transport_pair {H h : Ten} (hH : niceM H x) (hh : niceM h x) :
    EE.pair (wLie .den X a H x) (h x) + EE.pair (H x) (wLie .ric X a h x) =
      div (fun y => EE.pair (H y) (h y) • X y) x - 4 * a x * EE.pair (H x) (h x)

/-- Statements requiring no nonvanishing assumption on `z`. -/
structure Regular (z : Sp → F) (g : Ten) (x : Sp) : Prop where
  N_conformal :
    N z g x =
      (z x)^2 • ricci g x +
      (2 * z x) • hessZ z g x +
      (z x • EE.pair (g x)⁻¹ (hessZ z g x) +
        3 * (1 - dz E z x ⬝ᵥ ((g x)⁻¹ *ᵥ dz E z x))) • g x
  symm_T (o μ) : (T o z μ g x).IsSymm
  symm_dT (o μ) {h} (hh : SymAt h x) :
    (dT o z μ g h x).IsSymm
  symm_d2T (o μ) {h k} (hh : SymAt h x) (hk : SymAt k x) :
    (d2T o z μ g h k x).IsSymm
  symm_d3T (o μ) {h k l} (hh : SymAt h x) (hk : SymAt k x) (hl : SymAt l x) :
    (d3T o z μ g h k l x).IsSymm
  divB_raise {μ} (hμ : IsVolumeAt g μ x) {H} (hH : SymAt H x) :
    divB z g (fun y => μ y • EE.raise (g y)⁻¹ (H y)) x =
      μ x • ((g x)⁻¹ *ᵥ divC z g H x)
  divB_pow {H} (hH : SymAt H x) (n : ℕ) :
    divB z g (fun y => (z y)^n • H y) x =
      (z x)^n • (divB z g H x + (n : E) • (H x *ᵥ dz E z x))
  divC_pow {H} (hH : SymAt H x) (n : ℕ) :
    divC z g (fun y => (z y)^n • H y) x =
      (z x)^n • (divC z g H x + (n : E) • (H x *ᵥ ((g x)⁻¹ *ᵥ dz E z x)))

structure Interior (z : Sp → F) (g : Ten) (x : Sp) : Prop where
  phys_metric : IsMetricAt (phys z g) x
  phys_volume {μ} (hμ : IsVolumeAt g μ x) :
    IsVolumeAt (phys z g) (physVol z μ) x
  phys_N :
    N z g x = (z x)^2 • (ricci (phys z g) x + (3 : E) • phys z g x)
  phys_B :
    B z g x = (z x)^2 • einstein (-3) (phys z g) x
  phys_S (μ) :
    S z μ g x = (z x)^2 • density (-3) (physVol z μ) (phys z g) x
  phys_dN {h} (hh : niceM h x) :
    dN z g h x = (z x)^2 •
      (linRicci (phys z g) (phys z h) x + (3 : E) • phys z h x)
  phys_dB {h} (hh : niceM h x) :
    dB z g h x = (z x)^2 • linEinstein (-3) (phys z g) (phys z h) x
  phys_dS (μ) {h} (hh : niceM h x) :
    dS z μ g h x =
      (z x)^2 • linDensity (-3) (physVol z μ) (phys z g) (phys z h) x
  phys_J (μ) {h} (hh : niceM h x) :
    J z μ g h x = (z x)^3 • boundary (physVol z μ) (phys z g) (phys z h) x
  phys_W (μ) {h k} (hh : niceM h x) (hk : niceM k x) :
    W z μ g h k x =
      (z x)^3 • green (physVol z μ) (phys z g) (phys z h) (phys z k) x
  bianchiB : Conservation z 0 g x .ein (BalanceC z g x)
  bianchiS {μ} (hμ : IsVolumeAt g μ x) : Conservation z μ g x .den (BalanceB z g x)
  ward {μ} (hμ : IsVolumeAt g μ x) : WardLaws z μ g x
  motion {μ} (hμ : IsVolumeAt g μ x) {X : Sp → Vec} {a : Sp → E}
      (hX : niceV X x) (ha : nice a x)
      (he : ∀ᶠ y in hood x, X y ⬝ᵥ dz E z y = z y • a y) :
    MotionLaws z μ g x X a

/-! ## Coordinate and defining function covariance -/

/-- Jacobian with entries in the tensor coefficient field. -/
def jac (E : Type) [Field E] [Algebra F E] (f : Sp → Sp) (x : Sp) : Matrix ι ι E :=
  (Jac f x).map (algebraMap F E)

section

variable (f : (ι → F) → ι → F) (ρ : (ι → F) → F)

/-- Change of a compact covariant tensor. The new defining function
should be `ρ * (z ∘ f)`. -/
def pull (g : Ten) (x : Sp) : Mat :=
  (ρ x)^2 • ((jac E f x)ᵀ * g (f x) * jac E f x)

/-- Change of a compact operator `T`, etc., at the point.
Here `d` is the factor by which the physical volume density changes,
typically the absolute Jacobian determinant. -/
def pullT (o : Kind) (d : E) (H : Ten) (x : Sp) : Mat :=
  match o with
  | .ric | .ein => pull f ρ H x
  | .den => (ρ x)^2 • (d • ((jac E f x)⁻¹ * H (f x) * ((jac E f x)⁻¹)ᵀ))

/-- Change of a compact current `J` or `W`. -/
def pullJ (d : E) (V : Sp → Vec) (x : Sp) : Vec :=
  (ρ x)^3 • (d • ((jac E f x)⁻¹ *ᵥ V (f x)))

end

structure Covariant (f : Sp → Sp) (ρ z z' : Sp → F) (g : Ten) (x : Sp)
    (μ μ' : Sp → E) (d : E) : Prop where
  T_pull (o) :
    T o z' μ' (pull f ρ g) x = pullT f ρ o d (T o z μ g) x
  dT_pull (o) {h} (hh : SymAt h (f x)) :
    dT o z' μ' (pull f ρ g) (pull f ρ h) x =
      pullT f ρ o d (dT o z μ g h) x
  d2T_pull (o) {h k} (hh : SymAt h (f x)) (hk : SymAt k (f x)) :
    d2T o z' μ' (pull f ρ g) (pull f ρ h) (pull f ρ k) x =
      pullT f ρ o d (d2T o z μ g h k) x
  d3T_pull (o) {h k l}
      (hh : SymAt h (f x)) (hk : SymAt k (f x)) (hl : SymAt l (f x)) :
    d3T o z' μ' (pull f ρ g) (pull f ρ h) (pull f ρ k) (pull f ρ l) x =
      pullT f ρ o d (d3T o z μ g h k l) x
  J_pull {h} (hh : SymAt h (f x)) :
    J z' μ' (pull f ρ g) (pull f ρ h) x =
      pullJ f ρ d (J z μ g h) x
  W_pull {h k} (hh : SymAt h (f x)) (hk : SymAt k (f x)) :
    W z' μ' (pull f ρ g) (pull f ρ h) (pull f ρ k) x =
      pullJ f ρ d (W z μ g h k) x

end

/-! ## Interface -/

class Theory : Prop where
  green_identity {ι F E : Type} [Fintype ι] [DecidableEq ι]
      [Field F] [Streets F] [Spots F F]
      [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]
      [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] [Laws F E]
      (Λ : E) {g h k : Tensor ι F E} {μ} {x} (hg : IsMetricAt g x)
      (hμ : IsVolumeAt g μ x) (hh : SymAt h x) (hk : SymAt k x) :
    div (green μ g h k) x =
      EE.pair (linDensity Λ μ g k x) (h x) -
      EE.pair (linDensity Λ μ g h x) (k x)
  regular {ι F E : Type} [Fintype ι] [DecidableEq ι]
      [Field F] [Streets F] [Spots F F]
      [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]
      [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] [Laws F E]
      {z : (ι → F) → F} {g : Tensor ι F E} {x}
      (hd : Fintype.card ι = 4) (hz : nice z x) (hg : IsMetricAt g x) :
    Regular z g x
  interior {ι F E : Type} [Fintype ι] [DecidableEq ι]
      [Field F] [Streets F] [Spots F F]
      [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]
      [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] [Laws F E]
      {z : (ι → F) → F} {g : Tensor ι F E} {x}
      (hd : Fintype.card ι = 4) (hz : nice z x) (hg : IsMetricAt g x) (hn : z x ≠ 0) :
    Interior z g x
  covariant {ι F E : Type} [Fintype ι] [DecidableEq ι]
      [Field F] [Streets F] [Spots F F]
      [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]
      [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] [Laws F E]
      {f : (ι → F) → ι → F} {ρ z z' : (ι → F) → F} {g : Tensor ι F E} {x}
      (hd : Fintype.card ι = 4) (hf : niceV f x) (hj : (Jac f x).det ≠ 0)
      (hρ : nice ρ x) (hr : ρ x ≠ 0) (hz : nice z (f x)) (hn : z (f x) ≠ 0)
      (he : ∀ᶠ y in hood x, z' y = ρ y * z (f y))
      (hg : IsMetricAt g (f x))
      (μ μ' : (ι → F) → E) (d : E) (hμ : μ' x = (ρ x)^4 • (d * μ (f x))) :
    Covariant f ρ z z' g x μ μ' d

/-! ## Some calculus helpers -/

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
  [Field F] [Streets F] [Spots F F]
  [Field E] [Algebra F E] [Spots F E]
  {z ρ : (ι → F) → F} {g h k : Tensor ι F E} {x : ι → F}
  {f : (ι → F) → ι → F} {X : (ι → F) → ι → E} {a : (ι → F) → E}

omit [Field F] [Spots F F] [Algebra F E] in
theorem SymAt.of_metric (hg : IsMetricAt g x) :
    SymAt g x :=
  ⟨hg.nice, hg.eventually_isSymm⟩

omit [Streets F] [Spots F E] in
theorem pull_symm (hg : (g (f x)).IsSymm) : (pull f ρ g x).IsSymm := by
  unfold pull
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hg, ← Matrix.mul_assoc]

omit [Streets F] [Spots F E] in
theorem det_pull :
    (pull f ρ g x).det =
      (((ρ x)^(Fintype.card ι) * (Jac f x).det)^2 : F) • (g (f x)).det := by
  unfold pull
  rw [Matrix.det_smul_of_tower, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, pow_right_comm, mul_pow, mul_smul, jac]
  rw [Algebra.smul_def ((Jac f x).det ^ 2), map_pow, RingHom.map_det]
  congr 1
  unfold RingHom.mapMatrix
  rw [pow_two]
  exact mul_right_comm _ _ _

variable [Laws F E]

theorem SymAt.congr (hh : SymAt h x) (e : h =ᶠ[hood x] k) : SymAt k x :=
  ⟨hh.nice.congr e, (hh.symm.and e).mono fun _ hf => hf.2 ▸ hf.1⟩

theorem SymAt.add (hh : SymAt h x) (hk : SymAt k x) : SymAt (fun y => h y + k y) x :=
  ⟨hh.nice.add hk.nice, (hh.symm.and hk.symm).mono fun _ hf => hf.1.add hf.2⟩

theorem SymAt.sub (hh : SymAt h x) (hk : SymAt k x) : SymAt (fun y => h y - k y) x :=
  ⟨hh.nice.sub hk.nice, (hh.symm.and hk.symm).mono fun _ hf => hf.1.sub hf.2⟩

theorem SymAt.smul (hh : SymAt h x) (ha : Cal.nice a x) :
    SymAt (fun y => a y • h y) x :=
  ⟨hh.nice.smul ha, hh.symm.mono fun _ hf => hf.smul _⟩

theorem SymAt.smul_base (hh : SymAt h x) (ha : Cal.nice ρ x) :
    SymAt (fun y => ρ y • h y) x :=
  ⟨hh.nice.smul_base ha, hh.symm.mono fun _ hf => hf.smul _⟩

theorem nice_wLie (o : Kind) (hX : niceV X x) (ha : nice a x) (hh : niceM h x) :
    niceM (wLie o X a h) x := by
  have h0 := hh.smul ((nice_const 2).mul ha)
  have hc : niceM (lieCov X h) x :=
    fun i j => nice_sum fun k =>
      (((hX k).mul (nice_dm hh k i j)).add
        ((nice_dv hX i k).mul (hh k j))).add ((nice_dv hX j k).mul (hh i k))
  have hd : niceM (lieDen X h) x :=
    fun i j => nice_sum fun k =>
      ((((hX k).mul (nice_dm hh k i j)).add
        ((nice_dv hX k k).mul (hh i j))).sub
        ((nice_dv hX k i).mul (hh k j))).sub ((nice_dv hX k j).mul (hh i k))
  cases o
  · exact hc.sub h0
  · exact hc.sub h0
  · exact hd.sub h0

section

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem SymAt.wLie (hh : SymAt h x) (o : Kind) (hX : niceV X x) (ha : Cal.nice a x) :
    SymAt (wLie o X a h) x := by
  refine ⟨nice_wLie o hX ha hh.nice, hh.eventually.mono fun y hy => ?_⟩
  have hs := hy.isSymm
  have hc : (lieCov X h y).IsSymm := by
    refine .ext fun i j => Finset.sum_congr rfl fun k _ => ?_
    rw [(dm_isSymm hy.nice hy.symm k).apply i j, hs.apply i k, hs.apply k j,
      add_right_comm]
  have hd : (lieDen X h y).IsSymm := by
    refine .ext fun i j => Finset.sum_congr rfl fun k _ => ?_
    rw [(dm_isSymm hy.nice hy.symm k).apply i j, hs.apply i j,
      hs.apply i k, hs.apply k j, sub_right_comm]
  cases o
  · exact hc.sub (hs.smul _)
  · exact hc.sub (hs.smul _)
  · exact hd.sub (hs.smul _)

variable [Algebra ℚ E]

theorem divB_congr (hh : niceM h x) (e : h =ᶠ[hood x] k) :
    divB z g h x = divB z g k x := by
  unfold divB divDen
  rw [hood_self e, dm_congr hh e]

theorem divC_congr (hh : niceM h x) (e : h =ᶠ[hood x] k) :
    divC z g h x = divC z g k x := by
  unfold divC divCov
  rw [hood_self e, dm_congr hh e]

end

variable [Laws F F]

theorem nice_phys (hz : nice z x) (hn : z x ≠ 0) (hh : niceM h x) :
    niceM (phys z h) x :=
  hh.smul_base ((hz.pow 2).inv (pow_ne_zero _ hn))

theorem SymAt.phys (hh : SymAt h x) (hz : Cal.nice z x) (hn : z x ≠ 0) :
    SymAt (phys z h) x :=
  hh.smul_base ((hz.pow 2).inv (pow_ne_zero _ hn))

theorem nice_jac (hf : niceV f x) : niceM (jac E f) x :=
  fun i j => nice_map ((hf i).diff j)

theorem nice_pull (hf : niceV f x) (hρ : nice ρ x) (hg : niceM g (f x)) :
    niceM (pull f ρ g) x :=
  (((nice_jac hf).transpose.mul (hg.comp hf)).mul (nice_jac hf)).smul_base (hρ.pow 2)

theorem metric_phys (hz : nice z x) (hn : z x ≠ 0) (hg : IsMetricAt g x) :
    IsMetricAt (phys z g) x := by
  have hs := (SymAt.of_metric hg).phys hz hn
  refine ⟨hs.nice, hs.symm, ?_⟩
  rw [phys, Matrix.det_smul_of_tower]
  exact smul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hn))) hg.det_ne

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem SymAt.pull (hg : SymAt g (f x)) (hf : niceV f x) (hρ : Cal.nice ρ x) :
    SymAt (pull f ρ g) x :=
  ⟨nice_pull hf hρ hg.nice,
    ((tendsto_hood hf).eventually hg.symm).mono fun _ hy => pull_symm hy⟩

theorem metric_pull (hf : niceV f x) (hj : (Jac f x).det ≠ 0)
    (hρ : nice ρ x) (hr : ρ x ≠ 0) (hg : IsMetricAt g (f x)) :
    IsMetricAt (pull f ρ g) x := by
  have hs := (SymAt.of_metric hg).pull hf hρ
  refine ⟨hs.nice, hs.symm, ?_⟩
  rw [det_pull]
  exact smul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hr) hj)) hg.det_ne

omit [Laws F F] in
theorem vol_pull (hd : Fintype.card ι = 4) (g : Tensor ι F F) :
    vol (pull f ρ g) x = (ρ x)^4 * (|(Jac f x).det| * vol g (f x)) := by
  rw [vol, vol, det_pull, hd, smul_eq_mul, rt_mul, rt_sq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (ρ x)^4), mul_assoc]

omit [Laws F F] in
theorem vol_phys (hd : Fintype.card ι = 4) (z : (ι → F) → F) (g : Tensor ι F F) :
    vol (phys z g) = physVol z (vol g) := by
  funext x
  rw [vol, phys, physVol, vol, Matrix.det_smul, hd, ← inv_pow, pow_right_comm, rt_mul,
    rt_sq_abs, abs_of_nonneg (by positivity : 0 ≤ (z x)⁻¹ ^ 4), smul_eq_mul, inv_pow]

variable [Algebra ℚ E] [Theory]

theorem balanceB_iff (hd : Fintype.card ι = 4) (hz : nice z x) (hg : IsMetricAt g x)
    (hn : z x ≠ 0) (hk : SymAt k x)
    (e : h =ᶠ[hood x] fun y => (z y)^4 • k y) :
    BalanceB z g x h ↔ divB z g k x = 0 := by
  rw [BalanceB, ← divB_congr (hk.nice.smul_base (hz.pow 4)) e.symm, hood_self e,
    (Theory.regular hd hz hg).divB_pow hk, Matrix.smul_mulVec, smul_comm (4 : E),
    (smul_right_injective _ (pow_ne_zero _ hn)).eq_iff, Nat.cast_ofNat,
    add_eq_right]

theorem balanceC_iff (hd : Fintype.card ι = 4) (hz : nice z x) (hg : IsMetricAt g x)
    (hn : z x ≠ 0) (hk : SymAt k x)
    (e : h =ᶠ[hood x] fun y => (z y)^4 • k y) :
    BalanceC z g x h ↔ divC z g k x = 0 := by
  rw [BalanceC, ← divC_congr (hk.nice.smul_base (hz.pow 4)) e.symm, hood_self e,
    (Theory.regular hd hz hg).divC_pow hk, Matrix.smul_mulVec, smul_comm (4 : E),
    (smul_right_injective _ (pow_ne_zero _ hn)).eq_iff, Nat.cast_ofNat,
    add_eq_right]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction
