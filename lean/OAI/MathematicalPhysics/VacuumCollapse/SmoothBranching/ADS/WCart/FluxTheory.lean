module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp.CommonEmptyGeoHypAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTTATF
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Weyl-Cartan recovery

Interface. See `Flux` for the strategy.

This is **local**. No integration is needed here. Identities at a
point `x` of the closed disk (`0 ≤ z x`), using field equations in
`side x` (i.e. on the interior nearby) and smooth extensions. For
the exact radial statements a final constant-of-integration criterion
is given.

Use `[WCart.FluxTheory]` (in addition to `DiracTheory`, `FG.Theory`
etc as needed).

Here is how to use the correspondence.

* Fix a smooth symmetric disk source H with `divC` zero.
  `compat_source`, `fluxMatch_source`: chiral right hand sides are
  compatible and have matching normal flux.
* Suppose given a frame Weyl field W solving the two chiral equations
  `ChiralEq`, matching (`Reflects` or equivalently by `reflects_iff`,
  `Match`) on the wall. Use `closed_flux`, `fluxAt_trace`,
  `fluxAt_valid` for properties of the resulting flux two-form.
* Given a skew primitive for the flux, `seed_solves` gives an
  Einstein solution with the right Weyl field. Suppose the primitive
  is in radial gauge near the wall, zero at the wall.
  Use `skewConst_deriv` + constancy along radial segments to show
  `skewConst` zero, hence by `seed_radial` the metric is in radial
  gauge. `quiet_seed` gives the desired cubic behavior at the wall.
* Conversely suppose we have a solution metric with that cubic behavior
  (`Quiet` and `CubicTF`; for `OrderM` use `Here.order_quiet` at
  the wall and `OrderM.of_ne` inside; can use `quiet_solution` given
  the weaker hypotheses of radial gauge through third order and wall
  zero). The unique corresponding Weyl field is `extract`:
  `extract_nice`, `extract_isW`, `extract_eq`. `corner_law` gives
  matching and identifies the cubic coefficient (in particular its
  angular trace-free part) from wall Weyl.
* `form_identity` gives a primitive of the flux, `closed_extract`
  gives closedness of that flux, `chiral_extract` gives the chiral
  equations.
* If W and H are zero, the primitive `form` itself is closed.
  Given a skew primitive of it, `gauge_generator` shows the original
  metric is pure gauge (`generator_rate` for the defining function
  derivative). If this primitive is zero at the wall and we have
  radial gauge near the wall, use `gaugeConst_deriv` + constancy along
  radial segments to show `gaugeConst` zero, so both generator and
  rate vanish there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix Cal Ext FG WAction Filter
open Collar (V4 M4 z put tail)
open Hyp (V5 M5)

section

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- Recover the full wall cubic from either chirality. -/
def corner (χ : E) (v : V3 E) (C : M3 E) : M3 E :=
  let R := Collar.nn v + χ • Collar.proj v
  (-2/3 : E) • (Rᵀ * C * R)

variable [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [Cal.Circle F]
  [Algebra ℚ E] [Spots F E]

/-- Compact linearized Weyl in disk coordinates. -/
abbrev curvature (h : Disk F E) (x : V4 F) : R4 E :=
  let g := base (F := F) E
  EE.linWeyl (g x) (g x)⁻¹ (EE.Spot.dm g x) (EE.Spot.ddm g x)
    (h x) (EE.Spot.dm h x) (EE.Spot.ddm h x)

/-- Recover Weyl from the metric. -/
def extract (h : Disk F E) (x : V4 F) : R4 E :=
  frameR x (fun i j k l => strip 1 (fun y => curvature h y i j k l) x)

structure CornerLaw (h : Disk F E) (W : R4 E) (t : F) (w : V3 F) : Prop where
  reflects : Reflects (algebraMap F E ∘ w) W
  coef_corner {χ} : χ ^ 2 = -1 →
    coef 3 h t w = corner χ (algebraMap F E ∘ w) (chiral χ W)
  angular (χ) : atf w (coef 3 h t w) = (2/3 : E) • atf w (chiral χ W)

/-- `F n = 0`, the horizontality condition. -/
def Horizontal (x : V4 F) (B : Form2 E) : Prop :=
  ∀ i j, B i j *ᵥ (algebraMap F E ∘ Hyp.n x) = 0

/-! ### Radial obstructions

When making a metric from a primitive: if the primitive is in radial
gauge, its `skewConst` has vanishing radial derivative. The metric is
itself in radial gauge when this quantity is zero.

For a gauge field `b`: `gaugeConst` similarly has vanishing radial
derivative; we get zero gauge vector when it vanishes.

In applications these quantities should vanish on the wall.
-/

def skewConst (a : V4 F → Form1 E) (t : F) (w : V3 F) (u : V4 F) (r : F) : E :=
  let x := put t (r • w)
  let A := eval1 (a x) (put (u 0) (r • tail u))
  (algebraMap F E ∘ Hyp.pair 0 0 w) ⬝ᵥ A *ᵥ (algebraMap F E ∘ Hyp.n x)

def gaugeConst (b : V4 F → M5 E) (t : F) (w : V3 F) (s : F) (i : Fin 5) (r : F) : E :=
  (b (put t (r • w)) *ᵥ (algebraMap F E ∘ Hyp.n (put t (s • w)))) i

end

/-! ## Interface -/

local macro "∀ᴄ " F:ident ppSpace E:ident ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ {$F $E : Type} [Field $F] [LinearOrder $F] [IsStrictOrderedRing $F]
      [Streets $F] [Spots $F $F] [City $F] [Laws $F $F] [Cal.Circle $F] [CircleLaw $F]
      [Field $E] [Algebra $F $E] [Algebra ℚ $E] [Spots $F $E] [Laws $F $E] [Factor $F $E]
      $bs:bracketedBinder*, $t)

class FluxTheory : Prop where
  /- Frame and source -/
  pull_isW {E : Type} [Field E] [CharZero E] {O : M3 E} {W} :
    Oᵀ * O = 1 → IsW W → IsW (pull (Collar.border O) W)
  pull_pack {E : Type} [Field E] [CharZero E] {O : M3 E} :
    Oᵀ * O = 1 → ∀ e b,
    pull (Collar.border O) (pack e b) = pack (pullC O e) (O.det • pullC O b)
  reflects_iff {E : Type} [Field E] [CharZero E] {v : V3 E} {W} {χ : E} :
    χ ^ 2 = -1 → v ⬝ᵥ v = 1 → IsW W →
    (Reflects v W ↔ Match v (chiral χ W) (chiral (-χ) W))
  srcCurl_trace : ∀ᴄ F E {H : Disk F E} {x},
    0 ≤ z x → SymSide H x → divC z (base E) H x = 0 →
    ∀ i, -srcCurl H x 0 0 i + ∑ j : Fin 3, srcCurl H x j.succ j.succ i = 0
  srcCurl_cyclic : ∀ᴄ F E {H : Disk F E} {x},
    0 ≤ z x → SymSide H x →
    ∀ i j k, srcCurl H x i j k + srcCurl H x j k i + srcCurl H x k i j = 0
  compat_source : ∀ᴄ F E {H : Disk F E} {χ x},
    χ ^ 2 = -1 → 0 ≤ z x → SymSide H x →
    (∀ᶠ y in side x, divC z (base E) H y = 0) →
    Stf (source χ H x).1 ∧ compat χ (source χ H x) (fdB (source χ H) x) = 0
  fluxMatch_source : ∀ᴄ F E {H : Disk F E} {χ x},
    χ ^ 2 = -1 → z x = 0 → SymSide H x → divC z (base E) H x = 0 →
    FluxMatch χ (algebraMap F E ∘ tail x) (source χ H x) (source (-χ) H x)

  /- Flux -/
  fluxAt_valid : ∀ᴄ F E (x : V4 F) (H : M4 E) {W},
    IsW W →
    Skew2 (fluxAt x H W) ∧ Horizontal x (fluxAt x H W) ∧
    ∀ i j,
      let A := (Hyp.dn x).map (algebraMap F E)
      Aᵀ * (fluxAt x H W i j) * A = z x • (of fun k l => full x H W k l i j)
  fluxAt_trace : ∀ᴄ F E {x : V4 F} (H : M4 E) {W},
    z x = 0 → IsW W → Reflects (algebraMap F E ∘ tail x) W →
    TraceZero (tail x) (fluxAt x H W)
  closed_iff : ∀ᴄ F E {H : Disk F E} {χ W x},
    χ ^ 2 = -1 → 0 < z x → SymSide H x → divC z (base E) H x = 0 →
    niceR W x → (∀ᶠ y in hood x, IsW (W y)) →
    (Closed (flux H W) x ↔ ChiralEq χ H W x ∧ ChiralEq (-χ) H W x)
  fluxAt_pull : ∀ᴄ F E {R : M3 F} (τ : F) (x : V4 F) (H : M4 E) (W),
    Rᵀ * R = 1 →
    let A := (Collar.border R).map (algebraMap F E)
    let U := (Hyp.rot τ R).map (algebraMap F E)
    let B := (Hyp.frameRot R x).map (algebraMap F E)
    fluxAt x (Aᵀ * H * A) (pull B W) = pull2 A U (fluxAt (Hyp.transform τ R x) H W)

  /- Seed -/
  seed_solves : ∀ᴄ F E {a} {H : Disk F E} {W x},
    0 ≤ z x →
    nice1 a x → SymSide H x → niceR W x →
    (∀ᶠ y in side x, Skew1 (a y)) →
    (∀ᶠ y in side x, IsW (W y)) →
    (∀ᶠ y in side x, d1 a y = flux H W y) →
    dB z (base E) (seed a) x = (z x)^4 • H x ∧
      curvature (seed a) x = z x • disk x (W x)
  seedAt_pull : ∀ᴄ F E {R : M3 F} (τ : F) (x : V4 F) (a : Form1 E),
    Rᵀ * R = 1 →
    let A := (Collar.border R).map (algebraMap F E)
    let U := (Hyp.rot τ R).map (algebraMap F E)
    seedAt x (pull1 A U a) = Aᵀ * seedAt (Hyp.transform τ R x) a * A

  skewConst_deriv : ∀ᴄ F E {a : V4 F → Form1 E} {t w r},
    0 < r → r < 1 → w ⬝ᵥ w = 1 →
    let x := put t (r • w)
    nice1 a x → Skew1 (a x) → Horizontal x (d1 a x) →
    (∀ᶠ y in hood x, Radial a y) →
    ∀ u, dot (skewConst a t w u) r = 0
  seed_radial : ∀ᴄ F E {a : V4 F → Form1 E} {t w r},
    0 < r → w ⬝ᵥ w = 1 →
    Radial a (put t (r • w)) → (∀ u, skewConst a t w u r = 0) →
    RadialVar (seed a) (put t (r • w))

  /- Metric to Weyl and primitive -/
  extract_nice : ∀ᴄ F E {h : Disk F E} {x},
    OrderM 3 h x →
    (∀ i j k l, Order 1 (fun y => curvature h y i j k l) x) ∧
    niceR (extract h) x ∧ curvature h x = z x • disk x (extract h x)
  extract_isW : ∀ᴄ F E {h : Disk F E} {x},
    0 ≤ z x → OrderM 3 h x → SymSide h x →
    IsW (extract h x)
  corner_law : ∀ᴄ F E {h : Disk F E} {t w},
    w ⬝ᵥ w = 1 → OrderM 3 h (put t w) → SymSide h (put t w) →
    Quiet h t w → CubicTF (base E) h t w →
    CornerLaw h (extract h (put t w)) t w
  form_nice : ∀ᴄ F E {h : Disk F E} {x},
    OrderM 3 h x → nice1 (form h) x ∧ (z x = 0 → form h x = 0)
  form_identity : ∀ᴄ F E {H h : Disk F E} {x},
    0 ≤ z x → OrderM 3 h x → SymSide h x → SymSide H x →
    (∀ᶠ y in side x, dB z (base E) h y = (z y)^4 • H y) →
    d1 (form h) x = flux H (extract h) x
  seed_form : ∀ᴄ F E {h : Disk F E} {x},
    0 ≤ z x → OrderM 3 h x → SymSide h x →
    seed (form h) x = h x

  /- Gauge generator -/
  generator_rate : ∀ᴄ F E {b : V4 F → M5 E} {x},
    Skew (b x) → dz E z x ⬝ᵥ generator b x = z x • rate b x
  seed_d0 : ∀ᴄ F E {b : V4 F → M5 E} {x},
    0 ≤ z x → niceM b x → (∀ᶠ y in side x, Skew (b y)) →
    seed (d0 b) x = wLie .ric (generator b) (rate b) (base E) x
  gaugeConst_deriv : ∀ᴄ F E {b : V4 F → M5 E} {h t w r},
    0 < r → r < 1 → w ⬝ᵥ w = 1 →
    let x := put t (r • w)
    niceM b x → SymSide h x → d0 b x = form h x →
    (∀ᶠ y in hood x, RadialVar h y) →
    ∀ s i, dot (gaugeConst b t w s i) r = 0

export FluxTheory
  (pull_isW pull_pack reflects_iff compat_source fluxMatch_source fluxAt_valid fluxAt_trace
   closed_iff fluxAt_pull seed_solves seedAt_pull skewConst_deriv seed_radial extract_nice
   extract_isW corner_law form_nice form_identity seed_form generator_rate seed_d0
   gaugeConst_deriv srcCurl_trace srcCurl_cyclic)

section Algebra
open scoped TensorRing.Gen

variable {E : Type} [Field E]

theorem pull_pull [CharZero E] (A B : M4 E) (R : R4 E) :
    pull A (pull B R) = pull (B*A) R := by
  funext i j k l
  simp only [pull, mul_apply]
  tensor_ring

@[simp] theorem pull_one [CharZero E] (R : R4 E) : pull 1 R = R := by
  funext i j k l
  simp only [pull, one_apply]
  tensor_ring

theorem pull_add (A : M4 E) (R S : R4 E) :
    pull A (R + S) = pull A R + pull A S := by
  funext i j k l
  simp [pull, mul_add, Finset.sum_add_distrib]

@[simp] theorem pull_zero (A : M4 E) : pull A 0 = 0 := by
  funext i j k l
  simp [pull]

theorem pull_smul (A : M4 E) (c : E) (R : R4 E) :
    pull A (c • R) = c • pull A R := by
  funext i j k l
  simp [pull, Finset.mul_sum, mul_left_comm]

theorem chiral_pull [DiracTheory] [FluxTheory] [CharZero E]
    {W : R4 E} (hW : IsW W) {O : M3 E} (hO : Oᵀ * O = 1) (χ : E) :
    chiral χ (pull (Collar.border O) W) = pullC O (chiral (χ * O.det) W) := by
  rw [← pack_eq hW, pull_pack hO]
  simp only [chiral, electric_pack, magnetic_pack, pullC]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_smul]

theorem biv_add (a b c d : V3 E) :
    biv (a + c) (b + d) = biv a b + biv c d := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [biv]
  · abel
  split_ifs <;> abel

theorem biv_smul (c : E) (a b : V3 E) :
    biv (c • a) (c • b) = c • biv a b := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [biv]

theorem pack_add (e₁ b₁ e₂ b₂ : M3 E) :
    pack (e₁ + e₂) (b₁ + b₂) = pack e₁ b₁ + pack e₂ b₂ := by
  funext i j k l
  unfold pack
  simp only [Pi.add_apply]
  rw [← Pi.add_apply, ← Pi.add_apply]
  have m (A B : M3 E) p : (A+B) p = A p + B p := rfl
  simp only [m, neg_add, biv_add]
  rw [← biv_add]
  rfl

theorem pack_smul (c : E) (e b : M3 E) :
    pack (c • e) (c • b) = c • pack e b := by
  funext i j k l
  unfold pack
  simp only [Pi.smul_apply]
  rw [← Pi.smul_apply, ← Pi.smul_apply]
  have m (A : M3 E) p : (c • A) p = c • A p := rfl
  simp only [m, ← smul_neg, biv_smul]
  rw [← biv_smul]
  rfl

theorem both_add (χ : E) (a b c d : M3 E) :
    both χ (a+c) (b+d) = both χ a b + both χ c d := by
  unfold both
  rw [← pack_add, ← smul_add, ← smul_add, add_add_add_comm, add_sub_add_comm]

theorem both_smul (χ c : E) (a b : M3 E) :
    both χ (c • a) (c • b) = c • both χ a b := by
  unfold both
  rw [← smul_add, ← smul_sub, smul_comm _ c, smul_comm _ c, pack_smul]

theorem chiral_add (χ : E) (R S : R4 E) :
    chiral χ (R+S) = chiral χ R + chiral χ S := by
  rw [chiral, chiral, chiral, ← add_sub_add_comm, ← smul_add]; rfl

theorem chiral_smul (χ c : E) (R : R4 E) :
    chiral χ (c • R) = c • chiral χ R := by
  rw [chiral, chiral, smul_sub, smul_comm c]; rfl

variable {F : Type} [Field F] [Algebra F E]

theorem disk_add (x : V4 F) (R S : R4 E) : disk x (R+S) = disk x R + disk x S :=
  pull_add ..

theorem disk_smul (x : V4 F) (c : E) (R : R4 E) : disk x (c • R) = c • disk x R :=
  pull_smul ..

@[simp] theorem disk_zero (x : V4 F) : disk x (0 : R4 E) = 0 := pull_zero _

theorem sch_add (x : V4 F) (H K : M4 E) : sch x (H+K) = sch x H + sch x K := by
  unfold sch
  dsimp
  rw [← add_sub_add_comm]
  simp [EE.pair_eq_trace, mul_add, add_div, add_smul]

theorem sch_smul (x : V4 F) (c : E) (H : M4 E) : sch x (c • H) = c • sch x H := by
  unfold sch
  dsimp
  rw [smul_sub, smul_comm _ c]
  simp [EE.pair_eq_trace, mul_div_assoc, mul_smul]

theorem ricBlock_add (x : V4 F) (H K : M4 E) : ricBlock x (H+K) = ricBlock x H + ricBlock x K := by
  funext i j k l
  simp only [ricBlock, sch_add, Matrix.add_apply, Pi.add_apply, mul_add]
  abel

theorem ricBlock_smul (x : V4 F) (c : E) (H : M4 E) : ricBlock x (c • H) = c • ricBlock x H := by
  funext i j k l
  simp only [ricBlock, sch_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable [Cal.Circle F]

theorem push_add (x : V4 F) (A B : M4 E) : push x (A+B) = push x A + push x B := by
  unfold push; dsimp only
  rw [Matrix.mul_add, Matrix.add_mul, transpose_add, ← add_sub_add_comm]

theorem push_smul (x : V4 F) (c : E) (A : M4 E) : push x (c • A) = c • push x A := by
  unfold push; dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, transpose_smul, smul_sub]

theorem fluxAt_add (x : V4 F) (H K : M4 E) (R S : R4 E) :
    fluxAt x (H+K) (R+S) = fluxAt x H R + fluxAt x K S := by
  ext i j : 1
  simp only [fluxAt, full, of_apply, ricBlock_add, disk_add, smul_add, Matrix.add_apply]
  rw [← push_add]
  congr 1
  ext
  simp [add_add_add_comm]

theorem fluxAt_smul (x : V4 F) (c : E) (H : M4 E) (W : R4 E) :
    fluxAt x (c • H) (c • W) = c • fluxAt x H W := by
  ext i j : 1
  simp only [fluxAt, full, of_apply, ricBlock_smul, disk_smul, Matrix.smul_apply]
  rw [← push_smul]
  simp only [smul_comm _ c, ← smul_add]
  rfl

@[simp] theorem fluxAt_zero (x : V4 F) : fluxAt x (0 : M4 E) 0 = 0 := by
  simpa using fluxAt_smul x (0 : E) 0 0

theorem seedAt_add (x : V4 F) (a b : Form1 E) :
    seedAt x (a+b) = seedAt x a + seedAt x b := by
  ext
  simp [seedAt, pitch, add_mulVec, mulVec_add, add_add_add_comm]

theorem seedAt_smul (x : V4 F) (c : E) (a : Form1 E) :
    seedAt x (c • a) = c • seedAt x a := by
  ext
  simp [seedAt, pitch, smul_mulVec, mulVec_smul, mul_add]

@[simp] theorem seedAt_zero (x : V4 F) : seedAt x (0 : Form1 E) = 0 := by
  simpa using seedAt_smul x (0 : E) 0

theorem seed_symm (a : V4 F → Form1 E) (x : V4 F) : (seed a x).IsSymm := by
  ext
  exact add_comm ..

theorem skew1_form [Algebra ℚ E] [Spots F E] (h : Disk F E) (x : V4 F) :
    Skew1 (form h x) := by
  intro i
  unfold form Skew push
  dsimp only
  rw [transpose_add, transpose_sub, transpose_transpose, transpose_sub, transpose_transpose,
    neg_add, neg_sub, neg_sub]

end Algebra

/-! ## Smoothness -/

section

variable {F E : Type} [Field F] [Streets F] [Spots F F]
  [Field E] [Algebra F E] [Spots F E] [Laws F E]

local notation "φ" => algebraMap F E

variable {x : V4 F} {H : Disk F E} {W : V4 F → R4 E}

theorem nice_pull {A : V4 F → M4 E} (hA : niceM A x) (h : niceR W x) :
    niceR (fun y => pull (A y) (W y)) x :=
  fun i j k l => nice_sum fun a => nice_sum fun b => nice_sum fun c => nice_sum fun d =>
    ((((hA a i).mul (hA b j)).mul (hA c k)).mul (hA d l)).mul (h a b c d)

theorem nice_chiral (χ : E) (h : niceR W x) :
    niceM (fun y => chiral χ (W y)) x :=
  fun _ _ => (h _ _ _ _).sub ((nice_const χ).mul (h _ _ _ _))

theorem nice_biv {a b : V4 F → V3 E} (ha : niceV a x) (hb : niceV b x)
    (i j : Fin 4) : nice (fun y => biv (a y) (b y) i j) x := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [biv, Fin.cases_zero,
    Fin.cases_succ]
  · exact nice_const _
  · exact ha _
  · exact (ha _).neg
  · split_ifs
    · exact hb _
    · exact (hb _).neg
    · exact nice_const _

theorem nice_pack {e b : V4 F → M3 E} (he : niceM e x) (hb : niceM b x) :
    niceR (fun y => pack (e y) (b y)) x :=
  fun i j k l =>
    nice_biv (fun p => nice_biv (he p) (hb p) k l)
      (fun p => nice_biv (hb p) (niceV.neg (he p)) k l) i j

theorem nice_both {c d : V4 F → M3 E} (χ : E) (hc : niceM c x) (hd : niceM d x) :
    niceR (fun y => both χ (c y) (d y)) x :=
  nice_pack ((hc.add hd).smul (nice_const _)) ((hc.sub hd).smul (nice_const _))

theorem nice_d0 {b : V4 F → M5 E} (hb : niceM b x) :
    nice1 (d0 b) x :=
  fun i a c => (hb a c).diff i

theorem nice_d1 {a : V4 F → Form1 E} (ha : nice1 a x) :
    nice2 (d1 a) x :=
  fun i j => (nice_d0 (ha j) i).sub (nice_d0 (ha i) j)

theorem d1_d0 {b : V4 F → M5 E} (hb : niceM b x) :
    d1 (d0 b) x = 0 := by
  ext i j a c
  exact sub_eq_zero.mpr (D_comm (hb a c) i j)

theorem closed_d1 {a : V4 F → Form1 E} (ha : nice1 a x) :
    Closed (d1 a) x := by
  intro i j k
  ext b c
  simp only [d1, d0, EE.Spot.dm, Matrix.add_apply, of_apply, Matrix.sub_apply, Matrix.zero_apply]
  have h (p q : Fin 4) := (ha p b c).diff q
  rw [D_sub (h _ _) (h _ _), D_sub (h _ _) (h _ _), D_sub (h _ _) (h _ _)]
  rw [D_comm (ha i b c) j k, D_comm (ha j b c) k i, D_comm (ha k b c) i j]
  abel

theorem Closed.congr {b c : V4 F → Form2 E} (h : Closed b x) (hb : nice2 b x)
    (e : b =ᶠ[hood x] c) :
    Closed c x := by
  have l (i j k : Fin 4) : d0 (fun y => c y j k) x i = d0 (fun y => b y j k) x i := by
    ext p q
    symm
    apply D_congr (hb j k p q)
    exact e.mono fun _ eq => by simp only [eq]
  intro i j k
  rw [l, l, l]
  exact h ..

theorem niceR.eventually (h : niceR W x) :
    ∀ᶠ y in hood x, niceR W y :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
    eventually_all.mpr fun l => (h i j k l).eventually

theorem nice1.eventually {a : V4 F → Form1 E} (h : nice1 a x) :
    ∀ᶠ y in hood x, nice1 a y :=
  eventually_all.mpr fun i => (h i).eventually

theorem nice2.eventually {a : V4 F → Form2 E} (h : nice2 a x) :
    ∀ᶠ y in hood x, nice2 a y :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).eventually

private theorem nice_divc {f : V4 F → E} (hf : nice f x) (c : E) :
    nice (fun y => f y / c) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (nice_const _)

theorem nice_dirac {c : V4 F → M3 E} {d : V4 F → Fin 4 → M3 E}
    (χ : E) (hc : niceM c x) (hd : ∀ i, niceM (fun y => d y i) x) :
    niceRHS (fun y => dirac χ (c y) (d y)) x := by
  have curl : niceM (fun y => symcurl (c y) (d y ∘ Fin.succ)) x := by
    intro i j
    have e (i j : Fin 3) :=
      (hd (fstC i).succ (sndC i) j).sub (hd (sndC i).succ (fstC i) j)
    exact (nice_divc ((e i j).add (e j i)) _).add ((nice_const _).mul (hc i j))
  refine ⟨(hd 0).add (curl.smul (nice_const _)), fun j => ?_⟩
  change nice (fun y => ∑ i : Fin 3, d y i.succ i j) x
  exact nice_sum fun i => hd _ _ _

private theorem nice_vmv {α β : Type} {u : V4 F → α → E} {v : V4 F → β → E}
    (hu : niceV u x) (hv : niceV v x) : niceM (fun y => vecMulVec (u y) (v y)) x :=
  fun i j => (hu i).mul (hv j)

private theorem nice_vm {α : Type} {u : V4 F → α → F}
    (hu : niceV u x) : niceV (fun y => φ ∘ u y) x :=
  fun i => nice_map (hu i)

private theorem nice_mm {α β : Type} {A : V4 F → Matrix α β F}
    (h : niceM A x) : niceM (fun y => (A y).map φ) x :=
  fun i j => nice_map (h i j)

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]
  [Cal.Circle F] [CircleLaw F] [Hyp.API]

theorem nice_disk (h : niceR W x) :
    niceR (fun y => disk y (W y)) x :=
  nice_pull (fun a i => nice_map (Hyp.nice_coframe x a i)) h

theorem nice_frameR (h : niceR W x) :
    niceR (fun y => frameR y (W y)) x :=
  nice_pull (fun a i => nice_map (Hyp.nice_frame x a i)) h

omit [Spots F E] [Laws F E] in
theorem frameR_disk (x : V4 F) (R : R4 E) : frameR x (disk x R) = R := by
  let := Algebra.charZero_of_charZero F E
  rw [frameR, disk, pull_pull, ← Matrix.map_mul, Hyp.co_frame, Matrix.map_one, pull_one] <;> simp

omit [Spots F E] [Laws F E] in
theorem disk_frameR (x : V4 F) (R : R4 E) : disk x (frameR x R) = R := by
  let := Algebra.charZero_of_charZero F E
  rw [frameR, disk, pull_pull, ← Matrix.map_mul, Hyp.frame_co, Matrix.map_one, pull_one] <;> simp

theorem nice_fd {f : V4 F → E} (hf : nice f x) (i : Fin 4) :
    nice (fun y => fd f y i) x :=
  nice_sum fun j => (Hyp.nice_frame x j i).smul (hf.diff j)

theorem nice_fdM {α β : Type} {A : V4 F → Matrix α β E} (h : niceM A x) (i : Fin 4) :
    niceM (fun y => fdM A y i) x :=
  fun a b => nice_fd (h a b) i

theorem nice_cd (h : niceM H x) (i : Fin 4) :
    niceM (fun y => cd H y i) x :=
  ((nice_fdM h i).sub ((niceM.const _).mul h)).sub (h.mul (niceM.const _))

theorem nice_pitch {b : V4 F → M5 E} (h : niceM b x) :
    niceV (fun y => pitch y (b y)) x :=
  (nice_mm (Hyp.nice_dn x)).transpose.mulVec (h.mulVec (nice_vm (Hyp.nice_n x)))

theorem nice_seed {a : V4 F → Form1 E} (h : nice1 a x) :
    niceM (seed a) x :=
  fun i j => (nice_pitch (h i) j).add (nice_pitch (h j) i)

theorem nice_rate {b : V4 F → M5 E} (h : niceM b x) :
    nice (rate b) x := by
  have hs : niceV (fun y => Hyp.pair 0 0 (Hyp.spatial y)) x := by
    intro i
    fin_cases i
    · exact nice_const 0
    · exact nice_const 0
    · exact Hyp.nice_n x 2
    · exact Hyp.nice_n x 3
    · exact Hyp.nice_n x 4
  exact ((nice_vm hs).dot (h.mulVec (nice_vm (Hyp.nice_n x)))).neg

variable [Collar.Theory]

omit [Cal.Circle F] [CircleLaw F] [Hyp.API] in
private theorem nice_u : niceM (fun y => (base E y)⁻¹) x :=
  nice_base.inv metric_base.det_ne

theorem nice_generator {b : V4 F → M5 E} (h : niceM b x) :
    niceV (generator b) x :=
  nice_u.mulVec (nice_pitch h)

omit [Cal.Circle F] [CircleLaw F] [Hyp.API] in
theorem nice_sch (h : niceM H x) : niceM (fun y => sch y (H y)) x :=
  (h.smul (nice_const _)).sub (nice_base.smul (nice_divc
    (nice_sum fun i => nice_sum fun j => (nice_u i j).mul (h i j)) _))

omit [Cal.Circle F] [CircleLaw F] [Hyp.API] in
theorem nice_ricBlock (h : niceM H x) : niceR (fun y => ricBlock y (H y)) x := by
  have hh (i j k l) := (nice_base i k).mul (nice_sch h j l)
  exact fun i j k l => (((hh i j k l).sub (hh j i k l)).sub (hh i j l k)).add (hh j i l k)

theorem nice_full (h : niceM H x) (r : niceR W x) :
    niceR (fun y => full y (H y) (W y)) x :=
  fun i j k l => (nice_disk r i j k l).add ((Collar.nice_z x).smul (nice_ricBlock h i j k l))

theorem nice_push (h : niceM H x) : niceM (fun y => push y (H y)) x := by
  have N := (niceM.const (Hyp.eta (F := E))).mulVec (nice_vm (Hyp.nice_n x))
  have U := ((niceM.const (Hyp.eta (F := E))).mul (nice_mm (Hyp.nice_dn x))).mul nice_u
  have V := (U.smul (nice_divc (nice_map (Collar.nice_z x)) 2)).sub
    (nice_vmv N (nice_vm (Hyp.nice_vsharp x)))
  have B := (V.mul h).mul U.transpose
  exact B.sub B.transpose

theorem nice_flux (h : niceM H x) (r : niceR W x) : nice2 (flux H W) x := by
  intro k l
  change niceM (fun y => push y (of fun i j => full y (H y) (W y) i j k l)) x
  exact nice_push fun i j => nice_full h r i j k l

theorem nice_schFrame (h : niceM H x) : niceM (schFrame H) x :=
  ((nice_mm (Hyp.nice_frame x)).transpose.mul (nice_sch h)).mul (nice_mm (Hyp.nice_frame x))

theorem nice_srcCurl (h : niceM H x) (a i j) : nice (fun y => srcCurl H y a i j) x := by
  let g := Hyp.η4 (F := E)
  have hv : niceV (fun y => φ ∘ ((Hyp.frame y)ᵀ *ᵥ Hyp.v y)) x :=
    nice_vm ((Hyp.nice_frame x).transpose.mulVec (Hyp.nice_v x))
  have ht := nice_schFrame h
  have d := nice_cd ht
  have q := ht.mulVec ((niceM.const g).mulVec hv)
  exact (((nice_map (Collar.nice_z x)).mul ((d i a j).sub (d j a i))).add
    ((nice_const 3).mul (((hv i).mul (ht a j)).sub ((hv j).mul (ht a i))))).sub
    (((nice_const (g a i)).mul (q j)).sub ((nice_const (g a j)).mul (q i)))

theorem nice_current (h : niceM H x) (a b i j k) : nice (fun y => current H y a b i j k) x := by
  have u (r s i j k) := (nice_const (Hyp.η4 r i)).mul (nice_srcCurl h s j k)
  have v (r s) := ((u r s i j k).add (u r s j k i)).add (u r s k i j)
  exact (v b a).sub (v a b)

theorem nice_source (χ : E) (h : niceM H x) : niceRHS (source χ H) x := by
  have p (a : Fin 3) (i j k) := (nice_current h 0 a.succ i j k).sub
    ((nice_const χ).mul (nice_current h (fstC a).succ (sndC a).succ i j k))
  have r (a b) := p a 0 (fstC b).succ (sndC b).succ
  exact ⟨fun a b => (nice_const _).mul ((r a b).add (r b a)),
    fun a => (nice_const χ).mul (p a ..)⟩

omit [Hyp.API] [Collar.Theory] [Cal.Circle F] [CircleLaw F] [LinearOrder F]
  [IsStrictOrderedRing F] [City F] [Laws F F] in
@[simp] theorem source_zero (χ : E) (x : V4 F) : source χ 0 x = 0 := by
  have sch0 : schFrame (0 : Disk F E) = 0 := by
    funext y
    simp [schFrame, sch, EE.pair]
  have cd0 (i) : cd (0 : Disk F E) x i = 0 := by
    simp [cd]
    ext
    simp [fdM, fd, D_const]
  have L (a i j) : srcCurl 0 x a i j = (0 : E) := by
    simp [srcCurl, sch0, cd0]
  have C (a b i j k) : current 0 x a b i j k = (0 : E) := by simp [current, L]
  ext <;> simp [source, C]

omit [Cal.Circle F] [CircleLaw F] [Hyp.API] in
theorem Closed.of_side {b : V4 F → Form2 E} (hx : 0 ≤ z x) (hb : nice2 b x)
    (hc : ∀ᶠ y in side x, Closed b y) : Closed b x := by
  intro i j k
  exact side_eqM (((nice_d0 (hb j k) i).add (nice_d0 (hb k i) j)).add
    (nice_d0 (hb i j) k)) (niceM.const 0) hx (hc.mono fun _ h => h i j k)

theorem ChiralEq.of_side {χ : E} (hx : 0 ≤ z x) (hh : niceM H x) (hw : niceR W x)
    (hc : ∀ᶠ y in side x, ChiralEq χ H W y) : ChiralEq χ H W x := by
  have t := nice_chiral χ hw
  have d := nice_dirac χ t (nice_fdM t)
  have b := nice_source χ hh
  exact Prod.ext
    (side_eqM d.1 b.1 hx (hc.mono fun _ h => congrArg Prod.fst h))
    (side_eqV d.2 b.2 hx (hc.mono fun _ h => congrArg Prod.snd h))

/-! ## Wall extension and recovery -/

variable [FluxTheory] [Algebra ℚ E] [Factor F E]
variable {χ : E} {h : Disk F E} {w : V3 F} {t : F}

theorem extract_eq (hx : 0 ≤ z x) (ho : OrderM 3 h x)
    (hw : niceR W x)
    (he : ∀ᶠ y in side x, curvature h y = z y • disk y (W y)) :
    extract h x = W x := by
  have p : ∀ᶠ y in side x, extract h y = W y := by
    filter_upwards [he, ho.eventually.filter_mono side_le, side_pos] with y e o hz
    rw [(extract_nice o).2.2] at e
    have l := congrArg (frameR y) (smul_right_injective _ hz.ne' e)
    rwa [frameR_disk, frameR_disk] at l
  funext i j k l
  exact side_eq ((extract_nice ho).2.1 i j k l) (hw i j k l) hx
    (p.mono fun y e => congrArg (fun A : R4 E => A i j k l) e)

theorem closed_flux (hx : 0 ≤ z x) (hh : SymSide H x)
    (div : ∀ᶠ y in side x, divC z (base E) H y = 0)
    (hw : niceR W x) (alg : ∀ᶠ y in side x, IsW (W y))
    (hχ : χ ^ 2 = -1)
    (pos : ∀ᶠ y in side x, ChiralEq χ H W y)
    (neg : ∀ᶠ y in side x, ChiralEq (-χ) H W y) :
    Closed (flux H W) x := by
  apply Closed.of_side hx (nice_flux hh.nice hw)
  filter_upwards [side_pos, hh.eventually.filter_mono side_le, div,
    hw.eventually.filter_mono side_le, side_hood alg, pos, neg] with y hy h d w a p n
  exact (closed_iff hχ hy h d w a).mpr ⟨p,n⟩

theorem closed_extract (hx : 0 ≤ z x) (hh : SymSide h x) (ho : OrderM 3 h x)
    (hH : SymSide H x) (eqn : ∀ᶠ y in side x, dB z (base E) h y = (z y)^4 • H y) :
    Closed (flux H (extract h)) x := by
  apply Closed.of_side hx (nice_flux hH.nice (extract_nice ho).2.1)
  have hd : ∀ᶠ y in side x, d1 (form h) y = flux H (extract h) y := by
    filter_upwards [side_pos, ho.eventually.filter_mono side_le,
      hh.eventually.filter_mono side_le, hH.eventually.filter_mono side_le,
      (side_side eqn).filter_mono side_le]
    exact fun _ hy => form_identity hy.le
  filter_upwards [(form_nice ho).1.eventually.filter_mono side_le, side_hood hd] with y n e
  exact (closed_d1 n).congr (nice_d1 n) e

theorem chiral_extract (hx : 0 ≤ z x) (hh : SymSide h x) (ho : OrderM 3 h x)
    (hH : SymSide H x) (div : ∀ᶠ y in side x, divC z (base E) H y = 0)
    (eqn : ∀ᶠ y in side x, dB z (base E) h y = (z y)^4 • H y)
    (hχ : χ ^ 2 = -1) :
    ChiralEq χ H (extract h) x := by
  apply ChiralEq.of_side hx hH.nice (extract_nice ho).2.1
  have alg : ∀ᶠ y in side x, IsW (extract h y) := by
    filter_upwards [side_pos, ho.eventually.filter_mono side_le,
      hh.eventually.filter_mono side_le]
    exact fun _ hy => extract_isW hy.le
  filter_upwards [side_pos, hh.eventually.filter_mono side_le, ho.eventually.filter_mono side_le,
    hH.eventually.filter_mono side_le, div, (side_side eqn).filter_mono side_le, side_hood alg]
    with y hy m o s d e a
  exact ((closed_iff hχ hy s d (extract_nice o).2.1 a).mp (closed_extract hy.le m o s e)).1

omit [Hyp.API] [FluxTheory] in
/-- Get quiet cubic behavior from radial gauge, wall zero and the equation.
This step only uses FG theory. -/
theorem quiet_solution [FG.Theory] (hw : w ⬝ᵥ w = 1) (hh : SymSide h (put t w))
    (hH : niceM H (put t w))
    (eqn : ∀ᶠ y in side (put t w), dB z (base E) h y = (z y)^4 • H y)
    (rad : Here t w (RadialVar3 h))
    (zero : Here t w (fun p v => wall h p v = 0)) :
    Quiet h t w ∧ CubicTF (base E) h t w := by
  have ho : OrderM 4 (dB z (base E) h) (put t w) :=
    ((OrderM.of_nice hH).mul_powZ 4).congr_side
      (nice_dB (Collar.nice_z _) nice_base metric_base.det_ne hh.nice)
      (eqn.mono fun _ he => he.symm)
  have c := (order_dB hw side_base
    (Here.of_forall fun _ _ => radial3_base)
    (Here.of_forall fun _ _ => clean_base) hh rad).mp ho
  exact (cleanVar_quiet hw nice_base (side_base.wall_ne hw (radial3_base hw)) hh
    (rad.self hw) zero).mp (c.self hw)

variable {a : V4 F → Form1 E}

theorem quiet_seed [FG.Theory] (hw : w ⬝ᵥ w = 1)
    (ha : nice1 a (put t w)) (hH : SymSide H (put t w)) (hW : niceR W (put t w))
    (sk : ∀ᶠ y in side (put t w), Skew1 (a y))
    (alg : ∀ᶠ y in side (put t w), IsW (W y))
    (da : ∀ᶠ y in side (put t w), d1 a y = flux H W y)
    (zero : Here t w (fun p v => a (put p v) = 0))
    (rad : ∀ᶠ y in side (put t w), RadialVar (seed a) y) :
    Quiet (seed a) t w ∧ CubicTF (base E) (seed a) t w := by
  apply quiet_solution hw ⟨nice_seed ha, Eventually.of_forall (seed_symm a)⟩ hH.nice
  · filter_upwards [side_pos, ha.eventually.filter_mono side_le,
      hH.eventually.filter_mono side_le, hW.eventually.filter_mono side_le,
      (side_side sk).filter_mono side_le, (side_side alg).filter_mono side_le,
      (side_side da).filter_mono side_le]
    exact fun _ hy n s r g i d => (seed_solves hy.le n s r g i d).1
  · rw [Here.disk]
    filter_upwards [(nice_seed ha).eventually, side_side rad] with y n r z
    apply radialVar3_side (z_eq_zero.mp z) <;> rwa [Collar.put_tail]
  · exact zero.mono fun _ _ _ h => by simp [wall, gamma, FG.pack, seed, pt_zero, h]

omit [Hyp.API] [Collar.Theory] in
theorem gauge_generator {b : V4 F → M5 E}
    (hx : 0 ≤ z x) (hb : niceM b x) (sk : ∀ᶠ y in side x, Skew (b y))
    (ho : OrderM 3 h x) (hh : SymSide h x) (db : d0 b x = form h x) :
    wLie .ric (generator b) (rate b) (base E) x = h x := by
  rw [← seed_d0 hx hb sk]
  exact (congrArg (seedAt x) db).trans (seed_form hx ho hh)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart
