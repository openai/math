module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Suite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# The Einstein operators under magnification

We prepare for a Penrose limit at a null ray, zooming in the
transverse directions at different rates, and dividing the physical
metric by a². Here we develop the relevant scaling and covariance
identities for the Einstein operators, and criteria to pass them through
the limit in our order calculus.

* `Magnify`: changing a constant scale; polynomial continuity at a
  center (assuming, for convenience, that the background determinant
  there is fixed).
* `Blow`: magnification from a family of charts. `view` is the
  magnified field (with a scalar coefficient to undo oscillations).
  `watch` similarly transforms a compact Einstein term at the center,
  but multiplies it by a². `Blow.Converges.first`, `second`, `third`
  pass from the limits of views to the corresponding limits of
  watches; the new operator is at cosmological constant 0.
* Second half of the file: the particular weights in a Penrose limit.
  `PointShows.slice`: gauge slice for the limiting waves and recovering
  control before magnification.
  `PointShows.transverse`, `Blow.Center.transverse`: projecting the
  Einstein equation.
  `Blow.Center.read_weight`: transfer back.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd

open WAction
open scoped ZoomCalc.Fast.Table
open scoped ZoomCalc.Fast

namespace Magnify

section Rescale

open scoped DualNumber
attribute [local instance] Raw.dualRing Raw.dualAlg

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {ι : Type} [Fintype ι]
variable (c : R) (s : Raw.State ι R) (h k l : Raw.MJ ι R)

def rescaleJ (h : Raw.MJ ι R) : Raw.MJ ι R :=
  (h.1, c • h.2.1, c^2 • h.2.2)

def rescaleS (s : Raw.State ι R) : Raw.State ι R :=
  (rescaleJ c s.1, s.2)

theorem rescaleB :
    Raw.B (rescaleS c s) = c^2 • Raw.B s + (3 * (c^2-1)) • s.1.1 := by
  have e := EE.einstein_rescale (one_mul (1:R)) c (-3) s.1.1 s.2.1 s.1.2.1 s.1.2.2
  simp only [one_mul, one_smul] at e
  simp only [Raw.B, Raw.T, rescaleS, rescaleJ, ← e]
  unfold EE.einstein
  rw [add_assoc, ← add_smul]
  congr 2
  ring

section
omit [Fintype ι] [Algebra ℚ R]

theorem rescale_zero : rescaleJ c (0 : Raw.MJ ι R) = 0 := by
  simp [rescaleJ]

theorem rescale_duo :
    Raw.duoJ (rescaleJ c h) (rescaleJ c k) =
    rescaleJ (EE.duo c 0) (Raw.duoJ h k) := by
  refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) (funext fun _ => funext fun _ => ?_))
  all_goals simp only [rescaleJ, Raw.duoJ, EE.duo_pow, Pi.smul_apply, EE.duoM_smul, zero_smul, add_zero]

theorem rescale_const :
    Raw.constJ (rescaleJ c k) = rescaleJ (EE.duo c 0) (Raw.constJ k) := by
  rw [Raw.constJ, Raw.constJ, ← rescale_duo, rescale_zero]

end

theorem rescale_tangent :
    Raw.tangent (rescaleS c s) (rescaleJ c h) =
    rescaleS (EE.duo c 0) (Raw.tangent s h) :=
  Prod.ext (rescale_duo ..) rfl

open TrivSqZeroExt

section
omit [Fintype ι] [Algebra ℚ R]
variable (X Y : Matrix ι ι R[ε])

private theorem add_snd : (X+Y).map snd = X.map snd + Y.map snd := rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem mul_snd : (EE.duo c 0 • X).map snd = c • X.map snd := by
  ext
  simp [EE.duo]

private theorem error_snd :
    3 * ((EE.duo c 0)^2 - 1) = EE.duo (3 * (c^2-1)) 0 := by
  have e (f : R →+* R[ε]) : 3 * ((f c)^2 - 1) = f (3 * (c^2-1)) := by
    rw [map_mul, map_sub, map_pow, map_one, map_ofNat]
  exact e (algebraMap _ _)

end

theorem rescale_dB :
    Raw.dB (rescaleS c s) (rescaleJ c h) =
      c^2 • Raw.dB s h + (3 * (c^2-1)) • h.1 := by
  change (Raw.B (Raw.tangent _ _)).map snd = _
  rw [rescale_tangent, rescaleB, error_snd, EE.duo_pow, add_snd, mul_snd, mul_snd]
  rfl

theorem rescale_d2B :
    Raw.d2B (rescaleS c s) (rescaleJ c h) (rescaleJ c k) = c^2 • Raw.d2B s h k := by
  change (Raw.dB (Raw.tangent _ _) (Raw.constJ _)).map snd = _
  have e : (Raw.constJ k).1.map snd = 0 := rfl
  rw [rescale_tangent, rescale_const, rescale_dB, error_snd, EE.duo_pow,
    add_snd, mul_snd, mul_snd, e, smul_zero, add_zero]
  rfl

theorem rescale_d3B :
    Raw.d3B (rescaleS c s) (rescaleJ c h) (rescaleJ c k) (rescaleJ c l) =
      c^2 • Raw.d3B s h k l := by
  change (Raw.d2B (Raw.tangent _ _) (Raw.constJ _) (Raw.constJ _)).map snd = _
  rw [rescale_tangent, rescale_const, rescale_const, rescale_d2B, EE.duo_pow, mul_snd]
  rfl

end Rescale

/-! ## Changing a constant scale -/

section

variable {F E ι : Type} [Field F] [Field E] [Algebra F E]
  [Cal.Streets F] [Cal.Spots F F] [Cal.Spots F E] [Cal.Laws F E]
  [Fintype ι] [DecidableEq ι]
variable (c : F) (g h k l : Tensor ι F E) (x : ι → F)

theorem constantJ :
    wjet (fun _ => c) h x = rescaleJ (algebraMap F E c) (jet h x) := by
  have e : dz E (ι := ι) (fun _ => c) = 0 :=
    funext fun _ => funext fun _ => Cal.D_const _ _
  have d : ddz E (ι := ι) (fun _ => c) = 0 := by
    unfold ddz
    rw [e]
    exact funext fun _ => Matrix.ext fun _ _ => Cal.D_const _ 0
  rw [wjet, d, e]
  simp only [Raw.weight, Pi.zero_apply, Matrix.zero_apply, mul_zero, zero_smul,
    add_zero, smul_zero, sub_zero]
  rfl

theorem oneJ : wjet (fun _ => 1) h x = jet h x := by
  rw [constantJ, map_one]
  simp [rescaleJ]

theorem cwJ :
    wjet (fun _ => c) h x = rescaleJ (algebraMap F E c) (wjet (fun _ => 1) h x) := by
  rw [oneJ, constantJ]

theorem cwS :
    data (fun _ => c) 0 g x = rescaleS (algebraMap F E c) (data (fun _ => 1) 0 g x) :=
  Prod.ext (cwJ ..) rfl

variable [Algebra ℚ E]

theorem cw_dB :
    dB (fun _ => c) g h x =
      (algebraMap F E c)^2 • dB (fun _ => 1) g h x +
        (3 * ((algebraMap F E c)^2-1)) • h x := by
  change Raw.dB (data _ 0 _ _) (wjet _ _ _) = _
  rw [cwS, cwJ, rescale_dB]
  rfl

theorem cw_d2B :
    d2B (fun _ => c) g h k x =
      (algebraMap F E c)^2 • d2B (fun _ => 1) g h k x := by
  change Raw.d2B (data _ 0 _ _) (wjet _ _ _) (wjet _ _ _) = _
  rw [cwS, cwJ c h, cwJ c k, rescale_d2B]
  rfl

theorem cw_d3B :
    d3B (fun _ => c) g h k l x =
      (algebraMap F E c)^2 • d3B (fun _ => 1) g h k l x := by
  change Raw.d3B (data _ 0 _ _) (wjet _ _ _) (wjet _ _ _) (wjet _ _ _) = _
  rw [cwS, cwJ c h, cwJ c k, cwJ c l, rescale_d3B]
  rfl

theorem bare :
    EE.Spot.einstein 0 g x = B (fun _ => 1) g x + (3 : E) • g x := by
  change _ = Raw.B (data _ 0 _ _) + _
  rw [data, oneJ]
  simp only [Raw.B, Raw.T, EE.Spot.einstein, EE.einstein, jet,
    add_assoc, ← add_smul]
  rw [← add_sub_right_comm, neg_add_cancel]

end

open ZoomCalc
open scoped Matrix

variable [Zoom]
variable {S : Samples}

/-! ## Passing variations through a limit -/

private def through (S : Samples) : EE.Rel (K → KC) KC where
  r _ := PointShows S 0
  mono h _ := h
  add h k := h.add k
  mul h k := h.mul k
  neg h := h.neg
  zero := Shows.const 0
  one := Shows.const 1
  half := Shows.const EE.half

section
variable {g : K → Form} {G : Form}

private theorem stacked (a : PointShows S 0 g G) :
    (through S).mat 0 (Raw.stackM g) G :=
  fun i j => a.entry i j

private theorem unstacked (a : (through S).mat 0 (Raw.stackM g) G) : PointShows S 0 g G :=
  Shows.matrix fun i j => a i j

theorem limit_det (a : PointShows S 0 g G) :
    PointShows S 0 (fun j => (g j).det) G.det :=
  Shows.congr_left ((through S).det (stacked a))
    (fun j _ _ _ => (Pi.evalRingHom (fun _ => KC) j).map_det (Raw.stackM g))

theorem limit_adj (a : PointShows S 0 g G) :
    PointShows S 0 (fun j => (g j).adjugate) G.adjugate :=
  Shows.matrix fun i k =>
    Shows.congr_left ((through S).adjugate (stacked a) i k) fun j _ _ _ =>
      congrArg (fun u : Form => u i k)
        ((Pi.evalRingHom (fun _ => KC) j).map_adjugate (Raw.stackM g))

theorem limit_inv [ArcTheory] [Catalyst.Theory] (a : PointShows S 0 g G)
    (b : ∃ c, ∀ j ∈ S.set, (g j).det = c) :
    PointShows S 0 (fun j => (g j)⁻¹) G⁻¹ := by
  obtain ⟨c, h⟩ := b
  have e : G.det = c :=
    (Shows.congr_left (limit_det a) (fun j hj _ _ => h j hj)).unique
      (Shows.const c) (Set.mem_univ ())
  rw [Matrix.inv_def G, e]
  exact ((Shows.const _).smul (limit_adj a)).congr_left
    (fun _ hj _ _ => by dsimp only; rw [Matrix.inv_def, h _ hj])

end

abbrev Field4 := KV 4 → Form

variable {M : Mesh (KV 4)} {x : KV 4}

section

variable {g h k l : K → Field4} {G H U V : Field4}
variable (c : M.Cozy) (hx : x ∈ M.s)
include c hx

variable [ArcTheory] [Cal.ZoomTheory]

private theorem stackJ (a : Shows S M.pad 0 h H) :
    (through S).jet 0 0 (Raw.stackJet fun j => wjet (fun _ => 1) (h j) x)
      (wjet (fun _ => 1) H x) := by
  simp only [oneJ]
  exact
    ⟨stacked (a.point hx),
     fun i r s => (((a.entry r s).diff c (Pi.single i 1)).point hx),
     fun i j r s => ((((a.entry r s).diff c (Pi.single j 1)).diff c (Pi.single i 1)).point hx)⟩

variable (bg : Shows S M.pad 0 g G)
variable (det : ∃ v, ∀ j ∈ S.set, (g j x).det = v)
variable [Catalyst.Theory]
include bg det

private theorem stackS :
    (through S).state 0 0 (Raw.stackState fun j => data (fun _ => 1) 0 (g j) x)
      (data (fun _ => 1) 0 G x) :=
  ⟨stackJ c hx bg, stacked (limit_inv (bg.point hx) det), Shows.const 0⟩

theorem limit_dB
    (hh : Shows S M.pad 0 h H) :
    PointShows S 0
      (fun j => dB (fun _ => 1) (g j) (h j) x)
      (dB (fun _ => 1) G H x) := by
  have a := (through S).dT .ein (stackS c hx bg det)
    (stackJ c hx hh)
  rw [← Raw.stack_dT] at a
  exact unstacked a

theorem limit_d2B
    (hh : Shows S M.pad 0 h H) (hk : Shows S M.pad 0 k U) :
    PointShows S 0
      (fun j => d2B (fun _ => 1) (g j) (h j) (k j) x)
      (d2B (fun _ => 1) G H U x) := by
  have a := (through S).d2T .ein (stackS c hx bg det)
    (stackJ c hx hh) (stackJ c hx hk)
  rw [← Raw.stack_d2T] at a
  exact unstacked a

theorem limit_d3B
    (hh : Shows S M.pad 0 h H) (hk : Shows S M.pad 0 k U) (hl : Shows S M.pad 0 l V) :
    PointShows S 0
      (fun j => d3B (fun _ => 1) (g j) (h j) (k j) (l j) x)
      (d3B (fun _ => 1) G H U V x) := by
  have a := (through S).d3T .ein (stackS c hx bg det)
    (stackJ c hx hh) (stackJ c hx hk) (stackJ c hx hl)
  rw [← Raw.stack_d3T] at a
  exact unstacked a

end

end Magnify

open ZoomCalc Magnify
open scoped Matrix

variable [Zoom]

/-! ## Magnifying around a center -/

structure Blow where
  S : Samples
  f : K → KV 4 → KV 4
  x : KV 4
  g : Field4

namespace Blow

variable (b : Blow)

def rho (j : K) (y : KV 4) :=
  (b.S.a j * omega (b.f j y))⁻¹

def pull (j : K) : Field4 → Field4 :=
  WAction.pull (b.f j) (b.rho j)

def base (j : K) := b.pull j b.g

def view (σ : K → KC) (h : K → Field4) (j : K) :=
  σ j • b.pull j (h j)

def watch (σ : K → KC) (u : K → Field4) (j : K) :=
  b.S.a j ^ 2 • b.view σ u j b.x

def Sym (h : K → Field4) :=
  ∀ j ∈ b.S.set, SymAt (h j) (b.f j b.x)

structure Valid : Prop where
  forward (j) : j ∈ b.S.set → Cal.niceV (b.f j) b.x
  invert (j) : j ∈ b.S.set → (Cal.Jac (b.f j) b.x).det ≠ 0
  nice (j) : j ∈ b.S.set → Cal.nice omega (b.f j b.x)
  inside (j) : j ∈ b.S.set → omega (b.f j b.x) ≠ 0
  metric (j) : j ∈ b.S.set → EE.Spot.IsMetricAt b.g (b.f j b.x)

structure Converges (M : Mesh (KV 4)) (G : Field4) : Prop extends Valid b where
  cozy : M.Cozy
  mem : b.x ∈ M.s
  base : Shows b.S M.pad 0 b.base G
  det : ∃ v, ∀ j ∈ b.S.set, (b.base j b.x).det = v

variable {b}
variable {j : K}
variable {h k l : K → Field4}
variable {σ τ υ : K → KC}

private theorem square_inv (a : K) (ha : a ≠ 0) :
    algebraMap K KC (a^2) * (algebraMap K KC a⁻¹)^2 = 1 := by
  rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ ha, one_pow, map_one]

private theorem unscale (a : K) (ha : a ≠ 0) (u : Form) :
    a^2 • ((algebraMap K KC a⁻¹)^2 • u) = u := by
  rw [← IsScalarTower.algebraMap_smul KC, smul_smul, square_inv a ha, one_smul]

namespace Valid

theorem ne_rho (v : b.Valid) (hj : j ∈ b.S.set) : b.rho j b.x ≠ 0 :=
  inv_ne_zero (mul_ne_zero (b.S.ne hj) (v.inside _ hj))

variable [Cal.ZoomTheory]

theorem nice_rho (v : b.Valid) (hj : j ∈ b.S.set) : Cal.nice (b.rho j) b.x :=
  ((Cal.nice_const _).mul ((v.nice _ hj).comp (v.forward _ hj))).inv
    (mul_ne_zero (b.S.ne hj) (v.inside _ hj))

theorem clean (v : b.Valid) (s : b.Sym h) (hj : j ∈ b.S.set) :
    Cal.niceM (b.pull j (h j)) b.x :=
  nice_pull (v.forward _ hj) (v.nice_rho hj) (s _ hj).nice

variable [WAction.Theory]

theorem covariance (v : b.Valid) (hj : j ∈ b.S.set) :
    Covariant (b.f j) (b.rho j) omega (fun _ => (b.S.a j)⁻¹) b.g b.x 0 0 0 := by
  refine WAction.Theory.covariant (Fintype.card_fin _) (v.forward _ hj)
    (v.invert _ hj) (v.nice_rho hj) (v.ne_rho hj)
    (v.nice _ hj) (v.inside _ hj) ?_ (v.metric _ hj) 0 0 0 (by simp)
  have e := ((v.nice _ hj).comp (v.forward _ hj)).eventually_ne (v.inside _ hj)
  exact e.mono fun _ hy => by rw [rho, mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]

theorem watch_dB (v : b.Valid) (s : b.Sym h) (hj : j ∈ b.S.set) :
    b.watch σ (fun i => dB omega b.g (h i)) j =
      dB (fun _ => 1) (b.base j) (b.view σ h j) b.x +
        (3 * (1 - algebraMap K KC (b.S.a j ^ 2))) • b.view σ h j b.x := by
  let z' (_ : KV 4) := (b.S.a j)⁻¹
  have e : b.view σ (fun i => dB omega b.g (h i)) j b.x =
      dB z' (b.base j) (b.view σ h j) b.x :=
    ((dB_slot z' (b.base j) _).smul _ (v.clean s hj)).trans
      (congrArg (σ j • ·) ((v.covariance hj).dT_pull .ein (s _ hj)))
      |>.symm
  rw [watch, e, cw_dB, smul_add, unscale _ (b.S.ne hj),
    ← IsScalarTower.algebraMap_smul KC, smul_smul, mul_left_comm _ 3,
    mul_sub, square_inv _ (b.S.ne hj), mul_one]

theorem watch_d2B (v : b.Valid) (s : b.Sym h) (t : b.Sym k) (hj : j ∈ b.S.set) :
    b.watch (σ * τ) (fun i => d2B omega b.g (h i) (k i)) j =
      d2B (fun _ => 1) (b.base j) (b.view σ h j) (b.view τ k j) b.x := by
  have e : b.view (σ * τ) (fun i => d2B omega b.g (h i) (k i)) j b.x =
      d2B (fun _ => (b.S.a j)⁻¹) (b.base j) (b.view σ h j) (b.view τ k j) b.x := by
    unfold view
    rw [(d2B_slot1 ..).smul _ (v.clean s hj), (d2B_slot2 ..).smul _ (v.clean t hj),
      smul_smul]
    exact congrArg ((σ j * τ j) • ·)
      ((v.covariance hj).d2T_pull .ein (s _ hj) (t _ hj)).symm
  rw [watch, e, cw_d2B, unscale _ (b.S.ne hj)]

theorem watch_d3B (v : b.Valid) (s : b.Sym h) (t : b.Sym k) (r : b.Sym l) (hj : j ∈ b.S.set) :
    b.watch (σ * τ * υ) (fun i => d3B omega b.g (h i) (k i) (l i)) j =
      d3B (fun _ => 1) (b.base j) (b.view σ h j) (b.view τ k j) (b.view υ l j) b.x := by
  have e : b.view (σ * τ * υ) (fun i => d3B omega b.g (h i) (k i) (l i)) j b.x =
      d3B (fun _ => (b.S.a j)⁻¹) (b.base j) (b.view σ h j) (b.view τ k j) (b.view υ l j) b.x := by
    unfold view
    rw [(d3B_slot1 ..).smul _ (v.clean s hj), (d3B_slot2 ..).smul _ (v.clean t hj),
      (d3B_slot3 ..).smul _ (v.clean r hj), smul_smul, smul_smul]
    exact congrArg ((σ j * τ j * υ j) • ·)
      ((v.covariance hj).d3T_pull .ein (s _ hj) (t _ hj) (r _ hj)).symm
  rw [watch, e, cw_d3B, unscale _ (b.S.ne hj)]

end Valid

variable {M : Mesh (KV 4)} {G H U V : Field4} {m : ℤ}

namespace Converges

variable [ArcTheory] [Cal.ZoomTheory] [Catalyst.Theory] [WAction.Theory]
variable (c : b.Converges M G)
include c

theorem second (s : b.Sym h) (t : b.Sym k)
    (a : Shows b.S M.pad 0 (b.view σ h) H) (e : Shows b.S M.pad 0 (b.view τ k) U) :
    PointShows b.S 0
      (b.watch (σ * τ) (fun i => d2B omega b.g (h i) (k i)))
      (d2B (fun _ => 1) G H U b.x) :=
  (limit_d2B c.cozy c.mem c.base c.det a e).congr_left
    (fun _ hj _ _ => (c.toValid.watch_d2B s t hj).symm)

theorem third (s : b.Sym h) (t : b.Sym k) (r : b.Sym l)
    (a : Shows b.S M.pad 0 (b.view σ h) H) (e : Shows b.S M.pad 0 (b.view τ k) U)
    (d : Shows b.S M.pad 0 (b.view υ l) V) :
    PointShows b.S 0
      (b.watch (σ * τ * υ) (fun i => d3B omega b.g (h i) (k i) (l i)))
      (d3B (fun _ => 1) G H U V b.x) :=
  (limit_d3B c.cozy c.mem c.base c.det a e d).congr_left
    (fun _ hj _ _ => (c.toValid.watch_d3B s t r hj).symm)

private theorem first0 (s : b.Sym h) (a : Shows b.S M.pad 0 (b.view σ h) H) :
    PointShows b.S 0 (b.watch σ (fun i => dB omega b.g (h i)))
      (dB (fun _ => 1) G H b.x + (3 : KC) • H b.x) := by
  have d : PointShows b.S 0 (fun j => algebraMap K KC (b.S.a j ^ 2)) 0 :=
    ((Shows.monomial 2).ofK.order.lower (by decide : (0 : ℤ) < 2)).congr_left
      (fun _ _ _ _ => by rw [zpow_ofNat]; rfl)
  have e : PointShows b.S 0
      (fun j => 3 * (1 - algebraMap K KC (b.S.a j ^ 2))) 3 := by
    simpa only [sub_zero, mul_one, add_zero] using (Shows.const 3).mul ((Shows.const 1).sub d)
  exact ((limit_dB c.cozy c.mem c.base c.det a).add
    (e.smul (a.point c.mem))).congr_left (fun _ hj _ _ => (c.toValid.watch_dB s hj).symm)

theorem first (s : b.Sym h) (a : Shows b.S M.pad m (b.view σ h) H) :
    PointShows b.S m (b.watch σ (fun i => dB omega b.g (h i)))
      (dB (fun _ => 1) G H b.x + (3 : KC) • H b.x) := by
  let δ j := b.S.a j ^ (-m) • σ j
  have e (u) (j y) : b.view δ u j y = b.S.a j ^ (-m) • b.view σ u j y :=
    smul_assoc (b.S.a j ^ (-m)) (σ j) (b.pull j (u j) y)
  have t : Shows b.S M.pad 0 (b.view δ h) H := by
    rw [← neg_add_cancel m]
    exact (a.scale (-m)).congr_left fun _ _ _ _ => (e ..).symm
  have k := (c.first0 s t).scale m
  rw [add_zero] at k
  refine k.congr_left fun j hj _ _ => ?_
  rw [watch, watch, e, smul_comm (b.S.a j ^ 2), zpow_neg,
    smul_inv_smul₀ (zpow_ne_zero m (b.S.ne hj))]

end Converges

end Blow

/-! ## Point limit helpers -/

variable {S : Samples} {m n : ℤ}

section
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A]
variable {u v : K → A} {b c : A}

variable [AddCommGroup A] [Module K A]

theorem PointShows.congr (h : PointShows S m u b) (e : ∀ j ∈ S.set, u j = v j) :
    PointShows S m v b :=
  Shows.congr_left h fun j hj _ _ => e j hj

theorem PointOrder.congr (h : PointOrder S m u) (e : ∀ j ∈ S.set, u j = v j) :
    PointOrder S m v :=
  Order.congr h fun j hj _ _ => e j hj

theorem PointShows.order (h : PointShows S m u b) : PointOrder S m u :=
  Shows.order h

theorem PointShows.const [PriceFinite A] (b : A) : PointShows S 0 (fun _ => b) b :=
  Shows.const b

theorem PointOrder.const [PriceFinite A] (b : A) : PointOrder S 0 (fun _ => b) :=
  (PointShows.const b).order

theorem PointShows.scale (h : PointShows S m u b) (n : ℤ) :
    PointShows S (n+m) (fun j => S.a j ^ n • u j) b :=
  Shows.scale h n

theorem PointShows.unscale (h : PointShows S m (fun j => S.a j ^ n • u j) b) :
    PointShows S (m-n) u b := by
  rw [sub_eq_neg_add]
  exact (h.scale (-n)).congr fun _ hj => by rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ (S.ne hj))]

variable [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem PointOrder.lower (h : PointOrder S m u) (e : n < m) : PointShows S n u 0 :=
  Order.lower h e

theorem PointOrder.mono (h : PointOrder S m u) (e : n ≤ m) : PointOrder S n u :=
  Order.mono h e

variable [ArcTheory] [Catalyst.Theory]

theorem PointShows.eq (h : PointShows S m u b) (k : PointShows S m v c)
    (e : ∀ j ∈ S.set, u j = v j) : b = c :=
  Shows.unique (h.congr e) k (Set.mem_univ ())

theorem PointShows.high (h : PointShows S m u b) (k : PointOrder S n u) (e : m < n) :
    b = 0 :=
  h.eq (k.lower e) (fun _ _ => rfl)

end

/-! ## Matrix helpers -/

section
variable {ι κ : Type}

def castV (v : ι → K) : ι → KC := algebraMap K KC ∘ v
def castM (u : Matrix ι κ K) : Matrix ι κ KC := u.map (algebraMap K KC)

theorem mk_K (a : K) : (a : KC) = KC.mk a 0 := by
  ext <;> simp

theorem castV_wash (v : ι → K) : castV v = Tint.wash v :=
  funext fun _ => mk_K _

theorem castM_wash (u : Matrix ι κ K) : castM u = Tint.wash u :=
  Matrix.ext fun _ _ => mk_K _

theorem castV_eq (v : ι → K) : castV v = algebraMap K KC ∘ v := rfl

theorem castM_eq (u : Matrix ι κ K) : castM u = u.map (algebraMap K KC) := rfl

theorem castM_transpose (u : Matrix ι κ K) : castM uᵀ = (castM u)ᵀ := rfl

theorem castM_mulVec [Fintype κ] (u : Matrix ι κ K) (v : κ → K) :
    castM u *ᵥ castV v = castV (u *ᵥ v) :=
  funext fun _ => ((algebraMap K KC).map_mulVec u v _).symm

variable [Fintype ι] [DecidableEq ι]

theorem castM_mul (u v : Matrix ι ι K) : castM (u*v) = castM u * castM v :=
  map_mul (algebraMap K KC).mapMatrix u v

theorem castM_det (u : Matrix ι ι K) : (castM u).det = u.det :=
  ((algebraMap K KC).map_det u).symm

omit [Fintype ι] in
theorem castM_diag (v : ι → K) :
    castM (Matrix.diagonal v) = Matrix.diagonal (castV v) := by
  ext i j : 1
  by_cases e : i=j
  · subst j
    simp [castM, castV]
  · simp [castM, e]

end

/-- Matrix of the bilinear form in the J frame. -/
def frame (J : Sq 4 K) (h : Form) : Form :=
  (castM J)ᵀ * h * castM J

theorem frame_mul (J M) (h) : frame (J*M) h = frame M (frame J h) := by
  unfold frame
  rw [castM_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem frame_sym {h : Form} (J) (hs : h.IsSymm) : (frame J h).IsSymm := by
  unfold frame
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs, Matrix.mul_assoc]

theorem frame_smul {F : Type} [Monoid F] [DistribMulAction F KC]
    [IsScalarTower F KC KC] [SMulCommClass F KC KC]
    (a : F) (J) (h) : frame J (a • h) = a • frame J h := by
  unfold frame
  rw [Matrix.mul_smul, Matrix.smul_mul]

def frameL (J : Sq 4 K) : Form →ₗ[KC] Form where
  toFun := frame J
  map_add' _ _ := by rw [frame, mul_add, add_mul]; rfl
  map_smul' _ _ := frame_smul ..

theorem of_order_frame {J : Sq 4 K} (det : J.det ≠ 0)
    {h : K → Form} (a : PointOrder S m (fun j => frame J (h j))) :
    PointOrder S m h := by
  refine Order.congr (a.linear ((frameL J⁻¹).restrictScalars K)) (fun j _ _ _ => ?_)
  change frame J⁻¹ (frame J (h j)) = _
  have one : castM (1 : Sq 4 K) = 1 := map_one (algebraMap K KC).mapMatrix
  rw [← frame_mul, J.mul_nonsing_inv (isUnit_iff_ne_zero.mpr det),
    frame, one, Matrix.transpose_one, one_mul, mul_one]

theorem frame_mulVec {J : Sq 4 K} (h) {t t' : Note} (e : castM J *ᵥ t = t') :
    frame J h *ᵥ t = (castM J)ᵀ *ᵥ (h *ᵥ t') := by
  rw [frame, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec]

/-! ## Weights for a Penrose limit -/

def wt (i : Fin 4) : ℤ := if i = 0 then 2 else if i = 1 then 0 else 1

def deltaM (a : K) : Sq 4 K :=
  Matrix.diagonal fun i => a ^ wt i

def boost (a : K) (h : Form) :=
  a ^ (-2 : ℤ) • frame (deltaM a) h

theorem boost_sym {h : Form} (a) (hs : h.IsSymm) :
    (boost a h).IsSymm :=
  (frame_sym _ hs).smul _

theorem frame_delta {a : K} (ha : a ≠ 0) (h) (i k) :
    frame (deltaM a) h i k = a ^ (wt i + wt k) • h i k := by
  rw [frame, deltaM, castM_diag, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Algebra.smul_def, zpow_add₀ ha, map_mul]
  exact mul_right_comm ..

theorem boost_entry {a : K} (ha : a ≠ 0) (h) (i k) :
    boost a h i k = a ^ (wt i + wt k - 2) • h i k := by
  rw [boost, Matrix.smul_apply, frame_delta ha, smul_smul, ← zpow_add₀ ha,
    ← sub_eq_neg_add]

theorem boost_smul (a : K) (u : KC) (h) :
    boost a (u • h) = u • boost a h := by
  rw [boost, frame_smul, smul_comm]; rfl

theorem det_delta (a : K) : (deltaM a).det = a ^ 4 := by
  simp [deltaM, Fin.prod_univ_four, wt, zpow_ofNat]
  ring

theorem det_frame (J : Sq 4 K) (h) : (frame J h).det = J.det ^ 2 • h.det := by
  rw [frame, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, castM_det, sq,
    Algebra.smul_def, map_mul]
  exact mul_right_comm ..

theorem det_boost {a : K} (ha : a ≠ 0) (h) :
    (boost a h).det = h.det := by
  rw [boost, Matrix.det_smul_of_tower, det_frame, det_delta,
    smul_smul, Fintype.card_fin, zpow_neg, zpow_ofNat, inv_pow, ← pow_mul, ← pow_mul]
  change ((a ^ 8)⁻¹ * a ^ 8) • _ = _
  rw [inv_mul_cancel₀ (pow_ne_zero _ ha), one_smul]

theorem PointShows.of_boost {h : K → Form} {H}
    (a : PointShows S m (fun j => boost (S.a j) (h j)) H) (i k) :
    PointShows S (m - (wt i + wt k - 2)) (fun j => h j i k) (H i k) :=
  unscale (PointShows.congr (a.entry i k) fun _ hj => boost_entry (S.ne hj) _ _ _)

theorem PointShows.sym [ArcTheory] [Catalyst.Theory] {h : K → Form} {H}
    (a : PointShows S m h H) (e : ∀ j ∈ S.set, (h j).IsSymm) :
    H.IsSymm :=
  Matrix.IsSymm.ext fun _ _ => PointShows.eq (a.entry ..) (a.entry ..) fun _ hj => (e _ hj).apply ..

/-! ## Slice passage

A pole exclusion and gauge slice lemma. A form has a given limit
(in the sense of order m) after boosting. Using also its contraction
against T, where the first component of T is nonzero,
we can control the order before boosting, and show the limit
lies in the plane-wave slice: the 0 row vanishes. -/

private theorem tap_row {u : K → Form} {t : Note} (t0 : t 0 ≠ 0) (i)
    (a : PointOrder S m (fun j => u j *ᵥ t))
    (b : ∀ k, k ≠ 0 → PointOrder S m (fun j => u j i k)) :
    PointOrder S m (fun j => u j i 0) := by
  let rest (j : K) := ∑ k ∈ Finset.univ.erase 0, u j i k * t k
  have h : PointOrder S (m+0) rest :=
    Order.sum (G := fun j _ k => u j i k * t k)
      (fun _ hk => (b _ (Finset.mem_erase.mp hk).1).mul (Order.const _))
  rw [add_zero] at h
  have l := ((a.apply i).sub h).mul (Order.const ((t 0)⁻¹))
  rw [add_zero] at l
  refine Order.congr l fun j _ _ _ => ?_
  change ((u j i ⬝ᵥ t) - rest j) * (t 0)⁻¹ = _
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  change (_ + rest j - rest j) * _ = _
  rw [add_sub_cancel_right, mul_inv_cancel_right₀ t0]

theorem PointShows.slice [ArcTheory] [Catalyst.Theory]
    {u : K → Form} {H} (a : PointShows S m (fun j => boost (S.a j) (u j)) H)
    {t : Note} (t0 : t 0 ≠ 0) (tap : PointOrder S (m+1) (fun j => u j *ᵥ t))
    (s : ∀ j ∈ S.set, (u j).IsSymm) :
    PointOrder S m u ∧ ∀ i, H 0 i = 0 := by
  have z : wt 0 = 2 := rfl
  have wt0 (i) : 0 ≤ wt i := by unfold wt; split_ifs <;> decide
  have wt1 (i) (hi : i ≠ 0) : wt i ≤ 1 := by rw [wt, ite_eq_right hi]; split <;> decide
  have row (i k) :
      PointOrder S (m+1-wt i) (fun j => u j i k) := by
    have g (k) (hk : k ≠ 0) := (a.of_boost i k).order.mono
      (show m+1-wt i ≤ _ by have := wt1 k hk; omega)
    rcases eq_or_ne k 0 with rfl|hk
    · exact tap_row t0 i (tap.mono (sub_le_self _ (wt0 i))) g
    · exact g k hk
  have col (i k) : PointOrder S (m+1-wt k) (fun j => u j i k) :=
    (row k i).congr fun _ hj => (s _ hj).apply ..
  constructor
  · refine Order.matrix fun i k => ?_
    have g (k) (hk : k ≠ 0) :=
      (col i k).mono (show m ≤ _ by have := wt1 k hk; omega)
    rcases eq_or_ne k 0 with rfl|hk
    · exact tap_row t0 i (tap.mono (by omega)) g
    · exact g k hk
  · exact fun i => (a.of_boost 0 i).high (col 0 i) (by omega)

/-! ## Projected Einstein equation

An error term invisible against a hyperplane remains invisible there
after taking a limit, provided the hyperplane is well-behaved. Use
this at a center where the hyperplane *before* magnification is fixed,
and the limiting hyperplane is the coordinate one. The resulting
`Transverse` is the condition for the plane equation. -/

def Blind (b : Note) (e : Form) : Prop :=
  ∀ (x y : Note), b ⬝ᵥ x = 0 → b ⬝ᵥ y = 0 → x ⬝ᵥ (e *ᵥ y) = 0

def Transverse (e : Form) : Prop :=
  ∀ i, i ≠ 1 → ∀ k, k ≠ 1 → e i k = 0

namespace Blind

open Matrix

variable {b : Note} {e : Form}

theorem frame (h : Blind b e) (J) : Blind ((castM J)ᵀ *ᵥ b) (frame J e) := by
  intro x y hx hy
  rw [mulVec_transpose, ← dotProduct_mulVec] at hx hy
  rw [Laurent.frame, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  exact h _ _ hx hy

theorem cmul (h : Blind b e) (a : KC) : Blind b (a • e) := by
  intro x y hx hy
  rw [smul_mulVec, dotProduct_smul, h x y hx hy, smul_zero]

theorem real (h : Blind b e) (a : K) : Blind b (a • e) := by
  rw [← IsScalarTower.algebraMap_smul KC]
  exact h.cmul _

theorem jump {v : Note} (h : e + EE.sym b v = 0) : Blind b e := by
  rw [eq_neg_of_add_eq_zero_left h]
  intro x y hx hy
  change _ ⬝ᵥ (-(vecMulVec b v + vecMulVec v b) *ᵥ y) = 0
  rw [neg_mulVec, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hy,
    MulOpposite.op_zero, zero_smul, add_zero, dotProduct_neg, dotProduct_smul,
    dotProduct_comm x b, hx, smul_zero, neg_zero]

end Blind

private def test (b : Note) (i : Fin 4) (a : K) : Note :=
  Pi.single i 1 - a ^ wt i • (Pi.single 1 (b i / b 1) : Note)

private theorem test_orth {b : Note} (h : b 1 ≠ 0) (i : Fin 4) (a : K) :
    ((castM (deltaM a))ᵀ *ᵥ b) ⬝ᵥ test b i a = 0 := by
  rw [test, dotProduct_sub, dotProduct_smul, dotProduct_single, dotProduct_single,
    deltaM, castM_diag, Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  simp only [castV, Function.comp_apply]
  rw [show wt 1 = 0 from rfl, zpow_zero, map_one, mul_one, one_mul,
    mul_div_cancel₀ _ h, Algebra.smul_def, sub_self]

theorem PointShows.transverse [ArcTheory] [Catalyst.Theory]
    {u : K → Form} {H : Form}
    (a : PointShows S m u H)
    {b : Note} (hb : b 1 ≠ 0)
    (h : ∀ j ∈ S.set, Blind ((castM (deltaM (S.a j)))ᵀ *ᵥ b) (u j)) :
    Transverse H := by
  have t (i) (hi : i ≠ 1) :
      PointShows S 0 (fun j => test b i (S.a j)) (Pi.single i 1) := by
    have r := (PointShows.const (S := S) (Pi.single 1 (b i / b 1) : Note)).scale (wt i)
    rw [add_zero] at r
    have lo : 0 < wt i := by unfold wt; split_ifs <;> decide
    simpa only [sub_zero] using! (Shows.const (Pi.single i 1)).sub (r.order.lower lo)
  intro i hi k hk
  let v := a.mulVec (t k hk)
  let w := (t i hi).dot v
  have d : Pi.single i 1 ⬝ᵥ (H *ᵥ Pi.single k 1) = 0 :=
    Shows.unique (Shows.congr_left (f' := fun _ _ => 0) w
      (fun _ hj _ _ => h _ hj _ _ (test_orth hb ..) (test_orth hb ..))) Shows.zero (Set.mem_univ ())
  simpa [single_dotProduct, Matrix.mulVec, dotProduct_single] using d

/-! ## Centered magnification -/

namespace Blow

structure Center (b : Blow) (x : KV 4) (J : Sq 4 K) : Prop where
  at_x (j) : j ∈ b.S.set → b.f j b.x = x
  jac (j) : j ∈ b.S.set → Cal.Jac (b.f j) b.x = J * deltaM (b.S.a j)

variable {b : Blow} {x : KV 4} {J : Sq 4 K} {j : K}

theorem pull_at {y} (h : Cal.Jac (b.f j) y = J * deltaM (b.S.a j)) (u) :
    b.pull j u y =
      ((omega (b.f j y)) ^ 2)⁻¹ • boost (b.S.a j) (frame J (u (b.f j y))) := by
  change b.rho j y ^ 2 • frame (Cal.Jac (b.f j) y) (u (b.f j y)) = _
  rw [rho, inv_pow, mul_pow, mul_inv_rev, mul_smul, h, frame_mul,
    boost, zpow_neg, zpow_ofNat]

namespace Center

theorem pull (g : b.Center x J) (hj : j ∈ b.S.set) (u) :
    b.pull j u b.x =
      ((omega x) ^ 2)⁻¹ • boost (b.S.a j) (frame J (u x)) := by
  rw [pull_at (g.jac _ hj), g.at_x _ hj]

theorem det (g : b.Center x J) :
    ∃ v, ∀ j ∈ b.S.set, (b.base j b.x).det = v := by
  refine ⟨(((omega x) ^ 2)⁻¹)^4 • (frame J (b.g x)).det, fun _ hj => ?_⟩
  rw [base, g.pull hj, Matrix.det_smul_of_tower, det_boost (b.S.ne hj), Fintype.card_fin]

variable {σ : K → KC} {u : K → Field4} {H : Form}

theorem transverse [ArcTheory] [Catalyst.Theory]
    (g : b.Center x J) (a : PointShows b.S m (b.watch σ u) H)
    {t : Note} (ht : ((castM J)ᵀ *ᵥ t) 1 ≠ 0)
    (h : ∀ j ∈ b.S.set, Blind t (u j x)) :
    Transverse H := by
  refine a.transverse ht fun j hj => ?_
  rw [watch, view, Pi.smul_apply, g.pull hj, boost]
  exact (((((h j hj).frame J).frame _).real _).real _ |>.cmul _).real _

/-- Transfer a watched limit back into compact variables,
with the weights shifting the orders. -/
theorem read_weight (g : b.Center x J) (nz : omega x ≠ 0)
    (a : PointShows b.S m (b.watch σ u) H) (i k) :
    PointShows b.S (m - (wt i + wt k))
      (fun j => σ j * frame J (u j x) i k)
      (omega x ^ 2 • H i k) := by
  refine PointShows.unscale ?_
  have d := (Shows.const (omega x ^ 2)).smul (a.entry i k)
  rw [zero_add] at d
  refine d.congr_left fun j hj _ _ => ?_
  rw [watch, view, Pi.smul_apply, g.pull hj, smul_comm (σ j),
    smul_comm (b.S.a j ^ 2), Matrix.smul_apply, smul_inv_smul₀ (pow_ne_zero _ nz),
    ← boost_smul, Matrix.smul_apply, boost_entry (b.S.ne hj), smul_smul]
  rw [← zpow_ofNat, ← zpow_add₀ (b.S.ne hj), add_sub_cancel]
  rfl

end Center

theorem watch_add (σ) (u v) : b.watch σ (u+v) = b.watch σ u + b.watch σ v := by
  funext j
  simp only [watch, view, pull, WAction.pull, Pi.smul_apply, Pi.add_apply,
    mul_add, add_mul, smul_add]

end Blow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
