module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.ShortTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI

/-!
# The short Cauchy solvers: acceleration

For Gaussian-normal perturbations write the tangential equation
`(L h)ₜₜ = fₜₜ` as an equation with LHS the second normal derivative,
RHS `accelerate G f h`. Here "tt" denotes **all** tangential slots.
The highest normal derivative in `accelerate` cancels.

This file: basic properties, especially closure using a scalar
`ModuleRule`: a class of scalar fields closed under natural operations
is stable under taking slots of the acceleration; for `L` we use
`Invoice`. Later we use this also to preserve angular frequency
properties for tests, and the modules in `Drum`.

See ADS jbelt (soft fields), janchor (tests and linear reset).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

local notation "Mat" => Matrix (Fin 4) (Fin 4) KC

abbrev Dx (h : MF) : MF := Cal.D 2 h

def relax (G : Rest) (f : MF) : MF := fun X => unbrick G X (flat (f X))

def accelerate (G : Rest) (f h : MF) : MF :=
  Dx (Dx h) + relax G (G.L h - f)

section Calculus

variable [ArcTheory] {f g : MF}

theorem D_add (hf : Reg f) (hg : Reg g) (i) :
    Cal.D i (f+g) = Cal.D i f + Cal.D i g :=
  funext fun X => (hf.holAt X).difZ_add (hg.holAt X) _

theorem D_sub (hf : Reg f) (hg : Reg g) (i) :
    Cal.D i (f-g) = Cal.D i f - Cal.D i g :=
  funext fun X => (hf.holAt X).difZ_sub (hg.holAt X) _

omit [ArcTheory] in
theorem D_zero (i) : Cal.D i (0 : MF) = 0 :=
  funext fun _ => difZ_const ..

theorem D_smul (hf : Reg f) (c : KC) (i) :
    Cal.D i (c • f) = c • Cal.D i f :=
  funext fun X => (hf.holAt X).difZ_linear (c • (LinearMap.id : Mat →ₗ[K] Mat)) _

theorem D_entry (hf : Reg f) (i X j k) :
    Cal.D i (fun X => f X j k) X = Cal.D i f X j k :=
  ((hf.apply j).holAt X |>.difZ_apply k _).trans
    (congrFun ((hf.holAt X).difZ_apply j _) k)

theorem dm_eq (hf : Reg f) (i X) : EE.Spot.dm f X i = Cal.D i f X :=
  Matrix.ext (D_entry hf i X)

theorem D_comm (hf : Reg f) (i j) : Cal.D i (Cal.D j f) = Cal.D j (Cal.D i f) :=
  funext fun X => (hf.holAt X).difZ_comm _ _

variable [TransferTheory] [FilterTheory]

theorem ddm_eq (hf : Reg f) (i j X) : EE.Spot.ddm f X i j = Cal.D i (Cal.D j f) X := by
  simp_rw [EE.Spot.ddm, dm_eq hf, dm_eq (hf.D _)]

omit [ArcTheory] in
theorem rows_D {A B : Type} [Reps A B] {U : Set A} {r} {f : A → MF}
    (hf : Rows f U) (hr : ∀ a ∈ U, UniformZ r (f a)) (i) :
    Rows (fun a => Cal.D i (f a)) U :=
  LiftsOn.difZ_family (f := fun p : A × K4 => f p.1)
    (hf.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => ⟨h.1.1,trivial⟩))
    (fun _ h => (hr _ h.1).hol _) LiftsOn.id.snd (.const _)

end Calculus

theorem flat_apply (M : Mat) (i j) : flat M i j = if i = 2 ∨ j = 2 then 0 else M i j := rfl

/-! ## Module rule -/

/-- Invoice expansion does not require stationarity. -/
theorem expand_live {G : Rest} (hg : G.Live) (u : MF) (X : K4) (i j) :
    G.L u X i j = ∑ a, Invoice.Lc a (G.base X) i j * jet4 u X a := by
  rw [← Invoice.expand_L]
  have d : (G.gc X).det ≠ 0 := by
    rw [Rest.gc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).mpr (hg.neg X).ne
  have h : Invoice.L (G.base X) (jet4 u X) = G.L u X :=
    Invoice.L_eq (g := jet4 G.gc X) (h := jet4 u X) (lam := (G.lam : KC)) (vol := G.mu X)
      (inv_mul_cancel₀ d) ((hg.sym X).map _)
  rw [h]

section Module

variable {A : Type}

/-- Scalar closure rules, stated for an arbitrary family.
Think of `a ↦ h (x a)` (section), or a family of such,
e.g. `x (t,X) = X`, `(t,X) ↦ (h t) X`. -/
structure ModuleRule (G : Rest) (x : A → K4) (P : (A → KC) → Prop) : Prop where
  zero : P 0
  add {f g} : P f → P g → P (fun a => f a + g a)
  scalar (c : KC) {f} : P f → P (fun a => c * f a)
  base (i) {f} : P f → P (fun a => G.base (x a) i * f a)
  mu_inv {f} : P f → P (fun a => (G.mu (x a))⁻¹ * f a)

namespace ModuleRule

variable {G : Rest} {x : A → K4} {P : (A → KC) → Prop} (m : ModuleRule G x P)

include m

theorem neg {f} (hf : P f) : P (fun a => -f a) := by
  simpa only [neg_one_mul] using m.scalar (-1) hf

theorem sub {f g} (hf : P f) (hg : P g) : P (fun a => f a - g a) := by
  simp only [sub_eq_add_neg]
  exact m.add hf (m.neg hg)

theorem sum {ι : Type*} [Fintype ι] {f : A → ι → KC}
    (hf : ∀ i, P (fun a => f a i)) : P (fun a => ∑ i, f a i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact m.zero
  | insert i s h ih => simp only [Finset.sum_insert h]; exact m.add (hf _) ih

theorem coeff {d c : ℕ} {k : Invoice.Base KC → KC}
    (hk : Invoice.Coeff d c k) {f} (hf : P f) :
    P (fun a => k (G.base (x a)) * f a) := by
  induction hk generalizing f with
  | atom i => exact m.base i hf
  | zero | one | half => exact m.scalar _ hf
  | mono _ _ ih => exact ih hf
  | neg _ ih => simpa only [neg_mul] using m.neg (ih hf)
  | add _ _ ih jh => simpa only [add_mul] using m.add (ih hf) (jh hf)
  | mul _ _ ih jh => simpa only [mul_assoc] using ih (jh hf)

theorem map_L {h : A → MF}
    (hg : G.Live) (hh : ∀ i, P (fun a => jet4 (h a) (x a) i)) (i j) :
    P (fun a => G.L (h a) (x a) i j) := by
  simp_rw [expand_live hg]
  exact m.sum fun t => m.coeff (Invoice.kernel_L t i j).recipe (hh t)

theorem flat_mul {f} (hf : P f) (i j) :
    P (fun a => flat (G.gc (x a)) i j * f a) := by
  simp only [flat_apply]
  by_cases h : i = 2 ∨ j = 2
  · simpa only [ite_eq_left h] using m.scalar 0 hf
  · simp only [ite_eq_right h]
    exact m.base (.metric (.v i j)) hf

theorem mul_flat {f} (hf : P f) (i j) :
    P (fun a => f a * flat (G.gc (x a)) i j) := by
  simpa only [mul_comm] using m.flat_mul hf i j

theorem map_relax {h : A → MF}
    (hh : ∀ i j, P (fun a => h a (x a) i j)) (i j) :
    P (fun a => relax G (h a) (x a) i j) := by
  have h' (i j) : P (fun a => flat (h a (x a)) i j) := by
    simp only [flat_apply]
    by_cases g : i = 2 ∨ j = 2
    · simp only [ite_eq_left g]
      exact m.zero
    · simpa only [ite_eq_right g] using hh i j
  simp only [relax, unbrick, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, EE.pair, div_eq_inv_mul]
  exact m.mu_inv (m.sub (m.sum fun k => m.mul_flat
    (m.sum fun l => m.flat_mul (h' l k) i l) k j)
    (m.mul_flat (m.scalar _ (m.sum fun k => m.sum fun l =>
      m.flat_mul (h' k l) k l)) i j))

end ModuleRule
end Module

variable {G : Rest} {f g h k : MF}

/-- Scalar module also closed under derivatives. (Bundle regularity
into `P` itself as needed.) -/
structure Ride (G : Rest) (P : (K4 → KC) → Prop) : Prop extends ModuleRule G id P where
  D (i : Fin 4) {f} : P f → P (Cal.D i f)

namespace Ride
variable {P : (K4 → KC) → Prop} (m : Ride G P)
include m

theorem jet (hf : Entrywise P f) (t) : P (fun X => jet4 f X t) := by
  cases t with
  | v i j => exact hf i j
  | d k i j => exact m.D k (hf i j)
  | dd k l i j => exact m.D k (m.D l (hf i j))

theorem L (hg : G.Valid) (hf : Entrywise P f) : Entrywise P (G.L f) :=
  m.map_L (h := fun _ => f) hg.live (m.jet hf)

theorem relax (hf : Entrywise P f) : Entrywise P (relax G f) :=
  m.map_relax (h := fun _ => f) hf

theorem accelerate [ArcTheory] [TransferTheory] [FilterTheory]
    (hg : G.Valid) (hf : Entrywise P f) (hh : Entrywise P h) (hr : Reg h) :
    Entrywise P (accelerate G f h) := by
  have ih : Entrywise P (Dx (Dx h)) := by
    intro i j
    simp_rw [Dx, ← ddm_eq hr]
    exact m.jet hh (.dd 2 2 i j)
  have e : Entrywise P (G.L h - f) :=
    fun i j => m.sub (m.L hg hh i j) (hf i j)
  exact fun i j => m.add (ih i j) (m.relax e i j)

end Ride

section
variable [ProfileTheory]

/-! ### Tube widths -/

/-- Coefficient module closure on a tube. -/
abbrev RunsTube (G : Rest) (σ : K → K) (a w : ℝ) (t : K) (z : ℝ) :=
  Ride G (Tube σ a w t z)

section

variable [ArcTheory] {σ : K → K} {a w z : ℝ} {t : K}

theorem runsTube_of_coat {r : ℝ} (hc : G.Coat r w) (hσ : Grid σ w)
    (rz : r ≤ z) (ht : Price (r-w) t ∨ σ = 1) :
    RunsTube G σ a w t z := by
  have go {A R : Type} [Arcs A] [Reps A R] {u : K4 → A}
      (hu : J.Sleeve r w u) : Tube σ a w t z u := by
    have one x : Tube 1 a w x r u :=
      (cone_one.mpr (hu.hol _)).tube_still (.one hσ.nonneg) hu.still
    rcases ht with ht | rfl
    · exact tube_from_straight hσ (fun _ => one _) ht rz
    · exact (one t).mono le_rfl le_rfl rz
  have b := go hc.field.base
  have v := go hc.field.mu_inv
  exact {
    zero := .zero
    add := fun hf hg => hf.add hg
    scalar := fun _ {_} hf => (Tube.const _).mul hf
    base := fun i {_} hf => (b.apply i).mul hf
    mu_inv := fun hf => v.mul hf
    D := fun i {_} hf => hf.D hσ i }

omit [ProfileTheory] [ArcTheory] in
theorem tube_L (m : RunsTube G σ a w t z) (hg : G.Valid) (hf : Tube σ a w t z f) :
    Tube σ a w t z (G.L f) := .matrix (m.L hg hf.entry)

omit [ProfileTheory] in
theorem tube_accelerate [TransferTheory] [FilterTheory]
    (m : RunsTube G σ a w t z) (hg : G.Valid)
    (hf : Tube σ a w t z f) (hh : Tube σ a w t z h) (hr : Reg h) :
    Tube σ a w t z (accelerate G f h) := .matrix (m.accelerate hg hf.entry hh.entry hr)

end

/-! ### Regularity, translation character, families -/

theorem reg_relax (hg : G.Valid) (hf : Reg f) : Reg (relax G f) := by
  have b := hg.field
  have p : ModuleRule G id Reg := {
    zero := .zero
    add := fun hf hh => hf.add hh
    scalar := fun _ {_} hf => (Reg.const _).mul hf
    base := fun i {_} hf => (b.reg_base i).mul hf
    mu_inv := fun hf => b.reg_mu_inv.mul hf }
  exact .matrix (p.map_relax (h := fun _ => f) hf.entry)

omit [ProfileTheory] in
private theorem flo_still_mul {l} {u v : K4 → KC} (hu : Still u) (hv : Flo l v) :
    Flo l (fun X => u X * v X) :=
  zero_add l ▸ (hu.flo.mul hv)

theorem flo_relax (hg : G.Valid) {l} (hf : Flo l f) : Flo l (relax G f) := by
  have b := hg.field
  have p : ModuleRule G id (Flo l) := {
    zero := .zero
    add := fun hf hh => hf.add hh
    scalar := fun _ {_} hf => flo_still_mul (.const _) hf
    base := fun i {_} hf => flo_still_mul (b.still_base i) hf
    mu_inv := fun hf => flo_still_mul (b.still_mu.post Inv.inv) hf }
  exact .matrix (p.map_relax (h := fun _ => f) hf.entry)

theorem liftsModule {A B : Type} [Reps A B] {U : Set A} {x : A → K4}
    (hg : G.Live) (hx : LiftsOn x U) : ModuleRule G x (fun f => LiftsOn f U) where
  zero := .const _
  add := fun hf hh => hf.add hh
  scalar := fun _ {_} hf => (LiftsOn.const _).mul hf
  base := fun i {_} hf => (hx.post (hg.fieldLive.reg_base i).lifts).mul hf
  mu_inv := fun hf => (hx.post hg.fieldLive.reg_mu_inv.lifts).mul hf

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem reg_accelerate (hg : G.Valid) (hf : Reg f) (hh : Reg h) :
    Reg (accelerate G f h) :=
  ((hh.D 2).D 2).add (reg_relax hg ((hg.field.reg_L hh).sub hf))

theorem flo_accelerate (hg : G.Valid) {l} (hf : Flo l f) (hh : Flo l h) (hr : Reg h) :
    Flo l (accelerate G f h) :=
  ((hh.D hr.holAt 2).D (hr.D 2).holAt 2).add
    (flo_relax hg ((hg.field.flo_L hr hh).sub hf))

section
variable {A B : Type} [Reps A B] {U : Set A} {f h : A → MF} {r : ℝ}

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem rows_relax (hg : G.Valid) (hf : Rows f U) :
    Rows (fun a => relax G (f a)) U :=
  LiftsOn.matrix ((liftsModule hg.live LiftsOn.id.snd).map_relax
    (h := fun p => f p.1) hf.entry)

omit [ProfileTheory] in
theorem rows_jet (hf : Rows f U) (hr : ∀ a ∈ U, UniformZ r (f a)) (t) :
    Rows (fun a X => jet4 (f a) X t) U := by
  cases t with
  | v i j => exact hf.entry i j
  | d k i j =>
    refine ((rows_D hf hr k).entry i j).congr ?_
    exact fun _ ha => (Matrix.ext_iff.mpr (dm_eq ⟨_,hr _ ha.1⟩ k _) i j).symm
  | dd k l i j =>
    refine ((rows_D (rows_D hf hr l) (fun _ ha => (hr _ ha).difZ_dir _) k).entry i j).congr ?_
    exact fun _ ha => (Matrix.ext_iff.mpr (ddm_eq ⟨_,hr _ ha.1⟩ k l _) i j).symm

theorem rows_L (hg : G.Live) (hf : Rows f U) (hr : ∀ a ∈ U, UniformZ r (f a)) :
    Rows (fun a => G.L (f a)) U :=
  LiftsOn.matrix ((liftsModule hg LiftsOn.id.snd).map_L
    (h := fun p => f p.1) hg (rows_jet hf hr))

theorem rows_accelerate (hg : G.Valid) (hf : Rows f U) (hh : Rows h U)
    (hr : ∀ a ∈ U, UniformZ r (h a)) :
    Rows (fun a => accelerate G (f a) (h a)) U :=
  (rows_D (rows_D hh hr 2) (fun _ ha => (hr _ ha).difZ_dir _) 2).add
    (rows_relax (f := fun a => G.L (h a) - f a) hg ((rows_L hg.live hh hr).sub hf))

end

end

/-! ## Locality -/

section
open Filter
variable {X : K4}

theorem dx_congr (e : f =ᶠ[nhdsZ X] g) : Dx f =ᶠ[nhdsZ X] Dx g :=
  (eventually_eventually_nhdsZ e).mono fun _ h => difZ_congr h _

theorem L_congr (G : Rest) (e : h =ᶠ[nhdsZ X] k) : G.L h X = G.L k X := by
  have dm {X} (e : h =ᶠ[nhdsZ X] k) :
      EE.Spot.dm h X = EE.Spot.dm k X :=
    funext fun _ => Matrix.ext fun i j =>
      difZ_congr (e.fun_comp (fun M => M i j)) _
  have ddm : EE.Spot.ddm h X = EE.Spot.ddm k X :=
    funext fun _ => funext fun t => Matrix.ext fun i j =>
      difZ_congr (f := fun Y => EE.Spot.dm h Y t i j)
        (g := fun Y => EE.Spot.dm k Y t i j)
        ((eventually_eventually_nhdsZ e).mono fun _ h => by dsimp; rw [dm h]) _
  rw [Rest.L, EE.Spot.linDensity, Rest.L, EE.Spot.linDensity,
    eq_of_eventuallyEq_nhdsZ e, dm e, ddm]

theorem accel_congr (G : Rest) (d : f X = g X) (e : h =ᶠ[nhdsZ X] k) :
    accelerate G f h X = accelerate G g k X := by
  simp only [accelerate, Pi.add_apply, relax, Pi.sub_apply, d, L_congr _ e,
    eq_of_eventuallyEq_nhdsZ (dx_congr (dx_congr e))]

end

theorem normal_iff : NormalF h ↔ ∀ X, Tan (h X) :=
  ⟨fun t X => ⟨t.sym X, t.row X⟩, fun t => ⟨fun X => (t X).1, fun X => (t X).2⟩⟩

theorem tan_flat {M : Mat} (h : M.IsSymm) : Tan (flat M) :=
  let f : MF := fun _ => M
  normal_iff.mp (SymF.keepOff (f := f) (fun _ => h) 2) 0

theorem flat_eq {M : Mat} (t : Tan M) : flat M = M :=
  let h : NormalF (fun _ => M) := normal_iff.mpr fun _ => t
  congrFun h.keepOff 0

theorem normal_dx [ArcTheory] (t : NormalF h) (r : Reg h) : NormalF (Dx h) where
  sym := SymF.iff.mpr fun X i j => by
    simp_rw [Dx, ← D_entry r, t.sym.apply _ i j]
  row X i := by
    simp_rw [Dx, ← D_entry r, t.row, Cal.D_zoom, difZ_const]

structure Good (G : Rest) : Prop where
  valid : G.Valid
  gaussian : G.Gaussian

theorem Good.face (hg : Good G) : Face G :=
  ⟨hg.valid.reg,hg.valid.sym,hg.valid.neg,hg.valid.det,hg.gaussian⟩

namespace Good

variable [Surface] (hg : Good G)
include hg

theorem brick : Brick G := Surface.brick hg.face

def ulin (X : K4) : Mat →ₗ[KC] Mat where
  toFun := unbrick G X
  map_add' := hg.brick.add X
  map_smul' := fun c M => hg.brick.smul X M c

theorem rl (X) (f) : relax G f X = hg.ulin X (keepOff 2 f X) := rfl

theorem normal_relax (s : SymF f) : NormalF (relax G f) :=
  normal_iff.mpr fun X => hg.brick.tan_unbrick X (tan_flat (s X))

theorem relax_eq_iff (s : SymF f) (t : SymF g) (X) :
    relax G f X = relax G g X ↔ keepOff 2 f X = keepOff 2 g X := by
  refine ⟨fun e => ?_, fun e => congrArg (unbrick G X) e⟩
  exact (hg.brick.brick_unbrick X (tan_flat (s X))).symm.trans
    ((congrArg (Soft.brick G X) e).trans (hg.brick.brick_unbrick _ (tan_flat (t X))))

theorem relax_add (f g) : relax G (f+g) = relax G f + relax G g := by
  funext X
  simp only [hg.rl, keepOff_add, Pi.add_apply, map_add]

theorem relax_sub (f g) : relax G (f-g) = relax G f - relax G g := by
  funext X
  simp only [hg.rl, keepOff_sub, Pi.sub_apply, map_sub]

theorem relax_smul (c : KC) (f) : relax G (c • f) = c • relax G f := by
  funext X
  simp only [hg.rl, keepOff_smul, Pi.smul_apply, map_smul]

theorem accel_eq_iff [ProfileTheory] (sf : SymF f) (sh : SymF h) (hh : Reg h) (X) :
    accelerate G f h X = Dx (Dx h) X ↔
      keepOff 2 (G.L h) X = keepOff 2 f X := by
  simp only [accelerate, hg.relax_sub, Pi.add_apply, Pi.sub_apply, add_eq_left,
    sub_eq_zero, hg.relax_eq_iff (hg.valid.field.sym_L hh sh) sf]

theorem accel_zero [ProfileTheory] : accelerate G 0 0 = 0 := by
  rw [accelerate, Dx, Dx, D_zero, D_zero, zero_add, hg.valid.field.L_zero,
      hg.relax_sub, sub_self]

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem normal_accel (sf : SymF f) (th : NormalF h) (hh : Reg h) :
    NormalF (accelerate G f h) :=
  (normal_dx (normal_dx th hh) (hh.D 2)).add
    (hg.normal_relax ((hg.valid.field.sym_L hh th.sym).sub sf))

theorem accel_add (f g) (rh : Reg h) (rk : Reg k) :
    accelerate G (f+g) (h+k) = accelerate G f h + accelerate G g k := by
  unfold accelerate Dx
  rw [D_add rh rk, D_add (rh.D 2) (rk.D 2), hg.valid.field.L_add rh rk,
    add_sub_add_comm, hg.relax_add, add_add_add_comm]

theorem accel_sub (f g) (rh : Reg h) (rk : Reg k) :
    accelerate G (f-g) (h-k) = accelerate G f h - accelerate G g k := by
  apply eq_sub_of_add_eq
  rw [← hg.accel_add _ _ (rh.sub rk) rk, sub_add_cancel, sub_add_cancel]

theorem accel_smul (f) (rh : Reg h) (c : KC) :
    accelerate G (c • f) (c • h) = c • accelerate G f h := by
  unfold accelerate Dx
  rw [D_smul rh, D_smul (rh.D 2), hg.valid.field.L_smul rh, ← smul_sub,
    hg.relax_smul, smul_add]

end Good

/-! ## Covariance -/

/-- Scale only the matrix slots, diagonally. -/
def turn (w : Fin 4 → Fin 4 → K) : Mat →ₗ[K] Mat where
  toFun M := Matrix.of fun i j => w i j • M i j
  map_add' _ _ := Matrix.ext fun i j => smul_add (w i j) _ _
  map_smul' _ _ := Matrix.ext fun i j => smul_comm (w i j) _ _

abbrev boost (a : K) :=
  turn fun i j => dilWeight a i * dilWeight a j / a ^ 2

abbrev den (a : K) :=
  turn fun i j => a ^ 4 / (dilWeight a i * dilWeight a j)

theorem penF_eq (a) (f : MF) (X) : penF a f X = boost a (f (dil a X)) := rfl

theorem penDen_eq (a) (f : MF) (X) : penDen a f X = den a (f (dil a X)) := rfl

abbrev revMat :=
  turn fun i j => revWeight i * revWeight j

theorem revF_eq (f : MF) (X) : revF f X = revMat (f (rev X)) := rfl

def barMat : Mat →ₗ[K] Mat where
  toFun M := M.map conj
  map_add' _ _ := Matrix.ext fun _ _ => map_add (starRingEnd KC) _ _
  map_smul' _ _ := Matrix.ext fun _ _ => map_smul (starLinearEquiv K (A := KC)) _ _

theorem bar_eq (f : MF) (X) : bar f X = barMat (f X) := rfl

section
variable [ArcTheory]

theorem dx_smul (hf : Reg f) (c : K) : Dx (c • f) = c • Dx f :=
  funext fun X => (hf.holAt X).difZ_const_smul c _

theorem dx_bar (hf : Reg f) : Dx (bar f) = bar (Dx f) :=
  funext fun X => (hf.holAt X).difZ_linear barMat _

private theorem diff_frame (hf : Reg f)
    (T : K4 →ₗ[K] K4) (L : Mat →ₗ[K] Mat) (X v : K4) :
    difZ (fun Y => L (f (T Y))) X v = L (difZ f (T X) (T v)) :=
  (difZ_congr_line (y := T X) (w := T v) (g := fun Y => L (f Y))
    (Filter.Eventually.of_forall fun _ => by rw [map_add, map_smul])).trans
    ((hf.holAt _).difZ_linear L _)

theorem dx_rev (hf : Reg f) : Dx (revF f) = revF (Dx f) := by
  have e : revLin (Pi.single 2 1) = Pi.single 2 1 := by
    ext i
    rw [show ⇑revLin = rev from rfl, rev_apply]
    by_cases h : i = 2
    · subst i
      exact one_mul _
    · simp [h]
  funext X
  have d := diff_frame hf revLin revMat X (Pi.single 2 1)
  rw [e] at d
  exact d

theorem dx_pen (hf : Reg f) (a) : Dx (penF a f) = a • penF a (Dx f) := by
  have e : dilLin a (Pi.single 2 1) = a • Pi.single 2 1 := by
    ext i
    change dilWeight a i * (Pi.single 2 1 : K4) i = a * (Pi.single 2 1 : K4) i
    by_cases h : i = 2
    · subst i
      rfl
    · simp [h]
  funext X
  have d := diff_frame hf (dilLin a) (boost a) X (Pi.single 2 1)
  rw [e, (hf.holAt _).difZ_dir_smul, map_smul] at d
  exact d

theorem dxx_pen [TransferTheory] [FilterTheory] (hf : Reg f) (a) :
    Dx (Dx (penF a f)) = a^2 • penF a (Dx (Dx f)) := by
  rw [dx_pen hf, dx_smul ((hf.D 2).penF _), dx_pen (hf.D 2), smul_smul, sq]

end

def spike (X : K4) (f : MF) := bump22 (X 2) (f X)

theorem reg_bump (x M) : Reg (bump22 x M) := by
  unfold bump22
  simp only [div_eq_mul_inv]
  exact ((((Reg.id.apply 2).sub (.const x)).pow 2).mul (.const _)).smul (.const _)

theorem reg_spike (X f) : Reg (spike X f) := reg_bump ..

theorem sym_spike (X) (sf : SymF f) : SymF (spike X f) := fun _ => (sf X).smul _

theorem spike_bar (X f) : spike X (bar f) = bar (spike X f) :=
  funext fun _ => (map_smul barMat _ _).symm

theorem spike_rev (X f) : spike X (revF f) = revF (spike (rev X) f) :=
  funext fun _ => (map_smul revMat _ _).symm

theorem spike_pen (a X f) :
    spike X (a^2 • penF a f) = penF a (spike (dil a X) f) := by
  funext Y
  simp only [spike, bump22, Pi.smul_apply, penF_eq, map_smul, smul_smul]
  rw [show (dil a Y) 2 - (dil a X) 2 = a * (Y 2 - X 2) from (mul_sub ..).symm,
    mul_pow, mul_div_assoc, mul_comm (a^2)]

theorem Good.pen [ProfileTheory] (hg : Good G) {a} (ha : a ≠ 0) : Good (G.pen a) :=
  ⟨hg.valid.field.pen ha, hg.valid.field.pen_gaussian hg.gaussian ha⟩

namespace Good

variable [Surface] (hg : Good G)
include hg

theorem spike_relax (X) (sf : SymF f) :
    G.L (spike X (relax G f)) X = -(keepOff 2 f X) := by
  rw [spike, hg.brick.bump X (normal_iff.mp (hg.normal_relax sf) X)]
  exact congrArg Neg.neg (hg.brick.brick_unbrick X (tan_flat (sf X)))

theorem relax_eq (t : NormalF h)
    (hL : ∀ X, G.L (spike X h) X = -(keepOff 2 f X)) :
    relax G f = h := by
  funext X
  have e := hL X
  rw [spike, hg.brick.bump X (normal_iff.mp t X), neg_inj] at e
  rw [hg.rl, ← e]
  exact hg.brick.unbrick_brick _ (normal_iff.mp t X)

variable [ProfileTheory]

theorem relax_bar (sf : SymF f) :
    relax G (bar f) = bar (relax G f) := by
  apply hg.relax_eq (hg.normal_relax sf).bar
  intro X
  rw [spike_bar, hg.valid.field.L_bar (reg_spike ..), bar_eq, hg.spike_relax _ sf,
    map_neg, ← bar_keepOff]
  rfl

theorem relax_rev (r : G.Reversible) (sf : SymF f) :
    relax G (revF f) = revF (relax G f) := by
  apply hg.relax_eq (hg.normal_relax sf).revF
  intro X
  rw [spike_rev, hg.valid.field.L_rev r (reg_spike ..)
    (sym_spike _ (hg.normal_relax sf).sym),
    revF_eq, hg.spike_relax _ sf, map_neg, ← revF_keepOff]
  rfl

theorem relax_pen (sf : SymF f) {a} (ha : a ≠ 0) :
    relax (G.pen a) (penDen a f) = a^2 • penF a (relax G f) := by
  apply (hg.pen ha).relax_eq (((hg.normal_relax sf).penF _).const_smul _)
  intro X
  rw [spike_pen, hg.valid.field.L_pen ha (reg_spike ..)
    (sym_spike _ (hg.normal_relax sf).sym),
    penDen_eq, hg.spike_relax _ sf, map_neg, ← penDen_keepOff]
  rfl

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem accel_bar (sf : SymF f) (sh : SymF h) (rh : Reg h) :
    accelerate G (bar f) (bar h) = bar (accelerate G f h) := by
  unfold accelerate
  rw [dx_bar rh, dx_bar (rh.D 2), hg.valid.field.L_bar rh, ← bar_sub,
    hg.relax_bar ((hg.valid.field.sym_L rh sh).sub sf), bar_add]

theorem accel_rev (r : G.Reversible) (sf : SymF f) (sh : SymF h) (rh : Reg h) :
    accelerate G (revF f) (revF h) = revF (accelerate G f h) := by
  unfold accelerate
  rw [dx_rev rh, dx_rev (rh.D 2), hg.valid.field.L_rev r rh sh, ← revF_sub,
    hg.relax_rev r ((hg.valid.field.sym_L rh sh).sub sf), revF_add]

theorem accel_pen (sf : SymF f) (sh : SymF h) (rh : Reg h) {a} (ha : a ≠ 0) :
    accelerate (G.pen a) (penDen a f) (penF a h) = a^2 • penF a (accelerate G f h) := by
  unfold accelerate
  rw [dxx_pen rh, hg.valid.field.L_pen ha rh sh, ← penDen_sub,
    hg.relax_pen ((hg.valid.field.sym_L rh sh).sub sf) ha, penF_add, smul_add]

end Good

/-! ## Prices

At a cost-`w` unit background the price on each coefficient of `L` depends
on the order of that coefficient, using the weights on `Invoice`.
We also give rougher difference rules. -/

open Invoice

theorem price_flat {p : ℝ} {M : Mat} (h : Price p M) : Price p (flat M) := by
  intro i j
  rw [flat_apply]
  split
  · exact .zero
  · exact h i j

theorem price_gc {p : ℝ} {X} (h : Price p (G.g X)) : Price p (G.gc X) :=
  fun i j => (h.entry i j).ofK

theorem price_unbrick [ProfileTheory] (hg : G.Valid) {p b : ℝ} {X} {M : Mat}
    (h : Price b (G.g X)) (hf : Price p M) :
    Price (p + 2*b) (unbrick G X M) := by
  let g := flat (G.gc X)
  have e : Price b g := price_flat (price_gc h)
  have r : Price (b+p) (EE.pair g M) := Price.sum
    fun i _ => Price.sum fun j _ => (e.entry i j).mul (hf.entry i j)
  have q : Price (b+p) (EE.pair g M / 2) := by
    rw [div_eq_mul_inv]
    refine (r.mul (show Price 0 (2⁻¹ : KC) from ?_)).mono (by linarith only)
    simpa only [map_inv₀, map_ofNat] using Price.complex (2⁻¹)
  exact ((hg.fieldCost.mu X).low.inv.smul
    (((e.matMul hf).matMul e).sub (q.smul e))).mono (by linarith only)

theorem price_relax [ProfileTheory] (hg : G.Valid) {p b : ℝ} {X}
    (h : Price b (G.g X)) (hf : Price p (flat (f X))) :
    Price (p + 2*b) (relax G f X) :=
  price_unbrick hg h hf

section
variable [ArcTheory] {p w : ℝ} {X : K4}

theorem price_D_disc {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K4 → A} (hf : Hol f (disc w X)) (hp : ∀ Y ∈ disc w X, Price p (f Y)) (i : Fin 4)
    {Y} (hy : Y ∈ disc w X) :
    Price (p-w) (Cal.D i f Y) := by
  have v : Price 0 (Pi.single i 1 : K4) := by
    intro j
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]; exact .one
    · rw [Pi.single_eq_of_ne h]; exact .zero
  rw [Cal.D_zoom]
  simpa only [add_zero] using hf.price_difZ_disc hp hy v

theorem price_jet_disc
    (hf : ∀ i j, Hol (fun X => f X i j) (disc w X))
    (hp : ∀ Y ∈ disc w X, Price p (f Y)) (t : Spot) :
    Price (p - t.weight*w) (jet4 f X t) := by
  cases t with
  | v i j =>
    rw [Spot.weight, Nat.cast_zero, zero_mul, sub_zero]
    exact (hp X mem_disc_self).entry i j
  | d k i j =>
    rw [Spot.weight, Nat.cast_one, one_mul]
    exact price_D_disc (hf i j) (fun Y hy => (hp Y hy).entry i j) k mem_disc_self
  | dd k l i j =>
    rw [Spot.weight, Nat.cast_ofNat, two_mul, ← sub_sub]
    exact price_D_disc ((hf i j).hol_difZ_const (.disc ..) _)
      (fun _ => price_D_disc (hf i j) (fun Y hy => (hp Y hy).entry i j) l)
      k mem_disc_self

variable [ProfileTheory]

theorem port_price_unit (hg : G.Valid) (hw : 0 ≤ w) (hc : G.CostAt w 0 X) (i : Port) :
    Price (-(i.weight*w)) (G.base X i) := by
  have lift {lam di vol : KC} {j : Jet KC}
      (hl : Price (-((2:ℕ)*w)) lam) (hd : Price 0 di) (hv : Price 0 vol)
      (hj : ∀ t : Spot, Price (-(t.weight*w)) (j t)) (i : Port) :
      Price (-(i.weight*w)) (Invoice.base lam di vol j i) := by
    have h0 : -((0:ℕ)*w) = 0 := by simp
    exact Port.rec (motive := fun i => Price (-(i.weight*w)) (Invoice.base lam di vol j i))
      hj ((show Price (-((0:ℕ)*w)) di from h0.symm ▸ hd))
      ((show Price (-((0:ℕ)*w)) vol from h0.symm ▸ hv)) hl (fun _ => Price.zero) i
  rw [Rest.base]
  refine lift (hc.lam.ofK.mono (by rw [Nat.cast_ofNat]; linarith only [hw])) ?_ (hg.fieldCost.mu X).price (fun t => ?_) i
  · have d := (hg.fieldCost.det X).low.inv
    rw [neg_zero] at d
    exact d
  · have y := price_jet_disc (f := G.gc)
      (fun i j => ((hc.hol.apply i).apply j).linear (Algebra.linearMap K KC))
      (fun Y hy => price_gc (hc.value Y hy)) t
    simpa only [neg_zero, zero_sub] using y

theorem coeff_price_unit (hg : G.Valid) (hw : 0 ≤ w) (hc : G.CostAt w 0 X)
    {d n : ℕ} {k : Base KC → KC} (h : Coeff d n k) :
    Price (-(d*w)) (k (G.base X)) := by
  induction h with
  | atom i => exact port_price_unit hg hw hc i
  | zero => exact .zero
  | one =>
    rw [Nat.cast_zero, zero_mul, neg_zero]
    exact .one
  | half =>
    rw [Nat.cast_zero, zero_mul, neg_zero, EE.half]
    simpa only [map_inv₀, map_ofNat] using Price.complex (2⁻¹)
  | mono _ _ ih => exact ih
  | neg _ ih => exact ih.neg
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh =>
    rw [Nat.cast_add, add_mul, neg_add]
    exact ih.mul jh

theorem price_L_unit [TransferTheory] [FilterTheory]
    (hg : G.Valid) (hw : 0 ≤ w) (hc : G.CostAt w 0 X) (hr : Reg h)
    (hv : Price (p + 2*w) (h X)) (hd : ∀ i, Price (p+w) (Cal.D i h X))
    (hdd : ∀ i j, Price p (Cal.D i (Cal.D j h) X)) : Price p (G.L h X) := by
  have jet (t : Spot) : Price (p + ((2-t.weight : ℕ) : ℝ)*w) (jet4 h X t) := by
    cases t with
    | v i j =>
      rw [Spot.weight, Nat.sub_zero, Nat.cast_ofNat]
      exact hv.entry i j
    | d k i j =>
      simp only [jet4, dm_eq hr]
      change Price (p + (1:ℕ)*w) _
      rw [Nat.cast_one, one_mul]
      exact (hd k).entry i j
    | dd k l i j =>
      simp only [jet4, ddm_eq hr, Spot.weight, tsub_self, Nat.cast_zero, zero_mul, add_zero]
      exact (hdd k l).entry i j
  intro i j
  rw [hg.expand_L]
  refine Price.sum fun t _ => ?_
  have c := coeff_price_unit hg hw hc (kernel_L t i j).recipe
  exact (c.mul (jet t)).mono (by linarith only)

end

section
variable [ArcTheory]

private theorem diff_x (x : K) (X v : K4) :
    difZ (fun Y : K4 => Y 2 - x) X v = v 2 := by
  rw [((HolAt.id (x := X)).apply 2).difZ_sub (.const x),
    (HolAt.id (x := X)).difZ_apply, difZ_id, difZ_const, sub_zero]

theorem D_bump (i x M) :
    Cal.D i (bump22 x M) = fun Y => if i = 2 then (Y 2 - x) • M else 0 := by
  funext Y
  have u : HolAt (fun Z : K4 => Z 2 - x) Y := (HolAt.id.apply _).sub (.const _)
  rw [Cal.D_zoom]
  unfold bump22
  simp only [sq, div_eq_mul_inv]
  rw [((u.mul u).mul (.const _)).difZ_smul (.const _), difZ_const, smul_zero, add_zero,
    (u.mul u).difZ_mul (.const _), u.difZ_mul u, difZ_const, mul_zero, add_zero, diff_x]
  split
  next e =>
    rw [e, Pi.single_eq_same]
    congr 1
    ring
  next e =>
    rw [Pi.single_eq_of_ne (Ne.symm e), zero_mul, mul_zero, add_zero, zero_mul, zero_smul]

theorem DD_bump (i j x M X) :
    Cal.D i (Cal.D j (bump22 x M)) X = if i = 2 ∧ j = 2 then M else 0 := by
  rw [D_bump]
  by_cases hj : j = 2
  · have u : HolAt (fun Z : K4 => Z 2 - x) X := (HolAt.id.apply _).sub (.const _)
    simp only [ite_eq_left hj]
    rw [Cal.D_zoom, u.difZ_smul (.const _), difZ_const, smul_zero, add_zero, diff_x]
    by_cases hi : i = 2
    · rw [ite_eq_left ⟨hi,hj⟩, hi, Pi.single_eq_same, one_smul]
    · rw [ite_eq_right (fun h => hi h.1), Pi.single_eq_of_ne (Ne.symm hi), zero_smul]
  · simp only [ite_eq_right hj]
    rw [Cal.D_zoom, difZ_const, ite_eq_right (fun h => hj h.2)]

end

/-- Sharp acceleration price on a unit background, omitting any
cost assumption on the second normal derivative. -/
theorem Good.price_accel_unit [Surface] [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (hg : Good G) {X} {w p : ℝ} (hw : 0 ≤ w) (hc : G.CostAt w 0 X)
    (th : NormalF h) (hr : Reg h) (hf : Price p (flat (f X)))
    (hv : Price (p + 2*w) (h X)) (hd : ∀ i, Price (p+w) (Cal.D i h X))
    (hdd : ∀ i j, ¬(i = 2 ∧ j = 2) → Price p (Cal.D i (Cal.D j h) X)) :
    Price p (accelerate G f h X) := by
  let M := Dx (Dx h) X
  have hm : Tan M := normal_iff.mp (normal_dx (normal_dx th hr) (hr.D _)) X
  let b := bump22 (X 2) M
  have rb : Reg b := reg_bump ..
  have hl : Price p (G.L (h-b) X) := by
    apply price_L_unit hg.valid hw hc (hr.sub rb)
    · rwa [Pi.sub_apply, show b X = 0 by simp [b,bump22], sub_zero]
    · intro i
      rw [D_sub hr rb, Pi.sub_apply, show Cal.D i b X = 0 by simp [b,D_bump], sub_zero]
      exact hd i
    · intro i j
      rw [D_sub hr rb, D_sub (hr.D _) (rb.D _), Pi.sub_apply, DD_bump]
      split
      next e =>
        obtain ⟨rfl,rfl⟩ := e
        rw [show Cal.D 2 (Cal.D 2 h) X = M from rfl, sub_self]
        exact .zero
      next e =>
        rw [sub_zero]
        exact hdd i j e
  have cancel : relax G (G.L b) X = -M := by
    rw [hg.rl]
    have t := hg.brick.tan_brick X hm
    have e : flat (G.L b X) = -Soft.brick G X M := by
      rw [hg.brick.bump X hm]
      exact flat_eq ⟨t.1.neg, fun i => by rw [Matrix.neg_apply, t.2, neg_zero]⟩
    rw [show keepOff 2 (G.L b) X = _ from e, map_neg]
    exact congrArg Neg.neg (hg.brick.unbrick_brick X hm)
  have r : accelerate G f h X = relax G (G.L (h-b)) X - relax G f X := by
    rw [accelerate, hg.valid.field.L_sub hr rb, hg.relax_sub, hg.relax_sub, Pi.add_apply,
      Pi.sub_apply, Pi.sub_apply, cancel, show Dx (Dx h) X = M from rfl]
    abel
  rw [r]
  have m := hc.value X mem_disc_self
  exact ((price_relax hg.valid m (price_flat hl)).sub (price_relax hg.valid m hf)).mono
    (by linarith only)

/-- Coarse cost comparison for a pilot pair. -/
structure NearPair (G H : Rest) (b δ : ℝ) (X : K4) : Prop where
  nonneg : 0 ≤ b
  left : G.CostAt b b X
  right : H.CostAt b b X
  close : ∀ Y ∈ disc b X, Price δ (G.g Y - H.g Y)
  lam : Price δ (G.lam - H.lam)

section
variable [ArcTheory] [ProfileTheory] {p b δ : ℝ} {X : K4} {H : Rest}

theorem price_L (hg : G.Live) (hb : 0 ≤ b) (hc : G.CostAt b b X)
    (hr : Hol h (disc b X)) (hp : ∀ Y ∈ disc b X, Price p (h Y)) :
    Price (p - 110*b) (G.L h X) := by
  intro i j
  rw [expand_live hg]
  refine Price.sum fun t _ => ?_
  have c := (kernel_L t i j).recipe.price (by linarith only [hb])
    (hg.fieldCost.price_base hb hb hc)
  have s := price_jet_disc (f := h) (fun i j => (hr.apply i).apply j) hp t
  have ht : t.weight ≤ 2 := by cases t <;> simp [Spot.weight]
  have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) hb
  rw [Nat.cast_ofNat] at ht'
  rw [Nat.cast_ofNat] at c
  exact (c.mul s).mono (by linarith only [hb, ht'])

theorem lip_L (hg : G.Live) (hh : H.Valid) (hn : NearPair G H b δ X)
    (hr : Hol h (disc b X)) (hp : ∀ Y ∈ disc b X, Price p (h Y)) :
    Price (p + δ - 110*b) (G.L h X - H.L h X) := by
  have hb := hn.nonneg
  intro i j
  rw [Matrix.sub_apply, expand_live hg, hh.expand_L, ← Finset.sum_sub_distrib]
  refine Price.sum fun t _ => ?_
  rw [← sub_mul]
  have c := (kernel_L t i j).recipe.price_sub (by linarith only [hb])
    (hg.fieldCost.price_base hb hb hn.left)
    (hh.fieldCost.price_base hb hb hn.right)
    (hg.fieldCost.price_base_sub hh hb hb hn.left hn.right hn.close hn.lam)
  have s := price_jet_disc (f := h) (fun i j => (hr.apply i).apply j) hp t
  have ht : t.weight ≤ 2 := by cases t <;> simp [Spot.weight]
  have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) hb
  rw [Nat.cast_ofNat] at ht'
  rw [Nat.cast_ofNat] at c
  exact (c.mul s).mono (by linarith only [hb, ht'])

variable [Surface]

theorem Good.lip_relax (hg : Good G) (hh : Good H) (hn : NearPair G H b δ X)
    (sf : SymF f) (hf : Price p (f X)) :
    Price (p + δ - 120*b) (relax G f X - relax H f X) := by
  let M := relax H f X
  let u := bump22 (X 2) M
  have um : Price (p + 2 * -b) M :=
    price_relax hh.valid (hn.right.value _ mem_disc_self) (price_flat hf)
  have ut : Tan M := normal_iff.mp (hh.normal_relax sf) X
  have uhol : Hol u (disc b X) := by
    unfold u bump22
    simp only [sq, div_eq_mul_inv]
    have q : Hol (fun Y : K4 => Y 2 - X 2) (disc b X) :=
      (Hol.id.apply _).sub (.const _)
    exact ((q.mul q).mul (.const _)).smul (.const _)
  have up (Y) (hy : Y ∈ disc b X) : Price p (u Y) := by
    have d : Price b (Y 2 - X 2) := ((mem_disc.mp hy).price).apply 2
    have c : Price 0 (2⁻¹ : K) := by simpa only [map_inv₀, map_ofNat] using Price.real (2⁻¹)
    unfold u bump22
    rw [sq, div_eq_mul_inv]
    exact (((d.mul d).mul c).smul um).mono (by linarith only)
  have d := lip_L hg.valid.live hh.valid hn uhol up
  have e : H.L u X = -(keepOff 2 f X) := hh.spike_relax X sf
  rw [e,hg.brick.bump X ut,neg_sub_neg] at d
  have v : Price (p + δ - 120*b) (hg.ulin X (keepOff 2 f X - Soft.brick G X M)) :=
    (price_unbrick hg.valid (hn.left.value _ mem_disc_self) d).mono (by linarith only [hn.nonneg])
  have q : hg.ulin X (Soft.brick G X M) = M := hg.brick.unbrick_brick X ut
  rw [map_sub,q] at v
  exact v

theorem Good.lip_accel (hg : Good G) (hh : Good H) (hn : NearPair G H b δ X)
    (sf : SymF f) (sh : SymF h) (rh : Reg h) (hr : Hol h (disc b X))
    (hf : Price p (f X)) (hp : ∀ Y ∈ disc b X, Price p (h Y)) :
    Price (p + δ - 230*b) (accelerate G f h X - accelerate H f h X) := by
  have hb := hn.nonneg
  have r := lip_L hg.valid.live hh.valid hn hr hp
  have e : Price (p + δ - 230*b) (relax G (G.L h-f) X - relax G (H.L h-f) X) := by
    rw [← Pi.sub_apply, ← hg.relax_sub, sub_sub_sub_cancel_right]
    exact (price_relax (f := G.L h-H.L h) hg.valid (hn.left.value _ mem_disc_self)
      (price_flat r)).mono (by linarith only [hb])
  have d : Price (p-110*b) ((H.L h-f) X) :=
    (price_L hh.valid.live hb hn.right hr hp).sub (hf.mono (by linarith only [hb]))
  unfold accelerate
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
  exact e.sub_trans
    ((hg.lip_relax hh hn ((hh.valid.field.sym_L rh sh).sub sf) d).mono (by linarith only))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy
