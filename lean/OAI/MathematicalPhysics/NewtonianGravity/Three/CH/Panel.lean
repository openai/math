module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Rates
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
public import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Theorem
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight

/-!
# Narrow tests and ideal gates

Use maps on test inputs even when the operation only acts on a small
region. This also lets us express exact relations about linear actions
which do not yield bounded maps on the full phase domain.
In the second half we specify ideal gates in these terms.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open Filter Cal
open scoped FastNormed FastCore FastCLM

/-- Test input (or map on test inputs). -/
abbrev Test (D : Dim) {ι : Type} (l : Filter ι) := LGEnd l D.phaseDom

variable {ι : Type} {l : Filter ι} {D : Dim}

abbrev Test.base (x : Test D l) := LMap.fst.comp x
abbrev Test.z (x : Test D l) := x.toG.map (ContinuousLinearMap.snd ℝ _ _)

/-- Test landing in a given (typically thin) range of offset coordinates. -/
def Width (s : Scale l) (p : ℝ) (x : Test D l) : Prop := Est s p x.z

/-- Test y is x with a certain linear change of offsets. -/
structure Lin (L : ι → (D.Z →L[ℝ] D.Z)) (x y : Test D l) : Prop where
  base : y.base = x.base
  z : y.z = (AGerm.const L).app x.z

variable {κ : Type} {u : Filter κ} {ρ : κ → ι}
  {s : Scale l} {p q : ℝ}
  {x y x' y' : Test D l} {L M : ι → (D.Z →L[ℝ] D.Z)}

/-- Error on tests, at a given exponent. -/
def Gap (s : Scale l) (p : ℝ) (x y : Test D l) : Prop :=
  LMap.Near (s.w p) x y

namespace Test

theorem base_rep {X} (h : x.Rep X) : x.base.Rep (fun i w => (X i w).1) := LMap.fst_rep.comp h

theorem z_rep {X} (h : x.Rep X) : x.z.Rep (fun i w => (X i w).2) := h.map _

theorem z_mul (x y : Test D l) : (x * y).z = x.z.pre y :=
  (z_rep (x.rep_ok.mul y.rep_ok)).eq' ((z_rep x.rep_ok).pre y.rep_ok)

theorem z_reidx (h : Tendsto ρ u l) (x : Test D l) :
    z (x.reidx h) = x.z.reidx h :=
  (z_rep (x.rep_ok.reidx h)).eq' ((z_rep x.rep_ok).reidx h)

theorem pair (x : Test D l) : x.base.toG.pair x.z = x.toG :=
  (AGerm.Rep.pair (base_rep x.rep_ok) (z_rep x.rep_ok)).eq' x.rep_ok

theorem ext (hb : x.base = y.base) (hz : x.z = y.z) : x = y := by
  apply LMap.ext
  rw [← x.pair, ← y.pair, hb, hz]

theorem make (b : LMap l D.phaseDom D.nbDom) {v : LGerm l D.phaseDom D.Z}
    (hv : GEst 1 v) : ∃ x : Test D l, x.base = b ∧ x.z = v := by
  let a := LMap.ofGEst _ hv
  have r := b.rep_ok.pair a.rep_ok
  exact ⟨_, (base_rep r).eq' b.rep_ok, (z_rep r).eq' v.rep_ok⟩

end Test

namespace Gap

theorem near (h : Gap s p x y) : LMap.Near (s.w p) x y := h

theorem est (h : Gap s p x y) : Est s p (x.toG - y.toG) := h

theorem refl (x : Test D l) : Gap s p x x := LMap.Near.refl _ _

theorem symm (h : Gap s p x y) : Gap s p y x := h.near.symm

theorem trans (h : Gap s p x y) (h' : Gap s p y x') : Gap s p x x' := h.near.trans h'

theorem mono (h : Gap s p x y) (hp : p ≤ q) : Gap s q x y := h.est.mono hp

theorem mul (h : Gap s p x y) (h' : Gap s p x' y') : Gap s p (x * x') (y * y') := h.near.mul h'

theorem z (h : Gap s p x y) : Est s p (x.z - y.z) := by
  let Z := AGerm.mapL (d := ADom.local l D.phaseDom) (ContinuousLinearMap.snd ℝ D.NB D.Z)
  change Est s p (Z x.toG - Z y.toG)
  rw [← map_sub]
  exact h.est.map _

theorem base (h : Gap s p x y) : LMap.Near (s.w p) x.base y.base :=
  (LMap.Near.refl _ _).comp h.near

theorem of_parts (hb : LMap.Near (s.w p) x.base y.base) (hz : Est s p (x.z - y.z)) :
    Gap s p x y := by
  show Est s p (x.toG - y.toG)
  have e : (x.base.toG - y.base.toG).pair (x.z - y.z) = x.toG - y.toG :=
    (AGerm.Rep.pair (AGerm.Rep.sub (Test.base_rep x.rep_ok) (Test.base_rep y.rep_ok))
      ((Test.z_rep x.rep_ok).sub (Test.z_rep y.rep_ok))).eq
        (x.rep_ok.sub y.rep_ok) (.of_forall fun _ => rfl)
  exact e ▸ Est.pair hb hz

theorem reindex (h : Gap s p x y) (hρ : Tendsto ρ u l) :
    Gap (s.reindex hρ) p (x.reidx hρ) (y.reidx hρ) := h.near.reidx hρ

end Gap

namespace Width

theorem z (h : Width s p x) : Est s p x.z := h

theorem mono (h : Width s p x) (hp : p ≤ q) : Width s q x := h.z.mono hp

theorem zero (x : Test D l) (s : Scale l) : Width s 0 x := (x.est.est s).map _

theorem pre (hx : Width s p x) (y : Test D l) : Width s p (x * y) := by
  rw [Width, Test.z_mul]; exact hx.z.pre y

theorem transfer (hx : Width s p x) (h : Gap s p y x) : Width s p y :=
  show Est s p y.z from sub_add_cancel y.z x.z ▸ h.z.add hx.z

theorem stable (hx : Width s p x) (hy : Gap s p y 1) : Width s p (y * x) := by
  have h := hy.mul (.refl x)
  rw [one_mul] at h
  exact hx.transfer h

theorem reindex (hx : Width s p x) (h : Tendsto ρ u l) :
    Width (s.reindex h) p (x.reidx h) := by
  rw [Width, Test.z_reidx]; exact hx.z.reidx h

end Width

namespace Lin

theorem rep (h : Lin L x y) {X} (hx : x.Rep X) :
    y.Rep (fun i w => ((X i w).1, L i (X i w).2)) := by
  unfold LMap.Rep
  rw [← y.pair, h.base, h.z]
  exact AGerm.Rep.pair (Test.base_rep hx) ((AGerm.const_rep L).app (Test.z_rep hx))

theorem of_rep {X} (hx : x.Rep X)
    (hy : y.Rep (fun i w => ((X i w).1, L i (X i w).2))) : Lin L x y where
  base := (Test.base_rep hy).eq' (Test.base_rep (X := X) hx)
  z := (Test.z_rep hy).eq ((AGerm.const_rep L).app (Test.z_rep hx))
    (.of_forall fun _ => rfl)

theorem unique (h : Lin L x y) (h' : Lin L x y') : y = y' :=
  Test.ext (h.base.trans h'.base.symm) (h.z.trans h'.z.symm)

theorem one (x : Test D l) : Lin (fun _ => 1) x x := of_rep x.rep_ok x.rep_ok

theorem congr (h : Lin L x y) (e : ∀ᶠ i in l, ∀ w, L i w = M i w) : Lin M x y :=
  of_rep x.rep_ok <| (h.rep x.rep_ok).congr
    ((ADom.tendsto_local_fst.eventually e).mono fun _ he => Prod.ext rfl (he _))

theorem pre (h : Lin L x y) (u : Test D l) : Lin L (x * u) (y * u) :=
  of_rep (x.rep_ok.mul u.rep_ok) ((h.rep x.rep_ok).mul u.rep_ok)

theorem reindex (h : Lin L x y) (hρ : Tendsto ρ u l) :
    Lin (L ∘ ρ) (x.reidx hρ) (y.reidx hρ) :=
  of_rep (x.rep_ok.reidx hρ) ((h.rep x.rep_ok).reidx hρ)

theorem then_lin (h : Lin L x y) (h' : Lin M y x') : Lin (fun i => (M i).comp (L i)) x x' :=
  of_rep x.rep_ok (h'.rep (h.rep x.rep_ok))

theorem inverse (h : Lin L x y) (e : ∀ᶠ i in l, ∀ w, M i (L i w) = w) : Lin M y x :=
  of_rep (h.rep x.rep_ok) <| x.rep_ok.congr
    ((ADom.tendsto_local_fst.eventually e).mono fun _ he => Prod.ext rfl (he _).symm)

theorem width (h : Lin L x y) (hx : Width s p x) (hL : O s q L) : Width s (q + p) y := by
  rw [Width, h.z]
  exact (Est.const hL).app hx.z

theorem exists_of_est (he : GEst 1 ((AGerm.const L).app x.z)) :
    ∃ y, Lin L x y := by
  obtain ⟨y, hb, hz⟩ := Test.make x.base he
  exact ⟨y, hb, hz⟩

theorem exists_of_width (hx : Width s p x) (hL : O s q L) (hle : q + p ≤ 0) :
    ∃ y, Lin L x y :=
  exists_of_est (((Est.const hL).app hx.z).bdd hle)

/-- Amplification cost in offset coordinates. -/
theorem perturb (h : Lin L x y) (hL : O s q L) (hx : Gap s p x' x)
    (hq : 0 ≤ q) (hp : q + p ≤ 0) :
    ∃ y', Lin L x' y' ∧ Gap s (q + p) y' y := by
  let z' := (AGerm.const L).app x'.z
  have e : z' - y.z = (AGerm.const L).app (x'.z - x.z) := by
    rw [h.z]
    have hl := AGerm.const_rep (d := ADom.local l D.phaseDom) L
    exact ((hl.app x'.z.rep_ok).sub (hl.app x.z.rep_ok)).eq
      (hl.app (x'.z.rep_ok.sub x.z.rep_ok)) (.of_forall fun _ => (map_sub ..).symm)
  have he : Est s (q + p) (z' - y.z) := e.symm ▸ (Est.const hL).app hx.z
  have hz : Est s 0 z' :=
    sub_add_cancel z' y.z ▸ (he.mono hp).add (Width.zero y s).z
  obtain ⟨y', hy⟩ := exists_of_est (est_zero.mp hz)
  refine ⟨_, hy, Gap.of_parts ?_ ?_⟩
  · rw [h.base, hy.base]; exact (hx.mono (le_add_of_nonneg_left hq)).base
  rw [hy.z]; exact he

/-- Two nearby linears. -/
theorem gap (h : Lin L x y) (h' : Lin M x y') (hd : O s p (fun i => L i - M i)) :
    Gap s p y y' := by
  apply Gap.of_parts
  · rw [h.base, h'.base]; exact .refl _ _
  let a := (AGerm.const (fun i => L i - M i)).app x.z
  have e : y.z - y'.z = a :=
    ((Test.z_rep (h.rep x.rep_ok)).sub (Test.z_rep (h'.rep x.rep_ok))).eq
      ((AGerm.const_rep _).app (Test.z_rep x.rep_ok)) (.of_forall fun _ => rfl)
  exact e.symm ▸ ((Est.const hd).app (Width.zero x s).z).mono (add_zero _).le

end Lin

/-! ## Linear tools -/

open SK

section
variable {d : ℕ} (a : Axis d) (v : ℝˣ)

/-- Dilation scales the indicated axis by v. -/
theorem dilate_apply (z) : dilate a v z a = (v : ℝ) * z a := by
  cases a with
  | inl => exact Sp.squeeze_q ..
  | inr =>
    rw [dilate, Sp.squeeze_p, inv_inv]

theorem dilate_swap : dilate a.swap v = (dilate a v)⁻¹ := by
  cases a with
  | inl => exact Sp.squeeze_inv ..
  | inr =>
    rw [dilate, ← Sp.squeeze_inv, inv_inv]; rfl

theorem dilate_norm (hv : 1 ≤ (v : ℝ)) : ‖(dilate a v).clm‖ ≤ (v : ℝ) := by
  have hv' := (Real.norm_of_nonneg (zero_le_one.trans hv)).le
  have hi : ‖(v⁻¹ : ℝˣ).val‖ ≤ (v : ℝ) := by
    rw [Units.val_inv_eq_inv_val, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hv)]
    exact (inv_le_one_of_one_le₀ hv).trans hv
  cases a with
  | inl => exact Sp.norm_clm_squeeze_le _ hv hv' hi
  | inr => exact Sp.norm_clm_squeeze_le _ hv hi (by rw [inv_inv]; exact hv')

theorem O.dilate {f : ι → ℝˣ} (hf : O s p (fun i => (f i : ℝ)))
    (hle : ∀ᶠ i in l, 1 ≤ (f i : ℝ)) :
    O s p (fun i => (dilate a (f i)).clm) :=
  hf.of_le (hle.mono fun _ => dilate_norm a _)

end

theorem O.smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ι → ℝ} {b : ι → E}
    (ha : O s p a) (hb : O s q b) : O s (p + q) (fun i => a i • b i) := by
  rw [O, s.w_add]
  exact ha.big.smul hb.big

theorem O.norm {E : Type} [NormedAddCommGroup E] {b : ι → E} (hb : O s p b) :
    O s p (fun i => ‖b i‖) := hb.big.norm_left

theorem O.compL {d : ℕ} {A B : ι → (Pairs d ℝ →L[ℝ] Pairs d ℝ)}
    (ha : O s p A) (hb : O s q B) : O s (p + q) (fun i => (A i).comp (B i)) :=
  (ha.norm.mul hb.norm).of_le (.of_forall fun _ => ContinuousLinearMap.opNorm_comp_le ..)

theorem Lin.inv {A : ι → Sp D.d ℝ} (h : Lin (fun i => (A i).clm) x y) :
    Lin (fun i => ((A i)⁻¹).clm) y x :=
  h.inverse (.of_forall fun _ _ => Sp.inv_apply_apply ..)

theorem Width.factor (hx : Width s p x) :
    ∃ y, Lin (fun i => s.w p i • 1) y x := by
  obtain ⟨y, hy⟩ := Lin.exists_of_width hx
    ((O.self s (-p)).smul (O.const (1 : D.Z →L[ℝ] D.Z)))
    (by rw [add_zero, neg_add_cancel])
  refine ⟨y, hy.inverse (.of_forall fun i z => ?_)⟩
  change s.w p i • s.w (-p) i • z = z
  rw [s.w_neg]
  exact smul_inv_smul₀ (s.w_pos p i).ne' z

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

/-!
## Virtual offsets

Interface to the analysis of the ideal gates, expressed as exact actions
on test inputs. We set up the ODE part of the compilation guarantee here,
independently of all the perturbation logic.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH
open Filter Cal
open scoped FastNormed FastCore FastCLM

variable {D : Dim} {k : Knobs} {ι κ : Type} {l : Filter ι}

/-- Virtual units and sensors. -/
structure Panel (B : Site D k l) where
  mult : (NGerm D l ℝ)ˣ
  obs : D.Sensor → NGerm D l ℝ

namespace Site

/-- Width needed to test the virtual gates. -/
def radius (k : Knobs) := -μ + 2 * σ k

variable (B : Site D k l)

/-- The dilation as a positive unit. -/
def dUnit (i : ι) : ℝˣ := Units.mk0 _ (B.d_pos i).ne'

/-- Stretch on an axis. -/
def stretch (a : Axis D.d) (i : ι) : D.Z →L[ℝ] D.Z :=
  (SK.dilate a (B.dUnit i)).clm

/-- Source for testing the ideal gates in virtual coordinates. -/
def src (i : ι) (x : D.NPhase) : D.NPhase := (x.1, B.H i • x.2)

/-- Test in s units matches a raw map Z in virtual coordinates. -/
structure Visible (r : ι → D.NB → ℝ) (Z : ι → D.NPhase → D.NPhase)
    (x : Test D l) : Prop where
  width : Width B.scale (radius k) x
  rep : x.Rep (fun i p => ((Z i p).1, r i (Z i p).1 • (Z i p).2))

end Site

/-- Raw data defining the ideal gates. -/
structure Glass (D : Dim) (ι : Type) where
  ratio : ι → D.NB → ℝ
  obs : D.Sensor → ι → D.NB → ℝ
  shift : ι → ℝ → D.NB → D.NB
  sensor : ι → D.Sensor → Bool → D.NPhase → D.NPhase

namespace Glass

variable (g : Glass D ι)

def reindex (ρ : κ → ι) : Glass D κ where
  ratio := g.ratio ∘ ρ
  obs a := g.obs a ∘ ρ
  shift := g.shift ∘ ρ
  sensor := g.sensor ∘ ρ

def model (i : ι) : CJ.Model D.d D.NB where
  C := g.shift i
  M j := g.sensor i (D.sensor j)
  obs j := g.obs (D.sensor j) i

def S (B : Site D k l) (i : ι) (p : D.NB) : ℝ := (B.sFun i p * g.ratio i p) ^ 2

def elem (a : Shape D.d) (t : ι → ℝ) (i : ι) : D.NPhase → D.NPhase :=
  (a.lift (t i)).over (g.shift i)

end Glass

namespace Panel

variable {B : Site D k l} (P : Panel B)

structure Good : Prop where
  mult : B.Unitless 0 P.mult.val
  inv : B.Unitless 0 P.mult⁻¹.val
  obs (a) : B.Unitless (-0.0009) (P.obs a)

/-- Ratio of virtual offset unit to old. -/
def ratio : NGerm D l ℝ := AGerm.const B.rv * P.mult.val

def coeff : Aim D → NGerm D l ℝ
  | .translate _ => P.mult.val
  | .cube _ => P.mult⁻¹.val
  | .sensor a => P.obs a

/-- Exact target Hamiltonian in stretched coordinates. -/
def exactHam (m : Aim D) (t : ι → ℝ) : NHam D l :=
  PolyHam.nmono B.s (Finsupp.single m.axis m.degree)
    (AGerm.const (B.multiplier m t) * P.coeff m)

/-- Exact target acts in stretched coordinates. -/
structure Act (m : Aim D) (t : ι → ℝ) (x y : Test D l) : Prop where
  widthX : Width B.scale (Site.radius k) x
  widthY : Width B.scale (Site.radius k) y
  step {x'} : Lin (B.stretch m.axis) x x' →
    Lin (B.stretch m.axis) y ((B.exp (P.exactHam m t)).val * x')

/-- Central command synthesized via four translations. -/
def Central (t : ι → ℝ) (x y : Test D l) : Prop :=
  ∃ z u v, P.Act (Machine.qStep D) (-t) x z ∧
    P.Act (Machine.pStep D) 1 z u ∧
    P.Act (Machine.qStep D) t u v ∧
    P.Act (Machine.pStep D) (-1) v y

/-- The ideal actions on tests match the raw maps. -/
structure Shows (g : Glass D ι) : Prop where
  zero : ∀ᶠ x in (ADom.local l D.nbDom).filter, g.shift x.1 0 x.2 = x.2
  translate (a) {t x} (ht : O B.scale 0 t) (hx : B.Visible g.ratio B.src x) :
    ∃ y, P.Act (.translate a) t x y ∧
      B.Visible g.ratio (fun i => g.elem (.lin a) t i ∘ B.src i) y
  cube (a) {t x} (ht : O B.scale 0 t) (hx : B.Visible g.ratio B.src x) :
    ∃ y, P.Act (.cube a) t x y ∧
      B.Visible g.ratio (fun i => g.elem (.cubic a) t i ∘ B.src i) y
  central {t x} (ht : O B.scale 0 t) (hx : B.Visible g.ratio B.src x) :
    ∃ y, P.Central t x y ∧ B.Visible g.ratio (fun i => g.elem .ct t i ∘ B.src i) y
  sensor (a) (b : Bool) {x} (hx : B.Visible g.ratio B.src x) :
    ∃ y, P.Act (.sensor a) (if b then 1 else -1) x y ∧
      B.Visible g.ratio (fun i => g.sensor i a b ∘ B.src i) y

/-- Semantics across reindexings. -/
structure Presents (g : Glass D ι) : Prop where
  nominal : ND.Nominal l B.nb (g.S B) g.model B.H D.sensorCount
  shows {κ : Type} {u : Filter κ} {ρ : κ → ι} (h : Tendsto ρ u l)
      (Q : Panel (B.reindex h)) (hq : Q.Good)
      (hm : Q.mult.val = P.mult.val.reidx h) (ho : ∀ a, Q.obs a = (P.obs a).reidx h) :
    Q.Shows (g.reindex ρ)

end Panel

/-- Covariance of time-one action under linear map L on offsets, on
tests fitting before and after applying L. -/
def Cov (B : Site D k l) (L : ι → (D.Z →L[ℝ] D.Z)) (A C : NHam D l) : Prop :=
  GComplete (B.field A) → GComplete (B.field C) →
    ∀ ⦃x y⦄, Lin L x y →
      Lin L ((B.exp A).val * x) ((B.exp C).val * y)

open PolyHam

/-- Covariance statements needed in the internal schedule. -/
structure Covariance (B : Site D k l) : Prop where
  base (L : ι → Sp D.d ℝ) (f : NGerm D l ℝ) :
    Cov B (fun i => (L i).clm) (MvPolynomial.C f) (MvPolynomial.C f)
  pulse (a : Axis D.d) (n : ℕ) (u : ι → ℝˣ) (f : NGerm D l ℝ) :
    Cov B (fun i => (SK.dilate a (u i)).clm)
      (nmono B.s (Finsupp.single a n) (AGerm.const (fun i => (u i : ℝ) ^ n) * f))
      (nmono B.s (Finsupp.single a n) f)

/-- Results on the virtual dynamics. -/
def VirtualTheorem : Prop :=
  ∀ {D k} {ι : Type} {l : Filter ι} (B : Site D k l), Covariance B ∧
    ∀ (P : Panel B), P.Good → ∀ {r o}, P.ratio.Rep r → (∀ a, (P.obs a).Rep (o a)) →
      ∃ C M, P.Presents ⟨r, o, C, M⟩

/-! ## Elementary bounds -/

theorem Site.stretch_size (B : Site D k l) (a : Axis D.d) :
    O B.scale (0.4 * μ) (B.stretch a) :=
  O.dilate (f := B.dUnit) a B.d_size (.of_forall B.d_one)

theorem Site.rv_pos (B : Site D k l) (i) : 0 < B.rv i := grain_pos ..

open AGerm

/-- Constant data as unit. -/
def cUnit {f : ι → ℝ} (h : ∀ i, 0 < f i) : (NGerm D l ℝ)ˣ where
  val := const f
  inv := const f⁻¹
  val_inv := ((const_rep f).mul (const_rep f⁻¹)).eq one_rep
    (.of_forall fun z => mul_inv_cancel₀ (h z.1).ne')
  inv_val := ((const_rep f⁻¹).mul (const_rep f)).eq one_rep
    (.of_forall fun z => inv_mul_cancel₀ (h z.1).ne')

namespace Panel

variable {B : Site D k l} {P : Panel B}

/-- Ratio as unit. -/
def unit (P : Panel B) : (NGerm D l ℝ)ˣ := cUnit B.rv_pos * P.mult

theorem val_unit : P.unit.val = P.ratio := rfl

theorem Good.ratio (h : P.Good) : B.Unitless (-μ) P.ratio :=
  zero_add (-μ) ▸ h.mult.scale B.rv_size.big

theorem Good.inv_unit (h : P.Good) : B.Unitless μ P.unit⁻¹.val := by
  rw [unit, mul_inv]
  exact zero_add μ ▸ h.inv.scale B.rv_inv_size.big

theorem Good.coeff (h : P.Good) (m) : B.Unitless 0 (P.coeff m) := by
  cases m with
  | translate => exact h.mult
  | cube => exact h.inv
  | sensor => exact (h.obs _).mono (by est)

theorem Good.exactHam (h : P.Good) (m) {t} (ht : O B.scale 0 t) :
    B.Weight (-(μ / 10)) (P.exactHam m t) :=
  (((h.coeff m).scale (B.multiplier_size m ht).big).mono (zero_add _).le).weight_nmono _

theorem Good.exact_sensor (h : P.Good) (a) {t} (ht : O B.scale 0 t) :
    B.Weight (-0.0009) (P.exactHam (.sensor a) t) :=
  (((h.obs a).scale (B.multiplier_size (.sensor a) ht).big).mono
    (show _ ≤ -0.0009 by est [μ_eq])).weight_nmono _

end Panel

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
