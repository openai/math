module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress.Test.Accounting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward

/-!
# Ward identities in packet normalization

Exact equations used for stress evaluation:

* mixed divergence;
* trace;
* Euler identity (one leg at a time);
* a linear-coordinate variation identity (tilt).

We use them on various sector metrics. Everything here concerns one
line at a time, without averaging or estimates.

The coefficient formulas follow by reading the packed identities
of EE, transferring to normalized sectors using the pointwise jet
interface and scaling rules. The results within a `Sector` are:

* `divergence`
* `trace`
* `euler_action`
* `tilt`

Basic notation:

* `rotor` = payment phase, `carrier` = $n$.
* `D` = coordinate derivative on the algebra of functions of the
  experiment points (holding mask fixed).
* `F` = density; `Q` = full mixed-stress coefficient.
* `action` = full Lagrangian coefficient.
* `flux` and `edge` = boundary terms.

These sector coefficients are computed with powers of $n$ and phases
removed. We put some of these factors back explicitly in the
identities (especially inside derivatives).

Finally, we have the stress decomposition itself (`total_tx`,
`total_small`), also exact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress.Test

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Solo ZoomCalc
open scoped Classical Matrix

variable [Zoom] {σ : Type} [Fintype σ]

section

open EE.Formal

/-! ## Normalized sectors -/

/--
Two kinds of sector:

* tree (all lower fields except enhanced channels),
* pair (the two opposite fields, normalized even in a transaction).

The full metric channel is always zero. The background is always included.
-/
inductive Sector (_t : Test σ)
  | tree
  | pair (i : σ)

variable {t : Test σ}

/-- Matrix of functions. -/
def entries (g : t.X → KM) : Tree.M t.R :=
  Matrix.of fun a b x => g x a b

def constM (t : Test σ) (N : KM) : Tree.M t.R :=
  entries (fun _ => N)

namespace Sector

variable (s : t.Sector)

def keep (I : Finset σ) : Prop :=
  match s with
  | tree => I ≠ Finset.univ ∧ I.card ≠ 23
  | pair i => I = ∅ ∨ I = {i} ∨ I = rest i

/-- Normalized jets: scale differentiation by carrier inverse and
strip carrier phases; no enhancement here. -/
def jet (I : Finset σ) (x : t.X) : Rod KC :=
  if s.keep I then x.l.jet t.c I x.z else 0

def box (x : t.X) : Coffer σ KC :=
  ⟨t.scaleΛ, t.c.μ x.z, Rod.make (fun I => s.jet I x)⟩

theorem box_jet (x) (I : Finset σ) : (s.box x).jet I = s.jet I x :=
  Rod.make_part ..

def g (I : Finset σ) : Tree.M t.R := entries fun x => (s.jet I x).g

def dg (I : Finset σ) (k : Fin 4) : Tree.M t.R := entries fun x => (s.jet I x).dg k

def F (I : Finset σ) : Tree.M t.R := entries fun x => (s.box x).density I

/-- Full mixed stress. -/
def Q : Tree.M t.R := entries fun x => (s.box x).mixed Finset.univ

def action : t.R := fun x => (s.box x).lagr Finset.univ

def volume : t.R := fun x => (s.box x).vol Finset.univ

def selected (i : σ) (x : t.X) : Rod (Series σ KC) :=
  Rod.make fun I => if i ∈ I then s.jet I x else 0

def indexJet (N : KM) (r : Rod KC) : Rod KC :=
  (EE.onIndices N r.g, fun a => EE.onIndices N (r.dg a),
    fun a b => EE.onIndices N (r.ddg a b))

def slotJet {R : Type} [CommRing R] (N : Tree.M R) (r : Rod R) : Rod R :=
  (0, EE.onFirst N r.dg, EE.onSecond N r.ddg)

def indices (N : KM) (x : t.X) : Rod (Series σ KC) :=
  Rod.make fun I => indexJet N (s.jet I x)

/-- Includes a carrier factor. -/
def slots (N : KM) (x : t.X) : Rod (Series σ KC) :=
  Rod.make fun I => t.c.n • slotJet N (s.jet I x)

def flux (i : σ) (a : Fin 4) : t.R :=
  fun x => (s.box x).boundary (s.selected i x) Finset.univ a

def edge (N : KM) (a : Fin 4) : t.R :=
  fun x => (s.box x).boundary (s.indices N x) Finset.univ a

def charge (N : KM) : t.R :=
  fun x => (s.box x).linLagr (s.slots N x) Finset.univ

end Sector

theorem large (t : Test σ) : 2 ≤ Fintype.card σ := by have := t.band.size; omega

theorem endpoints (t : Test σ) : (∅ : Finset σ) ≠ Finset.univ := by
  intro e
  apply_fun Finset.card at e
  rw [Finset.card_empty, Finset.card_univ] at e
  have := t.large; omega

namespace Sector
variable (s : t.Sector)

theorem keep_empty : s.keep ∅ := by
  cases s
  · exact ⟨t.endpoints, by simp⟩
  · exact Or.inl rfl

theorem drop_full : ¬s.keep Finset.univ := by
  cases s with
  | tree => exact fun h => h.1 rfl
  | pair i =>
    rintro (e | e | e)
    · exact t.endpoints e.symm
    · exact (t.band.singleton i).ne_univ e.symm
    · exact (t.band.proper_rest i).ne_univ e.symm

variable {s} {I : Finset σ}

theorem jet_keep (h : s.keep I) (x) : s.jet I x = x.l.jet t.c I x.z :=
  ite_eq_left h

theorem jet_drop (h : ¬s.keep I) (x) : s.jet I x = 0 :=
  ite_eq_right h

theorem g_drop (h : ¬s.keep I) : s.g I = 0 := by
  simp_rw [g, jet_drop h]; rfl

theorem dg_drop (h : ¬s.keep I) (a) : s.dg I a = 0 := by
  simp_rw [dg, jet_drop h]; rfl

end Sector

/-! ## Actual metrics -/

def label (n : MI σ) : Finset σ :=
  Finset.univ.filter (fun i => n i = 1)

omit [Zoom] in
private theorem label_mark (I : Finset σ) : label (MI.mark I) = I := by
  ext i; simp [label, MI.mark]

namespace X
variable (x : t.X)

def theta (i : σ) : KC := x.l.theta i x.z
def phase (I : Finset σ) : KC := x.l.phase I x.z

theorem phase_pair (I : Finset σ) : x.phase Iᶜ * x.phase I = t.rotor x :=
  Finset.prod_compl_mul_prod I x.theta

theorem phase_ne (I) : x.phase I ≠ 0 :=
  (x.good.phase x.sub I).ne_zero

end X

private theorem scale_smul (a b : KC) (r : Rod KC) :
    (b • r).scale a = b • r.scale a :=
  Rod.ext rfl (smul_comm a b _) (smul_comm (a^2) b _)

private theorem scale_cancel {a : KC} (ha : a ≠ 0) (r : Rod KC) :
    (r.scale a⁻¹).scale a = r := by
  rw [Rod.scale, Rod.scale, inv_pow]
  exact Rod.ext rfl (smul_inv_smul₀ ha _) (smul_inv_smul₀ (pow_ne_zero 2 ha) _)

namespace X
variable (x : t.X)

theorem unstrip (I : Finset σ) :
    Rod.spot (x.l.Y I) x.z =
      (x.phase I * t.c.enh I) • (x.l.jet t.c I x.z).scale t.c.n := by
  rw [Line.jet, scale_smul, scale_cancel t.scene.n.ne_zero]
  exact (smul_inv_smul₀ (x.good.factor_ne x.sub I) _).symm

theorem jet_bg : (x.l.jet t.c ∅ x.z).g = t.c.bg x.z := by
  rw [Line.jet_g, Line.y, Line.factor, Line.phase, x.good.bg x.sub]
  simp [Scene.enh]

variable [RecipeTheory]

theorem nice_Y (I) : Cal.niceM (x.l.Y I) x.z := by
  simpa only [Line.series, Series.squarefree_mark] using
    (x.good.exact.metric x.sub).nice (MI.mark I)

variable [Cal.ZoomTheory]

theorem spot_bg : Rod.spot (x.l.Y ∅) x.z = Rod.spot t.c.bg x.z :=
  Rod.spot_congr (x.nice_Y _) <|
    (t.stable.near x.hz).mono fun _ hz => x.good.bg (t.sub hz)

theorem jet_full : x.l.jet t.c Finset.univ x.z = 0 := by
  rw [Line.jet, Rod.spot_congr (g := fun _ => 0) (x.nice_Y _), Rod.spot_zero]
  · rw [show Rod.scale t.c.n⁻¹ 0 = 0 from Rod.ext rfl (smul_zero _) (smul_zero _), smul_zero]
  · exact (t.stable.near x.hz).mono fun _ hz => x.good.top (t.sub hz)

end X

namespace Sector
variable (s : t.Sector)

theorem root (x) : (s.box x).root = t.c.bg x.z := by
  rw [← Coffer.jet_empty_g, box_jet, jet_keep s.keep_empty, x.jet_bg]

def weight (I : Finset σ) : KC :=
  if s.keep I then (t.c.enh I)⁻¹ else 0

def physical (l : Line σ) : Tensor σ (Fin 4) K KC :=
  ⟨fun n => s.weight (label n) • l.series n⟩

theorem physical_mark (l : Line σ) (I) :
    s.physical l (MI.mark I) = s.weight I • l.Y I := by
  change s.weight _ • l.series _ = _
  rw [label_mark, Line.series, Series.squarefree_mark]

theorem physical_zero (l) : s.physical l 0 = l.Y ∅ := by
  rw [← MI.mark_empty, physical_mark, weight, ite_eq_left s.keep_empty]
  simp [Scene.enh]

variable (x : t.X)

def volField (l : Line σ) := vol (s.physical l) t.c.μ
def denField (l : Line σ) := density (Series.C t.c.Λ) (s.volField l) (s.physical l)
def lagField (l : Line σ) := lagr (Series.C t.c.Λ) (s.volField l) (s.physical l)
def actual := Coffer.form t.c.Λ t.c.μ (s.physical x.l) x.z

variable [RecipeTheory] [Cal.ZoomTheory]

theorem metric : IsMetricAt (s.physical x.l) x.z where
  isSymmAt n := (x.good.exact.metric x.sub).isSymmAt.smul (s.weight (label n)) n
  det_ne := by rw [physical_zero, x.good.bg x.sub]; exact x.ready.det

theorem vol_ok : IsVolumeAt (s.physical x.l) (s.volField x.l) x.z := by
  apply (s.metric x).isVolumeAt
  · exact t.scene.μ.width.atZ x.sub
  · rw [physical_zero]
    refine (t.stable.near x.hz).mono fun _ hz => ?_
    simp only [Set.mem_ofPred_eq]
    rw [x.good.bg (t.sub hz)]
    exact (t.scene.ready (t.sub hz)).vol

theorem spot_eq (I) :
    Rod.spot (s.physical x.l (MI.mark I)) x.z =
      x.phase I • (s.jet I x).scale t.c.n := by
  rw [physical_mark]
  refine (Rod.spot_const_smul _ (x.nice_Y I)).trans ?_
  rw [x.unstrip, weight]
  split_ifs with h
  · rw [jet_keep h, smul_smul, mul_comm (x.phase I), inv_mul_cancel_left₀ (t.scene.enh_ne _)]
  · rw [jet_drop h, zero_smul,
      show Rod.scale t.c.n 0 = 0 from Rod.ext rfl (smul_zero _) (smul_zero _), smul_zero]

theorem spin (L) :
    (s.box x).Rotation (s.actual x) L t.c.n 1 x.theta where
  Λ := by
    change t.c.Λ = _ * t.scaleΛ
    rw [scaleΛ, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ t.scene.n.ne_zero)]
  μ := (one_mul _).symm
  jet I _ := by rw [box_jet, actual, Coffer.form_jet]; exact s.spot_eq x I

theorem physical_g (I a b) :
    s.physical x.l (MI.mark I) x.z a b = x.phase I * s.g I a b x :=
  congrArg (fun r => r.g a b) (s.spot_eq x I)

variable [FolioTheory]

theorem den_eq (I a b) :
    s.denField x.l (MI.mark I) x.z a b = t.c.n ^ 2 * x.phase I * s.F I a b x := by
  have h := (s.spin x I).facts.density
  rw [actual, Coffer.form_density, one_mul] at h
  exact congrArg (fun r => r a b) h

theorem symm (I) : (s.F I).IsSymm := by
  refine Matrix.ext fun a b => funext fun x => ?_
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 t.scene.n.ne_zero) (x.phase_ne I))
  rw [Matrix.transpose_apply, ← den_eq, ← den_eq]
  exact (((s.metric x).density_isSymmAt _ (s.vol_ok x).nice) _).isSymm.apply a b

theorem vol_eq :
    s.volField x.l (MI.mark Finset.univ) x.z = t.rotor x * s.volume x := by
  have h := (s.spin x Finset.univ).facts.vol
  rw [actual, Coffer.form_vol, one_mul] at h
  exact h

theorem lag_eq :
    s.lagField x.l (MI.mark Finset.univ) x.z =
      t.c.n ^ 2 * t.rotor x * s.action x := by
  have h := (s.spin x Finset.univ).facts.lagr
  rw [actual, Coffer.form_lagr, one_mul] at h
  exact h

theorem mixed_eq (a b) :
    (packM (s.denField x.l) x.z * packM (s.physical x.l) x.z) a b (MI.mark Finset.univ) =
      t.c.n ^ 2 * t.rotor x * s.Q a b x := by
  have h := (s.spin x Finset.univ).facts.mixed
  rw [actual, Coffer.mixed, Coffer.mixedSeries, Coffer.form_densitySeries, one_mul] at h
  exact congrArg (fun r => r a b) h

end Sector

/-! ## Reading packed Ward identities -/

theorem difZ_scale {A : Type} [Add A] [SMul K A] (a : KC) (f : A → KC) (z v : A) :
    difZ (fun y => a * f y) z v = a * difZ f z v := by
  obtain rfl | ha := eq_or_ne a 0
  · simp_rw [zero_mul]; exact (HasDifZ.const _).difZ
  by_cases h : ∃ d, HasDifZ f z v d
  · obtain ⟨_, hd⟩ := h
    rw [((HasDifZ.const a).mul hd).difZ, hd.difZ, zero_mul, zero_add]
  rw [difZ, difZ, dite_eq_right h, dite_eq_right]
  rintro ⟨_, hd⟩
  have e := (HasDifZ.const a⁻¹).mul hd
  simp only [inv_mul_cancel_left₀ ha] at e
  exact h ⟨_, e⟩

private theorem div_coeff (x : t.X)
    (Y : Line σ → Vector σ (Fin 4) K KC) (a : KC) (f : Fin 4 → t.R)
    (e : ∀ y : t.X, ∀ i, Y y.l (MI.mark Finset.univ) y.z i = a * f i y) :
    pack (div (Y x.l)) x.z (MI.mark Finset.univ) =
      a * (∑ i, D i (f i)) x := by
  rw [pack_apply, div_apply, EE.Spot.div, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (D_eq (f := fun y => a * f i y) x i _ ?_).symm.trans (difZ_scale ..)
  intro z hz
  simpa only [l_pt x.hr, z_pt hz] using! (e (t.pt x.i x.r z) i).symm

private theorem mul_full (a b : Series σ KC) :
    (a * b) (MI.mark Finset.univ) = ∑ I, a (MI.mark Iᶜ) * b (MI.mark I) := by
  rw [mul_comm, Series.mul_mark, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun I _ => mul_comm _ _

private theorem twice (a : Series σ KC) (n) : (2 * a) n = 2 * a n := by rw [two_mul, two_mul]; rfl

namespace Sector

variable (s : t.Sector)

theorem Q_eq : s.Q = ∑ I, s.F Iᶜ * s.g I := by
  refine Matrix.ext fun a b => funext fun x => ?_
  change (s.box x).mixedSeries a b _ = _
  simp_rw [Coffer.mixedSeries, Matrix.mul_apply, Series.sum_apply, mul_full]
  rw [Finset.sum_comm, Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Matrix.mul_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * ((s.box x).jet I).g j b = _
  rw [box_jet]
  rfl

variable [RecipeTheory] [Cal.ZoomTheory] [FolioTheory]

private theorem pair_coeff (x : t.X) (A : Tree.M (Series σ KC)) (u : KC)
    (g : Finset σ → Tree.M t.R)
    (e : ∀ I a b, A a b (MI.mark I) = x.phase I * (u * g I a b x)) :
    EE.pair (packM (s.denField x.l) x.z) A (MI.mark Finset.univ) =
      t.c.n ^ 2 * t.rotor x * u * (∑ I, EE.pair (s.F Iᶜ) (g I)) x := by
  simp only [EE.pair, Series.sum_apply, mul_full, packM_apply, den_eq, e, Finset.sum_apply,
    Pi.mul_apply, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun I _ => ?_
  rw [← x.phase_pair I]; ring

theorem trace :
    s.Q.trace = s.action + 4 * s.volume * (fun _ => t.scaleΛ) := by
  funext x
  have h : EE.pair (packM (s.denField x.l) x.z) (packM (s.physical x.l) x.z) =
      pack (s.lagField x.l) x.z + 4 * pack (s.volField x.l) x.z * Series.C t.c.Λ :=
    (s.metric x).pair_density_self (by simp) _ (s.volField x.l)
  have symm : (packM (s.denField x.l) x.z).IsSymm :=
    ((s.metric x).density_isSymmAt _ (s.vol_ok x).nice).isSymm
  rw [EE.pair_eq_trace, symm.eq] at h
  apply_fun (fun a => a (MI.mark Finset.univ)) at h
  rw [Matrix.trace, Series.sum_apply, Series.add_apply, Series.mul_C_apply,
    ← map_ofNat (Series.C (σ := σ) (R := KC)) 4, Series.C_mul_apply,
    pack_apply, pack_apply, vol_eq, lag_eq] at h
  simp only [Matrix.diag_apply, mixed_eq, ← Finset.mul_sum] at h
  have nz := t.scene.n.ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nz) (rotor_exact x).ne_zero)
  simp only [Matrix.trace, Finset.sum_apply, Matrix.diag_apply, Pi.add_apply, Pi.mul_apply,
    Pi.ofNat_apply]
  rw [h, scaleΛ]; field_simp

end Sector

/-! ## Divergence of mixed stress -/

namespace Sector

variable (s : t.Sector) [RecipeTheory] [Cal.ZoomTheory] [FolioTheory] [EE.Theory]

theorem divergence (b : Fin 4) :
    2 * ∑ a, D a (t.rotor * s.Q a b) =
      t.carrier * t.rotor * ∑ I, EE.pair (s.F Iᶜ) (s.dg I b) := by
  funext x
  let e : Fin 4 → Series σ KC := Pi.single b 1
  let v : EE.Formal.Vector σ (Fin 4) K KC := unpackV fun _ => e
  have hv : ∀ n, Cal.niceV (v n) x.z := fun _ _ => Cal.nice_const _
  have dv : packDV v x.z = 0 :=
    funext fun a => funext fun j => Series.ext fun _ =>
      congrFun (congrFun (EE.Spot.dv_const _ x.z) a) j
  have lie : packM (lieCov v (s.physical x.l)) x.z = packDM (s.physical x.l) x.z b := by
    rw [packM_lieCov, dv, show packV v x.z = Pi.single b 1 from rfl]
    apply Matrix.ext
    intro i j
    simp [EE.lieCov, Pi.single_apply]
  let Y := fun l => mv (s.denField l) (mv (s.physical l) v)
  have divY := div_coeff x Y (t.c.n ^ 2) (fun a => t.rotor * s.Q a b) (by
    intro y i
    rw [← packV_apply]
    dsimp only [Y]
    rw [packV_mv, packV_mv, Matrix.mulVec_mulVec, show packV v _ = Pi.single b 1 from rfl,
      Matrix.mulVec_single_one]
    change (_ * _ : Tree.M (Series σ KC)) _ _ _ = _
    rw [mixed_eq, Pi.mul_apply, mul_assoc])
  have h : EE.pair (packM (s.denField x.l) x.z) (packM (lieCov v (s.physical x.l)) x.z) =
      2 * pack (div (Y x.l)) x.z :=
    (s.metric x).torque (Series.C t.c.Λ) (s.vol_ok x) hv
  rw [lie] at h
  have e := s.pair_coeff x (packDM (s.physical x.l) x.z b) t.c.n (fun I => s.dg I b)
    (fun I a j => congrArg (fun r => r.dg b a j) (s.spot_eq x I))
  rw [h, twice, divY] at e
  simp only [Pi.mul_apply, Pi.ofNat_apply, carrier]
  apply mul_left_cancel₀ (pow_ne_zero 2 t.scene.n.ne_zero)
  rw [mul_left_comm _ 2, e]; ring

end Sector

namespace Sector

variable (s : t.Sector) [RecipeTheory] [Cal.ZoomTheory] [FolioTheory]

/-- Transfer a divergence term if the metric variations transform like
the metric. -/
private theorem boundary_coeff (x : t.X)
    (h : t.X → Rod (Series σ KC)) (k : Line σ → Tensor σ (Fin 4) K KC)
    (turn : ∀ y : t.X,
      Coffer.Turns Finset.univ t.c.n y.theta 1 (h y) (Rod.form (k y.l) y.z)) :
    pack (div (boundary (s.volField x.l) (s.physical x.l) (k x.l))) x.z (MI.mark Finset.univ) =
      t.c.n * (∑ a, D a (t.rotor * (fun y => (s.box y).boundary (h y) Finset.univ a))) x := by
  refine div_coeff x (fun l => boundary (s.volField l) (s.physical l) (k l)) _ _ ?_
  intro y i
  have e := (s.spin y Finset.univ).facts.boundary (turn y)
  rw [actual, Coffer.form_boundary, one_mul, one_mul] at e
  rw [Pi.mul_apply, ← mul_assoc]
  exact congrFun e i

/-! ## Euler -/

end Sector

private theorem euler_C (w : σ → KC) (b : KC) : euler w (Series.C b) = 0 := by
  refine Series.ext fun n => ?_
  simp [euler_apply, Series.C_apply]

  rintro rfl; exact Or.inl (MI.weight_zero _)

namespace Sector
variable (s : t.Sector) [RecipeTheory] [Cal.ZoomTheory] [FolioTheory] [EE.Theory]

theorem euler_action (i : σ) :
    t.carrier * t.rotor * s.action =
      t.carrier * t.rotor * (∑ I with i ∈ I, EE.pair (s.F Iᶜ) (s.g I)) +
      ∑ a, D a (t.rotor * s.flux i a) := by
  funext x
  let w : σ → KC := Pi.single i 1
  have wt (I) : MI.weight w (MI.mark I) = if i ∈ I then 1 else 0 := by
    simp [MI.weight_mark, w, Pi.single_apply]
  let k := fun l => euler w (s.physical l)
  have hb := s.boundary_coeff x (s.selected i) k (by
    intro y I _
    rw [selected, Rod.make_part, Rod.form_part, one_mul]
    dsimp only [k]
    rw [euler_apply, wt]
    split
    · rw [one_smul]; exact s.spot_eq y I
    · rw [zero_smul, show Rod.scale t.c.n 0 = 0 from Rod.ext rfl (smul_zero _) (smul_zero _),
        smul_zero]
      exact Rod.spot_zero _)
  have hp := s.pair_coeff x (packM (k x.l) x.z) 1 (fun I => if i ∈ I then s.g I else 0) (by
    intro I a b
    rw [packM_apply, one_mul]
    dsimp only [k]
    rw [euler_apply, wt]
    split
    · rw [one_smul, physical_g]
    · simp)
  simp only [apply_ite (EE.pair _), EE.pair_zero, ← Finset.sum_filter, mul_one] at hp
  have h : pack (euler w (s.lagField x.l)) x.z =
      EE.pair (packM (s.denField x.l) x.z) (packM (k x.l) x.z) +
        pack (div (boundary (s.volField x.l) (s.physical x.l) (k x.l))) x.z := by
    rewrite [lagField, (s.metric x).euler_lagr _ (s.vol_ok x), euler_C, mul_zero, add_zero]
    simp only [denField, k]
    exact (s.metric x).first_variation (Series.C t.c.Λ) (s.vol_ok x) ((s.metric x).isSymmAt.euler w)
  apply_fun (fun a => a (MI.mark Finset.univ)) at h
  rw [Series.add_apply, hp, hb, pack_euler, euler_apply, wt, ite_eq_left (Finset.mem_univ _),
    one_smul, pack_apply, lag_eq, pow_two] at h
  simp only [Pi.mul_apply, Pi.add_apply, carrier]
  apply mul_left_cancel₀ t.scene.n.ne_zero
  rw [mul_add, ← mul_assoc, ← mul_assoc, h, ← mul_assoc, ← mul_assoc]
  rfl

end Sector

/-! ## Tilt -/

namespace Sector

private def C (N : KM) : Tree.M (Series σ KC) := Series.C.mapMatrix N

private theorem onIndices_mat (N : KM) (A : Tree.M (Series σ KC)) (n) :
    Series.mat (EE.onIndices (C N) A) n = EE.onIndices N (Series.mat A n) := by
  rw [EE.onIndices, EE.onIndices, ← Coeff.left, ← Coeff.right]
  rfl

private theorem slot_part (N : KM) (r : Rod (Series σ KC)) (I) :
    (slotJet (C N) r).part I = slotJet N (r.part I) := by
  rw [Rod.part, slotJet, slotJet, Rod.part]
  dsimp only [Rod.g, Rod.dg, Rod.ddg]
  have c (i j) : C (σ := σ) N i j = Series.C (N i j) := rfl
  simp only [EE.onFirst, EE.onSecond, Series.mat_add, Series.add_apply, Coeff.sum, c, Coeff.smul]
  rfl

private theorem slot_scale (N : KM) (r : Rod KC) (a b : KC) :
    slotJet N (a • r.scale b) = a • (slotJet N r).scale b := by
  rw [slotJet, slotJet, Rod.scale, Rod.scale]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact (smul_zero _).symm
  all_goals
    simp only [Rod.dg, Rod.ddg, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, EE.onFirst,
      EE.onSecond, smul_add, Finset.smul_sum, smul_smul]
  all_goals
    simp only [show ∀ c d : KC, c * (a * d) = a * (d * c) by intros; ring]

private theorem index_scale (N : KM) (r : Rod KC) (a b : KC) :
    indexJet N (a • r.scale b) = a • (indexJet N r).scale b := by
  rw [indexJet, indexJet, Rod.scale, Rod.scale]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  all_goals simp only [Rod.g, Rod.dg, Rod.ddg, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
    EE.onIndices, Matrix.smul_mul, Matrix.mul_smul, smul_add]

variable (s : t.Sector) [RecipeTheory] [Cal.ZoomTheory]

private theorem index_turn (N : KM) (x : t.X) :
    Coffer.Turns Finset.univ t.c.n x.theta 1 (s.indices N x)
      (Rod.form (onIndices (C N) (s.physical x.l)) x.z) := by
  intro I _
  rw [indices, Rod.make_part, one_mul]
  change _ = x.phase I • _
  rw [← index_scale, ← s.spot_eq, ← Rod.form_part]
  rw [Rod.form, packM_onIndices, packDM_onIndices (s.metric x).nice,
    packDDM_onIndices (s.metric x).nice]
  rw [Rod.part]
  simp only [Rod.g, Rod.dg, Rod.ddg, onIndices_mat]
  rfl

private theorem slot_turn (N : KM) (x : t.X) :
    Coffer.Turns Finset.univ t.c.n x.theta t.c.n⁻¹ (s.slots N x)
      (slotJet (C N) (Rod.form (s.physical x.l) x.z)) := by
  intro I _
  rw [slots, Rod.make_part, scale_smul, smul_smul, mul_comm t.c.n⁻¹,
    inv_mul_cancel_right₀ t.scene.n.ne_zero, slot_part, Rod.form_part, s.spot_eq, slot_scale]
  rfl

variable [FolioTheory]

omit [RecipeTheory] [Cal.ZoomTheory] [FolioTheory] in
private theorem slot_actual (Λ : KC) (μ : K4 → KC) (g : Tensor σ (Fin 4) K KC) (z)
    (N : Tree.M (Series σ KC)) :
    (Coffer.form Λ μ g z).linLagrSeries (slotJet N (Rod.form g z)) =
      EE.onDerivatives (Series.C Λ) (pack (vol g μ) z) (packM (upper g) z)
        (packDM g z) (packDDM g z) N := by
  rw [Coffer.linLagrSeries, Coffer.form_volSeries, Coffer.form_upperSeries, EE.onDerivatives]
  rfl

private theorem slot_eq (N : KM) (x : t.X) :
    EE.onDerivatives (Series.C t.c.Λ) (pack (s.volField x.l) x.z)
      (packM (upper (s.physical x.l)) x.z)
      (packDM (s.physical x.l) x.z) (packDDM (s.physical x.l) x.z)
      (C N) (MI.mark Finset.univ) =
    t.c.n * t.rotor x * s.charge N x := by
  have e := (s.spin x Finset.univ).facts.linLagr (s.slot_turn N x)
  rw [actual, Coffer.linLagr, slot_actual, mul_one, pow_two,
    inv_mul_cancel_left₀ t.scene.n.ne_zero] at e
  rewrite [volField]
  exact e

private theorem mixed_trace (N : KM) (x : t.X) :
    (packM (s.denField x.l) x.z * packM (s.physical x.l) x.z * C N).trace (MI.mark Finset.univ) =
      t.c.n ^ 2 * t.rotor x * (s.Q * t.constM N).trace x := by
  simp only [Matrix.trace, Matrix.diag_apply, Series.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Matrix.mul_apply]
  rw [Matrix.mul_apply, Series.sum_apply, Finset.sum_apply, Finset.mul_sum]
  have c (i j) : C (σ := σ) N i j = Series.C (N i j) := rfl
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [c, Series.mul_C_apply, mixed_eq, mul_assoc (_ * _)]
  rfl

theorem tilt [EE.Theory] (N : KM) :
    2 * (t.carrier * t.rotor * (s.Q * t.constM N).trace) =
      t.carrier * t.rotor * s.action * (fun _ => N.trace) -
      (∑ a, D a (t.rotor * s.edge N a)) - t.rotor * s.charge N := by
  funext x
  have hb := s.boundary_coeff x (s.indices N)
    (fun l => onIndices (C N) (s.physical l)) (s.index_turn N)
  have tr : (C (σ := σ) N).trace = Series.C N.trace := by
    rw [Matrix.trace, Matrix.trace, map_sum]; rfl
  have h := (s.metric x).trace_stress (Series.C t.c.Λ) (s.vol_ok x) (C N)
  apply_fun (fun a => a (MI.mark Finset.univ)) at h
  rw [twice, ← denField, mixed_trace, Series.sub_apply, Series.sub_apply, tr,
    Series.C_mul_apply, ← lagField, pack_apply, lag_eq, hb, slot_eq, pow_two] at h
  simp only [Pi.mul_apply, Pi.sub_apply, carrier, Pi.ofNat_apply]
  apply mul_left_cancel₀ t.scene.n.ne_zero
  rw [mul_left_comm _ 2, ← mul_assoc t.c.n, ← mul_assoc t.c.n, h,
    mul_sub, mul_sub, mul_comm N.trace]
  rw [← mul_assoc t.c.n, ← mul_assoc t.c.n, ← mul_assoc t.c.n, ← mul_assoc t.c.n]
  rfl

end Sector
end

/-! ## Reassembling the sectors -/

variable (t : Test σ)

abbrev tree : t.Sector := .tree
abbrev beam (i : σ) : t.Sector := .pair i

def totalBox (x : t.X) : Coffer σ KC :=
  ⟨t.scaleΛ, t.c.μ x.z, Rod.make (fun I => t.c.enh I • x.l.jet t.c I x.z)⟩

/--
Normalized density of the actual line. This includes enhancement.
-/
def total (I : Finset σ) : Tree.M t.R :=
  entries (fun x => (t.totalBox x).density I)

variable {t}

namespace X
variable (x : t.X)

theorem total_jet (I) :
    (t.totalBox x).jet I = t.c.enh I • x.l.jet t.c I x.z :=
  Rod.make_part ..

theorem total_root : (t.totalBox x).root = t.c.bg x.z := by
  rw [← Coffer.jet_empty_g, total_jet, Scene.enh, ite_eq_right (by simp), one_smul, x.jet_bg]

theorem spin (L) :
    (t.totalBox x).Rotation (Coffer.form t.c.Λ t.c.μ x.l.series x.z) L t.c.n 1 x.theta where
  Λ := by
    change t.c.Λ = _ * t.scaleΛ
    rw [scaleΛ, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ t.scene.n.ne_zero)]
  μ := (one_mul _).symm
  jet I _ := by
    rw [Coffer.form_jet, Line.series, Series.squarefree_mark, x.unstrip,
      total_jet, scale_smul, smul_smul]; rfl

theorem to_total [FolioTheory] (I a b) :
    x.l.F t.c I x.z a b = t.c.n ^ 2 * x.phase I * t.total I a b x := by
  have e := (x.spin I).facts.density
  rw [Coffer.form_density, one_mul] at e
  rw [Line.F, Line.density, Line.vol, e]; rfl

theorem F_empty [FolioTheory] [RecipeTheory] [Cal.ZoomTheory] :
    x.l.F t.c ∅ x.z = t.c.nom x.z := by
  let a := Coffer.form t.c.Λ t.c.μ x.l.series x.z
  have eq : a.jet ∅ = Rod.spot t.c.bg x.z := by
    rw [Coffer.form_jet, Line.series, Series.squarefree_mark, spot_bg]
  rw [Line.F, Line.density, Line.vol, ← Coffer.form_density]
  change a.density _ = _
  rw [a.facts.density_empty, ← Coffer.jet_empty_g, eq]
  rfl

end X

/-! ### Label facts -/

theorem rest_card_tx (h : t.Tx) (i : σ) : (rest i).card = 23 := by rw [rest_card, h]

theorem exists_rest (h : t.Tx) {I : Finset σ} (e : I.card = 23) :
    ∃ i, I = rest i := by
  have ec : Iᶜ.card = 1 := by rw [Finset.card_compl, h, e]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ec
  exact ⟨i, by rw [rest_eq, ← hi, compl_compl]⟩

def active (I : Finset σ) : Finset σ :=
  Finset.univ.filter (fun i => rest i ⊆ I)

section
omit [Zoom]
theorem mem_active {i : σ} {I} : i ∈ active I ↔ rest i ⊆ I := by simp [active]

theorem active_full : active (σ := σ) Finset.univ = Finset.univ := by
  ext; simp [mem_active]

theorem active_rest (i : σ) : active (rest i) = {i} := by
  ext
  rw [mem_active, rest_eq, rest_eq, compl_le_compl_iff_le, Finset.singleton_subset_iff]
  simp [eq_comm]

end

theorem active_early (h : t.Tx) {I : Finset σ} (e : I.card < 23) :
    active I = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi => by
    have := Finset.card_le_card (mem_active.mp hi)
    rw [rest_card_tx h] at this; omega

theorem tree_single (t : Test σ) (i : σ) : t.tree.keep {i} :=
  ⟨(t.band.singleton i).ne_univ, by simp⟩

theorem tree_drop (h : t.Tx) (i : σ) : ¬ t.tree.keep (rest i) :=
  fun k => k.2 (rest_card_tx h i)

theorem beam_single (t : Test σ) (i) : (t.beam i).keep {i} :=
  Or.inr (Or.inl rfl)

theorem beam_rest (t : Test σ) (i) : (t.beam i).keep (rest i) :=
  Or.inr (Or.inr rfl)

theorem two (h : ¬ t.Tx) : Fintype.card σ = 2 :=
  t.band.size.resolve_left h

theorem small_keep (h : ¬ t.Tx) (i : σ) {I : Finset σ} (e : I ≠ Finset.univ) :
    (t.beam i).keep I := by
  by_cases hi : i ∈ I
  · have he : I.card < Fintype.card σ := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, e⟩)
    rw [two h] at he
    exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
      (by simpa using Nat.le_of_lt_succ he)).symm)
  by_cases hz : I = ∅
  · exact Or.inl hz
  have he := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  refine Or.inr (Or.inr (Finset.eq_of_subset_of_card_le ?_ (by rw [rest_card, two h]; exact he)))
  intro j hj
  simp only [rest_eq, Finset.mem_compl, Finset.mem_singleton]
  rintro rfl; contradiction

theorem total_small [RecipeTheory] [Cal.ZoomTheory] (h : ¬ t.Tx) (i : σ) (I) :
    t.total I = (t.beam i).F I := by
  have e (x : t.X) : t.totalBox x = (t.beam i).box x := by
    unfold totalBox Sector.box
    congr 2
    funext J
    by_cases k : J = Finset.univ
    · rw [k, x.jet_full, smul_zero, Sector.jet_drop ((t.beam i).drop_full)]
    have := Finset.card_le_univ J
    rw [two h] at this
    rw [Scene.enh, ite_eq_right (by omega), one_smul, Sector.jet_keep (small_keep h i k)]
  simp only [total, Sector.F, e]

/-! ### Sector split in a transaction

`active I` are the legs whose enhanced term might contribute in
label `I`. Since an enhanced channel leaves room for just its
matching singleton, we can read that contribution in the pair
sector. To prove this via polynomial propagation, we also track pair
sectors in the lower channels.
-/

structure Split (I : Finset σ) (u : KC) (g : t.Sector → KC) : Prop where
  low : ∀ i, ¬rest i ⊆ I → g (t.beam i) = if I ⊆ {i} then g t.tree else 0
  sum : u = g t.tree + t.c.n * ∑ i ∈ active I, g (t.beam i)

namespace Split

variable {I J : Finset σ} {u v : KC} {f g : t.Sector → KC}

theorem zero : Split I 0 (0 : t.Sector → KC) :=
  ⟨by simp, by simp⟩

theorem const (h : t.Tx) (a : KC) : Split ∅ a (fun _ : t.Sector => a) :=
  ⟨by simp, by rw [active_early h (by simp), Finset.sum_empty, mul_zero, add_zero]⟩

theorem neg (p : Split I u f) : Split I (-u) (-f) where
  low i e := by simp only [Pi.neg_apply, p.low i e]; split <;> simp
  sum := by simp only [p.sum, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_add]

theorem add (p : Split I u f) (q : Split I v g) : Split I (u+v) (f+g) where
  low i e := by simp only [Pi.add_apply, p.low i e, q.low i e]; split <;> simp
  sum := by simp only [p.sum, q.sum, Pi.add_apply, Finset.sum_add_distrib, mul_add]; abel

private theorem both (p : Split I u f) (q : Split J v g) (i : σ)
    (ni : ¬rest i ⊆ I) (nj : ¬rest i ⊆ J) :
    (f*g) (t.beam i) = if I ∪ J ⊆ {i} then (f*g) t.tree else 0 := by
  simp only [Pi.mul_apply, p.low i ni, q.low i nj, Finset.union_subset_iff]
  split_ifs <;> simp_all

private theorem mul' (h : t.Tx) (p : Split I u f) (q : Split J v g)
    (d : Disjoint I J) (e : active J = ∅) : Split (I ∪ J) (u*v) (f*g) where
  low i n := p.both q i
    (fun m => n (m.trans Finset.subset_union_left))
    (fun m => n (m.trans Finset.subset_union_right))
  sum := by
    rw [p.sum, q.sum, e, Finset.sum_empty, mul_zero, add_zero, add_mul, mul_assoc, Finset.sum_mul]
    have j (i) : ¬rest i ⊆ J := by rw [← mem_active, e]; simp
    have s : active I ⊆ active (I ∪ J) := fun i hi =>
      mem_active.mpr ((mem_active.mp hi).trans Finset.subset_union_left)
    rw [← Finset.sum_subset s]
    · refine congrArg (_ + t.c.n * ·) (Finset.sum_congr rfl fun i hi => ?_)
      have w : J ⊆ {i} := by
        intro k hk
        by_contra n
        exact Finset.disjoint_left.mp d ((mem_active.mp hi) (by rw [rest_eq, Finset.mem_compl]; exact n)) hk
      rw [Pi.mul_apply, q.low i (j i), ite_eq_left w]
    · intro i hi ni
      rw [p.both q i (by rwa [← mem_active]) (j i), ite_eq_right]
      intro k
      have := Finset.card_le_card ((mem_active.mp hi).trans k)
      rw [rest_card_tx h, Finset.card_singleton] at this; omega

theorem mul (h : t.Tx) (p : Split I u f) (q : Split J v g) (d : Disjoint I J) :
    Split (I ∪ J) (u*v) (f*g) := by
  by_cases e : J.card < 23
  · exact mul' h p q d (active_early h e)
  have := Finset.card_le_univ (I ∪ J)
  rw [h, Finset.card_union_of_disjoint d] at this
  rw [Finset.union_comm, mul_comm u, mul_comm f]
  exact mul' h q p d.symm (active_early h (by omega))

end Split

private def rule (h : t.Tx) : Bill σ (Unit → KC) (t.Sector → KC) where
  r I _ f g := Split I (f ()) g
  mono p _ := p
  add := Split.add
  neg := Split.neg
  mul := by
    intro dec _ _ _ _ _ _ _ _ d p q
    have e : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
    subst dec
    exact Split.mul h p q d
  zero _ := Split.zero
  one := Split.const h 1
  half := Split.const h EE.half

private theorem tree_early (h : t.Tx) {I : Finset σ} (e : I.card < 23) :
    t.tree.keep I :=
  ⟨by rintro rfl; rw [Finset.card_univ, h] at e; omega, ne_of_lt e⟩

private theorem split_jet [RecipeTheory] [Cal.ZoomTheory] (h : t.Tx) (I) (x : t.X)
    (π : Rod KC → KC) (pz : π 0 = 0) (ps : ∀ a : KC, ∀ r, π (a • r) = a * π r) :
    Split I (π ((t.totalBox x).jet I)) (fun s => π ((s.box x).jet I)) where
  low i n := by
    rw [Sector.box_jet, Sector.box_jet]
    split_ifs with l
    · have k : (t.beam i).keep I := (Finset.subset_singleton_iff.mp l).imp_right Or.inl
      have := Finset.card_le_card l
      rw [Finset.card_singleton] at this
      rw [Sector.jet_keep k, Sector.jet_keep (tree_early h (by omega))]
    · rw [Sector.jet_drop, pz]
      rintro (rfl | rfl | rfl)
      · exact l (Finset.empty_subset _)
      · exact l le_rfl
      · exact n le_rfl
  sum := by
    simp only [Sector.box_jet, x.total_jet]
    by_cases e : I = Finset.univ
    · subst I
      simp only [x.jet_full, smul_zero, Sector.jet_drop (Sector.drop_full _), pz,
        Finset.sum_const_zero, mul_zero, add_zero]
    by_cases a : I.card < 23
    · rw [Scene.enh, ite_eq_right (ne_of_lt a), one_smul, active_early h a, Finset.sum_empty,
        mul_zero, add_zero, Sector.jet_keep (tree_early h a)]
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, e⟩)
    rw [Finset.card_univ, h] at this
    obtain ⟨i, rfl⟩ := exists_rest h (I := I) (by omega)
    rw [Scene.enh, ite_eq_left (rest_card_tx h i), ps, active_rest, Finset.sum_singleton,
      Sector.jet_drop (tree_drop h i), Sector.jet_keep (t.beam_rest i), pz, zero_add]

variable [RecipeTheory] [Cal.ZoomTheory] [FolioTheory]

theorem split_total (h : t.Tx) (x : t.X) (I a b) :
    Split I (t.total I a b x) (fun s => s.F I a b x) := by
  have inp : (rule h).Input I (fun _ => t.totalBox x) (fun s => s.box x) := {
    Λ := Split.const h _
    μ := Split.const h _
    di := by simp only [Coffer.di, x.total_root, Sector.root]; exact Split.const h _
    unit := by simp only [Coffer.di, x.total_root, Sector.root]; exact Split.const h _
    jet := fun J _ => {
      g := fun i j => split_jet h J x (fun r => r.g i j) rfl (fun _ _ => rfl)
      dg := fun a i j => split_jet h J x (fun r => r.dg a i j) rfl (fun _ _ => rfl)
      ddg := fun a b i j => split_jet h J x (fun r => r.ddg a b i j) rfl (fun _ _ => rfl)
    }
  }
  exact inp.pay.density a b

theorem total_tx (h : t.Tx) (I) :
    t.total I = t.tree.F I + t.carrier • ∑ i ∈ active I, (t.beam i).F I := by
  refine Matrix.ext fun a b => funext fun x => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Pi.add_apply,
    Pi.mul_apply, Finset.sum_apply]
  exact (split_total h x I a b).sum

theorem total_rest (h : t.Tx) (i : σ) :
    t.total (rest i) = t.tree.F (rest i) + t.carrier • (t.beam i).F (rest i) := by
  rw [total_tx h, active_rest, Finset.sum_singleton]

theorem total_early (h : t.Tx) {I} (e : I.card < 23) :
    t.total I = t.tree.F I := by
  rw [total_tx h, active_early h e, Finset.sum_empty, smul_zero, add_zero]

theorem total_low (t : Test σ) (i : σ) {I} (l : I ⊆ {i}) :
    t.total I = (t.beam i).F I := by
  by_cases h : t.Tx
  · have := Finset.card_le_card l
    rw [Finset.card_singleton] at this
    have e : I.card < 23 := by omega
    rw [total_early h e]
    refine Matrix.ext fun a b => funext fun x => ?_
    have eq := (split_total h x I a b).low i (by rw [← mem_active, active_early h e]; simp)
    rw [ite_eq_left l] at eq
    exact eq.symm
  · exact total_small h i I

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress.Test
