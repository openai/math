module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# The trace-adjusted jet and large-aperture polynomials

The exterior optical algorithm uses a scalar trace adjustment in
the coefficient of the effective Hamiltonian. Here we explain why.
Essentially, a degree-two homogeneous input `f`, processed by
`f ↦ f - Q trace(f)`, matches a trace-free quadratic waveform through first
derivatives at a null covector **as soon as it matches in value along the cone**.

For a short proof introduce `copy`:
* write `trace` for one eighth the momentum Laplacian (contraction
  with the covariant metric);
* with `E` infinitesimal momentum dilation and `Q` the nominal
  Hamiltonian (no half), `copy = E/2 - Q trace`;
* in dimension four, `copy(Qf) = -Q² trace(f)`.
Thus the jet only depends on cone data. The price estimate follows
by extending small data from the cone by a retraction, then just
taking derivatives and applying price estimates on a full polydisc.
The result used in aiming, also allowing small nonhomogeneous errors
from passing through the averaging algorithm, is `match_jet`.

We include a `Capsule.Wide` API, particularly the price bound for
quadratic polynomials.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
noncomputable section

section
namespace Visage

namespace Jet

open OpticK ZoomCalc Filter
open scoped Matrix

variable [Zoom]

local notation "I" => Fin 4
local notation "V" => Fin 4 → K
local notation "T" => Matrix (Fin 4) (Fin 4) K
local notation "Tc" => Matrix (Fin 4) (Fin 4) KC
local notation "ι" => KC.ofK

def cof (g : V → T) (i j : I) : OH := fun z => ι (g z.1 i j)

def tr (g : V → T) : OH → OH := Avg.trace (cof g)

def Q (g : V → T) : OH := fun z => ι (quadForm (g z.1) z.2)

/-- Codimension-one extension from the null cone.
Modulo Q² this extension only depends on the restriction of `f` to the cone. -/
def copy (g : V → T) (f : OH) : OH :=
  fun z => (2 : KC)⁻¹ * difZ f z (euler z) - Q g z * tr g f z

variable {g : V → T} {z : Phase 4} {u v : OH} {w p : ℝ}

def hess (u : OH) (z : Phase 4) (i j : I) : KC :=
  dp (fun y => dp u y j) z i

theorem tr_def : tr g u z = (8 : KC)⁻¹ * ∑ i, ∑ j, cof g i j z * hess u z i j := rfl

theorem hess_congr (e : u =ᶠ[nhdsZ z] v) : hess u z = hess v z :=
  funext fun i => funext fun j => congrFun (dp_congr
    ((eventually_eventually_nhdsZ e).mono fun _ h => congrFun (dp_congr h) j)) i

theorem copy_congr (e : u =ᶠ[nhdsZ z] v) : copy g u z = copy g v z := by
  rw [copy, copy, difZ_congr e, tr_def, tr_def, hess_congr e]

variable [ArcTheory]

theorem holAt_p (hu : HolAt u z) (j : I) : HolAt (fun y => dp u y j) z :=
  hu.holAt_difZ_const _

theorem hess_add (hu : HolAt u z) (hv : HolAt v z) (i j : I) :
    hess (u+v) z i j = hess u z i j + hess v z i j := by
  have e : (fun y => dp (u+v) y j) =ᶠ[nhdsZ z] fun y => dp u y j + dp v y j :=
    (hu.eventually.and hv.eventually).mono fun _ h => congrFun (dp_add h.1 h.2) j
  rw [hess, dp_congr e, dp_add (holAt_p hu j) (holAt_p hv j)]
  rfl

theorem tr_add (hu : HolAt u z) (hv : HolAt v z) :
    tr g (u+v) z = tr g u z + tr g v z := by
  simp only [tr_def, hess_add hu hv, mul_add, Finset.sum_add_distrib]

theorem copy_add (hu : HolAt u z) (hv : HolAt v z) :
    copy g (u+v) z = copy g u z + copy g v z := by
  rw [copy, copy, copy, tr_add hu hv]
  have e : difZ (u+v) z (euler z) = _ := hu.difZ_add hv (euler z)
  rw [e, mul_add, mul_add, add_sub_add_comm]

theorem hess_mul (hu : HolAt u z) (hv : HolAt v z) (i j : I) :
    hess (u*v) z i j =
      (hess u z i j * v z + dp u z j * dp v z i) +
        (dp u z i * dp v z j + u z * hess v z i j) := by
  have e : (fun y => dp (u*v) y j) =ᶠ[nhdsZ z]
      fun y => dp u y j * v y + u y * dp v y j :=
    (hu.eventually.and hv.eventually).mono fun _ h => dp_mul h.1 h.2 j
  rw [hess, dp_congr e, dp_add ((holAt_p hu j).mul hv) (hu.mul (holAt_p hv j)), Pi.add_apply,
    dp_mul (holAt_p hu j) hv, dp_mul hu (holAt_p hv j)]
  rfl

section
omit [ArcTheory]

theorem dinv_symm {m : T} (h : Healthy m) (p q : V) :
    p ⬝ᵥ (m⁻¹ *ᵥ q) = q ⬝ᵥ (m⁻¹ *ᵥ p) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm.inv.eq, dotProduct_comm]

/-! ## Quadratic polynomials -/

def castV (v : V) : I → KC := fun i => ι (v i)

def pol (m : Tc) (v : V) : KC := castV v ⬝ᵥ (m *ᵥ castV v)

def wave (m : V → Tc) : OH := fun y => pol (m y.1) y.2

variable {m : V → Tc}

theorem dc (z : Phase 4) (v : V) :
    HasDifZ (fun y : Phase 4 => castV y.2) z (0,v) (castV v) := by
  unfold castV
  refine hasDifZ_pi_iff.mpr fun i => ?_
  have d := ((HasDifZ.id (x := z) (v := (0,v))).snd.apply i).linear (Algebra.linearMap K KC)
  exact d

theorem dm (m : V → Tc) (z : Phase 4) (v : V) :
    HasDifZ (fun y => m y.1 *ᵥ castV y.2) z (0,v) (m z.1 *ᵥ castV v) := by
  have d : HasDifZ (fun y => m z.1 *ᵥ castV y.2) z (0,v) (m z.1 *ᵥ castV v) :=
    (dc z v).linear ((Matrix.mulVecLin _).restrictScalars K)
  exact d.congr_line (.of_forall fun t => by
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero])

theorem dwave (h : (m z.1).IsSymm) (v : V) :
    difZ (wave m) z (0,v) = 2 * (castV v ⬝ᵥ (m z.1 *ᵥ castV z.2)) := by
  have e := ((dc z v).bilinear (dm m z v) (dotProductBilin K K)).difZ
  rw [two_mul]
  exact e.trans (congrArg (_ + ·) (show castV z.2 ⬝ᵥ (m z.1 *ᵥ castV v) = _ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]))

theorem castV_single (i : I) : castV (Pi.single i 1) = Pi.single i 1 := by
  funext j; simp [castV, Pi.single_apply, apply_ite]

theorem dp_wave (h : (m z.1).IsSymm) (i : I) :
    dp (wave m) z i = 2 * (m z.1 *ᵥ castV z.2) i := by
  rw [dp, dwave h, castV_single, single_dotProduct, one_mul]

theorem hess_wave (h : ∀ x, (m x).IsSymm) (i j : I) :
    hess (wave m) z i j = 2 * m z.1 j i := by
  have e : (fun y => dp (wave m) y j) = fun y => 2 * (m y.1 *ᵥ castV y.2) j :=
    funext fun _ => dp_wave (h _) _
  rw [hess, e]
  have d := (HasDifZ.const 2).mul ((dm m z (Pi.single i 1)).apply j)
  rw [castV_single, Matrix.mulVec_single] at d
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, zero_mul, zero_add] at d
  exact d.difZ

def co (g : V → T) : V → Tc := fun x => Matrix.of fun i j => ι ((g x)⁻¹ i j)

theorem co_symm {x} (h : Healthy (g x)) : (co g x).IsSymm :=
  Matrix.IsSymm.ext fun i j => congrArg ι (h.symm.inv.apply i j)

theorem co_id (p q : V) :
    castV p ⬝ᵥ (co g z.1 *ᵥ castV q) = ι (p ⬝ᵥ ((g z.1)⁻¹ *ᵥ q)) := by
  simp only [castV, Matrix.mulVec, dotProduct, co, Matrix.of_apply, KC.ofK_sum, KC.ofK_mul]

theorem Q_eq : Q g = wave (co g) := funext fun z => (co_id (z := z) _ _).symm

theorem dQ (hg : Healthy (g z.1)) (v : V) :
    difZ (Q g) z (0,v) = ι (2 * (v ⬝ᵥ ((g z.1)⁻¹ *ᵥ z.2))) := by
  rw [Q_eq, dwave (co_symm hg), co_id, KC.ofK_mul, KC.ofK_ofNat]

theorem dpQ (hg : Healthy (g z.1)) (i : I) :
    dp (Q g) z i = ι (2 * ((g z.1)⁻¹ *ᵥ z.2) i) := by
  rw [dp, dQ hg, single_dotProduct, one_mul]

theorem hessQ (hg : ∀ x, Healthy (g x)) (i j : I) :
    hess (Q g) z i j = ι (2 * (g z.1)⁻¹ j i) := by
  rw [Q_eq, hess_wave (fun x => co_symm (hg x)), co, Matrix.of_apply, KC.ofK_mul, KC.ofK_ofNat]

theorem lower {m : T} (h : Healthy m) : m * m⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_neg.ne)

theorem lower2 (hg : Healthy (g z.1)) (i : I) :
    ∑ j, cof g i j z * dp (Q g) z j = ι (2 * z.2 i) := by
  have hh : (g z.1 *ᵥ ((g z.1)⁻¹ *ᵥ z.2)) i = z.2 i := by
    rw [Matrix.mulVec_mulVec, lower hg, Matrix.one_mulVec]
  simp only [cof, dpQ hg, ← KC.ofK_mul, ← KC.ofK_sum]
  rw [← hh]
  exact congrArg ι (by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

theorem trace8 (hg : ∀ x, Healthy (g x)) :
    (∑ i, ∑ j, cof g i j z * hess (Q g) z i j) = 8 := by
  have e (i : I) : ∑ j, g z.1 i j * (2 * (g z.1)⁻¹ j i) = 2 := calc
    _ = 2 * (g z.1 * (g z.1)⁻¹) i i := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    _ = _ := by rw [lower (hg _), Matrix.one_apply_eq, mul_one]
  simp only [cof, hessQ hg, ← KC.ofK_mul, ← KC.ofK_sum, e]
  norm_num [nsmul_eq_mul]

end

theorem cross (hg : Healthy (g z.1)) (hu : HolAt u z) :
    ∑ i, ∑ j, cof g i j z * (dp (Q g) z j * dp u z i) = 2 * difZ u z (euler z) := by
  simp_rw [← mul_assoc (cof ..), ← Finset.sum_mul, lower2 hg]
  rw [difZ_eq_xp hu]
  simp only [euler, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    KC.ofK_mul, KC.ofK_ofNat, mul_assoc, KC.smul_def, Finset.mul_sum]

theorem cross' (hg : Healthy (g z.1)) (hu : HolAt u z) :
    ∑ i, ∑ j, cof g i j z * (dp (Q g) z i * dp u z j) = 2 * difZ u z (euler z) := by
  rw [Finset.sum_comm, ← cross hg hu]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cof, cof, hg.symm.apply]

theorem product (hg : ∀ x, Healthy (g x)) (hq : HolAt (Q g) z) (hu : HolAt u z) :
    copy g (Q g * u) z = -(Q g z * (Q g z * tr g u z)) := by
  have e : difZ (Q g) z (euler z) = 2 * Q g z := by
    rw [euler, dQ (hg _), KC.ofK_mul, KC.ofK_ofNat]
    rfl
  have f : difZ (Q g * u) z (euler z) = _ := hq.difZ_mul hu (euler z)
  rw [copy, f, e, tr_def, tr_def]
  simp only [hess_mul hq hu, mul_add, Finset.sum_add_distrib,
    cross (hg _) hu, cross' (hg _) hu]
  have last (i j : I) : cof g i j z * (Q g z * hess u z i j) =
      Q g z * (cof g i j z * hess u z i j) := mul_left_comm ..
  simp only [last, ← Finset.mul_sum]
  simp only [← mul_assoc, ← Finset.sum_mul, trace8 hg]
  ring

/-! ## Price estimates -/

structure Drum (g : V → T) (w : ℝ) (z : Phase 4) : Prop where
  healthy (x) : Healthy (g x)
  hol : Hol (fun y => g y.1) (disc w z)
  inv : Hol (fun y => (g y.1)⁻¹) (disc w z)
  wp : 0 ≤ w
  mom : ExactPrice 0 z.2
  null : quadForm (g z.1) z.2 = 0

variable {r : ℝ} {y : Phase 4}

section
omit [ArcTheory]

theorem Drum.mono (h : Drum g w z) (hr : w ≤ r) : Drum g r z :=
  {h with hol := h.hol.mono (disc_anti hr), inv := h.inv.mono (disc_anti hr), wp := h.wp.trans hr}

theorem Drum.price_mom (h : Drum g w z) (hy : y ∈ disc w z) : Price 0 y.2 := by
  have d : High w (y - z) := hy
  have d' : High w (y.2 - z.2) := d.snd
  zprice [d', h.wp, h.mom.price]

theorem Drum.hol_cof (h : Drum g w z) (i j : I) : Hol (cof g i j) (disc w z) :=
  ((h.hol.apply i).apply j).linear (Algebra.linearMap K KC)

def nom (g : V → T) (z : Phase 4) : K := quadForm (g z.1) z.2

theorem hol_bil {s : Set (Phase 4)} {M : Phase 4 → T} (h : Hol M s)
    {a b : Phase 4 → V} (ha : Hol a s) (hb : Hol b s) :
    Hol (fun y => a y ⬝ᵥ (M y *ᵥ b y)) s := by
  simp only [Matrix.mulVec, dotProduct]
  exact .sum fun i _ => (ha.apply i).mul (.sum fun j _ => ((h.apply i).apply j).mul (hb.apply j))

theorem Drum.hol_nom (h : Drum g w z) : Hol (nom g) (disc w z) :=
  hol_bil h.inv (.snd .id) (.snd .id)

theorem Drum.hol_Q (h : Drum g w z) : Hol (Q g) (disc w z) :=
  h.hol_nom.linear (Algebra.linearMap K KC)

theorem Drum.null_Q (h : Drum g w z) : Q g z = 0 := by rw [Q,h.null,KC.ofK_zero]

theorem price_bil {M : T} {a b : V} (h : Price 0 M) (ha : Price 0 a) (hb : Price 0 b) :
    Price 0 (a ⬝ᵥ (M *ᵥ b)) := by zprice [h,ha,hb]

theorem Drum.price_nom (h : Drum g w z) (hy : y ∈ disc w z) : Price 0 (nom g y) :=
  price_bil (h.healthy _).inv_price (h.price_mom hy) (h.price_mom hy)

theorem price_single (i : I) : Price 0 (Pi.single i (1:K) : V) :=
  price_pi_iff.mpr fun j => by simp only [Pi.single_apply]; split <;> zprice []

end

theorem hol_hess (hu : Hol u (disc w z)) (i j : I) : Hol (fun y => hess u y i j) (disc w z) :=
  ((hol_dp hu (.disc _ _)).apply j).hol_difZ_const (.disc _ _) _

theorem hol_tr (h : Drum g w z) (hu : Hol u (disc w z)) : Hol (tr g u) (disc w z) :=
  .mul (.const _) (.sum fun i _ => .sum fun j _ => (h.hol_cof i j).mul (hol_hess hu i j))

theorem hol_copy (h : Drum g w z) (hu : Hol u (disc w z)) : Hol (copy g u) (disc w z) := by
  unfold copy
  have e : Hol euler (disc w z) := .pair (.const _) (.snd .id)
  have d : Hol (fun y => difZ u y (euler y)) (disc w z) := by
    have aux := (hu.hol_difZ (.disc _ _)).comp (.pair .id e) (fun _ em => ⟨em,trivial⟩)
    exact aux
  exact .sub (.mul (.const _) d) (h.hol_Q.mul (hol_tr h hu))

theorem price_copy (h : Drum g w z) (hu : Hol u (disc w z))
    (hp : ∀ y ∈ disc w z, Price p (u y)) (hy : y ∈ disc w z) :
    Price (p-w-w) (copy g u y) := by
  have d (j : I) (x) (hx : x ∈ disc w z) : Price (p-w) (dp u x j) :=
    (hu.price_difZ_disc hp hx (.pair .zero (price_single j))).mono (by price [])
  have hh (i j : I) : Price (p-w-w) (hess u y i j) :=
    (((hol_dp hu (.disc _ _)).apply j).price_difZ_disc (d j) hy
      (.pair .zero (price_single i))).mono (by price [])
  have e : Price (p+0-w) (difZ u y (euler y)) :=
    hu.price_difZ_disc hp hy (.pair .zero (h.price_mom hy))
  have a : Price (p-w-w) (∑ i, ∑ j, cof g i j y * hess u y i j) :=
    .sum fun i _ => .sum fun j _ =>
      ((((h.healthy y.1).price.apply i).apply j).ofK.mul (hh i j)).mono (by price [])
  have q : Price 0 (Q g y) := (h.price_nom hy).ofK
  rw [copy, tr_def]
  zprice [h.wp, e, a, q]

/-! ## Jet API -/

theorem jet_of_disc (hw : 0 ≤ w) (hu : Hol u (disc w z)) (hp : ∀ y ∈ disc w z, Price p (u y)) :
    Tone.Jet (p-w) z u := by
  have m : z ∈ disc w z := by simp
  exact ⟨(hp _ m).mono (by price [hw]),
    price_pi_iff.mpr fun i => (hu.price_difZ_disc hp m (.pair (price_single i) .zero)).mono
      (by price []),
    price_pi_iff.mpr fun i => (hu.price_difZ_disc hp m (.pair .zero (price_single i))).mono
      (by price [])⟩

theorem jet_add (hu : HolAt u z) (hv : HolAt v z)
    (a : Tone.Jet p z u) (b : Tone.Jet p z v) : Tone.Jet p z (fun y => u y + v y) :=
  ⟨a.val.add b.val, dx_add hu hv ▸ a.dx.add b.dx, dp_add hu hv ▸ a.dp.add b.dp⟩

omit [ArcTheory] in
theorem jet_congr (h : Tone.Jet p z u) (e : u =ᶠ[nhdsZ z] v) : Tone.Jet p z v :=
  ⟨of_eventually_nhdsZ e ▸ h.val, dx_congr e ▸ h.dx, dp_congr e ▸ h.dp⟩

omit [ArcTheory] in
theorem jet_mono (h : Tone.Jet p z u) (e : r ≤ p) : Tone.Jet r z u :=
  ⟨h.val.mono e, h.dx.mono e, h.dp.mono e⟩

theorem jet_product (hu : HolAt u z) (hv : HolAt v z) (a : u z = 0) (b : v z = 0) :
    Tone.Jet p z (fun y => u y * v y) := by
  constructor
  · rw [a, zero_mul]; exact .zero
  · refine price_pi_iff.mpr fun i => ?_
    rw [dx_mul hu hv, a, b, zero_mul, mul_zero, add_zero]; exact .zero
  · refine price_pi_iff.mpr fun i => ?_
    rw [dp_mul hu hv, a, b, zero_mul, mul_zero, add_zero]; exact .zero

theorem jet_of_extension (h : Drum g w z) (hv : Hol v (disc w z))
    (hp : ∀ y ∈ disc w z, Price p (v y))
    {f : OH} (hf : HolAt f z) (e : u =ᶠ[nhdsZ z] v + Q g * f) :
    Tone.Jet (p-w-w-w) z (copy g u) := by
  have hv' : HolAt v z := hv.atZ (.disc _ _)
  have c := hol_copy h hv
  have cj := jet_of_disc h.wp c fun _ hy => price_copy h hv hp hy
  have q := h.hol_Q.atZ (.disc _ _)
  have t : HolAt (tr g f) z := by
    obtain ⟨r,hr⟩ := hf
    exact ⟨max w r, hol_tr (h.mono (le_max_left ..)) (hr.mono (disc_anti (le_max_right ..)))⟩
  have s := (q.mul t).neg
  have a := jet_product (p := p-w-w-w) q s h.null_Q (by rw [h.null_Q, zero_mul, neg_zero])
  apply jet_congr (jet_add (c.atZ (.disc _ _)) (q.mul s) cj a)
  filter_upwards [eventually_eventually_nhdsZ e, hv'.eventually, q.eventually, hf.eventually]
    with x ex vx qx fx
  have m : HolAt (Q g * f) x := qx.mul fx
  rw [copy_congr ex, copy_add vx m, product h.healthy qx fx, mul_neg]

/-! ## Retraction -/

omit [ArcTheory] in
theorem normal (h : Drum g w z) :
    ∃ n : V, Price 0 n ∧ z.2 ⬝ᵥ ((g z.1)⁻¹ *ᵥ n) = 1 := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt high_pi_iff.mpr h.mom.low)
  change Low 0 (z.2 i) at hi
  refine ⟨(z.2 i)⁻¹ • ((g z.1) *ᵥ Pi.single i 1), ?_, ?_⟩
  · zprice [hi,(h.healthy z.1).price,price_single i]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.healthy _).det_neg.ne),
    Matrix.one_mulVec, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  exact inv_mul_cancel₀ (by zprice [hi])

omit [ArcTheory] in
theorem root_id {m : T} (h : Healthy m) (p n : V) {d : K}
    (hd : d^2 = (p ⬝ᵥ (m⁻¹ *ᵥ n))^2 - quadForm m p * quadForm m n)
    (hne : p ⬝ᵥ (m⁻¹ *ᵥ n) + d ≠ 0) :
    quadForm m (p + quadForm m p • ((-(p ⬝ᵥ (m⁻¹ *ᵥ n) + d)⁻¹) • n)) = 0 := by
  rw [smul_smul]
  unfold quadForm at *
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, dinv_symm h n p, smul_eq_mul]
  field_simp
  linear_combination (p ⬝ᵥ (m⁻¹ *ᵥ p)) * hd

variable [ElemTheory]

theorem retract (h : Drum g w z) : ∃ a : Phase 4 → Phase 4, Hol a (disc w z) ∧
    ∀ y ∈ disc w z, Price 0 (a y) ∧ nom g (y + nom g y • a y) = 0 := by
  obtain ⟨n,pn,bz⟩ := normal h
  let b (y : Phase 4) := y.2 ⬝ᵥ ((g y.1)⁻¹ *ᵥ n)
  let c (y : Phase 4) := quadForm (g y.1) n
  let d (y) := (b y)^2 - nom g y * c y
  have hb : Hol b (disc w z) := hol_bil h.inv (.snd .id) (.const n)
  have hc : Hol c (disc w z) := hol_bil h.inv (.const n) (.const n)
  have hd : Hol d (disc w z) := (hb.pow 2).sub (h.hol_nom.mul hc)
  have dz : d z = 1 := by simp only [d,b,bz,one_pow,nom,h.null,zero_mul,sub_zero]
  have pb (y) (hy : y ∈ disc w z) : Price 0 (b y) :=
    price_bil (h.healthy _).inv_price (h.price_mom hy) pn
  have pc (y) : Price 0 (c y) := price_bil (h.healthy _).inv_price pn pn
  have pd (y) (hy : y ∈ disc w z) : Price 0 (d y) := by
    unfold d; zprice [pb y hy, pc y, h.price_nom hy]
  have f : Set.MapsTo d (disc w z) (disc 0 1) := dz ▸ hd.mapsTo_disc pd
  let e (y) := b y + (d y).sqrt
  have he : Hol e (disc w z) := hb.add ((hol_sqrt (by zprice [])).comp hd f)
  have pe (y) (hy : y ∈ disc w z) : Price 0 (e y) := by
    unfold e; zprice +sign [pb y hy,f hy]
  have ez : e z = 2 := by simp only [e,dz,K.sqrt_one,b,bz,one_add_one_eq_two]
  have ep (y) (hy : y ∈ disc w z) : ExactPrice 0 (e y) := by
    have m := he.mapsTo_disc pe hy
    rw [ez] at m
    zprice [m]
  refine ⟨fun y => (0, (-(e y)⁻¹) • n), .pair (.const 0) ((he.inv ep).neg.smul (.const n)),
    fun y hy => ⟨.pair .zero (by zprice [ep y hy,pn]), ?_⟩⟩
  have ne : e y ≠ 0 := by zprice [ep y hy]
  simp only [nom, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.snd_add, Prod.smul_snd]
  exact root_id (h.healthy _) y.2 n (K.sq_sqrt (by zprice +sign [f hy])) ne

theorem jet_copy (h : Drum g w z) (hu : Hol u (disc w z))
    (hp : ∀ y ∈ disc w z, nom g y = 0 → Price p (u y)) :
    Tone.Jet (p - 6*w) z (copy g u) := by
  obtain ⟨a,ha,m⟩ := retract h
  let t (y) := y + nom g y • a y
  have hw : w ≤ 2*w := by price [h.wp]
  have ht : Hol t (disc (2*w) z) :=
    (Hol.id.add (h.hol_nom.smul ha)).mono (disc_anti hw)
  have tm : Set.MapsTo t (disc (2*w) z) (disc w z) := by
    intro y hy
    have hy' := disc_anti hw hy
    have b := h.hol_nom.high_sub_disc (fun _ hx => h.price_nom hx) hy' mem_disc_self
      (mem_disc.mp hy)
    have zz : nom g z = 0 := h.null
    rw [zz, sub_zero] at b
    apply disc_subset hy'
    unfold t
    exact add_mem_disc (by zprice [b,(m y hy').1])
  let f : OH := fun y => -slopeZ u y (a y) (nom g y)
  have hf : HolAt f z := by
    have r := (hu.atZ (.disc _ _)).holAt_slopeZ (a z)
    have zz : nom g z = 0 := h.null
    rw [← zz] at r
    exact (r.comp (f := fun y => (y,a y,nom g y)) (.pair .id
      (.pair (ha.atZ (.disc _ _)) (h.hol_nom.atZ (.disc _ _))))).neg
  refine jet_mono (jet_of_extension (h.mono hw) (hu.comp ht tm)
    (fun y hy => hp _ (tm hy) (m y (disc_anti hw hy)).2) hf ?_) (by price [])
  refine .of_forall fun y => ?_
  change u y = u (t y) + ι (nom g y) * -slopeZ u y (a y) (nom g y)
  rw [mul_neg, ← KC.smul_def, smul_slopeZ, neg_sub, add_sub_cancel]

/-! ## Application to an optical wave -/

variable {m : V → Tc}

structure Clear (g : V → T) (m : V → Tc) : Prop where
  symm (x) : (m x).IsSymm
  null (x) : ∑ i, ∑ j, ι (g x i j) * m x i j = 0

section
omit [ArcTheory] [ElemTheory]

theorem Clear.euler (h : Clear g m) (z : Phase 4) :
    difZ (wave m) z (euler z) = (2 : K) • wave m z := by
  rw [OpticK.euler, dwave (h.symm _), KC.smul_def, KC.ofK_ofNat]; rfl

theorem Clear.tr (h : Clear g m) (z : Phase 4) : tr g (wave m) z = 0 := by
  rw [tr_def]
  have e (i j) : cof g i j z * hess (wave m) z i j =
      2 * (ι (g z.1 i j) * m z.1 i j) := by
    rw [cof, hess_wave h.symm, (h.symm _).apply i j, mul_left_comm]
  simp only [e, ← Finset.mul_sum, h.null, mul_zero]

theorem Clear.copy (h : Clear g m) (z : Phase 4) : copy g (wave m) z = wave m z := by
  rw [Jet.copy, h.euler, h.tr, mul_zero, sub_zero, KC.smul_def, KC.ofK_ofNat,
      inv_mul_cancel_left₀ (by norm_num)]

end

/-- Matching on the cone suffices for matching jets, provided the
wave is already trace-adjusted up to small error. -/
theorem match_jet (h : Drum g w z)
    (hu : Hol u (disc w z)) (hv : Hol v (disc w z)) (he : EulerGerm 2 v z)
    (herr : ∀ y ∈ disc w z, Price p (u y - (v y - Q g y * tr g v y)))
    {want : OH} (hw : Hol want (disc w z)) (hc : want = wave m) (hm : Clear g m)
    (hp : ∀ y ∈ disc w z, nom g y = 0 → Price p (u y - want y)) :
    Tone.Jet (p - 6*w) z (u - want) := by
  have d := hu.sub (hv.sub (h.hol_Q.mul (hol_tr h hv)))
  have j := jet_mono (r := p - 6*w) (jet_of_disc h.wp d herr) (by price [h.wp])
  have s : Hol (v - want) (disc w z) := hv.sub hw
  have a : Tone.Jet (p - 6*w) z (copy g (v - want)) := by
    apply jet_copy h s
    intro y hy e
    have b := herr y hy
    have q : Q g y = 0 := by change ι (nom g y) = 0; rw [e, KC.ofK_zero]
    rw [q, zero_mul, sub_zero] at b
    simpa only [sub_sub_sub_cancel_left, Pi.sub_apply] using (hp y hy e).sub b
  apply jet_congr (jet_add (d.atZ (.disc _ _)) ((hol_copy h s).atZ (.disc _ _)) j a)
  filter_upwards [he.eq_near, (s.atZ (.disc _ _)).eventually, (hw.atZ (.disc _ _)).eventually]
    with y e sy wy
  have ew : copy g want y = want y := hc ▸ hm.copy y
  have ev : copy g v y = v y - Q g y * tr g v y := by
    rw [copy,e,KC.smul_def, KC.ofK_ofNat, inv_mul_cancel_left₀ (by norm_num)]
  have c := copy_add (g := g) sy wy
  rw [sub_add_cancel, ew] at c
  rw [← ev, c, add_comm (copy _ _ _), ← sub_sub, sub_add_cancel]
  rfl

end Jet
end Visage
end

/-! ## Large-aperture polynomials -/

open Visage Visage.Jet ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

namespace Visage.Jet

variable {m : KM} {p w : ℝ} {v : K4}

theorem pol_smul (c : KC) (m : KM) (v : K4) :
    pol (c • m) v = c * pol m v := by
  rw [pol, pol, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem pol_zero (v : K4) : pol 0 v = 0 := by simp [pol]

theorem pol_scale (r : K) (m : KM) (v : K4) :
    pol m (r • v) = r ^ 2 • pol m v := by
  have e : castV (r • v) = (r : KC) • castV v := by
    funext i; simp [castV]
  rw [pol, pol, e, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, KC.smul_def, sq, KC.ofK_mul, mul_assoc]

theorem pol_conj {m n : KM} (h : ∀ i j, n i j = conj (m i j)) (v : K4) :
    pol n v = conj (pol m v) := by
  simp [pol, Matrix.mulVec, dotProduct, castV, h]

theorem pol_price (hm : Price p m) (hv : Price w v) : Price (p + 2*w) (pol m v) := by
  have h : Price w (castV v) := fun i => (hv.apply i).ofK
  rw [pol]
  zprice [hm,h]

theorem pol_arc {m : K → KM} {v : K → K4}
    (hm : Arc m) (hv : Arc v) : Arc (fun t => pol (m t) (v t)) := by
  have d (i) : Arc (fun t => castV (v t) i) :=
    (hv.apply i).linear (Algebra.linearMap K KC)
  simp only [pol, Matrix.mulVec, dotProduct]
  exact .sum fun i _ => (d i).mul (.sum fun j _ => ((hm.apply i).apply j).mul (d j))

theorem pol_hol {X : Type} [Arcs X] {s : Set X} {m : X → KM} {v : X → K4}
    (hm : Hol m s) (hv : Hol v s) : Hol (fun t => pol (m t) (v t)) s :=
  fun _ a b => pol_arc (hm a b) (hv a b)

theorem pol_lifts {X R : Type} [Reps X R] {s : Set X} {m : X → KM} {v : X → K4}
    (hm : LiftsOn m s) (hv : LiftsOn v s) : LiftsOn (fun t => pol (m t) (v t)) s := by
  have d (i) : LiftsOn (fun t => castV (v t) i) s := (hv.apply i).ofK
  simp only [pol, Matrix.mulVec, dotProduct]
  refine LiftsOn.sum (f := fun i t => castV (v t) i * ∑ j, m t i j * castV (v t) j) ?_
  exact fun i _ => (d i).mul (.sum (f := fun j t => m t i j * castV (v t) j)
    (fun j _ => (hm.entry i j).mul (d j)))

end Visage.Jet

namespace Capsule.Wide

variable {L : K} {f : KnotFrame} {ok : Set K4} {w p : ℝ} {Y Z : K4 → KC}

theorem lower (hy : Wide L f ok w Y) (e : p ≤ w) : Wide L f ok p Y := by
  refine ⟨fun δ hδ => ?_⟩
  obtain ⟨U,a,b,c,d⟩ := hy.extend δ hδ
  exact ⟨U,a,b,fun _ h => (c _ h).mono e,d⟩

theorem congr (hy : Wide L f ok w Y)
    (e : ∀ u ∈ ok, f.quad u = 0 → Y u = Z u) : Wide L f ok w Z := by
  refine ⟨fun δ hδ => ?_⟩
  obtain ⟨U,a,b,c,d⟩ := hy.extend δ hδ
  exact ⟨U,a,b,c,fun u h k t l => (e u h k).symm.trans (d u h k t l)⟩

theorem plus (hy : Wide L f ok w Y) (hz : Wide L f ok w Z) :
    Wide L f ok w (fun u => Y u + Z u) := by
  refine ⟨fun δ hδ => ?_⟩
  obtain ⟨U,a,b,c,d⟩ := hy.extend δ hδ
  obtain ⟨V,a',b',c',d'⟩ := hz.extend δ hδ
  exact ⟨fun ξ => U ξ + V ξ, a.add a', b.add b',
    fun _ h => (c _ h).add (c' _ h),
    fun u h k t l => by rw [d u h k t l, d' u h k t l, smul_add]⟩

theorem cmul (hy : Wide L f ok w Y) {a : KC} (ha : Price 0 a) :
    Wide L f ok w (fun u => a * Y u) := by
  refine ⟨fun δ hδ => ?_⟩
  obtain ⟨U,b,c,d,e⟩ := hy.extend δ hδ
  exact ⟨fun ξ => a * U ξ, .mul (.const _) b, .mul (.const _) c,
    fun _ h => (ha.mul (d _ h)).mono (zero_add _).ge,
    fun u h k t l => by rw [e u h k t l, mul_smul_comm]⟩

theorem minus (hy : Wide L f ok w Y) (hz : Wide L f ok w Z) :
    Wide L f ok w (fun u => Y u - Z u) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hy.plus (hz.cmul (.neg .one))

private theorem send_lifts (f : KnotFrame) :
    LiftsOn f.send Set.univ := by
  let D : Set KnotFrame.Y := Set.univ
  have r : LiftsOn f.rise D := by
    have v : LiftsOn (fun ξ => f.G *ᵥ ξ) D := .mulVec (.const _) .id
    unfold KnotFrame.rise dotProduct
    simp only [div_eq_mul_inv]
    exact .mul (.sum (f := fun i ξ => ξ i * (f.G *ᵥ ξ) i)
      (fun i _ => (.mul (.apply .id i) (v.apply i)))) (.const _)
  have d : LiftsOn f.dir D := .add (.add (.const _) (.mulVec (.const _) .id))
    (r.smul (.const _))
  exact .smul (.const _) (.mulVec (.const _) d)

/-- A quadratic polynomial has the large angular width. The cost includes
two movement fees and the cost of four powers of `L`. -/
theorem quadratic {m : KM} {b ℓ : ℝ}
    (hf : f.Valid b) (hL : Price (-ℓ) L) (hne : L ≠ 0) (hℓ : 0 ≤ ℓ)
    (hm : Price p m) (hw : w ≤ p - 4*ℓ - 2*KnotFrame.fee b) :
    Wide L f ok w (pol m) := by
  refine ⟨fun δ hδ => ?_⟩
  refine ⟨fun ξ => pol m (f.send (L • ξ)),
    pol_lifts (.const _) ((send_lifts _).comp (.smul (.const _) .id) (fun _ _ => trivial)),
    pol_hol (.const _) (hf.send_hol.comp (.smul (.const _) .id) (fun _ _ => trivial)), ?_, ?_⟩
  · intro ξ h
    have g : Price (-ℓ) (L • ξ) :=
      (hL.smul (show Price δ ξ from h)).mono (by price [hδ])
    exact (pol_price hm (hf.send hℓ g)).mono (by price [hw])
  · intro u _ h k _
    rw [← pol_scale, KnotFrame.screenArg, smul_inv_smul₀ hne, ← hf.null_eq h k]

end Capsule.Wide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
