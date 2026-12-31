module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Portrait

/-!
# Geometry at the resting frame

ADS jfabric, "The trace measurements" and
"Recovering the test from the measurements" (F E5). Algebra and
calculus tools on the plane needed both in gauging the trace tests
and in recovering them from collision data.

In particular, we use that Lie derivatives of the plane metric
are Jacobi fields, as is the plane metric itself. For the converse
part of the argument to remove an infinitesimal conformal ambiguity,
we derive the linearized conformal formula — in this file via dual
numbers.

Other tools here include differential algebra and antidifferentiation
for radial polynomials (twigs); the Lie gauge restoration on the
axial row and its inverse estimate; and passage to odd part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix

/-! ## Conformal variation -/

section Jets

open EE
open scoped DualNumber

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
variable {g : Matrix ι ι R} {dg : ι → Matrix ι ι R}
  {ddg : ι → ι → Matrix ι ι R}

private lemma duo_conformalTerm (u ddz : Matrix ι ι R) (dz : ι → R) :
    conformalTerm 1 (duoV 0 ((-half : R) • dz)) (duoM 0 ((-half : R) • ddz))
      (duoM g 0) (duoM u 0) (fun i => duoM (dg i) 0) =
    duoM 0 ((-half : R) • EE.hess (christ u dg) dz ddz) := by
  unfold conformalTerm
  rw [one_smul, christ_duo_gen]
  ext i j : 1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hess,
    nablaCov, Matrix.of_apply, half_duo, duoV_apply, Pi.zero_apply, duoM_apply,
    Matrix.mulVec, dotProduct, duo_mul, zero_mul, mul_zero, add_zero, sum_duo,
    Finset.sum_const_zero, duo_sub, sub_zero, Pi.smul_apply]
  rw [mul_sub, Finset.mul_sum]
  simp only [mul_left_comm _ (-half : R)]

variable [DecidableEq ι] [EE.Theory]

private lemma lin_conf_jet (hg : IsMetricJet g dg ddg) (hd : Fintype.card ι = 4)
    (z : R) (dz : ι → R) (ddz : Matrix ι ι R) (hs : ddz.IsSymm) :
    linEinstein 0 g g⁻¹ dg ddg (z • g)
      (fun i => dz i • g + z • dg i)
      (fun i j => ddz i j • g + dz j • dg i + (dz i • dg j + z • ddg i j)) =
    -EE.hess (christ g⁻¹ dg) dz ddz + pair g⁻¹ (EE.hess (christ g⁻¹ dg) dz ddz) • g := by
  let r : R := -half
  have r2 : 2 * r = -1 := by rw [show r = -half from rfl, mul_neg, two_mul_half]
  have hdual : IsMetricJet (duoM g 0) (fun i => duoM (dg i) 0)
      (fun i j => duoM (ddg i j) 0) :=
    hg.duo (dh := 0) (ddh := 0)
      ⟨Matrix.isSymm_zero, fun _ => Matrix.isSymm_zero, fun _ _ => Matrix.isSymm_zero, fun _ _ => rfl⟩
  have hc := (hdual.weightFacts 1 (duoV 0 (r • dz)) (duoM_isSymm Matrix.isSymm_zero
    (hs.smul r))).einstein_weight hd 0
  rw [inv_duoM hg.isUnit_det, show linInv g⁻¹ 0 = 0 by simp [linInv, raise],
    duo_conformalTerm, one_pow, one_smul] at hc
  -- Also scale by 1 + ε z. This inserts the value of the conformal factor into the jet.
  have scale (d e) :
      einstein 0 (duoM g 0) (duoM g⁻¹ 0) d e =
      einstein (duo 0 0) (duoM g (z • g)) (duoM g⁻¹ (linInv g⁻¹ (z • g)))
        (duo 1 z • d) (duo 1 z • e) := by
    have hz : duo 1 z * duo 1 (-z) = 1 := by
      rw [duo_mul, one_mul, one_mul, mul_one, neg_add_cancel]; rfl
    have hh := einstein_rescale hz 1 0 (duoM g 0) (duoM g⁻¹ 0) d e
    simp only [one_pow, one_smul, duoM_smul, mul_one, mul_zero, zero_add] at hh
    rw [linInv, raise, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hg.isUnit_det,
      Matrix.smul_mul, one_mul, ← neg_smul]
    exact hh.symm
  rw [scale] at hc
  have rhs := einstein_duo 0 g g⁻¹ dg ddg 0 0 0
  rw [show linInv g⁻¹ 0 = 0 by simp [linInv, raise], ← zero_duo, (linEinstein_linear ..).zero] at rhs
  simp only [Pi.zero_apply] at rhs
  rw [rhs] at hc
  have d : duo 1 z • weightOne 1 (duoV 0 (r • dz)) (duoM g 0)
      (fun i => duoM (dg i) 0) = fun i => duoM (dg i) (dz i • g + z • dg i) := by
    funext i
    simp only [Pi.smul_apply, weightOne, one_smul, duoV_apply, Pi.zero_apply,
      smul_eq_mul, two_duo, duo_mul, mul_zero, add_zero, ← mul_assoc,
      r2, neg_one_mul, duoM_smul, zero_smul, zero_add, duoM_sub, sub_zero, zero_sub,
      neg_smul, neg_neg]
  have dd : duo 1 z • weightTwo 1 (duoV 0 (r • dz)) (duoM 0 (r • ddz))
      (duoM g 0) (fun i => duoM (dg i) 0) (fun i j => duoM (ddg i j) 0) =
      fun i j => duoM (ddg i j)
        (ddz i j • g + dz j • dg i + (dz i • dg j + z • ddg i j)) := by
    funext i j
    simp only [Pi.smul_apply, weightTwo, duoV_apply, Pi.zero_apply, one_pow, one_smul,
      mul_one, show (6 : DualNumber R) = duo 6 0 from rfl, duo_mul, zero_mul, mul_zero,
      add_zero, duoM_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
      two_duo, duoM_smul, zero_smul, duoM_add, duoM_sub, sub_zero, zero_sub, zero_add,
      smul_zero, smul_add, smul_smul, ← mul_assoc, r2, neg_one_mul, neg_smul]
    congr 1; abel
  rw [d, dd, einstein_duo, pair_duo] at hc
  simp only [show (-half : R) = r from rfl, pair_zero, add_zero, pair_smul, zero_sub,
    two_duo, duo_mul, mul_zero, ← mul_assoc, r2, neg_one_mul, duo_neg, neg_zero, neg_neg,
    duoM_smul, smul_smul, neg_one_smul, duoM_add, zero_smul, smul_zero, zero_add] at hc
  ext i j
  exact congrArg (fun m => (m i j).snd) hc

end Jets

open ZoomCalc
variable [Zoom]
open EE.Spot Cal

theorem linEinstein_conformal [EE.Theory] [Cal.ZoomTheory]
    {g : MF} (hg : ∀ X, IsMetricAt g X)
    {z : K4 → KC} (hz : ∀ X, nice z X) (X : K4) :
    linEinstein 0 g (fun x => z x • g x) X =
      -hess g z X + EE.pair (g X)⁻¹ (hess g z X) • g X := by
  have d (x) := funext <| dm_smul (hz x) (hg x).nice
  have dd : ddm (fun x => z x • g x) X =
      fun i j => dds z X i j • g X + ds z X j • dm g X i +
        (ds z X i • dm g X j + z X • ddm g X i j) := by
    funext i j
    have m := (hg X).nice
    have m' := nice_dm m j
    simp only [ddm, d]
    rw [dm_add (m.smul ((hz X).diff j)) (m'.smul (hz X)), Pi.add_apply,
      dm_smul ((hz X).diff j) m, dm_smul (hz X) m']
    rfl
  unfold linEinstein
  rw [dd, d]
  exact lin_conf_jet (hg X).jet (Fintype.card_fin _) (z X) (ds z X) (dds z X) (dds_isSymm (hz X))

variable [Request] [Design] [Forecast] {s : Stage}

/-- Setup including access to field and site calculus. -/
structure Workshop (s : Stage) : Prop where
  val : s.Valid
  laws : s.rest.FieldLaws
  site : SiteLaw s.toPlane

namespace Workshop

theorem pv (h : Workshop s) : s.toPlane.Valid (s.fy s.geom) := h.val.frame.plane

variable [PlaneTheory]

theorem valid (h : Workshop s) : s.rest.Valid := h.pv.geometry.valid

theorem vacuum (h : Workshop s) (X : K4) : s.rest.Vacuum X := h.pv.geometry.vacuum X

omit [PlaneTheory] in
theorem lam : (s.rest.lam : KC) = 0 := KC.ofK_zero

variable [Cal.ZoomTheory]

theorem vacuum_c (h : Workshop s) (X : K4) : einstein 0 s.rest.gc X = 0 := by
  have m := (h.laws.metricAt_c X).isMetric
  rw [← lam (s := s)]
  exact (m.density_zero_iff _ (h.laws.mu_ne_zero X).isUnit ..).mp
    (h.laws.density_zero (h.vacuum X))

theorem L_eq (h : Workshop s) (f : MF) (X : K4) :
    s.rest.L f X = (2 * s.rest.mu X) •
      EE.raise (s.rest.gc X)⁻¹ (linEinstein 0 s.rest.gc f X) := by
  have v := h.vacuum_c X
  unfold einstein at v
  simp only [Rest.L, lam, linDensity, EE.linDensity, EE.linRaise, EE.density, v,
    EE.raise_zero, mul_zero, zero_mul, add_zero, smul_zero]
  rfl

theorem L_gc [EE.Theory] (h : Workshop s) : s.rest.L s.rest.gc = 0 := by
  funext X
  have e := linEinstein_conformal h.laws.metricAt_c (z := fun _ => 1) (fun _ => nice_const 1) X
  have H : hess s.rest.gc (fun _ => 1) X = 0 := by
    ext i j : 1
    simp only [hess, EE.hess, EE.nablaCov, Matrix.of_apply, ds, dds, dv, D_const, mul_zero,
      Finset.sum_const_zero, sub_zero, Matrix.zero_apply]
  simp only [one_smul, H, neg_zero, EE.pair_zero, zero_smul, add_zero] at e
  rw [h.L_eq, e, EE.raise_zero, smul_zero]
  rfl

theorem L_lie (h : Workshop s) {u : Wind} (hu : Reg u) :
    s.rest.L (lieCov u s.rest.gc) = 0 := by
  rw [h.laws.L_lie hu, show density (s.rest.lam : KC) s.rest.mu s.rest.gc = fun _ => 0 from
    funext (fun X => h.laws.density_zero (h.vacuum X))]
  funext X
  ext i j : 1
  simp only [lieDen, EE.lieDen, dm_const, Pi.zero_apply, Matrix.zero_apply, mul_zero,
    Matrix.of_apply, sub_self, add_zero, Finset.sum_const_zero]

end Workshop

/-! ## Twigs

We keep the polynomial degree in the radial coordinate explicit;
the angular coefficients need not be polynomial.
-/

namespace Twig

variable {ℓ : K} {d e : ℕ}

section
variable {E R : Type} [AddCommMonoid E] [Module K E] [Arcs E] [Reps E R] [SMul KC E]
variable {f g : K4 → E}

theorem cong (h : Twig s ℓ d f) (he : ∀ X, f X = g X) : Twig s ℓ d g :=
  funext he ▸ h

theorem mono (h : Twig s ℓ d f) (le : d ≤ e) : Twig s ℓ e f :=
  ⟨h.uniform, h.flo, fun t => (h.low t).mono le⟩

theorem reg (h : Twig s ℓ d f) : Reg f := .of_uniform h.uniform

variable {m n : Type}

theorem apply {f : K4 → m → E} (h : Twig s ℓ d f) (i : m) :
    Twig s ℓ d (fun X => f X i) :=
  ⟨h.uniform.apply i, h.flo.apply i, fun t => (h.low t).apply i⟩

theorem entry {f : K4 → Matrix m n E} (h : Twig s ℓ d f) (i : m) (j : n) :
    Twig s ℓ d (fun X => f X i j) :=
  ⟨h.uniform.entry i j, h.flo.entry i j, fun t => (h.low t).entry i j⟩

theorem pi {f : K4 → m → E} (h : ∀ i, Twig s ℓ d (fun X => f X i)) :
    Twig s ℓ d f :=
  ⟨.pi (fun i => (h i).uniform), .pi (fun i => (h i).flo),
    fun t => .pi (fun i => (h i).low t)⟩

theorem matrix {f : K4 → Matrix m n E} (h : ∀ i j, Twig s ℓ d (fun X => f X i j)) :
    Twig s ℓ d f :=
  ⟨.matrix (fun i j => (h i j).uniform), .matrix (fun i j => (h i j).flo),
    fun t => LowDegree.matrix_iff.mpr (fun i j => (h i j).low t)⟩

end

section
variable {E R : Type} [AddCommGroup E] [Module K E] [Arcs E] [Reps E R] [Module KC E]
variable {f g : K4 → E}

theorem zero : Twig s ℓ d (0 : K4 → E) :=
  ⟨.const _, .zero, fun _ => .const _⟩

theorem const (c : E) : Twig s 0 d (fun _ => c) :=
  ⟨.const _, Still.flo (fun _ _ _ _ _ => rfl), fun _ => .const _⟩

theorem sect (h : Twig s ℓ d f) (X : K4) :
    f X = f (section4 (X 2) (X 3)) := by
  simpa only [ph, mute, Label.b, Label.q, zero_mul, mul_zero, add_zero, KC.phase_zero,
    one_smul] using h.flo.from_section X

theorem proj (h : Twig s ℓ d f) {X Y : K4} (hx : X 2 = Y 2) (ht : X 3 = Y 3) :
    f X = f Y := by
  rw [h.sect X, h.sect Y, hx, ht]

variable [Prices E] [Cart E]
variable [AddCommGroup R] [Module ℝ R] [RepsCart E R]

theorem add (hf : Twig s ℓ d f) (hg : Twig s ℓ d g) :
    Twig s ℓ d (fun X => f X + g X) :=
  ⟨hf.uniform.add' hg.uniform, hf.flo.add hg.flo, fun t => (hf.low t).add (hg.low t)⟩

theorem neg (hf : Twig s ℓ d f) : Twig s ℓ d (fun X => -f X) :=
  ⟨hf.uniform.neg', hf.flo.neg, fun t => (hf.low t).neg⟩

theorem sub (hf : Twig s ℓ d f) (hg : Twig s ℓ d g) :
    Twig s ℓ d (fun X => f X - g X) :=
  ⟨hf.uniform.sub' hg.uniform, hf.flo.sub hg.flo, fun t => (hf.low t).sub (hg.low t)⟩

theorem sum {ι : Type*} {a : Finset ι} {f : K4 → ι → E}
    (hf : ∀ i ∈ a, Twig s ℓ d (fun X => f X i)) :
    Twig s ℓ d (fun X => ∑ i ∈ a, f X i) := by
  refine cong (
    Finset.sum_induction (fun i X => f X i) (Twig s ℓ d) (fun _ _ => add) zero hf)
    (fun X => by rw [Finset.sum_apply])

theorem scale {A : Type*} [Monoid A] [DistribMulAction A E]
    [SMulCommClass KC A E] [SMulCommClass A K E]
    (hf : Twig s ℓ d f) (a : A) :
    Twig s ℓ d (fun X => a • f X) :=
  ⟨hf.uniform.linear' ⟨⟨(a • ·), smul_add a⟩, smul_comm a⟩,
    hf.flo.const_smul a, fun t => (hf.low t).const_smul a⟩

end

variable {f g : K4 → KC}

theorem mul (hf : Twig s ℓ d f) (hg : Twig s 0 e g) :
    Twig s ℓ (d+e) (fun X => f X * g X) := by
  have hz : mute ℓ + mute 0 = mute ℓ := add_zero _
  exact ⟨hf.uniform.mul' hg.uniform, hz ▸ hf.flo.mul hg.flo, fun t => (hf.low t).mul (hg.low t)⟩

theorem mul_left (hf : Twig s ℓ d f) (hg : Twig s 0 e g) :
    Twig s ℓ (d+e) (fun X => g X * f X) :=
  (hf.mul hg).cong fun _ => mul_comm ..

theorem pow (hf : Twig s 0 d f) (n : ℕ) :
    Twig s 0 (d*n) (fun X => f X ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ n ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact ih.mul hf

theorem axial : Twig s 0 1 (fun X => KC.ofK (X 2)) := by
  refine ⟨?_, Still.flo (fun X y u k _ => ?_), fun t => ?_⟩
  · exact .ofK (.apply .id 2)
  · simp [shift4]
  · exact LowDegree.X.map' KC.ofK KC.ofK_add (fun x a => by rw [KC.smul_def, smul_eq_mul, KC.ofK_mul])

theorem dialAngle {u : K → KC} (hu : UniformZ (leafRate s) u)
    (ht : ∀ t k, IntK k → u (t + 2*K.pi*k) = ph (mute ℓ) 0 0 k * u t) :
    Twig s ℓ 0 (fun X => u (X 3)) := by
  refine ⟨hu.comp (.apply .id 3) (fun X Y h => ?_), fun X y v k hk => ?_,
    fun t => .const (u t)⟩
  · obtain ⟨q,hq,h⟩ := h
    exact ⟨q, hq, h 3⟩
  · simp only [Pi.add_apply, shift4, Plane.getFour, ht _ k hk, smul_eq_mul, ph, mute, Label.b,
      Label.q, zero_mul]

theorem loop {u : K → K} (hu : UniformZ (leafRate s) u) (hp : Plane.Wraps u) :
    Twig s 0 0 (fun X => KC.ofK (u (X 3))) :=
  dialAngle hu.ofK fun t k hk => by rw [mul_comm _ k, hp t k hk,
    show mute 0 = 0 from rfl, ph_zero, one_mul]

omit [Request] [Design] [Forecast] in
theorem angleUniform {w : ℝ} (hu : UniformZ w f) (x : K) :
    UniformZ w (fun t => f (section4 x t)) := by
  refine hu.comp (.pi ?_) ?_
  · apply Plane.byFour
    · exact .const 0
    · exact .const 0
    · exact .const x
    · exact .id
  · rintro t y ⟨q,hq,h⟩
    refine ⟨q,hq,Plane.byFour ?_ ?_ ?_ h⟩ <;>
      simp only [Pi.sub_apply, section4, Plane.getFour, sub_self] <;> exact Price.zero

theorem twist (h : Twig s ℓ d f) (x t k : K) (hk : IntK k) :
    f (section4 x (t + 2*K.pi*k)) = ph (mute ℓ) 0 0 k * f (section4 x t) := by
  refine Eq.trans (congrArg f ?_) (h.flo (section4 x t) 0 0 k hk)
  ext i
  revert i
  apply Plane.byFour <;> simp only [section4, Pi.add_apply, shift4, Plane.getFour, add_zero]

theorem freeze (h : Twig s ℓ d f) (x : K) :
    Twig s ℓ 0 (fun X => f (section4 x (X 3))) :=
  dialAngle (angleUniform h.uniform x) (h.twist x)

def coeff (d : ℕ) (f : K4 → KC) (i : ℕ) (t : K) : KC :=
  LowDegree.cut d i (fun x => f (section4 x t))

theorem coefficient (h : Twig s ℓ d f) (i : ℕ) :
    Twig s ℓ 0 (fun X => coeff d f i (X 3)) :=
  by
    simp only [coeff, LowDegree.cut_apply]
    exact sum fun _ _ => (h.freeze _).scale _

theorem expand (h : Twig s ℓ d f) (x t : K) :
    f (section4 x t) =
      ∑ i ∈ Finset.range (d+1), coeff d f i t * (x : KC)^i := by
  simpa only [coeff, KC.smul_def, KC.ofK_pow, mul_comm ((x : KC)^_)] using (h.low t).expand x

theorem switch (h : Twig s ℓ d f) {y : K4 → K}
    (hy : Twig s 0 1 (fun X => KC.ofK (y X))) :
    Twig s ℓ d (fun X => f (section4 (y X) (X 3))) := by
  simp only [h.expand]
  exact sum fun i hi => ((h.coefficient i).mul (hy.pow _)).mono
    (by simpa only [zero_add, one_mul] using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-! ### Differentiation -/

variable [ArcTheory] [TransferTheory] [FilterTheory]

open LowDegree

/-- For low degree, we differentiate an interpolation formula for
translations by a variable spatial shift. -/
theorem D (h : Twig s ℓ d f) (i : Fin 4) : Twig s ℓ d (Cal.D i f) := by
  refine ⟨h.uniform.difZ_dir _, h.flo.D h.reg.holAt i, fun t => ?_⟩
  suffices ∀ x, Cal.D i f (section4 x t) =
      ∑ j, lid (mesh d) j x • Cal.D i f (section4 (mesh d j) t) by
    rw [funext this]
    exact LowDegree.sum fun _ _ => (lid_low mesh_inj _).smul_const _
  intro x
  have E : (fun Z => f (Z + section4 x t)) =
      fun Z => ∑ j, lid (mesh d) j x • f (Z + section4 (mesh d j) t) := by
    funext Z
    apply LowDegree.interpolate (f := fun y => f (Z + section4 y t)) _ mesh_inj
    apply (((h.low (Z 3 + t)).comp ((LowDegree.const (Z 2)).add LowDegree.X)).mono (Nat.mul_one _).le).congr
    exact fun _ => h.proj rfl rfl
  have n Y : HolAt (fun Z => f (Z + Y)) 0 :=
    (h.reg.holAt _).comp (HolAt.id.add (.const _))
  have d Y : Cal.D i f Y = difZ (fun Z => f (Z + Y)) 0 (Pi.single i 1) := by
    rw [D_zoom, (h.reg.holAt _).difZ_comp (HolAt.id.add (.const _)),
      HolAt.id.difZ_add (.const _), difZ_id, difZ_const, zero_add, add_zero]
  rw [d, E, HolAt.difZ_sum]
  swap
  · exact fun _ _ => (.smul (.const _) (n _))
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [(n _).difZ_const_smul, ← d]

end Twig

theorem leafRate_pos (s : Stage) : 0 < leafRate s := by
  eprice [s.weight_pos]

theorem plane_rate (s : Stage) : s.fy s.geom ≤ leafRate s := by
  eprice [s.weight_pos]

omit [Request] [Design] [Forecast] in
theorem unit_disc {x y : K4} {w : ℝ} (hw : 0 ≤ w)
    (hx : Price 0 (x 2)) (hy : y ∈ disc w x) : Price 0 (y 2) := by
  change High w (y-x) at hy
  have h : Price 0 (y 2 - x 2) := (hy.price.mono hw) 2
  simpa only [sub_add_cancel] using h.add hx

variable {p q : ℝ} {ℓ : K} {d : ℕ}

namespace Balm

section
omit [Request] [Design] [Forecast]
variable {E : Type} [Prices E]

theorem apply {m : Type} {f : K4 → m → E} (h : Balm p f) (i : m) :
    Balm p (fun X => f X i) := fun X hx => h X hx i

theorem entry {m n : Type} {f : K4 → Matrix m n E} (h : Balm p f) (i : m) (j : n) :
    Balm p (fun X => f X i j) := fun X hx => h X hx i j

variable [AddCommGroup E] [PriceGroup E] {f g : K4 → E}

theorem zero : Balm p (0 : K4 → E) := fun _ _ => .zero

theorem add (hf : Balm p f) (hg : Balm p g) : Balm p (f+g) :=
  fun X hx => (hf X hx).add (hg X hx)

theorem sub (hf : Balm p f) (hg : Balm p g) : Balm p (f-g) :=
  fun X hx => (hf X hx).sub (hg X hx)

omit [AddCommGroup E] [PriceGroup E] in
theorem mono (hf : Balm p f) (hp : q ≤ p) : Balm q f :=
  fun X hx => (hf X hx).mono hp

variable [Module K E] [PriceSMul K E]

omit [PriceGroup E] in
theorem scale (hf : Balm p f) {a : K} (ha : Price q a) :
    Balm (q+p) (a • f) := fun X hx => ha.smul (hf X hx)

end

theorem D [ArcTheory] {f : K4 → KC} (h : Balm p f)
    (hf : Twig s ℓ d f) (i : Fin 4) :
    Balm (p - leafRate s) (Cal.D i f) := by
  have hi : Price 0 (Pi.single i 1 : K4) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  intro x hx
  simpa only [add_zero, D_zoom] using (hf.uniform.hol x).price_difZ_disc
    (fun y hy => h y (unit_disc (leafRate_pos s).le hx hy)) mem_disc_self hi

end Balm

/-! ### Chords -/

section
omit [Request] [Design] [Forecast]

variable [IntegrationTheory] {a b : K}

private theorem chordK {f f' : K → K}
    (hl : LiftsOn f (Set.uIcc a b)) (hd : ∀ t ∈ Set.uIcc a b, HasDifZ f t 1 (f' t))
    (hp : ∀ t ∈ Set.uIcc a b, Price p (f' t)) (hq : Price q (b-a)) :
    Price (p+q) (f b - f a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Set.uIcc_of_le h.le] at hl hd hp
    obtain ⟨t,ht,e⟩ := mean_valueZ h hl (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    rw [e]
    exact (hp t (Set.Ioo_subset_Icc_self ht)).mul hq
  · rw [sub_self]
    exact .zero
  · rw [Set.uIcc_of_ge h.le] at hl hd hp
    obtain ⟨t,ht,e⟩ := mean_valueZ h hl (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    rw [← neg_sub, e, ← mul_neg, neg_sub]
    exact (hp t (Set.Ioo_subset_Icc_self ht)).mul hq

theorem chord {f f' : K → KC}
    (hl : LiftsOn f (Set.uIcc a b)) (hd : ∀ t ∈ Set.uIcc a b, HasDifZ f t 1 (f' t))
    (hp : ∀ t ∈ Set.uIcc a b, Price p (f' t)) (hq : Price 0 (b-a)) :
    Price p (f b - f a) := by
  rw [← add_zero p]
  constructor
  · rw [KC.sub_re]
    exact chordK hl.re (fun t ht => (hd t ht).linear KC.reₗ) (fun t ht => (hp t ht).re) hq
  · rw [KC.sub_im]
    exact chordK hl.im (fun t ht => (hd t ht).linear KC.imₗ) (fun t ht => (hp t ht).im) hq

end

namespace Twig
variable {f : K4 → KC}

theorem liftsX (h : Twig s ℓ d f) (t : K) (S : Set K) :
    LiftsOn (fun x => f (section4 x t)) S := by
  refine h.uniform.lifts.comp (.pi ?_) (fun _ _ => trivial)
  apply Plane.byFour
  · exact .const 0
  · exact .const 0
  · exact .id
  · exact .const t

theorem liftsT (h : Twig s ℓ d f) (x : K) (S : Set K) :
    LiftsOn (fun t => f (section4 x t)) S :=
  (angleUniform h.uniform x).lifts.mono (Set.subset_univ S)

variable [ArcTheory]

theorem dX (h : Twig s ℓ d f) (x t : K) :
    HasDifZ (fun y => f (section4 y t)) x 1 (Cal.D 2 f (section4 x t)) := by
  have E (r : K) :
      section4 x t + r • Pi.single 2 1 = section4 (x + r • 1) t := by
    funext i; revert i; apply Plane.byFour <;> simp [section4]
  simpa only [HasDifZ, E, D_zoom] using (h.reg.holAt (section4 x t)).hasDifZ (Pi.single 2 1)

theorem dT (h : Twig s ℓ d f) (x t : K) :
    HasDifZ (fun y => f (section4 x y)) t 1 (Cal.D 3 f (section4 x t)) := by
  have E (r : K) :
      section4 x t + r • Pi.single 3 1 = section4 x (t + r • 1) := by
    funext i; revert i; apply Plane.byFour <;> simp [section4]
  simpa only [HasDifZ, E, D_zoom] using (h.reg.holAt (section4 x t)).hasDifZ (Pi.single 3 1)

variable [IntegrationTheory]

theorem balmX (h : Twig s ℓ d f) (edge : ∀ t, Price p (f (section4 0 t)))
    (body : Balm p (Cal.D 2 f)) : Balm p f := by
  intro X hx
  rw [h.sect X, ← sub_add_cancel (f _) (f (section4 0 (X 3)))]
  refine Price.add ?_ (edge _)
  refine chord (h.liftsX _ _) (fun _ _ => h.dX _ _) (fun t ht => body _ ?_) (by simpa)
  change Price 0 t
  apply hx.of_abs_le
  rcases Set.mem_uIcc.mp ht with ⟨a,b⟩ | ⟨a,b⟩
  · rw [abs_of_nonneg a]
    exact b.trans (le_abs_self _)
  · rw [abs_of_nonpos b]
    exact (neg_le_neg a).trans (neg_le_abs _)

theorem eq_zero (h : Twig s ℓ d f) (edge : ∀ t, f (section4 0 t) = 0)
    (body : Cal.D 2 f = 0) : f = 0 := by
  funext X
  rw [Pi.zero_apply, h.sect X, ← edge (X 3)]
  apply eq_of_hasDifZ_zero (h.liftsX ..)
  intro x _
  simpa only [body, Pi.zero_apply] using h.dX x _

end Twig

/-- Solve along the normal coordinate with trace given by the
restriction of another twig `b`. -/
theorem Twig.antidifferentiate [ArcTheory] [TransferTheory] [FilterTheory]
    {f b : K4 → KC} (h : Twig s ℓ d f) {e : ℕ} (hb : Twig s ℓ e b) :
    ∃ u, Twig s ℓ (d+1) u ∧ Cal.D 2 u = f ∧
      ∀ t, u (section4 0 t) = b (section4 0 t) := by
  let c (i : ℕ) (t : K) := ((i+1 : ℕ) : KC)⁻¹ * Twig.coeff d f i t
  let u (X : K4) := b (section4 0 (X 3)) +
    ∑ i ∈ Finset.range (d+1), c i (X 3) * (X 2 : KC) ^ (i+1)
  have g : Twig s ℓ (d+1) u := by
    refine Twig.add ((hb.freeze _).mono (Nat.zero_le _)) (Twig.sum fun i hi => ?_)
    exact (((h.coefficient i).scale (((i+1 : ℕ) : KC)⁻¹)).mul (Twig.axial.pow (i+1))).mono (by
      simp only [zero_add, one_mul]; exact Finset.mem_range.mp hi)
  refine ⟨u, g, ?_, fun t => ?_⟩
  · funext X
    rw [(g.D 2).sect X, h.sect X]
    generalize X 2 = x
    generalize X 3 = t
    rw [← (g.dX x t).difZ, h.expand]
    apply HasDifZ.difZ
    change HasDifZ (fun y : K => b (section4 0 t) +
      ∑ i ∈ Finset.range (d+1), c i t * (y : KC) ^ (i+1)) x 1 _
    rw [← zero_add (∑ _ ∈ _, _)]
    refine (HasDifZ.const _).add (HasDifZ.sum fun i _ => ?_)
    have hn : ((i+1 : ℕ) : KC) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have d : HasDifZ KC.ofK x 1 (KC.ofK 1) := HasDifZ.id.linear (Algebra.linearMap K KC)
    simpa only [KC.ofK_one, Nat.add_sub_cancel, mul_one, c, zero_mul, zero_add,
      ← mul_assoc, mul_right_comm (((i+1 : ℕ) : KC)⁻¹) _ (((i+1 : ℕ) : KC)),
      inv_mul_cancel₀ hn, one_mul] using (HasDifZ.const (c i t)).mul (d.pow (i+1))
  · simp [u, section4]

/-! ## Background polynomial fields -/

/-- Scalar twig of the untwisted background. -/
structure Stem (s : Stage) (d : ℕ) (f : K4 → KC) : Prop where
  twig : Twig s 0 d f
  balm : Balm 0 f

namespace Stem

variable {f g : K4 → KC} {e : ℕ}

theorem mono (h : Stem s d f) (he : d ≤ e) : Stem s e f :=
  ⟨h.twig.mono he, h.balm⟩

theorem add (hf : Stem s d f) (hg : Stem s d g) :
    Stem s d (fun X => f X + g X) :=
  ⟨hf.twig.add hg.twig, hf.balm.add hg.balm⟩

theorem neg (h : Stem s d f) : Stem s d (fun X => -f X) :=
  ⟨h.twig.neg, fun X hx => (h.balm X hx).neg⟩

theorem mul (hf : Stem s d f) (hg : Stem s e g) :
    Stem s (d+e) (fun X => f X * g X) :=
  ⟨hf.twig.mul hg.twig, fun X hx =>
    ((hf.balm X hx).mul (hg.balm X hx)).mono (zero_add _).ge⟩

theorem pow (h : Stem s d f) (n : ℕ) : Stem s (d*n) (fun X => f X ^ n) :=
  ⟨h.twig.pow n, fun X hx => ((h.balm X hx).pow n).mono (mul_zero _).ge⟩

theorem x : Stem s 1 (fun X => KC.ofK (X 2)) :=
  ⟨Twig.axial, fun _ hx => hx.ofK⟩

theorem const {c : KC} (hc : Price 0 c) : Stem s d (fun _ => c) :=
  ⟨.const c, fun _ _ => hc⟩

theorem circle {u : K → K} (hu : UniformZ (s.fy s.geom) u) (hp : Plane.Wraps u)
    (hb : ∀ t, Limited (u t)) :
    Stem s 0 (fun X => KC.ofK (u (X 3))) :=
  ⟨Twig.loop (hu.mono' (plane_rate s)) hp, fun _ _ => (hb _).price.ofK⟩

theorem reg {u : K → K} (h : Plane.Reg u (s.fy s.geom)) (b : Plane.LimitedSix u) :
    Stem s 0 (fun X => KC.ofK (u (X 3))) :=
  circle h.uniform h.wraps b.value

theorem reg_inv [ArcTheory] {u : K → K} (h : Plane.Reg u (s.fy s.geom))
    (b : ∀ t, Plane.Appreciable (u t)) :
    Stem s 0 (fun X => (KC.ofK (u (X 3)))⁻¹) := by
  simp only [← KC.ofK_inv]
  exact circle (h.uniform.inv <| fun t => (b t).exactPrice)
    (fun t i hi => congrArg Inv.inv (h.periodic t i hi)) (fun t => (b t).inv.limited)

end Stem

theorem gc_apply (s : Stage) (X : K4) (i j : Fin 4) :
    s.rest.gc X i j = KC.ofK (s.metric X i j) := rfl

namespace Workshop

variable [PlaneTheory]

theorem gc (h : Workshop s) (i j : Fin 4) :
    Stem s 2 (fun X => s.rest.gc X i j) := by
  have A := Stem.reg h.pv.A_reg h.pv.bounds.A
  have B := Stem.reg h.pv.B_reg h.pv.bounds.B
  have C := Stem.reg h.pv.C_reg h.pv.bounds.C
  revert i j
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [gc_apply, Plane.metric, Matrix.of_apply, Plane.getFour, KC.ofK_mul,
      KC.ofK_zero, KC.ofK_one, KC.ofK_pow]
  all_goals first | exact .const .zero | exact .const .one | skip
  · exact (A.pow 2).mono (by decide)
  · exact (B.mul .x).mono (by decide)
  · exact (B.mul .x).mono (by decide)
  · exact C.mul (Stem.x.pow 2)

theorem twig_gc (h : Workshop s) : Twig s 0 2 s.rest.gc :=
  .matrix fun i j => (h.gc i j).twig

theorem balm_gc (h : Workshop s) : Balm 0 s.rest.gc :=
  fun X hx i j => (h.gc i j).balm X hx

theorem inv_apply (h : Workshop s) (X : K4) (i j : Fin 4) :
    (s.rest.gc X)⁻¹ i j = KC.ofK (s.cometric X i j) := by
  have : (s.rest.gc X)⁻¹ = ((s.rest.g X)⁻¹).map (algebraMap K KC) := by
    apply Matrix.inv_eq_right_inv
    rw [Rest.gc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (h.valid.neg X).ne.isUnit]
    simp
  rw [this, ← h.pv.geometry.metric_inv]
  rfl

theorem inv_gc [ArcTheory] (h : Workshop s) (i j : Fin 4) :
    Stem s 2 (fun X => (s.rest.gc X)⁻¹ i j) := by
  have A := Stem.reg_inv h.pv.A_reg h.pv.bounds.A_unit
  have F := Stem.reg h.pv.calculus.f h.pv.bounds.f
  have N := Stem.reg h.pv.calculus.k h.pv.bounds.k
  revert i j
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [h.inv_apply, Plane.cometric, Matrix.of_apply, Plane.getFour, one_div,
      KC.ofK_mul, KC.ofK_zero, KC.ofK_neg, KC.ofK_one, KC.ofK_pow, KC.ofK_inv, ← inv_pow]
  all_goals first | exact .const .zero | exact .const .one | skip
  · exact (A.pow 2).mono (by decide)
  · exact (F.neg.mul .x).mono (by decide)
  · exact (F.neg.mul .x).mono (by decide)
  · exact N.mul (Stem.x.pow 2)

end Workshop

/-! ## Lie variations in the Gaussian gauge -/

/-- The Lie term in `outline`. -/
def pullWind (s : Stage) (Z : Wind) : MF := lieCov Z s.rest.gc

theorem pullWind_apply (s : Stage) (Z : Wind) (X : K4) (i j : Fin 4) :
    pullWind s Z X i j = ∑ a, (
      Z X a * D a (fun Y => s.rest.gc Y i j) X +
      D i (fun Y => Z Y a) X * s.rest.gc X a j +
      D j (fun Y => Z Y a) X * s.rest.gc X i a) := rfl

variable {Z W : Wind}

section
variable [Cal.ZoomTheory]

theorem pullWind_add (s : Stage) (hz : Reg Z) (hw : Reg W) :
    pullWind s (Z+W) = pullWind s Z + pullWind s W := by
  funext X
  ext i j : 1
  simp only [Pi.add_apply, Matrix.add_apply, pullWind_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D_add (hz.niceV X a) (hw.niceV X a), D_add (hz.niceV X a) (hw.niceV X a)]
  ring

theorem pullWind_scale (s : Stage) (hz : Reg Z) (c : K) :
    pullWind s (c • Z) = c • pullWind s Z := by
  funext X
  ext i j : 1
  simp only [Pi.smul_apply, Matrix.smul_apply, pullWind_apply, Finset.smul_sum, KC.smul_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D_const_mul _ (hz.niceV X a), D_const_mul _ (hz.niceV X a)]
  ring

theorem pullWind_sub (s : Stage) (hz : Reg Z) (hw : Reg W) :
    pullWind s (Z-W) = pullWind s Z - pullWind s W := by
  rw [eq_sub_iff_add_eq, ← pullWind_add s (hz.sub hw) hw, sub_add_cancel]

/-- Lie variation on the axial row. -/
theorem pullWind_axial (h : Workshop s) (Z : Wind) (X : K4) (i : Fin 4) :
    pullWind s Z X 2 i =
      ((s.rest.gc X) *ᵥ fun a => D 2 (fun Y => Z Y a) X) i +
      D i (fun Y => Z Y 2) X := by
  have e (X j) : s.rest.gc X 2 j = if j = 2 then 1 else 0 := by
    revert j; apply Plane.byFour <;> simp [gc_apply, Plane.metric]
  simp only [pullWind_apply, e, D_const, mul_zero, zero_add, mul_ite, mul_one,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(h.laws.sym_gc X).apply i a, mul_comm]

end

namespace Workshop

theorem gcVec (s : Stage) (X : K4) (v : Fin 4 → KC) :
    (s.rest.gc X *ᵥ v) 2 = v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, gc_apply, Plane.metric]

theorem inv_cancel (h : Workshop s) (X : K4) (v : Fin 4 → KC) :
    s.rest.gc X *ᵥ ((s.rest.gc X)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (h.laws.metricAt_c X).det_ne.isUnit,
    Matrix.one_mulVec]

theorem cancel_inv (h : Workshop s) (X : K4) (v : Fin 4 → KC) :
    (s.rest.gc X)⁻¹ *ᵥ (s.rest.gc X *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (h.laws.metricAt_c X).det_ne.isUnit,
    Matrix.one_mulVec]

variable [Cal.ZoomTheory]

theorem pull_xx (h : Workshop s) (Z : Wind) (X : K4) :
    D 2 (fun Y => Z Y 2) X = pullWind s Z X 2 2 / 2 := by
  rw [pullWind_axial h, gcVec, add_self_div_two]

theorem pull_x (h : Workshop s) (Z : Wind) (X : K4) :
    (fun a => D 2 (fun Y => Z Y a) X) =
      (s.rest.gc X)⁻¹ *ᵥ fun i => pullWind s Z X 2 i - D i (fun Y => Z Y 2) X := by
  simp only [pullWind_axial h, add_sub_cancel_right]
  exact (h.cancel_inv ..).symm

variable [ArcTheory] [PlaneTheory]

omit [Cal.ZoomTheory] in
theorem wind_rate (h : Workshop s) (hz : Twig s ℓ d Z) (hb : Balm p Z) :
    Balm (p - leafRate s) (pullWind s Z) := by
  intro X hx i j
  rw [pullWind_apply]
  refine Price.sum fun a _ => Price.add (Price.add ?_ ?_) ?_
  · exact ((hb X hx a).mul ((h.gc i j).balm.D (h.gc i j).twig a X hx)).mono (by
      rw [← add_sub_assoc, add_zero])
  · exact (((hb.apply a).D (hz.apply a) i X hx).mul (h.gc a j |>.balm X hx)).mono (add_zero _).ge
  · exact (((hb.apply a).D (hz.apply a) j X hx).mul (h.gc i a |>.balm X hx)).mono (add_zero _).ge

omit [Cal.ZoomTheory] in
theorem twig_pull [TransferTheory] [FilterTheory] (h : Workshop s) (hz : Twig s ℓ d Z) :
    Twig s ℓ (d+2) (pullWind s Z) := by
  apply Twig.matrix
  intro i j
  simp only [pullWind_apply]
  exact Twig.sum fun a _ =>
    (((hz.apply a).mul ((h.gc i j).twig.D a)).add
      (((hz.apply a).D i).mul (h.gc a j).twig)).add
      (((hz.apply a).D j).mul (h.gc i a).twig)

variable [IntegrationTheory]

/-- Inverse estimate using only axial row and traces. -/
theorem wind_bound (h : Workshop s) (hz : Twig s ℓ d Z)
    (he : ∀ t, Price p (Z (section4 0 t)))
    (hf : ∀ X, Price 0 (X 2) → ∀ i, Price p (pullWind s Z X 2 i)) :
    Balm (p - leafRate s) Z := by
  have hp : p - leafRate s ≤ p := sub_le_self _ (leafRate_pos s).le
  have h2 : Balm p (fun Y => Z Y 2) := by
    refine (hz.apply 2).balmX (fun t => he t 2) (fun X hx => ?_)
    rw [h.pull_xx]
    zprice [hf X hx 2]
  suffices ∀ i, Balm (p - leafRate s) (fun Y => Z Y i) from fun X hx i => this i X hx
  intro i
  refine (hz.apply i).balmX (fun t => (he t i).mono hp) (fun X hx => ?_)
  rw [congrFun (h.pull_x Z X) i]
  simp only [Matrix.mulVec, dotProduct]
  exact Price.sum fun j _ => (((h.inv_gc i j).balm X hx).mul
    (((hf X hx j).mono hp).sub (h2.D (hz.apply 2) j X hx))).mono (zero_add _).ge

variable [TransferTheory] [FilterTheory]

/-- Restore the axial row while matching a prescribed vector field on the trace. -/
theorem restore (h : Workshop s) {E : MF} (he : Twig s ℓ d E) {e : ℕ} (hw : Twig s ℓ e W) :
    ∃ Z : Wind, Twig s ℓ (d+4) Z ∧
      (∀ X i, pullWind s Z X 2 i = E X 2 i) ∧
      ∀ t, Z (section4 0 t) = W (section4 0 t) := by
  obtain ⟨x, tx, dx, ex⟩ := ((he.entry 2 2).scale ((2:KC)⁻¹)).antidifferentiate (hw.apply 2)
  let F (X : K4) := fun i => E X 2 i - D i x X
  have G (i) : Twig s ℓ (d+3) (fun X => ((s.rest.gc X)⁻¹ *ᵥ F X) i) := by
    simp only [Matrix.mulVec, dotProduct, F]
    exact Twig.sum fun j _ =>
      (((he.entry 2 j).mono (Nat.le_succ _)).sub (tx.D j)).mul_left (h.inv_gc i j).twig
  choose Z tZ dZ eZ using fun i => (G i).antidifferentiate (hw.apply i)
  have deq (X) : s.rest.gc X *ᵥ (fun i => D 2 (Z i) X) = F X := by
    simp only [dZ]
    exact h.inv_cancel ..
  have hx : Z 2 = x := by
    rw [← sub_eq_zero]
    apply ((tZ 2).sub (tx.mono (by omega))).eq_zero
    · intro t; rw [eZ, ex, sub_self]
    funext X
    have k := congrFun (deq X) 2
    rw [gcVec] at k
    rw [D_sub ((tZ 2).reg.nice X) (tx.reg.nice X), k]
    simp only [F, dx, smul_eq_mul, Pi.zero_apply]
    ring
  refine ⟨fun X i => Z i X, Twig.pi tZ, fun X i => ?_, fun t => funext (fun i => eZ i t)⟩
  rw [pullWind_axial h]
  rw [deq, hx]
  exact sub_add_cancel ..

end Workshop

/-! ## Reversal -/

omit [Request] [Design] [Forecast] in
theorem section_rev (x t : K) :
    rev (section4 x t) = section4 x (-t) := by
  simp [rev, section4]

theorem Twig.reverse {f : K4 → KC} (h : Twig s 0 d f) :
    Twig s 0 d (fun X => f (rev X)) := by
  refine ⟨h.uniform.comp (.linear' .id revLin) ?_,
    (show -(mute 0) = mute 0 from neg_zero) ▸ h.flo.pre_rev, fun t => ?_⟩
  · intro x y hy
    obtain ⟨q,hq,h⟩ := hy
    refine ⟨q,hq,?_⟩
    change Price q (revLin y - revLin x)
    rw [← map_sub]
    intro i
    change Price q (rev _ i)
    rw [rev_apply]
    exact ((price_revWeight i).mul (h i)).mono (zero_add _).ge
  · simpa only [section_rev] using h.low (-t)

theorem Twig.revWind (h : Twig s 0 d Z) :
    Twig s 0 d (windRev Z) :=
  .pi fun i => (h.apply i).reverse.scale _

variable {H T F L : MF}

theorem Twig.reverseF (h : Twig s 0 d F) :
    Twig s 0 d (revF F) :=
  .matrix fun i j => (h.entry i j).reverse.scale (revWeight i * revWeight j)

section
omit [Request] [Design] [Forecast]

theorem rev_revWind (Z : Wind) : windRev (windRev Z) = Z := by
  funext X i
  simp [windRev, rev_rev, smul_smul, revWeight_self]

theorem revWind_add (Z W : Wind) :
    windRev (Z+W) = windRev Z + windRev W := by
  funext X i
  exact smul_add ..

theorem revWind_scale (c : K) (Z : Wind) :
    windRev (c • Z) = c • windRev Z := by
  funext X i
  exact smul_comm ..

theorem half_price : Price 0 (2 : K)⁻¹ := by zprice []

theorem Balm.reverseWind (h : Balm p Z) : Balm p (windRev Z) :=
  fun X hx i => ((price_revWeight i).smul (h (rev X) hx i)).mono (zero_add _).ge

private theorem price_dark {X : K4} (h : Price p (F X)) (hr : Price p (F (rev X))) :
    Price p (dark F X) := by
  intro i j
  change Price p ((1/2 : KC) • (F X i j - (revWeight i * revWeight j) • F (rev X) i j))
  have hp : Price 0 (1/2 : KC) := by zprice []
  rw [← zero_add p]
  exact hp.smul ((h i j).sub ((((price_revWeight i).mul (price_revWeight j)).smul
    (hr i j)).mono (by rw [zero_add, zero_add])))

theorem dark_sub (F G : MF) : dark (F-G) = dark F - dark G := by
  unfold dark
  rw [revF_sub, sub_sub_sub_comm F, smul_sub]

theorem dark_wind (Z : Wind) :
    darkWind Z = (2 : K)⁻¹ • (Z - windRev Z) := by
  funext X i
  simp [darkWind, KC.smul_def, one_div]

end

theorem Twig.toDark (h : Twig s 0 d F) : Twig s 0 d (dark F) :=
  (h.sub h.reverseF).scale (1/2 : KC)

theorem tag_zero (s : Stage) : tag s 0 = 0 := by
  simp only [tag, Frame.lab, zero_mul, mul_zero, add_zero]
  rfl

namespace Workshop

variable [PlaneTheory]

theorem reversible (h : Workshop s) : s.rest.Reversible :=
  h.pv.geometry.reversible

theorem rev_gc (h : Workshop s) : revF s.rest.gc = s.rest.gc :=
  h.laws.rev_gc h.reversible

theorem rev_pull (h : Workshop s) (hz : Reg Z) :
    revF (pullWind s Z) = pullWind s (windRev Z) :=
  h.laws.lie_rev h.reversible hz

theorem jac_dark (h : Workshop s) (hr : Reg T) (hs : SymF T) (hj : s.rest.L T = 0) :
    s.rest.L (dark T) = 0 := by
  rw [dark, h.laws.L_smul (hr.sub hr.revF), h.laws.L_sub hr hr.revF,
    h.laws.L_rev h.reversible hr hs, hj, revF_zero, sub_self, smul_zero]

theorem bud_dark (h : Workshop s) (hL : Bud s 0 L) : Bud s 0 (dark L) :=
  ⟨hL.twig.toDark, (hL.gaussian.sub hL.gaussian.revF).const_smul _,
    h.jac_dark hL.twig.reg hL.gaussian.sym hL.jacobi,
    fun X hx => price_dark (hL.balm X hx) (hL.balm _ hx)⟩

theorem pose_dark [Cal.ZoomTheory] (h : Workshop s)
    {χ : KC} {a : K} (hp : Pose s 0 F Z χ a L) :
    Pose s 0 (dark F) (darkWind Z) 0 a (dark L) := by
  rw [dark_wind]
  refine ⟨(hp.twig.sub hp.twig.revWind).scale (2:K)⁻¹, ?_, .zero, fun _ => rfl,
    hp.size, h.bud_dark hp.bud, ?_⟩
  · simpa only [zero_add] using (hp.balm.sub hp.balm.reverseWind).scale half_price
  · change dark F = pullWind s _ + _ + _
    rw [pullWind_scale _ (hp.twig.reg.sub hp.twig.revWind.reg),
      pullWind_sub _ hp.twig.reg hp.twig.revWind.reg, ← h.rev_pull hp.twig.reg, hp.eqn,
      show outline s Z χ = pullWind s Z + χ • s.rest.gc from rfl]
    simp only [dark, revF_add, revF_smul, h.rev_gc, zero_smul, add_zero]
    rw [add_sub_add_comm, add_sub_add_right_eq_sub, ← smul_sub, smul_add,
      smul_comm (1/2:KC) a]
    congr 1
    funext X
    ext i j : 1
    simp only [Pi.smul_apply, Matrix.smul_apply, KC.smul_def, KC.ofK_inv, smul_eq_mul,
      KC.ofK_ofNat, one_div]

/-- For DC we use both the proxy and its odd part. -/
theorem lawn_dark (h : Workshop s) (hL : Lawn s 0 H T) :
    Lawn s 0 (dark H) (dark T) := by
  have ht := hL.twig
  rw [tag_zero] at ht
  refine ⟨⟨(hL.reg.sub hL.reg.revF).const_smul _, (hL.sym.sub hL.sym.revF).const_smul _,
    ?_, ?_⟩, ?_, (hL.gaussian.sub hL.gaussian.revF).const_smul _,
    h.jac_dark ht.reg hL.gaussian.sym hL.jacobi,
    fun X hx => price_dark (hL.balm X hx) (hL.balm _ hx), ?_⟩
  · exact (hL.flo.sub ((show -(tag s 0) = tag s 0 from by rw [tag_zero, neg_zero]) ▸
      hL.flo.revF)).const_smul _
  · intro t a ha hx
    have hm := hL.hol t ha hx
    have hr := hL.hol (-t) (ha.fst.pair ha.snd.neg) (fun r hd => ⟨(hx hd).1, by
      have hh : High (leafRate s) ((a r).2 - t) := (hx hd).2
      change High _ (_ - _)
      simpa only [neg_sub_neg, neg_sub] using hh.neg⟩)
    intro i j
    simp only [dark, onSlice, Pi.smul_apply, Matrix.smul_apply, Pi.sub_apply,
      Matrix.sub_apply, revF_apply, section_rev, smul_eq_mul]
    exact .mul (.const _) (.sub (hm i j) (.smul (.const _) (hr i j)))
  · rw [tag_zero]
    exact ht.toDark
  · intro x hx t
    change Price _ ((dark H - dark T) _)
    rw [← dark_sub]
    refine price_dark (hL.match_on x hx t) ?_
    rw [section_rev]
    exact hL.match_on _ hx _

end Workshop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
