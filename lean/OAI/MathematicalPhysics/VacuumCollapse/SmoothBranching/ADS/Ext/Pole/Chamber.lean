module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The two phase chambers

For the complementary pole estimate.

* Geometry and holomorphic calculus in the boosted chambers.
* Background bracket estimate on **both** chambers, including compensation
  of the transverse derivatives of the Hamiltonian in a very thin momentum slit.
* Exact resolvent for a charged transported scalar, by price contraction.
* The charged bracket estimate, isolating one derivative of an inverse
  divisor in the leading response. Control of the resulting double pole:
  to leading order it has denominator given by affine incidence on the
  scaled-velocity screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set ZoomCalc
open scoped Matrix

theorem screen_ne_zero (i) : screen i ≠ 0 := by fin_cases i <;> decide
theorem screen_ne_three (i) : screen i ≠ 3 := by fin_cases i <;> decide

@[elab_as_elim]
theorem axes {P : Fin 4 → Prop} (long : P 0) (middle : ∀ i, P (screen i)) (last : P 3)
    (i) : P i := by
  fin_cases i
  exacts [long, middle 0, middle 1, last]

theorem sum_axes {R : Type} [AddCommMonoid R] (f : Fin 4 → R) :
    ∑ i, f i = f 0 + (∑ i, f (screen i)) + f 3 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two, add_assoc (f 0) (f 1) (f 2)]
  rfl

variable [Zoom]

theorem vu_apply (u : Vec) (i) : vu u i = KC.ofK (u i) := rfl

namespace Slit

variable {d : Slit} {u v x : Vec}

theorem Good.fees (g : d.Good) :
    0 < d.w ∧ 10^10*d.w ≤ d.h ∧ 10^10*d.h ≤ d.N ∧
      10^10*d.h ≤ d.Q ∧ d.Q ≤ d.A ∧ -d.w ≤ d.r ∧ d.r ≤ d.w :=
  ⟨g.positive, g.fee, g.freq, g.scale, g.boost, g.lower, g.upper⟩

def xWidth (d : Slit) : Fin 4 → ℝ := d.xFee (d.N/4)

def vWidth (d : Slit) (i : Fin 4) : ℝ :=
  (if i = 3 then 0 else d.Q) + d.h/4

theorem room_eq (d : Slit) : d.room = box d.xWidth d.z := rfl

theorem parent_eq (d : Slit) : d.parent = box (d.xFee (d.N/5)) d.z := rfl

theorem thin_eq (d : Slit) (u) : d.thin u = box d.uFee u := rfl

theorem center (d : Slit) : d.z ∈ d.room := d.room_eq ▸ mem_box_self

theorem thin_self (d : Slit) (u) : u ∈ d.thin u := d.thin_eq u ▸ mem_box_self

theorem wide_room (d : Slit) : WideZ d.room := by rw [room_eq]; exact .box ..

theorem wide_thin (d : Slit) (u) : WideZ (d.thin u) := by rw [thin_eq]; exact .box ..

theorem Good.uFee (g : d.Good) : d.vWidth ≤ d.uFee := by
  intro i
  induction i using axes with
  | long | last => simp [Slit.uFee, vWidth]; price [g.fees]
  | middle i =>
    simp [Slit.uFee, vWidth, screen_ne_zero, screen_ne_three]; price [g.fees]

theorem Good.vWidth_le (g : d.Good) (i) : d.vWidth i ≤ d.Q + d.h/4 := by
  unfold vWidth; split <;> price [g.fees]

theorem Good.xWidth_le (g : d.Good) (i) : d.xWidth i ≤ d.N/4 := by
  unfold xWidth xFee; split <;> price [g.fees]

theorem parent_x (hx : x ∈ d.room) (i) :
    Price (d.xFee (d.N/5) i + d.N/20) (x i - d.z i) := by
  refine (hx i).price.mono ?_
  unfold xFee; split <;> price []

theorem Good.room (g : d.Good) : d.room ⊆ d.parent := by
  rw [room_eq, parent_eq]
  apply box_anti
  intro i
  unfold xWidth xFee; split <;> price [g.fees]

theorem Good.center (g : d.Good) : d.z ∈ d.parent := g.room d.center

theorem Good.col (g : d.Good) (hx : x ∈ d.parent) (i) :
    d.inv x i 0 = if i = 3 then -1 else 0 :=
  ((g.symm hx).apply 0 i).trans (g.row hx i)

/-! ## Velocities -/

theorem Good.long (g : d.Good) (hx : x ∈ d.parent) (u) :
    d.P x u 0 = rho u := by
  simp [P, Matrix.mulVec, dotProduct, g.row hx, rho]

theorem Thick.last (hu : d.Thick u) : Price d.r (u 3) := by
  have h := hu.radial
  rw [rho, vu_apply] at h
  zprice [h]

theorem Good.cov (g : d.Good) (hu : d.Thick u) : Price (-d.w) (vu u) := by
  intro i
  rw [vu_apply]
  induction i using axes with
  | long => zprice [g.fees, hu.long]
  | middle i => zprice [g.fees, hu.across i]
  | last => zprice [g.lower, hu.last]

theorem P_row (d : Slit) (x u i) : d.P x u i = ∑ j, d.inv x i j * vu u j := rfl

theorem P_sub (d : Slit) (x v u) : d.P x (v-u) = d.P x v - d.P x u := by
  have : vu (v-u) = vu v - vu u := by funext i; simp [vu_apply]
  unfold P
  rw [this, Matrix.mulVec_sub]

theorem Good.angle (g : d.Good) (h : ExactPrice d.r (rho u)) :
    High 0 (d.Z u) ↔ ∀ i, High (d.r+d.Q) (d.P d.z u (screen i)) := by
  rw [high_pi_iff]
  refine forall_congr' fun i => ?_
  unfold Z
  zprice [h, g.displacement]

/-- Uniform velocity bound including differences of covectors. -/
theorem Good.middle (g : d.Good) (hx : x ∈ d.parent) {r : ℝ}
    (h : ∀ i, Price r (u (screen i))) (k : Price (r-d.A) (u 3)) (i) :
    Price (r-d.w) (d.P x u (screen i)) := by
  rw [P_row]
  refine Price.sum ?_
  intro j _
  rw [vu_apply]
  induction j using axes with
  | long => rw [g.col hx, ite_eq_right (screen_ne_three _), zero_mul]; exact .zero
  | middle j =>
    exact (((g.price hx) (screen i) (screen j)).mul (h j).ofK).mono (by price [])
  | last => exact ((g.cross hx i).mul k.ofK).mono (by price [])

/-- Velocity stability grants full angular openness. -/
theorem Good.thick_box (g : d.Good) (hu : d.Thick u) : box d.vWidth u ⊆ d.thick := by
  intro v hv
  have h3 : High (d.h/4) (v 3 - u 3) := by simpa [vWidth] using hv 3
  have hm (i) : Price (d.Q + d.h/4) (v (screen i) - u (screen i)) := by
    simpa [vWidth, screen_ne_three] using (hv (screen i)).price
  have ek : ExactPrice d.r (rho v) := by
    have e : High (d.h/4) (rho v - rho u) := by
      rw [rho, rho, vu_apply, vu_apply, neg_sub_neg]
      simpa using h3.sub_symm.ofK
    zprice [hu.radial, e, g.fees]
  refine ⟨ek, (g.angle ek).mpr fun i => ?_, ?_, fun i => ?_⟩
  · have a := g.middle g.center (u := v-u) hm (h3.price.mono (by price [g.boost])) i
    rw [P_sub, Pi.sub_apply] at a
    have b := (g.angle hu.radial).mp hu.angle i
    zprice [a, b, g.fees]
  · have e : High (d.Q+d.h/4) (v 0 - u 0) := by simpa [vWidth] using hv 0
    zprice [hu.long, e, g.fees]
  · zprice [hu.across i, hm i, g.fees]

theorem Good.wide_thick (g : d.Good) : WideZ d.thick :=
  ⟨_, fun _ hu => (disc_subset_box g.vWidth_le).trans (g.thick_box hu)⟩

theorem Good.thin_spot (g : d.Good) (hu : d.Spot u) (hv : v ∈ d.thin u) : d.Spot v := by
  rw [thin_eq] at hv
  refine ⟨g.thick_box hu.toThick (box_anti g.uFee hv), fun i => ?_⟩
  have e := hv (screen i)
  simp [Slit.uFee, screen_ne_zero, screen_ne_three] at e
  zprice [hu.sharp i, e, g.fees]

variable {R : ℝ}

/-- Momentum regime shared by thick and thin chambers. -/
structure Scale (d : Slit) (R : ℝ) (u : Vec) : Prop extends Thick d u where
  range : d.Q ≤ R ∧ R ≤ d.A
  sharp (i : Fin 2) : Price (R-4*d.w) (u (screen i))

theorem Good.qScale (g : d.Good) (hu : d.Thick u) : d.Scale d.Q u :=
  ⟨hu, ⟨le_rfl, g.boost⟩, hu.across⟩

theorem Good.aScale (g : d.Good) (hu : d.Spot u) : d.Scale d.A u :=
  ⟨hu.toThick, ⟨g.boost, le_rfl⟩, hu.sharp⟩

theorem Good.side (g : d.Good) (hx : x ∈ d.parent) (hu : d.Scale R u) (i) :
    Price (R - 5*d.w) (d.P x u (screen i)) :=
  (g.middle hx hu.sharp (hu.last.mono (by price [g.fees, hu.range])) i).mono (by price [])

theorem Good.tip_residual (g : d.Good) (hx : x ∈ d.parent) (hu : d.Scale R u) :
    Price (2*R - 6*d.w) (d.P x u 3 + vu u 0) := by
  rw [P_row, sum_axes, g.col hx, ite_eq_left rfl, neg_one_mul, add_assoc (-vu u 0), add_right_comm,
    neg_add_cancel, zero_add]
  refine Price.add (.sum ?_) ?_
  · intro i _
    rw [← (g.symm hx).apply, vu_apply]
    exact ((g.cross hx i).mul (hu.sharp i).ofK).mono (by price [g.positive, hu.range])
  · exact ((g.last hx).mul hu.last.ofK).mono (by price [g.positive, g.lower, hu.range])

theorem Good.tip (g : d.Good) (hx : x ∈ d.parent) (hu : d.Thick u) :
    Price (d.Q + d.h/8) (d.P x u 3) := by
  rw [← add_sub_cancel_right (d.P x u 3) (vu u 0)]
  exact ((g.tip_residual hx (g.qScale hu)).mono (by price [g.fees])).sub hu.long.ofK

theorem Good.steady [ArcTheory] (g : d.Good) (hx : x ∈ d.room) (hu : d.Thick u) (i) :
    Price (d.Q + d.N/24) (d.P x u (screen i) - d.P d.z u (screen i)) := by
  have h : Hol (fun y => d.P y u (screen i)) (box (d.xFee (d.N/5)) d.z) :=
    (g.hol.mulVecZ (.const (vu u))).apply (screen i)
  exact (h.price_sub_box (fun _ hy => g.side hy (g.qScale hu) i)
    (g.room hx) g.center (parent_x hx)).mono (by price [g.fees])

theorem Good.p [ArcTheory] (g : d.Good) (hx : x ∈ d.room) (hu : d.Thick u) (i) :
    High (d.r + d.Q) (d.P x u (screen i)) := by
  zprice [g.fees, g.steady hx hu i, (g.angle hu.radial).mp hu.angle i]

end Slit

/-! ## Differentiation and momentum quadratics -/

open OpticK (dx dp brC)

def vuₗ : Vec →ₗ[K] CV where
  toFun := vu
  map_add' a b := by funext i; simp [vu_apply]
  map_smul' c a := by
    funext i
    simp [vu_apply]
    exact (Algebra.smul_def _ _).symm

theorem vu_single (i) : vuₗ (Pi.single i 1) = Pi.single i 1 := by
  change vu _ = _
  funext j
  by_cases j = i
  · subst j; simp [vu_apply]
  · simp [vu_apply, *]

abbrev Scalar := Phase → KC

variable {S : Set Phase} {z : Phase} {f : Scalar}

def kinetic (M : Vec → CM) : Scalar := fun z => quad (M z.1) z.2

theorem hol_vu : Hol (fun z => vu z.2) S := Hol.id.snd.linear vuₗ

theorem hol_kinetic {M : Vec → CM} (h : Hol (fun z => M z.1) S) : Hol (kinetic M) S :=
  hol_vu.dotZ (h.mulVecZ hol_vu)

theorem fixed_p {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (g : Vec → A) (z : Phase) (e : Vec) :
    HasDifZ (fun t => g t.1) z (0, e) 0 := by
  intro p
  refine ⟨0, fun t _ _ => ?_⟩
  simp

theorem vuₗ_is : ⇑vuₗ = vu := rfl

theorem vu_p (z : Phase) (i) :
    HasDifZ (fun t => vu t.2) z (0, Pi.single i 1) (Pi.single i 1) := by
  rw [← vu_single i]
  rw [← vuₗ_is]
  have h : HasDifZ (fun t => t.2) z (0, Pi.single i 1) (Pi.single i 1) :=
    (HasDifZ.id (x := z) (v := (0, Pi.single i 1))).snd
  exact h.linear vuₗ

theorem kinetic_p (M : Vec → CM) (z : Phase) (i) :
    dp (kinetic M) z i =
      (M z.1 *ᵥ vu z.2) i + ((M z.1)ᵀ *ᵥ vu z.2) i := by
  refine ((vu_p z i).dotZ ((fixed_p M z _).mulVecZ (vu_p z i))).difZ.trans ?_
  simp only [Matrix.zero_mulVec, zero_add, single_dotProduct, one_mul]
  rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, Matrix.mulVec_transpose]

theorem symm_p {M : Vec → CM} (h : (M z.1).IsSymm) (i) :
    dp (kinetic M) z i = 2 * (M z.1 *ᵥ vu z.2) i := by
  rw [kinetic_p, h.eq, two_mul]

/-! ## Scalar estimates through a chamber -/

/-- Bounded with stated price. -/
structure On (S : Set Phase) (p : ℝ) (f : Scalar) : Prop where
  hol : Hol f S
  bound {z : Phase} : z ∈ S → Price p (f z)

variable {g : Scalar} {p q : ℝ}

theorem On.mono (h : On S p f) (e : q ≤ p) : On S q f :=
  ⟨h.hol, fun hz => (h.bound hz).mono e⟩

theorem On.subset (h : On S p f) {T} (e : T ⊆ S) : On T p f :=
  ⟨h.hol.mono e, fun hz => h.bound (e hz)⟩

theorem On.congr (h : On S p f) (e : EqOn f g S) : On S p g :=
  ⟨h.hol.congr e, fun hz => e hz ▸ h.bound hz⟩

theorem On.const {a : KC} (ha : Price p a) : On S p (fun _ => a) :=
  ⟨.const _, fun _ => ha⟩

theorem On.zero : On S p (fun _ => 0) := .const .zero

theorem On.of_eq_zero (e : ∀ z ∈ S, f z = 0) : On S p f :=
  On.zero.congr fun z hz => (e z hz).symm

theorem On.add (h : On S p f) (k : On S p g) : On S p (fun z => f z + g z) :=
  ⟨h.hol.add k.hol, fun hz => (h.bound hz).add (k.bound hz)⟩

theorem On.neg (h : On S p f) : On S p (fun z => -f z) :=
  ⟨h.hol.neg, fun hz => (h.bound hz).neg⟩

theorem On.sub (h : On S p f) (k : On S p g) : On S p (fun z => f z - g z) :=
  ⟨h.hol.sub k.hol, fun hz => (h.bound hz).sub (k.bound hz)⟩

theorem On.mul (h : On S p f) (k : On S q g) : On S (p+q) (fun z => f z * g z) :=
  ⟨h.hol.mul k.hol, fun hz => (h.bound hz).mul (k.bound hz)⟩

theorem On.sum {ι : Type} {s : Finset ι} {v : ι → Scalar} (h : ∀ i ∈ s, On S p (v i)) :
    On S p (fun z => ∑ i ∈ s, v i z) :=
  ⟨.sum (fun i hi => (h i hi).hol), fun hz => .sum fun i hi => (h i hi).bound hz⟩

/-- Stability in direction, at a width. -/
def Stable (S : Set Phase) (v : Phase) (w : ℝ) : Prop :=
  ∀ ⦃z⦄, z ∈ S → ∀ t ∈ delta, z + t • mon w • v ∈ S

theorem On.dif [ArcTheory] (h : On S p f) (hs : WideZ S) {v w} (hw : Stable S v w) :
    On S (p-w) (fun z => difZ f z v) := by
  refine ⟨h.hol.hol_difZ_const hs _, fun hz => ?_⟩
  rw [sub_eq_add_neg]
  refine h.hol.price_difZ_scaled (fun _ => h.bound) ?_
  rw [neg_neg]
  exact hw hz

namespace Slit

/-! ## The background bracket and widths -/

/-- Phase chamber of the extended solutions. -/
def deck (d : Slit) : Set Phase := d.room ×ˢ d.thick

def H (d : Slit) : Scalar := kinetic d.inv

def X (d : Slit) (f : Scalar) : Scalar := brC d.H f

def gain (d : Slit) : ℝ := d.Q - 3*d.N/5

/-- Stability, and compensation for the two components of the bracket. -/
structure Width (d : Slit) (S : Set Phase) (w : Fin 4 → ℝ) : Prop where
  subset : S ⊆ d.deck
  wide : WideZ S
  sx (i : Fin 4) : Stable S (Pi.single i 1, 0) (d.xWidth i)
  sp (i : Fin 4) : Stable S (0, Pi.single i 1) (w i)
  cx (i : Fin 4) : On S (d.gain + d.xWidth i) (fun z => dp d.H z i)
  cp (i : Fin 4) : On S (d.gain + w i) (fun z => dx d.H z i)

variable {d : Slit} {w : Fin 4 → ℝ}

private theorem line_mem (x : Vec) (i : Fin 4) {t} (ht : t ∈ delta) :
    x + t • mon (w i) • Pi.single i (1 : K) ∈ box w x := by
  refine mapsTo_line_box (v := mon (w i) • (Pi.single i 1 : Vec)) x ?_ ht
  intro j
  by_cases j = i
  · subst j; simp; exact .mon _
  · simp [*]

theorem stable_x (d : Slit) (T : Set Vec) (i) :
    Stable (d.room ×ˢ T) (Pi.single i 1, 0) (d.xWidth i) := by
  rw [room_eq]
  intro z hz t ht
  exact ⟨box_subset hz.1 (line_mem _ _ ht), by simpa using hz.2⟩

theorem stable_p {U T : Set Vec} (h : ∀ u ∈ T, box w u ⊆ T) (i) :
    Stable (U ×ˢ T) (0, Pi.single i 1) (w i) := by
  intro z hz t ht
  exact ⟨by simpa using hz.1, h _ hz.2 (line_mem _ _ ht)⟩

variable {u : Vec}

/-- Price of momentum coordinates on the extended chamber. -/
theorem Good.coord (g : d.Good) (i) : On d.deck (-d.w) (fun z => vu z.2 i) :=
  ⟨hol_vu.apply _, fun hz => (g.cov hz.2).apply _⟩

theorem Good.wide (g : d.Good) : WideZ d.deck := d.wide_room.prod g.wide_thick

theorem Good.subset (g : d.Good) (hu : d.Spot u) : d.inset u ⊆ d.deck :=
  fun _ hz => ⟨hz.1, (g.thin_spot hu hz.2).toThick⟩

theorem Good.inv (g : d.Good) : Hol (fun z => d.inv z.1) d.deck :=
  g.hol.comp Hol.id.fst (fun _ hz => g.room hz.1)

theorem Good.P (g : d.Good) : Hol (fun z => d.P z.1 z.2) d.deck :=
  g.inv.mulVecZ hol_vu

theorem Good.H (g : d.Good) : Hol d.H d.deck := hol_kinetic g.inv

theorem Good.dp_H (g : d.Good) (hz : z ∈ d.deck) (i) :
    dp d.H z i = 2 * d.P z.1 z.2 i :=
  symm_p (g.symm (g.room hz.1)) i

theorem Good.cx (g : d.Good) (i) :
    On d.deck (d.gain + d.xWidth i) (fun z => dp d.H z i) := by
  have b : On d.deck (d.gain + d.xWidth i) (fun z => d.P z.1 z.2 i) := by
    refine ⟨g.P.apply _, fun {z} hz => ?_⟩
    have hx := g.room hz.1
    have hu : d.Thick z.2 := hz.2
    unfold gain xWidth xFee
    induction i using axes with
    | long =>
      rw [g.long hx, ite_eq_left rfl]
      exact hu.radial.price.mono (by price [g.fees])
    | middle i =>
      rw [ite_eq_right (screen_ne_zero i)]
      exact (g.side hx (g.qScale hu) i).mono (by price [g.fees])
    | last =>
      rw [ite_eq_right (by decide)]
      exact (g.tip hx hu).mono (by price [g.fees])
  have h := (On.const (show Price 0 (2:KC) by zprice [])).mul b
  rw [zero_add] at h
  exact h.congr (fun _ hz => (g.dp_H hz i).symm)

-- The only large term in H is independent of x; differentiate the residual.

def flat (z : Phase) : KC := vu z.2 0 * rho z.2 - vu z.2 3 * vu z.2 0

theorem hol_flat : Hol flat S :=
  ((hol_vu.apply _).mul (hol_vu.apply _).neg).sub ((hol_vu.apply _).mul (hol_vu.apply _))

theorem flat_x (z : Phase) (e : Vec) : HasDifZ flat z (e, 0) 0 := by
  intro p
  refine ⟨0, fun t _ _ => ?_⟩
  simp [flat]

variable {R : ℝ}

theorem Good.residual (g : d.Good) (hx : z.1 ∈ d.parent) (hu : d.Scale R z.2) :
    Price (2*R - 10*d.w) (d.H z - flat z) := by
  have e : d.H z - flat z =
      (∑ i, vu z.2 (screen i) * d.P z.1 z.2 (screen i)) +
        vu z.2 3 * (d.P z.1 z.2 3 + vu z.2 0) := by
    change (∑ i, vu z.2 i * d.P z.1 z.2 i) - _ = _
    rw [sum_axes, flat, g.long hx, mul_add, sub_sub_eq_add_sub]
    abel
  rw [e]
  apply Price.add
  · exact .sum fun i _ =>
      ((hu.sharp i).ofK.mul (g.side hx hu i)).mono (by price [g.positive])
  · exact (hu.last.ofK.mul (g.tip_residual hx hu)).mono (by price [g.positive, g.lower])

variable [ArcTheory]

theorem Good.cp (g : d.Good) (he : S ⊆ d.deck) (hs : WideZ S)
    (hu : ∀ z ∈ S, d.Scale R z.2) (i)
    (hx : Stable S (Pi.single i 1, 0) (d.xWidth i)) :
    On S (2*R - 10*d.w - d.xWidth i) (fun z => dx d.H z i) := by
  have b : On S (2*R - 10*d.w) (fun z => d.H z - flat z) :=
    ⟨(g.H.mono he).sub hol_flat, fun hz =>
      g.residual (g.room (he hz).1) (hu _ hz)⟩
  refine (b.dif hs hx).congr fun z hz => ?_
  have h := g.H.atZ (g.wide.near (he hz))
  exact ((h.hasDifZ _).sub (flat_x z _)).difZ.trans (sub_zero _)

theorem Good.width (g : d.Good) : d.Width d.deck d.vWidth where
  subset := .rfl
  wide := g.wide
  sx := d.stable_x _
  sp := stable_p (fun _ => g.thick_box)
  cx := g.cx
  cp i := (g.cp .rfl g.wide (fun _ hz => g.qScale hz.2) i (d.stable_x _ i)).mono <| by
    rw [gain]
    price [g.fees, g.vWidth_le i, g.xWidth_le i]

theorem Good.thin_width (g : d.Good) (hu : d.Spot u) : d.Width (d.inset u) d.uFee := by
  have he := g.subset hu
  have hs : WideZ (d.inset u) := d.wide_room.prod (d.wide_thin u)
  refine ⟨he, hs, d.stable_x _, ?_, fun i => (g.cx i).subset he, fun i => ?_⟩
  · rw [inset, thin_eq]
    exact stable_p (fun _ => box_subset)
  · refine (g.cp he hs (fun _ hz => g.aScale (g.thin_spot hu hz.2)) i
      (d.stable_x _ i)).mono ?_
    unfold gain Slit.uFee xWidth xFee
    split
    · price [g.fees]
    · split <;> price [g.fees]

theorem Width.on_x (h : d.Width S w) (hf : On S p f) (i) :
    On S (p-d.xWidth i) (fun z => dx f z i) :=
  hf.dif h.wide (h.sx i)

theorem Width.on_p (h : d.Width S w) (hf : On S p f) (i) :
    On S (p-w i) (fun z => dp f z i) :=
  hf.dif h.wide (h.sp i)

theorem Width.on_X (h : d.Width S w) (hf : On S p f) :
    On S (p+d.gain) (d.X f) := by
  unfold X brC
  refine On.sum fun i _ => On.sub ?_ ?_
  · exact ((h.cx i).mul (h.on_x hf i)).mono (by price [])
  · exact ((h.cp i).mul (h.on_p hf i)).mono (by price [])

/-- In particular the velocity bound uses co-moving widths; we did not need
a small power of the boost for the longitudinal piece of $X$. -/
theorem Good.on_X (g : d.Good) (h : On d.deck p f) : On d.deck (p+d.gain) (d.X f) :=
  g.width.on_X h

theorem X_sub (d : Slit) (hf : HolAt f z) (hg : HolAt g z) :
    d.X (fun y => f y - g y) z = d.X f z - d.X g z := by
  unfold X brC
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (v) := ((hf.hasDifZ v).sub (hg.hasDifZ v)).difZ
  unfold dx dp
  rw [h, h, mul_sub, mul_sub]
  abel

omit [ArcTheory] in
theorem X_zero (d : Slit) (z) : d.X (fun _ => 0) z = 0 := by
  simp [X, brC, dx, dp]

end Slit

/-! ## Resolvent

The oscillatory factor having been stripped, with $k$ the inverse of the
divisor including the imaginary frequency, solve

$$ X f + k^{-1} f = - r . $$

More exactly $f = - k (r + X f)$ on our chamber. The solve is canonical
among uniformly priced holomorphic functions.
-/

namespace Slit
open Filter

def step (d : Slit) (k r f : Scalar) : Scalar :=
  fun z => -(k z * (r z + d.X f z))

def iterate (d : Slit) (k r : Scalar) (n : ℕ) : Scalar :=
  (d.step k r)^[n] (fun _ => 0)

open Classical in
@[no_expose] def solve (d : Slit) (k r : Scalar) : Scalar := fun z =>
  if h : ∃ x, Convs (fun n => d.iterate k r n z) x then h.choose else 0

theorem iterate_zero (d : Slit) (k r) : d.iterate k r 0 = (fun _ => 0) := rfl

theorem iterate_succ (d : Slit) (k r n) :
    d.iterate k r (n+1) = d.step k r (d.iterate k r n) :=
  Function.iterate_succ_apply' ..

omit [Zoom] in
private theorem lift_price {s : ℝ} (p q : ℝ) (hs : 0 < s) : ∃ n : ℕ, q ≤ p + n*s := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/s)
  exact ⟨n, by price [(div_lt_iff₀ hs).mp hn]⟩

/-- Bounded-holomorphic solution on S. -/
structure Solution (d : Slit) (S : Set Phase) (k r f : Scalar) : Prop where
  bounded : ∃ p, On S p f
  eqn : EqOn f (d.step k r f) S

variable {d : Slit} {k r s : Scalar}

theorem Solution.congr (hf : d.Solution S k r f) (hrs : EqOn r s S) :
    d.Solution S k s f :=
  ⟨hf.bounded, fun z hz => (hf.eqn hz).trans (by unfold step; rw [hrs hz])⟩

theorem Solution.subset (hf : d.Solution S k r f) {T} (e : T ⊆ S) :
    d.Solution T k r f :=
  let ⟨_, h⟩ := hf.bounded
  ⟨⟨_, h.subset e⟩, hf.eqn.mono e⟩

variable [ArcTheory]

private theorem step_sub (hf : HolAt f z) (hg : HolAt g z) :
    d.step k (fun y => r y - s y) (fun y => f y - g y) z =
      d.step k r f z - d.step k s g z := by
  unfold step
  rw [X_sub d hf hg, sub_add_sub_comm, mul_sub]
  abel

theorem Solution.sub (hf : d.Solution S k r f) (hg : d.Solution S k s g)
    (hw : WideZ S) :
    d.Solution S k (fun z => r z - s z) (fun z => f z - g z) := by
  obtain ⟨p, h⟩ := hf.bounded
  obtain ⟨q, l⟩ := hg.bounded
  refine ⟨⟨min p q, (h.mono (min_le_left ..)).sub (l.mono (min_le_right ..))⟩, ?_⟩
  intro z hz
  rw [step_sub (h.hol.atZ (hw.near hz)) (l.hol.atZ (hw.near hz))]
  exact congrArg₂ _ (hf.eqn hz) (hg.eqn hz)

/-- Inverse theorem applies with gain $a$. -/
structure Resonant (d : Slit) (S : Set Phase) (k : Scalar) (a : ℝ) : Prop where
  wide : WideZ S
  drift {p : ℝ} {f : Scalar} : On S p f → On S (p+d.gain) (d.X f)
  inverse : On S a k
  positive : 0 < a + d.gain

variable {a : ℝ}

theorem Width.resonant {w} (h : d.Width S w) (hk : On S a k) (hpos : 0 < a + d.gain) :
    d.Resonant S k a := ⟨h.wide, h.on_X, hk, hpos⟩

omit [ArcTheory] in
theorem Resonant.charge (h : d.Resonant S k a) (hr : On S p r) (hf : On S q f)
    (hp : p ≤ q + d.gain) :
    On S (p+a) (d.step k r f) :=
  (h.inverse.mul (hr.add ((h.drift hf).mono hp))).neg.mono (by price [])

omit [ArcTheory] in
theorem Resonant.force (h : d.Resonant S k a) (hf : d.Solution S k r f) (hr : On S p r) :
    On S (p+a) f := by
  obtain ⟨b, hb⟩ := hf.bounded
  have it (n : ℕ) : On S (min (p+a) (b + n*(a+d.gain))) f := by
    induction n with
    | zero => exact hb.mono (by price [])
    | succ n ih =>
      let c := min (p+a) (b + n*(a+d.gain))
      have u := h.charge (hr.mono (min_le_left p (c+d.gain))) ih (min_le_right ..)
      refine (u.congr hf.eqn.symm).mono ?_
      dsimp [c]
      price [h.positive]
  obtain ⟨n, hn⟩ := lift_price b (p+a) h.positive
  exact (it n).mono (le_min le_rfl hn)

theorem Resonant.uniq (h : d.Resonant S k a)
    (hf : d.Solution S k r f) (hg : d.Solution S k r g) : EqOn f g S := by
  intro z hz
  refine eq_of_price fun p => ?_
  have hr : On S (p-a) (fun y => r y - r y) := .of_eq_zero fun _ _ => sub_self _
  exact ((h.force (hf.sub hg h.wide) hr).bound hz).mono (by price [])

omit [ArcTheory] in
theorem Resonant.iter (h : d.Resonant S k a) (hr : On S p r) (n) :
    On S (p+a) (d.iterate k r n) := by
  induction n with
  | zero => rw [iterate_zero]; exact .zero
  | succ n ih =>
    rw [iterate_succ]
    exact h.charge hr ih (by price [h.positive])

private theorem Resonant.diff (h : d.Resonant S k a) (r)
    (hf : Hol f S) (hg : Hol g S) (hd : On S p (fun z => f z - g z)) :
    On S (p+d.gain+a) (fun z => d.step k r f z - d.step k r g z) := by
  have hr : On S (p+d.gain) (fun z => r z - r z) := .of_eq_zero fun _ _ => sub_self _
  exact (h.charge hr hd le_rfl).congr fun _ hz =>
    step_sub (hf.atZ (h.wide.near hz)) (hg.atZ (h.wide.near hz))

private theorem Resonant.tail (h : d.Resonant S k a) (hr : On S p r)
    {n i j : ℕ} (hi : n ≤ i) (hj : n ≤ j) :
    On S (p+a + n*(a+d.gain)) (fun z => d.iterate k r i z - d.iterate k r j z) := by
  induction n generalizing i j with
  | zero => simpa using (h.iter hr i).sub (h.iter hr j)
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [iterate_succ, iterate_succ]
        exact (h.diff r (h.iter hr i).hol (h.iter hr j).hol
          (ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj))).mono (by price [])

theorem Resonant.limit (h : d.Resonant S k a) (hr : On S p r) (hz : z ∈ S) :
    Convs (fun n => d.iterate k r n z) (d.solve k r z) := by
  have hc : PriceCauchy (fun n => d.iterate k r n z) := by
    intro q
    obtain ⟨n, hn⟩ := lift_price (p+a) q h.positive
    exact ⟨n, fun _ hi _ hj => ((h.tail hr hi hj).bound hz).mono hn⟩
  rw [solve, dite_eq_left hc.complete]
  exact hc.complete.choose_spec

theorem Resonant.on (h : d.Resonant S k a) (hr : On S p r) : On S (p+a) (d.solve k r) where
  hol := by
    intro _ hx hd
    exact arc_of_convs (fun n => (h.iter hr n).hol hx hd)
      (fun _ ht => h.limit hr (hd ht))
  bound hz := (h.limit hr hz).price (.of_forall fun n => (h.iter hr n).bound hz)

theorem Resonant.remainder (h : d.Resonant S k a) (hr : On S p r) (n : ℕ) :
    On S (p+a + n*(a+d.gain)) (fun z => d.solve k r z - d.iterate k r n z) where
  hol := (h.on hr).hol.sub (h.iter hr n).hol
  bound hz :=
    (h.limit hr hz).sub_price ((eventually_ge_atTop n).mono
      fun _ hn => (h.tail hr hn le_rfl).bound hz)

theorem Resonant.solution (h : d.Resonant S k a) (hr : On S p r) :
    d.Solution S k r (d.solve k r) := by
  refine ⟨⟨_, h.on hr⟩, fun z hz => eq_of_price fun q => ?_⟩
  obtain ⟨n, hn⟩ := lift_price (p+a) q h.positive
  have s := (h.remainder hr (n+1)).bound hz
  rw [iterate_succ] at s
  have t := (h.diff r (h.on hr).hol (h.iter hr n).hol (h.remainder hr n)).bound hz
  exact (s.mono (by price [hn, h.positive])).sub_trans
    (t.sub_symm.mono (by price [hn, h.positive]))

end Slit

/-! ## Charged brackets

On undoing multiplication by a charge $θ$, the base partial derivatives
are changed to $∂_x + a$, with $a = ∂_x θ/θ$. Pair an input Hamiltonian
coefficient with the solution for another charge.
-/

structure Note where
  /-- Logarithmic charge gradient. -/
  vel : Vec → CV
  /-- Stripped Hamiltonian. -/
  H : Scalar

namespace Note

def tx (a : Note) (f : Scalar) (z : Phase) (i : Fin 4) : KC :=
  dx f z i + a.vel z.1 i * f z

def pair (a b : Note) (f : Scalar) : Scalar := fun z =>
  ∑ i, (dp a.H z i * b.tx f z i - a.tx a.H z i * dp f z i)

theorem pair_sub [ArcTheory] (a b : Note) (hf : HolAt f z) (hg : HolAt g z) :
    pair a b (fun y => f y - g y) z = pair a b f z - pair a b g z := by
  unfold pair
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold tx dx dp
  have e (v) := ((hf.hasDifZ v).sub (hg.hasDifZ v)).difZ
  rw [e, e, mul_sub, sub_add_sub_comm, mul_sub, mul_sub]
  abel

theorem pair_congr (a b : Note) (hw : WideZ S) (e : EqOn f g S) :
    EqOn (pair a b f) (pair a b g) S := by
  intro z hz
  have h : Filter.EventuallyEq (nhdsZ z) f g :=
    Filter.eventually_of_mem (mem_nhdsZ.mpr (hw.near hz)) e
  simp only [pair, tx, dx, dp, difZ_congr h, e hz]

theorem pair_zero (a b : Note) (z) : pair a b (fun _ => 0) z = 0 := by
  simp [pair, tx, dx, dp]

end Note

namespace Slit

def divisor (d : Slit) (a : Note) : Scalar :=
  fun z => 2 * (a.vel z.1 ⬝ᵥ d.P z.1 z.2)

def key (d : Slit) (a : Note) : Scalar :=
  fun z => (d.divisor a z)⁻¹

structure Bearing (d : Slit) (a : Note) : Prop where
  vel (i : Fin 4) : On d.deck (-d.N - d.h) (fun z => a.vel z.1 i)
  nonzero {z : Phase} : z ∈ d.deck → d.divisor a z ≠ 0
  inv : On d.deck (d.N - d.Q - d.h) (d.key a)

/-- Better momentum derivative on the direct Hamiltonian of
an exceptional label. -/
structure Tip (d : Slit) (a : Note) : Prop extends Bearing d a where
  H : On d.deck (-d.h) a.H
  dp {z : Phase} : z ∈ d.deck → ∀ i, Price (-d.h) (dp a.H z i)

def lead (d : Slit) (b : Note) : Scalar := fun z => -(d.key b z * b.H z)

/-- Leading double pole before passage to incidence. -/
def double (d : Slit) (a b : Note) : Scalar := fun z =>
  -(a.H z * b.H z * (d.key b z)^2 *
      (2 * (a.vel z.1 ⬝ᵥ d.inv z.1 *ᵥ b.vel z.1)))

variable {d : Slit} {a b : Note}

theorem Tip.lead (hb : d.Tip b) :
    On d.deck (d.N - d.Q - 2*d.h) (d.lead b) :=
  (hb.inv.mul hb.H).neg.mono (by price [])

variable [ArcTheory]

theorem Bearing.resonant (ha : d.Bearing a) (g : d.Good) {w} (h : d.Width S w) :
    d.Resonant S (d.key a) (d.N-d.Q-d.h) :=
  h.resonant (ha.inv.subset h.subset) (by rw [gain]; price [g.fees])

theorem Bearing.strong (ha : d.Bearing a) (g : d.Good) :
    d.Resonant d.deck (d.key a) (d.N-d.Q-d.h) :=
  ha.resonant g g.width

theorem Good.on_x (g : d.Good) (hf : On d.deck p f) (i) :
    On d.deck (p-d.N/4) (fun z => dx f z i) :=
  (g.width.on_x hf i).mono (by price [g.xWidth_le i])

theorem Good.on_p (g : d.Good) (hf : On d.deck p f) (i) :
    On d.deck (p-d.Q-d.h) (fun z => dp f z i) :=
  (g.width.on_p hf i).mono (by price [g.fees, g.vWidth_le i])

theorem Good.tx (g : d.Good) (ha : d.Bearing a) (hf : On d.deck p f) (i) :
    On d.deck (p-d.N-d.h) (fun z => a.tx f z i) :=
  ((g.on_x hf i).mono (by price [g.fees])).add
    (((ha.vel i).mul hf).mono (by price []))

theorem Good.pair (g : d.Good) (ha : d.Bearing a) (hb : d.Bearing b)
    (h : On d.deck p a.H) (hf : On d.deck q f) :
    On d.deck (p+q - d.N-d.Q-2*d.h) (a.pair b f) := by
  unfold Note.pair
  refine On.sum fun i _ => On.sub ?_ ?_
  · exact ((g.on_p h i).mul (g.tx hb hf i)).mono (by price [])
  · exact ((g.tx ha h i).mul (g.on_p hf i)).mono (by price [])

omit [ArcTheory] in
theorem Good.divisor_p (g : d.Good) (b : Note) (hz : z ∈ d.deck) (i) :
    HasDifZ (d.divisor b) z (0, Pi.single i 1)
      (2 * (d.inv z.1 *ᵥ b.vel z.1) i) := by
  refine ((HasDifZ.const (2:KC)).mul ((fixed_p b.vel z _).dotZ
    ((fixed_p d.inv z _).mulVecZ (vu_p z i)))).congr_value ?_
  simp only [zero_mul, zero_dotProduct, Matrix.zero_mulVec, zero_add]
  rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, ← Matrix.mulVec_transpose,
    (g.symm (g.room hz.1)).eq]

theorem Good.lead_p (g : d.Good) (hb : d.Tip b) (hz : z ∈ d.deck) (i) :
    dp (d.lead b) z i =
      2 * (d.inv z.1 *ᵥ b.vel z.1) i * (d.key b z)^2 * b.H z -
      d.key b z * dp b.H z i := by
  have hh := (hb.H.hol.atZ (g.wide.near hz)).hasDifZ (0, Pi.single i 1)
  refine (((g.divisor_p b hz i).inv (hb.nonzero hz)).mul hh).neg.difZ.trans ?_
  unfold dp key
  rw [div_eq_mul_inv, inv_pow, neg_mul, neg_mul, neg_add_rev]
  abel

omit [ArcTheory] in
theorem double_eq (d : Slit) (a b : Note) (z) :
    d.double a b z =
      ∑ i, -(a.vel z.1 i * a.H z *
        (2 * (d.inv z.1 *ᵥ b.vel z.1) i * (d.key b z)^2 * b.H z)) := by
  rw [double, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Good.double (g : d.Good) (ha : d.Tip a) (hb : d.Tip b) (hz : z ∈ d.deck) :
    Price (100*d.h - 2*d.Q) (a.pair b (d.lead b) z - d.double a b z) := by
  rw [double_eq, Note.pair, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  have e :
      2 * (d.inv z.1 *ᵥ b.vel z.1) i * (d.key b z)^2 * b.H z =
        dp (d.lead b) z i + d.key b z * dp b.H z i :=
    (sub_eq_iff_eq_add.mp (g.lead_p hb hz i).symm)
  rw [e, mul_add, show a.tx a.H z i = _ + _ from rfl, add_mul, ← sub_sub, sub_neg_eq_add,
    ← add_assoc, sub_add_cancel]
  refine Price.add (Price.sub ?_ ?_) ?_
  · exact ((ha.dp hz i).mul ((g.tx hb.toBearing hb.lead i).bound hz)).mono (by price [g.fees])
  · exact (((g.on_x ha.H i).mul (g.on_p hb.lead i)).bound hz).mono (by price [g.fees])
  · exact ((((ha.vel i).mul ha.H).bound hz).mul
      ((hb.inv.bound hz).mul (hb.dp hz i))).mono (by price [g.fees])

end Slit

/-! ## Moving both factors of the double pole -/

/-- Price and approximation to a relative price. -/
structure Near (e p : ℝ) (a b : KC) : Prop where
  left : Price p a
  right : Price p b
  err : Price (e+p) (a-b)

namespace Near

variable {a b c d : KC} {e : ℝ}

theorem mk_left (ha : Price p a) (h : Price (e+p) (a-b)) (he : 0 ≤ e) : Near e p a b :=
  ⟨ha, by zprice [ha, h, he], h⟩

theorem mk_right (hb : Price p b) (h : Price (e+p) (a-b)) (he : 0 ≤ e) : Near e p a b :=
  ⟨by zprice [hb, h, he], hb, h⟩

theorem refl (ha : Price p a) : Near e p a a := ⟨ha, ha, by rw [sub_self]; exact .zero⟩

theorem mono (h : Near e p a b) (hp : q ≤ p) : Near e q a b :=
  ⟨h.left.mono hp, h.right.mono hp, h.err.mono (by price [hp])⟩

theorem add (h : Near e p a b) (k : Near e p c d) : Near e p (a+c) (b+d) :=
  ⟨h.left.add k.left, h.right.add k.right,
    by rw [add_sub_add_comm]; exact h.err.add k.err⟩

theorem neg (h : Near e p a b) : Near e p (-a) (-b) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg]; exact h.err.sub_symm⟩

theorem sum {ι : Type} {s : Finset ι} {u v : ι → KC} (h : ∀ i ∈ s, Near e p (u i) (v i)) :
    Near e p (∑ i ∈ s, u i) (∑ i ∈ s, v i) :=
  ⟨.sum (fun i hi => (h i hi).left), .sum (fun i hi => (h i hi).right),
    by rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (h i hi).err⟩

theorem mul (h : Near e p a b) (k : Near e q c d) : Near e (p+q) (a*c) (b*d) where
  left := h.left.mul k.left
  right := h.right.mul k.right
  err := by
    rw [show a*c-b*d = (a-b)*c + b*(c-d) by ring]
    exact ((h.err.mul k.left).mono (by price [])).add
      ((h.right.mul k.err).mono (by price []))

theorem exact_left (h : Near e p a b) (hb : ExactPrice p b) (he : 0 < e) :
    ExactPrice p a := by zprice [h.err, hb, he]

theorem inv (h : Near e p a b) (hb : ExactPrice p b) (he : 0 < e) :
    Near e (-p) a⁻¹ b⁻¹ := by
  have ha := h.exact_left hb he
  refine ⟨ha.inv.price, hb.inv.price, ?_⟩
  rw [inv_sub_inv ha.ne_zero hb.ne_zero]
  zprice [ha, hb, h.err.sub_symm]

theorem sq (h : Near e p a b) : Near e (p+p) (a^2) (b^2) := by
  rw [pow_two, pow_two]; exact h.mul h

end Near

namespace Slit

def transverse (d : Slit) (x : Vec) : Gen.M2 KC := (d.inv x).submatrix screen screen

/-- Alignment of a phase gradient with a moving simple pole. -/
structure Lock (d : Slit) (n : KC) (b : Gen.V2 KC) (c : KC) (k : CV) : Prop where
  node : ExactPrice 0 n
  slope : Price 0 b
  coefficient : ExactPrice 0 c
  long : Price (d.Q + d.h/2) (k 0 - d.q * (n*c))
  side (i : Fin 2) : Price (d.h/2) (k (screen i) - c * b i)
  last : Price (-d.h/1000) (k 3)

variable {d : Slit} {n c : KC} {b : Gen.V2 KC} {k : CV} {u x : Vec}

theorem Good.positive_error (g : d.Good) : 0 < d.h/10 := by price [g.fees]

theorem inc_exact (hn : ExactPrice 0 n) (hb : Price 0 b) (hu : d.Thick u) :
    ExactPrice 0 (d.inc n b u) := by
  unfold inc
  zprice [hn, hb, hu.angle]

theorem Lock.long_near (h : d.Lock n b c k) (g : d.Good) :
    Near (d.h/10) d.Q (k 0) (d.q * (n*c)) :=
  Near.mk_right (by zprice [g.displacement, h.node, h.coefficient])
    (h.long.mono (by price [g.fees])) g.positive_error.le

theorem Lock.side_near (h : d.Lock n b c k) (g : d.Good) (i) :
    Near (d.h/10) 0 (k (screen i)) (c * b i) :=
  Near.mk_right (by zprice [h.coefficient, h.slope])
    ((h.side i).mono (by price [g.fees])) g.positive_error.le

def target (d : Slit) (n : KC) (b : Gen.V2 KC) (c : KC) (u : Vec) : KC :=
  (c * (rho u * d.q)) * d.inc n b u

theorem Lock.target (h : d.Lock n b c k) (g : d.Good) (hu : d.Thick u) :
    ExactPrice (d.Q + d.r) (d.target n b c u) := by
  unfold Slit.target
  zprice [h.coefficient, hu.radial, g.displacement, inc_exact h.node h.slope hu]

theorem Good.PZ (g : d.Good) (hu : d.Thick u) (i) :
    d.Z u i * (rho u * d.q) = d.P d.z u (screen i) :=
  div_mul_cancel₀ _ (mul_ne_zero hu.radial.ne_zero g.displacement.ne_zero)

theorem Good.target (g : d.Good) (hu : d.Thick u) :
    d.target n b c u =
      d.q * (n*c) * rho u + (∑ i, c * b i * d.P d.z u (screen i)) + 0 := by
  rw [Slit.target, inc, dotProduct, mul_add, Finset.mul_sum, add_zero]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← g.PZ hu]; ring

theorem zero_right (g : d.Good) {a : KC} (ha : Price (d.h/10+p) a) :
    Near (d.h/10) p a 0 :=
  Near.mk_right .zero (by rwa [sub_zero]) g.positive_error.le

theorem Lock.align [ArcTheory] (h : d.Lock n b c k) (g : d.Good)
    (hx : x ∈ d.room) (hu : d.Thick u) :
    Near (d.h/10) (d.Q + d.r) (k ⬝ᵥ d.P x u) (d.target n b c u) := by
  rw [dotProduct, sum_axes, g.target hu, g.long (g.room hx)]
  apply Near.add
  · apply Near.add
    · exact (h.long_near g).mul (Near.refl hu.radial.price)
    refine Near.sum fun i _ => ?_
    have w := Near.mk_left (g.p hx hu i).price
      ((g.steady hx hu i).mono (by price [g.fees])) g.positive_error.le
    exact ((h.side_near g i).mul w).mono (by price [])
  exact zero_right g ((h.last.mul (g.tip (g.room hx) hu)).mono (by price [g.fees]))

theorem Lock.exact [ArcTheory] (h : d.Lock n b c k) (g : d.Good)
    (hx : x ∈ d.room) (hu : d.Thick u) :
    ExactPrice (d.Q + d.r) (k ⬝ᵥ d.P x u) :=
  (h.align g hx hu).exact_left (h.target g hu) g.positive_error

theorem inv_vec (d : Slit) (x) (k : CV) (i) :
    (d.inv x *ᵥ k) i = ∑ j, d.inv x i j * k j := rfl

theorem transverse_vec (d : Slit) (x) (b : Gen.V2 KC) (i) :
    (d.transverse x *ᵥ b) i = ∑ j, d.inv x (screen i) (screen j) * b j := rfl

theorem Lock.screened (h : d.Lock n b c k) (g : d.Good) (hx : x ∈ d.parent) (i) :
    Near (d.h/10) (-d.w) ((d.inv x *ᵥ k) (screen i)) (c * (d.transverse x *ᵥ b) i) := by
  rw [inv_vec, sum_axes, g.col hx, ite_eq_right (screen_ne_three _), zero_mul, zero_add,
    ← add_zero (c * _), transverse_vec, Finset.mul_sum]
  apply Near.add
  · refine Near.sum fun j _ => ?_
    rw [mul_left_comm c]
    exact ((Near.refl (g.price hx (screen i) (screen j))).mul
      (h.side_near g j)).mono (by price [])
  exact zero_right g (((g.cross hx i).mul h.last).mono (by price [g.fees]))

theorem Lock.tail (h : d.Lock n b c k) (g : d.Good) (hx : x ∈ d.parent) :
    Price (d.Q - d.w) ((d.inv x *ᵥ k) 3) := by
  rw [inv_vec, sum_axes]
  refine Price.add (.add ?_ (.sum ?_)) ?_
  · exact ((g.price hx 3 0).mul (h.long_near g).left).mono (by price [])
  · intro i _
    rw [← (g.symm hx).apply]
    exact ((g.cross hx i).mul (h.side_near g i).left).mono (by price [g.boost])
  · exact ((g.last hx).mul h.last).mono (by price [g.fees])

theorem Lock.inner {c' : KC} {l : CV} (h : d.Lock n b c k) (j : d.Lock n b c' l)
    (g : d.Good) (hx : x ∈ d.parent) :
    Near (d.h/10) (-d.w) (k ⬝ᵥ d.inv x *ᵥ l)
      (c * c' * Gen.stretch (d.transverse x) b) := by
  rw [dotProduct, sum_axes, ← add_zero (c*c' * _), ← zero_add (c*c' * _),
    Gen.stretch, dotProduct, Finset.mul_sum]
  refine Near.add (.add ?_ (.sum fun i _ => ?_)) ?_
  · have e : (d.inv x *ᵥ l) 0 = -l 3 := by simp [inv_vec, g.row hx]
    rw [e]
    exact zero_right g (((h.long_near g).left.mul j.last.neg).mono (by price [g.fees]))
  · rw [mul_mul_mul_comm c]
    exact ((h.side_near g i).mul (j.screened g hx i)).mono (by price [])
  · exact zero_right g ((h.last.mul (j.tail g hx)).mono (by price [g.fees]))

variable {i j : Note} {l : CV} {t : KC}

theorem divisor_scale (d : Slit) (h : i.vel z.1 = t • k) :
    d.divisor i z = 2 * (t * (k ⬝ᵥ d.P z.1 z.2)) := by
  rw [divisor, h, smul_dotProduct, smul_eq_mul]

private theorem double_scale (d : Slit) (ht : t ≠ 0)
    (hi : i.vel z.1 = t • k) (hj : j.vel z.1 = t • l)
    (hd : l ⬝ᵥ d.P z.1 z.2 ≠ 0) :
    d.double i j z =
      -(i.H z * j.H z * ((l ⬝ᵥ d.P z.1 z.2)⁻¹)^2 *
        (2⁻¹ * (k ⬝ᵥ d.inv z.1 *ᵥ l))) := by
  rw [double, key, divisor_scale d hj, hi, hj, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  field_simp

private theorem adjust_aux (r q c t g A B : KC)
    (hr : r ≠ 0) (hq : q ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    q^2 * -(r^2 * A * (r^2 * B) * ((c * (r*q) * t)⁻¹)^2 * (2⁻¹ * (-c * c * g))) =
      r^2 * (t⁻¹)^2 * (g / 2) * A * B := by
  field_simp

theorem Good.adjust [ArcTheory] (g : d.Good) (hz : z ∈ d.deck) {c' A B : KC} (ht : t ≠ 0)
    (hi : i.vel z.1 = t • k) (hj : j.vel z.1 = t • l)
    (hk : d.Lock n b c k) (hl : d.Lock n b c' l) (e : c = -c')
    (hiH : Near (d.h/10) (-d.h/100) (i.H z) (rho z.2^2 * A))
    (hjH : Near (d.h/10) (-d.h/100) (j.H z) (rho z.2^2 * B)) :
    Price (d.h/16) (d.q^2 * d.double i j z -
      rho z.2^2 * ((d.inc n b z.2)⁻¹)^2 *
        (Gen.stretch (d.transverse z.1) b / 2) * A * B) := by
  have hx := g.room hz.1
  have hu : d.Thick z.2 := hz.2
  rw [double_scale d ht hi hj (hl.exact g hz.1 hu).ne_zero]
  have inn := (Near.refl (show Price 0 (2⁻¹ : KC) by zprice [])).mul (hk.inner hl g hx)
  have den := ((hl.align g hz.1 hu).inv (hl.target g hu) g.positive_error).sq
  have er := ((Near.refl g.displacement.price).sq.mul
    ((((hiH.mul hjH).mul den).mul inn).neg)).err
  rw [Slit.target, e, adjust_aux _ _ _ _ _ _ _ hu.radial.ne_zero g.displacement.ne_zero
    hl.coefficient.ne_zero (inc_exact hl.node hl.slope hu).ne_zero] at er
  exact er.mono (by price [g.fees])

theorem Good.regular_shift (g : d.Good) (hx : x ∈ d.room) (hu : d.Thick u)
    (hk : Price (-d.h/100) k) :
    Price (d.Q - d.h/10) (k ⬝ᵥ d.P x u - k 0 * rho u) := by
  have hv := g.room hx
  rw [dotProduct, sum_axes, g.long hv, add_assoc, add_sub_cancel_left]
  apply Price.add
  · exact .sum fun i _ =>
      ((hk.apply _).mul (g.side hv (g.qScale hu) i)).mono (by price [g.fees])
  exact ((hk.apply _).mul (g.tip hv hu)).mono (by price [g.fees])

theorem Good.regular (g : d.Good) (hx : x ∈ d.room) (hu : d.Thick u)
    (hk : Price (-d.h/100) k) (hl : ExactPrice p (k 0)) (hp : p ≤ d.h/10) :
    ExactPrice (p + d.r) (k ⬝ᵥ d.P x u) := by
  zprice [g.regular_shift hx hu hk, hl.mul hu.radial, g.fees, hp]

theorem Good.hol_divisor (g : d.Good) (hv : Hol (fun z => i.vel z.1) d.deck) :
    Hol (d.divisor i) d.deck :=
  (Hol.const _).mul (hv.dotZ g.P)

theorem Good.on_key [ArcTheory] (g : d.Good) (hv : Hol (fun z => i.vel z.1) d.deck)
    (hex : ∀ z ∈ d.deck, ExactPrice p (d.divisor i z)) :
    On d.deck (-p) (d.key i) :=
  ⟨(g.hol_divisor hv).inv hex, fun hz => (hex _ hz).inv.price⟩

end Slit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole
