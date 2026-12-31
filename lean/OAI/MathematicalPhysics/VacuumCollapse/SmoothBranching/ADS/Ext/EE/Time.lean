module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Coeff

/-!
# Time-dependent fields

Variations of the curvature expressions along one-parameter families. See also
`first_variation` in `Geometry`, giving the action variation in terms of
the density up to a total divergence (cf. F Sec. A3).

* `Spot.niceJoint_*`: joint regularity.
* `Spot.dot_*`: differentiating in time gives linearized expressions.
* `Dot` for working directly on scalar families: a statement about value and
  time derivative at some time. In particular, for any of our curvature
  polynomials evaluated in dual numbers one can relate to a polynomial on
  input families. E.g., `(Dot.rel t).density_pi`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

open Filter Cal
open scoped DualNumber

/-! ## Varying Λ -/

section

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
variable (Λ dΛ μ : R) (g u : Matrix ι ι R)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)

theorem einstein_duo' :
    einstein (duo Λ dΛ) (duoM g h) (duoM u (linInv u h)) (fun i => duoM (dg i) (dh i))
      (fun i j => duoM (ddg i j) (ddh i j)) =
      duoM (einstein Λ g u dg ddg) (linEinstein Λ g u dg ddg h dh ddh + dΛ • g) := by
  rw [einstein, ricci_duo, scalar_duo, half_duo, duo_mul, zero_mul, add_zero, duo_sub,
    duoM_smul, duoM_add, sub_smul dΛ, sub_eq_add_neg (dΛ • g), add_comm (dΛ • g),
    ← add_assoc, ← add_assoc, ← sub_eq_add_neg]
  rfl

theorem density_duo' [DecidableEq ι] (e : u * g = 1) :
    density (duo Λ dΛ) (duo μ (linVol μ u h)) (duoM g h) (duoM u (linInv u h))
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      duoM (density Λ μ g u dg ddg)
        (linDensity Λ μ g u dg ddg h dh ddh + (2 * μ * dΛ) • u) := by
  have eg : raise u g = u := by rw [raise, e, one_mul]
  have step (t s : Matrix ι ι R) :
      linRaise u h t (s + dΛ • g) = linRaise u h t s + dΛ • u := by
    rw [linRaise, raise_add, raise_smul, eg, add_right_comm _ (dΛ • u), add_right_comm]
    rfl
  rw [density, einstein_duo', raise_duo, step, two_duo, duo_mul, zero_mul, add_zero,
    duoM_smul, smul_add, smul_smul, add_right_comm]
  rfl

theorem lagr_duo' :
    lagr (duo Λ dΛ) (duo μ (linVol μ u h)) (duoM u (linInv u h))
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      duo (lagr Λ μ u dg ddg) (linLagr Λ μ u dg ddg h dh ddh + 4 * μ * dΛ) := by
  rw [lagr, scalar_duo, two_duo]
  simp only [duo_neg, neg_zero, duo_mul, zero_mul, add_zero, duo_sub]
  unfold linLagr lagr
  refine congrArg (duo _) ?_
  ring

end

variable {ι κ F E : Type} [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E]
variable [Laws F E] {t : F}

/-! ## The time derivative relation -/

/-- `z` records value and derivative of `f` at `t`. -/
structure Dot (t : F) (z : E[ε]) (f : F → E) : Prop where
  nice : niceAt f t
  value : f t = z.fst
  deriv : dot f t = z.snd

omit [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Laws F E] in
theorem dot_dot {f : F → E} (hf : niceAt f t) : Dot t (duo (f t) (dot f t)) f :=
  ⟨hf, rfl, rfl⟩

namespace Dot

variable {f g : F → E} {z w : E[ε]}

theorem const (c : E) : Dot t (duo c 0) (fun _ => c) :=
  ⟨.const c, rfl, dot_const _⟩

theorem add (hf : Dot t z f) (hg : Dot t w g) : Dot t (z + w) (fun s => f s + g s) :=
  ⟨hf.nice.add hg.nice, congrArg₂ _ hf.value hg.value,
    (dot_add hf.nice hg.nice).trans (congrArg₂ _ hf.deriv hg.deriv)⟩

theorem neg (hf : Dot t z f) : Dot t (-z) (fun s => -f s) :=
  ⟨hf.nice.neg, congrArg _ hf.value, (dot_neg hf.nice).trans (congrArg _ hf.deriv)⟩

theorem mul (hf : Dot t z f) (hg : Dot t w g) : Dot t (z * w) (fun s => f s * g s) :=
  ⟨hf.nice.mul hg.nice, congrArg₂ _ hf.value hg.value, by
    rw [dot_mul hf.nice hg.nice, hf.value, hg.value, hf.deriv, hg.deriv, add_comm]; rfl⟩

theorem eq [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : Dot t z f) (hg : Dot t w g) (e : f =ᶠ[hoodAt t] g) : z = w := by
  ext
  · rw [← hf.value, ← hg.value]; exact hoodAt_self (p := fun s => f s = g s) e
  · rw [← hf.deriv, ← hg.deriv]; exact dot_congr hf.nice e

variable [Algebra ℚ E]

def rel (t : F) : Rel E[ε] (F → E) where
  r _ := Dot t
  mono h _ := h
  add h k := Dot.add h k
  mul h k := Dot.mul h k
  neg h := Dot.neg h
  zero := const 0
  one := const 1
  half := const half

theorem twelfths : (rel (E := E) t).Twelfths :=
  const _

theorem rel_of_dot (hf : Dot t z f) : (rel t).r 0 z f :=
  hf

theorem relM {m : F → Matrix ι κ E} (hm : niceAtM m t) :
    (rel t).mat_pi 0 (duoM (m t) (dotM m t)) m :=
  fun i j => dot_dot (hm i j)

theorem det [Fintype ι] [DecidableEq ι] {m : F → Matrix ι ι E} (hm : niceAtM m t) :
    Dot t (duoM (m t) (dotM m t)).det (fun s => (m s).det) :=
  (rel t).det_pi (relM hm)

end Dot

variable [Fintype ι] [DecidableEq ι]

theorem dot_det [Algebra ℚ E] {m : F → Matrix ι ι E} (hm : niceAtM m t) (hn : (m t).det ≠ 0) :
    dot (fun s => (m s).det) t = (m t).det * ((m t)⁻¹ * dotM m t).trace := by
  rw [(Dot.det hm).deriv, det_duoM hn.isUnit]
  rfl

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

section Volume

variable [Algebra ℚ E] {m : F → Matrix ι ι E} {f : F → E}

theorem dot_of_sq_mul_det {c : E} (hc : c ≠ 0) (hm : niceAtM m t) (hg : IsMetric (m t))
    (hf : niceAt f t) (e : ∀ᶠ s in hoodAt t, (f s)^2 = c * (m s).det) :
    dot f t = linVol (f t) (m t)⁻¹ (dotM m t) := by
  have he : (f t)^2 = c * (m t).det := hoodAt_self (t := t) e
  have hn : IsUnit (f t) := by
    apply isUnit_of_mul_isUnit_left (y := f t)
    rw [← sq, he]
    exact hc.isUnit.mul hg.isUnit_det
  apply eq_linVol_of_duo_sq (c := c) hg hn
  rw [sq]
  refine ((dot_dot hf).mul (dot_dot hf)).eq ((Dot.const c).mul (Dot.det hm)) ?_
  exact e.mono fun _ hs => (sq _).symm.trans hs

theorem dot_of_sq_neg_det (hm : niceAtM m t) (hg : IsMetric (m t)) (hf : niceAt f t)
    (e : ∀ᶠ s in hoodAt t, (f s)^2 = -(m s).det) :
    dot f t = linVol (f t) (m t)⁻¹ (dotM m t) :=
  dot_of_sq_mul_det (neg_ne_zero.mpr one_ne_zero) hm hg hf
    (e.mono fun _ hs => hs.trans (neg_one_mul _).symm)

end Volume

variable [Laws F F]

theorem dot_rt_det [Algebra ℚ F] {m : F → Matrix ι ι F} (hm : niceAtM m t) (hg : IsMetric (m t)) :
    dot (fun s => rt (m s).det) t = linVol (rt (m t).det) (m t)⁻¹ (dotM m t) := by
  have hn := hg.isUnit_det.ne_zero
  have e : dot (fun s => rt (m s).det) t =
      rt (m t).det * dot (fun s => (m s).det) t / (2 * (m t).det) :=
    D_rt hm.det.toNice hn ()
  rw [e, dot_det hm hn, div_eq_iff (mul_ne_zero two_ne_zero hn), linVol, hg.pair_inv]
  nth_rw 1 [← one_mul (rt _), ← two_mul_half (R := F)]
  ring

namespace Spot

variable {x : ι → F}

section Real

variable {g : F → (ι → F) → Matrix ι ι F}

theorem niceJoint_vol (hg : niceJointM g t x) (hn : (g t x).det ≠ 0) :
    niceJoint (fun s => vol (g s)) t x :=
  nice_rt (niceM.det (f := joint g) hg) hn

theorem dot_vol [Algebra ℚ F] (hg : niceJointM g t x) (hm : IsMetric (g t x)) :
    dot (fun s => vol (g s) x) t =
      linVol (vol (g t) x) (g t x)⁻¹ (dotM (fun s => g s x) t) :=
  dot_rt_det hg.time hm

end Real

/-! ## Time and space derivatives -/

section

variable {α : Type} {g : F → (ι → F) → Matrix κ α E}
variable {X : F → (ι → F) → κ → E}

theorem niceJoint_dv (hX : niceJointV X t x) (i : ι) :
    niceJointV (fun s y => dv (X s) y i) t x :=
  fun j => (hX j).diff i

theorem dot_dv (hX : niceJointV X t x) (i : ι) :
    dotV (fun s => dv (X s) x i) t = dv (fun y => dotV (fun s => X s y) t) x i :=
  funext fun j => dot_D (hX j) i

theorem niceJoint_dm (hg : niceJointM g t x) (i : ι) :
    niceJointM (fun s y => dm (g s) y i) t x :=
  fun j k => (hg j k).diff i

theorem dot_dm (hg : niceJointM g t x) (i : ι) :
    dotM (fun s => dm (g s) x i) t = dm (fun y => dotM (fun s => g s y) t) x i :=
  Matrix.ext fun j k => dot_D (hg j k) i

theorem niceJoint_ddm (hg : niceJointM g t x) (i j : ι) :
    niceJointM (fun s y => ddm (g s) y i j) t x :=
  niceJoint_dm (niceJoint_dm hg j) i

theorem dot_D_D {f : F → (ι → F) → E} (hf : niceJoint f t x) (i j : ι) :
    dot (fun s => D i (D j (f s)) x) t = D i (D j (fun y => dot (fun s => f s y) t)) x := by
  refine (dot_D (hf.diff j) i).trans (D_congr (hf.diff j).diffTime.space ?_ i)
  exact (hoodJoint_space.eventually hf.eventually).mono fun _ h => dot_D h j

theorem dot_ddm (hg : niceJointM g t x) (i j : ι) :
    dotM (fun s => ddm (g s) x i j) t = ddm (fun y => dotM (fun s => g s y) t) x i j :=
  Matrix.ext fun k l => dot_D_D (hg k l) i j

end

/-! ## Curvature derivatives -/

variable [Algebra ℚ E] {Λ : F → E} {μ : F → (ι → F) → E}
variable {g h : F → (ι → F) → Matrix ι ι E}

section

private theorem relInv (hg : niceJointM g t x) (hn : (g t x).det ≠ 0) :
    (Dot.rel t).mat_pi 0
      (duoM (g t x)⁻¹ (linInv (g t x)⁻¹ (dotM (fun s => g s x) t)))
      (fun s => (g s x)⁻¹) := by
  have H := Dot.relM (hg.time.inv hn)
  rw [dotM_inv hg.time hn] at H
  exact H

private theorem relDm (hg : niceJointM g t x) (i : ι) :
    (Dot.rel t).mat_pi 0
      (duoM (dm (g t) x i) (dm (fun y => dotM (fun s => g s y) t) x i))
      (fun s => dm (g s) x i) := by
  rw [← dot_dm hg]
  exact Dot.relM (niceJoint_dm hg i).time

private theorem relDdm (hg : niceJointM g t x) (i j : ι) :
    (Dot.rel t).mat_pi 0
      (duoM (ddm (g t) x i j) (ddm (fun y => dotM (fun s => g s y) t) x i j))
      (fun s => ddm (g s) x i j) := by
  rw [← dot_ddm hg]
  exact Dot.relM (niceJoint_ddm hg i j).time

variable (hΛ : niceAt Λ t) (hg : niceJointM g t x) (hn : (g t x).det ≠ 0)
variable (hμ : niceAt (fun s => μ s x) t)
variable (e : dot (fun s => μ s x) t = linVol (μ t x) (g t x)⁻¹ (dotM (fun s => g s x) t))

include hg hn

include hΛ hμ e in
theorem dot_density' :
    dotM (fun s => density (Λ s) (μ s) (g s) x) t =
      linDensity (Λ t) (μ t) (g t) (fun y => dotM (fun s => g s y) t) x +
        (2 * μ t x * dot Λ t) • (g t x)⁻¹ := by
  have H := (Dot.rel t).density_pi (dot_dot hΛ).rel_of_dot (dot_dot hμ).rel_of_dot
    (Dot.relM hg.time) (relInv hg hn) (relDm hg) (relDdm hg)
  rw [e, density_duo' (e := Matrix.nonsing_inv_mul _ hn.isUnit)] at H
  exact Matrix.ext fun i j => Dot.deriv (H i j)

include hμ e in
theorem dot_density (Λ : E) :
    dotM (fun s => density Λ (μ s) (g s) x) t =
      linDensity Λ (μ t) (g t) (fun y => dotM (fun s => g s y) t) x := by
  rw [dot_density' (.const Λ) hg hn hμ e, dot_const, mul_zero, zero_smul, add_zero]

include hΛ hμ e in
theorem dot_lagr' :
    dot (fun s => lagr (Λ s) (μ s) (g s) x) t =
      linLagr (Λ t) (μ t) (g t) (fun y => dotM (fun s => g s y) t) x +
        4 * μ t x * dot Λ t := by
  have H := (Dot.rel t).lagr_pi (dot_dot hΛ).rel_of_dot (dot_dot hμ).rel_of_dot
    (relInv hg hn) (relDm hg) (relDdm hg)
  rw [e, lagr_duo'] at H
  exact Dot.deriv H

include hμ e in
theorem dot_lagr (Λ : E) :
    dot (fun s => lagr Λ (μ s) (g s) x) t =
      linLagr Λ (μ t) (g t) (fun y => dotM (fun s => g s y) t) x := by
  rw [dot_lagr' (.const Λ) hg hn hμ e, dot_const, mul_zero, add_zero]

include hΛ in
theorem dot_einstein' :
    dotM (fun s => einstein (Λ s) (g s) x) t =
      linEinstein (Λ t) (g t) (fun y => dotM (fun s => g s y) t) x + dot Λ t • g t x := by
  have H := (Dot.rel t).einstein_pi (dot_dot hΛ).rel_of_dot
    (Dot.relM hg.time) (relInv hg hn) (relDm hg) (relDdm hg)
  rw [einstein_duo'] at H
  exact Matrix.ext fun i j => Dot.deriv (H i j)

theorem dot_einstein (Λ : E) :
    dotM (fun s => einstein Λ (g s) x) t =
      linEinstein Λ (g t) (fun y => dotM (fun s => g s y) t) x := by
  rw [dot_einstein' (.const Λ) hg hn, dot_const, zero_smul, add_zero]

theorem dot_christ (i j k : ι) :
    dot (fun s => christ (g s) x i j k) t =
      linChrist (g t) (fun y => dotM (fun s => g s y) t) x i j k := by
  have H := (Dot.rel t).christ_pi (relInv hg hn) (relDm hg) i j k
  rw [christ_duo] at H
  exact Dot.deriv H

theorem dot_dChrist (i j k l : ι) :
    dot (fun s => dChrist (g s) x i j k l) t =
      linDChrist (g t) (fun y => dotM (fun s => g s y) t) x i j k l := by
  have H := (Dot.rel t).dChrist_pi (relInv hg hn) (relDm hg) (relDdm hg) i j k l
  rw [dChrist_duo] at H
  exact Dot.deriv H

theorem dot_riemannUp (i j k l : ι) :
    dot (fun s => riemannUp (g s) x i j k l) t =
      linRiemannUp (g t) (fun y => dotM (fun s => g s y) t) x i j k l := by
  have H := (Dot.rel t).riemannUp_pi (relInv hg hn) (relDm hg) (relDdm hg) i j k l
  rw [riemannUp_duo] at H
  exact Dot.deriv H

theorem dot_riemann (i j k l : ι) :
    dot (fun s => riemann (g s) x i j k l) t =
      linRiemann (g t) (fun y => dotM (fun s => g s y) t) x i j k l := by
  have H := (Dot.rel t).riemann_pi (Dot.relM hg.time)
    (relInv hg hn) (relDm hg) (relDdm hg) i j k l
  rw [riemann_duo] at H
  exact Dot.deriv H

theorem dot_ricci :
    dotM (fun s => ricci (g s) x) t =
      linRicci (g t) (fun y => dotM (fun s => g s y) t) x := by
  have H := (Dot.rel t).ricci_pi (relInv hg hn) (relDm hg) (relDdm hg)
  rw [ricci_duo] at H
  exact Matrix.ext fun i j => Dot.deriv (H i j)

theorem dot_scalar :
    dot (fun s => scalar (g s) x) t =
      linScalar (g t) (fun y => dotM (fun s => g s y) t) x := by
  have H := (Dot.rel t).scalar_pi (relInv hg hn) (relDm hg) (relDdm hg)
  rw [scalar_duo] at H
  exact Dot.deriv H

theorem dot_weyl (i j k l : ι) :
    dot (fun s => weyl (g s) x i j k l) t =
      linWeyl (g t) (fun y => dotM (fun s => g s y) t) x i j k l := by
  have H := (Dot.rel t).weyl_pi Dot.twelfths (Dot.relM hg.time)
    (relInv hg hn) (relDm hg) (relDdm hg) i j k l
  rw [weyl_duo] at H
  exact Dot.deriv H

theorem dot_schouten :
    dotM (fun s => schouten (g s) x) t =
      linSchouten (g t) (fun y => dotM (fun s => g s y) t) x := by
  have H := (Dot.rel t).schouten_pi Dot.twelfths (Dot.relM hg.time)
    (relInv hg hn) (relDm hg) (relDdm hg)
  rw [schouten_duo] at H
  exact Matrix.ext fun i j => Dot.deriv (H i j)

end

/-! ## Regularity in joint variables -/

section

/-- Relation just for regularity, ignoring the left argument. -/
def niceRel (x : ι → F) : Rel E ((ι → F) → E) where
  r _ _ f := nice f x
  mono h _ := h
  add h k := Spots.nice.add h k
  mul h k := Spots.nice.mul h k
  neg h := Spots.nice.neg h
  zero := nice_const 0
  one := nice_const 1
  half := nice_const half

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] in
theorem niceRel_twelfths : (niceRel (E := E) x).Twelfths :=
  nice_const _

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] in
private theorem relScalar (hμ : niceJoint μ t x) :
    (niceRel (stamp t x)).r 0 0 (joint μ) :=
  hμ

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] in
private theorem relMat (hg : niceJointM g t x) :
    (niceRel (stamp t x)).mat_pi 0 0 (joint g) :=
  hg

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] in
private theorem relUpper (hg : niceJointM g t x) (hn : (g t x).det ≠ 0) :
    (niceRel (stamp t x)).mat_pi 0 0 (fun u => (joint g u)⁻¹) :=
  niceM.inv hg hn

private theorem relD (hg : niceJointM g t x) (i : ι) :
    (niceRel (stamp t x)).mat_pi 0 0
      (fun u => dm (g (u none)) (rest u) i) :=
  niceJoint_dm hg i

private theorem relDD (hg : niceJointM g t x) (i j : ι) :
    (niceRel (stamp t x)).mat_pi 0 0
      (fun u => ddm (g (u none)) (rest u) i j) :=
  niceJoint_ddm hg i j

variable (hΛ : niceAt Λ t) (hg : niceJointM g t x) (hn : (g t x).det ≠ 0)
variable (hμ : niceJoint μ t x) (hh : niceJointM h t x)

include hg hn

include hΛ hμ in
theorem niceJoint_density :
    niceJointM (fun s => density (Λ s) (μ s) (g s)) t x :=
  (niceRel _).density_pi (relScalar hΛ.toJoint) (relScalar hμ)
    (relMat hg) (relUpper hg hn) (relD hg) (relDD hg)

theorem niceJoint_christ (i j k : ι) :
    niceJoint (fun s y => christ (g s) y i j k) t x :=
  (niceRel _).christ_pi (relUpper hg hn) (relD hg) i j k

theorem niceJoint_dChrist (i j k l : ι) :
    niceJoint (fun s y => dChrist (g s) y i j k l) t x :=
  (niceRel _).dChrist_pi (relUpper hg hn) (relD hg) (relDD hg) i j k l

theorem niceJoint_riemannUp (i j k l : ι) :
    niceJoint (fun s y => riemannUp (g s) y i j k l) t x :=
  (niceRel _).riemannUp_pi (relUpper hg hn) (relD hg) (relDD hg) i j k l

theorem niceJoint_riemann (i j k l : ι) :
    niceJoint (fun s y => riemann (g s) y i j k l) t x :=
  (niceRel _).riemann_pi (relMat hg) (relUpper hg hn) (relD hg) (relDD hg) i j k l

theorem niceJoint_ricci :
    niceJointM (fun s => ricci (g s)) t x :=
  (niceRel _).ricci_pi (relUpper hg hn) (relD hg) (relDD hg)

theorem niceJoint_scalar :
    niceJoint (fun s => scalar (g s)) t x :=
  (niceRel _).scalar_pi (relUpper hg hn) (relD hg) (relDD hg)

theorem niceJoint_weyl (i j k l : ι) :
    niceJoint (fun s y => weyl (g s) y i j k l) t x :=
  (niceRel _).weyl_pi niceRel_twelfths (relMat hg) (relUpper hg hn) (relD hg) (relDD hg) i j k l

theorem niceJoint_schouten :
    niceJointM (fun s => schouten (g s)) t x :=
  (niceRel _).schouten_pi niceRel_twelfths (relMat hg) (relUpper hg hn) (relD hg) (relDD hg)

include hΛ hμ in
theorem niceJoint_lagr :
    niceJoint (fun s => lagr (Λ s) (μ s) (g s)) t x :=
  (niceRel _).lagr_pi (relScalar hΛ.toJoint) (relScalar hμ) (relUpper hg hn) (relD hg) (relDD hg)

include hΛ in
theorem niceJoint_einstein :
    niceJointM (fun s => einstein (Λ s) (g s)) t x :=
  (niceRel _).einstein_pi (relScalar hΛ.toJoint) (relMat hg) (relUpper hg hn) (relD hg) (relDD hg)

include hh in
theorem niceJoint_linChrist (i j k : ι) :
    niceJoint (fun s y => linChrist (g s) (h s) y i j k) t x :=
  (niceRel _).linChrist_pi (relUpper hg hn) (relD hg) (relMat hh) (relD hh) i j k

include hh in
theorem niceJoint_linDChrist (i j k l : ι) :
    niceJoint (fun s y => linDChrist (g s) (h s) y i j k l) t x :=
  (niceRel _).linDChrist_pi (relUpper hg hn) (relD hg) (relDD hg) (relMat hh) (relD hh)
    (relDD hh) i j k l

include hh in
theorem niceJoint_linRiemannUp (i j k l : ι) :
    niceJoint (fun s y => linRiemannUp (g s) (h s) y i j k l) t x :=
  (niceRel _).linRiemannUp_pi (relUpper hg hn) (relD hg) (relDD hg) (relMat hh) (relD hh)
    (relDD hh) i j k l

include hh in
theorem niceJoint_linRiemann (i j k l : ι) :
    niceJoint (fun s y => linRiemann (g s) (h s) y i j k l) t x :=
  (niceRel _).linRiemann_pi (relMat hg) (relUpper hg hn) (relD hg) (relDD hg) (relMat hh)
    (relD hh) (relDD hh) i j k l

include hh in
theorem niceJoint_linRicci :
    niceJointM (fun s => linRicci (g s) (h s)) t x :=
  (niceRel _).linRicci_pi (relUpper hg hn) (relD hg) (relDD hg) (relMat hh) (relD hh) (relDD hh)

include hh in
theorem niceJoint_linScalar :
    niceJoint (fun s => linScalar (g s) (h s)) t x :=
  (niceRel _).linScalar_pi (relUpper hg hn) (relD hg) (relDD hg) (relMat hh) (relD hh) (relDD hh)

include hh in
theorem niceJoint_linWeyl (i j k l : ι) :
    niceJoint (fun s y => linWeyl (g s) (h s) y i j k l) t x :=
  (niceRel _).linWeyl_pi niceRel_twelfths (relMat hg) (relUpper hg hn) (relD hg) (relDD hg)
    (relMat hh) (relD hh) (relDD hh) i j k l

include hh in
theorem niceJoint_linSchouten :
    niceJointM (fun s => linSchouten (g s) (h s)) t x :=
  (niceRel _).linSchouten_pi niceRel_twelfths (relMat hg) (relUpper hg hn) (relD hg) (relDD hg)
    (relMat hh) (relD hh) (relDD hh)

include hΛ hμ hh in
theorem niceJoint_linDensity :
    niceJointM (fun s => linDensity (Λ s) (μ s) (g s) (h s)) t x :=
  (niceRel _).linDensity_pi (relScalar hΛ.toJoint) (relScalar hμ) (relMat hg) (relUpper hg hn)
    (relD hg) (relDD hg) (relMat hh) (relD hh) (relDD hh)

include hΛ hμ hh in
theorem niceJoint_linLagr :
    niceJoint (fun s => linLagr (Λ s) (μ s) (g s) (h s)) t x :=
  (niceRel _).linLagr_pi (relScalar hΛ.toJoint) (relScalar hμ) (relUpper hg hn) (relD hg) (relDD hg)
    (relMat hh) (relD hh) (relDD hh)

include hΛ hh in
theorem niceJoint_linEinstein :
    niceJointM (fun s => linEinstein (Λ s) (g s) (h s)) t x :=
  (niceRel _).linEinstein_pi (relScalar hΛ.toJoint) (relMat hg) (relUpper hg hn) (relD hg)
    (relDD hg) (relMat hh) (relD hh) (relDD hh)

include hμ hh in
theorem niceJoint_boundary :
    niceJointV (fun s => boundary (μ s) (g s) (h s)) t x :=
  (niceRel _).boundary_pi (relScalar hμ) (relUpper hg hn) (relD hg) (relMat hh) (relD hh)

end

end Spot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
