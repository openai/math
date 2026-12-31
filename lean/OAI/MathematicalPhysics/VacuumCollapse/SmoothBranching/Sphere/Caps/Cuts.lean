module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Pipeline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Cut calculus for the caps

Matching of the null gauges on the cut is invariant under reparametrizing
both cuts together. And it suffices for matching the resulting DN metric
jets and gas regardless of how the gauges are extended into the cap.
We also have Hawking mass monotonicity and positivity on a cut. And we
prepare to join two charts in vacuum: matching Killing Jacobians on
the cut lets us use uniqueness up a vacuum null ray from it (divider);
the trace we have to give on that ray as input for the Scri problem
can come from a matched vacuum exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped RealArith

open Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-- Radial parameterization of the bottom. -/
def diag (t : ℝ) := (-t, t)

lemma hasDerivAt_diag (t) : HasDerivAt diag (-1, 1) t :=
  (hasDerivAt_id' t).neg.prodMk (hasDerivAt_id' t)

lemma chain_diag {f : ℝ × ℝ → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ f (diag t)) :
    HasDerivAt (f ∘ diag) (dv f (diag t) - du f (diag t)) t := by
  have d := h.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_diag t)
  rwa [show ((-1, 1) : ℝ × ℝ) = (0, 1) - (1, 0) by ext <;> simp, map_sub] at d

namespace Cut

variable (J : Cut) (p : Pulse)

def area (t : ℝ) := p.R (J.coords t)

/-- Normalization of the retarded coordinate in Schwarzschild. -/
def jac (t : ℝ) := -J.d p t / (deriv J.s t * (p.P (J.coords t) * J.area p t))

/-- Good cut point with physical Pulse. -/
structure Point (n : ℕ) (t : ℝ) : Prop where
  cd_s : ContDiffAt ℝ n J.s t
  cd_y : ContDiffAt ℝ n J.y t
  pos : 0 < J.d p t
  physical : Physical p n (J.coords t)
  positive : p.Positive (J.coords t)

/-- Oriented outward. -/
structure State (n : ℕ) (t : ℝ) : Prop extends J.Point p n t where
  neg : deriv J.s t < 0

/-- Lens attachment along a cut. -/
def Holds (n : ℕ) (F : DN) (t : ℝ) : Prop :=
  ∃ Y mass,
    (Lens.mk p mass J.s Y).Presents n F (diag t) ∧ Y ∘ diag =ᶠ[𝓝 t] J.y

variable {J p} {K : Cut} {q : Pulse} {F G : DN} {t : ℝ} {n N : ℕ}

lemma held {a L : ℝ} (h : J.Bottom p n a L F)
    (ht : t ∈ Icc a L) (hp : 0 < t) :
    J.Holds p.physical n F t := by
  obtain ⟨Y, hY, _⟩ := h
  exact ⟨Y, _, hY t ht hp⟩

namespace Holds

variable (h : J.Holds p n F t)
include h

lemma eventually : ∀ᶠ u in 𝓝 t, J.Holds p n F u := by
  obtain ⟨_, _, w, e⟩ := h
  exact (((hasDerivAt_diag t).continuousAt.eventually w.eventually).and
    e.eventuallyEq_nhds).mono fun _ hu => ⟨_, _, hu⟩

lemma area : F.ρ (diag t) = J.area p t := by
  obtain ⟨Y, _, w, e⟩ := h
  refine (DN.eq_ρ w.eq).eq_of_nhds.trans ?_
  exact congrArg (fun y => p.R (J.s t, y)) e.eq_of_nhds

lemma φ (v) : F.φ (diag t) v = p.f (J.coords t) (-2 * v / deriv J.s t) := by
  obtain ⟨Y, _, w, e⟩ := h
  rw [(DN.eq_φ w.eq).eq_of_nhds]
  exact congrArg (fun y => p.f (J.s t, y) (-2 * v / deriv J.s t)) e.eq_of_nhds

lemma lapse (hn : n ≠ 0) : F.h (diag t) = J.d p t := by
  obtain ⟨Y, mass, w, e⟩ := h
  let W : Lens := ⟨p, mass, J.s, Y⟩
  have hc : W.coords (diag t) = J.coords t :=
    congrArg (Prod.mk (J.s t)) e.eq_of_nhds
  have dy := chain_diag (w.good.cd_y.differentiableAt (by exact_mod_cast hn))
  have eq := (dy.congr_of_eventuallyEq e.symm).deriv
  change deriv J.y t = dv W.y (diag t) - du W.y (diag t) at eq
  have v : dv W.y (diag t) = p.q (J.coords t) * deriv J.s t := by
    rw [← hc]
    exact w.good.flow
  rw [(DN.eq_h w.eq).eq_of_nhds, d, eq, v]
  change deriv J.s t * du W.y (diag t) = _
  rarith

lemma area_derivatives (hn : n ≠ 0) (ne : J.area p t ≠ 0) :
    dv F.ρ (diag t) = deriv J.s t * (p.P (J.coords t) * J.area p t) ∧
    deriv J.s t * du F.ρ (diag t) = J.d p t * (-p.l (J.coords t) * J.area p t) := by
  have r := h.area
  have d := h.lapse hn
  obtain ⟨Y, mass, w, e⟩ := h
  let W : Lens := ⟨p, mass, J.s, Y⟩
  have hc : W.coords (diag t) = J.coords t :=
    congrArg (Prod.mk (J.s t)) e.eq_of_nhds
  have eF : F =ᶠ[𝓝 (diag t)] W.dn := w.eq
  rw [(DN.eq_ρ eF).eq_of_nhds] at r
  rw [(DN.eq_h eF).eq_of_nhds] at d
  rw [← r] at ne ⊢
  rw [dv_congr (DN.eq_ρ eF), du_congr (DN.eq_ρ eF), ← hc, ← d]
  exact ⟨w.good.dv_ρ hn ne, congrArg _ (w.good.du_ρ hn ne) |>.trans (mul_assoc ..).symm⟩

lemma jac (hn : n ≠ 0) (ne : J.area p t ≠ 0) : F.jac (diag t) = J.jac p t := by
  rw [DN.jac, (h.area_derivatives hn ne).1, h.lapse hn, Cut.jac]

lemma dv_h (hn : 2 ≤ n) :
    dv F.h (diag t) = J.gain p t * J.d p t := by
  have d := h.lapse (by omega)
  obtain ⟨Y, mass, w, e⟩ := h
  rw [dv_congr (DN.eq_h w.eq), Lens.dv_h w.2 hn, ← (DN.eq_h w.eq).eq_of_nhds, d,
    gain, Lens.gain]
  simp only [Lens.coords, coords, show Y (diag t) = J.y t from e.eq_of_nhds]
  rfl

lemma deriv_d (hn : 2 ≤ n) :
    deriv (J.d p) t = dv F.h (diag t) - du F.h (diag t) := by
  have e : F.h ∘ diag =ᶠ[𝓝 t] J.d p := h.eventually.mono fun _ hx => hx.lapse (by omega)
  obtain ⟨_, _, w, _⟩ := h
  rw [← e.deriv_eq]
  exact (chain_diag ((w.cd_h (k := 1) hn).differentiableAt (by decide))).deriv

lemma pos (hn : n ≠ 0) : 0 < J.d p t := by
  rw [← h.lapse hn]
  obtain ⟨_, _, w, _⟩ := h
  rw [(DN.eq_h w.eq).eq_of_nhds]
  exact w.good.pos

lemma neg : deriv J.s t < 0 := by
  obtain ⟨_, _, w, _⟩ := h
  exact w.good.neg

lemma dn_match (hn : 2 ≤ n) (h' : K.Holds q n G t)
    (ne : J.area p t ≠ 0) (m : J.Match p K q t) (m' : K.Match q J p t) :
    F.Match G (diag t) := by
  have n0 : n ≠ 0 := by omega
  have ea : J.area p t = K.area q t := m.area
  have ne' : K.area q t ≠ 0 := ea ▸ ne
  constructor
  · rw [h.lapse n0, h'.lapse n0, m.d_eq]
  · rw [h.area, h'.area, ea]
  · have eq := (eq_div_iff (h'.pos n0).ne').mp m'.gain
    rw [h'.deriv_d hn, h'.dv_h hn] at eq
    rw [h.dv_h hn, m.d_eq]
    rarith [eq]
  · rw [(h.area_derivatives n0 ne).1, ea]
    apply mul_left_cancel₀ h'.neg.ne
    have e := (h'.area_derivatives n0 ne').2
    rw [m'.d_eq] at e
    rarith [e, m.expansion * K.area q t]
  · intro v hv
    have pos : 0 < -2 * v / deriv J.s t := div_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (by norm_num) hv) h.neg
    rw [h.φ, h'.φ, m.gas _ pos, h.lapse n0]
    congr 1
    field_simp [h.neg.ne, h'.neg.ne]

end Holds

namespace Point

variable (h : J.Point p n t)
include h

lemma cd : ContDiffAt ℝ n J.coords t := h.cd_s.prodMk h.cd_y

lemma cd_area : ContDiffAt ℝ n (J.area p) t :=
  h.physical.cd_R.comp t h.cd

lemma area_pos : 0 < J.area p t := h.positive.R_pos

lemma slope_ne : deriv J.s t ≠ 0 :=
  (mul_ne_zero_iff.mp (show deriv J.s t * _ ≠ 0 from h.pos.ne')).1

lemma dv_ne : deriv J.s t * (p.P (J.coords t) * J.area p t) ≠ 0 :=
  mul_ne_zero h.slope_ne (mul_ne_zero h.positive.P_pos.ne' h.area_pos.ne')

lemma cd_d (le : N + 1 ≤ n) : ContDiffAt ℝ N (J.d p) t := by
  have e : (N : ℕ∞ω) + 1 ≤ n := by exact_mod_cast le
  have s := cd_deriv h.cd_s e
  exact s.mul ((s.mul ((h.physical.cd_q.comp t h.cd).of_le
    (by exact_mod_cast (show N ≤ n by omega)))).sub (cd_deriv h.cd_y e))

lemma cd_jac (le : N + 1 ≤ n) : ContDiffAt ℝ N (J.jac p) t :=
  (h.cd_d le).neg.div ((cd_deriv h.cd_s (by exact_mod_cast le)).mul
    (((h.physical.cd_P.comp t h.cd).mul h.cd_area).of_le
      (by exact_mod_cast (show N ≤ n by omega)))) h.dv_ne

lemma other (m : J.Match p K q t) :
    J.jac p t * (q.l (K.coords t) * q.R (K.coords t)) = -deriv K.s t := by
  rw [jac, div_mul_eq_mul_div, div_eq_iff h.dv_ne, area, m.area]
  rarith [m.expansion * q.R (K.coords t)]

lemma mass (m : J.Match p K q t) (m' : K.Match q J p t) :
    schwarzMass p (J.coords t) = schwarzMass q (K.coords t) := by
  suffices e : p.A (J.coords t) = q.A (K.coords t) by
    rw [schwarzMass, schwarzMass, m.area, e]
  apply mul_left_cancel₀ h.pos.ne'
  unfold Pulse.A
  have e := m'.expansion
  rw [m'.d_eq] at e
  rarith [e * p.P (J.coords t), m.expansion * q.P (K.coords t)]

end Point

namespace State

variable (h : J.State p n t)
include h

lemma dv_neg : deriv J.s t * (p.P (J.coords t) * J.area p t) < 0 :=
  mul_neg_of_neg_of_pos h.neg (mul_pos h.positive.P_pos h.area_pos)

lemma jac_pos : 0 < J.jac p t :=
  div_pos_of_neg_of_neg (neg_neg_of_pos h.pos) h.dv_neg

end State

/-! ## Reparametrization -/

/-- Pull along a radial reparametrization. -/
structure Along (J : Cut) (A : Cut) (r : ℝ → ℝ) (t : ℝ) : Prop where
  s : J.s =ᶠ[𝓝 t] A.s ∘ r
  y : J.y =ᶠ[𝓝 t] A.y ∘ r

namespace Along

variable {A B : Cut} {r : ℝ → ℝ} (h : J.Along A r t)
include h

lemma eventually : ∀ᶠ x in 𝓝 t, J.Along A r x :=
  (h.s.eventuallyEq_nhds.and h.y.eventuallyEq_nhds).mono fun _ hx => ⟨hx.1, hx.2⟩

lemma coords : J.coords t = A.coords (r t) := Prod.ext h.s.eq_of_nhds h.y.eq_of_nhds

private lemma slope' (hs : DifferentiableAt ℝ A.s (r t)) (hr : DifferentiableAt ℝ r t) :
    deriv J.s t = deriv A.s (r t) * deriv r t :=
  h.s.deriv_eq.trans (deriv_comp _ hs hr)

private lemma d' (p : Pulse) (hs : DifferentiableAt ℝ A.s (r t))
    (hy : DifferentiableAt ℝ A.y (r t)) (hr : DifferentiableAt ℝ r t) :
    J.d p t = A.d p (r t) * deriv r t ^ 2 := by
  rw [Cut.d, h.slope' hs hr, h.y.deriv_eq, deriv_comp _ hy hr, h.coords, Cut.d]
  rarith

variable (hA : A.Point p n (r t)) (hr : ContDiffAt ℝ n r t) (hn : 2 ≤ n)
include hA hr hn

private lemma formulas :
    (deriv J.s =ᶠ[𝓝 t] fun u => deriv A.s (r u) * deriv r u) ∧
    (J.d p =ᶠ[𝓝 t] fun u => A.d p (r u) * deriv r u ^ 2) := by
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine eventually_and.mp ?_
  filter_upwards [h.eventually, hr.eventually (by simp),
    hr.continuousAt.eventually (hA.cd_s.eventually (by simp)),
    hr.continuousAt.eventually (hA.cd_y.eventually (by simp))] with u hu rc sc yc
  have s := sc.differentiableAt n0
  have d := rc.differentiableAt n0
  exact ⟨hu.slope' s d, hu.d' p s (yc.differentiableAt n0) d⟩

lemma slope : deriv J.s t = deriv A.s (r t) * deriv r t :=
  (h.formulas hA hr hn).1.eq_of_nhds

lemma d : J.d p t = A.d p (r t) * deriv r t ^ 2 :=
  (h.formulas hA hr hn).2.eq_of_nhds

variable (ne : deriv r t ≠ 0)
include ne

lemma point : J.Point p n t where
  cd_s := (hA.cd_s.comp t hr).congr_of_eventuallyEq h.s
  cd_y := (hA.cd_y.comp t hr).congr_of_eventuallyEq h.y
  pos := by rw [h.d hA hr hn]; exact mul_pos hA.pos (sq_pos_of_ne_zero ne)
  physical := by rw [h.coords]; exact hA.physical
  positive := by rw [h.coords]; exact hA.positive

lemma gain :
    J.gain p t = A.gain p (r t) * deriv r t + deriv (deriv r) t / deriv r t := by
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have le : (1 : ℕ∞ω) + 1 ≤ n := by exact_mod_cast hn
  have e := ((cd_deriv hA.cd_s le).differentiableAt (by decide)).hasDerivAt
  have r' := ((cd_deriv hr le).differentiableAt (by decide)).hasDerivAt
  have eq := ((e.comp t (hr.differentiableAt n0).hasDerivAt).mul r').deriv
  rw [Cut.gain, (h.formulas hA hr hn).1.deriv_eq, h.slope hA hr hn, h.coords, Cut.gain]
  change deriv (fun u => deriv A.s (r u) * deriv r u) t = _ at eq
  rw [eq]
  simp only [Function.comp_apply]
  field_simp [hA.slope_ne, ne]
  rarith

lemma log_d :
    deriv (J.d p) t / J.d p t =
      deriv (A.d p) (r t) / A.d p (r t) * deriv r t + 2 * deriv (deriv r) t / deriv r t := by
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have le : (1 : ℕ∞ω) + 1 ≤ n := by exact_mod_cast hn
  have e := ((hA.cd_d (N := 1) hn).differentiableAt (by decide)).hasDerivAt
  have r' := ((cd_deriv hr le).differentiableAt (by decide)).hasDerivAt
  have eq := ((e.comp t (hr.differentiableAt n0).hasDerivAt).mul (r'.pow 2)).deriv
  rw [(h.formulas hA hr hn).2.deriv_eq, h.d hA hr hn]
  change deriv (fun u => A.d p (r u) * deriv r u ^ 2) t = _ at eq
  rw [eq]
  simp only [Function.comp_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [hA.pos.ne', ne]

lemma matching (k : K.Along B r t) (hB : B.Point q n (r t)) (m : A.Match p B q (r t)) :
    J.Match p K q t := by
  constructor
  · rw [h.d hA hr hn, k.d hB hr hn, m.d_eq]
  · rw [h.coords, k.coords, m.area]
  · rw [h.gain hA hr hn ne, k.gain hB hr hn ne, h.log_d hA hr hn ne, ← m.gain]
    rarith
  · rw [h.slope hA hr hn, k.slope hB hr hn, h.coords, k.coords, h.d hA hr hn]
    rarith [m.expansion * deriv r t ^ 2]
  · intro z hz
    rw [h.coords, k.coords, h.d hA hr hn, h.slope hA hr hn, k.slope hB hr hn, m.gas z hz]
    congr 1
    field_simp [ne]

end Along

end Cut

/-! ## Mass positivity -/

variable {p : Pulse} {n : ℕ}

namespace Physical

variable {z : ℝ × ℝ} (h : Physical p n z)

include h

lemma μ_nonneg (i : ℕ) : 0 ≤ p.μ i z := by
  obtain ⟨_, s⟩ := h.support
  refine div_nonneg (MeasureTheory.integral_nonneg fun u => ?_) zero_le_two
  by_cases e : p.gas (z, u) = 0
  · simp [e]
  · exact mul_nonneg (pow_nonneg (s.self_of_nhds u e).1.le _) (sq_nonneg _)

lemma C_nonneg : 0 ≤ p.C z := mul_nonneg (sq_nonneg _) (h.μ_nonneg _)
lemma D_nonneg : 0 ≤ p.D z := mul_nonneg (sq_nonneg _) (h.μ_nonneg _)
lemma U_nonneg : 0 ≤ p.U z := mul_nonneg (sq_nonneg _) (h.μ_nonneg _)

lemma D_pos {v : ℝ} (hf : p.f z v ≠ 0) : 0 < p.D z := by
  have f : p.gas (z, v^2) ≠ 0 := fun e => hf (by simp [Pulse.f, e])
  obtain ⟨Z, s⟩ := h.support
  have c : Continuous (fun u : ℝ => u^0 * p.gas (z, u)^2) := (continuous_id.pow 0).mul
    ((continuous_iff_continuousAt.mpr (fun u => (h.cd_gas u).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id))).pow 2)
  refine mul_pos (sq_pos_of_ne_zero h.nz) (div_pos
    (c.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ ?_ (x := v^2) ?_) zero_lt_two)
  · refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := Z)) fun u hu => ?_
    have e : p.gas (z, u) = 0 :=
      by_contra fun ne => hu (Ioo_subset_Icc_self (s.self_of_nhds u ne))
    simp [e]
  · intro u
    simpa only [Pi.zero_apply, pow_zero, one_mul] using sq_nonneg (p.gas (z, u))
  · simp [f]

variable (hn : n ≠ 0) (pos : p.Positive z)
include hn pos

lemma K_nonpos : p.K (schwarzMass p) z ≤ 0 := by
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two pos.R_pos)
  rw [mul_zero, h.K_mass hn, neg_nonpos]
  exact add_nonneg (mul_nonneg pos.P_pos.le h.C_nonneg)
    (div_nonneg (mul_nonneg pos.l_pos.le h.U_nonneg) zero_le_two)

lemma dy_nonneg : 0 ≤ Pulse.dy (schwarzMass p) z := by
  rw [← mul_nonneg_iff_of_pos_left (mul_pos zero_lt_two pos.R_pos), h.dy_mass hn]
  exact add_nonneg (mul_nonneg pos.l_pos.le h.C_nonneg)
    (mul_nonneg (mul_nonneg zero_le_two pos.P_pos.le) h.D_nonneg)

lemma dy_pos {v : ℝ} (hf : p.f z v ≠ 0) : 0 < Pulse.dy (schwarzMass p) z := by
  rw [← mul_pos_iff_of_pos_left (mul_pos zero_lt_two pos.R_pos), h.dy_mass hn]
  exact add_pos_of_nonneg_of_pos (mul_nonneg pos.l_pos.le h.C_nonneg)
    (mul_pos (mul_pos zero_lt_two pos.P_pos) (h.D_pos hf))

end Physical

namespace Cut.Point

variable {J : Cut} {t : ℝ} (h : J.Point p n t) (hn : n ≠ 0)
include h

lemma cd_mass : ContDiffAt ℝ n (schwarzMass p ∘ J.coords) t :=
  h.physical.cd_mass.comp t h.cd

include hn

lemma inward (hs : 0 < deriv J.s t) :
    deriv (schwarzMass p ∘ J.coords) t ≤ 0 := by
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have e : HasDerivAt J.coords (deriv J.s t, deriv J.y t) t :=
    (h.cd_s.differentiableAt n0).hasDerivAt.prodMk (h.cd_y.differentiableAt n0).hasDerivAt
  have d : 0 < deriv J.s t * (deriv J.s t * p.q (J.coords t) - deriv J.y t) := h.pos
  rw [(along p e (h.physical.cd_mass.differentiableAt n0)).deriv]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hs.le (h.physical.K_nonpos hn h.positive))
    (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sub_nonneg.mp ((mul_pos_iff_of_pos_left hs).mp d).le))
      (h.physical.dy_nonneg hn h.positive))

end Cut.Point

lemma mass_strict {s a b v : ℝ} (hn : n ≠ 0) (ab : a < b)
    (h : ∀ y ∈ Icc a b, Physical p n (s, y) ∧ p.Positive (s, y))
    (hf : p.f (s, b) v ≠ 0) :
    schwarzMass p (s, a) < schwarzMass p (s, b) := by
  let f y := schwarzMass p (s, y)
  have d (y) (hy : y ∈ Icc a b) : HasDerivAt f (Pulse.dy (schwarzMass p) (s, y)) y :=
    hasDerivAt_dv ((h y hy).1.cd_mass.differentiableAt (by exact_mod_cast hn))
  have mono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => (h y (interior_subset hy)).1.dy_nonneg hn (h y (interior_subset hy)).2)
  have hb := right_mem_Icc.mpr ab.le
  have pos := (h b hb).1.dy_pos hn (h b hb).2 hf
  have e := ((d b hb).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually
    (lt_mem_nhds pos)
  obtain ⟨x, ex, ax, xb⟩ := (e.and (show ∀ᶠ x in 𝓝[<] b, a < x ∧ x < b from
    Ioo_mem_nhdsLT ab)).exists
  refine (mono (left_mem_Icc.mpr ab.le) ⟨ax.le, xb.le⟩ ax.le).trans_lt ?_
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr xb), zero_mul] at ex
  exact sub_neg.mp ex

/-! ## Joining at a vacuum ray -/

open DeckStat

lemma continuous_uv : Continuous uv :=
  ((continuous_apply _).sub (continuous_rad.comp continuous_sp)).prodMk
    ((continuous_apply _).add (continuous_rad.comp continuous_sp))

@[simp] lemma uv_zero (x) : uv (tx 0 x) = diag (rad x) := by simp [uv, diag]

namespace DN

lemma metric_congr {F G : DN} {x} (e : F =ᶠ[𝓝 (uv x)] G) :
    F.metric =ᶠ[𝓝 x] G.metric := by
  filter_upwards [continuous_uv.continuousAt.eventually e] with y ey
  simp only [metric, ρ, h, ey]

lemma Match.congr {F G F' G' : DN} {z} (m : F.Match G z)
    (e : F' =ᶠ[𝓝 z] F) (e' : G' =ᶠ[𝓝 z] G) : F'.Match G' z := by
  constructor
  · rw [(eq_h e).eq_of_nhds, (eq_h e').eq_of_nhds, m.lapse]
  · rw [(eq_ρ e).eq_of_nhds, (eq_ρ e').eq_of_nhds, m.area]
  · rw [dv_congr (eq_h e), du_congr (eq_h e'), m.dv_h]
  · rw [dv_congr (eq_ρ e), du_congr (eq_ρ e'), m.dv_ρ]
  · rw [(eq_φ e).eq_of_nhds, (eq_φ e').eq_of_nhds, (eq_h e).eq_of_nhds]
    exact m.gas

end DN

namespace Pair

variable {p : Pair} {k : ℕ}

/-- Two static tails ready to join on the vacuum rays. -/
structure Tail (p : Pair) (k : ℕ) (R : ℝ) (F : Side → DN) : Prop where
  room : 20 * p.D + 20000 * p.m + 100 < R
  room_L : 4 * p.L < R
  trace (i) : (p.cut i).Trace (p.W i).p (k+40) p.L (10 * R) (fun v => (F i).ρ (-p.L, v))
  good (i) {z} : Triangle (p.left i) (10 * R) z → z.1 ≤ -p.L →
    (F i).Good k (10 * R) z
  clear (i) {v} : v ∈ Icc p.L (10 * R) → (F i).Clear p.m (-p.L, v)
  jac (i) : ∀ᶠ t in 𝓝 p.L, (F i).jac (diag t) = (p.cut i).jac (p.field i) t
  seam (i) {t} : t ∈ Ioc p.L R → ∀ᶠ u in 𝓝 t, (F i).Match (F (other i)) (-u, u)
  dark (i) {t} : t ∈ Icc (R/4) (10 * R) → ∀ᶠ u in 𝓝 t, (F i).φ (-u, u) = 0
  edge (i) {x} : rad x ∈ Icc (R/3) (10 * R) → ∀ᶠ y in 𝓝 x,
    (Quiet.edge p.m R).Ω (tx 0 y) ≠ 0 →
    Coord.sliceData (F i).metric 0 y = Coord.sliceData (Quiet.edge p.m R).physical 0 y

namespace Inner

variable (p₀ : p.Inner n)
include p₀

lemma B_pos : 0 < p.B := zero_lt_two.trans p₀.large

lemma D_pos : 0 < p.D := mul_pos (by norm_num) p₀.B_pos

lemma left_lt (i : Side) : p.left i < p.D := by
  cases i
  · exact p₀.D_pos
  · exact p₀.radius.2.trans (by unfold D; rarith [p₀.B_pos])

lemma D_lt : p.D < p.L := by rarith [p₀.wide, p₀.D_pos]

lemma L_pos : 0 < p.L := p₀.D_pos.trans p₀.D_lt

end Inner

variable {R : ℝ} {F : Side → DN}

private lemma overlap
    (hp : p.Inner (k+40)) (hk : 10 ≤ k) (h : p.Tail k R F) (i : Side)
    (G : DN) (g : G.Interior (p.W i).p (p.cut i) k (p.left i) p.L (10 * R)
      (fun v => (F i).ρ (-p.L, v))) :
    ∀ v ∈ Icc p.L (10 * R), G =ᶠ[𝓝 (-p.L, v)] F i := by
  have l := (h.trace i).gap
  have pos := hp.L_pos
  have mem := left_mem_Icc.mpr l.le
  have reg v (hv : v ∈ Icc p.L (10 * R)) : G.Good k (10 * R) (-p.L, v) :=
    g.good ⟨(neg_neg_of_pos pos).trans (pos.trans_le hv.1), neg_le_neg hv.1, hv.2,
      fun _ => neg_le_neg (hp.good i).gap.le⟩ le_rfl
  refine DN.unique_on isPreconnected_Icc
    (fun v hv => (reg v hv).regular.exists_clear (by omega) (g.dark hv))
    (fun v hv => ⟨_, h.clear i hv⟩)
    (fun _ hv => g.trace hv) mem ?_
  -- At the foot of the ray we know the mass by the interior chart.
  have mem' := right_mem_Icc.mpr (hp.good i).gap.le
  have start := reg p.L mem
  have clear : G.Clear p.m (-p.L, p.L) := by
    obtain ⟨Y, b, _⟩ := g.bottom
    obtain ⟨w, e⟩ := b p.L mem' pos
    have em : ((p.cut i).lens (p.W i).p Y).pulledMass (-p.L, p.L) = p.m := by
      refine Eq.trans ?_ (hp.mass_eq i)
      exact congrArg (fun y =>
        schwarzMass (p.field i) ((p.cut i).s p.L, y)) e.self_of_nhds
    rw [← em]
    exact w.clear (by omega) start.regular.neg (g.dark mem)
  refine clear.unique_along (h.clear i mem) (g.trace mem) Neg.neg ?_ ?_
  · simpa only [neg_neg] using continuous_neg.tendsto (-p.L)
  have j : ∀ᶠ t in 𝓝 p.L, G.jac (diag t) = (F i).jac (diag t) := by
    filter_upwards [h.jac i, (Cut.held g.bottom mem' pos).eventually,
      (hasDerivAt_diag p.L).continuousAt.eventually
        (start.regular.cd_ρ.continuousAt.eventually_ne (start.pos l).ne')] with t j ht ne
    exact (ht.jac (by omega) (ht.area ▸ ne)).trans j.symm
  have lim : Tendsto Neg.neg (𝓝 (-p.L)) (𝓝 p.L) :=
    by simpa only [neg_neg] using continuous_neg.tendsto (-p.L)
  exact (lim.eventually j).mono fun _ e => by simpa only [diag, neg_neg] using e

private lemma join [ScriAPI]
    (hp : p.Inner (k+40)) (hk : 10 ≤ k) (h : p.Tail k R F) (i : Side) :
    ∃ G : DN,
      (∀ z, Triangle (p.left i) (10 * R) z → G.Good k (10 * R) z) ∧
      (p.left i = 0 → ∀ v ∈ Icc 0 (10 * R), G.Axis k (10 * R) v) ∧
      (p.cut i).Bottom (p.W i).p k (p.left i) p.L G ∧
      ∀ z : ℝ × ℝ, z.1 < -p.L → G =ᶠ[𝓝 z] F i := by
  obtain ⟨H, hh⟩ := ScriAPI.fill hk (hp.strip i) (hp.good i) (h.trace i)
  have ov := overlap hp hk h i H hh
  let G : DN := fun z => if -p.L ≤ z.1 then H z else F i z
  have left {z : ℝ × ℝ} (hz : z.1 < -p.L) : G =ᶠ[𝓝 z] F i :=
    (continuousAt_fst.eventually (gt_mem_nhds hz)).mono fun _ hx => ite_eq_right hx.not_ge
  have right {z : ℝ × ℝ} (hz : -p.L < z.1) : G =ᶠ[𝓝 z] H :=
    (continuousAt_fst.eventually (lt_mem_nhds hz)).mono fun _ hx => ite_eq_left hx.le
  have agrees {z : ℝ × ℝ} (hz : -p.L ≤ z.1) (lo : -z.2 ≤ z.1) (hi : z.2 ≤ 10 * R) :
      G =ᶠ[𝓝 z] H := by
    rcases z with ⟨u, v⟩
    rcases hz.eq_or_lt with e | l
    · change -p.L = u at e
      subst u
      filter_upwards [ov v ⟨neg_le_neg_iff.mp lo, hi⟩] with x hx
      simp [G, hx]
    exact right l
  have neg := neg_neg_of_pos hp.L_pos
  refine ⟨G, fun z hz => ?_, fun ha v hv => (hh.axis ha v hv).congr
    (right (neg.trans_le hv.1)), ?_, fun _ => left⟩
  · rcases lt_or_ge z.1 (-p.L) with l|r
    · exact (h.good i hz l.le).congr (left l)
    · exact (hh.good hz r).congr (agrees r hz.lower hz.upper)
  · obtain ⟨Y, b, c⟩ := hh.bottom
    refine ⟨Y, fun t ht pos => ?_, fun ha => ?_⟩
    · obtain ⟨w, e⟩ := b t ht pos
      exact ⟨w.congr (agrees (neg_le_neg ht.2) le_rfl (ht.2.trans (h.trace i).gap.le)), e⟩
    · filter_upwards [c ha, (right (z := (0, 0)) neg).eventuallyEq_nhds] with z hc e l
      exact ⟨(hc l).1, (hc l).2.congr e⟩

lemma finish [SecondAPI] [ScriAPI]
    (hp : p.Inner (k+40)) (hk : 10 ≤ k) (h : p.Tail k R F) :
    ∃ G, p.Complete k R G := by
  choose G good axis bottom outer using join hp hk h
  have agree (i) {t} (ht : p.L < t) : G i =ᶠ[𝓝 (diag t)] F i :=
    outer i _ (neg_lt_neg ht)
  have far : p.L < R/4 := by rarith [h.room_L]
  refine ⟨G, h.room, h.room_L, fun i {_} => good i _, axis, bottom, ?_, ?_, ?_⟩
  · intro i t ht
    rcases lt_or_ge p.L t with l | l
    · filter_upwards [h.seam i ⟨l, ht.2⟩, lt_mem_nhds l] with u m hu
      exact m.congr (agree _ hu) (agree _ hu)
    have held (i) := Cut.held (bottom i) (t := t)
      ⟨(hp.left_lt i).le.trans ht.1, l⟩ (hp.D_pos.trans_le ht.1)
    have lt := l.trans_lt (h.trace i).gap
    have r := good i (diag t) ⟨neg_lt_self (hp.D_pos.trans_le ht.1), le_rfl, lt.le,
      fun _ => neg_le_neg ((hp.left_lt i).le.trans ht.1)⟩
    have em (i) := hp.seam i (t := t) ⟨ht.1, l⟩
    filter_upwards [(held i).eventually, (held (other i)).eventually, em i, em (other i),
      (hasDerivAt_diag t).continuousAt.eventually
        (r.regular.cd_ρ.continuousAt.eventually_ne (r.pos lt).ne')] with u w v m m' ne
    rw [other_other] at m'
    exact w.dn_match (by omega) v (w.area ▸ ne) m m'
  · intro i t ht
    filter_upwards [h.dark i ht, lt_mem_nhds (far.trans_le ht.1)] with u e hu
    exact (DN.eq_φ (agree i hu)).eq_of_nhds.trans e
  · intro i x hx
    have hx' : p.L < rad x := by rarith [hx.1, far, hp.L_pos]
    filter_upwards [h.edge i hx, continuous_rad.continuousAt.eventually (lt_mem_nhds hx')]
      with y e hy ne
    exact (Coord.sliceData_congr (DN.metric_congr (by rw [uv_zero]; exact agree i hy))).trans (e ne)

end Pair

/-! ## Area reversal for static tails -/

@[simp] lemma flip_diag (t) : flip (diag t) = diag t := by simp [flip, diag]

namespace DN

/-- Reversed germs in vacuum, specified by area. -/
structure Mirror (F G : DN) (m : ℝ) (z : ℝ × ℝ) : Prop where
  left : F.Clear m z
  right : G.Clear m (flip z)
  area : F.ρ =ᶠ[𝓝 z] G.ρ ∘ flip

namespace Mirror

variable {F G : DN} {m : ℝ} {z : ℝ × ℝ} (h : F.Mirror G m z)
include h

lemma eventually : ∀ᶠ t in 𝓝 z, F.Mirror G m t := by
  filter_upwards [h.left.eventually,
    (cd_flip (k := 1)).continuous.continuousAt.eventually h.right.eventually,
    h.area.eventuallyEq_nhds] with t l r e
  exact ⟨l, r, e⟩

lemma area_eq : F.ρ z = G.ρ (flip z) := h.area.eq_of_nhds

lemma dv_area : dv F.ρ z = -du G.ρ (flip z) :=
  (dv_congr h.area).trans
    (dv_flip (h.right.self_of_nhds.cd_ρ.differentiableAt (by decide)))

lemma lapse_eq : F.h z = G.h (flip z) := by
  have l := h.left.self_of_nhds
  have r := h.right.self_of_nhds
  have e := (du_congr h.area).trans (du_flip (r.cd_ρ.differentiableAt (by decide)))
  apply neg_injective
  rw [← l.jac_mul, ← r.jac_mul, h.dv_area, ← neg_eq_iff_eq_neg.mpr e, r.du_eq, l.du_eq, h.area_eq]
  rarith

lemma dv_lapse : dv F.h z = -du G.h (flip z) :=
  have e : F.h =ᶠ[𝓝 z] G.h ∘ flip := h.eventually.mono fun _ hx => hx.lapse_eq
  (dv_congr e).trans (dv_flip (h.right.self_of_nhds.cd_h.differentiableAt (by decide)))

lemma matching (hz : flip z = z) : F.Match G z where
  lapse := h.lapse_eq.trans (congrArg G.h hz)
  area := h.area_eq.trans (congrArg G.ρ hz)
  dv_h := by rw [h.dv_lapse, hz]
  dv_ρ := by rw [h.dv_area, hz]
  gas := by
    have r := h.right.self_of_nhds.dark
    rw [hz] at r
    intro w _
    rw [r, h.left.self_of_nhds.dark]
    rfl

omit h in
lemma seam {t} (h : F.Mirror G m (diag t)) : ∀ᶠ u in 𝓝 t, F.Match G (diag u) :=
  ((hasDerivAt_diag _).continuousAt.eventually h.eventually).mono
    fun u hu => hu.matching (flip_diag u)

lemma trace :
    deriv (fun v => F.ρ (z.1, v)) z.2 =
      -(G.jac (flip z) * (1 - 2*m*F.ρ z) * F.ρ z ^ 2 / 2) := by
  rw [(hasDerivAt_dv (h.left.self_of_nhds.cd_ρ.differentiableAt (by decide))).deriv,
    h.dv_area, h.right.self_of_nhds.du_eq, h.area_eq]

end Mirror

end DN

/-! ## The tip of the cut -/

lemma physical_of_regular {z} (hn : n ≠ 0)
    (r : p.Regular n z) (s : p.Solves 1 z) (pos : p.Positive z) :
    Physical p.physical n z ∧ p.physical.Positive z :=
  ⟨⟨r.physical, s.physical (r.toBaseRegular.mono (by omega)),
    pos.physical.R_pos.ne'⟩, pos.physical⟩

variable {W : Strip} {a L S : ℝ}

lemma Strip.Good.physical (h : W.Good n a S) (hn : n ≠ 0) {z} (hz : W.covers a z) :
    ∀ᶠ t in 𝓝 z, Physical W.p.physical n t ∧ W.p.physical.Positive t :=
  (h.solves hz).mono fun _ ht => physical_of_regular hn ht.1 ht.2.1 ht.2.2

namespace Cut.Good

variable {J : Cut} (h : J.Good W n a L) (w : W.Good n a (J.s L)) (hn : n ≠ 0)
include h w hn

lemma state {t} (ht : t ∈ Icc a L) (pos : 0 < t) :
    ∀ᶠ u in 𝓝 t, J.State W.p.physical n u := by
  have e := w.physical hn (h.covers ht pos)
  have point : J.Point W.p.physical n t :=
    ⟨h.cd_s ht, h.cd_y ht pos, h.pos ht pos, e.self_of_nhds.1, e.self_of_nhds.2⟩
  have cd : ContinuousAt (J.d W.p.physical) t :=
    (point.cd_d (N := 0) (by omega)).continuousAt
  have cs := (cd_deriv (m := 0) point.cd_s (by exact_mod_cast (show 1 ≤ n by omega))).continuousAt
  filter_upwards [point.cd_s.eventually (by simp), point.cd_y.eventually (by simp),
    point.cd.continuousAt.eventually e, cd.eventually (lt_mem_nhds point.pos),
    cs.eventually (gt_mem_nhds (h.neg ht))] with u s y eu d b
  exact ⟨⟨s, y, d, eu.1, eu.2⟩, b⟩

lemma endpoint :
    ∀ᶠ z in 𝓝 (J.coords L), Dark W.p.physical z ∧
      schwarzMass W.p.physical z = schwarzMass W.p.physical (J.coords L) := by
  have d : ∀ᶠ z in 𝓝 (J.coords L), Dark W.p.physical z := by
    obtain ⟨_, _, _, _, he⟩ := w.early
    rw [coords, h.edge]
    exact he.endpoint.mono fun z hz u => by simp only [Pulse.physical, hz, mul_zero]
  have c := h.covers (right_mem_Icc.mpr h.gap.le) (h.nonneg.trans_lt h.gap)
  exact d.and (constant_mass hn (((w.physical hn c).mono (fun _ => And.left)).and d))

end Cut.Good

namespace Pair.Inner

variable {p : Pair} (h : p.Inner n) (hn : n ≠ 0) (i : Side)
include h hn

lemma tip :
    ∀ᶠ t in 𝓝 p.L, (p.cut i).State (p.field i) n t ∧
      schwarzMass (p.field i) ((p.cut i).coords t) = p.m := by
  have s := (h.good i).state (h.strip i) hn
    (right_mem_Icc.mpr (h.good i).gap.le) h.L_pos
  have e := (h.good i).endpoint (h.strip i) hn
  exact s.and ((s.self_of_nhds.cd.continuousAt.eventually e).mono fun _ ht =>
    ht.2.trans (h.mass_eq i))

/-- Compatibility of the exterior trace follows from opposite-area matching
and correct Killing Jacobians. No integration along the seam is needed. -/
lemma trace {T : ℝ} {F G : DN}
    (gap : p.L < T)
    (ray : ∀ v ∈ Icc p.L T, ContDiffAt ℝ n F.ρ (-p.L, v) ∧ F.Clear p.m (-p.L, v))
    (scri : F.ρ (-p.L, T) = 0)
    (area : F.ρ (diag p.L) = (Static.Raw.areal p.m p.L)⁻¹)
    (mirror : F.Mirror G p.m (diag p.L))
    (jac : ∀ᶠ v in 𝓝 p.L, G.jac (diag v) =
      (p.cut (other i)).jac (p.field (other i)) v) :
    (p.cut i).Trace (p.W i).p n p.L T (fun v => F.ρ (-p.L, v)) := by
  refine ⟨gap, fun hv => (ray _ hv).1.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    fun hv => ?_, area.trans (h.isotropic i).symm, scri, ?_⟩
  · have hv := (ray _ hv).2.self_of_nhds
    exact (hasDerivAt_dv (hv.cd_ρ.differentiableAt (by decide))).deriv.trans_lt hv.dv_neg
  · have seam := h.seam (other i) (right_mem_Icc.mpr h.D_lt.le)
    simp only [other_other] at seam
    have ind : ∀ᶠ v in 𝓝 p.L, G.jac (diag v) = G.jac (flip (-p.L, v)) := by
      have e := mirror.right
      rw [flip_diag] at e
      simpa only [diag, flip, neg_neg] using (hasDerivAt_diag _).continuousAt.eventually
        e.independent_jac
    filter_upwards [h.tip hn i, h.tip hn (other i), seam, jac, ind,
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually mirror.eventually]
      with v tip tip' m j eq mir
    change F.Mirror G p.m (-p.L, v) at mir
    rw [mir.trace, ← eq, j]
    show _ = _ * ((1 - 2 * schwarzMass (p.field i) _ * _) * _ /
      (2 * (p.field i).l _ * (p.field i).R _))
    rw [tip.2]
    field_simp [tip.1.positive.R_pos.ne', tip.1.positive.l_pos.ne']
    rw [← neg_eq_iff_eq_neg.mpr (tip'.1.other m)]
    rarith

end Pair.Inner

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
