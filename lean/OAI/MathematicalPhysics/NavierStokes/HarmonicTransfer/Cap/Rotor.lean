module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Weight
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Response
import OAI.Analysis.AsymptoticField.VectorIdentities

/-! # Single rotary mode

The bracket comes with azimuthal rotation and a meridian stream.
We calculate its skew tensor for a general profile.

Later, the profile is chosen to give a pure helix in the core, but
this generality allows for taper.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap
open Analysis.AsymptoticField Set Filter Topology Bore
open scoped FastCol

variable [Scale] {x : AsymptoticVector3}

theorem rz_page (hx : x ∈ bore) : rz x ∈ page := ⟨hx, trivial⟩

theorem rz_face (hx : x ∈ bore) : rz x ∈ face := area_bore hx

theorem reg_rz : RegularOn rz bore := by
  unfold rz
  fun_prop

theorem jetMap_rz (hx : x ∈ bore) :
    PositiveOrderJetBound {v | ‖v‖ ≤ 1} rz x {w | ‖w‖ ≤ 1} := by
  refine ((jetMap_area hx zero_le_one le_rfl).prod (cart_coord_jet x 2 zero_le_one)).mono ?_
  exact fun w h => show max ‖w.1‖ ‖w.2‖ ≤ 1 from max_le h.1 h.2

/-! ## Rotary mode defined by n and a profile -/

namespace Rotor

def w (x : AsymptoticVector3) : 𝓒 := x 0 + cI * x 1

def potential (n : ℕ) (f : Chart → 𝓒) (x : AsymptoticVector3) :=
  w x ^ (n + 1) * f (rz x)

def velocity (n : ℕ) (f : Chart → 𝓒) : AsymptoticVector3 → CV :=
  cgrad univ (potential n f)

/- Polar rationale for the coefficients below. At positive radius,
for a regular profile, after removing
the radius power of order n and the angular phase of order n+1,
the velocity in radial, azimuthal and vertical components reads
(d, i a, radius ⋅ c). -/

def a (n : ℕ) (f : Chart → 𝓒) (q : Chart) := ((n + 1 : ℕ) : 𝓒) * f q
def b (f : Chart → 𝓒) := dirDerivWithin univ (1, 0) f
def c (f : Chart → 𝓒) := dirDerivWithin univ (0, 1) f
def d (n : ℕ) (f : Chart → 𝓒) (q : Chart) :=
  a n f q + (↑(2 * q.1) : 𝓒) * b f q

/-- Stream/area in the skew-form calculation. -/
def F (n : ℕ) (f : Chart → 𝓒) (q : Chart) :=
  4 * ((2 * q.1) ^ n * cim (c f q * star (d n f q)))

def P (n : ℕ) (f : Chart → 𝓒) (q : Chart) :=
  2 * ((2 * q.1) ^ n * cre (d n f q * star (a n f q)))

def R (n : ℕ) (f : Chart → 𝓒) (q : Chart) :=
  -2 * ((2 * q.1) ^ n * cre (c f q * star (a n f q)))

def spin (n : ℕ) (f : Chart → 𝓒) (q : Chart) :=
  da (P n f) q - dz (R n f) q

variable (n : ℕ) {f : Chart → 𝓒}

theorem reg_potential (hf : RegularOn f page) : RegularOn (potential n f) bore :=
  ((show RegularOn w bore by unfold w; fun_prop).pow _).mul
    (hf.comp reg_rz (fun _ => rz_page))

theorem reg_velocity (hf : RegularOn f page) : RegularOn (velocity n f) bore :=
  (reg_potential n hf).cgrad_univ op_bore

theorem jet_w (hx : x ∈ bore) : JetBound {v | ‖v‖ ≤ 1} w x 1 :=
  ((jet_coord (i := 0) hx (by decide)).ofReal.add
    ((JetBound.const cI).mul (jet_coord (i := 1) hx (by decide)).ofReal)).mono (by simp)

theorem jet_potential (hx : x ∈ bore) (hf : JetBound {v | ‖v‖ ≤ 1} f (rz x) 1) :
    JetBound {v | ‖v‖ ≤ 1} (potential n f) x 1 :=
  (((jet_w hx).pow _).mul (hf.comp (jetMap_rz hx))).mono (by simp)

theorem jet_velocity (hx : x ∈ bore) (hf : JetBound {v | ‖v‖ ≤ 1} f (rz x) 1) :
    JetBound {v | ‖v‖ ≤ 1} (velocity n f) x 1 :=
  JetBound.pi zero_le_one fun i => (jet_potential n hx hf).cd
    (show ‖asymptoticUnitVec i‖ ≤ 1 by simp [asymptoticUnitVec, Pi.norm_single])

theorem regular (hf : RegularOn f page) :
    RegularOn (F n f) page ∧ RegularOn (P n f) page ∧ RegularOn (R n f) page := by
  have u : RegularOn (fun q : Chart => 2 * q.1) page := (RegularOn.const _).mul RegularOn.id.fst
  have ha : RegularOn (a n f) page := (RegularOn.const _).mul hf
  have hb : RegularOn (b f) page := hf.cds_univ op_page [(1, 0)]
  have hc : RegularOn (c f) page := hf.cds_univ op_page [(0, 1)]
  have hd : RegularOn (d n f) page := ha.add (u.ofReal.mul hb)
  exact ⟨(RegularOn.const _).mul ((u.pow n).mul (hc.mul hd.star).cim),
    (RegularOn.const _).mul ((u.pow n).mul (hd.mul ha.star).cre),
    (RegularOn.const _).mul ((u.pow n).mul (hc.mul ha.star).cre)⟩

theorem jet_profiles {q : Chart} (hq : q ∈ page) (hf : JetBound {v | ‖v‖ ≤ 1} f q 1) :
    JetBound {v | ‖v‖ ≤ 1} (F n f) q 1 ∧ JetBound {v | ‖v‖ ≤ 1} (spin n f) q 1 := by
  let l : Set Chart := {v | ‖v‖ ≤ 1}
  have av : (1, 0) ∈ l := by simp [l, Prod.norm_def]
  have zv : (0, 1) ∈ l := by simp [l, Prod.norm_def]
  have hz : JetBound l Prod.fst q 1 :=
    (JetBound.id (P := {v | ‖v‖ ≤ 1}) (norm_strip hq.1) (fun _ h => h)).comp_linear
      (x := q) (.fst ..) (fun w hw => (le_max_left ‖w.1‖ ‖w.2‖).trans hw)
  have u : JetBound l (fun q => 2 * q.1) q 1 :=
    ((JetBound.const _).mul hz).mono (by simp)
  have ha : JetBound l (a n f) q 1 :=
    ((JetBound.const _).mul hf).mono (by rw [mul_one, norm_natCast_col (by omega)])
  have hd : JetBound l (d n f) q 1 :=
    (ha.add (u.ofReal.mul (hf.cd av))).mono (by simp)
  have hc : JetBound l (c f) q 1 := hf.cd zv
  have hp : JetBound l (P n f) q 1 :=
    ((JetBound.const _).mul ((u.pow n).mul (hd.mul ha.star).cre)).mono (by simp)
  have hr : JetBound l (R n f) q 1 :=
    ((JetBound.const _).mul ((u.pow n).mul (hc.mul ha.star).cre)).mono (by simp)
  exact ⟨((JetBound.const _).mul ((u.pow n).mul (hc.mul hd.star).cim)).mono (by simp),
    ((hp.cd av).sub (hr.cd zv)).mono (by simp)⟩

/-! ## Tensor calculation -/

private theorem chain' (hf : RegularAt f (rz x)) (v : AsymptoticVector3) :
    HasRegularDerivAlongAt x v (fun y => f (rz y)) (b f (rz x) * dArea x v + c f (rz x) * v 2) := by
  refine ((hf.cdat _).comp (rz_cdat v)).of_eq ?_
  rw [dirDerivWithin_plane, Algebra.smul_def, Algebra.smul_def,
    mul_comm, mul_comm _ (dirDerivWithin _ (0, 1) _ _)]
  rfl

private theorem velocity_eq (hf : RegularAt f (rz x)) (i) :
    velocity n f x i =
      w x ^ n * (w (asymptoticUnitVec i) * a n f (rz x) +
        w x * (b f (rz x) * dArea x (asymptoticUnitVec i) + c f (rz x) * asymptoticUnitVec i 2)) := by
  have hw : HasRegularDerivAlongAt x (asymptoticUnitVec i) w (w (asymptoticUnitVec i)) :=
    ((HasRegularDerivAlongAt.id.apply 0).ofReal.add
      ((HasRegularDerivAlongAt.const cI).mul (HasRegularDerivAlongAt.id.apply 1).ofReal)).of_eq
        (by simp [w])
  refine ((hw.pow (n + 1)).mul (chain' hf (asymptoticUnitVec i))).2.trans ?_
  simp only [Nat.add_sub_cancel, pow_succ, a]
  ring

private theorem algebra_xy (x y : 𝓡) (a b : 𝓒) :
    let w : 𝓒 := x + cI * y
    let d : 𝓒 := a + ↑(x ^ 2 + y ^ 2) * b
    cim ((cI * a + w * (b * y)) * star (a + w * (b * x))) = cre (d * star a) := by
  simp only [cim_mul, cre_mul, cim_star, cre_star, map_add, cre_ofReal, cim_ofReal,
    cim_cI, cre_cI, zero_mul, mul_zero, one_mul, zero_sub, sub_zero, add_zero, zero_add]
  ring

private theorem algebra_z (x y : 𝓡) (a b c : 𝓒) :
    let w : 𝓒 := x + cI * y
    let d : 𝓒 := a + ↑(x ^ 2 + y ^ 2) * b
    cim (w * c * star (a + w * (b * x))) =
        cim (c * star d) * x + cre (c * star a) * y ∧
    cim (w * c * star (cI * a + w * (b * y))) =
        cim (c * star d) * y - cre (c * star a) * x := by
  simp only [cim_mul, cre_mul, cim_star, cre_star, map_add, cre_ofReal, cim_ofReal,
    cim_cI, cre_cI, zero_mul, mul_zero, one_mul, zero_sub, sub_zero, add_zero, zero_add]
  constructor <;> ring

private def reduced (n : ℕ) (f : Chart → 𝓒) (x : AsymptoticVector3) : CV :=
  ![a n f (rz x) + w x * (b f (rz x) * x 0),
    cI * a n f (rz x) + w x * (b f (rz x) * x 1), w x * c f (rz x)]

private theorem velocity_red (hf : RegularAt f (rz x)) (i) :
    velocity n f x i = w x ^ n * reduced n f x i := by
  rw [velocity_eq n hf]
  fin_cases i <;> simp [reduced, asymptoticUnitVec, w, dArea]

theorem w_pair (x : AsymptoticVector3) :
    w x * star (w x) = ↑(2 * (rz x).1) := by
  apply cext
  · simp only [w, cre_mul, cre_star, cim_star, map_add, cim_mul, cre_ofReal, cim_ofReal,
      cre_cI, cim_cI, rz, area]
    ring
  · rw [cim_mul, cim_star, cre_star, cim_ofReal]
    ring

private theorem skew_eq (hf : RegularAt f (rz x)) (i j) :
    skew (velocity n f) 1 i j x =
      2 * ((2 * (rz x).1) ^ n * cim (reduced n f x i * star (reduced n f x j))) := by
  have e : w x ^ n * star (w x ^ n) = (↑((2 * (rz x).1) ^ n) : 𝓒) := by
    rw [star_pow, ← mul_pow, w_pair, map_pow]
  rw [skew_factor e (velocity_red n hf), mul_one]

theorem skew_form (hf : RegularAt f (rz x)) :
    SkewForm (velocity n f) 1 (F n f) (P n f) (R n f) x := by
  have e : d n f (rz x) =
      a n f (rz x) + (↑(x 0 ^ 2 + x 1 ^ 2) : 𝓒) * b f (rz x) := by
    rw [d, show 2 * (rz x).1 = x 0 ^ 2 + x 1 ^ 2 by unfold rz area; dsimp; ring]
  obtain ⟨xw, yw⟩ := algebra_z (x 0) (x 1) (a n f (rz x)) (b f (rz x)) (c f (rz x))
  constructor
  · rw [skew_eq n hf, P, e]
    congr 2
    exact algebra_xy ..
  · rw [skew_eq n hf, F, R, e]
    refine (congrArg (fun z => 2 * ((2 * (rz x).1) ^ n * z)) xw).trans ?_
    ring
  · rw [skew_eq n hf, F, R, e]
    refine (congrArg (fun z => 2 * ((2 * (rz x).1) ^ n * z)) yw).trans ?_
    ring

/-- The drift identity, given solenoidality. -/
theorem drift_eq (hf : RegularOn f page) (hx : x ∈ bore)
    (hd : cdiv univ (velocity n f) x = 0) :
    drift (velocity n f) x = vel (F n f) (spin n f) x := by
  rw [← one_smul 𝓡 (drift (velocity n f) x)]
  have nb := op_bore.mem_nhds hx
  have np := op_page.mem_nhds (rz_page hx)
  obtain ⟨hF, hP, hR⟩ := regular n hf
  exact drift_vel ((reg_velocity n hf).regAt nb) hd (hF.regAt np) (hP.regAt np)
    (hR.regAt np) (Eventually.mono nb fun y hy =>
      skew_form n (hf.regAt (op_page.mem_nhds (rz_page hy))))

end Rotor

/-- Central unit region (valuation size). -/
def center : Set Chart := {q | q ∈ page ∧ ‖q.2‖ ≤ 1}

theorem op_center : IsOpen center :=
  op_page.inter ((um_box_isOpen zero_lt_one).preimage continuous_snd)

theorem core_center : core ⊆ center := by
  intro q hq
  refine ⟨core_page hq, ?_⟩
  have h := norm_mono (abs_nonneg q.2) ((size_abs _).trans hq.2)
  simpa [norm_abs_eq_norm] using h

theorem Weight.congr_center {n} {f g : Profile} (h : Weight .core n f)
    (hr : RegularOn g page) (e : EqOn g f center) : Weight .core n g :=
  h.restrict hr .rfl fun _ hq => eventuallyEq_of_mem
    (op_center.mem_nhds (core_center hq)) e

theorem radial_cdat {q : Chart} {k : 𝓡} (hk : Pass k) (l) (hq : q ∈ page) (v) :
    HasRegularDerivAlongAt q v (fun p => radial l k p.1)
      (v.1 * (jump l k * radial (l + 1) k q.1)) := by
  refine (HasRegularDerivAlongAt.comp
    (((hk.reg l).regAt (op_strip.mem_nhds hq.1)).cdat _) HasRegularDerivAlongAt.id.fst).of_eq ?_
  rw [dirDerivWithin_as_smul_deriv, (hk.derivative l hq.1).deriv, smul_eq_mul]

theorem radial_weight {k : 𝓡} (hk : k ≼ₐ 1) {S : Window} (l) :
    Weight S 0 (fun q => radial l k q.1) := by
  have pk := pass hk
  refine Weight.family (fun l q => radial l k q.1)
    (fun l => (pk.reg l).comp RegularOn.id.fst (fun _ h => h.1)) ?_ ?_ l
  · intro l
    refine ⟨guard k, cexp_nonneg _, guard_limited hk, fun q hq => ?_⟩
    rw [abs_of_nonneg (pk.nonneg l (S.face hq))]
    exact radial_le hk _ (S.face hq)
  intro l v
  refine ⟨v.vec.1 * jump l k, Arch.mul_unit ?_ (jump_limited hk _), l + 1, fun _ hp =>
    (radial_cdat pk l hp _).2.trans (mul_assoc ..).symm⟩
  cases v
  · exact Arch.refl _
  · exact Arch.zero _

/-! ## The pure helix -/

namespace Rotor

def mode (n : ℕ) : ℤ := n + 1

def helix (n : ℕ) (k : 𝓡) (q : Chart) :=
  wave (k * q.2) * radial (n + 1) k q.1

variable {f : Chart → 𝓒} {k : 𝓡} {n : ℕ} {q : Chart}

private abbrev r (n : ℕ) (k : 𝓡) := radial (n + 1) k
private abbrev m (n : ℕ) : 𝓡 := ((n + 1 : ℕ) : 𝓡)

private def stretch (n : ℕ) (k : 𝓡) (x : 𝓡) :=
  m n * r n k x + (2 * x) * (jump (n + 1) k * radial (n + 2) k x)

private def heart (n : ℕ) (k : 𝓡) (q : Chart) :=
  (2 * q.1) ^ n * (r n k q.1 * stretch n k q.1)

private theorem components (hk : k ≼ₐ 1) (e : EqOn f (helix n k) center) (hq : q ∈ center) :
    a n f q = wave (k * q.2) * ↑(m n * r n k q.1) ∧
    c f q = cI * (wave (k * q.2) * ↑(k * r n k q.1)) ∧
    d n f q = wave (k * q.2) * ↑(stretch n k q.1) := by
  have e' := eventuallyEq_of_mem (op_center.mem_nhds hq) e
  have der (v : Chart) :=
    (cds_congr_nhds (S := univ) e' [v]).trans
      ((HasRegularDerivAlongAt.id.snd.const_mul k).wave.mul
        (radial_cdat (pass hk) (n + 1) hq.1 v).ofReal).2
  simp only [cds_singleton] at der
  rw [d, a, b, c, der, der, e hq]
  simp only [stretch, helix, m, r, map_add, map_mul, map_natCast,
    zero_mul, zero_add, mul_zero, mul_one, one_mul, map_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem profiles (hk : k ≼ₐ 1) (e : EqOn f (helix n k) center) (hq : q ∈ center) :
    F n f q = (4 * k) * heart n k q ∧
    P n f q = (2 * m n) * heart n k q ∧
    R n f q = 0 := by
  obtain ⟨a', c', d'⟩ := components hk e hq
  rw [F, P, R, a', c', d']
  simp only [mul_assoc cI, polar_pair, cre_mul, cim_mul, cre_cI, cim_cI,
    cre_ofReal, cim_ofReal, heart]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem weight_heart (n : ℕ) (hk : k ≼ₐ 1) : Weight .core (2 * n) (heart n k) := by
  have hr := radial_weight (S := .core) hk (n + 1)
  have hd := (Weight.const (S := .core) (jump_limited hk (n + 1))).mul₀ (radial_weight hk (n + 2))
  have ha := (Weight.const Arch.two).mul₀ (Weight.fst (S := .core))
  have hs : Weight .core 0 (fun q => stretch n k q.1) :=
    ((Weight.const (Arch.natCast _)).mul₀ hr).add
      ((ha.mul hd).mono (Nat.zero_le _))
  exact (ha.pow n).mul (hr.mul₀ hs)

theorem weight_profiles (hk : k ≼ₐ 1) (hf : RegularOn f page) (e : EqOn f (helix n k) center) :
    Weight .core (2 * n) (F n f) ∧ Weight .core (2 * n - 2) (spin n f) := by
  obtain ⟨hF, hP, hR⟩ := regular n hf
  have h := weight_heart n hk
  have v : Weight .core (2 * n) (P n f) :=
    ((Weight.const (Arch.mul_unit Arch.two (Arch.natCast _))).mul₀ h).congr_center hP
      (fun _ hq => (profiles hk e hq).2.1)
  have u : Weight .core (2 * n) (R n f) :=
    Weight.zero.congr_center hR (fun _ hq => (profiles hk e hq).2.2)
  have h4 : (4 : 𝓡) ≼ₐ 1 := by simpa using Arch.natCast 4
  exact ⟨((Weight.const (Arch.mul_unit h4 hk)).mul₀ h).congr_center hF
      (fun _ hq => (profiles hk e hq).1),
    (v.der .a).sub ((u.der .z).mono (Nat.sub_le_sub_left (by decide) _))⟩

-- Positive first-order arithmetic along the area variable.
private def Warm (q : Chart) (g : Profile) : Prop :=
  0 ≤ g q ∧ ∃ t, 0 ≤ t ∧ HasRegularDerivAlongAt q (1, 0) g t

private theorem Warm.const {c : 𝓡} (hc : 0 ≤ c) : Warm q (fun _ => c) :=
  ⟨hc, _, le_rfl, .const _⟩

private theorem Warm.add {g h : Profile} :
    Warm q g → Warm q h → Warm q (fun p => g p + h p)
  | ⟨a, _, b, d⟩, ⟨c, _, u, e⟩ => ⟨add_nonneg a c, _, add_nonneg b u, d.add e⟩

private theorem Warm.mul {g h : Profile} :
    Warm q g → Warm q h → Warm q (fun p => g p * h p)
  | ⟨a, _, b, d⟩, ⟨c, _, u, e⟩ =>
    ⟨mul_nonneg a c, _, add_nonneg (mul_nonneg b c) (mul_nonneg a u), d.mul e⟩

private theorem Warm.pow {g : Profile} (m : ℕ) :
    Warm q g → Warm q (fun p => g p ^ m)
  | ⟨a, _, b, d⟩ => ⟨pow_nonneg a m, _, by positivity, d.pow m⟩

private theorem da_positive (hk : k ≼ₐ 1) (hk0 : 1 ≤ k)
    (e : EqOn f (helix n k) center) (hq : q ∈ center) (hx : 0 ≤ q.1) :
    0 ≤ da (F n f) q := by
  have hfg : F n f =ᶠ[𝓝 q] (fun p => (4 * k) * heart n k p) :=
    eventuallyEq_of_mem (op_center.mem_nhds hq) (fun _ hp => (profiles hk e hp).1)
  have pk := pass hk
  have hq' : q.1 ∈ areas := ⟨hq.1.1, hx⟩
  have hr (l) : Warm q (fun p => radial l k p.1) :=
    ⟨pk.nonneg l hq', _, mul_nonneg zero_le_one
      (mul_nonneg (jump_nonneg ..) (pk.nonneg _ hq')), radial_cdat pk l hq.1 _⟩
  have ha : Warm q (fun p => 2 * p.1) :=
    (Warm.const zero_le_two).mul ⟨hx, _, zero_le_one, HasRegularDerivAlongAt.id.fst⟩
  have hs : Warm q (fun p => stretch n k p.1) :=
    ((Warm.const (Nat.cast_nonneg _)).mul (hr (n + 1))).add
      (ha.mul ((Warm.const (jump_nonneg ..)).mul (hr (n + 2))))
  have k' := zero_le_one.trans hk0
  have w : Warm q (fun p => 4 * k * heart n k p) :=
    (Warm.const (by positivity)).mul ((ha.pow n).mul ((hr (n + 1)).mul hs))
  obtain ⟨_, _, t, d⟩ := w
  exact t.trans_eq (((cds_congr_nhds hfg [(1, 0)]).trans d.2).symm)

/-- Transverse term available to compensate errors of the steady field. -/
theorem lower (hk : k ≼ₐ 1) (hk0 : 1 ≤ k) (e : EqOn f (helix n k) center)
    (hq : q ∈ center) (hx : 0 ≤ q.1) :
    q.1 ^ n ≤ guard k ^ 2 * min (F n f q) (axial (F n f) q) := by
  have ge : F n f q ≤ axial (F n f) q :=
    le_add_of_nonneg_right (mul_nonneg hx (da_positive hk hk0 e hq hx))
  rw [min_eq_left ge, (profiles hk e hq).1, heart]
  have hx' : q.1 ∈ areas := ⟨hq.1.1, hx⟩
  have hr := radial_ge hk (n + 1) hx'
  have hs : r n k q.1 ≤ stretch n k q.1 :=
    (le_mul_of_one_le_left ((pass hk).nonneg _ hx')
      (show 1 ≤ m n by simp [m])).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (mul_nonneg (jump_nonneg ..) ((pass hk).nonneg _ hx'))))
  have hb : 1 ≤ guard k * stretch n k q.1 :=
    hr.trans (mul_le_mul_of_nonneg_left hs (cexp_nonneg _))
  have hc : 1 ≤ 4 * k := one_le_mul_of_one_le_of_one_le (by norm_num) hk0
  have h : 1 ≤ 4 * k * (2 ^ n * ((guard k * r n k q.1) * (guard k * stretch n k q.1))) :=
    one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_mul_of_one_le_of_one_le hr hb))
  refine (le_mul_of_one_le_left (pow_nonneg hx _) h).trans_eq ?_
  ring

end Rotor

end HarmonicTransfer.Cap

end

end OAI.MathematicalPhysics.NavierStokes
