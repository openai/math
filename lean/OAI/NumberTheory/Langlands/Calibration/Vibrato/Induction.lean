module

public import OAI.NumberTheory.Langlands.Calibration.VibratoAPI
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.Calibration.Buffered
import OAI.NumberTheory.Langlands.Calibration.Directions
import OAI.NumberTheory.Langlands.Calibration.CleftLemmas
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Mass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Many-way calibration

Inductively get *exact* local floors for
small deformations along g, cleaning up broad probes **between**
any two binary gluings.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open Price Law Filter Topology
open scoped Real

namespace Vibrato

open LatticeModifications

variable {C : TriCat.{0}} {P Q : Price C} {q t : ℝ} {g : C → ℝ}

private structure Note (P : Price C) (g : C → ℝ) (q t : ℝ) (Q : Price C) : Prop where
  close : P.Close Q (1/100)
  error : P.Error Q.Z (1/100)
  z (X : C) : Q.Z X = P.Z X + (t * g X) • ray (q+1/2)

private lemma Note.read (n : Note P g q t Q) (X : C) :
    turnIm q (Q.Z X) = turnIm q (P.Z X) + t * g X := by
  rw [n.z, turnIm_add, turnIm_smul, turnIm_ray,
    show π * (q+1/2 - q) = π/2 by ring, Real.sin_pi_div_two, mul_one]

private lemma notes [Deformation] (cp : P.Complete) (h : Vector P g) (q : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ Q, Note P g q t Q := by
  obtain ⟨K,b⟩ := h.bound
  have lim : Tendsto (fun t => |t| * K) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.mul_const K
  filter_upwards [lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/1000))] with t a
  let Z (X : C) := P.Z X + (t * g X) • ray (q+1/2)
  have c : IsCharge Z := by
    intro _ _ _ e
    simp only [Z, P.add e, h.charge e, mul_add, add_smul]
    exact add_add_add_comm ..
  have error : P.Error Z (1/1000) := by
    intro X
    rw [show Z X - P.Z X = _ from add_sub_cancel_left ..,
      norm_smul, norm_ray, mul_one, Real.norm_eq_abs]
    exact (b.smul t).mono a X
  obtain ⟨Q,_,z,d⟩ := Deformation.exists_price P Z _ cp c
    (by norm_num) (by norm_num) error
  rw [← z] at error
  have i := d.mono (arc_le (by norm_num) (by norm_num))
  have close := i.close error (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Q, close.mono (by norm_num), error.mono (by norm_num), congrFun z⟩

private lemma Note.supported (n : Note P g q t Q) :
    Supported P (Q.r q) (q-1/5) (q+1+1/5) :=
  ⟨fun _ h => Q.r_low (Q.low_mono (n.close.disp.low h) (by linarith)),
    fun _ h => Q.r_ge (Q.high_ge (Q.high_mono (n.close.disp.high h) (by linarith)))⟩

private lemma Note.bound (n : Note P g q t Q) : Bound P (Q.r q) 4 := by
  intro X
  rw [abs_of_nonneg (Q.r_nonneg ..)]
  refine (Q.r_le_mass q X).trans ((n.close.mass X).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (P.mass_nonneg _)
  have h := Real.add_one_le_exp (-(1/100))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

/- Clean up. Input a broad probe whose support window and Euler
correspond approximately and exactly (respectively) to the child
angle q+1/2. The Euler deformation coefficient at that angle is
`k*t`, arranged so that wedging at a small angle yields the q-floor
for a note of coefficient `t`. -/

private noncomputable def s := Real.sin (π * (1/100))
private noncomputable def c := Real.cos (π * (1/100))
private noncomputable def k := -c / s

private lemma s_pos : 0 < s :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma c_pos : 0 < c :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma small : |s| * 4 ≤ 1/4 := by
  rw [abs_of_pos s_pos, s]
  linarith [Real.sin_le (by positivity : 0 ≤ π * (1/100)), Real.pi_le_four]

private lemma price (q t x : ℝ) (z : ℂ) :
    turnIm q z + t * x =
      c⁻¹ * (turnIm (q+1/100) z - s * (turnIm (q+1/2) z + k*t*x)) := by
  rw [turnIm_change (q+1/100) q z, turnIm_add_half,
    show π * (q-(q+1/100)) = -(π*(1/100)) by ring,
    Real.sin_neg, Real.cos_neg, ← s, ← c, k]
  have := s_pos; have := c_pos
  field_simp
  ring

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Calc]
  {S : ActionA C.ac A} {r u : Region S}

private lemma cheaper (pad : Cushion P r u) {w : C → ℝ} (h : u.Gains w)
    {p b : ℝ} (support : Supported P w (p+1/8) b)
    (bound : Bound P w (1/4)) {X : C} (x : r X)
    (low : P.Low (p+1-1/8) X) : w X ≤ P.r p X := by
  have sine : 1/4 ≤ Real.sin (π * (1/8)) := by
    rw [show π * (1/8) = π/2 * (1/4) by ring]
    exact Real.le_sin_mul (by norm_num) (by norm_num)
  let a := P.cut (p+1/8) X
  obtain ⟨i,j⟩ := pad.cut a x
  rw [P.r_split p a]
  refine (h.triangle_mem a.ext i j).trans (add_le_add ?_ ?_)
  · rw [P.r_of_icc ⟨P.high_ge (P.high_mono a.high (by linarith)),
      P.low_mono (a.low_A low) (by linarith)⟩]
    exact ((le_abs_self _).trans (bound _)).trans
      ((mul_le_mul_of_nonneg_right sine (P.mass_nonneg _)).trans
        (P.sin_mass_le (by norm_num) (by norm_num) ⟨P.high_ge a.high, a.low_A low⟩))
  · rw [support.low a.low]
    exact P.r_nonneg ..

omit [Abel A] [Measured A] [TensorMeasured A] [Calc] in
private lemma buffer (h : Pad P r u) (d : P.Disp Q (1/8)) : Cushion Q r u :=
  ⟨h.le, h.cut d⟩

variable [AllLengths A] [EnvelopeAPI] [Lifting.DeformationAPI]

private lemma clean (join : JoinPrinciple A) (reg : Regular S) (lit : Lit S P)
    (pad : Spread P r u) (n : Note P g q t Q)
    {H : Price C} {w f : C → ℝ}
    (h : Note P f (q+1/2) (k*t) H) (same : ∀ X, u X → g X = f X)
    (m : Middle P u H (q+1/2) w) : r.Gains (Q.r q) := by
  obtain ⟨_,_,_,v,z,_,_,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := pad
  have zu : z ≤ u := a₆.le.trans (a₇.le.trans a₈.le)
  have vu := a₅.le.trans zu
  have d := n.close.disp.mono (by norm_num : (1:ℝ)/100 ≤ 1/8)
  have e := (Disp.refl P).mono (by norm_num : (0:ℝ) ≤ 1/8)
  let p := q+1/100
  let b := p+1-1/8
  have probe : u.Gains (s • w) := m.gains.smul s_pos.le
  suffices y : Buffered P Q p b q c⁻¹ (s • w) v from
    y.floor join (buffer a₁ d) (buffer a₂ d) (buffer a₃ e) (buffer a₄ e)
      reg (lit _) (probe.mono vu)
  have sp : Supported P (s • w) (p+1/8) (b+1) :=
    let sp : Supported P w (p+1/8) (b+1) :=
      m.supported.wide (by dsimp [p]; linarith) (by dsimp [b,p]; linarith)
    ⟨fun _ i => by simp [sp.low i], fun _ i => by simp [sp.high i]⟩
  exact {
    after := by dsimp [b]; linarith
    narrow := by dsimp [b]; linarith
    supported := sp.wide (by linarith) le_rfl
    small := fun {_} => cheaper (buffer a₅ e) (probe.mono zu) sp ((m.bound.smul s).mono small)
    lower := fun _ i => Q.high_mono (n.close.disp.high i) (by dsimp [p]; linarith)
    upper := fun _ i => P.high_mono (n.close.disp.symm.high i) (by dsimp [b,p]; linarith)
    pos := inv_pos.mpr c_pos
    charge := fun X x => by
      have xu := vu _ x
      rw [n.read, chi_smul, Pi.smul_apply, smul_eq_mul, m.euler _ xu, h.read, same _ xu]
      exact price q t _ _ }

variable [LocalAPI A]

omit [AllLengths A] [EnvelopeAPI] [Lifting.DeformationAPI] in
private lemma leaf (reg : Regular S) (lit : Lit S P) (cp : P.Complete)
    (ok : g ∈ dir S P) (n : Note P g q t Q) (u : Region S) : Middle P u Q q (Q.r q) := by
  suffices h : Probe S (Q.r q) from
    ⟨h.gains u, n.supported, n.bound, fun X _ => h.chi_floor X⟩
  refine (LocalAPI.deform reg lit cp (n.close.disp.mono (by norm_num)) n.error).mpr ?_ q
  constructor
  · have e : (fun X => (Q.Z X).re) =
        (fun X => (P.Z X).re) + (ray (q+1/2)).re • (t • g) := by
      funext X
      simp [n.z]
      ring
    rw [e]
    exact (dir S P).add_mem lit.admits.1 ((dir S P).smul_mem _ ((dir S P).smul_mem _ ok))
  · have e : (fun X => (Q.Z X).im) =
        (fun X => (P.Z X).im) + (ray (q+1/2)).im • (t • g) := by
      funext X
      simp [n.z]
      ring
    rw [e]
    exact (dir S P).add_mem lit.admits.2 ((dir S P).smul_mem _ ((dir S P).smul_mem _ ok))

variable [Deformation] [CleftAPI A]

private lemma play (join : JoinPrinciple A) (reg : Regular S) (lit : Lit S P)
    (cp : P.Complete) (v : Vector P g)
    (tree : VibratoTree P g r) (q : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Q, Note P g q t Q → r.Gains (Q.r q) := by
  have lim : Tendsto (fun t => k*t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul k
  induction tree generalizing q with
  | leaf pad ok same =>
    filter_upwards [lim.eventually (notes cp (vector_of_dir ok) (q+1/2))]
      with t n Q h
    obtain ⟨_,n⟩ := n
    exact clean join reg lit pad h n same (leaf reg lit cp ok n _)
  | fork pad split _ _ left right =>
    filter_upwards [lim.eventually (left (q+1/2)), lim.eventually (right (q+1/2)),
      lim.eventually (notes cp v (q+1/2))] with t l a n Q h
    obtain ⟨_,n⟩ := n
    obtain ⟨_,m⟩ := CleftAPI.step reg (n.close.mono (by norm_num)) split (l _ n) (a _ n)
    exact clean join reg lit pad h n (fun _ _ => rfl) m

public theorem api (join : JoinPrinciple A) : VibratoAPI A := by
  constructor
  intro C S P g r reg lit cp charge bound tree full
  have v : Vector P g := ⟨charge,bound⟩
  obtain ⟨t,ht,h,Q,n⟩ := (eventually_mem_nhdsWithin.and
    (((play join reg lit cp v tree 0).and (notes cp v 0)).filter_mono
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))).exists
  change t ≠ 0 at ht
  have a := (h Q n).toProbe full
  have broad : Broad P (Q.r 0) :=
    ⟨.inl (n.supported.wide (by norm_num) (by norm_num)), 4,n.bound⟩
  have e := (dir S P).sub_mem (a.mem_dir broad) lit.admits.2
  have eq : chi (Q.r 0) - (fun X => (P.Z X).im) = t • g := by
    funext X
    rw [Pi.sub_apply, a.chi_floor, n.read, turnIm_zero_left, add_sub_cancel_left]
    rfl
  rw [eq] at e
  simpa [ht] using (dir S P).smul_mem t⁻¹ e

end Vibrato
end OAI.NumberTheory.Langlands.Calibration
