module

public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Wave
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Keys
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearTransfer.Poisson
public import OAI.Analysis.AsymptoticField.Trapezoid
import Mathlib.Tactic.LinearCombination


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open ShearTransfer

/-!
## Echo annulment
-/

namespace Slope

variable [p : Params]

/-- Common z-key range. -/
abbrev Z := cpowN (p.B 800 * 0.86)

def area (f : 𝓡 → 𝓡) := intervalIntegral (-Z) Z f

/-- Extrapolate to h = 0 from h ∈ [1/2,1]. -/
abbrev q := Quad.origin

/-- Distance scale for echo translations. -/
abbrev δ := cpowN (2 * p.B 525 + p.S 207.98)

/-- Add echo corrections to f. -/
abbrev echoes := Quad.echo δ

lemma Zpos : 0 < Z := cpowN_pos _

variable {f g : 𝓡 → 𝓡}

def Inside (f : 𝓡 → 𝓡) := ∀ x, f x ≠ 0 → ‖x‖ < ‖Z‖

lemma in_bounds {x : 𝓡} (hx : ‖x‖ < ‖Z‖) : x ∈ Icc (-Z) Z :=
  abs_le.mp (col_abs_lt Zpos.le hx).le

lemma slide (hf : NearlyInternal f) (hg : NearlyInternal g) (hs : Inside f) {d : 𝓡} (hd : ‖d‖ < ‖Z‖) :
    area (fun x => g x * f (x - d)) = area (fun x => g (x + d) * f x) := by
  exact (Quad.intervalIntegral_slide hf hg fun _ ne =>
    ⟨in_bounds (hs _ ne), in_bounds (by trop [hs _ ne, hd])⟩).symm

section
variable [Separated p]

lemma echoes_inside (hf : Inside f) : Inside (echoes f) := by
  intro z hz
  by_contra! big
  apply hz
  rw [echoes, Quad.echo_eq]
  · exact not_ne_iff.mp fun ne => big.not_gt (hf z ne)
  · intro h hh
    by_contra ne
    trop [big, Quad.norm_sample hh, hf _ ne]

/-- Annuls any test analytic on the echo scale at support of f. -/
lemma annul (hf : NearlyInternal f) (hg : NearlyInternal g) (hs : Inside f)
    (ht : ∀ x, f x ≠ 0 → IsTate (fun h => g (x + δ * h))) :
    area (fun z => g z * echoes f z) = 0 := by
  exact Quad.cancel hf hg (fun _ ne => ⟨in_bounds (hs _ ne),
    fun _ hh => in_bounds (by trop [hs _ ne, Quad.norm_sample hh])⟩) ht

end

/-! ## Two speeds -/

variable (v : Speed)

/-- Reciprocal L octave. -/
def ε : Speed → 𝓡
  | .low => cpowN (-p.B 525 - p.S 207.5)
  | .high => cpowN (-1.05 * p.B 700)

def L (h : 𝓡) := (ε v * h)⁻¹

/-- Disc radius used for slope synthesis. -/
def radius : Speed → 𝓡
  | .low => cpowN (2 * p.B 525 - p.S 207.75)
  | .high => cpowN (-1.02 * p.B 700)

theorem εpos : 0 < ε v := by cases v <;> exact cpowN_pos _

variable {T η r θ h : 𝓡}

lemma eh (hh : h ∈ Quad.sample) : 0 < ε v * h :=
  mul_pos (εpos _) (lt_of_lt_of_le (by norm_num) hh.1)

lemma L_pos (hh : h ∈ Quad.sample) : 0 < L v h := inv_pos.mpr (eh v hh)

lemma niL : NearlyInternalOn (L v) Quad.sample :=
  ((NearlyInternalOn.const _).mul NearlyInternalOn.id).inv
    fun _ hh => (eh v hh).ne'

/-- Effective program input is z − anchor. -/
def anchor (θ h : 𝓡) := θ / L v h

lemma displacement (hh : h ∈ Quad.sample) (z : 𝓡) :
    η + L v h * (T - (z + anchor v θ h)) = η - θ + L v h * (T - z) := by
  rw [anchor, ← sub_sub, mul_sub, mul_div_cancel₀ _ (L_pos v hh).ne',
    ← add_sub_assoc, add_sub_right_comm]

section
variable [Separated p]

lemma radius_fit : ‖radius v‖ < ‖Z‖ := by cases v <;> unfold radius <;> trop

lemma L_size (hh : h ∈ Quad.sample) : 1 ≤ ‖L v h‖ ∧ ‖L v h‖ ≤ swift 1.058 := by
  cases v <;> unfold L ε <;> constructor <;> trop [Quad.norm_sample_eq hh]

end

/-- Program at this resolution. -/
structure Ink (f : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternal f
  inside : Inside f
  echoNI : NearlyInternal (echoes f)
  tate (x d : 𝓡) : ‖d‖ ≤ ‖radius v‖ → IsTate (fun u => echoes f (x + d * u))

/-- Near regime: poles near T + θ/L within the Tate radius. -/
def Near (θ η r : 𝓡) :=
  max ‖r * ε v‖ ‖(η - θ) * ε v‖ ≤ ‖radius v‖

/-- Remote regime: want zero; poles far from all z + θ/L
with z in the original program support, even at echo scale. -/
def Remote (f : 𝓡 → 𝓡) (θ T η r : 𝓡) :=
  f T = 0 ∧ ∀ h ∈ Quad.sample, ∀ z, f z ≠ 0 →
    ‖L v h‖ * ‖δ‖ < max ‖η - θ + L v h * (T - z)‖ ‖r‖

/-- Conditions on the evaluation point at this speed. -/
structure Range (f : 𝓡 → 𝓡) (θ T η r : 𝓡) : Prop where
  time : ‖T‖ < ‖Z‖
  anchor : ‖θ‖ < ‖Z‖
  pos : 0 < r
  base : (cost 800.2)⁻¹ ≤ ‖r‖
  here : echoes f T = f T
  cases : Near v θ η r ∨ Remote v f θ T η r

/-! ### Poisson extrapolation -/

lemma move (hf : NearlyInternal f) (hs : Inside f) (ht : ‖T‖ < ‖Z‖) :
    area f = area (fun z => f (T + z)) := by
  simpa [add_comm _ T] using (slide hf (NearlyInternalOn.const 1) hs
    (d := -T) (by rwa [norm_neg])).symm

/-- Poisson weights resulting from dividing out the quadratic denominator. -/
def weight (M : Moment) (η r : 𝓡) : Poisson.Weight where
  a h := M.i + (ε v * h) * (M.j - M.k * η + M.m * (η^2 - r^2))
  b h := (r * (ε v * h)) * (2 * M.m * η - M.k)
  ta := .add (.const _) (.mul (.mul (.const _) .id) (.const _))
  tb := .mul (.mul (.const _) (.mul (.const _) .id)) (.const _)
  bz := by simp

/-- Test in compensated coordinate z: actual key (L, z + θ/L). -/
def test (M : Moment) (θ T η r h z : 𝓡) :=
  M.score T η r (L v h) (z + anchor v θ h)

lemma ni_test (hr : 0 < r) (M : Moment) : NearlyInternal (test v M θ T η r h) :=
  M.ni (.const _) (.const _) (.const _) (.const _) (.add .id (.const _)) fun _ _ => hr

/-- Modulo an additive constant, in u = z - T this test
is a Poisson kernel with width r/L and drift (η-θ)/L. -/
lemma kernel (hr : 0 < r) (hh : h ∈ Quad.sample) (M : Moment) (u : 𝓡) :
    test v M θ T η r h (T + u) - M.m * r =
      Poisson.kernel (r * ε v * h) ((weight v M η r).a h) ((weight v M η r).b h)
        (u - (η - θ) * ε v * h) := by
  have hL : (ε v * h) * L v h = 1 :=
    mul_inv_cancel₀ (eh v hh).ne'
  have e : u - (η - θ) * ε v * h =
      -(η + L v h * (T - (T + u + anchor v θ h))) * (ε v * h) := by
    rw [displacement v hh, ← sub_sub, sub_self, zero_sub]
    linear_combination -u * hL
  simp only [test, Moment.score, weight]
  rw [mul_assoc r, Poisson.kernel,
    eq_div_iff (Poisson.denom (mul_pos hr (eh v hh)) _).ne', e]
  generalize L v h * (T - _) = a
  generalize ε v * h = d at *
  rw [mul_pow, neg_sq, mul_pow, ← add_mul, ← mul_assoc, sub_mul,
    div_mul_cancel₀ _ (Poisson.denom hr _).ne']
  linear_combination M.i * r * d * hL

variable {v}

/-- Integral at this slope (before dividing by π). -/
def exposed (v : Speed) (f : 𝓡 → 𝓡) (θ T η r : 𝓡) (M : Moment) (h : 𝓡) :=
  area fun z => test v M θ T η r h z * echoes f z

section
variable [Separated p]

/-- Work in the shifted variable z = T + u; we may also subtract
any constant from the test, since echo compensation annuls constants. -/
lemma center (hf : Ink v f) (hg : NearlyInternal g) (ht : ‖T‖ < ‖Z‖) (c : 𝓡) :
    area (fun z => g z * echoes f z) =
      area (fun u => echoes f (T + u) * (g (T + u) - c)) := by
  have drop := annul hf.ni (NearlyInternalOn.const c) hf.inside (fun _ _ => IsTate.const _)
  have e := move ((hg.sub (NearlyInternalOn.const c)).mul hf.echoNI)
    (fun _ ne => echoes_inside hf.inside _ (right_ne_zero_of_mul ne)) ht
  simp_rw [mul_comm (echoes f _)]
  rw [← e]
  simp_rw [sub_mul]
  unfold area at *
  rw [intervalIntegral_sub ((hg.mul hf.echoNI).mono (subset_univ _))
    ((NearlyInternalOn.const _).mul (hf.echoNI.mono (subset_univ _))), drop, sub_zero]

lemma near (hf : Ink v f) (hw : Range v f θ T η r) (hn : Near v θ η r) (M : Moment) :
    q.apply (exposed v f θ T η r M) = cpi * M.i * f T := by
  let t : Poisson.Tester := ⟨r * ε v, (η - θ) * ε v, mul_pos hw.pos (εpos _), Z, Zpos,
    (show _ ≤ _ from hn).trans_lt (radius_fit v)⟩
  let w := weight v M η r
  let g u := echoes f (T + u)
  have e := t.extrapolate w hn (f := g)
    (hf.echoNI.after ((NearlyInternalOn.const _).add NearlyInternalOn.id))
    (hf.tate _ _ le_rfl)
  have g0 : g 0 = f T := by simp [g, hw.here]
  have w0 : w.a 0 = M.i := by simp [w, weight]
  rw [g0, w0, mul_comm (f T)] at e
  refine (q.congr (fun h hh => ?_)).trans e
  rw [exposed, center hf (ni_test _ hw.pos _) hw.time (M.m * r)]
  simp_rw [kernel _ hw.pos hh]
  rfl

end

omit p in
lemma tate_score (M : Moment) {L z d : 𝓡}
    (hd : ‖L‖ * ‖d‖ < max ‖η + L * (T - z)‖ ‖r‖) :
    IsTate (fun u => M.score T η r L (z + d * u)) := by
  have ha := (IsTate.const L).mul ((IsTate.const T).sub ((IsTate.const z).add
    ((IsTate.const d).mul IsTate.id)))
  simp only [Moment.score, div_eq_mul_inv]
  refine .mul (.mul (.add (.add (.const _) (.mul (.const _) ha))
    (.mul (.const _) (ha.pow _))) (.const _)) ?_
  rw [← norm_mul, ← norm_neg] at hd
  simp only [show ∀ u, η + L * (T - (z + d * u)) = η + L * (T - z) + -(L * d) * u by intros; ring]
  simpa only [zero_mul, add_zero] using
    Poisson.tate_recip (s := -(L * d)) (u := η + L * (T - z)) (v := r) (t := 0) (by trop)

variable [Separated p]

lemma remote (hf : Ink v f) (hw : Range v f θ T η r) (hr : Remote v f θ T η r)
    (hh : h ∈ Quad.sample) (M : Moment) :
    exposed v f θ T η r M h = 0 := by
  refine annul hf.ni (ni_test _ hw.pos _) hf.inside (fun z hz => ?_)
  simp only [test, add_right_comm z (δ * _) (anchor ..)]
  apply tate_score
  rw [displacement v hh]
  exact hr.2 h hh z hz

/-- Exact slope synthesis (still in the continuum of z). -/
theorem octave (hf : Ink v f) (hw : Range v f θ T η r) (M : Moment) :
    q.apply (fun h => area fun z => echoes f (z - anchor v θ h) * M.score T η r (L v h) z)
      = cpi * M.i * f T := by
  trans q.apply (exposed v f θ T η r M)
  · refine q.congr (fun h hh => ?_)
    simp_rw [mul_comm (echoes f _)]
    refine slide hf.echoNI ?_ (echoes_inside hf.inside) ?_
    · exact M.ni (.const _) (.const _) (.const _) (.const _) .id fun _ _ => hw.pos
    · unfold anchor
      trop [hw.anchor, (L_size v hh).1]
  rcases hw.cases with hn | hr
  · exact near hf hw hn M
  · rw [hr.1, mul_zero, q.congr (g := fun _ => 0) (fun _ hh => remote hf hw hr hh M), q.zero]

end Slope

/-!
## Fixed keys and coefficients for track synthesis
-/

/-- Mesh of a desired count order. -/
def grid (s : ℝ) : StepCount where
  n := cceil (cpowN s)
  int := cceil_mem _
  one := one_le_int (cceil_mem _) ((cpowN_pos _).trans_le (le_cceil _))

lemma grid_size (s : ℝ) (hs : 1 ≤ Real.exp s) : ‖(grid s).n‖ = Real.exp s :=
  (norm_cceil_eq (cpowN_pos _).le (hs.trans_eq (norm_cpowN _).symm)).trans (norm_cpowN _)

namespace Slope

variable [p : Params]

abbrev mesh := grid (p.B 800.3)

abbrev Cell := Index.Range mesh
abbrev Face := Fin 2 × (Asymptotic.Quad.Node q)
abbrev Button := Face × Cell

def tag : Fin 2 → Speed := ![.low, .high]
def speed (i : Button) := tag i.1.1
def keyH (i : Button) := Asymptotic.Quad.val q i.1.2
lemma speed_sel : Select speed := Change.id.fst.fst.select.map tag
lemma h_mem (i) : keyH i ∈ Quad.sample := Asymptotic.Quad.val_mem q _
lemma h_var : Varies keyH := (Asymptotic.Quad.varVal q).pull Change.id.fst.snd

/-- The one machine for all columns, with a key for each speed /
extrapolation node / pitch sample. -/
abbrev organ : Machine where
  Key := Button
  pilot := ((0, Index.decode 0), Index.decode 0)
  keyL i := L (speed i) (keyH i)
  keyZ i := mesh.node Z (Index.encode i.2)
  kickSize := gap 801
  varL := speed_sel.branch (f := fun v i => L v (keyH i)) (fun v => h_var.comp (niL v) h_mem)
  varZ := (Varies.encode.pull Change.id.snd).comp (mesh.ni_node Z) (fun _ => trivial)
  kickSize_ne := (cpowN_pos _).ne'

attribute [local instance] organ

lemma keyL_eq (i : Button) : keyL i = L (speed i) (keyH i) := rfl
lemma norm_Z (i : Button) : ‖keyZ i‖ ≤ ‖Z‖ := mesh.norm_node Z (Index.mem _)
lemma keyL_ne (i : Button) : keyL i ≠ 0 := (L_pos _ (h_mem i)).ne'

/-- Sample program at compensated location. -/
def sample (θ : 𝓡) (i : Button) := keyZ i - θ / keyL i
lemma var_invL : Varies (fun i => (keyL i)⁻¹) := varL.ni.inv (fun _ _ => keyL_ne _)

/-- Fixed weight per button: extrapolation in h,
trapezoid integration in z, and π normalization. -/
def stamp (i : Button) := (cpi⁻¹ * (Asymptotic.Quad.wt q) i.1.2) * mesh.pitch Z
lemma stamp_var : Varies stamp :=
  ((Varies.const _).mul ((Asymptotic.Quad.varWt q).pull Change.id.fst.snd)).mul (.const _)

/-- Track coefficient. -/
def coeff (F : Speed → 𝓡 → 𝓡) (θ : 𝓡) (i : Button) :=
  stamp i * echoes (F (speed i)) (sample θ i)

variable {F : Speed → 𝓡 → 𝓡} {θ T η r : 𝓡}

lemma coeff_var (hf : ∀ v, Ink v (F v)) : Varies (coeff F θ) :=
  have s : Varies (sample θ) := by
    unfold sample; simp only [div_eq_mul_inv]
    exact varZ.sub ((Varies.const _).mul var_invL)
  stamp_var.mul (speed_sel.branch (f := fun v i => echoes (F v) (sample θ i))
    (fun v => s.comp (hf v).echoNI fun _ => trivial))

variable [Separated p]

lemma mesh_norm : ‖mesh.n‖ = cost 800.3 := grid_size _ (by trop)
lemma stamp_bound (i) : ‖stamp i‖ ≤ 1 := by
  unfold stamp
  trop [Asymptotic.Quad.norm_wt q i.1.2, mesh.norm_pitch Z, norm_cpi, mesh_norm]

lemma key_count : ‖Index.size Key‖ = cost 800.3 := by
  change ‖Index.size ((Fin 2 × (Asymptotic.Quad.Node q)) × Cell)‖ = _
  rw [Index.size_prod, Index.size_prod, Index.size_fin, Nat.cast_ofNat]
  change ‖2 * q.count.n * mesh.n‖ = _
  rw [norm_mul, norm_mul, norm_ofNat_col, q.norm_count, mesh_norm, one_mul, one_mul]

/-- Trapezoid rule: stay off the endpoints and be Tate on discs
larger than the pitch. -/
lemma area_at (f : 𝓡 → 𝓡) (hf : NearlyInternal f) (hs : Inside f)
    (ha : ∀ z d : 𝓡, ‖d‖ < (cost 800.25)⁻¹ → IsTate (fun u => f (z + d * u)))
    (k : Face) (c : 𝓡) :
    c * area f = total (fun j => (c * mesh.pitch Z) * f (keyZ (k, j))) := by
  have key : Varies (fun j => f (keyZ (k, j))) :=
    (varZ.pull ((Change.const _).prod .id)).comp hf (fun _ => trivial)
  have e := mesh.trapezoid (w := (cost 800.25)⁻¹) Zpos
    (by trop [mesh_norm, mesh.norm_pitch Z]) hf hs
    (fun z d hd => by simpa only [mul_comm d] using ha z d hd)
  rw [area, ← e, smul_eq_mul, ← total_range, ← mul_assoc]
  exact (total_smul key _).symm

/-- These coefficients solve the four scalar moment identities
at every common point of the two ranges. -/
theorem chord (hf : ∀ v, Ink v (F v)) (hw : ∀ v, Range v (F v) θ T η r)
    (M : Moment) :
    total (fun i => coeff F θ i * M.score T η r (keyL i) (keyZ i)) =
      M.i * (F .low T + F .high T) := by
  -- Clear the π normalization, and work a speed at a time.
  let b i := coeff F θ i * M.score T η r (keyL i) (keyZ i)
  let term i := cpi * b i
  have n : Varies b := (coeff_var hf).ni.mul
    (M.ni (.const _) (.const _) (.const _) varL.ni varZ.ni fun _ _ => (hw .low).pos)
  apply mul_left_cancel₀ cpi_pos.ne'
  refine (total_smul n cpi).symm.trans ?_
  have ht : Varies term := (Varies.const cpi).mul n
  change total term = _
  rw [total_prod ht, total_prod ht.total, total_fintype, Fin.sum_univ_two, ← mul_assoc, mul_add]
  suffices ∀ k, total (fun i => total fun j => term ((k, i), j)) = cpi * M.i * F (tag k) T from
    congrArg₂ _ (this 0) (this 1)
  intro k
  let v := tag k
  rw [← octave (hf v) (hw v), ← (Asymptotic.Quad.apply_pair q)]
  refine congrArg total (funext fun i => ?_)
  let h := Asymptotic.Quad.val q i
  have hh := Asymptotic.Quad.val_mem q i

  -- At this slope the continuum integral is *exactly* a trapezoid sum.
  let g z := echoes (F v) (z - anchor v θ h) * M.score T η r (L v h) z
  change _ = (Asymptotic.Quad.wt q) i * area g
  rw [area_at (k := (k, i))]
  · refine congrArg total (funext fun j => ?_)
    simp only [term, b, coeff, stamp, mul_assoc, mul_inv_cancel_left₀ cpi_pos.ne']
    rfl
  · exact ((hf v).echoNI.after (NearlyInternalOn.id.sub (.const _))).mul
      (M.ni (.const _) (.const _) (.const _) (.const _) .id fun _ _ => (hw v).pos)
  · intro z nz
    have s := echoes_inside (hf v).inside _ (left_ne_zero_of_mul nz)
    unfold anchor at s
    trop [s, (hw v).anchor, (L_size v hh).1]
  · intro z d hd
    simp only [g, add_sub_right_comm _ _ (anchor ..)]
    refine ((hf v).tate _ _ ?_).mul (tate_score M ?_)
    · cases v <;> unfold radius <;> trop [hd]
    · trop [hd, (L_size v hh).2, (hw v).base]

end Slope
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
