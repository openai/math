module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.Analysis.AsymptoticField.ScalarLine
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Arclength in the moving geometry

* Arclength change on the reference meridian, at fixed time or with time as
  a parameter. Local persistence of units.
* Rates of strain, in particular a periodic-in-label integral (`accel`) of the
  microscopic-macroscopic discrepancy; equivalently the derivative in time
  of normalized arclength, times the length.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField ScalarLine Set Meridian
open scoped FastCol

variable [Scale]

/-! ## Calculus helpers -/

section

variable {A B C : Type} {A₀ B₀ C₀ : ℕ → Type}
variable [NormedAddCommGroup A] [NormedSpace 𝓡 A]
variable [NormedAddCommGroup B] [NormedSpace 𝓡 B]
variable [NormedAddCommGroup C] [NormedSpace 𝓡 C]

variable [Model A A₀] [Model B B₀] [Model C C₀]

theorem regular_right {f : A × B → C} (hf : Regular f) (t) : Regular (fun x => f (t, x)) :=
  hf.after (.prod (.const t) .id)

end

section
variable {f : 𝓡 × 𝓡 → 𝓡}

theorem regular_prim (hf : Regular f) :
    Regular (fun p : 𝓡 × 𝓡 => intervalIntegral 0 p.2 (fun x => f (p.1, x))) :=
  prim_regular (hf.after (.prod RegularOn.id.fst.fst RegularOn.id.snd)) RegularOn.id.snd

theorem cds_total (hf : Regular f) (a b t) (vs : List 𝓡) :
    cds univ vs (fun t => intervalIntegral a b (fun x => f (t, x))) t =
    intervalIntegral a b (fun x => cds univ (vs.map fun v => (v, 0)) f (t, x)) := by
  refine (RegularOn.cds_intervalIntegral_const_open (f := fun t x => f (t, x))
    hf.onSet isOpen_univ (mem_univ t) vs).trans ?_
  exact intervalIntegral_congr fun x _ => (hf.atPoint (x := (t, x))).cds_left _

variable {g : 𝓡 → 𝓡}

theorem prim_add {a : 𝓡} (hg : NearlyInternal g) (hp : Function.Periodic g a) (x) :
    intervalIntegral 0 (x + a) g = intervalIntegral 0 x g + intervalIntegral 0 a g := by
  rw [← intervalIntegral_period hg hp x, intervalIntegral_add_adjacent hg.onSet hg.onSet]

end

theorem norm_plane_dot_self (v : Plane) : ‖Meridian.dot v v‖ = ‖v‖ ^ 2 := by
  unfold Meridian.dot
  have h₁ := mul_self_nonneg v.1
  have h₂ := mul_self_nonneg v.2
  rw [Prod.norm_def]
  trop [norm_mono h₁ (le_add_of_nonneg_right h₂), norm_mono h₂ (le_add_of_nonneg_left h₁)]

/-! ## Basic identities -/

variable [MovingLoop]

theorem regular_r : Regular r := regular_Y.fst

theorem period_r : Function.Periodic r (0, 1) :=
  fun p => congrArg Prod.fst (period_Y p)

theorem regular_m : Regular m :=
  (regular_g.cd uniqueDiffOn_univ _).div regular_g (fun p _ => (g_pos p).ne')

theorem period_m : Function.Periodic m (0, 1) := by
  intro p
  rw [m, m, period_g, periodic_dirDerivWithin period_g]

theorem jet_m (p) : JetBound (cap p) m p 1 := by
  have hg := jet_g p
  have he : (1, 0) ∈ cap p := ⟨norm_one.le,
    norm_zero.trans_le (inv_nonneg.mpr (norm_nonneg _))⟩
  rw [← div_self (norm_ne_zero_iff.mpr (g_pos p).ne')]
  exact (hg.cd he).div hg (g_pos p).ne' le_rfl

theorem regular_inv_g : Regular (fun p => (g p)⁻¹) :=
  regular_g.inv (fun p _ => (g_pos p).ne')

theorem jet_inv_g (p) : JetBound (cap p) (fun p => (g p)⁻¹) p ‖g p‖⁻¹ :=
  (jet_g p).inv (g_pos p).ne' le_rfl

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {f : Plane → E} {A : ℝ} {p : Plane}

theorem jet_dirDerivWithin_label_dir (hf : JetBound (cap p) f p A) :
    JetBound (cap p) (dirDerivWithin univ (0, 1) f) p (A * ‖g p‖) := by
  simpa using hf.dirDerivWithin_of_smul_mem (inv_ne_zero (g_pos p).ne')
    (show (g p)⁻¹ • ((0, 1) : Plane) ∈ cap p from ⟨by simp, by simp⟩)

/-- Cheap arclength derivative. -/
theorem jet_arc_deriv [ModelVectorSpace E E₀] (hf : JetBound (cap p) f p A) :
    JetBound (cap p) (fun q => (g q)⁻¹ • dirDerivWithin univ (0, 1) f q) p A :=
  ((jet_inv_g p).smul (jet_dirDerivWithin_label_dir hf)).mono (by trop [g_norm_pos p, hf.nonneg])

end

theorem regular_tangent : Regular tangent := regular_inv_g.smul (regular_Y.cd uniqueDiffOn_univ _)

/-! ## Persistence -/

section

variable {p q : Plane}

-- To avoid a circular argument with the spatial scale itself, first use
-- persistence on the reciprocal metric.

theorem norm_g_eq (ht : ‖q.1 - p.1‖ < 1) (hx : ‖q.2 - p.2‖ < ‖g p‖⁻¹) :
    ‖g q‖ = ‖g p‖ := by
  have h : ‖(g q)⁻¹‖ = ‖(g p)⁻¹‖ := by
    refine (chord_stable (x := p) (y := q) regular_inv_g isOpen_univ (fun _ _ => trivial)
      (fun t _ B hB hp hz => ?_)).1
    rw [norm_inv] at hp hz
    refine (jet_inv_g _).dirDerivWithin_lt hB (SlackAt.prod
      (.ball_one ((div_le_one hB).mpr hz) ht) (.ball ?_))
    rw [div_mul_eq_mul_div, div_lt_iff₀ hB]
    exact mul_lt_mul_of_pos_left (hx.trans_le hp)
      (inv_pos.mpr (g_norm_pos _))
  simpa only [norm_inv, inv_inj] using h

private theorem persists {f : Plane → 𝓡} (hf : Regular f)
    (hj : ∀ p, JetBound (cap p) f p ‖f p‖) (hp : 0 < ‖f p‖)
    (ht : ‖q.1 - p.1‖ < 1) (hx : ‖q.2 - p.2‖ < ‖g p‖⁻¹) :
    ‖f q - f p‖ < ‖f p‖ := by
  refine (chord_stable hf isOpen_univ (fun _ _ => trivial)
    (fun t h B hB _ hz => ?_)).2 hp
  have hs (d : 𝓡) : ‖t • d‖ ≤ ‖d‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (col_unit_le h)
  have hg : ‖g (p + t • (q - p))‖ = ‖g p‖ := by
    apply norm_g_eq
    · rw [Prod.fst_add, add_sub_cancel_left]
      exact (hs _).trans_lt ht
    · rw [Prod.snd_add, add_sub_cancel_left]
      exact (hs _).trans_lt hx
  have hr := (div_le_one hB).mpr hz
  exact (hj _).dirDerivWithin_lt hB (SlackAt.prod (.ball_one hr ht)
    (.ball_one hr (by rw [hg]; exact hx)))

theorem norm_g_sub_lt (ht : ‖q.1 - p.1‖ < 1) (hx : ‖q.2 - p.2‖ < ‖g p‖⁻¹) :
    ‖g q - g p‖ < ‖g p‖ := persists regular_g jet_g (g_norm_pos p) ht hx

variable [Params] [Wind] [Room]

theorem norm_r_sub_lt (ht : ‖q.1 - p.1‖ < 1) (hx : ‖q.2 - p.2‖ < ‖g p‖⁻¹) :
    ‖r q - r p‖ < ‖r p‖ := persists regular_r Room.jet_r (r_norm_pos p) ht hx

theorem norm_r_eq (ht : ‖q.1 - p.1‖ < 1) (hx : ‖q.2 - p.2‖ < ‖g p‖⁻¹) :
    ‖r q‖ = ‖r p‖ := um_eq_of_near (norm_r_sub_lt ht hx)

/-! ## Tangent estimates -/

theorem jet_tangent (p) : JetBound (cap p) tangent p 1 :=
  jet_arc_deriv (Room.jet_Y p)

theorem jet_tangent_r (p) : JetBound (cap p) (fun q => (tangent q).1) p ‖r p‖ := by
  have e q : (tangent q).1 = (g q)⁻¹ • dirDerivWithin univ (0, 1) r q := by
    unfold tangent r
    rw [(regular_Y.atPoint (x := q)).cdr.dirDerivWithin_fst]
    rfl
  simp_rw [e]
  exact jet_arc_deriv (Room.jet_r p)

theorem norm_tangent (p) : ‖tangent p‖ = 1 := by
  have l := norm_plane_dot_self (tangent p)
  rw [Room.tangent_unit, norm_one] at l
  trop [l]

theorem norm_wedge_nu_tangent (p) : ‖wedge (nu p) (tangent p)‖ = 1 := by
  refine le_antisymm ((norm_wedge_le ..).trans ?_) ?_
  · simpa [norm_tangent] using (Room.jet_nu p).norm
  · exact col_half_norm.symm.trans_le (norm_mono (half_pos zero_lt_one).le (Room.det_nu p))

end

/-! ## Reparametrization -/

theorem regular_arc : Regular arc := regular_prim regular_g

theorem regular_len : Regular len := regular_arc.after (.prod .id (.const 1))

theorem stretch_arc (t) : Road (fun x => arc (t, x)) (fun x => g (t, x)) :=
  road_prim (regular_right regular_g t) (fun _ => g_pos _) (fun _ => one_le_g _)

theorem arc_add_one (t x) : arc (t, x + 1) = arc (t, x) + len t := by
  refine prim_add (regular_right regular_g t).ni (fun y => ?_) x
  simpa using period_g (t, y)

theorem dirDerivWithin_arc (p) : dirDerivWithin univ (0, 1) arc p = g p :=
  (hasDerivAt_dirDerivWithin_right (regular_arc.atPoint (x := p)).diff).unique
    ((stretch_arc p.1).hd p.2)

theorem regular_label : Regular label :=
  Road.regular_joint (F := Function.curry arc) regular_arc stretch_arc

theorem arc_zero (t) : arc (t, 0) = 0 := intervalIntegral_same ..

theorem strictMono_arc (t) : StrictMono fun x => arc (t, x) := (stretch_arc t).strict

theorem len_pos (t) : 0 < len t :=
  arc_zero t ▸ strictMono_arc t zero_lt_one

theorem one_le_len (t) : 1 ≤ ‖len t‖ :=
  norm_one.symm.trans_le (prim_expand (regular_right regular_g t) (fun _ => one_le_g _) 1)

theorem label_arc (t x) : label (t, arc (t, x)) = x := (stretch_arc t).left x

theorem arc_label (t s) : arc (t, label (t, s)) = s := (stretch_arc t).right s

theorem dirDerivWithin_label (p) : dirDerivWithin univ (0, 1) label p = (g (p.1, label p))⁻¹ :=
  (hasDerivAt_dirDerivWithin_right (regular_label.atPoint (x := p)).diff).unique
    ((stretch_arc p.1).inverse.hd p.2)

theorem norm_len_eq {t t'} (h : ‖t' - t‖ < 1) : ‖len t'‖ = ‖len t‖ := by
  suffices ∀ u v, ‖u - v‖ < 1 → ‖len u‖ ≤ ‖len v‖ from
    le_antisymm (this _ _ h) (this _ _ ((norm_sub_rev ..).trans_lt h))
  intro u v huv
  rw [← one_mul ‖len v‖]
  refine norm_intervalIntegral_le_norm_intervalIntegral
    (regular_right regular_g u).ni.onSet (regular_right regular_g v).ni.onSet
    (fun _ _ => (g_pos _).le) zero_le_one fun x _ => ?_
  rw [one_mul]
  exact (norm_g_eq huv (by simpa using (g_pos (v, x)).ne')).le

/-! ## Relative rate primitive -/

theorem regular_mu : Regular mu :=
  (regular_len.cd uniqueDiffOn_univ _).div regular_len (fun _ _ => (len_pos _).ne')

theorem dirDerivWithin_len (t) :
    dirDerivWithin univ 1 len t = intervalIntegral 0 1
      (fun x => dirDerivWithin univ (1, 0) g (t, x)) :=
  cds_total regular_g 0 1 t [1]

def strainDefect (p : 𝓡 × 𝓡) := g p * (m p - mu p.1)

theorem regular_strainDefect : Regular strainDefect :=
  regular_g.mul (regular_m.sub (regular_mu.after RegularOn.id.fst))

theorem regular_accel : Regular accel := regular_prim regular_strainDefect

theorem dirDerivWithin_accel (p) : dirDerivWithin univ (0, 1) accel p = g p * (m p - mu p.1) :=
  (hasDerivAt_dirDerivWithin_right (regular_accel.atPoint (x := p)).diff).unique
    (hasDerivAt_intervalIntegral (regular_right regular_strainDefect p.1).ni 0 p.2)

theorem dirDerivWithin_g_eq (p) : dirDerivWithin univ (1, 0) g p = g p * m p := by
  rw [m, mul_div_cancel₀ _ (g_pos _).ne']

theorem dirDerivWithin_arc_time (p) :
    dirDerivWithin univ (1, 0) arc p = accel p + mu p.1 * arc p := by
  obtain ⟨t, x⟩ := p
  rw [← (regular_arc.atPoint (x := (t, x))).dirDerivWithin_left]
  refine (cds_total regular_g 0 x t [1]).trans ?_
  change intervalIntegral 0 x (fun y => dirDerivWithin univ (1, 0) g (t, y)) =
    intervalIntegral 0 x (fun y => strainDefect (t, y)) +
      mu t • intervalIntegral 0 x (fun y => g (t, y))
  have hg := (regular_right regular_g t).ni.mono (subset_univ (uIcc 0 x))
  rw [← intervalIntegral_smul hg, ← intervalIntegral_add
    (regular_right regular_strainDefect t).ni.onSet
    ((NearlyInternalOn.const (mu t)).smul hg)]
  refine intervalIntegral_congr fun y _ => ?_
  rw [dirDerivWithin_g_eq, strainDefect, smul_eq_mul]
  ring

theorem accel_one (t) : accel (t, 1) = 0 := by
  have e := dirDerivWithin_arc_time (t, 1)
  rw [← (regular_arc.atPoint (x := (t, 1))).dirDerivWithin_left] at e
  change dirDerivWithin univ 1 len t = accel (t, 1) + mu t * len t at e
  rw [mu, div_mul_cancel₀ _ (len_pos t).ne'] at e
  simpa using e.symm

theorem accel_zero (t) : accel (t, 0) = 0 := intervalIntegral_same ..

theorem mu_zero_of {t} (h : ∀ x, m (t, x) = 0) : mu t = 0 := by
  simp_rw [mu, dirDerivWithin_len, dirDerivWithin_g_eq, h, mul_zero]
  simp [intervalIntegral_const]

theorem accel_zero_of {t} (h : ∀ x, m (t, x) = 0) (x) : accel (t, x) = 0 := by
  simp [accel, h, mu_zero_of h, intervalIntegral_const]

/-! ## Curve in arclength units -/

theorem dirDerivWithin_byArc (t s) :
    dirDerivWithin univ 1 (byArc t) s = tangent (t, label (t, s)) := by
  let p := (t, label (t, s))
  have l := ((regular_right regular_label t).atPoint (x := s)).cdat 1
  have e := (((HasRegularDerivAlongAt.const t).prod l).after Y regular_Y.atPoint).eqn
  unfold byArc
  rw [e, (regular_label.atPoint (x := (t, s))).dirDerivWithin_right, dirDerivWithin_label]
  rw [show ((0 : 𝓡), (g p)⁻¹) = (g p)⁻¹ • ((0, 1) : Plane) by simp, dirDerivWithin_smul_dir]
  rfl

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes
