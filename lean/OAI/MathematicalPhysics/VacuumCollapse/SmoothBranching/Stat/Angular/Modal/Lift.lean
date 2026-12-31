module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal.Series
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Atom

/-!
# Projective lift: the deterministic angular estimate

Given a warm symbol at one shift, split it by angular width and estimate
each piece by lifting its spatial Fourier coefficient to a fixed-dimensional
cube. The result on lifted coordinates has compact support of bounded
radius, and full jet bounds; ordinary cube Fourier expansion later produces
an ℓ¹-cost separated sum.

The separation must *leave one slot unchanged*. Lift coordinates are
therefore additive across the other two slots. A trick using differences of
rank-one projections captures the angular separation with just such
coordinates. For the remote shifts the lift is trivial, as we have
arbitrarily rapid decay.

At a fixed shift we use scalar finite-support tests, writing the trilinear
form as a literal finite sum over a frequency tray. On a plain shift
slice (no symbol), insertions of bounded multipliers on the two non-peak
slots are cheap by Parseval. With a symbol represented in lifted coordinates
(`Shown`), approximate by cube Fourier expansion; its individual summands
have separated multipliers of just that kind up to scalar coefficients,
payable in ℓ¹. No truncations or multipliers on the peak array.

Finally sum the deterministic costs over widths, shifts, fiber coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Micro Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Projective

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {b : Budget} {τ ω : Bool}
    {A p q r W t : Hy ℝ} {l : Hy (Λ 3)} {c : Hy (Symbol ℂ)}

/-! ## Target representation -/

/-- Along a shift slice, this variable is known from the non-peak input.
The flag is true if the first input carries the peak estimate. -/
def side (a : Bool) (u v : V 3) := if a then u else v - u

def Shown (b : Budget) (A : Hy ℝ) (a : Bool) (f : Hy (V 3 → V 3 → ℂ)) : Prop :=
  ∃ (n : ℕ) (L R : Hy (V 3 → V n)) (F : Hy (V n → ℂ)),
    Ev (∀ u v, f u v = F (L (side a u v) + R v)) ∧
    (∀ x : Hy (V n), Ev (F x ≠ 0) → ‖x‖ ≲[b] 1) ∧
    ∀ x : Hy (V n), AllJetAt b A F x

def coord (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    X ≃L[ℝ] V (Module.finrank ℝ X) :=
  (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv

theorem mapped (L : X →L[ℝ] Y) (x : Hy X) : ‖L x‖ ≲[b] ‖x‖ := by
  vgrow []

theorem linear_steps (L : X →L[ℝ] Y) (x : Hy X) : Steps b 1 (fun y => L y) x := by
  simpa only [Steps, map_sub] using (Steps.id (x := x) (b := b)).step.map L

theorem show_on [FiniteDimensional ℝ X] {a : Bool} {f : Hy (V 3 → V 3 → ℂ)}
    (L R : Hy (V 3 → X)) (F : Hy (X → ℂ))
    (he : Ev (∀ u v, f u v = F (L (side a u v) + R v)))
    (hs : ∀ x : Hy X, Ev (F x ≠ 0) → ‖x‖ ≲[b] 1)
    (hg : ∀ x : Hy X, AllJetAt b A F x) : Shown b A a f := by
  let e := coord X
  refine ⟨_, fun u => e (L u), fun u => e (R u), fun y => F (e.symm y), ?_, ?_,
    fun y => (linear_steps e.symm.toContinuousLinearMap y).pull (hg _)⟩
  · simp only [← map_add, e.symm_apply_apply]; exact he
  · intro y hy
    simpa using (mapped e.toContinuousLinearMap (e.symm y)).trans (hs (e.symm y) hy)

theorem envelope {ι : Type} [Nonempty ι] (P : Hy (ι → Prop)) (f : Hy (ι → ℝ))
    (h : ∀ x : Hy ι, Ev (P x) → f x ≲[b] 1) :
    ∃ R : Hy ℝ, R ≲[b] 1 ∧ Ev (1 ≤ R ∧ ∀ x, P x → f x ≤ R) := by
  obtain ⟨C, hc, hp, he⟩ := b.uniform P f (fun _ => 1) h
  simp only [abs_one, mul_one] at he
  exact ⟨C+1, by ugrow [hc], (hp.and he).mono fun ⟨h, g⟩ => ⟨by linarith,
    fun x hx => (le_abs_self _).trans ((g x hx).trans (by linarith))⟩⟩

/-- Localize to bounded coordinates. -/
theorem cutoff [FiniteDimensional ℝ X] (P : Hy (X → Prop))
    (h : ∀ x : Hy X, Ev (P x) → ‖x‖ ≲[b] 1) :
    ∃ χ : Hy (X → ℝ), Ev (∀ x, P x → χ x = 1) ∧
      (∀ x : Hy X, Ev (χ x ≠ 0) → ‖x‖ ≲[b] 1) ∧
      ∀ x : Hy X, AllJetAt b 1 χ x := by
  let e := coord X
  obtain ⟨R, hr, hR⟩ := envelope (b := b) P (fun x => eucl (e x)) fun x hx => by
    have g : ‖e x‖ ≲[b] 1 := (mapped e.toContinuousLinearMap x).trans (h x hx)
    ugrow [g, eucl_same (e x)]
  have rp : Ev (0 < R) := hR.mono fun h => zero_lt_one.trans_le h.1
  refine ⟨fun x => lpLowSym R (e x), ?_, ?_, fun x =>
    lpLow_jet rp (.of_forall fun [_] => e.continuous.continuousAt) fun hx =>
      ((linear_steps e.toContinuousLinearMap x).mono
        (by ugrow [hR.mono fun h => h.1])).jet hx⟩
  · exact hR.mono fun h x hx => lpLowSym_eq_one (zero_lt_one.trans_le h.1) (h.2 x hx)
  · intro x hx
    have le : Ev (‖e x‖ ≤ 2*R) := (rp.and hx).mono fun ⟨hr, hx⟩ =>
      le_of_not_gt fun g => hx (lpLowSym_eq_zero hr (g.le.trans (norm_le_eucl _)))
    have g : ‖e x‖ ≲[b] 1 := by ugrow [le, hr]
    simpa using (mapped e.symm.toContinuousLinearMap (e x)).trans g

def sample (c : Symbol ℂ) (l : Λ 3) (t : ℝ) (u v : V 3) :=
  analyze (fun z => c t z u v) l

theorem sound {f : Hy (V 3 → ℂ)} (h : Ev (analyze f l ≠ 0)) :
    ∃ z : Hy (V 3), Ev (f z ≠ 0) := by
  suffices H : Ev (∃ z, f z ≠ 0) from ev_exists.mp H
  refine (h.mono fun h => ?_)
  by_contra! H
  exact h (by rw [show f = 0 from funext H, map_zero]; rfl)

/-- Plane coordinate separation. -/
def partL (a : Bool) (s : V 3) := sgn a • s
def partR (a : Bool) (v : V 3) := if a then 0 else v

theorem parts (a : Bool) (u v : V 3) :
    partL a (side a u v) + partR a v = u := by
  cases a <;> simp [partL, partR, side, sgn]

/-! ## Attaching frequencies -/

theorem price_range [Freq] (h : WarmShift b τ ω p q r A l c)
    (s : Scales b p q r) (hn : ¬Ev (c = 0)) :
    r ≲[b] p ∨ r ≲[b] size l := by
  have h0 : Ev (∃ t z u v, c t z u v ≠ 0) := (ev_not.mpr hn).mono fun g => by
    by_contra! f
    exact g (by funext t z u v; exact f t z u v)
  obtain ⟨t, ht⟩ := ev_exists.mp h0
  obtain ⟨z, hz⟩ := ev_exists.mp ht
  obtain ⟨u, hu⟩ := ev_exists.mp hz
  obtain ⟨v, hv⟩ := ev_exists.mp hu
  vgrow! [h.supp hv, s.qp, size_freq l b]

abbrev Pair := V 3 × V 3

theorem plain [Freq] (s : Scales b p q r) (h : WarmShift b τ ω p q r A l c)
    (big : p ≲[b] size l) (rp : r ≲[b] p ∨ r ≲[b] size l)
    (t : Hy ℝ) (a : Bool) :
    Shown b (A / size l^4) a (sample c l t) := by
  refine show_on (X := Pair)
    (fun s => (q⁻¹ • partL a s, 0)) (fun v => (q⁻¹ • partR a v, r⁻¹ • v))
    (fun x => sample c l t (q • x.1) (r • x.2)) ?_ ?_ ?_
  · filter_upwards [s.nq, s.nr] with _ hq hr u v
    rw [Prod.fst_add, Prod.snd_add, ← smul_add, parts, zero_add,
      smul_inv_smul₀ hq, smul_inv_smul₀ hr]
  · intro x hx
    obtain ⟨z, hz⟩ := sound (f := fun z => c t z (q • x.1) (r • x.2)) hx
    have e := (h.supp hz).2
    rw [show (fun [UIdx] => ‖x‖) = (fun [UIdx] => ‖(x.1, x.2)‖) from rfl]
    simp only [Prod.norm_def]
    simp only [norm_smul] at e
    exact Budget.Bound.max (by ugrow [e, s.nq]) (by ugrow [e, s.nr])
  · intro x
    have ho := size_one l b
    refine undo_slow ho fun n => ?_

    apply (harmonic (A := A * size l^2) (F := fun y z => c t z
      (q • (slow (size l) x y).1) (r • (slow (size l) x y).2))
      (h.per.mono fun h _ => h _ _ _) _ l (6+n) _).mono
    · simp only [pow_add]
      ugrow [ho]
    · intro z
      have st : Steps b (size l)⁻¹ (fun y => slow (size l) x y.1) z := by
        unfold slow
        exact Steps.const.plus (Steps.fst.smul (by ugrow []))
      refine h.good (.micro (B := (size l)⁻¹) .const .snd
        (st.proj₁.smul (by ugrow [])) (st.proj₂.smul (by ugrow []))
        (by ugrow [s.sp, s.big, s.spos, big]) (by ugrow [ho]))
        (st.proj₂.smul (by ugrow [ho, rp, s.big, s.sp]))

/-! ## Rank-one projection -/

abbrev Shape := Fin 3 → V 3

def outer (e f : V 3) : Shape := fun i => e i • f

def act (M : Shape) (u : V 3) := ∑ i, u i • M i

def proj (ω : Bool) (u : V 3) : Shape :=
  outer (direction ω u) (direction ω u)

def beam (e u : V 3) := (e ⬝ᵥ u) • e

def par (ω : Bool) (v : V 3) := beam (direction ω v)

theorem par_smul (ω : Bool) (v u : V 3) (k : ℝ) : par ω v (k • u) = k • par ω v u := by
  unfold par beam; rw [dotProduct_smul, smul_eq_mul, mul_smul]

theorem par_sub (ω : Bool) (v u s : V 3) : par ω v (u-s) = par ω v u - par ω v s := by
  unfold par beam; rw [dotProduct_sub, sub_smul]

theorem act_sub (M N : Shape) (u : V 3) :
    act (M-N) u = act M u - act N u := by
  simp only [act, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem act_smul (k : ℝ) (M : Shape) (u : V 3) : act (k • M) u = k • act M u := by
  simp only [act, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem act_proj (ω : Bool) (v u : V 3) :
    act (proj ω v) u = par ω v u := by
  unfold act proj outer par beam
  rw [dotProduct_comm]
  simp only [smul_smul, dotProduct, Finset.sum_smul]

theorem dot_direction {u : V 3} (h : u ≠ 0) (ω : Bool) :
    ((direction ω u) ⬝ᵥ (direction ω u)) = 1 := by
  simp only [dotProduct, ← sq, ← eucl_sq, eucl_direction ω h, one_pow]

theorem proj_dir (ω : Bool) (u : V 3) : par ω u (direction ω u) = direction ω u := by
  by_cases h : u = 0
  · rw [h, direction, smul_zero, par, beam, dotProduct_zero, zero_smul]
  · change ((direction ω u) ⬝ᵥ (direction ω u)) • direction ω u = _
    rw [dot_direction h, one_smul]

theorem proj_self (ω : Bool) (u : V 3) : par ω u u = u :=
  (congrArg (par ω u) (turn ω u).symm).trans (by rw [par_smul, proj_dir, turn])

theorem off_side (a ω : Bool) (u v : V 3) :
    sgn a • (side a u v - par ω v (side a u v)) = u - par ω v u := by
  cases a
  · change (-1:ℝ) • ((v-u) - par ω v (v-u)) = _
    rw [neg_one_smul, par_sub, proj_self]; abel
  · exact one_smul ℝ _

theorem outer_diff (e f : V 3) (he : (e ⬝ᵥ e) = 1) :
    let o := e - (f ⬝ᵥ e) • f
    outer e e - outer f f =
      outer e o + (f ⬝ᵥ e) • outer o f - (e ⬝ᵥ o) • outer f f := by
  dsimp only
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, he, dotProduct_comm e f]
  funext i j
  simp only [Pi.sub_apply, outer, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem dir_price (τ : Bool) (u : Hy (V 3)) : ‖direction τ u‖ ≲[b] 1 :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_dir ..))

theorem bil_out (e f : Hy (V 3)) : ‖outer e f‖ ≲ ‖e‖ * ‖f‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    unfold outer
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm e i) (norm_nonneg f)))

theorem bil_dot (e f : Hy (V 3)) : ‖e ⬝ᵥ f‖ ≲[Budget.base] ‖e‖ * ‖f‖ :=
  (jet_dot (u := fun _ => e) (v := fun _ => f) (X := ℝ) (x := 0)
     (.const .rfl) (.const .rfl)).val

theorem outer_price (e f : Hy (V 3))
    (he : ‖e‖ ≲[b] 1) (hf : ‖f‖ ≲[b] 1) (he' : Ev ((e ⬝ᵥ e) = 1)) :
    ‖outer e e - outer f f‖ ≲[b] ‖e - beam f e‖ := by
  let o : Hy (V 3) := e - beam f e
  have h : Ev (outer e e - outer f f =
      outer e o + (f ⬝ᵥ e) • outer o f - (e ⬝ᵥ o) • outer f f) :=
    he'.mono fun h => outer_diff e f h
  change _ ≲[b] ‖o‖
  vgrow [h, he, hf, bil_out e o, bil_dot f e, bil_out o f, bil_dot e o, bil_out f f]

theorem radius_same (τ : Bool) (u : Hy (V 3)) :
    radius τ u ≐[b] ‖u‖ := by
  unfold radius
  ugrow [abs_sgn τ, eucl_same u]

theorem projection_price (ω : Bool) (u v : Hy (V 3)) (hu : Ev (u ≠ 0)) :
    ‖u‖ * ‖proj ω u - proj ω v‖ ≲[b] ‖u - par ω v u‖ := by
  let e : Hy (V 3) := direction ω u
  have le : ‖proj ω u - proj ω v‖ ≲[b] ‖e - par ω v e‖ :=
    outer_price e (direction ω v) (dir_price ..) (dir_price ..) (hu.mono fun h => dot_direction h ω)
  have eq : Ev (radius ω u • (e - par ω v e) = u - par ω v u) :=
    .of_forall (by intro; unfold e; rw [smul_sub, ← par_smul, turn])
  vgrow [le, eq, radius_same (b := b) ω u]

theorem off_price (τ ω : Bool) (u v : Hy (V 3)) :
    ‖u - par ω v u‖ ≲[b] ‖u‖ * ‖direction τ u - direction ω v‖ := by
  have bd (w : Hy (V 3)) : ‖par ω v w‖ ≲[b] ‖w‖ := by
    unfold par beam
    vgrow [dir_price (b := b) ω v, bil_dot (direction ω v) w]
  have eq : Ev (u - par ω v u = radius τ u • ((direction τ u - direction ω v) -
      par ω v (direction τ u - direction ω v))) := .of_forall (by
    intro; rw [par_sub, proj_dir, sub_sub_sub_cancel_right, smul_sub, ← par_smul, turn])
  vgrow [eq, bd (direction τ u - direction ω v), radius_same (b := b) τ u]

theorem price_side (a τ ω : Bool) (u v : Hy (V 3)) (hu : Ev (side a u v ≠ 0)) :
    ‖side a u v‖ * ‖proj ω (side a u v) - proj ω v‖ ≲[b]
      ‖u‖ * ‖direction τ u - direction ω v‖ := by
  apply (projection_price ω _ v hu).trans
  apply Budget.Bound.trans _ (off_price ..)
  rw [show (fun [UIdx] => ‖u - par ω v u‖) = (fun [UIdx] => ‖side a u v -
    par ω v (side a u v)‖) from by funext; rw [← off_side a, norm_smul,
      Real.norm_eq_abs, abs_sgn, one_mul]]

/-! ## Passing through closure -/

section
variable {ι : Type} [Nonempty ι] [TopologicalSpace ι] {x : Hy ι} {P : Hy (ι → Prop)}

theorem close_price (hp : Ev (∃ᶠ y in 𝓝 x, P y)) {f g : Hy (ι → ℝ)}
    (hf : Ev (ContinuousAt f x)) (hg : Ev (ContinuousAt g x))
    (h : ∀ y : Hy ι, Ev (P y) → f y ≲[b] g y) : f x ≲[b] g x := by
  obtain ⟨C, hc, hpos, h⟩ := b.uniform P f g h
  refine ⟨C, hc, hpos, ?_⟩
  filter_upwards [h, hp, hf, hg] with _ h hp hf hg
  exact le_of_tendsto_of_tendsto_of_frequently hf.abs
    (tendsto_const_nhds.mul hg.abs) (hp.mono h)

theorem close_size (hp : Ev (∃ᶠ y in 𝓝 x, P y)) {f : Hy (ι → ℝ)}
    (hf : Ev (ContinuousAt f x))
    (h : ∀ y : Hy ι, Ev (P y) → f y ≐[b] A) : f x ≐[b] A := by
  have ct : Ev (ContinuousAt (fun _ => A) x) := .of_forall fun [_] => continuousAt_const
  exact ⟨close_price hp hf ct (fun y hy => (h y hy).1),
    close_price hp ct hf (fun y hy => (h y hy).2)⟩

end

variable {x : Hy X}

theorem jet_if {f : Hy (X → Y)}
    (h : Ev (∃ᶠ y in 𝓝 x, f y ≠ 0) → AllJetAt b A f x) :
    AllJetAt b A f x := by
  by_cases g : Ev (∃ᶠ y in 𝓝 x, f y ≠ 0)
  · exact h g

  exact AllJetAt.zero.congr ((ev_not.mpr g).mono fun h =>
    (not_frequently.mp h).mono fun _ => not_ne_iff.mp)

theorem close_rad {u : Hy (X → V 3)} {P : Hy (X → Prop)}
    (hu : Steps b q u x) (hq : Ev (q ≠ 0))
    (hp : Ev (∃ᶠ y in 𝓝 x, P y)) (h : ∀ y : Hy X, Ev (P y) → ‖u y‖ ≐[b] q) :
    Radial b q u x :=
  rad_step hu hq (close_size hp (hu.cont.mono fun h => h.norm) h)

/-! ## Smooth alignment -/

theorem pure_dir {τ ω : Bool} {k : ℝ} (hk : 0 < sgn τ * k) {v : V 3} (hv : v ≠ 0) :
    direction τ (k • direction ω v) = direction ω v := by
  rw [dir_ray hk, direction, eucl_direction _ hv, div_one]
  exact one_smul ℝ _

theorem align {u v : Hy (X → V 3)} (hu : Radial b q u x) (hv : Radial b r v x)
    {k : Hy (X → ℝ)} (hk : AllJetAt b q k x)
    (he : AllJetAt b (W*q) (fun y => u y - k y • direction ω (v y)) x)
    (ha : ‖direction τ (u x) - direction ω (v x)‖ ≲[b] W) :
    AllJetAt b W (fun y => direction τ (u y) - direction ω (v y)) x := by
  by_cases hw : 1 ≲[b] W
  · exact ((hu.dir τ).sub (hv.dir ω)).mono hw
  let g : Hy (X → V 3) := fun y => k y • direction ω (v y)
  change AllJetAt _ _ (fun y => u y - g y) _ at he
  have hg : Radial b q g x :=
    ⟨hu.nz, by vgrow! [hu.size, he.val, hw], (hk.smul (hv.dir ω)).mono (by ugrow [])⟩
  have rs := radius_size τ hu
  have eq : Ev ((radius τ (u x) - k x) • direction ω (v x) =
    (u x - g x) - radius τ (u x) • (direction τ (u x) - direction ω (v x))) :=
    .of_forall (by intro; unfold g; rw [sub_smul, smul_sub, turn]; abel)
  have near : radius τ (u x) - k x ≺[b] q := by
    vgrow [he.val, ha, eq, rs, hw, hu.nz, (dir_rad ω hv).size]
  have rp : Ev (0 < sgn τ * radius τ (u x)) := hu.ne.mono fun h => radius_branch _ h
  have kp : Ev (0 < sgn τ * k x) := by ugrow [rp, near, rs]

  have kg := jet_pos ((AllJetAt.const (.const ‖sgn τ‖)).mul hk) kp
  refine ((hu.dir_sub hg τ he).mono (by ugrow [])).congr ?_
  filter_upwards [kg, jet_near hv.jet hv.ne] with _ kk vv
  exact (kk.and vv).mono fun y ⟨h, h'⟩ => congrArg (_ - ·) (pure_dir h h').symm

/-! ## Lift for a piece of definite width -/

structure Focus (b : Budget) (τ ω : Bool) (p q r A W : Hy ℝ) (l : Hy (Λ 3))
    (c : Hy (Symbol ℂ)) : Prop extends WarmShift b τ ω p q r A l c where
  nz : Ev (W ≠ 0)
  band : W ≲[b] 1
  width_size ⦃t : Hy ℝ⦄ ⦃z u v : Hy (V 3)⦄ :
    Ev (c t z u v ≠ 0) → width τ ω (min q r) u v ≐[b] W

abbrev Frame := V 3 × V 3 × Shape

def length (a : Bool) (p q : ℝ) := if a then q else p

def unit (a : Bool) (p q W : ℝ) := W*q / length a p q

section
variable (a ω : Bool) (q r d : ℝ)

def left (s : V 3) : Frame :=
  (q⁻¹ • partL a s, 0, d⁻¹ • proj ω s)

def right (v : V 3) : Frame :=
  (q⁻¹ • partR a v, r⁻¹ • v, -(d⁻¹ • proj ω v))

def graph (u v : V 3) : Frame :=
  (q⁻¹ • u, r⁻¹ • v, d⁻¹ • (proj ω (side a u v) - proj ω v))

theorem split_graph (u v : V 3) :
    left a ω q d (side a u v) + right a ω q r d v = graph a ω q r d u v := by
  simp only [left, right, Prod.mk_add_mk, ← smul_add, parts, zero_add, graph, smul_sub]
  rw [← sub_eq_add_neg]

/-- Reconstruct second input, keeping output unchanged. -/
def back (u v : V 3) (M : Shape) :=
  par ω v u + sgn a • (d • act M (side a u v))

def slot (y : Frame) := back a ω d (q • y.1) (r • y.2.1) y.2.2

theorem exact_back (hq : q ≠ 0) (hr : r ≠ 0) (hd : d ≠ 0) (u v : V 3) :
    slot a ω q r d (graph a ω q r d u v) = u := by
  unfold slot graph
  dsimp only
  rw [smul_inv_smul₀ hq, smul_inv_smul₀ hr, back, act_smul, smul_inv_smul₀ hd, act_sub,
    act_proj, act_proj, proj_self, off_side, add_sub_cancel]

end

theorem act_jet {u : Hy (X → V 3)} {M : Hy (X → Shape)}
    (hm : AllJetAt b 1 M x) (hu : AllJetAt b q u x) :
    AllJetAt b q (fun y => act (M y) (u y)) x :=
  AllJetAt.sum (f := fun i y => u y i • M y i)
    fun i _ => ((hu.apply i).smul (hm.apply i)).mono (by ugrow [])

section
open scoped Ultra.JGrow
variable [Freq]

theorem Focus.pull (s : Scales b p q r) (h : Focus b τ ω p q r A W l c)
    (rp : r ≲[b] p) (a : Bool)
    {u v z : Hy (X → V 3)} {M : Hy (X → Shape)}
    (hz : Steps b 1 z x) (hu : AllJetAt b q u x) (hv : AllJetAt b r v x)
    (hm : AllJetAt b 1 M x) :
    AllJetAt b (A * size l^2)
      (fun y => c t (z y) (back a ω (unit a p q W) (u y) (v y) (M y)) (v y)) x := by
  let g : Hy (X → V 3) := fun y => back a ω (unit a p q W) (u y) (v y) (M y)
  let P : Hy (X → Prop) := fun y => c t (z y) (g y) (v y) ≠ 0
  apply jet_if
  intro hp
  change Ev (∃ᶠ y in 𝓝 x, P y) at hp
  have rv := close_rad (.of hv) s.nr hp (fun y hy => (h.supp hy).2.2)
  have hs : AllJetAt b (length a p q) (fun y => side a (u y) (v y)) x := by
    cases a
    · exact (hv.mono rp).sub (hu.mono s.qp)
    · exact hu
  let k : Hy (X → ℝ) := fun y => direction ω (v y) ⬝ᵥ u y
  have hk : AllJetAt b q k x := (jet_dot (rv.dir ω) hu).mono (by ugrow [])

  have jt : AllJetAt b (W*q)
      (fun y => sgn a • (unit a p q W • act (M y) (side a (u y) (v y)))) x := by
    unfold unit
    jgrow [act_jet hm hs]
  have gg : AllJetAt b q g x :=
    ((hk.smul (rv.dir ω)).mono (by ugrow [])).add (jt.mono (by ugrow [h.band]))
  have rg := close_rad (.of gg) s.nq hp (fun y hy => (h.supp hy).2.1)
  have ge : AllJetAt b (W*q) (fun y => g y - k y • direction ω (v y)) x := by
    simpa only [g, k, back, par, beam, add_sub_cancel_left] using jt
  have ws : width τ ω (min q r) (g x) (v x) ≐[b] W :=
    close_size hp (f := fun y => width τ ω (min q r) (g y) (v y))
      ((jet_cont ((rg.dir τ).sub (rv.dir ω))).mono fun h => continuousAt_const.add h.norm)
      fun y hy => h.width_size hy
  apply h.good (u := g) _ ((Steps.of hv).mono rp)
  exact ⟨.const, hz, .of gg, .of hv, fun _ _ =>
    (align rg rv hk ge (Budget.Bound.trans (b.of_bound (angle_width ..)) ws.1)).mono ws.2⟩

theorem length_nz (s : Scales b p q r) (a : Bool) :
    Ev (length a p q ≠ 0) := by
  cases a
  · exact s.np
  · exact s.nq

theorem Focus.graph_price (s : Scales b p q r) (h : Focus b τ ω p q r A W l c)
    (near : size l ≺[b] p) (a : Bool) {u v z : Hy (V 3)} (hx : Ev (c t z u v ≠ 0)) :
    ‖graph a ω q r (unit a p q W) u v‖ ≲[b] 1 := by
  obtain ⟨hd, hu, hv⟩ := h.supp hx
  have hs : ‖side a u v‖ ≐[b] length a p q := by
    cases a
    · change ‖v-u‖ ≐[b] p
      vgrow! [hd, near, size_freq l b]
    · exact hu
  have nn : Ev (side a u v ≠ 0) := by
    have H : Ev (‖side a u v‖ ≠ 0) := by ugrow [hs, length_nz s a]
    exact H.mono fun h => norm_ne_zero_iff.mp h
  have ang : ‖direction τ u - direction ω v‖ ≲[b] W :=
    (b.of_bound (angle_width ..)).trans (h.width_size hx).1
  unfold graph unit
  simp only [Prod.norm_def, norm_smul]
  exact Budget.Bound.max (by ugrow [hu]) (Budget.Bound.max (by ugrow [hv])
    (by ugrow [ang, hu, hs, price_side (b := b) a τ ω u v nn]))

theorem Focus.shown (s : Scales b p q r) (h : Focus b τ ω p q r A W l c)
    (t : Hy ℝ) (a : Bool) :
    Shown b (A / size l^4) a (sample c l t) := by
  by_cases z : Ev (c = 0)
  · refine ⟨3, 0, 0, 0, z.mono fun e u v => ?_, fun _ h => False.elim ?_,
      fun _ => AllJetAt.zero⟩
    · beta_reduce
      rw [e]
      exact congrFun (map_zero analyze) _
    · exact ev_const.mp (h.mono fun g => g rfl)
  have rp₀ := price_range h.toWarmShift s z
  by_cases far : p ≲[b] size l
  · exact plain s h.toWarmShift far rp₀ t a
  have near : size l ≺[b] p := by ugrow [far]
  have rp : r ≲[b] p := by ugrow [rp₀, near]
  let d : Hy ℝ := unit a p q W
  have dn : Ev (d ≠ 0) := by unfold d unit; ugrow [length_nz s a, s.nq, h.nz]
  let P : Hy (Frame → Prop) := fun y =>
    ∃ u v z, c t z u v ≠ 0 ∧ y = graph a ω q r d u v
  obtain ⟨χ, hχ, sχ, jχ⟩ := cutoff (b := b) P (by
    intro y hy
    obtain ⟨u, hu⟩ := ev_exists.mp hy
    obtain ⟨v, hv⟩ := ev_exists.mp hu
    obtain ⟨z, hz⟩ := ev_exists.mp hv
    exact Budget.Bound.trans
      (show ‖y‖ ≲[b] ‖graph a ω q r d u v‖ from by vgrow [hz.mono fun h => h.2])
      (h.graph_price s near a (hz.mono fun h => h.1)))

  let F : Hy (Frame → V 3 → ℂ) := fun y z =>
    χ y • c t z (slot a ω q r d y) (r • y.2.1)
  have per : Ev (∀ y, TPer (F y)) := h.per.mono fun hp y z j =>
    congrArg (χ y • ·) (hp t _ _ z j)
  have lit {y : Hy Frame} {z : Hy (V 3)} (hy : Ev (F y z ≠ 0)) : ‖y‖ ≲[b] 1 :=
    sχ y (hy.mono fun h e => h (by unfold F; rw [e, zero_smul]))
  have jet (x : Hy (Frame × V 3)) : AllJetAt b (A * size l^2) (Function.uncurry F) x := by
    refine jet_if fun hx => ?_
    have yp : ‖x.1‖ ≲[b] 1 :=
      close_price hx (.of_forall fun [_] => continuous_fst.continuousAt.norm)
        (.of_forall fun [_] => continuousAt_const) (fun x h => lit (z := x.2) h)
    have jy := Steps.fst.jet yp
    have ju : AllJetAt b q (fun y => q • y.1.1) x := by jgrow [jy.fst]
    have jv : AllJetAt b r (fun y => r • y.1.2.1) x := by jgrow [jy.snd.fst]
    exact ((Steps.fst.pull (jχ x.1)).smul
      (h.pull s rp a .snd ju jv jy.snd.snd)).mono (by ugrow [])
  refine show_on (left a ω q d) (right a ω q r d) (fun y => analyze (F y) l) ?_ ?_
    fun y => (harmonic per jet l 6 y).mono (by ugrow [])
  · filter_upwards [hχ, s.nq, s.nr, dn] with _ χ1 qn rn dn u v
    rw [sample, split_graph]
    refine congrArg (fun f : V 3 → ℂ => analyze f l) ?_
    funext z

    unfold F
    rw [exact_back _ _ _ _ _ qn rn dn,
      show r • (graph a ω q r d u v).2.1 = v from smul_inv_smul₀ rn v]
    by_cases e : c t z u v = 0
    · rw [e, smul_zero]
    · rw [χ1 _ ⟨u, v, z, e, rfl⟩, one_smul]
  · intro y hy
    obtain ⟨z, hz⟩ := sound (f := F y) hy
    exact lit hz

end

/-! ## Splitting by angular width -/

def rung (F : ℝ) (n : ℕ) := F * Real.exp n

def highMask (τ ω : Bool) (F : ℝ) (n : ℕ) (u v : V 3) :=
  if n = 0 then 1 else retain τ ω (rung F n) u v

def deltaMask (τ ω : Bool) (F : ℝ) (n : ℕ) (u v : V 3) :=
  highMask τ ω F n u v - highMask τ ω F (n+1) u v

section
variable {F : ℝ} (hf : 0 < F) (n : ℕ)
include hf

theorem rung_mono : Monotone (rung F) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast h)) hf.le

theorem rung_ge : F ≤ rung F n :=
  (le_of_eq (by simp [rung])).trans (rung_mono hf (Nat.zero_le n))

theorem rung_pos : 0 < rung F n := hf.trans_le (rung_ge hf n)

omit hf in
theorem rung_step : rung F (n+1) = rung F n * Real.exp 1 := by
  simp only [rung, Nat.cast_add, Nat.cast_one, Real.exp_add, mul_assoc]

omit hf in
theorem eucl3_le (u : V 3) : eucl u ≤ 2 * ‖u‖ := by
  refine (eucl_le u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  norm_num [Real.sqrt_le_iff]

theorem delta_mask {u v : V 3} (h : deltaMask τ ω F n u v ≠ 0) :

    let w := F + ‖direction τ u - direction ω v‖
    rung F n ≤ 2*w ∧ w ≤ rung F n * (1 + 2 * Real.exp 1) := by
  dsimp only
  simp only [deltaMask, highMask, Nat.succ_ne_zero, ite_false, ne_eq, sub_eq_zero] at h
  have hn := rung_pos hf n
  have hs := rung_pos hf (n+1)
  have le := rung_mono hf (Nat.le_succ n)
  constructor
  · split at h
    · subst n
      simp only [rung, Nat.cast_zero, Real.exp_zero, mul_one]
      linarith [norm_nonneg (direction τ u - direction ω v)]
    · by_contra! g
      have he := (eucl3_le (direction τ u - direction ω v)).trans
        (show _ ≤ rung F n by linarith)
      exact h ((retain_zero hn he).trans (retain_zero hs (he.trans le)).symm)
  · by_contra! g
    have he : 2*rung F (n+1) ≤ ‖direction τ u - direction ω v‖ := by
      rw [rung_step]; linarith [rung_ge hf n]
    rw [retain_one hs he] at h
    split at h
    · exact h rfl
    · exact h (retain_one hn (by linarith))

omit hf in
theorem mask_sum (hn : 4 ≤ rung F (n+1)) (u v : V 3) :
    ∑ i ∈ Finset.range (n+1), deltaMask τ ω F i u v = 1 := by
  unfold deltaMask
  rw [Finset.sum_range_sub' (fun i => highMask τ ω F i u v)]
  simp only [highMask, ite_eq_left, Nat.succ_ne_zero, ite_false]
  rw [retain_zero (by linarith), sub_zero]
  refine (eucl3_le _).trans ?_
  linarith [norm_sub_le (direction τ u) (direction ω v), norm_dir τ u, norm_dir ω v]
end

theorem highMask_jet (hf : Ev (0 < floorAngle q r)) {u v : Hy (X → V 3)}
    (g : WarmPlot b τ ω q r u v x) (n : Hy ℕ) :
    AllJetAt b 1 (fun y => highMask τ ω (floorAngle q r) n (u y) (v y)) x := by
  by_cases h : Ev (n = 0)
  · exact (AllJetAt.const (.const ‖(1:ℝ)‖)).congr
      (h.mono fun h => Eventually.of_forall fun _ => ite_eq_left h)
  · exact (g.retain_jet (hf.mono fun h => rung_pos h n)
      (.of_le (hf.mono fun h => h.le) (hf.mono fun h => rung_ge h n))).congr
      ((ev_not.mpr h).mono fun h => Eventually.of_forall fun _ => ite_eq_right h)

def piece (τ ω : Bool) (q r : ℝ) (c : Symbol ℂ) (n : ℕ) : Symbol ℂ :=
  fun t z u v => deltaMask τ ω (floorAngle q r) n u v • c t z u v

theorem pieces_sum (τ ω : Bool) (q r : ℝ) (c : Symbol ℂ) (n : ℕ)
    (hn : 4 ≤ rung (floorAngle q r) (n+1)) (l : Λ 3) (t : ℝ) (u v : V 3) :
    sample c l t u v = ∑ i ∈ Finset.range (n+1), sample (piece τ ω q r c i) l t u v := by
  rw [sample, show (fun z => c t z u v) = ∑ i ∈ Finset.range (n+1),
    (fun z => piece τ ω q r c i t z u v) from ?_, map_sum, Finset.sum_apply]
  · rfl

  · funext z
    simp only [Finset.sum_apply, piece, ← Finset.sum_smul, mask_sum n hn, one_smul]

def last (F : ℝ) := ⌊Real.log (4/F)⌋₊

theorem last_spec {F : ℝ} (hf : 0 < F) (hle : F ≤ 4) :
    4 ≤ rung F (last F+1) ∧ rung F (last F) ≤ 4 := by
  have h : 1 ≤ 4/F := (one_le_div hf).mpr hle
  unfold rung last
  rw [← div_le_iff₀' hf, ← le_div_iff₀' hf, ← Real.log_le_iff_le_exp (by positivity),
    ← Real.le_log_iff_exp_le (by positivity), Nat.cast_add, Nat.cast_one]
  exact ⟨(Nat.lt_floor_add_one _).le, Nat.floor_le (Real.log_nonneg h)⟩

variable [Freq]

theorem last_pay (s : Scales b p q r) :
    ((last (floorAngle q r):ℝ) + 1) ≲ₛ 1 := by
  have h : Ev (1 ≤ 4 / floorAngle q r ∧ 4 / floorAngle q r ≤ Freq.N^10) := by
    unfold floorAngle
    have large : 1 ≺ₛ Freq.N := Freq.huge.one_strict
    ugrow [s.big, s.spos, s.sq, s.budget, s.hq.upper, large, Freq.huge.pos]
  have hh : Ev ((last (floorAngle q r):ℝ) ≤ 10 * Real.log Freq.N) := by
    refine h.mono fun ⟨lo, hi⟩ => ?_
    refine (Nat.floor_le (Real.log_nonneg lo)).trans ?_
    have g := Real.log_le_log (zero_lt_one.trans_le lo) hi
    rw [Real.log_pow] at g
    exact g
  have log : Real.log Freq.N ≲ₛ 1 := Freq.huge.log_subpow
  ugrow [log, hh, show Ev (0 ≤ (last (floorAngle q r):ℝ)) from .of_forall (Nat.cast_nonneg _)]

theorem focus_piece (s : Scales b p q r) (h : WarmShift b τ ω p q r A l c)
    (n : Hy ℕ) (hn : Ev (rung (floorAngle q r) n ≤ 4)) :
    Focus b τ ω p q r A (rung (floorAngle q r) n) l (piece τ ω q r c n) := by
  have hf : Ev (0 < floorAngle q r) := by unfold floorAngle; ugrow [s.spos]
  have wp := hf.mono fun g => rung_pos g n
  have supp {t : Hy ℝ} {z u v : Hy (V 3)}
      (hp : Ev (piece τ ω q r c n t z u v ≠ 0)) :
      ‖v-u-freq l‖ ≐[b] p ∧ ‖u‖ ≐[b] q ∧ ‖v‖ ≐[b] r :=
    h.supp (t := t) (z := z) (hp.mono fun g e => g (by rw [piece, e, smul_zero]))
  refine ⟨⟨?_, fun _ _ _ _ => supp, ?_⟩, wp.mono (fun g => g.ne'), by ugrow [hn, wp], ?_⟩
  · exact h.per.mono fun g _ _ _ z j => congrArg (_ • ·) (g _ _ _ z j)

  · intro X _ _ t z u v x w dep
    refine jet_if fun hp => ?_
    have ru := close_rad w.hu s.nq hp (fun y hy => (supp hy).2.1)
    have rv := close_rad w.hv s.nr hp (fun y hy => (supp hy).2.2)
    have g : WarmPlot b τ ω q r u v x := ⟨ru.size, rv.size, ru.jet, rv.jet, w.angle ru rv⟩
    exact (((highMask_jet hf g n).sub (highMask_jet hf g (n+1))).smul (h.good w dep)).mono
      (by ugrow [])
  · intro t z u v hp
    have g : Ev (rung (floorAngle q r) n ≤ 2 * width τ ω (min q r) u v ∧
        width τ ω (min q r) u v ≤ rung (floorAngle q r) n * (1 + 2 * Real.exp 1)) :=
      (hf.and hp).mono fun ⟨hf, hp⟩ => delta_mask hf n (fun e => hp (by rw [piece, e, zero_smul]))
    ugrow [wp, g]

theorem WarmShift.reveal (s : Scales b p q r) (h : WarmShift b τ ω p q r A l c)
    (t : Hy ℝ) (a : Bool) :
    ∃ (J : Hy (Finset ℕ)) (F : Hy (ℕ → V 3 → V 3 → ℂ)),
      (fun [UIdx] => (J.card:ℝ)) ≲ₛ 1 ∧
      Ev (∀ u v, sample c l t u v = ∑ i ∈ J, F i u v) ∧
      ∀ i : Hy ℕ, Ev (i ∈ J) → Shown b (A / size l^4) a (F i) := by
  let f : Hy ℝ := floorAngle q r
  have hf : Ev (0 < f ∧ f ≤ 4) := by unfold f floorAngle; ugrow [s.spos, s.big]
  refine ⟨Finset.range (last f+1), fun i => sample (piece τ ω q r c i) l t, ?_, ?_, ?_⟩
  · simpa using last_pay s
  · exact hf.mono fun ⟨hp, hle⟩ => pieces_sum _ _ _ _ _ _ (last_spec hp hle).1 _ _
  · intro i hi
    apply (focus_piece s h i _).shown s t a
    exact (hf.and hi).mono fun ⟨⟨hp, hle⟩, hi⟩ =>
      (rung_mono hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans (last_spec hp hle).2

end Projective

/-! ## Scalar trays -/

variable {I J K : Type}

theorem by_entries (s : Finset I) {u : Arr I} (h : Supported s u) (T : Op I J) (j : J) :
    T u j = ∑ i ∈ s, mat T j i * u i :=
  by simpa only [h.proj] using apply_proj_sum T s u j

abbrev Lat := Λ 3
abbrev Triple := Lat × Lat × Lat
abbrev ListBox := Finset Lat
abbrev Signal := Arr Lat
abbrev Amplitude := V 3 → V 3 → ℂ

def shift (x : Triple) := x.1 - x.2.2 - x.2.1

def tray (B : ListBox) (l : Lat) :=
  (B ×ˢ B ×ˢ B).filter fun x => shift x = l

def coeff (u v w : Signal) (x : Triple) :=
  w x.1 * (u x.2.2 * v x.2.1)

def chord (B : ListBox) (l : Lat) (u v w : Signal) : Amplitude →ₗ[ℂ] ℂ where
  toFun f := ∑ x ∈ tray B l, coeff u v w x * f (freq x.2.1) (freq x.1)
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

section
variable {B : ListBox} {u v w : Signal}

theorem chord_eq (B : ListBox) (l : Lat) (u v w : Signal) (f) :
    chord B l u v w f =
      ∑ x ∈ tray B l, coeff u v w x * f (freq x.2.1) (freq x.1) := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem chord_swap (B : ListBox) (l : Lat) (u v w : Signal) :
    chord B l u v w 1 = chord B l v u w 1 := by
  simp only [chord_eq, Pi.one_apply, mul_one, tray, Finset.sum_filter,
    Finset.sum_product, coeff, shift]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show k-i-j = k-j-i by abel, mul_comm (u i)]

set_option backward.isDefEq.respectTransparency.types false in
theorem chord_one (l : Lat) (hu : Supported B u) (hv : Supported B v) (w : Signal) :
    chord B l u v w 1 = ∑ k ∈ B, w k * convOp u v (k-l) := by
  simp only [chord_eq, Pi.one_apply, mul_one, tray, Finset.sum_filter,
    Finset.sum_product, coeff, shift]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [by_entries B hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mat_convOp]
  have iff (i : Lat) : k-i-j=l ↔ k-l-j=i :=
    ⟨fun e => by rw [← e]; abel, fun e => by rw [← e]; abel⟩
  simp_rw [iff, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    rw [hu _ h, zero_mul, mul_zero]

def Level (B : ListBox) (a : Bool) (R : ℝ) (u : Signal) : Prop :=
  Supported B u ∧ if a then ∀ x, ‖synth u x‖ ≤ R else Ball 1 u R

variable {a : Bool} {R S T : ℝ}

theorem Level.sup (hu : Level B true R u) : ∀ x, ‖synth u x‖ ≤ R := hu.2
theorem Level.ball (hu : Level B false R u) : Ball 1 u R := hu.2

theorem chord_left (l : Lat) (hu : Level B true R u) (hv : Level B false S v)
    (hw : Level B false T w) :
    ‖chord B l u v w 1‖ ≤ T * (R*S) := by
  have hn := (bd_convOp_of_synth (hu.1.finSupp B.finite_toSet).summable hu.sup).ap hv.ball
  have hn' : Ball 1 (fun k => convOp u v (k-l)) (R*S) := hn.reindex (f := fun k => k-l) sub_left_injective
  rw [chord_one l hu.1 hv.1]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul]
  exact Ball.sum_mul_le (by rw [inv_one]; exact hw.ball) hn' B

theorem Level.modulate (hu : Level B false R u) {f : Lat → ℂ} (hf : ∀ i, ‖f i‖ = 1) :
    Level B false R (fun i => u i * f i) :=
  ⟨fun i hi => by beta_reduce; rw [hu.1 i hi, zero_mul],
   hu.ball.of_le fun i => by rw [norm_mul, hf, mul_one]⟩

theorem chord_parts (l : Lat) (hu : Level B a R u) (hv : Level B (!a) S v)
    (hw : Level B false T w)
    (f g : V 3 → ℂ) (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ x, ‖g x‖ = 1) :
    ‖chord B l u v w (fun s t => f (side a s t) * g t)‖ ≤ T * (R*S) := by
  have hw' := hw.modulate (f := fun i => g (freq i)) (fun _ => hg _)
  cases a
  · rw [mul_comm R S]
    have h := chord_left l hv (hu.modulate (f := fun i => f (freq (l + i))) (fun _ => hf _)) hw'
    rw [chord_swap] at h
    refine le_trans (le_of_eq (congrArg norm ?_)) h
    rw [chord_eq, chord_eq]
    apply Finset.sum_congr rfl
    rintro ⟨k, j, i⟩ hx
    have e : k-i-j = l := (Finset.mem_filter.mp hx).2
    simp only [side, Bool.false_eq_true, ite_false, coeff, Pi.one_apply]
    rw [show l+i = k-j by rw [← e]; abel, freq_sub]
    ring
  · refine le_trans (le_of_eq (congrArg norm ?_))
      (chord_left l hu (Level.modulate hv (f := fun i => f (freq i)) (fun _ => hf _)) hw')
    rw [chord_eq, chord_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [side, ite_true, coeff, Pi.one_apply]
    ring

variable {n : ℕ}

/-- Pull back a lift. -/
def graph_pull (a : Bool) (L H : V 3 → V n) (F : V n → ℂ) : Amplitude :=
  fun s t => F (L (side a s t) + H t)

def four (D : ℝ) (J : Finset (Λ n)) (c : Λ n → ℂ) (x : V n) :=
  ∑ j ∈ J, osc j (D⁻¹ • x) * c j

theorem chord_four (l : Lat) (hu : Level B a R u) (hv : Level B (!a) S v)
    (hw : Level B false T w) (L H : V 3 → V n)
    (D : ℝ) (J : Finset (Λ n)) (c : Λ n → ℂ) :
    ‖chord B l u v w (graph_pull a L H (four D J c))‖ ≤
      (∑ j ∈ J, ‖c j‖) * (T * (R*S)) := by
  let f j s := osc j (D⁻¹ • L s)
  let g j s := osc j (D⁻¹ • H s)
  have eq : graph_pull a L H (four D J c) =
      ∑ j ∈ J, c j • (fun s t => f j (side a s t) * g j t) := by
    funext s t
    simp only [graph_pull, four, smul_add, osc_at_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [eq, map_sum, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (chord_parts l hu hv hw (f j) (g j) (fun _ => norm_osc ..)
    (fun _ => norm_osc ..)) (norm_nonneg _)

/-- Finitely accurate expansion suffices. -/
theorem chord_accuracy (B : ListBox) (l : Lat) (u v w : Signal) (a : Bool)
    (L H : V 3 → V n) (F : V n → ℂ) :
    ∃ (s : Finset (V n)) (ε : ℝ), 0 < ε ∧
      ∀ G : V n → ℂ, (∀ x ∈ s, ‖F x - G x‖ ≤ ε) →
        ‖chord B l u v w (graph_pull a L H F)‖ ≤
          2 * ‖chord B l u v w (graph_pull a L H G)‖ := by
  let r := ‖chord B l u v w (graph_pull a L H F)‖
  by_cases hr : 0 < r
  · classical
    let A := (∑ x ∈ tray B l, ‖coeff u v w x‖) + 1
    have hA : 0 < A := by unfold A; positivity
    let ε := r / 2 / A
    have he : 0 < ε := by unfold ε; positivity
    refine ⟨(tray B l).image (fun x => L (side a (freq x.2.1) (freq x.1)) + H (freq x.1)), ε,
      he, fun G hG => ?_⟩
    have le : ‖chord B l u v w (graph_pull a L H F)‖ -
        ‖chord B l u v w (graph_pull a L H G)‖ ≤ r / 2 := by
      refine (norm_sub_norm_le ..).trans ?_
      rw [← map_sub, chord_eq]
      refine le_trans (b := (∑ x ∈ tray B l, ‖coeff u v w x‖) * ε) ?_ ?_
      · rw [Finset.sum_mul]
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x hx => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hG _ (Finset.mem_image_of_mem _ hx)) (norm_nonneg _)
      · rw [mul_comm]
        refine (mul_le_mul_of_nonneg_left (show _ ≤ A from le_add_of_nonneg_right zero_le_one)
          he.le).trans_eq ?_
        exact div_mul_cancel₀ _ hA.ne'
    unfold r at le
    linarith
  · exact ⟨∅, 1, one_pos, fun _ _ => (not_lt.mp hr).trans (by positivity)⟩

end

/-- Ordinary cube Fourier expansion, in the form used here. -/
theorem expansion :
  ∀ {n : ℕ} {b : Budget} {A : Hy ℝ} {F : Hy (V n → ℂ)},
    (∀ x : Hy (V n), Ev (F x ≠ 0) → ‖x‖ ≲[b] 1) →
    (∀ x : Hy (V n), AllJetAt b A F x) →
    ∀ (s : Hy (Finset (V n))) (ε : Hy ℝ), Ev (0 < ε) →
      ∃ (D : Hy ℝ) (J : Hy (Finset (Λ n))) (c : Hy (Λ n → ℂ)),
        (∑ j ∈ J, ‖c j‖) ≲[b] A ∧
        Ev (∀ x ∈ s, ‖F x - four D J c x‖ ≤ ε) := by
  intro n b A F supp nice s ε he
  obtain ⟨R, hR, e⟩ := envelope (fun x => F x ≠ 0) (fun x => ‖x‖) supp
  have m : Nice b 1 A F := fun x => NiceAt.one_iff.mpr (nice x)
  let D : Hy ℝ := max (4*R) (∑ x ∈ s, 2*‖x‖)
  obtain ⟨J, c, hc, ha⟩ := nice_cube_expansion (p := 1) (D := D)
    (by simpa only [inv_one] using m) (e.mono fun h => h.2)
    (e.mono fun h => ⟨zero_lt_one, h.1, le_max_left ..⟩) he
  exact ⟨D, J, c, hc.trans (by simpa using (Budget.Bound.refl A).mul (hR.pow n)), ha.mono fun h x hx =>
    h x ((Finset.single_le_sum (f := fun x => 2*‖x‖) (fun _ _ => by positivity) hx).trans
      (le_max_right ..))⟩

section
variable [Freq] {b : Budget} {a τ ω : Bool} {p q r A : Hy ℝ}
    {B : Hy ListBox} {u v w : Hy Signal} {l : Hy Lat}

def LevelTest (B : Hy ListBox) (a : Bool) (u : Hy Signal) : Prop :=
  ∃ R : Hy ℝ, R ≲ₛ 1 ∧ Ev (Level B a R u)

theorem chord_shown (hb : b ≤ subpow)
    (hu : LevelTest B a u) (hv : LevelTest B (!a) v) (hw : LevelTest B false w)
    {f : Hy Amplitude} (hf : Shown b A a f) :
    ‖chord B l u v w f‖ ≲ₛ A := by
  obtain ⟨R, hr, hu⟩ := hu
  obtain ⟨S, hs, hv⟩ := hv
  obtain ⟨T, ht, hw⟩ := hw
  obtain ⟨n, L, H, F, he, hsupp, hg⟩ := hf

  obtain ⟨s, hs'⟩ := ev_exists.mp (.of_forall (chord_accuracy B l u v w a L H F))
  obtain ⟨ε, ha⟩ := ev_exists.mp hs'
  obtain ⟨D, J, c, hc, heps⟩ := expansion hsupp hg s ε (ha.mono fun h => h.1)
  have le : Ev (‖chord B l u v w f‖ ≤
      2 * ((∑ j ∈ J, ‖c j‖) * (T * (R*S)))) := by
    filter_upwards [hu, hv, hw, he, ha, heps] with _ hu hv hw he ha heps
    rw [show f = graph_pull a L H F from funext fun i => funext (he i)]
    exact (ha.2 _ heps).trans (mul_le_mul_of_nonneg_left
      (chord_four l hu hv hw L H ..) (by norm_num))
  ugrow [le, hr, hs, ht, hc, hb]

theorem chord_sample (s : Scales b p q r) {c : Hy (Symbol ℂ)}
    (h : WarmShift b τ ω p q r A l c)
    (hu : LevelTest B a u) (hv : LevelTest B (!a) v) (hw : LevelTest B false w)
    (t : Hy ℝ) :
    ‖chord B l u v w (sample c l t)‖ ≲ₛ A / size l ^ 4 := by
  obtain ⟨J, F, hc, he, hf⟩ := h.reveal s t a
  have g := GRel.norm_hsum_const (R := subpow.Bound) (s := J)
    (f := fun i => chord B l u v w (F i)) (r := A / size l ^ 4)
    (fun i hi => chord_shown s.budget hu hv hw (hf i hi))
  have eq : Ev (‖chord B l u v w (sample c l t)‖ = ‖∑ i ∈ J, chord B l u v w (F i)‖) := by
    refine he.mono fun he => ?_
    rw [← map_sum, show sample c l t = ∑ i ∈ J, F i by ext; simp [he, Finset.sum_apply]]
  ugrow [g, eq, hc]

end

/-! ## Fiber coordinates -/

theorem tray_vertex {s : Finset I} {t : Finset J} {r : Finset K}
    {u : Arr I} {v : Arr J} {w : Arr K}
    (hu : Supported s u) (hv : Supported t v) (hw : Supported r w) (T : Vertex I J K) :
    testArr w (fire T u v) =
      ∑ x ∈ r ×ˢ (s ×ˢ t), w x.1 * (u x.2.1 * v x.2.2) * mat T x.1 x.2 := by
  have h : Supported (↑(s ×ˢ t) : Set (I × J)) (Micro.outer u v) := by
    intro x hx
    rw [outer_apply]
    by_cases hi : x.1 ∈ s
    · rw [hv _ (fun hj => hx (Finset.mem_product.mpr ⟨hi, hj⟩)), mul_zero]
    · rw [hu _ hi, zero_mul]
  rw [testArr_hsum, hsum_eq_sum r, fire_outer, Finset.sum_product]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [by_entries _ h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ => by rw [outer_apply]; ring
  · exact fun _ hk => by rw [hw _ hk, zero_mul]

def bunch (s : FamilySym I J K) (t : ℝ) (l : Lat) (B : ListBox)
    (u : FSeq 3 I) (v : FSeq 3 J) (w : FSeq 3 K) (z : K × I × J) :=
  chord B l (pr z.2.1 u) (pr z.2.2 v) (pr z.1 w)
    (sample (fun t x r p => s l t x r p z.1 z.2) l t)

def shifts (B : ListBox) := (B ×ˢ B ×ˢ B).image shift

def InBox [Fintype I] (B : ListBox) (u : FSeq 3 I) :=
  Supported (↑(B ×ˢ (Finset.univ : Finset I)) : Set (Port I)) u

theorem InBox.part [Fintype I] {B : ListBox} {u : FSeq 3 I}
    (h : InBox B u) (i : I) : Supported B (pr i u) := by
  intro k hk
  rw [pr_apply]
  exact h _ fun g => hk (Finset.mem_product.mp g).1

theorem inBox [Fintype I] {B : ListBox} {u : FSeq 3 I}
    (hu : FinSupp u) (h : hu.finset.image Prod.fst ⊆ B) : InBox B u :=
  fun i hi => hu.zero_off i fun hi' =>
    hi (Finset.mem_product.mpr ⟨h (Finset.mem_image_of_mem _ hi'), Finset.mem_univ _⟩)

section
variable [Fintype I] [Fintype J] [Fintype K]
    {u : FSeq 3 I} {v : FSeq 3 J} {w : FSeq 3 K}
    {s : FamilySym I J K} {T : ℝ → FVertex I J K}

theorem common_box (hu : FinSupp u) (hv : FinSupp v) (hw : FinSupp w) :
    ∃ B, InBox B u ∧ InBox B v ∧ InBox B w :=
  ⟨hu.finset.image Prod.fst ∪ (hv.finset.image Prod.fst ∪ hw.finset.image Prod.fst),
   inBox hu Finset.subset_union_left,
   inBox hv (Finset.subset_union_left.trans Finset.subset_union_right),
   inBox hw (Finset.subset_union_right.trans Finset.subset_union_right)⟩

theorem slice (h : Symbolizes s T) (t : ℝ) {B : ListBox}
    (hu : InBox B u) (hv : InBox B v) (hw : InBox B w) :
    testArr w (fire (T t) u v) = ∑ l ∈ shifts B, ∑ z, bunch s t l B u v w z := by
  rw [tray_vertex hu hv hw, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x => jump x.2.1 x.2.2 x.1) (t := shifts B)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [bunch, chord_eq]
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun x _ => ((x.1.2, x.2.1.2, x.2.2.2), (x.1.1, x.2.2.1, x.2.1.1)))
      (fun x _ => ((x.2.1, x.1.1), (x.2.2.2, x.1.2.1), x.2.2.1, x.1.2.2))
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · simp only [tray, Finset.mem_product, Finset.mem_filter]
      exact fun x ⟨⟨k, i, j⟩, e⟩ => ⟨Finset.mem_univ _, ⟨k.1, j.1, i.1⟩, e⟩
    · simp only [tray, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true]
      exact fun _ ⟨_, ⟨k, j, i⟩, e⟩ => ⟨⟨k, i, j⟩, e⟩
    · intro x hx
      rw [h, ← (Finset.mem_filter.mp hx).2]
      simp only [coeff, pr_apply]
      rfl
  · intro x hx
    simp only [Finset.mem_product] at hx
    exact Finset.mem_image.mpr ⟨(x.1.1, x.2.2.1, x.2.1.1), Finset.mem_product.mpr
      ⟨hx.1.1, Finset.mem_product.mpr ⟨hx.2.2.1, hx.2.1.1⟩⟩, rfl⟩

end

theorem sum_fixed {b : Budget} {A : Hy ℝ} (s : Finset I) (f : Hy (I → ℂ))
    (h : ∀ i ∈ s, ‖f i‖ ≲[b] A) : ‖∑ i ∈ s, f i‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      ((h i (Finset.mem_insert_self ..)).add ?_)
    exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

variable [Freq] [Fintype I] [Fintype J] [Fintype K]
    {b : Budget} {τ ω : Bool} {p q r A : Hy ℝ}
    {B : Hy ListBox} {u : Hy (FSeq 3 I)} {v : Hy (FSeq 3 J)} {w : Hy (FSeq 3 K)}

theorem peak_levels (h : Peak subpow u 1) (hb : Ev (InBox B u)) (i : I) :
    LevelTest B true (pr i u) := by
  obtain ⟨R, hr, _, h⟩ := h.out
  exact ⟨R, hr, (h.and hb).mono fun ⟨g, hb⟩ => ⟨hb.part i, show ∀ _, _ from fun x => g x i⟩⟩

theorem ball_levels (h : OBall subpow 1 u 1) (hb : Ev (InBox B u)) (i : I) :
    LevelTest B false (pr i u) := by
  obtain ⟨R, hr, _, h⟩ := h.out
  simp only [abs_one, mul_one] at h
  exact ⟨R, hr, (h.and hb).mono fun ⟨g, hb⟩ => ⟨hb.part i, Ball.pr (w := 1) g i⟩⟩

theorem Record.peak [VertexAPI]
    {s : Hy (FamilySym I J K)} {T : Hy (ℝ → FVertex I J K)}
    (h : Record b τ ω p q r A s T) (t : Hy ℝ) :
    PeakPrice subpow (T t) A := by
  refine PeakPrice.of_test (h.boxed.mono fun g => g t)
    (fun u v w hu hv hw huv hw' => ?_)
  obtain ⟨B, hB⟩ := ev_exists.mp (((hu.and hv).and hw).mono fun ⟨⟨i, j⟩, k⟩ => common_box i j k)
  obtain ⟨bu, bv, bw⟩ : Ev (InBox B u) ∧ Ev (InBox B v) ∧ Ev (InBox B w) :=
    ⟨hB.mono fun h => h.1, hB.mono fun h => h.2.1, hB.mono fun h => h.2.2⟩
  refine Budget.Bound.trans (.of_ev_eq ((h.exact_repr.and hB).mono fun ⟨r, i, j, k⟩ =>
    congrArg norm (slice r t i j k))) ?_
  refine Budget.Bound.trans (GRel.norm_hsum
    (f := fun l => ∑ z, bunch s t l B u v w z) (fun l _ => ?_)) (size_pay _ subpow A)
  refine sum_fixed _ (bunch s t l B u v w) (fun z _ => ?_)

  have g := (h.hot l).entry z.1 z.2
  have ww := ball_levels hw' bw z.1
  rcases huv with ⟨i, j⟩ | ⟨i, j⟩
  · exact chord_sample h.scales g (peak_levels i bu _) (ball_levels j bv _) ww t
  · exact chord_sample h.scales g (ball_levels i bu _) (peak_levels j bv _) ww t

/-! ## Assembly -/

omit [Freq] in
theorem provider [VertexAPI] : ModalAPI where
  estimates := conclude (fun h => h.peak)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Angular.Modal.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal
