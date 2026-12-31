module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Sheet
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds

/-!
# Ambient geometry and cost

## Warps

Rules for bounding the cost of pulling back through the winding movement
and rules about the more detailed estimates `Warp` and `Rates`.
`PullBound` can be deduced from `Warp`, but its composition rule
stands independently (does not need an underlying system of rates).
Note how the second-order derivative rule for the inverse matrix uses
the **pointwise** product of forward and backward bounds.

## Plays

* Warps are admissible as prefixes.
* At spatial width 1, a play preserves the local Box geometry, and indeed
  *all* distances in the core.
* At any width, the ambient pull cost can be bounded in terms of the
  temporal/spatial costs.
* At any width, moving the play by a small amount in *time* preserves all
  pair distances in the core.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry OAI.Analysis.Harmonic.SolidHarmonic
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic.Wind

open Set Filter Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

variable {F G : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3} {L M R L' R' : ℝ}

local notation "J" => jacobianWithin univ

/-! ## PullBound calculus -/

namespace PullBound

theorem mono (h : PullBound F x L R) (hl : L ≤ L') (hr : R ≤ R') (hle : L' ≤ R') :
    PullBound F x L' R' where
  reg := h.reg
  det_ne := h.det_ne
  le := hle
  jac := h.jac.trans hl
  inv := h.inv.trans hl
  prod := h.prod.trans hr
  dinv v := (h.dinv v).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

private theorem nonneg (h : PullBound F x L R) : 0 ≤ L := (norm_nonneg _).trans h.jac

private theorem nonneg' (h : PullBound F x L R) : 0 ≤ R := h.nonneg.trans h.le

attribute [local trop_rule] norm_matMul_le norm_mulVec_le

/-- Submultiplicativity under composition. -/
theorem comp (hg : PullBound G (F x) L' R') (hf : PullBound F x L R) :
    PullBound (G ∘ F) x (L' * L) (R' * R) := by
  have e := jacobianWithin_comp hg.reg.diff hf.reg.diff
  have b : (fun y => (J (G ∘ F) y)⁻¹) =ᶠ[𝓝 x] fun y => (J F y)⁻¹ * (J G (F y))⁻¹ := by
    filter_upwards [hf.reg.eventually,
      hf.reg.diff.continuousAt.eventually hg.reg.eventually] with y f g
    rw [jacobianWithin_comp g.diff f.diff, Matrix.mul_inv_rev]
  refine {
    reg := hg.reg.comp hf.reg
    det_ne := by rw [e, Matrix.det_mul]; exact mul_ne_zero hg.det_ne hf.det_ne
    le := mul_le_mul hg.le hf.le hf.nonneg hg.nonneg'
    jac := ?_
    inv := ?_
    prod := ?_
    dinv := fun v => ?_ }
  · rw [e]; trop [hg.jac, hf.jac]
  · rw [e, Matrix.mul_inv_rev]; trop [hf.inv, hg.inv]
  · rw [e, Matrix.mul_inv_rev]; trop [hf.prod, hg.prod]
  · have f := (hf.reg.cjac.matInv hf.det_ne).cdat v
    have g := (hf.reg.cdat v).after _ (hg.reg.cjac.matInv hg.det_ne)
    rw [dirDerivWithin_congr_near b, (f.matMul g).eqn, ← jacobianWithin_mulVec]
    apply (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · trop [hf.dinv v, hg.inv.trans hg.le, hf.nonneg']
    · trop [hf.prod, hg.dinv (J F x *ᵥ v), hg.nonneg']

private theorem of_jets (reg : RegularAt F x) (hd : (J F x).det ≠ 0)
    (hl : 1 ≤ L) (hr : 1 ≤ R)
    (jac : JetBound {v | ‖v‖ ≤ L⁻¹} (J F) x L)
    (inv : JetBound {v | ‖v‖ ≤ L⁻¹} (fun y => (J F y)⁻¹) x R) :
    PullBound F x (max L R) (L * R) where
  reg := reg
  det_ne := hd
  le := max_le (le_mul_of_one_le_right jac.nonneg hr) (le_mul_of_one_le_left inv.nonneg hl)
  jac := jac.norm.trans (le_max_left ..)
  inv := inv.norm.trans (le_max_right ..)
  prod := mul_le_mul jac.norm inv.norm (norm_nonneg _) jac.nonneg
  dinv v := by
    rw [um_box_eq] at inv
    exact (inv.dirDerivWithin_ball (inv_pos.mpr (one_pos.trans_le hl)) v).norm.trans_eq
      (by rw [div_inv_eq_mul, mul_comm, mul_comm R])

/-- A cruder rule useful for a single synthesis pulse. -/
theorem coarse (reg : RegularAt F x) (hd : ∀ᶠ y in 𝓝 x, (J F y).det = 1)
    (hl : 1 ≤ L) (jac : JetBound {v | ‖v‖ ≤ L⁻¹} (J F) x L) :
    PullBound F x (L ^ 2) (L ^ 3) := by
  have h := of_jets reg (hd.self_of_nhds ▸ one_ne_zero) hl (one_le_pow₀ hl (n := 2)) jac
  rw [max_eq_right (le_self_pow₀ hl (by decide)), ← pow_succ'] at h
  apply h
  apply jac.adjugate.congr
  filter_upwards [hd] with y h
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

end PullBound

private theorem jacobianWithin_cancel (f : RegularAt F x) (g : RegularAt G (F x))
    (h : Function.LeftInverse G F) : J G (F x) * J F x = 1 := by
  rw [← jacobianWithin_comp g.diff f.diff, show G ∘ F = id from funext h, jacobianWithin_id]

namespace Distorts

variable {e : AsymptoticVector3 ≃ AsymptoticVector3}

private theorem one (s : Distorts e M) (x) : J e.symm (e x) * J e x = 1 :=
  jacobianWithin_cancel (s.reg.regAt univ_mem) (s.regular_symm.regAt univ_mem) e.left_inv

theorem rear (s : Distorts e M) (t : Rates e x L R) :
    JetBound {v | ‖v‖ ≤ L⁻¹} (fun y => (J e y)⁻¹) x R :=
  t.backward.congr (Eventually.of_forall fun y => Matrix.inv_eq_left_inv (s.one y))

/-- Cost conversion. -/
theorem pull (s : Distorts e M) (x) : PullBound e x M (M * Real.sqrt M) := by
  obtain ⟨L, hl, R, hr, p, t, -⟩ := s.rates x
  have one' : (J e.symm (e x)).det * (J e x).det = 1 := by
    rw [← Matrix.det_mul, s.one, Matrix.det_one]
  have d := right_ne_zero_of_mul (one'.trans_ne one_ne_zero)
  exact (PullBound.of_jets (s.reg.regAt univ_mem) d hl.1 hr.1 t.forward (s.rear t)).mono
    (max_le hl.2 hr.2) p (by trop [hl.1.trans hl.2])

private theorem iso_jet (A : AsymptoticVector3 →L[𝓡] AsymptoticVector3)
    (ha : ∀ y, ‖A y‖ = ‖y‖) (f : AsymptoticVector3 → AsymptoticVector3) :
    JetBound {v | ‖v‖ ≤ 1⁻¹} (fun y => J A (f y)) x 1 := by
  apply JetBound.of_entry zero_le_one
  intro i j
  have h : ‖A (asymptoticUnitVec j) i‖ ≤ 1 := by
    apply (norm_le_pi_norm _ _).trans
    simp [ha, norm_asymptoticUnitVec]
  simp only [jacobianWithin_apply, dirDerivWithin, fderivWithin_univ, A.fderiv]
  exact (JetBound.const _).mono h

private theorem iso (A B : AsymptoticVector3 →L[𝓡] AsymptoticVector3)
    (l : Function.LeftInverse B A) (r : Function.RightInverse B A)
    (ha : ∀ y, ‖A y‖ = ‖y‖) :
    Distorts ⟨A, B, l, r⟩ 1 where
  reg := RegularOn.id.clm A
  regular_symm := RegularOn.id.clm B
  rates _ := by
    have hb y : ‖B y‖ = ‖y‖ := by rw [← ha, r y]
    exact ⟨1, ⟨le_rfl, le_rfl⟩, 1, ⟨le_rfl, le_rfl⟩, by simp,
      ⟨iso_jet A ha id, iso_jet B hb A⟩, ⟨iso_jet B hb id, iso_jet A ha B⟩⟩

theorem symm (s : Distorts e M) : Distorts e.symm M where
  reg := s.regular_symm
  regular_symm := s.reg
  rates x := by
    obtain ⟨L, hL, R, hR, p, h, k⟩ := s.rates (e.symm x)
    rw [Equiv.apply_symm_apply] at k
    exact ⟨R, hR, L, hL, (mul_comm ..).trans_le p, k, h⟩

end Distorts

theorem PullBound.polar (k : O2) (x) : PullBound k.act x 1 1 := by
  simpa using! (Distorts.iso k.act k⁻¹.act
    (fun _ => by simp) (fun _ => by simp) (by simp)).pull x

/-! ## Composing rates -/

variable {e f : AsymptoticVector3 ≃ AsymptoticVector3} {M' : ℝ}

/-- Small-scale position control from ambient Jacobian. -/
theorem jac_offset
    (reg : RegularAt F x) (h : JetBound {v | ‖v‖ ≤ L⁻¹} (J F) x L) (hL : 0 < L) :
    CJetOffset {v | ‖v‖ ≤ L⁻¹} F x 1 :=
  (PositiveOrderJetBound.of_jacobianWithin_ball reg h
    (mul_inv_cancel₀ hL.ne').le).toOffset zero_le_one

private theorem Distorts.chain (e' : Distorts e M) (f' : Distorts f M') (x) :
    J (e.trans f) x = J f (e x) * J e x :=
  jacobianWithin_comp (f'.reg.regAt univ_mem).diff (e'.reg.regAt univ_mem).diff

/-- Pointwise rate composition. -/
private theorem Rates.trans (s : Rates e x L R) (t : Rates f (e x) L' R')
    (e' : Distorts e M) (f' : Distorts f M')
    (h : 0 < L) (h' : 1 ≤ L') :
    Rates (e.trans f) x (L * L') (R * R') := by
  let P := {v : AsymptoticVector3 | ‖v‖ ≤ (L * L')⁻¹}
  have l : (L * L')⁻¹ ≤ L⁻¹ := inv_anti₀ h (le_mul_of_one_le_right h.le h')
  have le : P ⊆ {v | ‖v‖ ≤ L⁻¹} := fun _ hv => le_trans hv l
  have off := (jac_offset (e'.reg.regAt univ_mem) s.forward h).narrow
    (by trop [h, h']) l (B := L'⁻¹) (by trop [h, h'])
  constructor
  · have jet := (t.forward.comp_offset off).matMul (s.forward.mono_set le)
    exact (jet.congr (Eventually.of_forall fun y => e'.chain f' y)).mono (mul_comm _ _).le
  · have jet := (s.backward.mono_set le).matMul (t.backward.comp_offset off)
    apply jet.congr
    apply Eventually.of_forall
    intro y
    change J (f.symm.trans e.symm) (f (e y)) = _
    rw [f'.symm.chain e'.symm, Equiv.symm_apply_apply]

omit [Scale] in
private theorem memMul {L L' M M' : ℝ} (h : L ∈ Icc 1 M) (h' : L' ∈ Icc 1 M') :
    L * L' ∈ Icc 1 (M * M') :=
  ⟨one_le_mul_of_one_le_of_one_le h.1 h'.1,
    mul_le_mul h.2 h'.2 (zero_le_one.trans h'.1) (zero_le_one.trans (h.1.trans h.2))⟩

theorem Distorts.trans (s : Distorts e M) (t : Distorts f M') :
    Distorts (e.trans f) (M * M') where
  reg := t.reg.after s.reg
  regular_symm := s.regular_symm.after t.regular_symm
  rates x := by
    obtain ⟨L, hL, R, hR, hp, h, k⟩ := s.rates x
    obtain ⟨L', hL', R', hR', hp', h', k'⟩ := t.rates (e x)
    have m := zero_le_one.trans (hL.1.trans hL.2)
    refine ⟨L * L', memMul hL hL', R * R', memMul hR hR', ?_,
      h.trans h' s t (zero_lt_one.trans_le hL.1) hL'.1, ?_⟩
    · rw [Real.sqrt_mul m, mul_mul_mul_comm L, mul_mul_mul_comm M]
      exact mul_le_mul hp hp' (mul_nonneg (zero_le_one.trans hL'.1) (zero_le_one.trans hR'.1))
        (mul_nonneg m (Real.sqrt_nonneg _))
    · rw [mul_comm L, mul_comm R]
      exact k'.trans (by simpa using k) t.symm s.symm
        (zero_lt_one.trans_le hR'.1) hR.1

theorem Warp.trans (s : Warp e M) (t : Warp f M') :
    Warp (e.trans f) (M * M') where
  toDistorts := s.toDistorts.trans t.toDistorts
  fixes x hx := by rw [Equiv.trans_apply, s.fixes x hx, t.fixes x hx]
  det x := det_jacobianWithin_comp_one (f := f) (g := e) (t.det (e x)) (s.det x)

/-! ## Rehearsal (scale and rotation conjugacy) -/

/-- Volume under a linear lens. -/
theorem lens_det (A B : AsymptoticVector3 →L[𝓡] AsymptoticVector3) (inv : Function.RightInverse B A)
    (h : (J F (B x)).det = 1) : (J (A ∘ F ∘ B) x).det = 1 := by
  have prod := jacobianWithin_cancel (x := x) (RegularAt.id.clm B) (RegularAt.id.clm A) inv
  have const (y z) : J A y = J A z := by
    simp [jacobianWithin_eq_toMatrix']
  have d := differentiableAt_of_det_jacobianWithin_ne_zero (h.symm ▸ one_ne_zero)
  rw [jacobianWithin_comp A.differentiableAt (d.comp x B.differentiableAt),
    Matrix.det_mul, det_jacobianWithin_comp_left h B.differentiableAt,
    const _ (B x), ← Matrix.det_mul, prod, Matrix.det_one]

variable {r : 𝓡}

private def lensF (r z : 𝓡) := r • O2.rotate z
private def lensB (r z : 𝓡) := (O2.rotate (-z)).comp
    (r⁻¹ • ContinuousLinearMap.id 𝓡 AsymptoticVector3)

/-- Scale and rotate the room. -/
def lens (hr : ‖r‖ = 1) (z : 𝓡) : AsymptoticVector3 ≃ AsymptoticVector3 where
  toFun x := r • O2.rotate z x
  invFun x := O2.rotate (-z) (r⁻¹ • x)
  left_inv x := by
    have hn : r ≠ 0 := norm_ne_zero_iff.mp (hr.symm ▸ one_ne_zero)
    simp [O2.proper_neg, hn]
  right_inv x := by
    have hn : r ≠ 0 := norm_ne_zero_iff.mp (hr.symm ▸ one_ne_zero)
    simp [O2.proper_neg, hn]

/-- Replay an ambient diffeomorphism under a lens. -/
def withLens (hr : ‖r‖ = 1) (z : 𝓡) (e : AsymptoticVector3 ≃ AsymptoticVector3) :
    AsymptoticVector3 ≃ AsymptoticVector3 :=
  (lens hr z).symm.trans (e.trans (lens hr z))

theorem withLens_apply (hr : ‖r‖ = 1) (z : 𝓡) (x) :
    withLens hr z e x = rehearse r z e x := rfl

theorem withLens_symm (hr : ‖r‖ = 1) (z : 𝓡) :
    (withLens hr z e).symm = withLens hr z e.symm := by
  rw [withLens, withLens, Equiv.symm_trans, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_assoc]

section
variable (hr : ‖r‖ = 1) (z : 𝓡)

theorem lens_norm (x) : ‖lens hr z x‖ = ‖x‖ := by simp [lens, norm_smul, hr]

theorem lens_symm_norm (x) : ‖(lens hr z).symm x‖ = ‖x‖ := by
  rw [← lens_norm hr z, Equiv.apply_symm_apply]

theorem Warp.rehearse (s : Warp e M) : Warp (withLens hr z e) M where
  toDistorts := by
    have a : Distorts (lens hr z) 1 := Distorts.iso (lensF r z) (lensB r z)
      (lens hr z).left_inv (lens hr z).right_inv (lens_norm hr z)
    simpa only [withLens, one_mul, mul_one] using a.symm.trans (s.toDistorts.trans a)
  fixes x hx := by
    change lens hr z (e ((lens hr z).symm x)) = _
    rw [s.fixes _ (by rwa [lens_symm_norm]), Equiv.apply_symm_apply]
  det x := lens_det (lensF r z) (lensB r z) (F := e) (x := x) (lens hr z).right_inv (s.det _)

end

/-! ## Consequences -/

namespace Distorts

theorem bound (s : Distorts e M) : 1 ≤ M := by
  obtain ⟨_, h, _⟩ := s.rates 0
  exact h.1.trans h.2

theorem offset (s : Distorts e M) (x) : CJetOffset {v | ‖v‖ ≤ M⁻¹} e x 1 := by
  obtain ⟨L, hL, _, _, _, t, _⟩ := s.rates x
  have pos := zero_lt_one.trans_le hL.1
  exact (jac_offset (s.reg.regAt univ_mem) t.forward pos).mono_set fun _ hv =>
    le_trans hv (inv_anti₀ pos hL.2)

end Distorts

namespace Warp

theorem mono (s : Warp e M) (le : M ≤ M') : Warp e M' where
  reg := s.reg
  regular_symm := s.regular_symm
  fixes := s.fixes
  det := s.det
  rates x := by
    obtain ⟨L, hL, R, hR, p, h, k⟩ := s.rates x
    exact ⟨L, ⟨hL.1, hL.2.trans le⟩, R, ⟨hR.1, hR.2.trans le⟩,
      p.trans (mul_le_mul le (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg _)
        (zero_le_one.trans (s.bound.trans le))), h, k⟩

theorem symm (s : Warp e M) : Warp e.symm M where
  toDistorts := s.toDistorts.symm
  fixes x hx := by conv => lhs; rw [← s.fixes x hx, Equiv.symm_apply_apply]
  det x := by
    simpa [Matrix.det_mul, s.det] using congrArg Matrix.det (s.toDistorts.symm.one x)

theorem refl : Warp (Equiv.refl _) 1 where
  toDistorts := Distorts.iso (.id ..) (.id ..) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  fixes _ _ := rfl
  det x := by rw [show (Equiv.refl _ : AsymptoticVector3 → AsymptoticVector3) =
    id from rfl, jacobianWithin_id, Matrix.det_one]

end Warp

/-! ## Plays and unit boxes -/

theorem Warp.mapsSpatial (s : Warp e M) : Play.MapsSpatial M⁻¹ e where
  reg := s.reg.mono (subset_univ _)
  jet _ := s.offset _

theorem Warp.asPrefix (s : Warp e M) : Play.Prefix M⁻¹ e e.symm where
  pos := inv_pos.mpr (zero_lt_one.trans_le s.bound)
  le := inv_le_one_of_one_le₀ s.bound
  left := e.left_inv
  right := e.right_inv
  outside := s.fixes _
  ni := s.reg.ni
  ni_inv := s.regular_symm.ni
  det _ := s.det _
  maps := s.mapsSpatial
  maps_inv := s.symm.mapsSpatial

theorem Warp.inner (s : Warp e M) (hx : ‖x‖ ≤ 1) : ‖e x‖ ≤ 1 :=
  Play.shell_le (s.asPrefix.radial x) le_rfl hx

end

namespace Play

variable {P : Play} {W ε T L : ℝ} {t : 𝓡} {x y : AsymptoticVector3}

theorem At.core (h : P.At W ε T L t) (hx : ‖x‖ ≤ 1) : ‖P.f t x‖ ≤ 1 :=
  shell_le (h.norm x) le_rfl hx

theorem Maps.fixed {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (h : Maps T L F t x) (ht : 0 ≤ T)
    {p} (hp : WDisc x L p) : WDisc (F t x) 1 (fun z => F t (p z)) :=
  h one_pos le_rfl (.const t (by simpa)) (by simpa)

private theorem Maps.lip {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : Maps T L F t y) (ht : 0 ≤ T) (hL : 0 < L)
    (far : ‖F t x - F t y‖ ≤ 1) :
    ‖F t x - F t y‖ ≤ ‖x - y‖ / L := by
  rcases le_or_gt L ‖x - y‖ with g | g
  · exact far.trans ((one_le_div hL).mpr g)
  simpa using WDisc.norm_sub_of_line (f := F t) (fun _ hv => h.fixed ht (.line y hv)) g

theorem At.forward (h : P.At W ε T L t) (ht : 0 ≤ T) (hL : 0 < L)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖P.f t x - P.f t y‖ ≤ ‖x - y‖ / L :=
  (h.on_f hy).lip ht hL (um_sub (h.core hx) (h.core hy))

theorem At.backward (h : P.At W ε T L t) (ht : 0 ≤ T) (hL : 0 < L)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ * L ≤ ‖P.f t x - P.f t y‖ := by
  apply (le_div_iff₀ hL).mp
  have e := (h.on_b (h.core hy)).lip (x := P.f t x) (mul_nonneg ht hL.le) hL
  rw [h.left, h.left] at e
  exact e (um_sub hx hy)

/-- Unit spatial width ⇒ all core distances preserved. -/
theorem At.core_metric (h : P.At W ε T 1 t) (ht : 0 ≤ T)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖P.f t x - P.f t y‖ = ‖x - y‖ := by
  apply le_antisymm
  · simpa using h.forward ht one_pos hx hy
  · simpa using h.backward ht one_pos hx hy

theorem At.core_box (h : P.At W ε T 1 t) (ht : 0 ≤ T) (hx : ‖x‖ ≤ 1) :
    Box (P.f t) x 1 1 := by
  apply Box.one
  · exact fun _ hy => h.core_metric ht (um_transfer hx hy.le le_rfl) hx
  · intro y hy
    have u := um_transfer (h.core hx) hy.le le_rfl
    refine ⟨_, ?_, h.right y⟩
    simpa only [← h.core_metric ht (shell_le (h.b_norm y) le_rfl u) hx, h.right y]
  · intro q hq hc
    have hd z hz := um_transfer hx (hc z hz).le le_rfl
    exact ((h.on_f (hd 0 (by simp))).fixed ht
      (WDisc.of_bdisc (hq.bdisc hd) rfl)).disc

/-! ## Moving in time -/

/-- Pair stability: a local step in time preserves *all* core distances. -/
theorem Good.pair_time [HarmCol] (h : P.Good W ε T L univ) {u}
    (hl : ‖u - t‖ < T) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖P.f u x - P.f u y‖ = ‖P.f t x - P.f t y‖ := by
  have n z : NearlyInternalOn (fun t => P.f t z) (uIcc t u) :=
    h.control_f.ni.after (.prod .id (.const z))
  have sm := (inv_mul_lt_one₀ h.time_pos).mpr hl
  let v s z := VJet.ceval (P.cmd s) (P.f s z)
  refine um_eq_rel sm (((n x).sub (n y)).small_gronwall (f' := fun s => v s x - v s y)
    ?_ ?_ (inv_pos.mpr h.time_pos).le sm).2
  · intro s _
    have a := h.atAll s
    exact ((a.ode (hx.trans h.workspace)).sub
      (a.ode (hy.trans h.workspace))).hasDerivWithinAt
  · intro s _
    have a := h.atAll s
    rw [mul_comm]
    exact ((VJet.regular_ceval_at_jetNorm _).mono (subset_univ _)).lip_unit
      (um_box_isOpen zero_lt_one) (fun _ => seg_box (a.core hy) (a.core hx))
      (fun _ hz => (VJet.cjet_ceval_unit _ hz).mono (h.jet_cmd s).norm)
/-! ## Prices on a good play

Toward `I.Tail.Footage` and `HarmonicTransfer.BufferedCylinder`. Here pay a cubic paired cost,
but keep the single coordinate changes cheap in both directions.
Derive the prices using only the *relevant* width: inner space
width in the core, command time width outside. In particular for
a short piece of the play one may compose these prices with much
sharper ones at an endpoint of the preceding piece (via `Warp`).
-/

variable {C : ℝ}

namespace Controlled

variable {τ : ℝ} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

private theorem price {A D : ℝ}
    (h : CJetOffset (closedBall 0 A ×ˢ closedBall 0 D) (Function.uncurry f) (t, x) 1)
    (a : 0 < A) (d : 0 < D) (c : D⁻¹ ≤ C) :
    JetBound (closedBall 0 C⁻¹) (jacobianWithin univ (f t)) x C := by
  have k := inv_pos.mpr d
  have i : C⁻¹ ≤ D := (inv_anti₀ k c).trans_eq (inv_inv D)
  have off : CJetOffset (closedBall 0 C⁻¹) (f t) x 1 :=
    h.offset.right fun _ hm => ⟨mem_closedBall_self a.le, closedBall_subset_closedBall i hm⟩
  simpa using off.toMap.cjac (inv_pos.mpr (k.trans_le c)) subset_rfl

theorem inner_jac (g : Controlled T τ L f) (t) (hx : ‖x‖ ≤ 1) (hl : L⁻¹ ≤ C) :
    JetBound (closedBall 0 C⁻¹) (jacobianWithin univ (f t)) x C :=
  price (g.jet t hx).toOffset g.pos g.pos_space hl

private theorem outer_jac (g : Controlled T τ L f) (t) (hx : 1 < ‖x‖) (ht : T⁻¹ ≤ C) :
    JetBound (closedBall 0 C⁻¹) (jacobianWithin univ (f t)) x C :=
  price (g.jet_out t hx) g.pos_time g.pos_time ht

end Controlled

namespace Good

variable (g : P.Good W ε T L univ)
include g

theorem reg_b_slice (t x) : RegularAt (P.b t) x :=
  (g.regular_b.regAt univ_mem).comp ((RegularAt.const t).prod .id)

theorem jac_one (t x) :
    jacobianWithin univ (P.f t) (P.b t x) * jacobianWithin univ (P.b t) x = 1 :=
  jacobianWithin_cancel (g.reg_b_slice t x) (g.reg_slice t _) (g.atAll t).right

theorem back_jac (t x) :
    jacobianWithin univ (P.b t) x = (jacobianWithin univ (P.f t) (P.b t x))⁻¹ :=
  (Matrix.inv_eq_right_inv (g.jac_one t x)).symm

private theorem of_jacs (hc : 1 ≤ C)
    (jac : JetBound (closedBall 0 C⁻¹) (jacobianWithin univ (P.f t)) (P.b t x) C)
    (back : JetBound (closedBall 0 C⁻¹) (jacobianWithin univ (P.b t)) x C) :
    PullBound (P.f t) (P.b t x) C (C ^ 3) :=
  { PullBound.coarse (g.reg_slice t _) (Eventually.of_forall (g.atAll t).det) hc
      (by rwa [um_box_eq]) with
    le := le_self_pow₀ hc (by decide)
    jac := jac.norm
    inv := by rw [← g.back_jac]; exact back.norm }

theorem inside_price (hx : ‖x‖ ≤ 1) (hl : L⁻¹ ≤ C) :
    PullBound (P.f t) (P.b t x) C (C ^ 3) :=
  g.of_jacs (((one_le_inv₀ g.space_pos).mpr g.space_le).trans hl)
    (g.control_f.inner_jac t (g.control_b.norm_le t hx le_rfl) hl)
    (g.control_b.inner_jac t hx hl)

theorem outside_price (hx : 1 < ‖x‖) (ht : T⁻¹ ≤ C) :
    PullBound (P.f t) (P.b t x) C (C ^ 3) :=
  have hb := hx.trans_eq (shell_outer (g.control_b.norm t x) hx).symm
  g.of_jacs (((one_le_inv₀ g.time_pos).mpr g.time_le).trans ht)
    (g.control_f.outer_jac t hb ht)
    (g.control_b.outer_jac t hx ht)

theorem priced (ht : T⁻¹ ≤ C) (hl : L⁻¹ ≤ C) :
    PullBound (P.f t) (P.b t x) C (C ^ 3) :=
  (le_or_gt ‖x‖ 1).elim (fun h => g.inside_price h hl) (fun h => g.outside_price h ht)

theorem pull (t x) (ht : T⁻¹ ≤ C) (hl : L⁻¹ ≤ C) :
    PullBound (P.f t) x C (C ^ 3) :=
  (g.atAll t).left x ▸ g.priced ht hl

end Good
end Play
end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
