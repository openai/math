module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Group.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassUniform

/-!
# Through one collision

* Kinematic estimates, especially decay from transverse projections
  (`Shape.bonus`).
* Transfer of shifted regularity (`Lens.shift` for wire transport,
  `Shape.shift` for collision with affine phase): use simultaneous
  displacements of output label and ray time; density estimates by
  product rule and kinematics; under-the-integral differentiation.
  Note the availability of a rough input, provided the ray-time
  compensation arranges its displacement to admit the required
  shift estimates. This feature will chain, giving three-step smoothing.
* In particular Xₘ estimates with polynomial costs in translations
  and phase parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Gauge MeasureTheory
open scoped Accelerate FastAdditive

/-! ## Kinematics -/

section Kinematics
variable {G : Gauge} {n d e : ℕ} {a b : ℋ ℝ}

/-- Label with bounded frame. -/
structure Frame (G : Gauge) (L : ℋ Label) : Prop where
  ok : Ev L.Ok
  ray : G.Dom L.ray 1
  proj : G.Dom L.proj 1
  lift : G.Dom L.lift 1
  freq : G.Dom L.freq⁻¹ 1

/-- Good kinematics: collision, bounded frames, transverse pairs
of leaves, bounded coefficients. -/
structure Shape (G : Gauge) (P : ℋ (Collision n)) : Prop where
  ok : Ev P.Ok
  leaf (i : Fin n) : Frame G (P.leaf i)
  out : Frame G P.out
  sep (i j : Fin n) (_ : i ≠ j) :
    G.Dom (1 : ℋ ℝ) ((P.leaf j).cov ⬝ᵥ (P.leaf i).ray)
  coeff (hv ho) : G.Dom (P.coeff hv ho) 1

/-- Good wire transport, apart from translation (to be
controlled on average). -/
structure Lens (G : Gauge) (T : ℋ Tx) : Prop where
  ok : Ev T.Ok
  linear : G.Dom T.A 1
  inverse : G.Dom T.A.inv 1
  coeff (h) : G.Dom (T.coeff h) 1

variable {L M : ℋ Label} {P : ℋ (Collision n)}
variable {z : ℋ (X 4)} {y : ℋ (X 3)} {t : ℋ ℝ}

theorem limited_mv {A : ℋ (Mat d e)} {x : ℋ (X e)}
    (h : G.Dom A 1) (hx : G.Dom x a) : G.Dom (A.mv x) a := by
  simpa only [one_mul] using h.mv hx

theorem Frame.rayAt (h : Frame G L) (hy : G.Dom y a) (ht : G.Dom t a) :
    G.Dom (L.rayAt y t) a :=
  (limited_mv h.lift hy).add (by simpa only [mul_one] using ht.smul h.ray)

theorem Frame.of_rayAt (h : Frame G L) (hz : G.Dom (L.rayAt y t) a) :
    G.Dom y a ∧ G.Dom t a := by
  refine ⟨(limited_mv h.proj hz).congr (h.ok.mono fun h => h.proj_rayAt ..), ?_⟩
  simpa only [mul_one] using ((hz.coord 0).mul h.freq).congr (x' := t) (h.ok.mono fun h => by
    rw [L.rayAt_time, mul_assoc, mul_inv_cancel₀ h.1.ne', mul_one])

theorem Frame.of_pair (h : Frame G L) (g : Frame G M)
    (hsep : G.Dom (1 : ℋ ℝ) (M.cov ⬝ᵥ L.ray))
    (hl : G.Dom (L.proj.mv z) a) (hm : G.Dom (M.proj.mv z) a) : G.Dom z a := by
  let t : ℋ ℝ := z 0 / L.freq
  let x : ℋ (X 4) := L.lift.mv (L.proj.mv z)
  have he : Ev (x + t • L.ray = z) := h.ok.mono fun h => h.rayAt_proj ..
  have ht : G.Dom (t * (M.cov ⬝ᵥ L.ray)) a := by
    have hx : G.Dom x a := limited_mv h.lift hl
    refine ((hm.sub (limited_mv g.proj hx)).coord 2).congr ?_
    evt [he]
    rw [← he, Mat.mv_add, Mat.mv_smul, add_sub_cancel_left, Pi.smul_apply,
      smul_eq_mul, M.proj_phase]
  exact (h.rayAt hl ((one_to_mul' hsep t).trans ht)).congr he

namespace Shape

open Finset

theorem many (h : Shape G P) : 3 ≤ n := by
  have := Ev.const_iff.mp (h.ok.mono fun h => h.arity)
  omega

/-- Some leaf (even excluding a chosen one) sees the event:
its projection alone controls event size. -/
theorem sees (h : Shape G P) (z : ℋ (X 4)) (skip : Fin n) :
    ∃ i, i ≠ skip ∧ G.Dom z (1 + ‖(P.leaf i).proj.mv z‖) := by
  have hc : 1 < (univ.erase skip).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have := h.many
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc
  rcases Dom.total (G := G)
      (1 + ‖(P.leaf i).proj.mv z‖) (1 + ‖(P.leaf j).proj.mv z‖) with hl | hr
  · exact ⟨j, (mem_erase.mp hj).1, (h.leaf i).of_pair (h.leaf j)
      (h.sep i j hij) ((dom_wgt _).trans hl) (dom_wgt _)⟩
  · exact ⟨i, (mem_erase.mp hi).1, (h.leaf i).of_pair (h.leaf j)
      (h.sep i j hij) (dom_wgt _) ((dom_wgt _).trans hr)⟩

/-- Combine d powers of output label decay (from a non-rough
leaf) with e powers of ray-time decay (from another leaf). -/
theorem bonus (h : Shape G P) (y : ℋ (X 3)) (t : ℋ ℝ)
    (rough : Fin n) {r : Fin n → ℕ} (hd : ∀ i, i ≠ rough → d ≤ r i) (he : ∀ i, e ≤ r i) :
    G.Dom (∏ i, (wgt (r i) ((P.leaf i).proj.mv (P.out.rayAt y t)))⁻¹)
      ((wgt d y)⁻¹ * (wgt e t)⁻¹) := by
  let Y : ℋ (Fin n → X 3) := fun i => (P.leaf i).proj.mv (P.out.rayAt y t)
  obtain ⟨i, hi, hz⟩ := h.sees (P.out.rayAt y t) rough
  obtain ⟨j, hj, hz'⟩ := h.sees (P.out.rayAt y t) i
  have hy := (wgti_dom (Y i) (hd i hi)).trans (wgti (h.out.of_rayAt hz).1 _)
  have ht := (wgti_dom (Y j) (he j)).trans (wgti (h.out.of_rayAt hz').2 _)
  apply Dom.trans _ (hy.mul ht)
  apply dom_nn
  · exact .all (prod_nonneg fun _ _ => (inv_pos.mpr (wgt_pos ..)).le)
  evt []
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hj, mem_univ j⟩), ← mul_assoc]
  exact mul_le_of_le_one_right
    (mul_nonneg (inv_pos.mpr (wgt_pos ..)).le (inv_pos.mpr (wgt_pos ..)).le)
    (prod_le_one₀ (fun _ _ => (inv_pos.mpr (wgt_pos ..)).le)
      (fun _ _ => inv_le_one_of_one_le₀ (one_le_wgt ..)))

end Shape

variable {m : ℕ}

theorem Path.dot {μ : ℋ (Move (X d))} {v : ℋ (X d)} (h : Path G m μ) (hv : G.Dom v a)
    (δ : ℋ (X 3)) (hδ : Ev (‖δ‖ < 1)) :
    G.Sym m (fun δ => v ⬝ᵥ μ δ) δ (fun _ => 1) a := by
  refine Sym.sum _ (f := fun i δ => v i * μ δ i) fun i _ => ?_
  simpa only [mul_one] using (Sym.const (hv.coord i)).mul ((h.sym δ hδ).apply i)

theorem Path.mv {μ : ℋ (Move (X d))} {A : ℋ (Mat e d)}
    (h : Path G m μ) (ha : G.Dom A 1) :
    Path G m (fun δ => A.mv (μ δ)) :=
  ⟨fun δ hδ => Sym.pi fun i => h.dot (ha.coord i) δ hδ⟩

theorem Path.coord {μ : ℋ (Move (X d))} (h : Path G m μ) (i : Fin d) :
    Path G m (fun δ => μ δ i) :=
  ⟨fun δ hδ => (h.sym δ hδ).apply i⟩

variable {μ : ℋ (Move (X 3))}

theorem Frame.path {τ : ℋ (Move ℝ)} (h : Frame G L) (hμ : Path G m μ) (hτ : Path G m τ) :
    Path G m (fun δ => L.rayAt (μ δ) (τ δ)) :=
  ⟨fun δ hδ => ((hμ.mv h.lift).sym δ hδ).add (by
    simpa only [mul_one] using (hτ.sym δ hδ).smul (Sym.const h.ray))⟩

namespace Lens

variable {T : ℋ Tx} {c : ℋ ℝ} {f : ℋ Signal}

theorem transfer (h : Lens G T) (y : ℋ (X 3)) (n : ℕ) :
    G.Dom (wgt n (T.back y))⁻¹ (wgt n T.d * (wgt n y)⁻¹) := by
  have hy : G.Dom y ((1 + ‖T.d‖) * (1 + ‖T.back y‖)) :=
    (((limited_mv h.linear (dom_wgt (T.back y))).trans
      (one_to_mul (one_plus _) _)).add
      ((dom_wgt T.d).trans (one_to_mul' (one_plus _) _))).congr
      (h.ok.mono fun h => h.go_back _)
  have hw : G.Dom (wgt n y) (wgt n T.d * wgt n (T.back y)) := by
    simpa only [wgt, mul_pow] using
      (((one_plus T.d).trans (one_to_mul' (one_plus _) _)).add hy.norm).pow n
  refine ((hw.inv_real (.all (wgt_ne _ _))).mul_left _).congr ?_
  evt []
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (wgt_ne _ _), one_mul]

/-- Wire transport shifts the label-decay weight at a polynomial
cost in the translation. -/
theorem shift (h : Lens G T) (hf : Shift G m n c (fun δ => T.A.inv.mv (μ δ)) f a) :
    Shift G m n c μ (T.send f) (a * wgt n T.d) := by
  refine ⟨fun y δ hδ => Sym.pi fun i => ?_⟩
  simp only [Tx.send, Tx.back_add, mul_assoc]
  have hf' := (hf.sym (T.back y) δ hδ).mono ((h.transfer y n).mul_left _)
  simpa only [one_mul] using (Sym.const (h.coeff i)).mul (hf'.apply i)

theorem decay (h : Lens G T) (hc : G.Dom (1 : ℋ ℝ) c) (hf : Decay G m n c f a) :
    Decay G m n c (T.send f) (a * wgt n T.d) :=
  (h.shift (hf.shift hc (Path.identity.mv h.inverse))).decay hc

end Lens

end Kinematics

/-! ## Scattering -/

variable {G : Gauge} {n : ℕ}

def density (P : Collision n) (phase : X 4 → ℝ) (f : Fin n → Signal)
    (hv : Fin n → Hel) (ho : Hel) (z : X 4) : ℂ :=
  P.coeff hv ho * Complex.exp (Complex.I * phase z) * P.factor f z hv

/-- Collision integrability for central rule. -/
def AbsInt (P : Collision n) (phase : X 4 → ℝ) (f : Fin n → Signal) :=
  ∀ hv ho y, Integrable (fun t => density P phase f hv ho (P.out.rayAt y t))

structure Affine (φ : X 4 → ℝ) (v : X 4) : Prop where
  eq (z) : φ z = φ 0 + v ⬝ᵥ z

variable {m d : ℕ} {r : Fin n → ℕ}
variable {δ : ℋ (X 3)} {c : ℋ ℝ} {a : ℋ (Fin n → ℝ)}
variable {f : ℋ (Fin n → Signal)} {P : ℋ (Collision n)}
variable {φ : ℋ (X 4 → ℝ)} {v : ℋ (X 4)}

theorem Path.osc {σ : ℋ (Move (X 4))} (h : Path G m σ)
    (hc : G.Dom (1 : ℋ ℝ) c) (hφ : Ev (Affine φ v)) (hδ : Ev (‖δ‖ < 1)) (z : ℋ (X 4)) :
    G.Sym m (fun δ => Complex.exp (Complex.I * φ (z + σ δ))) δ (fun _ => c) (wgt m v) := by
  apply phase hc (one_plus v)
  refine ((Drift.const (φ z)).add (h.dot (dom_wgt v) δ hδ).drift).congr ?_
  evt [hφ]
  exact Eventually.of_forall fun _ => by dsimp; rw [hφ.eq, dotProduct_add, ← add_assoc, ← hφ.eq]

private theorem sym_sign {g : ℋ (Move ℂ)} {b : ℋ ℝ}
    (h : G.Sym m g δ (fun _ => c) b) (i : Fin n) :
    G.Sym m (fun δ => Far.signAct i (g δ)) δ (fun _ => c) b := by
  by_cases hi : Far.sign i < 0
  · simp only [Far.signAct, hi, ite_true]
    exact h.clm Complex.conjCLE.toContinuousLinearMap
  · simpa only [Far.signAct, hi, ite_false] using h

namespace Shape

theorem density_sym {σ : ℋ (Move (X 4))} (h : Shape G P)
    (hσ : Path G m σ) (hc : G.Dom (1 : ℋ ℝ) c) (hφ : Ev (Affine φ v))
    (hf : ∀ i, Shift G m (r i) c (fun δ => (P.leaf i).proj.mv (σ δ)) (f i) (a i))
    (hδ : Ev (‖δ‖ < 1)) (hv ho) (z : ℋ (X 4)) :
    G.Sym m (fun δ => density P φ f hv ho (z + σ δ)) δ (fun _ => c)
      (wgt m v * ∏ i, a i * (wgt (r i) ((P.leaf i).proj.mv z))⁻¹) := by
  have he := (Sym.const (h.coeff hv ho)).mul (hσ.osc hc hφ hδ z)
  simp only [one_mul] at he
  refine he.mul (g := fun δ => P.factor f (z + σ δ) hv) ?_
  simp only [Collision.factor, Mat.mv_add]
  exact Sym.prod _ (f := fun i δ => Far.signAct i
    (f i ((P.leaf i).proj.mv z + (P.leaf i).proj.mv (σ δ)) (hv i))) fun i _ =>
    sym_sign (((hf i).sym _ δ hδ).apply _) i

end Shape

theorem wgti_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (h : Module.finrank ℝ E < n) :
    Integrable (fun x => (wgt n x)⁻¹) μ := by
  have hb : (Module.finrank ℝ E : ℝ) < n := by exact_mod_cast h
  simpa only [fun x : E => Real.rpow_neg (show 0 ≤ 1 + ‖x‖ from by positivity),
    Real.rpow_natCast, wgt] using integrable_one_add_norm hb

section
variable {Q : Collision n} {θ : X 4 → ℝ} {w : X 4} {g : Fin n → Signal}

theorem Affine.continuous (h : Affine θ w) : Continuous θ := by
  rw [show θ = fun z => θ 0 + w ⬝ᵥ z from funext h.eq]
  unfold dotProduct
  fun_prop

theorem continuous_sign (i : Fin n) : Continuous (Far.signAct i) := by
  unfold Far.signAct
  split_ifs <;> fun_prop

theorem density_continuous (h : Continuous θ) (hg : ∀ i, Continuous (g i)) (hv ho) :
    Continuous (density Q θ g hv ho) := by
  unfold density Collision.factor
  refine Continuous.mul (by clear hg; fun_prop) (continuous_finsetProd _ fun i _ => ?_)
  refine (continuous_sign i).comp ((continuous_apply (hv i)).comp ((hg i).comp ?_))
  clear hg
  unfold Mat.mv
  fun_prop

end

namespace Shape

variable {μ : ℋ (Move (X 3))} {τ : ℋ (Move ℝ)}

section
variable (h : Shape G P) (hμ : Path G m μ) (hτ : Path G m τ)
    (hc : G.Dom (1 : ℋ ℝ) c) (hφ : Ev (Affine φ v))
    (hf : ∀ i, Shift G m (r i) c
      (fun δ => (P.leaf i).proj.mv (P.out.rayAt (μ δ) (τ δ))) (f i) (a i))
    (hcont : Ev (∀ i, Continuous (f i)))
    (rough : Fin n) (hd : ∀ i, i ≠ rough → d ≤ r i) (he : ∀ i, 2 ≤ r i)

include h hμ hτ hc hφ hf hcont rough hd he

private theorem integral_shift (hδ : Ev (‖δ‖ < 1)) (hv ho) (y : ℋ (X 3)) :
    G.Sym m
      (fun δ => ∫ t, density P φ f hv ho (P.out.rayAt (y + μ δ) (t + τ δ)))
      δ (fun _ => c) (wgt m v * (∏ i, a i) * (wgt d y)⁻¹) ∧
    Ev (Integrable (fun t => density P φ f hv ho (P.out.rayAt (y + μ δ) (t + τ δ)))) := by
  rw [and_comm]
  refine sym_integral_uniform
    (f := fun δ t => density P φ f hv ho (P.out.rayAt (y + μ δ) (t + τ δ)))
    (U := {δ | ‖δ‖ < 1}) ?_ ?_ (p := fun _ => True) (.all (.of_forall fun _ => trivial))
    (MassDom.majorant (wgti_integrable (n := 2) (by simp)) _) ?_
  · exact hδ.mono fun ht => (isOpen_lt continuous_norm continuous_const).mem_nhds ht
  · evt [hφ, hcont]
    intro x _
    exact ((density_continuous hφ.continuous hcont _ _).comp
      (continuous_const.add ((continuous_id.add continuous_const).smul
        continuous_const))).aestronglyMeasurable
  · intro δ' hδ' t _
    simp only [Label.rayAt_add, mul_assoc]
    apply (h.density_sym (h.out.path hμ hτ) hc hφ hf hδ' hv ho _).mono
    simp only [Finset.prod_mul_distrib]
    exact ((h.bonus y t rough hd he).mul_left _).mul_left _

/-- Propagate regularity along one path, compensating in ray time.
One input only needs fixed second-order decay (Cᵐ after shift). -/
theorem shift :
    Shift G m d c μ (P.scatter φ f) (wgt m v * ∏ i, a i) := by
  refine ⟨fun y δ hδ => Sym.pi fun ho =>
    Sym.sum _ (f := fun hv δ => ∫ t, density P φ f hv ho (P.out.rayAt (y + μ δ) t))
      fun hv _ => ?_⟩
  refine (h.integral_shift hμ hτ hc hφ hf hcont rough hd he hδ hv ho y).1.congr ?_
  exact .all (.of_forall fun _ => (integral_add_right_eq_self _ _).symm)

end

end Shape

theorem Shape.decay (h : Shape G P) (hc : G.Dom (1 : ℋ ℝ) c) (hφ : Ev (Affine φ v))
    (hd : 2 ≤ d) (hf : ∀ i, Decay G m d c (f i) (a i)) :
    Decay G m d c (P.scatter φ f) (wgt m v * ∏ i, a i) ∧ Ev (AbsInt P φ f) := by
  have hf' (i : Fin n) : Shift G m d c
      (fun δ => (P.leaf i).proj.mv (P.out.rayAt δ 0)) (f i) (a i) :=
    (hf i).shift hc ((h.out.path Path.identity Path.zero).mv (h.leaf i).proj)
  have hcont : Ev (∀ i, Continuous (f i)) := Ev.forall_finite.mpr fun i => (hf i).continuous
  let w : Fin n := ⟨0, lt_of_lt_of_le (by decide) h.many⟩
  refine ⟨(h.shift Path.identity Path.zero hc hφ hf' hcont w
    (fun _ _ => le_rfl) (fun _ => hd)).decay hc,
    Ev.forall_finite.mpr fun hv => Ev.forall_finite.mpr fun ho => Ev.forall_iff.mpr fun y => ?_⟩
  simpa only [id, add_zero] using
    (h.integral_shift Path.identity Path.zero hc hφ hf' hcont w
      (fun _ _ => le_rfl) (fun _ => hd) (δ := 0) (by evt []; simp) hv ho y).2

theorem Shape.xm (h : Shape ordinary P) (hφ : Ev (Affine φ v))
    (hf : ∀ i, (Xm m).O (f i) (a i)) :
    (Xm m).O (P.scatter φ f) (wgt m v * ∏ i, a i) ∧ Ev (AbsInt P φ f) :=
  (h.decay Dom.refl hφ (by omega) fun i => (hf i).decay).imp_left Decay.xm

theorem Lens.xm {T : ℋ Tx} {g : ℋ Signal} (h : Lens ordinary T)
    (hg : (Xm m).O g c) :
    (Xm m).O (T.send g) (c * wgt (4+m) T.d) :=
  (h.decay Dom.refl hg.decay).xm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
