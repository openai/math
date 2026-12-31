module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Convenience API for power-weight symbols

Operations for `K.Sym d a` (value exponent `a`, plus `d` per derivative)
and `K.Wander d a` (like `Sym` but positive orders only).
Dot names on `Gauge.Sym`, `Gauge.Drift` so also work mixed with the full API. For composition work inside out:
`inner.kthen outer`, with inner `Wander d (-e)` for outer `Sym e a`. In
particular, if inner has cheap first derivative but `d` too small to allow
`-e`, try `kpay` (rebudget `d`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E F G H ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Axes E ι]
  {K : Scale} {a b d e : ℝ} {f : ℋ (E → F)} {x : ℋ E}

/-- Like `Sym`, with no value bound. -/
abbrev Scale.Wander (K : Scale) (d a : ℝ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.g.Drift ⊤ f x (fun _ => K.val ^ d) (K.val ^ a)

namespace Gauge

private theorem kr (h : a ≤ b) : K.g.Dom (K.val ^ a) (K.val ^ b) :=
  ((K.pow_mag a).bd.mono h).dom

theorem Sym.kmono (hf : K.Sym d a f x) (h : a ≤ b) : K.Sym d b f x :=
  hf.mono (kr h)

theorem Sym.kcost (hf : K.Sym d a f x) (h : d ≤ e) : K.Sym e a f x :=
  hf.cost fun _ => kr h

theorem Drift.kmono (hf : K.Wander d a f x) (h : a ≤ b) : K.Wander d b f x :=
  hf.mono (kr h)

theorem Drift.kcost (hf : K.Wander d a f x) (h : d ≤ e) : K.Wander e a f x :=
  hf.cost fun _ => kr h

private theorem kp : K.g.Dom (K.val ^ a * K.val ^ b) (K.val ^ (a + b)) :=
  ((K.pow_mag a).bd.mul (K.pow_mag b).bd).dom

theorem Sym.kval (hf : K.Sym d a f x) : K.Bd a (f x) :=
  .of_dom hf.val

theorem Drift.ksym (hf : K.Wander d a f x) (h : K.Bd a (f x)) : K.Sym d a f x :=
  hf.sym h.dom

theorem Sym.kconst {y : ℋ F} (h : K.Bd a y) : K.Sym d a (fun _ => y) x :=
  .const h.dom

theorem Sym.kfixed (y : F) : K.Sym d 0 (fun _ => y) x := by
  simp only [Scale.Sym, Real.rpow_zero]
  exact .fixed y

theorem Drift.kpd (hf : K.Wander d a f x) (i : ι) : K.Sym d (a + d) (StableAttractors.pd i f) x :=
  (hf.pd i le_top).mono kp

theorem Sym.kpd (hf : K.Sym d a f x) (i : ι) : K.Sym d (a + d) (StableAttractors.pd i f) x :=
  hf.drift.kpd i

section
variable {L : ℋ (F →L[ℝ] G)}

theorem Sym.kmap (hf : K.Sym d a f x) (h : K.Bd b L) :
    K.Sym d (b + a) (fun y => L (f y)) x :=
  (hf.map h.dom).mono kp

theorem Drift.kmap (hf : K.Wander d a f x) (h : K.Bd b L) :
    K.Wander d (b + a) (fun y => L (f y)) x :=
  (hf.map h.dom).mono kp

end

variable {g : ℋ (E → G)}

theorem Sym.kbilinear (hf : K.Sym d a f x) (hg : K.Sym d b g x)
    (B : F →L[ℝ] G →L[ℝ] H) :
    K.Sym d (a + b) (fun y => B (f y) (g y)) x :=
  (hf.bilinear hg B).mono kp

theorem Sym.keval {f : ℋ (E → G →L[ℝ] F)} (hf : K.Sym d a f x) (hg : K.Sym d b g x) :
    K.Sym d (a + b) (fun y => f y (g y)) x :=
  (hf.eval hg).mono kp

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
  {f f' : ℋ (E → A)}

theorem Sym.kmul (hf : K.Sym d a f x) (hg : K.Sym d b f' x) :
    K.Sym d (a + b) (fun y => f y * f' y) x :=
  (hf.mul hg).mono kp

variable [Module A G] [IsBoundedSMul A G] [IsScalarTower ℝ A G]

theorem Sym.ksmul (hf : K.Sym d a f x) (hg : K.Sym d b g x) :
    K.Sym d (a + b) (fun y => f y • g y) x :=
  (hf.smul hg).mono kp

theorem Drift.ksmul {z : ℋ A} (hg : K.Wander d b g x) (hz : K.Bd a z) :
    K.Wander d (a + b) (fun y => z • g y) x := by
  refine (((Sym.kconst hz).ksmul hg.center).drift.add (.const (z • g x))).congr ?_
  evt []; exact Filter.Eventually.of_forall (by simp [smul_sub])

end

theorem Drift.kid (x : ℋ E) : K.Wander d (-d) (fun y => y) x := by
  refine Drift.of_linear (ContinuousLinearMap.id ℝ E) fun i => ?_
  exact (K.const_bd (axis E i)).dom_of_lo
    (((K.pow_mag (-d)).mul (K.pow_mag d)).lo.mono (by simp))

section
variable [Axes F κ] {v : ℋ (F → G)}

theorem Drift.kfits (hf : K.Wander d (-e) f x) :
    K.g.Fits ⊤ f x (fun _ => K.val ^ d) (fun _ => K.val ^ e) :=
  hf.fits fun _ => Scale.Bd.zero_iff.mp
    (((K.pow_mag e).bd.mul (K.pow_mag (-e)).bd).mono (by simp))

variable [Fintype κ]

/-- Composition, inside out. -/
@[elab_without_expected_type]
theorem Drift.kthen (hf : K.Wander d (-e) f x)
    (hv : K.Sym e a v (f x)) :
    K.Sym d a (fun y => v (f y)) x :=
  hv.comp hf.kfits

@[elab_without_expected_type]
theorem Drift.kthenD (hf : K.Wander d (-e) f x)
    (hv : K.Wander e a v (f x)) :
    K.Wander d a (fun y => v (f y)) x :=
  hv.comp hf.kfits

end

private theorem weight (w : List ι) :
    K.Mag (a + d * w.length) (K.val ^ a * (w.map fun _ => K.val ^ d).prod) := by
  simpa using (K.pow_mag a).mul ((K.pow_mag d).pow w.length)

theorem Drift.kword (hf : K.Wander d a f x) (w : List ι) (hw : w ≠ []) :
    K.Bd (a + d * w.length) (StableAttractors.pds w f x) :=
  Scale.of_dom_bd (hf.bound w hw le_top) (weight w).bd

theorem Sym.kword (hf : K.Sym d a f x) (w : List ι) :
    K.Bd (a + d * w.length) (StableAttractors.pds w f x) :=
  Scale.of_dom_bd (hf.bound w le_top) (weight w).bd

theorem Drift.kmk (h : UCAt ⊤ f x)
    (hb : ∀ w : List ι, w ≠ [] → K.Bd (a + d * w.length) (StableAttractors.pds w f x)) :
    K.Wander d a f x :=
  ⟨h, fun w hw _ _ => (hb w hw).dom_of_lo (weight w).lo⟩

theorem Sym.kmk (h : UCAt ⊤ f x)
    (hb : ∀ w : List ι, K.Bd (a + d * w.length) (StableAttractors.pds w f x)) :
    K.Sym d a f x :=
  ⟨h, fun w _ _ => (hb w).dom_of_lo (weight w).lo⟩

theorem Drift.kof_pd (h : UCAt ⊤ f x)
    (hd : ∀ i : ι, K.Sym d (a + d) (StableAttractors.pd i f) x) :
    K.Wander d a f x := /-impl-/
  .of_pd_top h fun i =>
    (hd i).mono ((K.pow_mag _).bd.dom_of_lo ((K.pow_mag a).mul (K.pow_mag d)).lo)

theorem Drift.kpay (hf : K.Wander d a f x) (h : d ≤ e) (hp : a + d ≤ b + e) :
    K.Wander e b f x :=
  .kof_pd hf.uc fun i => ((hf.kpd i).kcost h).kmono hp

theorem Sym.kpds (hf : K.Sym d a f x) (w : List ι) :
    K.Sym d (a + d * w.length) (StableAttractors.pds w f) x :=
  (hf.pds w le_top).mono (weight w).bd.dom

theorem Sym.kmul₀ {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {f f' : ℋ (E → A)}
    (hf : K.Sym d 0 f x) (hg : K.Sym d b f' x) :
    K.Sym d b (fun y => f y * f' y) x :=
  (hf.kmul hg).kmono (zero_add b).le

theorem Sym.ksmul₀ {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [Module A G] [IsBoundedSMul A G] [IsScalarTower ℝ A G]
    {f : ℋ (E → A)} (hf : K.Sym d 0 f x) (hg : K.Sym d b g x) :
    K.Sym d b (fun y => f y • g y) x :=
  (hf.ksmul hg).kmono (zero_add b).le

theorem Drift.kcis {f : ℋ (E → ℝ)} (hf : K.Wander d 0 f x) :
    K.Sym d 0 (fun y => Complex.exp (Complex.I * f y)) x := by
  simp only [Scale.Wander, Scale.Sym, Real.rpow_zero] at *
  simp only [mul_comm Complex.I]
  exact hf.phase

end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
