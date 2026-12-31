module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Bounded -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Polynomial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

-- internal

/-!
# ODE with polynomial bounds

`poly_flow` is a convenient workhorse for evolution with polynomial
(= scale-moderate) data under ordinary bounded Jacobian and duration.
Along the reference solution ask one extra order on the field.

* `step`, `Path.extend`: construct flows on negligible perturbation
  of all inputs by `stable_gronwall`, including extending to moved times.
* `sym_flow_line`: symbol estimates, by our bounded-field theorem in
  a boosted gauge. Boost converts moderateness into unit bounds,
  without compromising propagator control (an ordinary bound).
  Work on test lines because external parameters needn't live in
  finite dimensions.
* `poly_flow`: conclude by finite differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Dominance

open scoped Accelerate FastAdditive

-- begin internal

noncomputable section
set_option autoImplicit false

namespace Polynomial
open Set
open Gauge Scale

variable {K L : Scale} {k : ℕ∞}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev pf (v : P → ℝ → E → E) (q : P × ℝ × E) := v q.1 q.2.1 q.2.2

structure Mild (K : Scale) (k : ℕ∞) (v : ℋ (P → ℝ → E → E))
    (p : ℋ P) (r : ℋ ℝ) (x : ℋ E) : Prop where
  modt : K.Modt x
  poly : K.PolyAt (k + 1) (pf v) (p, r, x)
  jac : ordinary.Dom (fderiv ℝ (v p r) x) 1

namespace Mild
variable {v : ℋ (P → ℝ → E → E)} {p q : ℋ P} {r r' : ℋ ℝ} {x y : ℋ E}

lemma joint (h : Mild K k v p r x) : Ev (Joint 1 (v p) r x) := by
  evt [h.poly.reg 1 le_add_self] with h
  apply joint_of_contDiffAt
  exact h.comp (f := fun z => (p, z)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma regular (h : Mild K k v p r x) : Ev (Regular (v p) r x) :=
  h.joint.mono fun h => regular_of_joint h le_rfl

lemma poly_jac (h : Mild K k v p r x) :
    K.PolyAt k (fun a => fderiv ℝ (v a.1 a.2.1) a.2.2) (p, r, x) := by
  let J := (0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (.id ℝ E))
  apply ((h.poly.fderiv le_rfl).clm_comp (.const (K.const_bd J).modt)).congr
  intro a ha
  evt [((h.poly.transfer ha).has le_add_self).1] with hd
  exact (hd.comp (f := fun z => (a.1, a.2.1, z)) a.2.2 (f' := J)
    ((hasFDerivAt_const ..).prodMk ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id ..)))).fderiv.symm

lemma move (h : Mild K k v p r x) (hk : 1 ≤ k)
    (hq : K.Negl (q - p)) (hr : K.Negl (r' - r)) (hy : K.Negl (y - x)) :
    Mild K k v q r' y ∧ K.Negl (v q r' y - v p r x) := by
  have he : K.Negl ((q, r', y) - (p, r, x)) := hq.prodMk (hr.prodMk hy)
  have hd := h.poly_jac.negl hk he
  refine ⟨⟨h.modt.transfer hy, h.poly.transfer he, ?_⟩, h.poly.negl le_add_self he⟩
  exact (hd.cv.dom.add h.jac).congr (.all (sub_add_cancel ..))

end Mild

variable [FiniteDimensional ℝ E]
  {v : ℋ (P → ℝ → E → E)} {p : ℋ P} {s t t' : ℋ ℝ}
  {x y : ℋ E} {z g : ℋ (ℝ → E)}

structure Path (K : Scale) (k : ℕ∞) (v : ℋ (P → ℝ → E → E))
    (p : ℋ P) (s t : ℋ ℝ) (x : ℋ E) : Prop where
  len : ordinary.Dom (t - s) 1
  flows : Ev (Flows (v p) s t x)
  mild (r : ℋ ℝ) (_ : Ev (r ∈ uIcc s t)) : Mild K k v p r (flow (v p) s r x)

lemma width {ε : ℋ ℝ} (hε : K.Negl ε) :
    ∃ δ : ℋ ℝ, K.Negl δ ∧ ¬ ordinary.Dom δ ε := by
  obtain ⟨L, hL, hε⟩ := K.exists_bigger_negl (fun _ : Unit => ε) (fun _ => hε)
  refine ⟨L.val⁻¹, .of_boost hL L.val_mag.lo.inv (by norm_num), ?_⟩
  dominance only [hε ()]

lemma step (hk : 1 ≤ k) (ht : ordinary.Dom (t - s) 1)
    (hz : Ev (∀ r ∈ uIcc s t, HasDerivWithinAt z (g r) (uIcc s t) r))
    (hc : Ev (ContinuousOn g (uIcc s t)))
    (hm : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Mild K k v p r (z r) ∧ K.Negl (v p r (z r) - g r))
    (hy : K.Negl (y - z s)) :
    Path K k v p s t y := by
  obtain ⟨a, ha, he⟩ := max_residual hz hc fun r hr => (hm r hr).1.regular
  let ε : ℋ ℝ := ‖y - z s‖ + ‖v p a (z a) - g a‖
  have hε : K.Negl ε := hy.norm.add (hm a ha).2.norm
  obtain ⟨δ, hδ, hδε⟩ := width hε
  have b := Mass.one ht
  have tr (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (w : ℋ E) (hw : K.Negl (w - z r)) :=
    ((hm r hr).1.move hk .refl .refl hw).1
  refine (stable_gronwall (x := y) (v := v p) hz
    (hc.mono (·.intervalIntegrable)) b.1 (by simpa only [abs_one] using b.exp) b hδε
    (by dominance +zeta only) (fun r hr => by dominance +zeta only [he r hr]) ?_).elim
    (fun hf hd => ⟨ht, hf, fun r hr => tr r hr _ (by dominance only [hd r hr, hε])⟩)
  intro r hr w hw
  have hy : K.Negl (w - z r) := hδ.mono_left hw
  refine ⟨(tr r hr w hy).regular, dom_segment' fun u hu => ?_⟩
  have h := tr r hr u (hy.mono_left (hu.mono fun h => norm_sub_le_of_mem_segment h))
  exact ⟨h.joint.mono (·.differentiableAt), h.jac.clm_apply .self_norm⟩

lemma short (hk : 1 ≤ k) (h : Mild K k v p s x) (ht : K.Negl (t - s)) :
    Path K k v p s t x := by
  let y : ℋ (ℝ → E) := fun r => x + (r - s) • v p s x
  have hm (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
      Mild K k v p r (y r) ∧ K.Negl (v p r (y r) - v p s x) := by
    have hr' : K.Negl (r - s) := ht.mono_left (hr.mono fun h => abs_sub_left_of_mem_uIcc h)
    refine h.move hk .refl hr' ?_
    simp only [y, add_sub_cancel_left]
    have hv : K.Modt (v p s x) := h.poly.val
    dominance only [hr', hv]
  refine step (z := y) (g := fun _ => v p s x) hk ht.cv.dom
    ?_ (.all continuousOn_const) hm ?_
  · evt []
    intro r _
    have d := (((hasDerivAt_id' r).sub_const s).smul_const (v p s x)).const_add x
    simpa only [one_smul] using d.hasDerivWithinAt
  · exact Negl.zero.congr (.all (by simp [y]))

lemma Path.extend (h : Path K k v p s t x) (hk : 1 ≤ k) (ht : K.Negl (t' - t)) :
    Path K k v p s t' x := by
  have h' := short hk (h.mild _ (.all right_mem_uIcc)) ht
  refine ⟨(h'.len.add h.len).congr (.all (sub_add_sub_cancel ..)), ?_, ?_⟩
  · evt [h.flows, h'.flows] with h h'
    exact h.trans h'
  intro r hr
  have hr' : Ev (r ∈ uIcc s t ∨ r ∈ uIcc t t') :=
    hr.mono fun hr => uIcc_subset_uIcc_union_uIcc hr
  rcases Ev.or_iff.mp hr' with hr | hr
  · exact h.mild _ hr
  · refine ((h'.mild r hr).move hk .refl .refl (Negl.zero.congr ?_)).1
    evt [h.flows, h'.flows, hr] with h h' hr
    rw [h.flow_trans (h'.mono hr), sub_self]

variable {J : Type} [Axes E J] [Fintype J]
omit [FiniteDimensional ℝ E]
omit [Fintype J] in
lemma Mild.sym_line {d : ℋ P} {ℓ : ℋ ℝ} (hd : K.Modt d)
    (h : Mild K k v (p + ℓ • d) t x) (hL : L.Bd 0 K.val) :
    L.g.Sym (k + 1) (fun q : ℝ × ℝ × E => v (p + q.1 • d) q.2.1 q.2.2)
      (ℓ, t, x) (fun _ => 1) 1 := by
  refine poly_sym hL (precomp_inc (f := fun q : ℝ × ℝ × E => (p + q.1 • d, q.2))
    (x := (ℓ, t, x)) (g := pf v) le_add_self h.poly ?_)
  have i := PolyAt.increment (K := K) (x := (ℓ, t, x)) (n := k + 1)
  refine ((i.fst.smul (.const hd)).prodMk i.snd).congr ?_
  intro y _
  evt []
  apply Prod.ext
  · simp [sub_smul]
  · rfl

include J in
lemma sym_flow_line {b d : ℋ (P × ℝ × E)} {ℓ : ℋ ℝ}
    (hd : K.Modt d) (hℓ : K.Modt ℓ)
    (h : Path K k v (b.1 + ℓ • d.1) s (b.2.1 + ℓ • d.2.1) (b.2.2 + ℓ • d.2.2))
    (hL : L.Bd 0 K.val) :
    L.g.Sym (k + 1)
      (fun a : ℝ => flow (v (b.1 + a • d.1)) s (b.2.1 + a • d.2.1) (b.2.2 + a • d.2.2))
      ℓ (fun _ => 1) 1 := by
  have hx : K.Modt (b.2.2 + ℓ • d.2.2) := by
    simpa using (h.mild _ (.all left_mem_uIcc)).modt
  have ho := unit_flow (v := fun a : ℝ => v (b.1 + a • d.1)) (p := ℓ)
    (k := k + 1) le_add_self h.flows h.len (boost hL hx)
    (fun r hr => (h.mild r hr).sym_line hd.fst hL) (fun r hr => (h.mild r hr).jac)
  have hi := PolyAt.id (n := k + 1) hℓ
  have ht := (poly_sym hL (hi.smul (.const hd.snd.fst))).drift
  have hy := (poly_sym hL (hi.smul (.const hd.snd.snd))).drift
  have hd := (poly_sym hL hi).drift.prodMk
    ((Drift.const s).prodMk
      (((Drift.const b.2.1).add ht).prodMk ((Drift.const b.2.2).add hy)))
  exact hd.fits_one.postSym ho

end Polynomial

end

-- end internal

public noncomputable section

set_option autoImplicit false

open Set
open Ode.Polynomial Scale -- internal

/-- Polynomial ODE estimates including existence near (in the negligible
monad of) a reference solution. Initial time fixed, varying external
parameters, final time and initial data. -/
theorem poly_flow {K : Scale} {k : ℕ∞}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℋ P} {s t : ℋ ℝ} {z : ℋ (ℝ → E)} {v : ℋ (P → ℝ → E → E)}
    (hk : 1 ≤ k) (ht : ordinary.Dom (t - s) 1)
    (hz : Ev (∀ r ∈ uIcc s t, HasDerivWithinAt z (v p r (z r)) (uIcc s t) r))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      K.Modt (z r) ∧
      K.PolyAt (k + 1) (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2) (p, r, z r) ∧
      ordinary.Dom (fderiv ℝ (v p r) (z r)) 1) :
    K.PolyAt k (fun q : P × ℝ × E => flow (v q.1) s q.2.1 q.2.2) (p, t, z s) ∧
      ∀ q : ℋ (P × ℝ × E), K.Negl (q - (p, t, z s)) → Ev (Flows (v q.1) s q.2.1 q.2.2) := /-impl-/ by
  have hm (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) : Mild K k v p r (z r) :=
    ⟨(h r hr).1, (h r hr).2.1, (h r hr).2.2⟩
  have hc : Ev (ContinuousOn (fun r => v p r (z r)) (uIcc s t)) := by
    suffices Ev (Sol (v p) z (uIcc s t)) from this.mono (·.continuousOn_velocity)
    apply Ev.forall_imp.mpr
    intro r hr
    exact Ev.and_iff.mpr ⟨(hm r hr).regular, Ev.forall_imp.mp hz r hr⟩
  have path (q : ℋ (P × ℝ × E)) (hq : K.Negl (q - (p, t, z s))) :
      Polynomial.Path K k v q.1 s q.2.1 q.2.2 :=
    (step hk ht hz hc (fun r hr => (hm r hr).move hk hq.fst .refl .refl) hq.snd.snd).extend
      hk hq.snd.fst
  refine ⟨poly_of_line ?_, fun q hq => (path q hq).flows⟩
  intro b hb d hd
  apply poly_of_boost
  intro ℓ hℓ L hL
  have hℓ : K.Negl ℓ := by simpa using hℓ
  have hstep : K.Negl (b + ℓ • d - b) := by
    simp only [add_sub_cancel_left]
    dominance only [hℓ, hd]
  have hq := path _ (hstep.trans hb)
  let := Axes.ofBasis (Module.finBasis ℝ E)
  exact sym_flow_line (b := b) hd hℓ.modt hq hL

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
