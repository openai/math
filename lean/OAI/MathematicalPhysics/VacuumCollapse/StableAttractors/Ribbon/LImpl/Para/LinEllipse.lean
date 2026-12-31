module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para.LinRay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinElementary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Scalar propagation and replay

Asymptotic estimates for `Ray`.

* `Ellipse`: algebraic control on P,Q,Z, diffraction parameters.
* Estimate all derivatives of the phase in symbols (including parameters).
* `Scene`: subpower-length time interval/access relation and scales.
* `Back`: quadratic generators slow with bounded propagator there.
* Packet estimate: Gaussian decay absorbs derivative losses from being
  far from the center; we have useful control even through focal times.
* `Seed`: localized full jet profile at start, on required neighborhood.
* `evolve_sym`, `initial`, `equation`: mapping properties for scalar solver.
* `waist_profile`: dispersive estimate on tighter data, for force bounds.
* `Back.restart`: replay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section
open scoped Dominance Est EvRW

section

open scoped Matrix Matrix.Norms.Operator
open Complex (I)

def rows : CM ≃L[ℝ] (Fin 2 → Vec) :=
  (Matrix.ofLinearEquiv ℝ).symm.toContinuousLinearEquiv

variable {G : Gauge} {m n : ℋ ℝ}

theorem of_entries {A : ℋ CM} (h : ∀ i j, G.Dom (A i j) m) : G.Dom A m :=
  .clm (y := rows A) (.tuple fun i ↦ .tuple fun j ↦ h i j) rows.symm.toContinuousLinearMap

theorem entry {A : ℋ CM} (h : G.Dom A m) (i j : Fin 2) : G.Dom (A i j) m :=
  ((h.clm rows.toContinuousLinearMap).coord i).coord j

@[local est] theorem dom_det {A : ℋ CM} (h : G.Dom A m) : G.Dom A.det (m^2) := by
  simp only [Matrix.det_fin_two]
  est_core [entry h]
  dominance only

theorem adjugate (A : CM) : A.adjugate = A.trace • (1 : CM) - A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

@[local est] theorem dom_adj {A : ℋ CM} (h : G.Dom A m) : G.Dom A.adjugate m := by
  have t : G.Dom A.trace m := h.clm GoodRay.traceL
  simp only [adjugate]; dominance only [t, h]

@[local est] theorem dom_mv {A : ℋ CM} {v : ℋ Vec}
    (h : G.Dom A m) (k : G.Dom v n) : G.Dom (A *ᵥ v) (m*n) :=
  (h.clm mulVL).clm_apply k

@[local est] theorem dom_re {z : ℋ ℂ} (h : G.Dom z m) : G.Dom z.re m := h.clm Complex.reCLM
@[local est] theorem dom_im {z : ℋ ℂ} (h : G.Dom z m) : G.Dom z.im m := h.clm Complex.imCLM

theorem of_cm {A : ℋ (Mat 2)} (h : G.Dom (cm A) m) : G.Dom A m :=
  .tuple fun i ↦ .tuple fun j ↦ dom_re (entry h i j)

theorem of_cv {a : ℋ (X 2)} (h : G.Dom (cv a) m) : G.Dom a m :=
  .tuple fun i ↦ dom_re (h.coord i)

private theorem star_bd {v : ℋ Vec} (h : G.Dom v m) : G.Dom (star v) m :=
  h.mono_left (Ev.all (norm_star _).le)

theorem dom_inv {p q : ℋ CM} (hf : Ev (PosFrame p q)) (hq : G.Dom q 1) : G.Dom p⁻¹ 1 := by
  have hv (x : ℋ Vec) (hx : G.Dom x 1) : G.Dom (p⁻¹ *ᵥ x) 1 := by
    let v : ℋ Vec := p⁻¹ *ᵥ x
    have he : Ev (‖v‖^2 ≤ (star x ⬝ᵥ (q *ᵥ v)).im) := by
      evt [hf]
      simpa only [← hf.pos v, v, hf.solve] using norm_sq_le v
    have ht : G.Dom (star x ⬝ᵥ (q *ᵥ v)).im ‖v‖ := by
      est_core [star_bd hx]
      dominance only
    change G.Dom v 1
    dominance only [he, ht]
  apply of_entries; intro i j
  simpa using (hv (Pi.single j 1) (by dominance only)).coord i

attribute [local est 2000] Gauge.Dom.clm

/-- Positive frame built from a controlled transfer, |h| at least unit. -/
structure Ellipse (G : Gauge) (h : ℋ ℝ) (S : ℋ Transfer) : Prop where
  hlo : G.Dom (1 : ℋ ℝ) h
  bound : G.Dom S 1
  frame : Ev (PosFrame (P h S) (Q h S))

namespace Ellipse
variable {h : ℋ ℝ} {S : ℋ Transfer} (e : Ellipse G h S)
include e

theorem a : G.Dom (cm (blockA S)) 1 := (e.bound.clm blockA).clm cm

set_option backward.isDefEq.respectTransparency.types false in
theorem p : G.Dom (P h S) h := by
  unfold P
  est_core [e.bound]
  dominance only [e.hlo]

set_option backward.isDefEq.respectTransparency.types false in
theorem q : G.Dom (Q h S) 1 := by
  unfold Q
  est_core [e.bound]
  dominance only [e.hlo]

theorem inv : G.Dom (P h S)⁻¹ 1 := dom_inv e.frame e.q

theorem z : G.Dom (Z h S) 1 := by
  unfold Z; dominance only [e.inv, e.q]

theorem det : G.Dom (P h S).det (h^2) := dom_det e.p

theorem nz : Ev ((P h S).det ≠ 0) :=
  e.frame.mono fun k ↦ k.det_unit.ne_zero

theorem inv_det : G.Dom (P h S).det⁻¹ 1 := by
  simpa using dom_det e.inv

theorem unit : G.Dom (1 : ℋ ℝ) ‖(P h S).det‖ := by
  dominance only [e.nz, e.inv_det]

theorem p_det : G.Dom (P h S) ‖(P h S).det‖ := by
  have he : Ev (P h S = (P h S).det • (P h S)⁻¹.adjugate) := by
    evt [e.frame] with g
    conv_lhs => rw [← Matrix.nonsing_inv_nonsing_inv _ g.det_unit, Matrix.inv_def]
    simp
  dominance only [he, dom_adj e.inv]

/-- Real ray separation lies within the packet ellipse. -/
theorem focal : G.Dom ((P h S)⁻¹ * (h • cm (blockB S))) 1 := by
  have he : Ev (I • ((P h S)⁻¹ * (h • cm (blockB S))) =
      (1 : CM) - (P h S)⁻¹ * cm (blockA S)) := by
    evt [e.frame] with g
    rw [eq_sub_iff_add_eq', ← Matrix.mul_smul, ← mul_add]
    exact Matrix.nonsing_inv_mul _ g.det_unit
  dominance only [he, e.inv, e.a]

theorem dispersion : G.Dom (1 + h * ‖blockB S‖ + h^2 * |(blockB S).det|) ‖(P h S).det‖ := by
  let F : ℋ CM := (P h S)⁻¹ * (h • cm (blockB S))
  have f : G.Dom F 1 := e.focal
  have fac : Ev (cm (h • blockB S) = P h S * F) := by
    evt [e.frame] with g
    dsimp only [F]
    rw [map_smul cm, ← mul_assoc, Matrix.mul_nonsing_inv _ g.det_unit, one_mul]
  have b : G.Dom (h • blockB S) ‖(P h S).det‖ := of_cm (by dominance only [fac, f, e.p_det])
  have det : Ev (((h^2 * (blockB S).det : ℝ) : ℂ) = (P h S).det * F.det) := by
    evt [fac]
    rw [← Mat.det_smul, ← Matrix.det_mul, ← fac]
    exact Complex.ofRealHom.map_det _
  dominance only [e.unit, b, det, dom_det f]

omit e in
theorem push_fst (h : ℝ) (S : Transfer) (a b : X 2) :
    cv (push h S a b).1 =
      cm (blockA S) *ᵥ cv a + (h • cm (blockB S)) *ᵥ cv b := by
  rw [Matrix.smul_mulVec, ← cv_mv, ← cv_mv, ← map_smul cv, ← map_add cv]
  let l := (ContinuousLinearMap.fst ℝ _ _).comp S
  let aMap := l.comp (.inl ℝ _ _)
  let bMap := l.comp (.inr ℝ _ _)
  congr 1
  change l (a, h • b) = (Mat.ofCLM aMap).mv a + h • (Mat.ofCLM bMap).mv b
  rw [Mat.mv_ofCLM, Mat.mv_ofCLM]
  change l _ = l (a, 0) + h • l (0, b)
  rw [← map_smul, ← map_add]
  simp

variable {a b : ℋ (X 2)}

theorem center (ha : G.Dom a m) (hb : G.Dom b m) : G.Dom ((P h S)⁻¹ *ᵥ cv (push h S a b).1) m := by
  simp only [push_fst, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  est_core [e.inv, e.a, e.focal]
  dominance only

theorem push_size (ha : G.Dom a (m * h)) (hb : G.Dom b m) :
    G.Dom (push h S a b).1 (m*h) ∧ G.Dom (push h S a b).2 m := by
  have ht : G.Dom (S (a, h • b)) (m*h) := by
    est_core [e.bound]
    dominance only
  constructor
  · exact ht.fst
  · dsimp only [push]
    dominance only [ht]

omit e in
theorem exists_max (G : Gauge) {ι : Type} [Finite ι] [Nonempty ι] (f : ι → ℋ ℝ) :
    ∃ i, ∀ j, G.Dom (f j) (f i) := by
  let : Preorder ι := {
    le a b := G.Dom (f a) (f b)
    le_refl _ := .refl
    le_trans _ _ _ := Gauge.Dom.trans }
  obtain ⟨i, _, hi⟩ := Set.finite_univ.exists_maximal (Set.univ_nonempty (α := ι))
  exact ⟨i, fun j ↦ (Gauge.Dom.total _ _).elim id (hi (Set.mem_univ j))⟩

omit e in
private theorem proj_dot (π : ℂ →L[ℝ] ℝ) (A : CM) (i : Fin 2) (x : X 2) :
    (fun j ↦ π (A i j)) ⬝ᵥ x = π ((A *ᵥ cv x) i) := by
  simp only [Matrix.mulVec, dotProduct, cv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm _ (x j), ← smul_eq_mul, ← map_smul]
  congr 1
  simp [mul_comm]

theorem thin :
    ∃ n : ℋ (X 2), G.Dom (1 : ℋ ℝ) (‖(P h S).det‖ * ‖n‖^2) ∧ G.Dom n 1 ∧
      ∀ x : ℋ (X 2), G.Dom (n ⬝ᵥ x) ‖(P h S)⁻¹ *ᵥ cv x‖ := by
  let A : ℋ CM := (P h S)⁻¹
  let π : Bool → ℂ →L[ℝ] ℝ := fun b ↦ cond b Complex.imCLM Complex.reCLM
  let f : Bool × Fin 2 → ℋ (X 2) := fun p ↦ (fun j ↦ π p.1 (A p.2 j))
  obtain ⟨⟨b, i⟩, hi⟩ := exists_max G (fun p ↦ ‖f p‖)
  let n : ℋ (X 2) := f (b, i)
  have hi' (p) : G.Dom (f p) ‖n‖ := .of_norm (hi p)
  have ha : G.Dom A ‖n‖ := by
    apply of_entries; intro j k
    have he : Ev ((f (false, j) k : ℂ) + (f (true, j) k : ℂ) * I = A j k) :=
      Ev.all (Complex.re_add_im (A j k))
    dominance only [he, (hi' (false, j)).coord k, (hi' (true, j)).coord k]
  refine ⟨n, ?_, ?_, ?_⟩
  · have hd : Ev (A.det * (P h S).det = 1) :=
      e.frame.mono fun g ↦ Matrix.det_nonsing_inv_mul_det _ g.det_unit
    dominance only [hd, dom_det ha]
  · exact .tuple fun j ↦ (entry e.inv i j).clm (π b)
  · intro x
    dsimp only [n, f]; simp only [proj_dot]
    have g := Gauge.Dom.self_norm (G := G) (x := A *ᵥ cv x)
    exact (g.coord i).clm (π b)

end Ellipse

/-- Elliptical coordinate of the displacement. -/
def disp (h : ℝ) (S : Transfer) (a b Y : X 2) : Vec :=
  (P h S)⁻¹ *ᵥ (cv Y - cv (push h S a b).1)

theorem gauss_dom (G : Gauge) (v : ℋ Vec) (n : ℕ) :
    G.Dom (Real.exp (-(sq v / 2))) (1 / (1 + ‖v‖)^n) := by
  have hv : Ev (‖v‖^2 ≤ sq v) := Ev.all (norm_sq_le v)
  have he : Ev ((1 + sq v / 2)^n / n.factorial ≤ Real.exp 1 * Real.exp (sq v / 2)) := by
    evt [hv]
    rw [← Real.exp_add]
    apply Real.pow_div_factorial_le_exp
    nlinarith [sq_nonneg ‖v‖]
  simp only [Real.exp_neg]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  dominance

namespace Ellipse
variable {h : ℋ ℝ} {S : ℋ Transfer} (e : Ellipse G h S) {a b Y : ℋ (X 2)}
include e

theorem exp (n : ℕ) : G.Dom (Complex.exp (I * phase h S a b Y)) (1 / (1 + ‖disp h S a b Y‖)^n) :=
  .of_norm ((gauss_dom ..).congr (e.frame.mono fun g ↦ (phase_gaussian g ..).symm))

theorem near {x : ℋ Vec} (hx : G.Dom ((P h S)⁻¹ *ᵥ x) m) : G.Dom x (h*m) :=
  (dom_mv e.p hx).congr (e.frame.mono fun g ↦ g.solve _)

theorem core (ha : G.Dom a (m*h)) (hb : G.Dom b m) (hx : G.Dom (disp h S a b Y) m) :
    G.Dom Y (m*h) ∧ G.Dom (mom h S a b Y) m := by
  obtain ⟨hc, hd⟩ := e.push_size ha hb
  constructor
  · apply of_cv
    unfold disp at hx
    have hy : G.Dom (cv Y - cv (push h S a b).1) (m*h) :=
      (e.near hx).trans (by dominance only)
    simpa only [sub_add_cancel] using hy.add (hc.clm cv)
  · simp only [mom, Z, ← Matrix.mulVec_mulVec]
    change G.Dom (cv (push h S a b).2 + Q h S *ᵥ disp h S a b Y) m
    est_core [e.q]
    dominance only

theorem tight (a b Y : ℋ (X 2)) :
    G.Dom ((P h S)⁻¹ *ᵥ cv Y) ((1+‖a‖)*(1+‖b‖)*(1+‖disp h S a b Y‖)) := by
  have c := e.center (a := a) (b := b) (m := ‖a‖+‖b‖)
    (by dominance only) (by dominance only)
  simp only [disp, Matrix.mulVec_sub]
  dominance only [c]

end Ellipse

section
variable {h u r t : ℋ ℝ} {q : ℋ Quad} (g : Ev (GoodRay q h u r t))
include g

theorem amp_size (G : Gauge) : G.Dom (‖amp q h u r t‖^2) (1 / ‖(P h (q.S u r t)).det‖) := by
  have hh : Ev ((amp q h u r t)^2 * (P h (q.S u r t)).det = 1) := g.mono fun h ↦ h.amp_det
  dominance

theorem amp_unit (e : Ellipse G h (q.S u r t)) : G.Dom (amp q h u r t) 1 := by
  dominance only [amp_size g G, e.unit]

end

/-! ## Symbol estimates for the quadratic phase -/

variable {K : Scale} {ι : Type} {A : Box K ι} {δ : ℋ ℝ}

open Box
open Filter Topology

attribute [local est 2000] Still.clm

section
variable {p : ℋ (A.E → CM)} {v : ℋ (A.E → Vec)}

@[est] theorem still_mv (hp : A.Still δ p m) (hv : A.Still δ v n) :
    A.Still δ (fun z ↦ p z *ᵥ v z) (m*n) :=
  hp.bilinear hv mulVL

@[est] theorem still_trace (hp : A.Still δ p m) :
    A.Still δ (fun z ↦ (p z).trace) m :=
  hp.clm GoodRay.traceL

theorem still_entry (hp : A.Still δ p m) (i j : Fin 2) : A.Still δ (fun z ↦ p z i j) m :=
  ((hp.clm rows.toContinuousLinearMap).apply i).apply j

theorem still_det (hp : A.Still δ p m) : A.Still δ (fun z ↦ (p z).det) (m^2) := by
  simp only [Matrix.det_fin_two]
  est_core [still_entry hp]
  dominance only

theorem still_adj (hp : A.Still δ p m) : A.Still δ (fun z ↦ (p z).adjugate) m := by
  simp only [adjugate]
  est_core
  dominance only

end

set_option backward.isDefEq.respectTransparency.types false in
theorem Ellipse.still_z {h : ℋ ℝ} {S : ℋ (A.E → Transfer)}
    (e : Ellipse K.g h (S A.x)) (ht : A.Still δ S 1)
    (hv : K.g.Dom (δ*h^3) 1) :
    A.Still (δ*h^3) (fun z ↦ Z h (S z)) 1 := by
  have hlo := e.hlo
  have p : A.Still δ (fun z ↦ P h (S z)) h := by
    unfold P; est_core; dominance only [hlo]
  have q : A.Still δ (fun z ↦ Q h (S z)) 1 := by
    unfold Q; est_core; dominance only [hlo]
  let D : ℋ ℝ := ‖(P h (S A.x)).det‖
  have hd : K.g.Dom (1 : ℋ ℝ) D := e.unit
  have d : A.Still (δ*h^2) (fun z ↦ (P h (S z)).det) D :=
    .create (still_det p).drift (by dominance only [hd]) .self_norm
      (by dominance only [hlo, hv])
  have pi : A.Still (δ*h^2) (fun z ↦ (P h (S z))⁻¹) (D⁻¹*h) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (d.inv .refl e.nz).smul ((still_adj p).relax (by dominance only [hlo]))
  have w := (q.relax (η := δ*h^2) (by dominance only [hlo])).mul pi
  exact .create w.drift (by dominance only [hd]) e.z hv

/-- Drift gain: displacement not too large in the ellipse implies slow phase.
Y may vary on unit scale (and its linear phase coefficient is momentum);
a,b and transfer vary slowly enough to absorb even crude bounds. -/
theorem Ellipse.phase_d {h : ℋ ℝ} {S : ℋ (A.E → Transfer)}
    (e : Ellipse K.g h (S A.x)) (ht : A.Still δ S 1)
    (hv : K.g.Dom (δ*h^5) 1)
    (hf : Ev (∀ᶠ z in 𝓝 A.x, PosFrame (P h (S z)) (Q h (S z))))
    {a b Y : ℋ (A.E → X 2)}
    (da : A.D a (h⁻¹^2)) (db : A.D b (h⁻¹^2)) (dY : A.D Y 1)
    (hm : K.g.Dom (1 : ℋ ℝ) m) (ha : K.g.Dom (a A.x) (m*h)) (hb : K.g.Dom (b A.x) m)
    (hx : K.g.Dom (disp h (S A.x) (a A.x) (b A.x) (Y A.x)) m) :
    A.D (fun z ↦ I * phase h (S z) (a z) (b z) (Y z)) (m^2) := by
  obtain ⟨hy, hp⟩ := e.core ha hb hx
  have hl := e.hlo
  let d : ℋ ℝ := h⁻¹^2
  have zd : A.Still d (fun z ↦ Z h (S z)) 1 :=
    (e.still_z ht (by dominance only [hv, hl])).relax (by dominance +zeta only [hv, hl])
  have hd : K.g.Dom d 1 := by dominance +zeta only [hl]
  have ad : A.Still d a (m*h) := .create da (by dominance +zeta only [hm, hl]) ha hd
  have bd : A.Still d b m := .create db (by dominance +zeta only [hm]) hb hd
  have td : A.Still d S 1 := ht.relax (by dominance +zeta only [hv, hl])
  have cd : A.Still d (fun z ↦ push h (S z) (a z) (b z)) (m*h) := by
    unfold push
    est_core
    dominance only [hl]
  have yd : A.Still d (fun _ ↦ cv (Y A.x)) (m*h) := Still.clm (.const hy) cv
  have md : A.Still d (fun z ↦ mom h (S z) (a z) (b z) (Y A.x)) (m*h) := by
    unfold mom
    est_core
    dominance only
  have ph : A.Still d (fun z ↦ I * phase h (S z) (a z) (b z) (Y A.x)) ((m*h)^2) := by
    dsimp only [phase]
    est_core
    dominance only [hl]
  have mt : A.Still 1 (fun z ↦ mom h (S z) (a z) (b z) (Y A.x)) m :=
    .create md.drift (by dominance +zeta only [hl]) hp .refl
  let y : ℋ (A.E → X 2) := fun z ↦ Y z - Y A.x
  have dy : A.Still 1 y 1 := .of_S dY.center
  have rem : A.Still 1 (fun z ↦ I *
      (mom h (S z) (a z) (b z) (Y A.x) ⬝ᵥ cv (y z) +
        cv (y z) ⬝ᵥ (Z h (S z) *ᵥ cv (y z)) / 2)) m := by
    est_core [zd.relax hd]
    dominance only [hm]
  refine ((ph.drift.mono (by dominance +zeta only [hl])).add
    (rem.drift.mono (by dominance only [hm]))).congr ?_
  evt [hf]
  filter_upwards [hf] with z hz
  have k := phase_taylor hz (a z) (b z) (Y A.x) (y z)
  rw [show Y A.x + y z = Y z by simp [y]] at k
  rw [k]
  ring

/-! ## Propagation over a time interval with slowly varying generators -/

/-- A length-controlled interval (given by an external predicate on time), together
with scales used to estimate the paraxial solver. -/
structure Scene (K : Scale) (B : ℋ ℝ) where
  /-- Core width has positive power; also moderate. -/
  wide : ¬ K.g.Dom B 1
  pos : Ev (0 < B)
  moderate : K.Modt B
  /-- Generator bound, gain on positive derivatives, and cost for time derivatives. -/
  g : ℋ ℝ
  δ : ℋ ℝ
  R : ℋ ℝ
  gmod : K.Modt g
  glo : K.g.Dom (1 : ℋ ℝ) g
  gain : K.g.Dom (δ*g*B^10) 1
  rate : K.g.Dom g (δ*R)
  ok : (ℋ ℝ) → Prop
  seg {r t v : ℋ ℝ} : ok r → ok t → Ev (v ∈ Set.uIcc r t) → ok v
  length {r t : ℋ ℝ} : ok r → ok t → K.g.Dom (t-r) 1

variable {B h : ℋ ℝ} {C : Box K ι} {φ : ℋ (C.E → A.E)}
  {r t : ℋ (A.E → ℝ)}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Scene
variable (W : Scene K B)

theorem small : K.g.Dom W.δ 1 := by
  dominance only [W.wide, W.gain, W.glo]

theorem rlo : K.g.Dom (1 : ℋ ℝ) W.R := by
  dominance only [W.glo, W.small, W.rate]

theorem soft : K.g.Dom W.R⁻¹ 1 := by dominance only [W.rlo]

theorem fresh_d {κ : Type} [Axes F κ] [Fintype κ] (A : Box K ι) (y : ℋ F) :
    (A.more y (fun _ ↦ W.R)).D (fun z ↦ z.2) W.R⁻¹ :=
  A.fresh_d (by intro; dominance only [W.rlo])

abbrev timeBox (A : Box K ι) (y : ℋ ℝ) :=
  A.more y (fun _ ↦ W.R)

structure Time (A : Box K ι) (t : ℋ (A.E → ℝ)) : Prop where
  ok : W.ok (t A.x)
  d : A.D t W.R⁻¹

theorem fixed (A : Box K ι) {y : ℋ ℝ} (hy : W.ok y) : W.Time A (fun _ ↦ y) := ⟨hy, .const y⟩

theorem fresh (A : Box K ι) {y : ℋ ℝ} (hy : W.ok y) : W.Time (W.timeBox A y) (fun z ↦ z.2) :=
  ⟨hy, W.fresh_d A y⟩

structure At (A : Box K ι) (f : ℋ (A.E → F)) : Prop where
  val : K.g.Dom (f A.x) W.g
  drift : A.D f W.δ

def Gen (A : Box K ι) (f : ℋ (A.E → ℝ → F)) : Prop :=
  ∀ y : ℋ ℝ, W.ok y → W.At (W.timeBox A y) (fun z ↦ f z.1 z.2)

variable {W}

theorem Time.pull (p : W.Time A t) (k : Map C A φ) : W.Time C (fun z ↦ t (φ z)) := by
  refine ⟨W.seg p.ok p.ok ?_, k.pullD p.d⟩
  evt [k.pt] with he
  rw [he]
  exact Set.left_mem_uIcc

theorem Time.fits (p : W.Time A t) : A.Fits t (fun _ ↦ W.R) :=
  p.d.fits (by intro; dominance only)

section
variable {f : ℋ (A.E → F)}
theorem At.pull (p : W.At A f) (k : Map C A φ) : W.At C (fun z ↦ f (φ z)) := by
  refine ⟨?_, k.pullD p.drift⟩
  evrw [k.pt]
  exact p.val

theorem At.still (p : W.At A f) : A.Still W.δ f W.g :=
  .create p.drift (by dominance only [W.glo]) p.val W.small
end

section
variable {f : ℋ (A.E → ℝ → F)}

theorem Gen.pull (p : W.Gen A f) (k : Map C A φ) : W.Gen C (fun z ↦ f (φ z)) :=
  fun y hy ↦ (p y hy).pull (k.more y _)

theorem Gen.use (p : W.Gen A f) (ht : W.Time A t) : W.At A (fun z ↦ f z (t z)) :=
  (p _ ht.ok).pull (A.refl.pair (Ev.all rfl) ht.fits)
end

open Set

theorem Gen.prop [CompleteSpace F] {f : ℋ (A.E → ℝ → F →L[ℝ] F)} (p : W.Gen A f)
    (hr : W.Time A r) (ht : W.Time A t)
    (w : ℋ (ℝ → ℝ)) (hw : Ev (∀ y, w y ≠ 0))
    (hp : ∀ y : ℋ ℝ, Ev (y ∈ uIcc (r A.x) (t A.x)) →
      ∀ s : ℋ ℝ, Ev (s ∈ uIcc (r A.x) y) →
      K.g.Dom (Ode.prop (f A.x) s y) (w y / w s)) :
    A.Still W.δ (fun z ↦ Ode.prop (f z) (r z) (t z)) (w (t A.x) / w (r A.x)) := by
  refine .create (s := W.δ * (w (t A.x) / w (r A.x))) ?_ .refl
    (hp _ (Ev.all right_mem_uIcc) _ (Ev.all left_mem_uIcc)) W.small
  refine (A.refl.pair (Ev.all rfl) (hr.fits.prodMk ht.fits)).pullD
    (f := fun z ↦ Ode.prop (f z.1) z.2.1 z.2.2) ?_
  refine Ode.drift_prop (τ := fun _ ↦ W.R) (Ode.Mass.one (W.length hr.ok ht.ok))
    (hw.mono fun h y _ ↦ h y) hp W.small fun y hy ↦ ?_
  have q := p y (W.seg hr.ok ht.ok hy)
  exact ⟨q.still.sym.mono W.rate,
    ((A.insert y _).pullD q.drift).mono (by dominance only)⟩

end Scene

/-- Ray background on a time segment (label can vary with the testing parameter). -/
structure Back (W : Scene K B) (A : Box K ι) (q : ℋ (A.E → Quad)) (u : ℋ (A.E → ℝ))
    (h : ℋ ℝ) : Prop where
  hlo : K.g.Dom (1 : ℋ ℝ) h
  hhi : K.g.Dom h B
  L : W.Gen A (fun z y ↦ (q z).L (u z, y))
  M : W.Gen A (fun z y ↦ (q z).M (u z, y))
  ham : W.Gen A (fun z y ↦ (q z).ham (u z, y))
  symm (y : ℋ ℝ) (hy : W.ok y) :
    (W.timeBox A y).Near (fun z ↦ (blocks (q z.1) h (u z.1) z.2).Symm)
  prop (y v : ℋ ℝ) (hy : W.ok y) (hv : W.ok v) :
    K.g.Dom ((q A.x).S (u A.x) y v) 1

namespace Back
variable {W : Scene K B} {q : ℋ (A.E → Quad)} {u : ℋ (A.E → ℝ)}
  (p : Back W A q u h)
include p

theorem pull (k : Map C A φ) :
    Back W C (fun z ↦ q (φ z)) (fun z ↦ u (φ z)) h where
  hlo := p.hlo
  hhi := p.hhi
  L := p.L.pull k
  M := p.M.pull k
  ham := p.ham.pull k
  symm y hy := ((k.more y _).pullNear (p.symm y hy) : _)
  prop y v hy hv := by
    evrw [k.pt]
    exact p.prop y v hy hv

theorem hok : Ev (h ≠ 0) := by dominance only [p.hlo]

theorem compare : K.g.Dom W.R⁻¹ (h⁻¹^2) := by
  dominance only [W.rate, W.glo, W.gain, p.hlo, p.hhi]

section
variable (hr : W.Time A r) (ht : W.Time A t)
include hr ht

theorem good : A.Near (fun z ↦ GoodRay (q z) h (u z) (r z) (t z)) := by
  let P : ℋ (A.E → ℝ → Prop) := fun z ↦ RegularPoint (q z) h (u z)
  refine Near.imp (A.near_interval (fun _ ↦ W.R) (p := fun z y ↦ ∀ᶠ v in 𝓝 y, P z v)
    hr.d.uc.continuous ht.d.uc.continuous (fun y hy ↦ ?_)) ?_
  · have h := W.seg hr.ok ht.ok hy
    refine A.near_more (p := fun z ↦ P z.1 z.2) _ _ ?_
    have hL := A.near_slice 0 (fun _ ↦ W.R) (p.L y h).drift.uc
    have hM := A.near_slice 0 (fun _ ↦ W.R) (p.M y h).drift.uc
    have hH := A.near_slice 0 (fun _ ↦ W.R) (p.ham y h).drift.uc
    exact (p.symm y h).and (hL.and (hM.and hH))
  · evt [p.hok] with hok
    exact fun z hz ↦ ⟨hok, hz⟩

theorem ellipse : Ellipse K.g h ((q A.x).S (u A.x) (r A.x) (t A.x)) :=
  ⟨p.hlo, p.prop _ _ hr.ok ht.ok, (p.good hr ht).pt.mono fun g ↦ g.frame⟩

theorem transfer : A.Still W.δ (fun z ↦ (q z).S (u z) (r z) (t z)) 1 := by
  refine (p.ham.prop hr ht (fun _ ↦ 1) (Ev.all (fun _ ↦ one_ne_zero))
    (fun y hy s hs ↦ ?_)).mono (by dominance only)
  have hoy := W.seg hr.ok ht.ok hy
  exact (p.prop s y (W.seg hr.ok hoy hs) hoy).trans (by dominance only)

omit hr ht in
private theorem gain : K.g.Dom (W.δ*h^5) 1 := by
  dominance only [W.gain, W.glo, p.hlo, p.hhi]

set_option backward.isDefEq.respectTransparency.types false in
theorem rate : A.Still (W.δ*h^3) (fun z ↦ logRate (q z) h (u z) (r z) (t z)) (W.g*h) := by
  have hl := p.hlo
  have hz := (p.ellipse hr ht).still_z (p.transfer hr ht)
    (by dominance only [p.gain, hl])
  have hd : K.g.Dom W.δ (W.δ*h^3) := by dominance only [hl]
  unfold logRate
  est_core [(p.L.use ht).still.relax hd, (p.M.use ht).still.relax hd]
  dominance only [hl]

theorem amp_sym : A.S (fun z ↦ amp (q z) h (u z) (r z) (t z)) 1 := by
  have hd : K.g.Dom W.R⁻¹ (W.δ*h^3) := by dominance only [W.rate, p.hlo, W.glo]
  have k : A.Still (W.δ*h^3)
      (fun z ↦ ∫ y in r z..t z, logRate (q z) h (u z) (r z) y) (W.g*h) := by
    refine A.still_interval W.rlo hd (W.length hr.ok ht.ok) hr.d ht.d fun y hy ↦ ?_
    have k := A.drop y (fun _ ↦ W.R)
    exact (p.pull k).rate (hr.pull k) (W.fresh _ (W.seg hr.ok ht.ok hy))
  refine (k.drift.mono ?_).cexp (amp_unit (p.good hr ht).pt (p.ellipse hr ht))
  dominance only [W.gain, p.hlo, p.hhi]

end

/-- Packet is concentrated on scale B. Allow growth m for off-center data;
multiply derivative costs by m². -/
theorem packet_est (n : ℕ) (hr : W.Time A r) (ht : W.Time A t)
    {a b Y : ℋ (A.E → X 2)}
    (da : A.D a (h⁻¹^2)) (db : A.D b (h⁻¹^2)) (dY : A.D Y 1)
    (hm : K.g.Dom (1 : ℋ ℝ) m) (ha : K.g.Dom (a A.x) (m*h)) (hb : K.g.Dom (b A.x) m) :
    (A.up (m^2)).S (fun z ↦ packet (q z) h (u z) (r z) (t z) (a z) (b z) (Y z))
      ((m / (1 + ‖Y A.x‖/B))^n) := by
  let x : ℋ Vec := disp h ((q A.x).S (u A.x) (r A.x) (t A.x)) (a A.x) (b A.x) (Y A.x)
  let d : ℋ ℝ := 1 + ‖x‖
  have hd : K.g.Dom (1 : ℋ ℝ) d := by dominance +zeta only
  have hm' : K.g.Dom (1 : ℋ ℝ) (m*d) := by dominance only [hm, hd]
  have ha' : K.g.Dom (a A.x) (m*d*h) := by dominance only [ha, hd]
  have hb' : K.g.Dom (b A.x) (m*d) := by dominance only [hb, hd]
  have hx : K.g.Dom x (m*d) := by dominance +zeta only [hm]
  have e := p.ellipse hr ht
  have hy := (e.core ha' hb' hx).1
  -- Far in displacement, raise costs further by d² so the phase drifts by 1.
  have ph := e.phase_d (p.transfer hr ht) p.gain
    ((p.good hr ht).imp (Ev.all (fun _ g ↦ g.frame))) da db dY hm' ha' hb' hx
  have hh : K.g.Dom (1 : ℋ ℝ) ((m*d)^2) := by dominance only [hm']
  -- Gaussian decay absorbs the extra costs.
  refine absorb (d^2) fun j ↦ ?_
  have k := (drift_up (t := 1) ph hh (by dominance only)).cexp (e.exp (n+2*j))
  refine ((((A.pay_up hh).pull (p.amp_sym hr ht)).mul k).cost ?_).mono ?_
  · intro i; dsimp only [up, recost]; dominance only
  · change K.g.Dom (1 * (1 / d^(n+2*j))) _
    dominance only [hm', hy, p.hhi, W.pos]

end Back

/-! ## Propagation of a scalar profile -/

variable {s : ℋ ℝ}

/-- Allowed scalar datum near the launch centers; decay on scale |h| (not B!). -/
def Seed (A : Box K ι) (B h : ℋ ℝ) (f : ℋ (A.E → X 2 → ℂ)) (s : ℋ ℝ) : Prop :=
  ∀ y : ℋ (X 2), Ev (‖y‖ ≤ B^2 + 2) → ∀ n : ℕ,
    (A.wide y).S (fun z ↦ f z.1 z.2) (s / (1 + ‖y‖/|h|)^n)

variable {f : ℋ (A.E → X 2 → ℂ)} {a b Y : ℋ (A.E → X 2)}

namespace Seed
variable (seed : Seed A B h f s)
include seed

theorem pull (k : Map C A φ) : Seed C B h (fun z ↦ f (φ z)) s :=
  fun y hy n ↦ (k.more y _).pull (seed y hy n)

theorem sample (da : A.D a 1) (ha : Ev (‖a A.x‖ ≤ B^2 + 2)) (n : ℕ) :
    A.S (fun z ↦ f z (a z)) (s / (1+‖a A.x‖/|h|)^n) :=
  (A.refl.pair (Ev.all rfl) da.fits_one).pull (seed _ ha n)

theorem window (hh : K.g.Dom (1 : ℋ ℝ) h)
    (da : A.D a 1) (ha : Ev (‖a A.x‖ ≤ B^2)) (n : ℕ) :
    A.Window 2 (fun z ↦ localize (f z) (a z)) (s/(1+‖a A.x‖/|h|)^n) where
  pos := Ev.all (by norm_num)
  lo := by dominance only
  supp := by
    evt []
    filter_upwards with z y h
    by_contra! g
    simp [localize, window_zero g.le] at h
  sym y := by
    by_cases hy : Ev (‖y‖ ≤ 2)
    · have ht : Ev (‖a A.x + y‖ ≤ B^2 + 2) :=
        (ha.and hy).mono fun g ↦ (norm_add_le ..).trans (add_le_add g.1 g.2)
      have k := A.drop y (fun _ ↦ 1)
      have yc := A.wide_d y
      have fs := (seed.pull k).sample ((k.pullD da).add yc) ht n
      have wc := yc.smooth (g := fun x ↦ Complex.exp (((x ⬝ᵥ x : ℝ) : ℂ) / 2) * Para.window x)
        (fun _ _ ↦ by
          unfold CAt
          change ContDiffAt ℝ _ (fun x ↦
            Complex.exp (Complex.ofRealCLM (x ⬝ᵥ x) / 2) * Complex.ofRealCLM (Para.window x)) _
          apply ContDiff.contDiffAt
          have ht := Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))
          exact ((ht.comp (by unfold dotProduct; fun_prop)).div_const _).cexp.mul
            (ht.comp window_smooth))
        (Gauge.Safe.of_compact (isCompact_closedBall 0 2)
          (hy.mono fun h ↦ mem_closedBall_zero_iff.mpr h))
      refine (wc.mul fs).mono ?_
      dsimp only [more]
      dominance only [hh, hy]
    · refine Gauge.Sym.zero.congr ?_
      evt [Ev.not_iff.mpr hy] with h
      dsimp only [wide, more]
      filter_upwards [(continuous_snd.tendsto (A.x, y)).norm.eventually
        (lt_mem_nhds (not_le.mp h))] with z hz
      simp [localize, window_zero hz.le]
end Seed

theorem gauss_sym (d : A.D Y 1) : A.S (fun z ↦ gauss (Y z)) 1 := by
  let v : ℋ ℝ := (1 + ‖cv (Y A.x)‖)^2
  have hv : K.g.Dom (1 : ℋ ℝ) v := by dominance +zeta only
  have hy : A.S Y (1+‖cv (Y A.x)‖) :=
    (d.mono (by dominance only)).sym (of_cv (by dominance only))
  have hp : A.S (fun z ↦ -(Y z ⬝ᵥ Y z : ℝ) / (2 : ℂ)) v := by
    steady A [hy]
    dominance +zeta only
  refine absorb v fun n ↦ (drift_up hp.drift hv (by dominance +zeta only)).cexp ?_
  have he : Ev (‖Complex.exp (-(Y A.x ⬝ᵥ Y A.x : ℝ) / (2 : ℂ))‖ =
      Real.exp (-(sq (cv (Y A.x)) / 2))) := by
    evt []
    have e (x : X 2) : sq (cv x) = x ⬝ᵥ x := by simp [sq, cv_apply, dotProduct, pow_two]
    rw [Complex.norm_exp, Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re, e, neg_div]
  dsimp only [up, recost]
  dominance +zeta only [he, gauss_dom K.g (cv (Y A.x)) (2*n)]

theorem Scene.weight_s (W : Scene K B) (db : A.D b 1) : A.S (fun z ↦ weight B (b z)) 1 :=
  (lowBall_sym (drift_smul db (by dominance only [W.wide]))).clm Complex.ofRealCLM

private theorem moving_slice
    {Y κ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y κ] [Fintype κ]
    {f : ℋ (A.E → Y → ℂ)} {y : ℋ (A.E → Y)} (hy : UCAt ⊤ y A.x)
    (hf : UCAt ⊤ (fun z : A.E × Y ↦ f z.1 z.2) (A.x, y A.x)) :
    A.Near (fun z ↦ CAt 2 (f z) (y z)) := by
  have k := A.near_slice 2 (fun _ ↦ 1) hf
  evt [k, hy.continuous] with k hy
  exact (continuousAt_id.prodMk hy).eventually k

namespace Back
variable {W : Scene K B} {q : ℋ (A.E → Quad)} {u : ℋ (A.E → ℝ)}
  (p : Back W A q u h) (seed : Seed A B h f s)
include p seed

section
variable (hr : W.Time A r) (ht : W.Time A t) (dy : A.D Y 1)
include hr ht dy

/-- Integrand: decay in center and momentum from localized data absorbs packet losses. -/
theorem term_sym (da : A.D a W.R⁻¹) (db : A.D b W.R⁻¹)
    (ha : Ev (‖a A.x‖ ≤ B^2)) (n : ℕ) :
    A.S (fun z ↦ term (q z) B h (u z) (r z) (t z) (f z) (a z) (b z) (Y z))
      (s / (1 + ‖Y A.x‖/B)^n) := by
  let m : ℋ ℝ := (1 + ‖a A.x‖/|h|) * (1 + ‖b A.x‖)
  have hm : K.g.Dom (1 : ℋ ℝ) m := by dominance +zeta only
  have k := A.pay_up (v := m^2) (by dominance only [hm])
  have pkt := p.packet_est n hr ht (da.mono p.compare) (db.mono p.compare) dy hm
    (by dominance +zeta only [p.hlo]) (by dominance +zeta only)
  refine absorb (m^2) fun j ↦ ?_
  have small := W.soft
  have win := seed.window p.hlo (da.mono small) ha (n+2*j)
  have coeff := win.ft_at (db.mono (by dominance only [small])) (n+2*j)
  exact (pkt.mul (k.pull ((W.weight_s (db.mono small)).mul coeff))).mono
    (by dominance +zeta only)

theorem inner_sym (da : A.D a W.R⁻¹) (ha : Ev (‖a A.x‖ ≤ B^2)) (n : ℕ) :
    A.S (fun z ↦ inner (q z) B h (u z) (r z) (t z) (f z) (a z) (Y z))
      (s*B^2 / (1 + ‖Y A.x‖/B)^n) := by
  refine ((Gauge.Sym.fixed (Torus.cvol 2)).smul
    (A.ball_supp (fun _ ↦ W.R)
      (f := fun z b ↦ term (q z) B h (u z) (r z) (t z) (f z) (a z) b (Y z))
      (s := s / (1 + ‖Y A.x‖/B)^n)
      (W.pos.mono (fun h ↦ mul_pos zero_lt_two h)) ?_ (fun y _ ↦ ?_))).mono ?_
  · evt [W.pos] with h
    filter_upwards with z b hb
    rw [term, weight_off h, zero_mul, mul_zero]
    exact fun he ↦ hb.not_ge (mem_closedBall_zero_iff.mp he)
  · have k := A.drop y (fun _ ↦ W.R)
    exact (p.pull k).term_sym (seed.pull k) (hr.pull k) (ht.pull k)
      (k.pullD dy) (k.pullD da) (W.fresh_d _ _) ha n
  · dominance only

theorem evolve_sym (n : ℕ) :
    A.S (fun z ↦ evolve (q z) B h (u z) (r z) (t z) (f z) (Y z))
      (s*B^6 / (1 + ‖Y A.x‖/B)^n) := by
  refine (A.ball_region (fun _ ↦ W.R)
    (f := fun z a ↦ inner (q z) B h (u z) (r z) (t z) (f z) a (Y z))
    (s := s*B^2 / (1 + ‖Y A.x‖/B)^n)
    (W.pos.mono (fun h ↦ pow_pos h 2)) (fun a ha ↦ ?_)).mono ?_
  · have k := A.drop a (fun _ ↦ W.R)
    exact (p.pull k).inner_sym (seed.pull k) (hr.pull k) (ht.pull k)
      (k.pullD dy) (W.fresh_d _ _) ha n
  · dominance only

/-! ### Regularity and equation as germs
To apply `evolve_op` throughout a neighborhood, slice joint symbol regularity to
verify `Regular` there, using compactness to cover both truncation regions. -/

omit seed in
theorem pkt_slice (da : A.D a (h⁻¹^2)) (db : A.D b (h⁻¹^2)) :
    A.Near (fun z ↦ CAt 2 (fun v : ST ↦
      packet (q z) h (u z) (r z) v.1 (a z) (b z) v.2) (t z, Y z)) := by
  refine moving_slice (ht.d.uc.prod dy.uc) ?_
  have k := A.drop (t A.x, Y A.x) (fun _ ↦ W.R)
  have d := W.fresh_d A (t A.x, Y A.x)
  have g := (p.pull k).packet_est 0 (m := 1+‖a A.x‖+‖b A.x‖) (hr.pull k) ⟨ht.ok, d.fst⟩
    (k.pullD da) (k.pullD db) (d.snd.mono W.soft) (by dominance only)
    (by dsimp only [more]; dominance only [p.hlo])
    (by dsimp only [more]; dominance only)
  exact g.uc

theorem term_slice (da : A.D a W.R⁻¹) (db : A.D b W.R⁻¹)
    (ha : Ev (‖a A.x‖ ≤ B^2)) :
    A.Near (fun z ↦ CAt 2 (fun v : ST × X 2 ↦
      term (q z) B h (u z) (r z) v.1.1 (f z) (a z) v.2 v.1.2) ((t z, Y z), b z)) := by
  refine moving_slice ((ht.d.uc.prod dy.uc).prod db.uc) ?_
  have k := A.drop ((t A.x, Y A.x), b A.x) (fun _ ↦ W.R)
  have d := W.fresh_d A ((t A.x, Y A.x), b A.x)
  have g := (p.pull k).term_sym (seed.pull k) (hr.pull k) ⟨ht.ok, d.fst.fst⟩
    (d.fst.snd.mono W.soft) (k.pullD da) d.snd ha 0
  exact g.uc

theorem center_slice (da : A.D a W.R⁻¹) (ha : Ev (‖a A.x‖ ≤ B^2)) :
    A.Near (fun z ↦ Regular (q z) B h (u z) (r z) (t z) (f z) (Y z) (a z)) := by
  apply Near.and
  · refine moving_slice ((ht.d.uc.prod dy.uc).prod da.uc) ?_
    have k := A.drop ((t A.x, Y A.x), a A.x) (fun _ ↦ W.R)
    have d := W.fresh_d A ((t A.x, Y A.x), a A.x)
    have g := (p.pull k).inner_sym (seed.pull k) (hr.pull k) ⟨ht.ok, d.fst.fst⟩
      (d.fst.snd.mono W.soft) d.snd ha 0
    exact g.uc
  · refine A.near_compact (fun _ ↦ W.R)
      (by evt []; exact isCompact_closedBall ..) fun b _ ↦ ?_
    have k := A.drop b (fun _ ↦ W.R)
    have db := W.fresh_d A b
    have h₁ := (p.pull k).term_slice (seed.pull k) (hr.pull k) (ht.pull k)
      (k.pullD dy) (k.pullD da) db ha
    have h₂ := (p.pull k).pkt_slice (hr.pull k) (ht.pull k)
      (k.pullD dy) (k.pullD (da.mono p.compare)) (db.mono p.compare)
    exact h₁.and h₂

theorem regular :
    A.Near (fun z ↦ ∀ a ∈ centers B, Regular (q z) B h (u z) (r z) (t z) (f z) (Y z) a) := by
  refine A.near_compact (fun _ ↦ W.R)
    (by evt []; exact isCompact_closedBall ..) fun a ha ↦ ?_
  have k := A.drop a (fun _ ↦ W.R)
  exact (p.pull k).center_slice (seed.pull k) (hr.pull k) (ht.pull k) (k.pullD dy)
    (W.fresh_d _ _) (ha.mono fun h ↦ mem_closedBall_zero_iff.mp h)

theorem equation :
    A.Near (fun z ↦
      let w := fun v : ST ↦ evolve (q z) B h (u z) (r z) v.1 (f z) v.2
      CAt 2 w (t z, Y z) ∧
        (blocks (q z) h (u z) (t z)).op w (t z, Y z) = 0) := by
  refine ((p.good hr ht).and (p.regular seed hr ht dy)).imp ?_
  evt [W.pos] with hb
  exact fun z g ↦ evolve_op hb g.1 g.2
end

theorem inner_error (da : A.D a 1) (ha : Ev (‖a A.x‖ ≤ B^2)) (dy : A.D Y 1) :
    A.Tiny (fun z ↦ inner (q z) B h (u z) (r z) (r z) (f z) (a z) (Y z) -
      window (Y z - a z) • f z (Y z)) s := by
  have win : A.Window 2 (fun z ↦ localize (f z) (a z)) s := by
    simpa using seed.window p.hlo da ha 0
  have err := win.reconstruct W.pos W.wide (by dominance only) (Y A.x - a A.x)
  have e := (A.refl.pair (Ev.all rfl) (dy.sub da).fits_one).pullTiny err
  refine (e.mul_left (gauss_sym (dy.sub da))).congr ?_
  evt [p.hok] with hh
  filter_upwards with z
  exact inner_initial hh _

theorem initial_core (hr : W.Time A r) (dy : A.D Y 1)
    (hy : Ev (‖Y A.x‖+2 < B^2)) :
    A.Tiny (fun z ↦ evolve (q z) B h (u z) (r z) (r z) (f z) (Y z) - f z (Y z)) s := by
  refine (A.tiny_ball_region (fun _ ↦ 1)
    (f := fun z a ↦ inner (q z) B h (u z) (r z) (r z) (f z) a (Y z) -
      window (Y z - a) • f z (Y z))
    (W.pos.mono (fun h ↦ pow_pos h 2)) (by dominance only [W.moderate])
    (fun a ha ↦ ?_)).congr ?_
  · have k := A.drop a (fun _ ↦ 1)
    exact (p.pull k).inner_error (seed.pull k) (A.wide_d a) ha (k.pullD dy)
  · evt [p.regular seed hr hr dy, dy.uc.continuous, hy] with hc hd hy
    filter_upwards [hc, (hd.norm.add_const 2).eventually (gt_mem_nhds hy)] with z hz hz'
    exact evolve_initial hz hz'.le

/-- Initial reconstruction: FT inversion in the core; outside we need to assume
the data still decays to conclude. -/
theorem initial (hr : W.Time A r) (dy : A.D Y 1)
    (hy : ∀ n : ℕ, A.S (fun z ↦ f z (Y z)) (s / (1 + ‖Y A.x‖/B)^n)) :
    A.Tiny (fun z ↦ evolve (q z) B h (u z) (r z) (r z) (f z) (Y z) - f z (Y z)) s := by
  by_cases hc : Ev (‖Y A.x‖ + 2 < B^2)
  · exact p.initial_core seed hr dy hc
  have hd : ¬ K.g.Dom (1 + ‖Y A.x‖/B) 1 := by dominance only [hc, W.pos, W.wide]
  exact ((Tiny.decay _ hd (p.evolve_sym seed hr hr dy)).relax (B^6)
    (by dominance only [W.moderate]) .refl).sub
    (Tiny.decay _ hd hy)

end Back

end
section

/-! ## Dispersive value estimate for waist profiles -/

open scoped Matrix Matrix.Norms.Operator
open Box

variable {K : Scale} {s : ℋ ℝ} {f : ℋ (X 2 → ℂ)}
  (hf : ∀ y : ℋ (X 2), ∀ n : ℕ, K.g.Sym ⊤ f y (fun _ ↦ 1) (s/(1+‖y‖)^n))
include hf

private theorem waist_coeff (a b : ℋ (X 2)) (n : ℕ) :
    K.g.Dom (Torus.ft (localize f a) b) (s/(1+‖a‖)^n/(1+‖b‖)^n) := by
  let A := Box.base K (0 : ℋ ℝ) (fun _ ↦ 1)
  let B : ℋ ℝ := 1 + ‖a‖
  have seed : Seed A B 1 (fun _ ↦ f) s := by
    intro y _ n
    simp only [abs_one, div_one]
    exact (hf y n).comp (x := (A.wide y).x) (f := fun z ↦ z.2) (A.fresh y _)
  have ha : Ev (‖a‖ ≤ B^2) := by
    evt []
    dsimp only [B]
    nlinarith only [norm_nonneg a]
  have win := seed.window (a := fun _ ↦ a) .refl (.const a) ha n
  exact (win.ft_at (b := fun _ ↦ b) (.const b) n).val.trans (by dominance only)

variable {B u r t : ℋ ℝ} {q : ℋ Quad} (e : Ellipse K.g B (q.S u r t))
include e

private theorem waist_term (a b Y : ℋ (X 2)) :
    K.g.Dom (term q B B u r t f a b Y)
      (s * ‖amp q B u r t‖ / (1+‖(P B (q.S u r t))⁻¹ *ᵥ cv Y‖) / (1+‖a‖)^3 / (1+‖b‖)^3) := by
  have hw : K.g.Dom (weight B b) 1 := by
    apply Gauge.Dom.of_le
    evt []
    rw [abs_one, weight, Complex.norm_real]
    exact low_norm _
  unfold term packet
  dominance only [hw, waist_coeff hf a b 4, e.tight a b Y,
    e.exp (a := a) (b := b) (Y := Y) 1]

private theorem waist_evolve (Y : ℋ (X 2)) :
    K.g.Dom (evolve q B B u r t f Y)
      (s * ‖amp q B u r t‖ / (1+‖(P B (q.S u r t))⁻¹ *ᵥ cv Y‖)) := by
  refine dom_region_rapid (f := fun a ↦ Torus.cvol 2 • ∫ b, term q B B u r t f a b Y) fun a ↦ ?_
  exact ((Gauge.Dom.const (Torus.cvol 2)).smul
    (dom_integral_rapid (f := fun b ↦ term q B B u r t f a b Y)
      (fun b ↦ waist_term hf e a b Y))).trans (by dominance only)

theorem waist_profile (g : Ev (GoodRay q B u r t)) :
    ∃ n : ℋ (X 2),
      K.g.Dom (1 : ℋ ℝ) (‖(P B (q.S u r t)).det‖ * ‖n‖^2) ∧ K.g.Dom n 1 ∧
      ∀ Y : ℋ (X 2), K.g.Dom (‖evolve q B B u r t f Y‖^2)
        (s^2 / ‖(P B (q.S u r t)).det‖ / (1 + (n ⬝ᵥ Y)^2 + (‖Y‖/B)^2)) := by
  obtain ⟨n, hd, hn, h⟩ := e.thin
  refine ⟨n, hd, hn, fun Y ↦ ?_⟩
  have near := of_cv (e.near (x := cv Y) .self_norm)
  dominance only [waist_evolve hf e Y, h Y, amp_size g K.g, near]

end

/-!
## Restart property of scalar propagation

`Field`: quadratic equation in a scene, Schwartz on transverse scale B.
`Field.unique`: negligible at one time implies negligible at others, through
all parameters. Pair with backwards packets to measure low frequencies.
`Back.restart`: restarting scalar propagation changes it negligibly.
-/

open Box Para.Dual Filter Set Topology

variable {K : Scale} {ι : Type} {B s s' : ℋ ℝ}

structure Probe (W : Scene K B) (A : Box K ι) (q : ℋ (A.E → Quad))
    (u : ℋ (A.E → ℝ)) (f : ℋ (A.E → ST → ℂ)) (s : ℋ ℝ) : Prop where
  sym {t : ℋ (A.E → ℝ)} {Y : ℋ (A.E → X 2)} (ht : W.Time A t) (dy : A.D Y 1) (n : ℕ) :
    A.S (fun z ↦ f z (t z, Y z)) (s / (1 + ‖Y A.x‖/B)^n)
  eqn {t : ℋ (A.E → ℝ)} {Y : ℋ (A.E → X 2)} (ht : W.Time A t) (dy : A.D Y 1) :
    A.Near (fun z ↦ CAt 2 (f z) (t z, Y z) ∧
      (blocks (q z) B (u z) (t z)).op (f z) (t z, Y z) = 0)

/-- Homogeneous scalar solution with symbolic bounds. Demand `Probe` conditions also
with fresh variables, so we can differentiate them, integrate them, etc. -/
structure Field (W : Scene K B) (A : Box K ι) (q : ℋ (A.E → Quad))
    (u : ℋ (A.E → ℝ)) (f : ℋ (A.E → ST → ℂ)) (s : ℋ ℝ) : Prop where
  probe {C : Box K ι} {φ : ℋ (C.E → A.E)} (k : Map C A φ) :
    Probe W C (fun z ↦ q (φ z)) (fun z ↦ u (φ z)) (fun z ↦ f (φ z)) s

def Null (A : Box K ι) (f : ℋ (A.E → ST → ℂ)) (t : ℋ (A.E → ℝ)) (s : ℋ ℝ) : Prop :=
  ∀ y : ℋ (X 2), (A.wide y).Tiny (fun z ↦ f z.1 (t z.1, z.2)) s

variable {W : Scene K B} {A C : Box K ι} {φ : ℋ (C.E → A.E)}
  {q : ℋ (A.E → Quad)} {u r t : ℋ (A.E → ℝ)}
  {f g : ℋ (A.E → ST → ℂ)} {Y : ℋ (A.E → X 2)}

theorem Null.pull (h : Null A f r s) (k : Map C A φ) :
    Null C (fun z ↦ f (φ z)) (fun z ↦ r (φ z)) s :=
  fun y ↦ (k.more y _).pullTiny (h y)

namespace Field
variable (hf : Field W A q u f s)
include hf

theorem pull (k : Map C A φ) :
    Field W C (fun z ↦ q (φ z)) (fun z ↦ u (φ z)) (fun z ↦ f (φ z)) s where
  probe l := hf.probe (l.thenMap k)

theorem check : Probe W A q u f s :=
  hf.probe A.refl

theorem sym (ht : W.Time A t) (dy : A.D Y 1) : A.S (fun z ↦ f z (t z, Y z)) s := by
  simpa using hf.check.sym ht dy 0

theorem mono (h : K.g.Dom s s') : Field W A q u f s' where
  probe k := {
    sym := fun ht dy n ↦ ((hf.probe k).sym ht dy n).mono (by dominance only [h])
    eqn := (hf.probe k).eqn }

theorem sub (hg : Field W A q u g s) :
    Field W A q u (fun z v ↦ f z v - g z v) s where
  probe k := {
    sym := fun ht dy n ↦ ((hf.probe k).sym ht dy n).sub ((hg.probe k).sym ht dy n)
    eqn := fun ht dy ↦ by
      refine (((hf.probe k).eqn ht dy).and ((hg.probe k).eqn ht dy)).imp ?_
      evt []
      rintro z ⟨⟨cf, ef⟩, cg, eg⟩
      refine ⟨cf.sub cg, ?_⟩
      rw [((blocks ..).local2 _).on_sub cf cg, ef, eg, sub_zero] }

theorem pd_spatial (ht : W.Time A t) (dy : A.D Y 1) (j : Fin 2) (n : ℕ) :
    A.S (fun z ↦ pd (.inr j) (f z) (t z, Y z)) (s / (1 + ‖Y A.x‖/B)^n) := by
  have k := A.drop (Y A.x) (fun _ ↦ 1)
  have d := A.pd_right ((hf.probe k).sym (ht.pull k) (A.wide_d _) n).drift j
  refine (((A.refl.pair (Ev.all rfl) dy.fits_one).pull d).mono
    (by dsimp only [more]; dominance only)).congr ((hf.check.eqn ht dy).imp ?_)
  evt []
  exact fun z hz ↦ pd_inr j (hz.1.diff (by decide))

theorem grad_sym (p : Back W A q u B) (ht : W.Time A t) (dy : A.D Y 1) (i : Fin 2) (n : ℕ) :
    A.S (fun z ↦ grad (blocks (q z) B (u z) (t z)) i (f z) (t z, Y z))
      (W.g * B * s / (1 + ‖Y A.x‖/B)^n) := by
  refine Gauge.Sym.sum _ (f := fun j z ↦
    (B * (q z).M (u z, t z) i j) • pd (.inr j) (f z) (t z, Y z)) (fun j _ ↦ ?_)
  steady A [(p.M.use ht).still.sym, hf.pd_spatial ht dy j n]
  dominance only

open scoped ComplexConjugate

omit hf in
@[local est] private theorem conj_s {δ : ℋ ℝ} {a : ℋ (A.E → ℂ)} (h : A.Still δ a s) :
    A.Still δ (fun z ↦ conj (a z)) s :=
  h.clm Complex.conjCLE.toContinuousLinearMap

theorem flux_s (hg : Field W A q u g 1) (p : Back W A q u B)
    (ht : W.Time A t) (dy : A.D Y 1) (i : Fin 2) (n : ℕ) :
    A.S (fun z ↦ flux (blocks (q z) B (u z) (t z)) (f z) (g z) i (t z, Y z))
      (W.g * B * s / (1 + ‖Y A.x‖/B)^n) := by
  let w : ℋ ℝ := B * (1 + ‖Y A.x‖/B)
  have ys : A.S Y w := (dy.mono (by dominance +zeta only [W.pos, W.wide])).sym
    (by dominance +zeta only [W.pos])
  have vel : A.S (fun z ↦ (blocks (q z) B (u z) (t z)).L.mv (Y z) i) (W.g * w) := by
    change A.S (fun z ↦ (q z).L (u z, t z) i ⬝ᵥ Y z) _
    steady A [(p.L.use ht).still.sym, ys]
  dsimp only [flux, density]
  steady A [vel, hf.check.sym ht dy (n+1), hg.sym ht dy,
    hf.grad_sym p ht dy i n, hg.grad_sym p ht dy i 0]
  dominance +zeta only [W.pos]

theorem sol (ht : W.Time A t) {U : ℋ (Set (X 2))} (hc : Ev (IsCompact U)) :
    A.Near (fun z ↦ Solution U (blocks (q z) B (u z) (t z)) (f z) (t z)) := by
  refine (A.near_compact (fun _ ↦ 1) (p := fun z y ↦ CAt 2 (f z) (t z, y) ∧
    (blocks (q z) B (u z) (t z)).op (f z) (t z, y) = 0) hc (fun y _ ↦ ?_)).imp ?_
  · have k := A.drop y (fun _ ↦ 1)
    exact (hf.probe k).eqn (ht.pull k) (A.wide_d _)
  · evt []
    exact fun z hz ↦ ⟨fun y hy ↦ (hz y hy).1, fun y hy ↦ (hz y hy).2⟩

end Field

def screen (B : ℝ) (y : X 2) : ℝ :=
  lowBall ((B^2)⁻¹ • y)

abbrev domain (B : ℝ) : Set (X 2) :=
  Metric.closedBall 0 (2*B^2)

namespace Scene
variable (W : Scene K B)
include W

theorem domain_pos : Ev (0 < 2*B^2) := by
  evt [W.pos] with h
  positivity

theorem domain_mod : K.Modt (2*B^2) := by dominance only [W.moderate]

theorem cut : Ev (Cut (domain B) (screen B)) := by
  evt [W.pos] with h
  refine ⟨isCompact_closedBall .., ?_, ?_⟩
  · exact fun y hy ↦ by_contra fun hz ↦ hy (lowBall_off (pow_pos h 2) hz)
  · have hs : ContDiff ℝ (⊤ : ℕ∞) (screen B) :=
      lowBall_smooth.comp (by fun_prop)
    exact fun y ↦ (hs.of_le (by simp)).contDiffAt

theorem screen_sym (dy : A.D Y 1) : A.S (fun z ↦ screen B (Y z)) 1 :=
  lowBall_sym (drift_smul dy (by dominance only [W.wide]))

theorem screen_one {y : ℋ (X 2)} (hy : K.g.Dom y B) : Ev (screen B =ᶠ[𝓝 y] fun _ ↦ 1) := by
  obtain ⟨c, hc, one⟩ := lowBall_eq_one 2
  have h : Ev (‖(B^2)⁻¹ • y‖ < c) := by dominance only [hc, hy, W.wide]
  evt [h]
  have ht : ContinuousAt (fun x ↦ ‖(B^2)⁻¹ • x‖) y := by fun_prop
  exact (ht.eventually (gt_mem_nhds h)).mono fun _ hx ↦ one _ hx.le

theorem screen_pd (dy : A.D Y 1) (i : Fin 2) : A.S (fun z ↦ pd i (screen B) (Y z)) 1 :=
  ((A.refl.pair (Ev.all rfl) dy.fits_one).pull
    (A.pd_right (W.screen_sym (A.wide_d (Y A.x))).drift i)).mono (by dominance only)

theorem screen_zero (dy : A.D Y 1) (i : Fin 2) (hy : K.g.Dom (Y A.x) B) :
    A.Near (fun z ↦ pd i (screen B) (Y z) = 0) := by
  evt [W.screen_one hy, dy.uc.continuous] with h hc
  filter_upwards [hc.eventually h.eventuallyEq_nhds] with z hz
  rw [pd_congr _ hz, pd_const]

end Scene

namespace Field
variable (hf : Field W A q u f s) (hg : Field W A q u g 1) (p : Back W A q u B)
include hf hg p

theorem boundary (ht : W.Time A t) (dy : A.D Y 1) (i : Fin 2) :
    A.Tiny (fun z ↦ pd i (screen B) (Y z) •
      flux (blocks (q z) B (u z) (t z)) (f z) (g z) i (t z, Y z)) s := by
  by_cases hy : K.g.Dom (Y A.x) B
  · intro ε _
    refine Gauge.Sym.zero.congr ((W.screen_zero dy i hy).imp ?_)
    evt []
    intro z hz
    rw [hz, zero_smul]
  · exact ((Tiny.decay _ (by dominance only [hy, W.pos]) (hf.flux_s hg p ht dy i)).relax
      (W.g*B) (by dominance only [W.gmod, W.moderate]) (by dominance only)).smul
        (W.screen_pd dy i)

theorem err (ht : W.Time A t) :
    A.Tiny (fun z ↦ error (blocks (q z) B (u z) (t z))
      (domain B) (screen B) (f z) (g z) (t z)) s := by
  unfold error
  apply Tiny.sum
  intro i
  refine A.tiny_ball_region (fun _ ↦ 1) W.domain_pos W.domain_mod fun y _ ↦ ?_
  have k := A.drop y (fun _ ↦ 1)
  exact (hf.pull k).boundary (hg.pull k) (p.pull k) (ht.pull k) (A.wide_d y) i

omit p hf in
theorem start (hn : Null A f r s) (hr : W.Time A r) :
    A.Tiny (fun z ↦ overlap (domain B) (screen B) (f z) (g z) (r z)) s := by
  unfold overlap density
  refine A.tiny_ball_region (fun _ ↦ 1) W.domain_pos W.domain_mod fun y _ ↦ ?_
  have k := A.drop y (fun _ ↦ 1)
  have dy := A.wide_d y
  intro ε he
  exact ((W.screen_sym dy).smul ((hn y ε he).mul
    (((hg.pull k).sym (hr.pull k) dy).clm Complex.conjCLE.toContinuousLinearMap))).mono
    (by dominance only)

/-- Negligibility of overlap travels from r to t by negligible screen flux. -/
theorem finish (hn : Null A f r s) (hr : W.Time A r) (ht : W.Time A t) :
    A.Tiny (fun z ↦ overlap (domain B) (screen B) (f z) (g z) (t z)) s := by
  have h : A.Tiny (fun z ↦ ∫ v in r z..t z, error (blocks (q z) B (u z) v)
      (domain B) (screen B) (f z) (g z) v) s := by
    intro ε he
    refine A.interval W.rlo (W.length hr.ok ht.ok) hr.d ht.d fun y hy ↦ ?_
    have k := A.drop y (fun _ ↦ W.R)
    exact (hf.pull k).err (hg.pull k) (p.pull k)
      (W.fresh _ (W.seg hr.ok ht.ok hy)) ε he
  refine ((hg.start hn hr).add h).congr ?_
  refine (A.near_interval (fun _ ↦ W.R) (p := fun z v ↦
    (blocks (q z) B (u z) v).Symm ∧
      Solution (domain B) (blocks (q z) B (u z) v) (f z) v ∧
      Solution (domain B) (blocks (q z) B (u z) v) (g z) v)
    hr.d.uc.continuous ht.d.uc.continuous (fun y hy ↦ ?_)).imp ?_
  · have k := A.drop y (fun _ ↦ W.R)
    have ok := W.seg hr.ok ht.ok hy
    have dy := W.fresh A ok
    have hc := W.cut.mono fun h ↦ h.compact
    exact (p.symm y ok).and (((hf.pull k).sol dy hc).and ((hg.pull k).sol dy hc))
  · evt [W.cut] with hc
    exact fun _ hz ↦ transfer hc hz
end Field

variable {a : ℋ (X 2)}

theorem Back.packet_field (p : Back W A q u B) (ht : W.Time A t) (ha : K.g.Dom a B)
    {b : ℋ (A.E → X 2)} (db : A.D b (B⁻¹^2)) (hb : K.g.Dom (b A.x) 1) :
    Field W A q u (fun z x ↦ packet (q z) B (u z) (t z) x.1 a (b z) x.2) 1 := by
  constructor
  intro C φ k
  have da : C.D (fun _ ↦ a) (B⁻¹^2) := .const _
  have db' := k.pullD db
  have hb' : K.g.Dom (b (φ C.x)) 1 := by evrw [k.pt]; exact hb
  constructor
  · intro v Y hv dy n
    have pkt := (p.pull k).packet_est n (ht.pull k) hv da db' dy .refl
      (by dominance only [ha]) hb'
    refine (pkt.cost ?_).mono (by dominance only)
    intro
    dsimp only [up, recost]
    dominance only
  · intro v Y hv dy
    refine (((p.pull k).pkt_slice (ht.pull k) hv dy da db').and
      ((p.pull k).good (ht.pull k) hv)).imp ?_
    evt []
    rintro z ⟨hc, g⟩
    exact ⟨hc, g.packet_op _ _ _ hc⟩

namespace Field
variable (hf : Field W A q u f s)
include hf

theorem window (ht : W.Time A t) (a : ℋ (X 2)) :
    A.Window (2*B^2) (fun z ↦ test (screen B) (f z) (t z) a) s where
  pos := W.domain_pos
  lo := by dominance only [W.wide]
  supp := by
    evt [W.cut] with h
    filter_upwards with z y hy
    refine mem_closedBall_zero_iff.mp (h.support ?_)
    intro he
    exact hy (by rw [test, he, zero_smul])
  sym y := by
    have k := A.drop y (fun _ ↦ 1)
    have dy := A.wide_d y
    exact ((W.screen_sym dy).smul
      ((gauss_sym (dy.sub (.const a))).mul ((hf.pull k).sym (ht.pull k) dy))).mono
      (by dominance only)

variable (p : Back W A q u B) (hr : W.Time A r) (ht : W.Time A t) (hn : Null A f r s)
include p hr ht hn

/-- Reading out overlap with a packet tests the Fourier transform at low frequency. -/
theorem low (ha : K.g.Dom a B) {b : ℋ (A.E → X 2)}
    (db : A.D b (B⁻¹^2)) (hb : K.g.Dom (b A.x) 1) :
    A.Tiny (fun z ↦ Torus.ft (test (screen B) (f z) (t z) a) (b z)) s := by
  have b' : A.S b B :=
    (db.mono (by dominance only [W.wide])).sym (hb.trans p.hlo)
  refine ((hf.finish (p.packet_field ht ha db hb) p hn hr ht).wave
    W.moderate p.hlo b'.neg (.const ha)).congr ?_
  evt [W.cut, p.hok] with hc hh
  filter_upwards with z
  exact readout hc _ hh _ _ _ _

theorem unique (dy : A.D Y 1) : A.Tiny (fun z ↦ f z (t z, Y z)) s := by
  by_cases hy : K.g.Dom (Y A.x) B
  swap
  · exact Tiny.decay _ (by dominance only [hy, W.pos]) (hf.check.sym ht dy)
  have h : A.Tiny (fun z ↦ test (screen B) (f z) (t z) (Y A.x) (Y z)) s := by
    refine (hf.window ht (Y A.x)).tiny (by dominance only [W.wide]) W.domain_mod
      (fun ξ hb ↦ ?_) dy (by dominance only [hy, W.wide])
    have k := A.drop ξ (fun _ ↦ 2*B^2)
    exact (hf.pull k).low (p.pull k) (hr.pull k) (ht.pull k) (hn.pull k) hy
      (A.fresh_d (by intro; dominance only [W.wide])) hb
  have nz (x : X 2) : gauss x ≠ 0 := Complex.exp_ne_zero _
  have inv : A.S (fun z ↦ (gauss (Y z - Y A.x))⁻¹) 1 := by
    refine ((gauss_sym (dy.sub (.const (Y A.x)))).inv ?_ (Ev.all (nz _))).mono
      (by dominance only)
    simp only [gauss, sub_self, dotProduct_zero, Complex.ofReal_zero, neg_zero, zero_div,
      Complex.exp_zero, norm_one]
    exact .refl
  refine (h.mul_left inv).congr ?_
  evt [dy.uc.continuous, W.screen_one hy] with hc hone
  filter_upwards [hc.eventually hone] with z hz
  rw [test, hz, one_smul]
  exact (inv_mul_cancel_left₀ (nz _) _).symm

end Field

theorem Back.field (p : Back W A q u B) {f : ℋ (A.E → X 2 → ℂ)}
    (seed : Seed A B B f s) (hr : W.Time A r) :
    Field W A q u (fun z x ↦ evolve (q z) B B (u z) (r z) x.1 (f z) x.2) (s*B^6) where
  probe k := {
    sym := fun ht dy ↦ (p.pull k).evolve_sym (seed.pull k) (hr.pull k) ht dy
    eqn := fun ht dy ↦ (p.pull k).equation (seed.pull k) (hr.pull k) ht dy }

theorem Field.restart (hf : Field W A q u f s) (p : Back W A q u B)
    (hr : W.Time A r) (ht : W.Time A t) (dy : A.D Y 1) :
    A.Tiny (fun z ↦ evolve (q z) B B (u z) (r z) (t z)
      (fun y ↦ f z (r z, y)) (Y z) - f z (t z, Y z)) s := by
  have seed : Seed A B B (fun z y ↦ f z (r z, y)) s := by
    intro y _ n
    have k := A.drop y (fun _ ↦ 1)
    refine ((hf.probe k).sym (hr.pull k) (A.wide_d y) n).mono ?_
    dsimp only [more]
    dominance only [W.pos]
  have loss : K.g.Dom s (s*B^6) := by dominance only [W.wide]
  refine (((p.field seed hr).sub (hf.mono loss)).unique p hr ht ?_ dy).relax
    (B^6) (by dominance only [W.moderate]) .refl
  intro y
  have k := A.drop y (fun _ ↦ 1)
  exact ((p.pull k).initial (seed.pull k) (hr.pull k) (A.wide_d y)
    ((hf.probe k).sym (hr.pull k) (A.wide_d y))).mono loss

theorem Back.restart (p : Back W A q u B)
    {f : ℋ (A.E → X 2 → ℂ)} (seed : Seed A B B f s)
    {l : ℋ (A.E → ℝ)}
    (hr : W.Time A r) (hl : W.Time A l) (ht : W.Time A t) (dy : A.D Y 1) :
    A.Tiny (fun z ↦ evolve (q z) B B (u z) (l z) (t z)
      (evolve (q z) B B (u z) (r z) (l z) (f z)) (Y z) -
      evolve (q z) B B (u z) (r z) (t z) (f z) (Y z)) s :=
  ((p.field seed hr).restart p hl ht dy).relax (B^6)
    (by dominance only [W.moderate]) .refl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para
