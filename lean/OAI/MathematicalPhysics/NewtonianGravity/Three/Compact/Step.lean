module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.TracksSpec
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.TidePass
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegFlow
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic
import OAI.MathematicalPhysics.NewtonianGravity.Triple.RemoteSystem
import OAI.MathematicalPhysics.NewtonianGravity.Canonical
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
open Harmonic Filter Set
open Triple
open scoped Topology ContDiff FastNormed

/-- Interaction Hamiltonian increment, in encounter units. Always sets λ = δ = 0
in the dynamical system (the parameters θ just set the units and weights). -/
@[expose] public def stepInteraction {D : Dim} (I : D.Idx) (θ : D.Inputs) (b : D.Base)
    (x : Pt D.d) (t : ℝ) (z : ℂ) : ℂ :=
  let R := I.tide .B (θ.w.mass I) 0 (horiz b.2 z 0)
  let y := R.flowOrd (θ.time I b.1 * t) ((θ.internalMap I b x, b.1), 0)
  ↑(-y.2.2)

/-! ## Differentiating integrals

For a jointly analytic function `f(z, q)`, evaluate along a continuous path
`q` and integrate. By lifting to the space of continuous maps we can pass
the integral through any Wirtinger derivatives while staying analytic.
-/

section Integral
open Complex (I)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private def op (f : ℂ → E) (z : ℂ) : E :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 - I • fderiv ℝ f z I)

variable {f : ℂ → E} {z : ℂ}

private lemma op_eq (L : E →L[ℂ] ℂ) (hf : AnalyticAt ℝ f z) :
    dz (L ∘ f) z = L (op f z) := by
  let A := L.restrictScalars ℝ
  change dz (A ∘ f) z = _
  rw [dz, (A.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).fderiv,
    op, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_eq_div]
  rfl

private lemma dz_linear [CompleteSpace E] (hf : AnalyticAt ℝ f z) (j : ℕ) :
    ∃ v : E, ∀ L : E →L[ℂ] ℂ, dz^[j] (L ∘ f) z = L v := by
  induction j generalizing f with
  | zero => exact ⟨f z, fun _ => rfl⟩
  | succ j ih =>
    have a (u : ℂ) : AnalyticAt ℝ (fun z => fderiv ℝ f z u) z :=
      AnalyticAt.ngClmApply hf.fderiv analyticAt_const
    have g : AnalyticAt ℝ (op f) z :=
      ((a 1).sub ((a I).const_smul (c := I))).const_smul (c := (2 : ℂ)⁻¹)
    obtain ⟨v, hv⟩ := ih g
    exact ⟨v, fun L => (dz_iterate_congr j
      (hf.eventually_analyticAt.mono fun _ => op_eq L)).trans (hv L)⟩

private lemma dz_integral {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {a b : ℝ} {p : ℝ → Q} {F : ℂ × Q → ℂ}
    (hp : ContinuousOn p (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, AnalyticAt ℝ F (z, p t)) :
    let g := fun w => ∫ t in a..b, F (w, p t)
    AnalyticAt ℝ g z ∧ ∀ j : ℕ, dz^[j] g z =
      ∫ t in a..b, dz^[j] (fun w => F (w, p t)) z := by
  intro g
  let : CompactSpace (uIcc a b) := by unfold uIcc; infer_instance
  let u : C(uIcc a b, Q) := ⟨_, hp.domRestrict⟩
  have a0 (t) : ContDiffAt ℝ ω F (z, u t) := (hF t t.prop).contDiffAt
  obtain ⟨f, hf0, he⟩ := Superpose.exists_param a0
  have hf := hf0.analyticAt
  obtain ⟨L, hL⟩ := Gateaux.exists_intervalIntegral (F := ℂ) ℂ a b
  have e : L ∘ f =ᶠ[𝓝 z] g := he.mono fun _ h => hL _ _ h
  refine ⟨(AnalyticAt.ngClm hf (L.restrictScalars ℝ)).congr e, fun j => ?_⟩
  obtain ⟨v, hv⟩ := dz_linear hf j
  rw [dz_iterate_congr j e.symm, hv]
  refine hL _ _ fun t => ?_
  exact (hv (ContinuousMap.evalCLM ℂ t)).symm.trans
    (dz_iterate_congr j (he.mono fun _ h => h t))

end Integral

variable {d : ℕ}

/-! ## Summing over a triple and exterior -/

variable {D : Dim}

/-- Normalized tidal Hamiltonian, horizontal parameter z. -/
private def value (p : D.CF) (u : ℂ × Config (Fin 3) D.d) : ℂ :=
  p.scene.potential 0 +
    ∑ a, -(p.w.mu a : ℂ) * p.scene.potential (plus (u.2 a) * u.1)

variable {p : D.CF}

private lemma analytic_value (hp : p.Good) (q : Config (Fin 3) D.d) :
    AnalyticAt ℝ (value p) (0, q) := by
  refine analyticAt_const.fun_add (Finset.univ.analyticAt_fun_sum fun a _ =>
    analyticAt_const.fun_mul ?_)
  have h : AnalyticAt ℝ p.scene.potential (plus (q a) * 0) := by
    rw [mul_zero]; exact (Prony.Scene.top_harmonic D.two_le hp.toPositive).1
  cd [h]

private lemma differentiate_value (hp : p.Good)
    (q : Config (Fin 3) D.d) {j : ℕ} (hj : j ≠ 0) :
    dz^[j] (fun z => value p (z, q)) 0 =
      (damp j * p.scene.moment j * j.factorial) * harmonic j p.w.mu q := by
  obtain ⟨ha, he⟩ := Prony.Scene.top_harmonic D.two_le hp.toPositive
  have hp' (a) : AnalyticAt ℝ p.scene.potential (plus (q a) * 0) :=
    by rwa [mul_zero]
  have h (a) (_ : a ∈ Finset.univ) :
      AnalyticAt ℝ (fun z => -(p.w.mu a : ℂ) * p.scene.potential (plus (q a) * z)) 0 := by
    cd [hp' a]
  unfold value
  rw [dz_iterate_add j analyticAt_const (Finset.univ.analyticAt_fun_sum h), dz_iterate_const hj,
    zero_add, dz_iterate_sum j h, harmonic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dz_iterate_scale _ _ _ (hp' a), mul_zero,
    (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).mp (he j)]
  ring

/-! ## Integrated coefficient -/

private lemma integrated (hp : p.Good) {x : Pt D.d} {t : ℝ} (sc : ℂ)
    (hc : ContinuousOn (positions p.w.mu x) (uIcc 0 t)) {F : ℂ → ℂ}
    (he : F =ᶠ[𝓝 0] (fun z => sc * ∫ s in 0..t, value p (z, positions p.w.mu x s))) :
    AnalyticAt ℝ F 0 ∧
    ∀ j : ℕ, 2 ≤ j →
      dz^[j] F 0 / j.factorial =
        sc * (damp j * stepMoment j p.w.mu x t) * p.scene.moment j := by
  obtain ⟨ha, hd⟩ := dz_integral hc (fun _ _ => analytic_value hp _)
  refine ⟨(analyticAt_const.mul ha).congr he.symm, fun j hj => ?_⟩
  rw [dz_iterate_congr j he, dz_iterate_const_mul ha, hd]
  have h : j ≠ 0 := by omega
  simp only [differentiate_value hp _ h, intervalIntegral.integral_const_mul, stepMoment]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  ac_rfl

/-! ## The integral as a dynamical quantity

Everything until now is a calculation in normalized triple units; to use
the results about the extended Hamiltonian flow we must switch to encounter
units. We begin with conversion lemmas along the isolated passage.
-/

section Positions
open Split

private lemma positions_eq (m : Triple.M) (x : Pt d) (r : ℝ) :
    positions m x r = B.writeQ m ((B.reg m d).flowPhys r x).1 := rfl

variable {m : Triple.M} {t r : ℝ} {x y : Pt d} (hm : m.Pos) (hx : B.Pass m t x y)
include hm hx

private lemma continuousOn_positions : ContinuousOn (positions m x) (uIcc 0 t) :=
  (B.writeQ m).continuous.comp_continuousOn (B.continuousOn_flowPhys_fst hm hx)

public lemma positions_mapPt {L : V d →L[ℝ] V d} (hL : ∀ v, ‖L v‖ = ‖v‖)
    (hr : r ∈ uIcc 0 t) (a : Fin 3) :
    positions m (mapPt L x) r a = L (positions m x r a) := by
  rw [positions_eq, B.flowPhys_mapPt hm hx hL hr]
  exact B.writeQ_mapQ m L _ _

private lemma positions_pt {u : Scale} (hu : u.Pos) (hr : r ∈ uIcc 0 t) (a : Fin 3) :
    positions (u.mass • m) (u.pt x) (u.time * r) a = u.length • positions m x r a := by
  rw [positions_eq, B.flowPhys_pt hm hx hu hr]
  exact congrArg (fun z => z.1 a) (B.write_pt m hu _)

end Positions

section Decoupling

/-- With λ = δ = 0, the other motion decouples; minus final pδ gives the
interaction integral (initial pδ = 0). First observe that the necessary
clearance is automatic for all small tidal matrices. -/
private lemma decoupled {ι κ : Type} [Fintype κ]
    (J : StickIdx ι κ) {m : Mass ι} (hm : m.Pos)
    {t : ℝ} {x y : Pt d} (hx : Split.B.Pass (J.triple m) t x y)
    {b : Y κ d} (hb : b ∈ Y.dom κ d) :
    ∀ᶠ U in 𝓝 0,
      -((J.tide .B m 0 U).flowOrd t ((x, b), 0)).2.2 =
        ∫ r in 0..t, J.R m U (positions (J.triple m) x r) b := by
  let K := (fun r => (positions (J.triple m) x r, b)) '' uIcc 0 t
  have hK : IsCompact K := isCompact_uIcc.image_of_continuousOn
    ((continuousOn_positions (fun _ => hm _) hx).prodMk continuousOn_const)
  have h : ∀ᶠ U in 𝓝 0, ∀ v ∈ K, J.Clear U v.1 v.2 :=
    hK.eventually_forall_of_forall_eventually (by
      rintro _ ⟨_, -, rfl⟩
      exact J.isOpen_clear.mem_nhds (J.clear_zero.mpr hb))
  refine h.mono fun U hU => ?_
  let a := ∫ r in 0..t, J.R m U (positions (J.triple m) x r) b
  have ht := J.tidal .B hm 0 U
  have hp : (J.tide .B m 0 U).PassOrd ((x, b), 0) ((y, b), 0, -a) t := by
    refine (ht.passOrd_iff (Or.inl rfl)).mpr ?_
    simp only [zero_mul, VF.flow_zero, VF.zero_mem_times]
    refine ⟨hx, hb, ?_, fun _ hr => hU _ ⟨_, hr, rfl⟩, rfl, ?_⟩
    · trivial
    · change 0 - -a = a
      rw [zero_sub, neg_neg]
  rw [hp.flowOrd ht.valid, neg_neg]

end Decoupling

section Conversion

/-- Unit conversion algebra for a single exterior site. -/
private lemma factor (time M len sc β R : ℝ) (μ r : Fin 3 → ℝ)
    (h : time * M * (M / len) = sc) :
    ↑(time * ((M * β) *
      (M / (len * R) - ∑ a, (M * μ a) / (len * r a)))) =
    (sc : ℂ) * (β * ((R : ℂ)⁻¹ + ∑ a, -(μ a : ℂ) * (r a : ℂ)⁻¹)) := by
  have e (x : ℝ) (y : ℝ) :
      M * x / (len * y) = M / len * (x * y⁻¹) := by
    rw [mul_div_mul_comm, div_eq_mul_inv x]
  simp_rw [e, ← Finset.mul_sum]
  rw [← div_div, div_eq_mul_inv (_ / _), ← mul_sub,
    mul_assoc M β, mul_left_comm β, ← mul_assoc, ← mul_assoc, h]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma value_eq (p : D.CF) (z : ℂ) (q : Config (Fin 3) D.d) :
    value p (z, q) =
      ∑ i, p.w.2 i * ((‖p.X i‖ : ℂ)⁻¹ + ∑ a, -(p.w.mu a : ℂ) *
        (‖p.X i - plane D.d (plus (q a) * z)‖ : ℂ)⁻¹) := by
  unfold value Prony.Scene.potential
  simp only [map_zero, sub_zero, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

variable {J : D.Idx} {θ : D.Inputs} {b : D.Base} (hb : θ.Good J b)
include hb

private lemma frame (v : V D.d) : ‖b.2.frame v‖ = ‖v‖ :=
  (Spinor.isRot_frame D.hd hb.spin).norm_map v

private lemma convert_site (z : ℂ) {q q' : Config (Fin 3) D.d}
    (hq : ∀ a, q' a = θ.len J b.1 • b.2.frame (q a)) :
    ↑(θ.time J b.1 * J.R (θ.w.mass J) (horiz b.2 z 0) q' b.1) =
      (θ.sc J b.1 : ℂ) * value (θ.cf J b) (z, q) := by
  rw [StickIdx.R, Finset.mul_sum, Complex.ofReal_sum, value_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (a) : ‖J.D i b.1 - horiz b.2 z 0 (q' a)‖ =
      θ.len J b.1 * ‖(θ.cf J b).X i - plane D.d (plus (q a) * z)‖ := by
    rw [hb.D_eq, hq, map_smul, horiz_frame hb.spin, ← smul_sub, ← map_sub,
      norm_smul_of_nonneg hb.len_pos.le, frame hb, axial_plane, mul_comm z]
  simp_rw [e]
  rw [hb.D_eq, norm_smul_of_nonneg hb.len_pos.le, frame hb,
    θ.w.mass_ext, θ.w.M_mass, θ.w.triple_mass]
  apply factor
  unfold Dim.Inputs.time Dim.Inputs.len Dim.Inputs.sc
  vector [hb.M_pos, hb.c_pos]

variable {x y : Pt D.d} {t : ℝ} (hx : Split.B.Pass θ.w.mu t x y)
include hx

private lemma rotated :
    Split.B.Pass θ.w.mu t (mapPt b.2.frame x) (mapPt b.2.frame y) :=
  (Split.B.pass_map_iff hb.pos.mu (frame hb)).mpr hx

private lemma converted :
    Split.B.Pass (J.triple (θ.w.mass J)) (θ.time J b.1 * t)
      (θ.internalMap J b x) (θ.internalMap J b y) := by
  rw [θ.w.triple_mass]
  exact (Split.B.pass_pt_iff hb.pos.mu hb.units_pos).mpr (rotated hb hx)

private lemma along {r : ℝ} (hr : r ∈ uIcc 0 t) (a : Fin 3) :
    positions (J.triple (θ.w.mass J)) (θ.internalMap J b x) (θ.time J b.1 * r) a =
      θ.len J b.1 • b.2.frame (positions θ.w.mu x r a) := by
  rw [θ.w.triple_mass, ← positions_mapPt hb.pos.mu hx (frame hb) hr]
  exact positions_pt hb.pos.mu (rotated hb hx) hb.units_pos hr a

open intervalIntegral

omit hb hx in
private lemma change_units {f : ℝ → ℝ} {g : ℝ → ℂ} {T t : ℝ} {s : ℂ}
    (h : ∀ r ∈ uIcc 0 t, ↑(T * f (T * r)) = s * g r) :
    (↑(∫ r in (0 : ℝ)..T * t, f r) : ℂ) = s * ∫ r in 0..t, g r := by
  have a := smul_integral_comp_mul_left (a := 0) (b := t) f T
  rw [smul_eq_mul, mul_zero] at a
  rw [← a, ← integral_const_mul, ← integral_ofReal, ← integral_const_mul]
  exact integral_congr h

private lemma interaction :
    stepInteraction J θ b x t =ᶠ[𝓝 0] (fun z =>
      (θ.sc J b.1 : ℂ) * ∫ r in 0..t, value (θ.cf J b) (z, positions θ.w.mu x r)) := by
  have ht : Tendsto (fun z => horiz b.2 z 0) (𝓝 0) (𝓝 0) :=
    (horiz_zero b.2) ▸ (analytic_flat b.2).continuousAt.tendsto
  refine (ht.eventually (decoupled J (hb.pos.mass_pos J) (converted hb hx) hb.dom)).mono
    fun z hz => ?_
  exact (congrArg Complex.ofReal hz).trans
    (change_units fun r hr => convert_site hb z (along hb hx hr))

end Conversion

/-- Wirtinger coefficients of interaction on steps. -/
public theorem stepExtreme {I : D.Idx} {θ : D.Inputs} {b : D.Base}
      {x y : Pt D.d} {t : ℝ} (hb : θ.Good I b) (hx : Split.B.Pass θ.w.mu t x y) :
    AnalyticAt ℝ (stepInteraction I θ b x t) 0 ∧
    ∀ j : ℕ, 2 ≤ j →
      dz^[j] (stepInteraction I θ b x t) 0 / j.factorial =
        (θ.sc I b.1 : ℂ) * (damp j * stepMoment j θ.w.mu x t) * (θ.cf I b).scene.moment j :=
  integrated hb.good_cf _ (continuousOn_positions hb.pos.mu hx) (interaction hb hx)

/-! ## Ordinary and remote steps both yield ordinary passes -/

namespace Track

variable {R : Ranges d} {f : Bool} {σ : ℝ} {m : Triple.M} {t : ℝ} {x y : Pt d}

public lemma Step.pass (h : Step R f σ m x y t) (hσ : 0 < σ) :
    m.Pos ∧ Split.B.Pass m t x y := by
  cases f
  · exact ⟨(R.here_valid _ h.2.1).1, h.2.2⟩
  · have hm : m.Pos := (R.far_valid _ h.1).1
    have e := Split.B.pass_unshrink hm hσ h.2
    rw [shrink_inv_shrink hσ.ne', shrink_inv_shrink hσ.ne'] at e
    exact ⟨hm, e⟩

end Track

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
