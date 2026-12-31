module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactCurrent
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lead
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth

/-!
# The corrected commutator and mixed divergence
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter
open Jet

open SmoothBranching

/-! ## The corrected commutator -/

/-!
### Covariant derivative of the commuted field

If the deformation factors, a Lie algebra correction produces the
same factorization in the derivative of the commuted field, modulo
good jets and strictly lower order. Here we prove the exact version:
isolate the principal, regular, weight, deformation, and residual terms.

Differentiating the contraction of `Z` and the top jet `F` contributes
`F[∇Z]`. Its pure-trace part is principal. Its skew part, combined with
the derivative of the Lie correction, gives a Lorentz action on the
whole jet; principal by invariance. The rank-one deformation contributes
the main coupling. Other than the weight term, this leaves a regular
lower-order error and the deformation residual acting on `F`.
-/

namespace Commutant
open scoped SmoothBranching.PolyFamily
section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Index the first input of a bilinear operation. -/
def left (B : E →L[ℝ] F →L[ℝ] G) : Frm E →L[ℝ] F →L[ℝ] Frm G :=
  toCB (fun u v a => B (u a) v) (by
    constructor <;> intros <;> funext <;>
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, add_apply, smul_apply])

/-- Index the second input of a bilinear operation. -/
def right (B : E →L[ℝ] F →L[ℝ] G) : E →L[ℝ] Frm F →L[ℝ] Frm G :=
  (left B.flip).flip

variable [FiniteDimensional ℝ G]
  {z : Zone} (fr : FrameFields z)
  (ρ : LorAlg →L[ℝ] E →L[ℝ] E)
  (σ : LorAlg →L[ℝ] F →L[ℝ] F)
  (τ : LorAlg →L[ℝ] G →L[ℝ] G)

/-- Product rule for equivariant operations. -/
theorem cov_bilin (B : E →L[ℝ] F →L[ℝ] G)
    (h : ∀ m e f, τ m (B e f) = B (ρ m e) f + B e (σ m f))
    (u : Jet z E) (v : Jet z F) [UIdx] (x : z.Loc) :
    fr.cov τ (bilin B u v) x =
      left B (fr.cov ρ u x) (v x) + right B (u x) (fr.cov σ v x) := by
  funext a
  change _ = B (fr.cov ρ u x a) (v x) + B (u x) (fr.cov σ v x a)
  rw [fr.run_cov_apply, fr.run_cov_apply, fr.run_cov_apply,
    map_sum, sum_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Jet.P, D_bilin, run_add, run_bilin, h, map_smul, smul_apply,
    ← smul_add, map_add, add_apply]
  rw [add_add_add_comm]

private lemma cov_sub (u v : Jet z E) [UIdx] (x : z.Loc) :
    fr.cov ρ (u - v) x = fr.cov ρ u x - fr.cov ρ v x := by
  funext a
  rw [Pi.sub_apply, fr.run_cov_apply, fr.run_cov_apply, fr.run_cov_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Jet.P, D_sub, run_sub, map_sub, ← smul_sub]
  rw [sub_add_sub_comm]

end

/-- Insert an endomorphism at the leading covector slot. -/
def hook (j : ℕ) : Frm (V 4) →L[ℝ] Tensor (j+1) →L[ℝ] Tensor (j+1) :=
  without_expected_type left (evalSlot (n := j))

/-- Contract the second slot. -/
def second (j : ℕ) : V 4 →L[ℝ] Tensor (j+2) →L[ℝ] Tensor (j+1) :=
  without_expected_type right (evalSlot (n := j))

/-- Per-row Lorentz action. -/
def perRow (j : ℕ) : LorAlg →L[ℝ] Tensor (j+1) →L[ℝ] Tensor (j+1) :=
  without_expected_type right (action j)

/-- Lie algebra action with extra covector index. -/
def oneForm (j : ℕ) : Frm LorAlg →L[ℝ] Tensor j →L[ℝ] Tensor (j+1) :=
  without_expected_type left (action j)

/-- Adjoint action. -/
def adjoint : LorAlg →L[ℝ] LorAlg →L[ℝ] LorAlg :=
  toCB LorAlg.br (by poly_fam)

variable {j : ℕ}

private lemma row_hook (D) (t : Tensor (j+1)) (a) :
    row a (hook j D t) = evalSlot (D a) t := rfl

private lemma row_perRow (m) (t : Tensor (j+1)) (a) :
    row a (perRow j m t) = action j m (row a t) := rfl

private lemma hook_e4 (t : Tensor (j+1)) :
    hook j e4 t = t :=
  row_ext fun _ => evalSlot_single ..

private lemma hook_rankOne (u v) (t : Tensor (j+1)) :
    hook j (rankOne u v) t = pack (rankOne u (evalSlot v t)) := by
  refine row_ext fun a => ?_
  rw [row_hook, rankOne_apply, map_smul, smul_apply, row_pack, rankOne_apply]

private lemma hook_actBasis (m) (t : Tensor (j+1)) :
    hook j (actBasis m) t = perRow j m t - action (j+1) m t := by
  refine row_ext fun a => ?_
  rw [map_sub, row_action, row_perRow, sub_sub_cancel]
  rfl

private lemma second_prepend (u w) (t : Tensor (j+1)) :
    second j u (prepend (j+1) w t) = prepend j w (evalSlot u t) :=
  row_ext fun a => map_smul (evalSlot u) (w a) _

private lemma perRow_prepend (m w) (t : Tensor j) :
    perRow j m (prepend j w t) = prepend j w (action j m t) :=
  row_ext fun a => map_smul (action j m) (w a) _

private lemma second_good (v) {t : Tensor (j+2)} (ht : t ∈ good (j+1)) :
    second j v t ∈ good j := by
  have h : second j v t = evalSlot v t :=
    row_ext fun a => (row_slot (good_swap ht) a v).symm
  rw [h]
  exact good_slot ht v

lemma split {z : Zone} (c : Commutant z) (fr : FrameFields z)
    [UIdx] (x : z.Loc) :
    fr.cov lor c.Z x =
      c.a x • e4 + rankOne (c.P x) (c.W x) +
      actBasis (c.skew fr x) + c.error fr x := by
  rw [add_assoc]
  change _ = _ + (actBasis (skewPart (c.remainder fr x)) + symPart (c.remainder fr x))
  rw [actBasis_skewPart_add]
  exact (add_sub_cancel _ _).symm

end Commutant

namespace Scene
section
section

open Commutant

variable (s : Scene) (c : Commutant s.d.zone)

/-- Terms whose first directional derivatives are controlled by
the lower jets, their directional derivatives, and the errors of the
covariant recurrence (also through one derivative). -/
def regular : Jet s.d.zone (Tensor s.n) :=
  let M := c.skew s.fr
  bilin (second s.m) c.Z (s.bad s.n + s.stepErr s.n) +
  c.a • s.bad s.m - bilin (action s.n) M (s.bad s.m) -
  bilin (perRow s.m) M (s.stepErr s.m) -
  bilin (oneForm s.m) (s.fr.cov adjoint M) (s.F s.m)

private def principal : Jet s.d.zone (Tensor s.n) :=
  bilin (second s.m) c.Z (s.F (s.n+1) - s.bad s.n) +
  c.a • (s.F s.n - s.bad s.m) -
  bilin (action s.n) (c.skew s.fr) (s.F s.n - s.bad s.m)

variable [UIdx] (x : s.d.zone.Loc)

private lemma principal_good : s.principal c x ∈ good s.m :=
  Submodule.sub_mem _
    (Submodule.add_mem _ (second_good _ (s.sub_bad_mem _ _))
      (Submodule.smul_mem _ _ (s.sub_bad_mem _ _)))
    (action_good _ (s.sub_bad_mem _ _))

private lemma step_eq (j) :
    s.fr.covJet (s.F j) x =
      s.F (j+1) x + prepend j (s.wt x) (s.F j x) + s.stepErr j x := by
  rw [stepErr, run_sub, run_sub, ← sub_add_eq_sub_sub]
  exact (add_sub_cancel _ _).symm

private lemma product :
    let M := c.skew s.fr
    s.fr.covJet (s.vField c) x =
      hook s.m (s.fr.cov lor c.Z x) (s.F s.n x) +
      second s.m (c.Z x) (s.fr.covJet (s.F s.n) x) -
      (oneForm s.m (s.fr.cov adjoint M x) (s.F s.m x) +
        perRow s.m (M x) (s.fr.covJet (s.F s.m) x)) := by
  intro M
  have h₁ := cov_bilin s.fr lor (action s.n) (action s.m) (evalSlot (n := s.m))
    (fun m e f => by rw [evalSlot_action, add_sub_cancel]) c.Z (s.F s.n) x
  have h₂ := cov_bilin s.fr adjoint (action s.m) (action s.m) (action s.m)
    (fun m e f => by
      rw [show adjoint m e = m.br e from rfl, action_br, sub_add_cancel])
    M (s.F s.m) x
  have h := (cov_sub s.fr (action s.m) _ _ x).trans (congrArg₂ (· - ·) h₁ h₂)
  exact h

/-- Corrected commutator identity. -/
theorem cov_vField :
    ∃ t ∈ good s.m,
      s.fr.covJet (s.vField c) x =
        t + s.regular c x +
        prepend s.m (s.wt x) (s.vField c x) +
        pack (rankOne (c.P x) (s.slot c.W x)) +
        hook s.m (c.error s.fr x) (s.F s.n x) := by
  refine ⟨_, s.principal_good c x, ?_⟩
  rw [product, c.split, step_eq, step_eq]
  simp only [principal, regular, vField, slot, run_add, run_sub, run_smul,
    run_bilin, run_ap, run_const, map_add, map_sub, map_smul, add_apply, smul_apply,
    hook_rankOne, hook_actBasis, hook_e4, second_prepend, perRow_prepend, smul_sub]
  abel

end

/-!
### Estimates for the regular terms

On improved probes, all lower jets are small. The same holds for the regular
terms. We also need their first derivatives in directions X and Y. We prove
estimates in any bounded directions, with cost controlled by the top slots
in those directions. Using the empty family also gives undifferentiated
smallness without any top-slot costs.
-/

variable {s : Scene} {p : Probe s.d.zone}

/-- Good price in a family of directions (internal vectors). -/
structure Cheap (s : Scene) (p : Probe s.d.zone) (b : Bool)
    {ι : Type*} (Z : ι → Jet s.d.zone (V 4)) : Prop where
  bd (i) : ‖Z i p.x‖ ≲ 1
  slot (i) : ‖evalSlot (Z i p.x) (s.F s.n p.x)‖ ≲{b} p.A

variable {b : Bool} {ι : Type*} {Z : ι → Jet s.d.zone (V 4)}

section

variable (h : s.Start p) (hZ : s.Cheap p b Z)
include h hZ

private lemma Cheap.F (j : ℕ) (hj : j ≤ s.m) :
    Cap (s.fr.lower ∘ Z) p.x 1 b (s.F j) p.A := by
  have hf := Rel.of_little (b := b) (h.tiny j hj)
  refine Cap.step hf fun i => cap_zero_iff.mpr (Rel.of_gap
    (h.direction (hZ.bd i) (hj.trans (Nat.le_succ _)) hf) ?_)
  obtain hj|rfl := hj.lt_or_eq
  · exact Rel.norm_bilin _ (Rel.mul_unit (hZ.bd i) (Rel.of_little (h.tiny _ hj)))
  exact hZ.slot i

private lemma Cheap.step (j : ℕ) (hj : j ≤ s.n) :
    Cap (s.fr.lower ∘ Z) p.x 1 b (s.stepErr j) p.A := by
  refine Cap.step (Rel.of_little (h.step hj)) fun i => cap_zero_iff.mpr ?_
  exact Rel.norm_eval (Rel.mul_unit' (Rel.of_little (h.jac hj)) (h.lower_bd (hZ.bd i)))

private lemma Cheap.bad (j : ℕ) (hj : j ≤ s.n) :
    Cap (s.fr.lower ∘ Z) p.x 1 b (s.bad j) p.A := by
  have f (k) (hk : k < j) := hZ.F h k (Nat.le_of_lt_succ (hk.trans_le hj))
  refine Cap.step (h.bad hj (fun k hk => (f k hk).val)) fun i => cap_zero_iff.mpr ?_
  exact h.D_bad hj (h.lower_bd (hZ.bd i))
    (fun k hk => (f k hk).val) (fun k hk => ((f k hk).D i).val)

end

lemma Cheap.shift (hZ : s.Cheap p b Z) (h : s.GeoOK p)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Jet s.d.zone E} {k : ℕ} {a : Bool} {r : Hy ℝ}
    (hf : PCap p.x (k+1) a f r) :
    Cap (s.fr.lower ∘ Z) p.x 1 a f r :=
  PCap.toCap (hf.mono (by omega)) fun i =>
    cap_zero_iff.mpr (h.lower_bd (hZ.bd i))

lemma Cheap.empty : s.Cheap p b Empty.elim := ⟨fun i => i.elim, fun i => i.elim⟩

lemma Cheap.x (h : s.Start p) (he : p.rad < 1/2) : s.Cheap p false (fun _ : Unit => s.X) :=
  ⟨fun _ => (h.X_cap he).val, fun _ => h.mixed.x he⟩

lemma Cheap.y (h : s.Start p) (he : p.rad < 1/2) : s.Cheap p false (fun _ : Unit => s.Y) :=
  ⟨fun _ => (h.Y_cap he).val, fun _ => h.mixed.y he⟩

/-- Price assumptions on the commutant data. -/
structure Bounded (s : Scene) (p : Probe s.d.zone) (c : Commutant s.d.zone) : Prop where
  Z_cap : PCap p.x 3 false c.Z 1
  a_cap : PCap p.x 2 false c.a 1
  P_cap : PCap p.x 2 false c.P 1
  W_cap : PCap p.x 2 false c.W 1

lemma GeoOK.boundedX (h : s.GeoOK p) (he : p.rad < 1/2) : s.Bounded p s.cX :=
  ⟨h.X_cap he, (h.α_cap he).mono (by decide), (h.A_cap he).mono (by decide),
    (h.Y_cap he).mono (by decide)⟩

lemma GeoOK.boundedL (h : s.GeoOK p) (he : p.rad < 1/2) : s.Bounded p s.cL :=
  ⟨h.L_cap he, Cap.zero, Cap.zero, Cap.zero⟩

namespace Bounded

variable {c : Commutant s.d.zone} (hc : s.Bounded p c)
include hc

private lemma remainder (h : s.GeoOK p) : PCap p.x 2 false (c.remainder s.fr) 1 := by
  have ha : PCap p.x 2 false (Jet.const _ e4) 1 :=
    Cap.const (bound_one_iff.mpr ⟨_, Ev.of_forall le_rfl⟩)
  unfold Commutant.remainder
  exact (h.cov_cap lor (by decide) hc.Z_cap).sub ((hc.a_cap.smul_unit ha).add
    (hc.P_cap.bilin_unit (rankOne (E := V 4)) hc.W_cap))

lemma skew (h : s.GeoOK p) : PCap p.x 2 false (c.skew s.fr) 1 :=
  (hc.remainder h).map skewPart

lemma error (h : s.GeoOK p) : PCap p.x 2 false (c.error s.fr) 1 :=
  (hc.remainder h).map symPart

lemma regular (h : s.Start p) (hZ : s.Cheap p b Z) :
    Cap (s.fr.lower ∘ Z) p.x 1 b (s.regular c) p.A := by
  have geo := h.toGeoOK
  have hs := hc.skew geo
  have hd := geo.cov_cap Commutant.adjoint (by decide) hs
  have m_le := Nat.le_succ s.m
  unfold Scene.regular
  refine Cap.sub (Cap.sub (Cap.sub (Cap.add ?_ ?_) ?_) ?_) ?_
  · exact (hZ.shift geo hc.Z_cap).bilin_unit _
      ((hZ.bad h _ le_rfl).add (hZ.step h _ le_rfl))
  · exact (hZ.shift geo hc.a_cap).smul_unit (hZ.bad h _ m_le)
  · exact (hZ.shift geo hs).bilin_unit _ (hZ.bad h _ m_le)
  · exact (hZ.shift geo hs).bilin_unit _ (hZ.step h _ m_le)
  · exact (hZ.shift geo hd).bilin_unit _ (hZ.F h _ le_rfl)

lemma regular_tiny (h : s.Start p) : ‖s.regular c p.x‖ ≺₀ p.A :=
  (hc.regular h (Cheap.empty (b := true))).val

lemma approx (h : s.Start p) :
    ‖s.vField c p.x - evalSlot (c.Z p.x) (s.F s.n p.x)‖ ≺₀ p.A := by
  simp only [vField, Scene.slot, run_sub, run_ap, run_const, sub_sub_cancel_left]
  exact Rel.norm_neg (b := true) (Rel.norm_bilin _
    (Rel.mul_unit (hc.skew h.toGeoOK).val (h.tiny _ le_rfl)))

end Bounded
end

/-! ## Mixed divergence and tapered commutant -/

/-!
### Reduction of the divergence

On bulk probes one may discard the weight derivative and all deformation
residuals in the corrected commutator and current identities, even pairing
two commutants without degenerate control. This uses precisely the loss
hypothesis. It does **not** yet discard regular errors.
-/

section

/-- A convenient envelope for pairing arbitrary commutants. -/
def size (s : Scene) (p : Probe s.d.zone) : Hy ℝ :=
  ‖s.F s.n p.x‖ + ‖s.F s.m p.x‖

/-- Leading terms from differentiating one side. -/
def feed (s : Scene) (c d : Commutant s.d.zone) [UIdx] (x : s.d.zone.Loc) : ℝ :=
  source s.m (s.L x) (s.regular c x) (s.vField d x) +
  bel s.m (s.L x) (c.P x) (s.L x) (s.slot c.W x) (s.vField d x)

structure Allowed (s : Scene) (p : Probe s.d.zone) (c : Commutant s.d.zone) : Prop
    extends s.Bounded p c where
  loss : s.Loss p ‖c.error s.fr p.x‖

variable {s : Scene} {p : Probe s.d.zone}

lemma top_le_size : ‖s.F s.n p.x‖ ≲ s.size p :=
  Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (le_add_of_nonneg_right (norm_nonneg _)))

lemma Bounded.le_size {c : Commutant s.d.zone} (hc : s.Bounded p c) (h : s.GeoOK p) :
    ‖s.vField c p.x‖ ≲ s.size p := by
  have hm : ‖s.F s.m p.x‖ ≲ s.size p :=
    Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
      (le_add_of_nonneg_left (norm_nonneg _)))
  simp only [vField, slot, run_sub, run_ap, run_const]
  exact Rel.norm_sub (b := false) (Rel.norm_bilin _ (Rel.mul_unit hc.Z_cap.val top_le_size))
    (Rel.norm_bilin _ (Rel.mul_unit (hc.skew h).val hm))

lemma Start.size_sq {e : Hy ℝ} (h : s.Start p) (hb : e ≲ 1) (hl : s.Loss p e) :
    e * s.size p * s.size p ≺₀ p.A ^ 2 := by
  simp only [mul_assoc]
  rcases bound_total ‖s.F s.n p.x‖ ‖s.F s.m p.x‖ with hnm|hmn
  · have ht : s.size p ≺₀ p.A :=
      (hnm.add .rfl).trans_little (h.tiny s.m le_rfl)
    simp only [sq]
    exact Rel.mul_unit (b := true) hb (ht.mul ht)
  · have ht : s.size p ≲ ‖s.F s.n p.x‖ := Bound.rfl.add hmn
    simp only [← sq]
    exact (Bound.rfl.mul (ht.pow 2)).trans_little hl

lemma GeoOK.source_bd (h : s.GeoOK p) (he : p.rad < 1/2) :
    ‖source s.m (s.L p.x)‖ ≲ 1 :=
  ((h.L_cap he).smooth (source_smooth s.m)).val

lemma GeoOK.strain_bd (h : s.GeoOK p) (he : p.rad < 1/2) :
    ‖strain s.m (s.L p.x)‖ ≲ 1 :=
  ((h.L_cap he).smooth (strain_smooth s.m)).val

lemma pair_est {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Hy (E →L[ℝ] F →L[ℝ] ℝ)} {x : Hy E} {y : Hy F} {b b' : Bool} {u v : Hy ℝ}
    (hB : ‖B‖ ≲ 1) (hx : ‖x‖ ≲{b} u) (hy : ‖y‖ ≲{b'} v) :
    B x y ≲{b || b'} u * v :=
  Rel.pre (abs_same _).2
    (Rel.norm_eval (Rel.mul (Rel.norm_eval (Rel.mul_unit hB hx)) hy))

private lemma source_loss {e : Hy ℝ} {H : Hy (Tensor s.n)} {v : Hy (Tensor s.m)}
    (h : s.Start p) (he : p.rad < 1/2)
    (hb : e ≲ 1) (hl : s.Loss p e) (hH : ‖H‖ ≲ e * s.size p) (hv : ‖v‖ ≲ s.size p) :
    source s.m (s.L p.x) H v ≺₀ p.A ^ 2 :=
  Bound.trans_little
    (pair_est (b := false) (b' := false) (h.source_bd he) hH hv)
    (h.size_sq hb hl)

namespace Bulk

lemma allowedX (h : s.Bulk p) (he : p.rad < 1/2) : s.Allowed p s.cX :=
  ⟨h.boundedX he, h.X_loss he⟩

lemma allowedL (h : s.Bulk p) (he : p.rad < 1/2) : s.Allowed p s.cL :=
  ⟨h.boundedL he, h.L_loss he⟩

variable {c d : Commutant s.d.zone}

private lemma source_eq [UIdx] (x : s.d.zone.Loc) :
    source s.m (s.L x) (s.fr.covJet (s.vField c) x) (s.vField d x) - s.feed c d x =
      source s.m (s.L x) (prepend s.m (s.wt x) (s.vField c x)) (s.vField d x) +
      source s.m (s.L x) (Commutant.hook s.m (c.error s.fr x) (s.F s.n x)) (s.vField d x) := by
  obtain ⟨t, ht, ht'⟩ := s.cov_vField c x
  rw [ht']
  simp only [map_add, add_apply, source_good _ ht, zero_add, source_rankOne, feed]
  abel

variable (h : s.Bulk p) (he : p.rad < 1/2) (hc : s.Allowed p c) (hd : s.Allowed p d)
include h he hc hd

private lemma source_reduction :
    source s.m (s.L p.x) (s.fr.covJet (s.vField c) p.x) (s.vField d p.x) -
      s.feed c d p.x ≺₀ p.A ^ 2 := by
  simp only [source_eq]
  have vg := hd.le_size h.toGeoOK
  exact Little.add
    (source_loss h.toStart he h.wt_bd h.wt_loss
      (Rel.norm_bilin (b := false) _ (Bound.rfl.mul (hc.le_size h.toGeoOK))) vg)
    (source_loss h.toStart he (hc.error h.toGeoOK).val hc.loss
      (Rel.norm_bilin (b := false) _ (Bound.rfl.mul top_le_size)) vg)

private lemma strain_reduction :
    strain s.m (s.L p.x) (s.cL.error s.fr p.x) (s.vField c p.x) (s.vField d p.x) ≺₀ p.A ^ 2 := by
  apply Bound.trans_little _ (h.size_sq ((h.boundedL he).error h.toGeoOK).val (h.L_loss he))
  apply (abs_same _).2.trans
  exact Rel.norm_eval (b := false) (Bound.mul
    (Rel.norm_eval (b := false) (Bound.mul
      (Rel.norm_eval (b := false) (Rel.mul_unit (h.strain_bd he) Bound.rfl))
      (hc.le_size h.toGeoOK)))
    (hd.le_size h.toGeoOK))

omit h he hc hd in
private lemma l_strain [UIdx] (x : s.d.zone.Loc) :
    symPart (s.fr.cov lor s.L x) = s.cL.error s.fr x := by
  change _ = symPart (s.fr.cov lor s.L x - ((0 : ℝ) • e4 + rankOne (E := V 4) 0 0))
  rw [zero_smul, map_zero, zero_add, sub_zero]

/-- Mixed-current formula for two commutants. Only regular and rank-one terms
are retained. -/
theorem div_reduction :
    (s.fr.current s.L (s.vField c) (s.vField d)).div p.x -
      s.fr.dens p.x * (s.feed c d p.x + s.feed d c p.x) ≺₀ p.A ^ 2 := by
  simp only [h.valid.div_current, l_strain, ← mul_sub]
  apply Rel.mul_unit (b := true)
    ((abs_same _).2.trans h.dens_cap.val)
  have aux (a b c d e : ℝ) : a + b + c - (d + e) = (a - d) + (b - e) + c := by abel
  simp only [aux]
  exact Little.add
    ((h.source_reduction he hc hd).add (h.source_reduction he hd hc))
    (Rel.mul_unit (b := true) (.const _) (h.strain_reduction he hc hd))

end Bulk

/-! #### Time current -/

def timeError (s : Scene) : Jet s.d.zone (Tensor s.m →L[ℝ] ℝ) :=
  let R := (s.L.post (source s.m) (fun _ => (source_smooth s.m).contDiffAt)).ap
    (s.regular s.cL)
  s.fr.dens • (R + R)

lemma Cheap.timeError_cap (h : s.Start p) (he : p.rad < 1/2)
    {ι : Type*} {Z : ι → Jet s.d.zone (V 4)} {b : Bool} (hZ : s.Cheap p b Z) :
    Cap (s.fr.lower ∘ Z) p.x 1 b s.timeError p.A := by
  unfold timeError
  have hR := (hZ.shift h.toGeoOK ((h.L_cap he).smooth (source_smooth s.m))).ap_unit
    ((h.boundedL he).regular h hZ)
  exact (hZ.shift h.toGeoOK h.dens_cap).smul_unit (hR.add hR)

lemma Start.timeError_est (h : s.Start p) (he : p.rad < 1/2) :
    ‖s.timeError p.x‖ ≺₀ p.A ∧
    ‖(s.κinv • s.timeError) p.x‖ ≺₀ p.A ∧
    ‖D (s.fr.lower s.X) (s.κinv • s.timeError) p.x‖ ≲ p.A ∧
    ‖D (s.fr.lower s.Y) (s.κinv • s.timeError) p.x‖ ≲ p.A := by
  have aux {ι : Type} {Z : ι → Jet s.d.zone (V 4)} {b : Bool}
      (hz : s.Cheap p b Z) :
      Cap (s.fr.lower ∘ Z) p.x 1 b (s.κinv • s.timeError) p.A :=
    (hz.shift h.toGeoOK (h.κinv_cap he)).smul_unit (hz.timeError_cap h he)
  have hemp : s.Cheap p true Empty.elim := .empty
  exact ⟨(hemp.timeError_cap h he).val, (aux hemp).val,
    ((aux (.x h he)).D ()).val, ((aux (.y h he)).D ()).val⟩

lemma Bulk.timeError_div (h : s.Bulk p) (he : p.rad < 1/2) :
    s.Jtime.div p.x - s.timeError p.x (s.VL p.x) ≺₀ p.A ^ 2 := by
  have h' := h.div_reduction he (h.allowedL he) (h.allowedL he)
  have z [UIdx] (x : s.d.zone.Loc) : s.cL.P x = 0 := rfl
  simp only [feed, z, map_zero, zero_apply, add_zero] at h'
  simp only [timeError, run_smul, run_add, run_ap, run_post, smul_apply, add_apply, smul_eq_mul]
  exact h'

end

/-!
### Mixed currents

On exterior improved probes, consider the mixed current of X with a
modulated Y. In the limit this Y commutant is multiplied by χ, but
its deformation uses η (for the taper below it will be χ³). We
compute divergences by taking leading coefficients and using the
previous reduction formula.
-/

section

structure PairLead (s : Scene) (p : Probe s.d.zone) (x y : Tensor s.m) : Prop extends s.Site p where
  slotX : Lead (s.slot s.X p.x) p.A x
  slotY : Lead (s.slot s.Y p.x) p.A y

variable {s : Scene} {p : Probe s.d.zone} {x y : Tensor s.m}

lemma Start.pair (h : s.Start p) (he : p.rad < 1/2) :
    ∃ x y, PairLead s p x y := by
  obtain ⟨x,hx⟩ := Lead.exists p.pos (h.mixed.x he)
  obtain ⟨y,hy⟩ := Lead.exists p.pos (h.mixed.y he)
  exact ⟨x,y,⟨h,he⟩,hx,hy⟩

lemma Bounded.lead (h : s.Start p) {c} (hc : s.Bounded p c)
    (hx : Lead (s.slot c.Z p.x) p.A x) :
    Lead (s.vField c p.x) p.A x :=
  hx.congr_little (Rel.gap_symm (b := true) (hc.approx h))

namespace PairLead

variable (h : PairLead s p x y)
include h

lemma vx : Lead (s.vField s.cX p.x) p.A x :=
  (h.toStart.boundedX h.ext).lead h.toStart h.slotX

lemma heat_x :
    Lead (s.heatX p.x) (p.A^2) (term p.pole (Geo.Bi 0 p.pole) x x) :=
  h.term_lead h.slotX h.slotX (h.B_lim h.ext)

lemma heat_y :
    Lead (s.heatY p.x) (p.A^2) (term p.pole (Geo.Ai 0 p.pole) y y) :=
  h.term_lead h.slotY h.slotY (h.A_lim h.ext)

/-- Coercivity of bulk gain (allowing two different positive coefficients). -/
lemma coercive {a b : Hy ℝ} {a' b' : ℝ} (ha : Lead a 1 a') (hb : Lead b 1 b')
    (pa : 0 < a') (pb : 0 < b') :
    let g : Hy ℝ := a * s.heatY p.x + b * s.heatX p.x
    Lower g (p.A^2) ∧ (g ≺₀ p.A^2 → s.Mixed p true) := by
  intro g
  have lead := (ha.mul1 h.heat_y).add (hb.mul1 h.heat_x)
  have e := h.toStart.outside h.ext
  obtain ⟨ya,yz⟩ := h.term_strict e.timelike_A y
  obtain ⟨xa,xz⟩ := h.term_strict e.timelike_B x
  have ia := mul_nonneg pa.le ya
  have ib := mul_nonneg pb.le xa
  refine ⟨lead.lower (add_nonneg ia ib), fun hz => ?_⟩
  obtain ⟨hy,hx⟩ := (add_eq_zero_iff_of_nonneg ia ib).mp (lead.eq_zero_real hz)
  obtain rfl := yz ((mul_eq_zero.mp hy).resolve_left pa.ne')
  obtain rfl := xz ((mul_eq_zero.mp hx).resolve_left pb.ne')
  exact ⟨fun _ => h.slotX.little, fun _ => h.slotY.little⟩

private lemma lead_feed {c d} (hc : s.Bounded p c) {A u v}
    (hA : Lead (c.P p.x) 1 A)
    (hu : Lead (s.slot c.W p.x) p.A u)
    (hv : Lead (s.vField d p.x) p.A v) :
    Lead (s.fr.dens p.x * s.feed c d p.x) (p.A^2) (term p.pole A u v) := by
  have hz := Lead.of_little p.pos (hc.regular_tiny h.toStart)
  have l := lead_one.mpr (h.L_lim h.ext)
  have hB := l.map (source_smooth s.m).continuous.continuousAt
  have h0 := (lead_one.mpr h.dens_lim).mul1 ((hB.ap1 hz).apSq hv)
  simp only [feed, mul_add]
  simpa only [map_zero, zero_apply, zero_add, mul_zero] using
    h0.add (h.term_lead hu hv (lead_one.mp hA))

end PairLead

lemma Site.bulk_gain (h : s.Site p) :
    Lower (s.gain p.x) (p.A^2) ∧ (s.gain p.x ≺₀ p.A^2 → s.Mixed p true) := by
  obtain ⟨_,_,hp⟩ := h.pair h.ext
  have g := hp.coercive (Lead.const (1:ℝ)) (Lead.const (1:ℝ)) one_pos one_pos
  simp only [one_mul] at g
  exact g

end

/-!
### The tapered commutant

Multiply Y by a soft taper χ(f/δ), for fixed δ. In the
deformation this changes B by a factor χ³ to leading order; this
is the motivation for our choice of taper. The resulting divergence
computation will be used to rule out concentration at trapping.
-/

def soft (u : ℝ) : ℝ := (Real.sqrt (1 + u^2))⁻¹
def taper (d x : ℝ) : ℝ := soft (x / d)

lemma soft_pos (u) : 0 < soft u := by
  unfold soft; positivity

lemma soft_le_one (u) : soft u ≤ 1 := by
  have h : (1:ℝ) ≤ Real.sqrt (1 + u ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  exact inv_le_one_of_one_le₀ h

lemma soft_smooth : ContDiff ℝ ∞ soft :=
  ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun _ => by positivity)).inv
    (fun _ => by positivity)

lemma taper_smooth (d) : ContDiff ℝ ∞ (taper d) :=
  soft_smooth.comp (contDiff_id.div_const d)

lemma tapDer_smooth (d) : ContDiff ℝ ∞ (deriv (taper d)) :=
  ContDiff.deriv' (taper_smooth d)

lemma soft_decay (u) : |soft u * u| ≤ 1 := by
  rw [abs_mul, abs_of_pos (soft_pos u)]
  unfold soft
  rw [inv_mul_le_one₀ (by positivity)]
  exact Real.abs_le_sqrt (le_add_of_nonneg_left zero_le_one)

private lemma soft_deriv (u : ℝ) :
    HasDerivAt soft (-(soft u ^ 3 * u)) u := by
  have h := (((hasDerivAt_id' u).pow 2).const_add (1 : ℝ)).sqrt
    (show 1 + u ^ 2 ≠ 0 by positivity)
  convert! h.inv (show Real.sqrt (1 + u ^ 2) ≠ 0 by positivity) using 1
  simp only [soft, Pi.pow_apply]
  field_simp
  ring

lemma taper_ode (d x) :
    taper d x + deriv (taper d) x * x = taper d x ^ 3 := by
  have h : HasDerivAt (taper d) _ x :=
    (soft_deriv _).comp x ((hasDerivAt_id' x).div_const d)
  rw [h.deriv]
  unfold taper
  rw [mul_assoc, one_div, inv_mul_eq_div]
  generalize x / d = u
  unfold soft
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]

def chi (s : Scene) (δ : Hy ℝ) : Jet s.d.zone ℝ :=
  s.f.post (taper δ) (fun _ => (taper_smooth δ).contDiffAt)

def eta (s : Scene) (δ : Hy ℝ) : Jet s.d.zone ℝ :=
  (s.chi δ).post (· ^ 3) (fun _ => (contDiff_id.pow 3).contDiffAt)

def chi' (s : Scene) (d : ℝ) : Jet s.d.zone ℝ :=
  s.f.post (deriv (taper d)) (fun _ => (tapDer_smooth d).contDiffAt)

def cT (s : Scene) (d : ℝ) : Commutant s.d.zone where
  Z := s.chi d • s.Y
  a := 0
  P := s.chi d • s.B + s.chi' d • s.b • s.Y
  W := s.X

private lemma jac_chi (s : Scene) (d : ℝ) [UIdx] (x : s.d.zone.Loc) (v) :
    (s.chi d).jac x v = s.chi' d x * s.f.jac x v := by
  change D (Jet.const _ v) (s.chi d) x = _
  unfold chi
  rw [D_post]
  change fderiv ℝ (taper d) (s.f x) (s.f.jac x v) = deriv (taper d) (s.f x) * _
  generalize s.f.jac x v = u
  conv_lhs => rw [show u = u • (1:ℝ) from (mul_one _).symm, map_smul]
  rw [fderiv_apply_one_eq_deriv, smul_eq_mul, mul_comm]

private lemma mdot_grad_f (s : Scene) [UIdx] (x : s.d.zone.Loc) (v) :
    mdot (s.fr.grad s.f x) v = s.f.jac x (s.fr.e x *ᵥ v) := by
  rw [FrameFields.run_grad, mdot_grad, dotProduct_comm, ← evalFrm_parts]
  rfl

private lemma cov_chi (s : Scene) (d : ℝ) [UIdx] (x : s.d.zone.Loc) :
    s.fr.cov lor (s.cT d).Z x =
      s.chi d x • s.fr.cov lor s.Y x +
      s.chi' d x • rankOne (s.fr.grad s.f x) (s.Y x) := by
  have hz : (s.cT d).Z x = s.chi d x • s.Y x := rfl
  have hj (v) : (s.cT d).Z.jac x v =
      (s.chi d).jac x v • s.Y x + s.chi d x • s.Y.jac x v := by
    change D (Jet.const _ v) (s.chi d • s.Y) x = _
    rw [D_smul]; rfl
  have ext {u v : Frm (V 4)} (h : ∀ a, evalFrm a u = evalFrm a v) : u = v :=
    funext fun i => by rw [← evalFrm_e4 i u, ← evalFrm_e4 i v, h]
  refine ext fun _ => ?_
  simp only [map_add, map_smul, FrameFields.eval_cov, evalFrm_rankOne, mdot_grad_f, hj,
    jac_chi, hz, smul_add, mul_smul]
  abel

private lemma error_chi (s : Scene) (d : ℝ) [UIdx] (x : s.d.zone.Loc) :
    (s.cT d).error s.fr x =
      s.chi d x • s.cY.error s.fr x +
      s.chi' d x • symPart (rankOne (s.fr.grad s.f x - s.b x • s.X x) (s.Y x)) := by
  change symPart (s.fr.cov lor (s.cT d).Z x - ((0:ℝ) • e4 +
      rankOne (s.chi d x • s.B x + s.chi' d x • s.b x • s.Y x) (s.X x))) =
    _ • symPart (s.fr.cov lor s.Y x - ((0:ℝ) • e4 + rankOne (s.B x) (s.X x))) + _
  rw [cov_chi]
  simp only [zero_smul, zero_add, map_sub, map_add, map_smul, add_apply, sub_apply, smul_apply,
    smul_sub, symPart_rankOne_comm (s.X x) (s.Y x)]
  abel

variable {s : Scene} {p : Probe s.d.zone}

namespace GeoOK

variable (h : s.GeoOK p) (he : p.rad < 1/2)
include h he

lemma chi_cap (d : ℝ) : PCap p.x 3 false (s.chi d) 1 :=
  (h.f_cap he).smooth (taper_smooth d)

lemma chi'_cap (d : ℝ) : PCap p.x 3 false (s.chi' d) 1 :=
  (h.f_cap he).smooth (tapDer_smooth d)

lemma boundedT (d : ℝ) : s.Bounded p (s.cT d) where
  Z_cap := (h.chi_cap he d).smul_unit (h.Y_cap he)
  a_cap := Cap.zero
  P_cap := (((h.chi_cap he d).smul_unit (h.B_cap he)).add
    ((h.chi'_cap he d).smul_unit ((h.b_cap he).smul_unit (h.Y_cap he)))).mono (by decide)
  W_cap := (h.X_cap he).mono (by decide)

end GeoOK

private lemma loss_pair {a b} (ha : s.Loss p a) (hb : s.Loss p b) :
    ∃ e : Hy ℝ, s.Loss p e ∧ a ≲ e ∧ b ≲ e := by
  rcases bound_total a b with h|h
  · exact ⟨_, hb, h, .rfl⟩
  · exact ⟨_, ha, .rfl, h⟩

lemma Bulk.allowedT (h : s.Bulk p) (he : p.rad < 1/2) (d : ℝ) :
    s.Allowed p (s.cT d) := by
  obtain ⟨e,loss,hy,hg⟩ := loss_pair (h.Y_loss he) (h.grad_loss he)
  have hc : ‖(s.cT d).error s.fr p.x‖ ≲ e := by
    simp only [error_chi]
    exact Rel.norm_add (b := false)
      (Rel.norm_smul (Rel.mul_unit (h.chi_cap he d).val hy))
      (Rel.norm_smul (Rel.mul_unit (h.chi'_cap he d).val
        (Rel.norm_map _ (Rel.norm_bilin _ (Rel.mul_unit' hg (h.Y_cap he).val)))))
  exact ⟨h.boundedT he d, (hc.mul .rfl).trans_little loss⟩

lemma eta_lead {δ : Hy ℝ} {c}
    (h : Lead (s.chi δ p.x) 1 c) : Lead (s.eta δ p.x) 1 (c^3) :=
  h.map (continuous_id.pow 3).continuousAt

def tapered (s : Scene) (d : ℝ) : Jet s.d.zone (V 4) :=
  s.fr.current s.L (s.vField s.cX) (s.vField (s.cT d))

def taperedGain (s : Scene) (δ : Hy ℝ) : Jet s.d.zone ℝ :=
  s.chi δ * s.heatY + s.eta δ * s.heatX

namespace PairLead

variable {x y : Tensor s.m} (h : s.PairLead p x y)
include h

lemma f_lead : Lead (s.f p.x) 1 (Geo.f 0 p.pole) :=
  lead_one.mpr (h.toStart.f_lim h.ext)

lemma y_lead : Lead (s.Y p.x) 1 (Geo.Yi 0 p.pole) :=
  lead_one.mpr (h.toStart.Y_lim h.ext)

lemma taper_lead (d : ℝ) :
    Lead (s.chi d p.x) 1 (taper d (Geo.f 0 p.pole)) :=
  h.f_lead.map (taper_smooth d).continuous.continuousAt

lemma p_lead (d : ℝ) :
    Lead ((s.cT d).P p.x) 1 (taper d (Geo.f 0 p.pole) ^ 3 • Geo.Bi 0 p.pole) := by
  have hl := h.f_lead.map (tapDer_smooth d).continuous.continuousAt
  have hb := lead_one.mpr (h.toStart.b_lim h.ext)
  have ht := ((h.taper_lead d).smul1 (lead_one.mpr (h.B_lim h.ext))).add (hl.smul1 (hb.smul1 h.y_lead))
  rw [← taper_ode, add_smul, mul_smul]
  have heq : Geo.f 0 p.pole • Geo.Bi 0 p.pole = Geo.b 0 p.pole • Geo.Yi 0 p.pole := by
    rw [Geo.Bi_eq, Geo.Yi_zero, smul_comm]
  rw [heq]
  exact ht

lemma vt (d : ℝ) :
    Lead (s.vField (s.cT d) p.x) p.A (taper d (Geo.f 0 p.pole) • y) := by
  apply (h.toStart.boundedT h.ext d).lead h.toStart
  refine ((h.taper_lead d).smul1 h.slotY).congr (.of_forall ?_)
  intro i
  change _ = evalSlot (s.chi d p.x • s.Y p.x) _
  rw [map_smul, smul_apply]; rfl

lemma tapered_div (hb : s.Bulk p) (d : ℝ) :
    (s.tapered d).div p.x - s.taperedGain d p.x ≺₀ p.A ^ 2 := by
  have hx := hb.allowedX h.ext
  have ht := hb.allowedT h.ext d
  have lef := (h.lead_feed hx.toBounded (lead_one.mpr (h.A_lim h.ext)) h.slotY (h.vt d)).add
    (h.lead_feed ht.toBounded (h.p_lead d) h.slotX h.vx)
  have rig := ((h.taper_lead d).mul1 h.heat_y).add ((eta_lead (h.taper_lead d)).mul1 h.heat_x)
  simp only [← mul_add] at lef
  apply (lef.congr_little_real ?_).sub_little_real rig
  · simp only [term, map_smul, smul_apply, smul_eq_mul]
    ring
  · simpa only [tapered, neg_sub] using
      (neg_same _).1.trans_little (hb.div_reduction h.ext hx ht)

end PairLead

def fluxCoeff (s : Scene) (p : Probe s.d.zone) (x v : Tensor s.m) : V 4 :=
  fun i => term p.pole (grad (Geo.e 0 p.pole) (e4 i)) x v

lemma fluxCoeff_smul (x y : Tensor s.m) (c : ℝ) :
    s.fluxCoeff p x (c • y) = c • s.fluxCoeff p x y := by
  funext i
  simp only [fluxCoeff, term, Pi.smul_apply, map_smul, smul_eq_mul]
  ring

lemma fluxCoeff_zero (x : Tensor s.m) : s.fluxCoeff p x 0 = 0 := by
  simpa only [zero_smul] using fluxCoeff_smul (p := p) x x 0

namespace PairLead

variable {x y : Tensor s.m} (h : s.PairLead p x y)
include h

lemma flux_lead {U V : Jet s.d.zone (Tensor s.m)} {u v}
    (hu : Lead (U p.x) p.A u) (hv : Lead (V p.x) p.A v) :
    Lead (s.fr.current s.L U V p.x) (p.A ^ 2) (s.fluxCoeff p u v) := by
  refine Lead.pi (p.pos.mono fun a => pow_pos a _) fun i => ?_

  refine (h.term_lead hu hv (((Near.const gradL).clm_apply h.e_lim).clm_apply
    (Near.const (e4 i)))).congr (.of_forall ?_)
  intro
  change _ * bel _ _ (grad _ _) _ _ _ = _
  rw [← FrameFields.run_current_dot, e4, dotProduct_single, mul_one]

lemma chi_J {δ : Hy ℝ} {c} (hc : Lead (s.chi δ p.x) 1 c) :
    Lead (s.chi δ p.x • s.Jxy p.x) (p.A ^ 2) (c • s.fluxCoeff p x y) :=
  hc.smul1 (h.flux_lead h.slotX h.slotY)

lemma tapered_gap (d : ℝ) :
    ‖s.tapered d p.x - s.chi d p.x • s.Jxy p.x‖ ≺₀ p.A ^ 2 :=
  (h.flux_lead h.vx (h.vt d)).sub_little (h.chi_J (h.taper_lead d)) (fluxCoeff_smul ..)

end PairLead
end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C
