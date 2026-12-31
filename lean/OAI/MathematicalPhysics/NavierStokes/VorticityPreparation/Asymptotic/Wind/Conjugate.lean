module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull

/-!
# Similarity conjugation of plays

Here (and likewise for idle and affine time changes) we discharge
the part of the playback API needing harmonic polynomial theory.
In particular the commands as abstractly defined can be written as
a composition of scale and rotation actions on jets.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates
open scoped Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Play

open Set Metric Filter
open scoped Topology FastCol

variable [Scale] {P Q : Play} {W ε T L : ℝ}

namespace Conjugation

open VJet

/-- Underlying dilation and rotation (the dilation `r` will have sharp norm 1). -/
def d (k : O2) (r : 𝓡) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := r • k.act

lemma d_mul (k l : O2) (r s : 𝓡) (x) : d (k * l) (r * s) x = d k r (d l s x) := by
  change (r * s) • (k * l).act x = r • k.act (s • l.act x)
  rw [O2.mul_act, mul_smul, map_smul]

lemma d_one (x) : d 1 1 x = x := by simp [d]

variable (k : O2) {r : 𝓡} (hr : ‖r‖ = 1)
include hr

lemma norm_d (x) : ‖d k r x‖ = ‖x‖ := by simp [d, norm_smul, hr]
lemma norm_di (x) : ‖d k⁻¹ r⁻¹ x‖ = ‖x‖ := norm_d _ (by simp [hr]) x

lemma nonzero : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)

lemma cancel (x) : d k r (d k⁻¹ r⁻¹ x) = x := by
  rw [← d_mul, mul_inv_cancel, mul_inv_cancel₀ (nonzero hr), d_one]

lemma cancel' (x) : d k⁻¹ r⁻¹ (d k r x) = x := by
  rw [← d_mul, inv_mul_cancel, inv_mul_cancel₀ (nonzero hr), d_one]

lemma maps {f t x} (h : Maps T L f t (d k⁻¹ r⁻¹ x)) :
    Maps T L (fun s y => d k r (f s (d k⁻¹ r⁻¹ y))) t x :=
  fun _ hp hl _ _ hu hv =>
    (h hp hl hu (hv.map_unit _ (fun y => (norm_di k hr y).le))).map_unit _
      (fun y => (norm_d k hr y).le)

omit hr in
public lemma twist_proper (b : 𝓡) (x : AsymptoticVector3) :
    AsymptoticSynthesis.twist b x = (O2.proper (b * (x ⬝ᵥ x) / (2 * cpi))).act x := by
  rw [O2.act_apply, O2.act2_apply]
  simp [O2.sin, O2.cos, mul_div_cancel₀ _ (mul_ne_zero (two_ne_zero' 𝓡) cpi_ne_zero)]
  rfl

lemma twist_d (b : 𝓡) (x : AsymptoticVector3) :
    d k r (AsymptoticSynthesis.twist b (d k⁻¹ r⁻¹ x)) =
      AsymptoticSynthesis.twist (k.sign * b * r⁻¹ ^ 2) x := by
  have e : (d k⁻¹ r⁻¹ x) ⬝ᵥ (d k⁻¹ r⁻¹ x) = r⁻¹ ^ 2 * (x ⬝ᵥ x) := by
    simp [d, smul_dotProduct, dotProduct_smul, sq, mul_assoc]
  rw [twist_proper, e, twist_proper]
  change r • k.act _ = _
  rw [← O2.mul_act, O2.mul_proper, O2.mul_act,
    ← map_smul, show r • k.act (d k⁻¹ r⁻¹ x) = x from cancel k hr x]
  simp only [mul_div_assoc, mul_assoc]

omit hr

/-! ## Command transformation -/

variable {n : ℕ}

def renameLin (k : O2) (r : 𝓡) : Col (VJet n) →L[𝓡] Col (VJet n) :=
  r • (crotate k.mat).comp (cscale r⁻¹)

variable [HarmColShift] [HarmColAlgebra]

lemma norm_renameLin (hr : ‖r‖ = 1) : ‖renameLin (n := n) k r‖ ≤ 1 := by
  rw [renameLin, norm_smul, hr, one_mul]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (ProductBound.le_one
    (norm_crotate _ k.transpose_mat_mul) (norm_nonneg _)
    ((norm_cscale_le ..).trans (by simp [hr])))

variable [HarmCol]

lemma renameLin_eval (j : Col (VJet n)) (x) :
    ceval (renameLin k r j) x = d k r (ceval j (d k⁻¹ r⁻¹ x)) := by
  change ceval (r • crotate _ (cscale _ j)) x = _
  rw [ceval_smul, ceval_crotate k.transpose_mat_mul, ceval_cscale, k.transpose_mat,
    O2.mulVec_mat, O2.mulVec_mat]
  rfl

lemma eval_rename (j : Col (VJet n)) (x) :
    ceval (renameCmd k r j) x = d k r (ceval j (d k⁻¹ r⁻¹ x)) :=
  Classical.epsilon_spec (p := fun u => ∀ x, ceval u x = d k r (ceval j (d k⁻¹ r⁻¹ x)))
    ⟨_, renameLin_eval k j⟩ x

variable [HarmColRecovery]

lemma asLin : renameCmd (d := n) k r = ⇑(renameLin (n := n) k r) :=
  funext fun j => ceval_injective n (funext fun x =>
    (eval_rename k j x).trans (renameLin_eval k j x).symm)

lemma rename_zero : renameCmd (d := n) k r 0 = 0 := by rw [asLin, map_zero]

lemma rename_disc {f : 𝓡 → Col (VJet n)} {A} (h : BDisc f A) (hr : ‖r‖ = 1) :
    BDisc (fun z => renameCmd k r (f z)) A := by
  rw [asLin]
  exact (h.map _).weaken (mul_le_of_le_one_left h.nonneg (norm_renameLin k hr))

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}

lemma reno (j : Col (VJet n)) :
    renameCmd k r j = r • crotate k.mat (cscale r⁻¹ j) := by
  rw [asLin]
  rfl

open scoped Matrix.Norms.Elementwise in
lemma ni_rename {k : I → O2} {r : I → 𝓡} {j : I → Col (VJet n)}
    (hk : NearlyInternalOn k S) (hr : NearlyInternalOn r S)
      (h : ∀ i ∈ S, ‖r i‖ = 1) (hj : NearlyInternalOn j S) :
    NearlyInternalOn (fun i => renameCmd (k i) (r i) (j i)) S := by
  have mat : NearlyInternalOn (fun i => (k i).mat) S := O2.ni_mat.after hk
  simp only [reno]
  have hF := (regular_crotate n).ni
  have hG := (regular_cscale n).ni
  -- Abstract away implementations (reduce defeq costs).
  generalize (crotate (d := n)) = F at hF ⊢
  generalize (cscale (d := n)) = G at hG ⊢
  exact hr.smul (hF.after (mat.prod (hG.after
    ((hr.inv (fun i hi => nonzero (h i hi))).prod hj))))

lemma family {P : I → Play} (g : Family P (S ×ˢ univ))
    {k : I → O2} {r : I → 𝓡} (hk : NearlyInternalOn k S)
      (hr : NearlyInternalOn r S) (h : ∀ i ∈ S, ‖r i‖ = 1) :
    Family (fun i => (P i).conj (k i) (r i)) (S ×ˢ univ) := by
  apply family_signal
  have u : NearlyInternalOn id
    ((S ×ˢ (univ : Set 𝓡)) ×ˢ (univ : Set AsymptoticVector3)) := NearlyInternalOn.id
  have k' := hk.comp u.fst.fst fun _ h => h.1.1
  have r' := hr.comp u.fst.fst fun _ h => h.1.1
  have v := (r'.inv (fun _ p => nonzero (h _ p.1.1))).smul
    (NearlyInternalOn.actO2 (NearlyInternalOn.inv_o2 k') u.snd)
  have w := g.signal_eval u.fst.fst u.fst.snd v fun _ h => h.1.1
  exact (r'.smul (NearlyInternalOn.actO2 k' w.fst)).prod
    ((r'.smul (NearlyInternalOn.actO2 k' w.snd.fst)).prod
    (ni_rename k' r' (fun _ p => h _ p.1.1) w.snd.snd))

lemma good (h : P.Good W ε T L univ) (k : O2) {r : 𝓡} (hr : ‖r‖ = 1) :
    (P.conj k r).Good W ε T L univ := by
  refine good_from_family h (family (h.family_const _) (.const k) (.const r)
    (fun _ _ => hr)) ?_
  intro t
  have a := h.atAll t
  refine {
    left := ?_
    right := ?_
    norm := ?_
    det := fun x => lens_det (d k r) (d k⁻¹ r⁻¹) (F := P.f t) (x := x) (cancel k hr) (a.det _)
    ode := ?_
    twist := ?_
    on_cmd := fun _ hp => rename_disc k (a.on_cmd hp) hr
    on_f := fun hx => maps k hr (a.on_f ((norm_di k hr _).le.trans hx))
    on_b := fun hx => maps k hr (a.on_b ((norm_di k hr _).le.trans hx))
    out_f := fun hx => maps k hr (a.out_f (hx.trans_eq (norm_di k hr _).symm))
    out_b := fun hx => maps k hr (a.out_b (hx.trans_eq (norm_di k hr _).symm))
  }
  · intro x
    change d k r (P.b t (d k⁻¹ r⁻¹ (d k r (P.f t (d k⁻¹ r⁻¹ x))))) = x
    rw [cancel' k hr, a.left, cancel k hr]
  · intro x
    change d k r (P.f t (d k⁻¹ r⁻¹ (d k r (P.b t (d k⁻¹ r⁻¹ x))))) = x
    rw [cancel' k hr, a.right, cancel k hr]
  · intro x
    change max 1 ‖d k r (P.f t (d k⁻¹ r⁻¹ x))‖ = _
    rw [norm_d k hr, a.norm, norm_di k hr]
  · intro x hx
    change HasDerivAt (fun s => d k r (P.f s (d k⁻¹ r⁻¹ x)))
      (ceval (renameCmd k r (P.cmd t)) (d k r _)) _
    rw [eval_rename, cancel' k hr]
    exact (d k r).hasFDerivAt.comp_hasDerivAt t (a.ode ((norm_di k hr _).le.trans hx))
  · obtain ⟨b, hb, hb'⟩ := a.twist
    refine ⟨k.sign * b * r⁻¹ ^ 2, by simpa [norm_mul, norm_pow, hr], fun x hx hx' => ?_⟩
    change ‖d k r (P.f t (d k⁻¹ r⁻¹ x)) - _‖ ≤ _
    rw [← twist_d k hr, ← map_sub, norm_d k hr]
    exact hb' _ (by rwa [norm_di k hr]) (by rwa [norm_di k hr])

lemma time (P : Play) (k : O2) (a b r : 𝓡) :
    (P.inTime a b).conj k r = (P.conj k r).inTime a b := by
  refine Play.ext rfl rfl (funext fun t => ?_)
  change renameCmd _ _ (_ • _) = _ • renameCmd _ _ _
  rw [asLin, map_smul]

lemma one (P : Play) : P.conj 1 = P := by
  refine Play.ext ?_ ?_ (funext fun t => ceval_injective _ (funext fun x => ?_))
  · simp [conj]
  · simp [conj]
  · change ceval (renameCmd _ _ _) x = _
    rw [eval_rename, inv_one, inv_one, d_one, d_one]

lemma mul (P : Play) (g k : O2) (r s : 𝓡) :
    (P.conj g r).conj k s = P.conj (k * g) (s * r) := by
  have e (f : AsymptoticVector3 → AsymptoticVector3) (x) :
      d k s (d g r (f (d g⁻¹ r⁻¹ (d k⁻¹ s⁻¹ x)))) =
      d (k * g) (s * r) (f (d (k * g)⁻¹ (s * r)⁻¹ x)) := by
    rw [d_mul, mul_inv_rev, mul_inv_rev, d_mul]
  refine Play.ext (funext fun t => funext (e (P.f t))) (funext fun t => funext (e (P.b t)))
    (funext fun t => ceval_injective _ (funext fun x => ?_))
  change ceval (renameCmd _ _ (renameCmd _ _ _)) x = ceval (renameCmd _ _ _) x
  rw [eval_rename, eval_rename, eval_rename, e]

end Conjugation

/-! ## Idle and affine time changes -/

lemma maps_id (t) (x) (hl : L ≤ 1) : Maps T L (fun _ => id) t x :=
  fun _ hd _ _ _ _ h => h.mono (mul_le_of_le_one_left hd.le hl)

lemma idle_law [VJet.ColFunctions] (w : 1 ≤ W) (e : 0 ≤ ε) (hp : 0 < T) (hl : T ≤ 1) :
    idle.Good W ε T 1 univ where
  workspace := w
  error := e
  time_pos := hp
  space_pos := zero_lt_one
  time_le := hl
  space_le := le_rfl
  ni_cmd := NearlyInternalOn.const 0
  ni_f := NearlyInternalOn.id.snd
  ni_b := NearlyInternalOn.id.snd
  at' t _ := {
    left := fun _ => rfl
    right := fun _ => rfl
    norm := fun _ => rfl
    det := fun _ => by simp [idle, jacobianWithin_id]
    ode := fun {x} _ => by simpa [idle] using hasDerivAt_const t x
    twist := ⟨0, by simp, fun x _ _ => by simpa [idle, Conjugation.twist_proper]⟩
    on_cmd := fun _ _ => (BDisc.const 0).weaken (by simpa using hp.le)
    on_f := fun _ => maps_id _ _ le_rfl
    on_b := fun _ => maps_id _ _ le_rfl
    out_f := fun _ => maps_id _ _ hl
    out_b := fun _ => maps_id _ _ hl
  }

lemma Maps.in_affine {f a b t x} (h : Maps T L f (a + b * t) x)
    {r l} (hb : ‖b‖ * r ≤ T) (hl : l ≤ L) :
    Maps r l (fun t => f (a + b * t)) t x := by
  intro d hd hd' p q hp hq
  refine h hd hd' (((hp.const_mul b).const_add a).mono ?_)
    (hq.mono (mul_le_mul_of_nonneg_right hl hd.le))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb hd.le

lemma inTime_law [VJet.ColFunctions] (h : P.Good W ε T L univ)
    (a : 𝓡) {b : 𝓡} {r} (hp : 0 < r) (hr : r ≤ T) (hb : ‖b‖ * r ≤ T) :
    (P.inTime a b).Good W ε r L univ := by
  refine good_from_family (h.time hp hr)
    (family_inTime (h.family_const _) (.const a) (.const b)) ?_
  intro t
  have s := h.atAll (a + b * t)
  refine { s with
    on_f := fun hx => (s.on_f hx).in_affine hb le_rfl
    out_f := fun hx => (s.out_f hx).in_affine hb hr
    out_b := fun hx => (s.out_b hx).in_affine hb hr
    on_b := fun hx => (s.on_b hx).in_affine
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb h.space_pos.le) le_rfl
    on_cmd := ?_
    ode := ?_ }
  · intro x hx
    dsimp only [inTime]
    rw [VJet.ceval_smul]
    have d : HasDerivAt (fun u => a + b * u) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    exact (s.ode hx).scomp t d
  · intro p g
    refine ((s.on_cmd (((g.const_mul b).const_add a).mono hb)).const_smul b).weaken ?_
    rw [← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ h.time_pos hp).mpr (by rwa [one_mul])

end VorticityPreparation.Asymptotic.Wind.Play

end

public section
namespace VorticityPreparation.Asymptotic.Wind

open Play

theorem playAPI [HarmCol] [HarmColShift] [HarmColAlgebra] [HarmColRecovery] : Play.API where
  laws := {
    good_idle := idle_law
    inTime := inTime_law
    conj := Conjugation.good
    ceval_renameCmd k _ := Conjugation.eval_rename k
    renameCmd_zero k _ := Conjugation.rename_zero k
    conj_inTime := Conjugation.time
    conj_conj := Conjugation.mul
    conj_one := Conjugation.one
    family_conj := Conjugation.family
  }

end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
