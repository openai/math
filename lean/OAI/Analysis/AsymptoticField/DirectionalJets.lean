module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Regular
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra
import OAI.Analysis.AsymptoticField.NI
import OAI.Combinatorics.Fin.SmallCardinal
import Mathlib.Analysis.Calculus.FDeriv.Prod


open OAI.Analysis.AsymptoticField.ConormalBounds OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Estimate all positive-order derivatives; no constraint on the value.
E.g. the output constraint can itself be an anisotropic testing set. -/
structure PositiveOrderJetBound (P : Set X) (f : X → Y) (x : X) (Q : Set Y) : Prop where
  reg : RegularAt f x
  maps : ∀ vs : List X, (∀ v ∈ vs, v ∈ P) → vs ≠ [] → cds univ vs f x ∈ Q

/-! ## Basic estimates -/

section Calculus

variable {P P' : Set X} {x : X} {Q Q' : Set Y} {A B : ℝ}

section
variable {f g : X → Y}

theorem JetBound.norm (hf : JetBound P f x A) : ‖f x‖ ≤ A := hf.bound [] (by simp)

theorem JetBound.nonneg (hf : JetBound P f x A) : 0 ≤ A := (norm_nonneg _).trans hf.norm

theorem JetBound.mono (hf : JetBound P f x A) (h : A ≤ B) : JetBound P f x B :=
  ⟨hf.reg, fun vs hvs => (hf.bound vs hvs).trans h⟩

theorem JetBound.mono_set (hf : JetBound P f x A) (h : P' ⊆ P) : JetBound P' f x A :=
  ⟨hf.reg, fun vs hvs => hf.bound vs fun _ hv => h (hvs _ hv)⟩

section
open Metric
variable {r s : ℝ}

theorem JetBound.mono_ball (hf : JetBound {v | ‖v‖ ≤ s} f x A) (h : r ≤ s) :
    JetBound {v | ‖v‖ ≤ r} f x A :=
  hf.mono_set fun _ hv => le_trans hv h

theorem JetBound.to_closedBall (hf : JetBound {v | ‖v‖ ≤ r} f x A) :
    JetBound (closedBall 0 r) f x A :=
  hf.mono_set fun _ hv => mem_closedBall_zero_iff.mp hv

theorem JetBound.of_closedBall (hf : JetBound (closedBall 0 r) f x A) :
    JetBound {v | ‖v‖ ≤ r} f x A :=
  hf.mono_set fun _ hv => mem_closedBall_zero_iff.mpr hv

end

theorem JetBound.congr (hf : JetBound P f x A) (h : g =ᶠ[𝓝 x] f) : JetBound P g x A := by
  refine ⟨hf.reg.congr h, fun vs hv => ?_⟩
  rw [cds_congr_nhds h]
  exact hf.bound _ hv

theorem JetBound.cds (hf : JetBound P f x A) (vs : List X) (hvs : ∀ v ∈ vs, v ∈ P) :
    JetBound P (cds univ vs f) x A := by
  refine ⟨hf.reg.cds vs, fun ws hw => ?_⟩
  rw [← cds_append]
  exact hf.bound _ (List.forall_mem_append.mpr ⟨hw, hvs⟩)

theorem JetBound.cd (hf : JetBound P f x A) {v : X}
    (hv : v ∈ P) : JetBound P (dirDerivWithin univ v f) x A :=
  hf.cds [v] (by simpa)

theorem PositiveOrderJetBound.mono (hf : PositiveOrderJetBound P f x Q)
    (h : Q ⊆ Q') : PositiveOrderJetBound P f x Q' :=
  ⟨hf.reg, fun vs hvs hne => h (hf.maps vs hvs hne)⟩

theorem PositiveOrderJetBound.mono_set (hf : PositiveOrderJetBound P f x Q)
    (h : P' ⊆ P) : PositiveOrderJetBound P' f x Q :=
  ⟨hf.reg, fun vs hvs => hf.maps vs fun _ hv => h (hvs _ hv)⟩

theorem PositiveOrderJetBound.congr (hf : PositiveOrderJetBound P f x Q)
    (h : g =ᶠ[𝓝 x] f) : PositiveOrderJetBound P g x Q := by
  refine ⟨hf.reg.congr h, fun vs hv hn => ?_⟩
  rw [cds_congr_nhds h]
  exact hf.maps _ hv hn

theorem JetBound.map (hf : JetBound P f x A) : PositiveOrderJetBound P f x {y | ‖y‖ ≤ A} :=
  ⟨hf.reg, fun vs hvs _ => hf.bound vs hvs⟩

theorem PositiveOrderJetBound.cjet (hf : PositiveOrderJetBound P f x {y | ‖y‖ ≤ A})
    (h : ‖f x‖ ≤ A) : JetBound P f x A := by
  refine ⟨hf.reg, fun vs hv => ?_⟩
  by_cases hn : vs = []
  · subst vs; exact h
  exact hf.maps _ hv hn

theorem PositiveOrderJetBound.of_dirDerivWithin (hf : RegularAt f x)
    (hd : ∀ v ∈ P, ∀ vs : List X, (∀ w ∈ vs, w ∈ P) → cds univ vs (dirDerivWithin univ v f) x ∈ Q) :
    PositiveOrderJetBound P f x Q := by
  refine ⟨hf, fun vs hv hn => ?_⟩
  induction vs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton vs v _ =>
    rw [cds_append, cds_singleton]
    rw [List.forall_mem_append] at hv
    exact hd v (by simpa using hv.2) vs hv.1

theorem JetBound.of_dirDerivWithin (hf : RegularAt f x) (h : ‖f x‖ ≤ A)
    (hd : ∀ v ∈ P, JetBound P (AsymptoticField.dirDerivWithin univ v f) x A) : JetBound P f x A :=
  PositiveOrderJetBound.cjet (.of_dirDerivWithin hf fun v hv => (hd v hv).bound) h

theorem JetBound.bound_replicate (hf : JetBound P f x A) {v : X} (hv : v ∈ P) (n : ℕ) :
    ‖AsymptoticField.cds univ (List.replicate n v) f x‖ ≤ A :=
  hf.bound _ fun _ h => (List.mem_replicate.mp h).2.symm ▸ hv

theorem PositiveOrderJetBound.scaled_bound (hf : PositiveOrderJetBound P f x {y | ‖y‖ ≤ A}) (c : 𝓡)
    (vs : List X) (hv : ∀ v ∈ vs, c • v ∈ P) (hn : vs ≠ []) :
    ‖c‖ ^ vs.length * ‖cds univ vs f x‖ ≤ A := by
  rw [← norm_pow, ← norm_smul, ← hf.reg.cdr.cds_smul_dirs]
  exact hf.maps _ (List.forall_mem_map.mpr hv) (by simpa)

/-- Estimate arbitrary derivatives by scaling the directions into `P`. -/
theorem JetBound.scaled_bound (hf : JetBound P f x A) (c : 𝓡)
    (vs : List X) (hv : ∀ v ∈ vs, c • v ∈ P) :
    ‖c‖ ^ vs.length * ‖AsymptoticField.cds univ vs f x‖ ≤ A := by
  by_cases hn : vs = []
  · simpa only [hn, cds_nil, List.length_nil, pow_zero, one_mul] using hf.norm
  exact hf.map.scaled_bound c vs hv hn

/-- A single factor works uniformly over all such germs. -/
theorem JetBound.word_bound (hp : P ∈ 𝓝 0) (vs : List X) :
    ∃ C : ℝ, ∀ {f : X → Y} {x A}, JetBound P f x A → ‖AsymptoticField.cds univ vs f x‖ ≤ C * A := by
  obtain ⟨c, hc, h⟩ := dc_scale_word hp vs
  exact ⟨_, fun hf => (le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr hc) _)).mpr
    (hf.scaled_bound c vs (List.forall_mem_map.mp h))⟩

end

/-! ## Constants and identity -/

theorem PositiveOrderJetBound.const (c : Y) (h : 0 ∈ Q) :
    PositiveOrderJetBound P (fun _ => c) x Q := by
  refine ⟨.const c, fun vs _ hn => ?_⟩
  rw [cds_const c hn]
  exact h

theorem JetBound.const (c : Y) : JetBound P (fun _ => c) x ‖c‖ := by
  apply PositiveOrderJetBound.cjet _ le_rfl
  exact PositiveOrderJetBound.const c (show ‖(0 : Y)‖ ≤ ‖c‖ by simp)

theorem JetBound.const_of {y : Y} (h : ‖y‖ ≤ A) :
    JetBound P (fun _ => y) x A := (JetBound.const y).mono h

theorem JetBound.zero (h : 0 ≤ A) : JetBound P (fun _ => (0 : Y)) x A :=
  .const_of (norm_zero.trans_le h)

/-- Affine in tested directions. -/
theorem PositiveOrderJetBound.of_dirDerivWithin_const {f : X → Y}
    (hf : RegularAt f x) (hz : 0 ∈ P ∨ 0 ∈ Q)
    (h : ∀ v ∈ P, ∃ w ∈ Q, dirDerivWithin univ v f = fun _ => w) :
    PositiveOrderJetBound P f x Q := by
  have hz : 0 ∈ Q := by
    rcases hz with hp | hq
    · obtain ⟨w, hw, e⟩ := h 0 hp
      exact (show 0 = w by simpa [dirDerivWithin] using congrFun e x) ▸ hw
    exact hq
  refine .of_dirDerivWithin hf fun v hv vs _ => ?_
  obtain ⟨w, hw, e⟩ := h v hv
  rw [e]
  by_cases hh : vs = []
  · subst vs; exact hw
  · rwa [cds_const w hh]

theorem PositiveOrderJetBound.id (h : (0 : X) ∈ P')
    (hP : P ⊆ P') : PositiveOrderJetBound P (fun y => y) x P' :=
  of_dirDerivWithin_const .id
    (.inr h) fun v hv => ⟨v, hP hv, funext fun _ => dirDerivWithin_id_univ v⟩

theorem JetBound.id (hx : ‖x‖ ≤ A) (h : ∀ v ∈ P, ‖v‖ ≤ A) : JetBound P (fun y => y) x A := by
  apply PositiveOrderJetBound.cjet _ hx
  exact PositiveOrderJetBound.id (norm_zero.trans_le ((norm_nonneg _).trans hx)) h

open Metric

theorem PositiveOrderJetBound.refl (x : X) (h : 0 ∈ P) : PositiveOrderJetBound P (fun y => y) x P :=
  .id h .rfl

theorem PositiveOrderJetBound.id_box (x : X) (h : 0 ≤ A) :
    PositiveOrderJetBound {v | ‖v‖ ≤ A} (fun y => y) x {v | ‖v‖ ≤ A} :=
  .refl x (norm_zero.trans_le h)

theorem PositiveOrderJetBound.id_closedBall (x : X) (h : 0 ≤ A) :
    PositiveOrderJetBound (closedBall 0 A) (fun y => y) x (closedBall 0 A) :=
  .refl x (mem_closedBall_self h)

theorem JetBound.id_box (h : ‖x‖ ≤ A) : JetBound {v | ‖v‖ ≤ A} (fun y => y) x A :=
  .id h fun _ hv => hv

theorem JetBound.id_closedBall (h : ‖x‖ ≤ A) : JetBound (closedBall 0 A) (fun y => y) x A :=
  .id h fun _ => mem_closedBall_zero_iff.mp

/-- Crossing a support boundary with a uniform estimate. -/
theorem RegularAt.cjet_of_nonzero {f : X → Y} (hf : RegularAt f x) (ha : 0 ≤ A)
    (h : ∀ᶠ y in 𝓝 x, f y ≠ 0 → JetBound P f y A) : JetBound P f x A := by
  refine ⟨hf, fun vs hv => ?_⟩
  by_contra! hb
  have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
    have hc := (hf.cds vs).diff.continuousAt.norm
    filter_upwards [h, hc.eventually (lt_mem_nhds hb)] with y hy hy'
    exact of_not_not fun he => hy'.not_ge ((hy he).bound vs hv)
  exact hb.not_ge (((JetBound.zero ha).congr hz).bound vs hv)

/-! ## Postcompose with a regular continuous linear map -/

section
variable {f : X → Y}

theorem PositiveOrderJetBound.clm_regular (hf : PositiveOrderJetBound P f x Q)
    (L : Y →L[𝓡] Z) (r : Regular L)
    {R : Set Z} (h : MapsTo L Q R) : PositiveOrderJetBound P (fun y => L (f y)) x R := by
  refine ⟨(r.regAt univ_mem).comp hf.reg, fun vs hv hn => ?_⟩
  rw [hf.reg.cdr.cds_clm]
  exact h (hf.maps _ hv hn)

theorem JetBound.clm_maps (hf : JetBound P f x A) (L : Y →L[𝓡] Z) (r : Regular L)
    (h : ∀ y, ‖y‖ ≤ A → ‖L y‖ ≤ B) : JetBound P (fun y => L (f y)) x B :=
  (hf.map.clm_regular L r (fun _ hy => h _ hy)).cjet (h _ hf.norm)

theorem JetBound.clm_regular (hf : JetBound P f x A) (L : Y →L[𝓡] Z) (r : Regular L) :
    JetBound P (fun y => L (f y)) x (‖L‖ * A) :=
  hf.clm_maps L r fun y hy =>
    (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

end

section
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] {f : X → Y}

theorem PositiveOrderJetBound.clm [FiniteDimensional 𝓡 Y]
    (hf : PositiveOrderJetBound P f x Q) (L : Y →L[𝓡] Z)
    {R : Set Z} (h : MapsTo L Q R) : PositiveOrderJetBound P (fun y => L (f y)) x R :=
  hf.clm_regular L (RegularOn.id.clm L) h

theorem JetBound.clm [FiniteDimensional 𝓡 Y] (hf : JetBound P f x A) (L : Y →L[𝓡] Z) :
    JetBound P (fun y => L (f y)) x (‖L‖ * A) :=
  hf.clm_regular L (RegularOn.id.clm L)

theorem JetBound.clm_same [FiniteDimensional 𝓡 Y] (hf : JetBound P f x A)
    {L : Y →L[𝓡] Z} (hL : ‖L‖ ≤ 1) :
    JetBound P (fun y => L (f y)) x A :=
  (hf.clm L).mono (mul_le_of_le_one_left hf.nonneg hL)

end

section
variable {f : X → 𝓒}

theorem JetBound.cre (hf : JetBound P f x A) : JetBound P (fun y => cre (f y)) x A :=
  hf.clm_maps AsymptoticField.cre RegularOn.id.cre fun _ h => (norm_cre_le _).trans h

theorem JetBound.cim (hf : JetBound P f x A) : JetBound P (fun y => cim (f y)) x A :=
  hf.clm_maps AsymptoticField.cim RegularOn.id.cim fun _ h => (norm_cim_le _).trans h

theorem JetBound.star (hf : JetBound P f x A) : JetBound P (fun y => star (f y)) x A :=
  hf.clm_maps dcStarCLM RegularOn.id.star fun y h => (norm_star y).trans_le h

theorem JetBound.ofReal {f : X → 𝓡} (hf : JetBound P f x A) :
    JetBound P (fun y => (f y : 𝓒)) x A :=
  hf.clm_maps cOfRealCLM RegularOn.id.ofReal
    fun y h => (norm_algebraMap' 𝓒 y).trans_le h

end

/-! ## Product and pi -/

section
variable {R : Set Z} {f : X → Y} {g : X → Z}

theorem PositiveOrderJetBound.prod (hf : PositiveOrderJetBound P f x Q)
    (hg : PositiveOrderJetBound P g x R) :
    PositiveOrderJetBound P (fun y => (f y, g y)) x (Q ×ˢ R) := by
  refine ⟨hf.reg.prod hg.reg, fun vs hv hn => ?_⟩
  rw [hf.reg.cdr.cds_prod hg.reg.cdr]
  exact ⟨hf.maps _ hv hn, hg.maps _ hv hn⟩

theorem PositiveOrderJetBound.fst_set {f : X → Y × Z}
    {S : Set (Y × Z)} (hf : PositiveOrderJetBound P f x S)
    (h : MapsTo Prod.fst S Q) : PositiveOrderJetBound P (fun y => (f y).1) x Q :=
  hf.clm_regular (.fst ..) RegularOn.id.fst h

theorem PositiveOrderJetBound.snd_set {f : X → Z × Y}
    {S : Set (Z × Y)} (hf : PositiveOrderJetBound P f x S)
    (h : MapsTo Prod.snd S Q) : PositiveOrderJetBound P (fun y => (f y).2) x Q :=
  hf.clm_regular (.snd ..) RegularOn.id.snd h

theorem PositiveOrderJetBound.fst {f : X → Y × Z} (hf : PositiveOrderJetBound P f x (Q ×ˢ R)) :
    PositiveOrderJetBound P (fun y => (f y).1) x Q :=
  hf.fst_set fun _ h => h.1

theorem PositiveOrderJetBound.snd {f : X → Y × Z} (hf : PositiveOrderJetBound P f x (Q ×ˢ R)) :
    PositiveOrderJetBound P (fun y => (f y).2) x R :=
  hf.snd_set fun _ h => h.2

theorem JetBound.prod (hf : JetBound P f x A) (hg : JetBound P g x B) :
    JetBound P (fun y => (f y, g y)) x (max A B) := by
  have h (p : Y × Z) (hp : ‖p.1‖ ≤ A ∧ ‖p.2‖ ≤ B) : ‖p‖ ≤ max A B := max_le_max hp.1 hp.2
  exact ((hf.map.prod hg.map).mono (fun _ hp => h _ hp)).cjet (h _ ⟨hf.norm, hg.norm⟩)

theorem JetBound.prod_same {h : X → Z} (hf : JetBound P f x A) (hh : JetBound P h x A) :
    JetBound P (fun y => (f y, h y)) x A := (hf.prod hh).mono (max_self _).le

theorem JetBound.fst {f : X → Y × Z} (hf : JetBound P f x A) :
    JetBound P (fun y => (f y).1) x A :=
  hf.clm_maps (.fst ..) RegularOn.id.fst fun _ h => (norm_fst_le _).trans h

theorem JetBound.snd {f : X → Y × Z} (hf : JetBound P f x A) :
    JetBound P (fun y => (f y).2) x A :=
  hf.clm_maps (.snd ..) RegularOn.id.snd fun _ h => (norm_snd_le _).trans h

end

section
variable {ι : Type} {D : ι → Type} {D₀ : ι → ℕ → Type} [∀ j, Model (D j) (D₀ j)]
variable [Fintype ι] [∀ j, NormedAddCommGroup (D j)] [∀ j, NormedSpace 𝓡 (D j)]
variable {f : X → ∀ j, D j}

theorem PositiveOrderJetBound.pi {R : ∀ j, Set (D j)}
    (hf : ∀ j, PositiveOrderJetBound P (fun y => f y j) x (R j)) :
    PositiveOrderJetBound P (fun y j => f y j) x {p | ∀ j, p j ∈ R j} := by
  have hr : RegularAt f x := .pi fun j => (hf j).reg
  refine ⟨hr, fun vs hv hn j => ?_⟩
  rw [← hr.cdr.cds_apply]
  exact (hf j).maps _ hv hn

theorem PositiveOrderJetBound.apply {R : ∀ j, Set (D j)}
    (hf : PositiveOrderJetBound P f x {p | ∀ j, p j ∈ R j}) (j : ι) :
    PositiveOrderJetBound P (fun y => f y j) x (R j) :=
  hf.clm_regular (.proj j) (RegularOn.eval j) fun _ h => h j

theorem JetBound.pi (h : 0 ≤ A) (hf : ∀ j, JetBound P (fun y => f y j) x A) :
    JetBound P (fun y j => f y j) x A :=
  (CoAt.pi h fun j => CJet.coAt (hf j)).cjet

theorem JetBound.apply (hf : JetBound P f x A) (j : ι) : JetBound P (fun y => f y j) x A :=
  ((CJet.coAt hf).apply j).cjet

end

/-- The maximum norm on the tuple preserves the common jet bound. -/
theorem JetBound.vec3 {f g h : X → Y} (hf : JetBound P f x A) (hg : JetBound P g x A)
    (hh : JetBound P h x A) : JetBound P (fun y => ![f y, g y, h y]) x A :=
  JetBound.pi hf.nonneg (Combinatorics.Fin.cases_fin_three hf hg hh)

/-! ## Algebra

We leverage conormal estimates with the constant vector fields.
See `ConormalBounds/Algebra.lean`, which also works with finite orders,
useful e.g. to prove the reciprocal estimate by induction.
-/

section
variable [ModelVectorSpace Y Y₀] {f g : X → Y}

theorem JetBound.add (hf : JetBound P f x A) (hg : JetBound P g x B) :
    JetBound P (fun y => f y + g y) x (max A B) :=
  ((CJet.coAt hf).add (CJet.coAt hg)).cjet

theorem JetBound.neg (hf : JetBound P f x A) : JetBound P (fun y => -f y) x A :=
  (CJet.coAt hf).neg.cjet

theorem JetBound.sub (hf : JetBound P f x A) (hg : JetBound P g x B) :
    JetBound P (fun y => f y - g y) x (max A B) :=
  ((CJet.coAt hf).sub (CJet.coAt hg)).cjet

theorem JetBound.sum {ι : Type} {s : Finset ι} {F : ι → X → Y} (h : 0 ≤ A)
    (hf : ∀ i ∈ s, JetBound P (F i) x A) : JetBound P (fun y => ∑ i ∈ s, F i y) x A :=
  (CoAt.sum h fun i hi => CJet.coAt (hf i hi)).cjet

theorem JetBound.smul {r : X → 𝓡} (hr : JetBound P r x A) (hf : JetBound P f x B) :
    JetBound P (fun y => r y • f y) x (A * B) :=
  ((CJet.coAt hr).smul (CJet.coAt hf)).cjet

end

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}

theorem JetBound.mul (hf : JetBound P f x A) (hg : JetBound P g x B) :
    JetBound P (fun y => f y * g y) x (A * B) :=
  ((CJet.coAt hf).mul (CJet.coAt hg)).cjet

theorem JetBound.pow (hf : JetBound P f x A) (n : ℕ) :
    JetBound P (fun y => f y ^ n) x (A ^ n) :=
  ((CJet.coAt hf).pow n).cjet

/-- If jet cost is paid by point value, inversion just reciprocates it. -/
theorem JetBound.inv (hf : JetBound P f x A) (hne : f x ≠ 0) (h : A ≤ ‖f x‖) :
    JetBound P (fun y => (f y)⁻¹) x A⁻¹ :=
  ((CJet.coAt hf).inv hne h).cjet

theorem JetBound.div (hf : JetBound P f x A) (hg : JetBound P g x B) (hne : g x ≠ 0)
    (h : B ≤ ‖g x‖) : JetBound P (fun y => f y / g y) x (A / B) :=
  ((CJet.coAt hf).div (CJet.coAt hg) hne h).cjet

end

namespace JetBound
variable [ModelVectorSpace Y Y₀] {f g : X → Y} {a b : X → 𝓡}

theorem add_same (hf : JetBound P f x A) (hg : JetBound P g x A) :
    JetBound P (fun y => f y + g y) x A := (hf.add hg).mono (max_self _).le

theorem sub_same (hf : JetBound P f x A) (hg : JetBound P g x A) :
    JetBound P (fun y => f y - g y) x A := (hf.sub hg).mono (max_self _).le

theorem smul_one_left (ha : JetBound P a x 1) (hf : JetBound P f x A) :
    JetBound P (fun y => a y • f y) x A := (ha.smul hf).mono (one_mul _).le

theorem smul_one_right (ha : JetBound P a x A) (hf : JetBound P f x 1) :
    JetBound P (fun y => a y • f y) x A := (ha.smul hf).mono (mul_one _).le

theorem mul_one_left (ha : JetBound P a x 1) (hb : JetBound P b x A) :
    JetBound P (fun y => a y * b y) x A := (ha.mul hb).mono (one_mul _).le

theorem mul_one_right (ha : JetBound P a x A) (hb : JetBound P b x 1) :
    JetBound P (fun y => a y * b y) x A := (ha.mul hb).mono (mul_one _).le

end JetBound

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}

/-- Recover also a gain on the difference of inverses. -/
theorem JetBound.inv_diff (h : JetBound P (fun y => f y - g y) x A)
    (hf : JetBound P f x B) (hg : JetBound P g x B) (hB : 0 < B)
    (nf : ‖f x‖ = B) (ng : ‖g x‖ = B) :
    JetBound P (fun y => (f y)⁻¹ - (g y)⁻¹) x (B⁻¹ * A * B⁻¹) := by
  have a : f x ≠ 0 := norm_pos_iff.mp (nf.symm ▸ hB)
  have b : g x ≠ 0 := norm_pos_iff.mp (ng.symm ▸ hB)
  refine (((hf.inv a nf.ge).mul h.neg).mul (hg.inv b ng.ge)).congr ?_
  filter_upwards [hf.reg.diff.continuousAt.eventually_ne a,
    hg.reg.diff.continuousAt.eventually_ne b] with y a b
  rw [inv_sub_inv' a b, neg_sub]

theorem JetBound.inv_bounded (hf : JetBound P f x ‖f x‖) (hA : 0 < A) (h : A ≤ ‖f x‖) :
    JetBound P (fun y => (f y)⁻¹) x A⁻¹ :=
  (hf.inv (norm_pos_iff.mp (hA.trans_le h)) le_rfl).mono (inv_anti₀ hA h)

theorem JetBound.inv_le_unit (hf : JetBound P f x ‖f x‖) (h : 1 ≤ ‖f x‖) :
    JetBound P (fun y => (f y)⁻¹) x 1 :=
  (hf.inv_bounded one_pos h).mono inv_one.le

theorem JetBound.inv_unit (hf : JetBound P f x 1) (h : ‖f x‖ = 1) :
    JetBound P (fun y => (f y)⁻¹) x 1 :=
  (hf.mono h.ge).inv_le_unit h.ge

theorem JetBound.of_sub_one (hf : JetBound P (fun y => f y - 1) x A) (hA : A ≤ 1) :
    JetBound P f x 1 := by
  simpa only [sub_add_cancel, norm_one, max_eq_right hA] using hf.add (.const 1)

theorem JetBound.inv_sub_unit
    (hf : JetBound P (fun y => f y - g y) x A) (hA : A < 1)
    (hg : JetBound P g x 1) (ng : ‖g x‖ = 1) :
    JetBound P (fun y => (f y)⁻¹ - (g y)⁻¹) x A := by
  have hj : JetBound P f x 1 := by
    simpa only [sub_add_cancel] using (hf.mono hA.le).add_same hg
  have nf := um_eq ng (hf.norm.trans_lt hA)
  simpa using hf.inv_diff hj hg one_pos nf ng

theorem JetBound.inv_sub_one (hf : JetBound P (fun y => f y - 1) x A) (hA : A < 1) :
    JetBound P (fun y => (f y)⁻¹ - 1) x A := by
  simpa only [inv_one] using hf.inv_sub_unit hA ((JetBound.const 1).mono norm_one.le) norm_one

end

theorem norm_add_of_nonneg {x y : 𝓡} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖x + y‖ = max ‖x‖ ‖y‖ :=
  um_add_nonneg hx hy

theorem JetBound.rel_add {f g : X → 𝓡}
    (hf : JetBound P f x ‖f x‖) (hg : JetBound P g x ‖g x‖) (hf0 : 0 ≤ f x) (hg0 : 0 ≤ g x) :
    JetBound P (fun y => f y + g y) x ‖f x + g x‖ := by
  rw [norm_add_of_nonneg hf0 hg0]
  exact hf.add hg

theorem JetBound.rel_mul {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}
    (hf : JetBound P f x ‖f x‖) (hg : JetBound P g x ‖g x‖) :
    JetBound P (fun y => f y * g y) x ‖f x * g x‖ := by
  rw [norm_mul]
  exact hf.mul hg

section
variable {W : Type} {W₀ : ℕ → Type} [Model W W₀]
  [NormedAddCommGroup W] [NormedSpace 𝓡 W]
  [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
  [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]

theorem JetBound.bilinear {s : Set W} {f : W → X} {g : W → Y} {w : W} {p q : ℝ}
    (hf : JetBound s f w p) (hg : JetBound s g w q) (B : X →L[𝓡] Y →L[𝓡] Z) :
    JetBound s (fun t => B (f t) (g t)) w (‖B‖ * (p * q)) := by
  refine resolve_moving (f := f) (fun h => JetBound s h w _) (fun t => (B.flip (g t)).isLinear)
    (fun _ _ u v => u.add_same v) ?_
  intro x hx l hl
  rw [mul_left_comm ‖B‖ p q]
  refine (hf.clm_same hl).smul ((hg.clm (B x)).mono ?_)
  exact mul_le_mul_of_nonneg_right ((B.le_opNorm x).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx)) hg.nonneg

end

namespace PositiveOrderJetBound
variable {R : Set Y} {f g : X → Y} [ModelVectorSpace Y Y₀]

theorem add (hf : PositiveOrderJetBound P f x Q) (hg : PositiveOrderJetBound P g x Q')
    (h : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ R) :
    PositiveOrderJetBound P (fun y => f y + g y) x R := by
  refine ⟨hf.reg.add hg.reg, fun vs hvs hne => ?_⟩
  rw [hf.reg.cdr.cds_add hg.reg.cdr]
  exact h _ (hf.maps vs hvs hne) _ (hg.maps vs hvs hne)

theorem neg (hf : PositiveOrderJetBound P f x Q) (h : ∀ a ∈ Q, -a ∈ R) :
    PositiveOrderJetBound P (fun y => -f y) x R :=
  hf.clm_regular (-ContinuousLinearMap.id 𝓡 Y) RegularOn.id.neg fun _ hy => h _ hy

theorem sub (hf : PositiveOrderJetBound P f x Q) (hg : PositiveOrderJetBound P g x Q')
    (h : ∀ a ∈ Q, ∀ b ∈ Q', a - b ∈ R) :
    PositiveOrderJetBound P (fun y => f y - g y) x R := by
  refine ⟨hf.reg.sub hg.reg, fun vs hvs hne => ?_⟩
  rw [hf.reg.cdr.cds_sub hg.reg.cdr]
  exact h _ (hf.maps vs hvs hne) _ (hg.maps vs hvs hne)

theorem add_const (hf : PositiveOrderJetBound P f x Q) (c : Y) :
    PositiveOrderJetBound P (fun y => f y + c) x Q :=
  hf.add (const (Q := {0}) c rfl) (by rintro a ha b (rfl : b = 0); simpa)

theorem const_add (hf : PositiveOrderJetBound P f x Q) (c : Y) :
    PositiveOrderJetBound P (fun y => c + f y) x Q := by
  simpa only [add_comm _ c] using hf.add_const c

theorem sub_const (hf : PositiveOrderJetBound P f x Q) (c : Y) :
    PositiveOrderJetBound P (fun y => f y - c) x Q := by
  simpa only [sub_eq_add_neg] using hf.add_const (-c)

section
variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem of_clm (L : X →L[𝓡] Y) (h0 : 0 ∈ Q) (hL : MapsTo L P Q) :
    PositiveOrderJetBound P L x Q := by
  apply (id (mem_insert (0 : X) P) (subset_insert _ _)).clm L
  rintro y (rfl | hy)
  · simpa
  exact hL hy

theorem affine (L : X →L[𝓡] Y) (c : Y) (h0 : 0 ∈ Q) (hL : MapsTo L P Q) :
    PositiveOrderJetBound P (fun y => L y + c) x Q :=
  (of_clm L h0 hL).add_const c

end

theorem scalar_affine {t : 𝓡} {S R : Set 𝓡} (k c : 𝓡) (h0 : 0 ∈ R)
    (h : ∀ w ∈ S, k * w ∈ R) :
    PositiveOrderJetBound S (fun u => k * u + c) t R :=
  affine (k • ContinuousLinearMap.id 𝓡 𝓡) c h0 (fun w hw => h w hw)

theorem const_smul (hf : PositiveOrderJetBound P f x Q) (c : 𝓡) (h : ∀ a ∈ Q, c • a ∈ R) :
    PositiveOrderJetBound P (fun y => c • f y) x R :=
  hf.clm_regular (c • ContinuousLinearMap.id 𝓡 Y)
    ((RegularOn.const c).smul RegularOn.id) fun _ hy => h _ hy

end PositiveOrderJetBound

/-! ## Composition -/

section
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
variable {f : X → Y} {g : Y → Z}

/-- Composition of positive-order budgets: the target is required
to be closed under addition (for combining terms of the chain rule). -/
theorem PositiveOrderJetBound.comp {R : Set Z}
    (hg : PositiveOrderJetBound Q g (f x) R) (hf : PositiveOrderJetBound P f x Q)
    (h : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R) :
    PositiveOrderJetBound P (fun y => g (f y)) x R :=
  ⟨hg.reg.comp hf.reg, cds_comp_mem hf.reg hg.reg hf.maps hg.maps h⟩

theorem JetBound.comp (hg : JetBound Q g (f x) A) (hf : PositiveOrderJetBound P f x Q) :
    JetBound P (fun y => g (f y)) x A := by
  have : IsUltrametricDist Z := ModelVectorSpace.ultraDist
  exact (hg.map.comp hf (fun _ ha _ hb => um_add ha hb)).cjet hg.norm

theorem JetBound.comp_ball (hg : JetBound {v | ‖v‖ ≤ B} g (f x) A) (hf : JetBound P f x B) :
    JetBound P (fun y => g (f y)) x A :=
  hg.comp hf.map

end

theorem cjet_wave (x : 𝓡) : JetBound {v | ‖v‖ ≤ 1} wave x 1 := by
  have hr : RegularAt wave x := regular_wave.regAt univ_mem
  refine ⟨hr, fun vs hv => ?_⟩
  induction vs using List.reverseRecOn with
  | nil => exact (norm_wave x).le
  | append_singleton vs v ih =>
    have hd : dirDerivWithin univ v wave = (fun y => cI * v * wave y) := funext fun y => by
      simpa only [dirDerivWithin_id_univ] using (RegularAt.id (p := y)).cdr.dirDerivWithin_wave v
    rw [cds_append, cds_singleton, hd, hr.cdr.cds_const_mul, norm_mul, norm_mul, norm_cI,
      one_mul, norm_algebraMap']
    exact ProductBound.le_one (hv v (by simp)) (norm_nonneg _)
      (ih (List.forall_mem_append.mp hv).1)

theorem JetBound.wave {f : X → 𝓡} (hf : JetBound P f x A) (h : A ≤ 1) :
    JetBound P (fun y => wave (f y)) x 1 :=
  (cjet_wave _).comp_ball (hf.mono h)

/-! ## Affine precomposition and slices

When the change of variables is affine (or has constant derivative),
the chain rule only has one term. No closure hypotheses on the target,
nor need for zero to be a test direction. In particular we can slice.
There are also converses if the new directions cover the old ones.
-/

section
variable {S : Set Z} {R : Set (X × Y)} {y : Y}

theorem RegularAt.cds_comp_const_fderiv {g : Y → Z} {f : X → Y}
    (hg : RegularAt g (f x)) (L : X →L[𝓡] Y) (hf : ∀ y, HasFDerivAt f L y) (vs : List X) :
    AsymptoticField.cds univ vs (fun y => g (f y)) x = AsymptoticField.cds univ (vs.map L) g (f x) :=
  hg.cdr.cds_comp_linear
    (.of_forall fun y => ⟨trivial, (hf y).hasFDerivWithinAt⟩) uniqueDiffOn_univ (mem_univ x) vs

theorem RegularAt.jetNorm_of_comp_const_fderiv {g : Y → Z} {f : X → Y}
    (hg : RegularAt g (f x)) (L : X →L[𝓡] Y) (hf : ∀ y, HasFDerivAt f L y)
    (j : JetBound P (fun y => g (f y)) x A) (h : SurjOn L P Q) :
    JetBound Q g (f x) A := by
  refine ⟨hg, fun vs hv => ?_⟩
  let u := vs.map (Function.invFunOn L P)
  have e : u.map L = vs := by
    unfold u
    rw [List.map_map]
    exact (List.map_congr_left (g := _root_.id) (fun v m =>
      h.rightInvOn_invFunOn (hv v m))).trans (List.map_id _)
  rw [← e, ← hg.cds_comp_const_fderiv L hf]
  exact j.bound _ (List.forall_mem_map.mpr fun v mv => h.mapsTo_invFunOn (hv v mv))

theorem PositiveOrderJetBound.comp_const_fderiv {g : Y → Z} {f : X → Y}
    (hg : PositiveOrderJetBound Q g (f x) S) (L : X →L[𝓡] Y) (r : RegularAt f x)
    (hf : ∀ y, HasFDerivAt f L y) (h : MapsTo L P Q) :
    PositiveOrderJetBound P (fun y => g (f y)) x S := by
  refine ⟨hg.reg.comp r, fun vs hvs hne => ?_⟩
  rw [hg.reg.cds_comp_const_fderiv L hf]
  exact hg.maps _ (List.forall_mem_map.mpr fun w mw => h (hvs w mw)) (by simpa using hne)

theorem JetBound.comp_const_fderiv {g : Y → Z} {f : X → Y}
    (hg : JetBound Q g (f x) A) (L : X →L[𝓡] Y) (r : RegularAt f x)
    (hf : ∀ y, HasFDerivAt f L y) (h : MapsTo L P Q) :
    JetBound P (fun y => g (f y)) x A :=
  (hg.map.comp_const_fderiv L r hf h).cjet hg.norm

/-- Bound jets on the image cone from bounds on the pullback. -/
theorem JetBound.of_affine (a : Y) (L : X →L[𝓡] Y) {y} {f : Y → Z} (e : a + L x = y)
    (r : RegularAt f y) (j : JetBound P (fun z => f (a + L z)) x A)
    (s : SurjOn L P Q) : JetBound Q f y A := by
  subst y
  exact r.jetNorm_of_comp_const_fderiv (f := fun z => a + L z) L
    (fun _ => L.hasFDerivAt.const_add a) j s

section
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

theorem JetBound.comp_affine (a : Y) (L : X →L[𝓡] Y) {g : Y → Z}
    (hg : JetBound Q g (a + L x) A) (h : MapsTo L P Q) :
    JetBound P (fun y => g (a + L y)) x A := by
  have hL := (RegularAt.const a).add ((RegularAt.id (p := x)).clm L)
  exact hg.comp_const_fderiv (f := fun z => a + L z) L hL (fun _ => L.hasFDerivAt.const_add a) h

theorem JetBound.comp_linear (L : X →L[𝓡] Y) {g : Y → Z}
    (hg : JetBound Q g (L x) A) (h : MapsTo L P Q) :
    JetBound P (fun y => g (L y)) x A :=
  hg.comp_const_fderiv (f := L) L (RegularAt.id.clm L) (fun _ => L.hasFDerivAt) h

end

theorem JetBound.comp_affine_one {P Q : Set 𝓡} {x : 𝓡} (a b : 𝓡) {g : 𝓡 → Z}
    (hg : JetBound Q g (a + b * x) A) (h : MapsTo (b * ·) P Q) :
    JetBound P (fun y => g (a + b * y)) x A :=
  hg.comp_affine a (b • (ContinuousLinearMap.id 𝓡 𝓡)) h

theorem JetBound.left {f : X × Y → Z} (hf : JetBound R f (x, y) A)
    (h : MapsTo (fun v => (v, 0)) P R) :
    JetBound P (fun x => f (x, y)) x A :=
  hf.comp_const_fderiv (f := fun x => (x, y)) (.inl ..) (RegularAt.id.prod (.const y))
    (fun _ => hasFDerivAt_prodMk_left ..) h

theorem JetBound.right {f : X × Y → Z} (hf : JetBound R f (x, y) A)
    (h : MapsTo (fun v => (0, v)) Q R) :
    JetBound Q (fun y => f (x, y)) y A :=
  hf.comp_const_fderiv (f := fun y => (x, y)) (.inr ..) ((RegularAt.const x).prod .id)
    (fun _ => hasFDerivAt_prodMk_right ..) h

theorem PositiveOrderJetBound.comp_fst {p : X × Y} {f : X → Z} (hf : PositiveOrderJetBound P f p.1 S)
    (h : MapsTo Prod.fst R P) :
    PositiveOrderJetBound R (fun p => f p.1) p S :=
  hf.comp_const_fderiv (.fst ..) RegularAt.id.fst (fun _ => hasFDerivAt_fst) h

theorem PositiveOrderJetBound.comp_snd {p : X × Y} {f : Y → Z} (hf : PositiveOrderJetBound Q f p.2 S)
    (h : MapsTo Prod.snd R Q) :
    PositiveOrderJetBound R (fun p => f p.2) p S :=
  hf.comp_const_fderiv (.snd ..) RegularAt.id.snd (fun _ => hasFDerivAt_snd) h

theorem JetBound.comp_fst {p : X × Y} {f : X → Z} (hf : JetBound P f p.1 A)
    (h : MapsTo Prod.fst R P) :
    JetBound R (fun p => f p.1) p A :=
  (hf.map.comp_fst h).cjet hf.norm

theorem JetBound.comp_snd {p : X × Y} {f : Y → Z} (hf : JetBound Q f p.2 A)
    (h : MapsTo Prod.snd R Q) :
    JetBound R (fun p => f p.2) p A :=
  (hf.map.comp_snd h).cjet hf.norm

theorem RegularAt.ofJetLeft {f : X × Y → Z} (hf : RegularAt f (x, y))
    (j : JetBound P (fun x => f (x, y)) x A) :
    JetBound (P ×ˢ {0}) f (x, y) A :=
  hf.jetNorm_of_comp_const_fderiv (f := fun x => (x, y)) (.inl ..)
    (fun _ => hasFDerivAt_prodMk_left ..) j
    (fun v h => ⟨v.1, h.1, Prod.ext rfl (mem_singleton_iff.mp h.2).symm⟩)

theorem RegularAt.ofJetRight {f : X × Y → Z} (hf : RegularAt f (x, y))
    (j : JetBound Q (fun y => f (x, y)) y A) :
    JetBound ({0} ×ˢ Q) f (x, y) A :=
  hf.jetNorm_of_comp_const_fderiv (f := fun y => (x, y)) (.inr ..)
    (fun _ => hasFDerivAt_prodMk_right ..) j
    (fun v h => ⟨v.2, h.2, Prod.ext (mem_singleton_iff.mp h.1).symm rfl⟩)

end

theorem positiveOrderJetBound_fst {S : Set (Y × Z)} {p : Y × Z}
    (h0 : 0 ∈ Q) (h : MapsTo Prod.fst S Q) : PositiveOrderJetBound S Prod.fst p Q :=
  (PositiveOrderJetBound.refl p.1 h0).comp_fst h

theorem positiveOrderJetBound_snd {S : Set (Z × Y)} {p : Z × Y}
    (h0 : 0 ∈ Q) (h : MapsTo Prod.snd S Q) : PositiveOrderJetBound S Prod.snd p Q :=
  (PositiveOrderJetBound.refl p.2 h0).comp_snd h

end Calculus

/-! ## Primitives -/

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {f g : 𝓡 → E} {x : 𝓡} {P : Set 𝓡} {A B : ℝ}

theorem PositiveOrderJetBound.of_deriv (r : RegularAt f x) (j : JetBound P g x A)
    (e : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y)
    (h : ∀ v ∈ P, ‖v‖ * A ≤ B) : PositiveOrderJetBound P f x {z | ‖z‖ ≤ B} := by
  refine .of_dirDerivWithin r fun v hv => JetBound.bound ?_
  exact (((JetBound.const v).smul j).mono (h v hv)).congr
    (e.mono fun _ hy => by rw [dirDerivWithin_as_smul_deriv, hy.deriv])

/-- Control jets of a primitive by jets of its derivative and a value bound. -/
theorem JetBound.of_deriv (r : RegularAt f x) (j : JetBound P g x A)
    (e : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y)
    (b : ‖f x‖ ≤ B) (h : ∀ v ∈ P, ‖v‖ * A ≤ B) : JetBound P f x B :=
  (PositiveOrderJetBound.of_deriv r j e h).cjet b

end

/-! ## Enlarging sets of paid directions -/

section
variable {P Q R : Set X} {f : X → Y} {x : X} {A B : ℝ}

private theorem invariant (reg : RegularAt f x) (I : (X → Y) → Prop) (hf : I f)
    (size : ∀ g, I g → ‖g x‖ ≤ A) (step : ∀ g, I g → ∀ v ∈ R, I (dirDerivWithin univ v g)) :
    JetBound R f x A := by
  refine ⟨reg, fun vs hv => size _ ?_⟩
  induction vs with
  | nil => exact hf
  | cons v _ ih =>
    have ⟨h, hs⟩ := List.forall_mem_cons.mp hv
    exact step _ (ih hs) _ h

variable [ModelVectorSpace Y Y₀]

/-- Also tests sums of directions. -/
theorem JetBound.minkowski (hf : JetBound P f x A)
    (hq : ∀ v ∈ Q, ∃ w ∈ P, ∃ z ∈ P, v = w + z) :
    JetBound Q f x A := by
  refine invariant hf.reg (fun g => JetBound P g x A) hf (fun _ h => h.norm) ?_
  intro g h v hv
  obtain ⟨_, hw, _, hz, rfl⟩ := hq v hv
  exact ((h.cd hw).add_same (h.cd hz)).congr (.of_forall fun _ => dirDerivWithin_add_dir ..)

/-- Keep the old price, enlarging the directions using scaled-down tests
from a more expensive jet. -/
theorem JetBound.enlarge (h : JetBound P f x A) (h' : JetBound Q f x B) (hsub : P ⊆ Q)
    {a : 𝓡} (ha : ‖a‖ ≤ 1) (hab : ‖a‖ * B ≤ A) :
    JetBound (P ∪ (a • ·) '' Q) f x A := by
  refine invariant h.reg (fun g => JetBound P g x A ∧ JetBound Q g x B)
    ⟨h, h'⟩ (fun _ j => j.1.norm) ?_
  rintro g ⟨i, j⟩ _ (hv | ⟨v, hv, rfl⟩)
  · exact ⟨i.cd hv, j.cd (hsub hv)⟩
  have k : JetBound Q (AsymptoticField.dirDerivWithin univ (a • v) g) x (‖a‖ * B) :=
    ((JetBound.const a).smul (j.cd hv)).congr (.of_forall fun _ => dirDerivWithin_smul_dir ..)
  exact ⟨(k.mono hab).mono_set hsub, k.mono (mul_le_of_le_one_left j.nonneg ha)⟩

/-- Combine two testing sets given mixed estimates. -/
theorem JetBound.combine [ModelVectorSpace X X₀]
    (h : ∀ vs, (∀ v ∈ vs, v ∈ Q) → JetBound P (AsymptoticField.cds univ vs f) x A)
    (hR : ∀ v ∈ R, ∃ a ∈ P, ∃ b ∈ Q, v = a + b) :
    JetBound R f x A := by
  have reg : RegularAt f x := (h [] (by simp)).reg
  have j : JetBound (P ∪ Q) f x A := by
    refine ⟨reg, fun vs hv => ?_⟩
    classical
    rw [← reg.cds_perm (vs.filter_append_perm (· ∈ P)), cds_append]
    refine (h _ (fun v hm => ?_)).bound _ (fun v hm => ?_)
    · obtain ⟨hm, k⟩ := List.mem_filter.mp hm
      exact (hv v hm).resolve_left (by simpa using k)
    · simpa using (List.mem_filter.mp hm).2
  exact j.minkowski fun v hv =>
    let ⟨_, ha, _, hb, e⟩ := hR v hv
    ⟨_, Or.inl ha, _, Or.inr hb, e⟩

end

/-! ## Operations on qualitative jet regularity -/

variable {S P : Set X} {f g : X → Y}

-- As for `RegularOn.congr`, new function on the left.
theorem JReg.congr (hf : JReg S P f) (ho : IsOpen S) (h : EqOn g f S) :
    JReg S P g :=
  let ⟨_, j⟩ := hf.jetNorm
  ⟨hf.reg.congr h, _, fun _ hx =>
    (j _ hx).congr (h.eventuallyEq_of_mem (ho.mem_nhds hx))⟩

theorem JReg.cds (hf : JReg S P f) (ho : IsOpen S)
    (vs : List X) (hv : ∀ v ∈ vs, v ∈ P) : JReg S P (cds univ vs f) :=
  let ⟨_, j⟩ := hf.jetNorm
  ⟨hf.reg.cds_univ ho vs, _, fun _ hx => (j _ hx).cds vs hv⟩

theorem JReg.cd (hf : JReg S P f) (ho : IsOpen S)
    {v} (hv : v ∈ P) : JReg S P (dirDerivWithin univ v f) :=
  hf.cds ho [v] (by simpa)

theorem JReg.const (c : Y) : JReg S P (fun _ => c) :=
  ⟨.const c, _, fun _ _ => .const c⟩

theorem JReg.zero : JReg S P (fun _ => (0 : Y)) :=
  .const 0

section
variable [ModelVectorSpace Y Y₀]

theorem JReg.neg (hf : JReg S P f) : JReg S P (fun x => -f x) :=
  let ⟨_, j⟩ := hf.jetNorm
  ⟨hf.reg.neg, _, fun _ hx => (j _ hx).neg⟩

theorem JReg.add (hf : JReg S P f) (hg : JReg S P g) :
    JReg S P (fun x => f x + g x) :=
  let ⟨_, jf⟩ := hf.jetNorm
  let ⟨_, jg⟩ := hg.jetNorm
  ⟨hf.reg.add hg.reg, _, fun _ hx => (jf _ hx).add (jg _ hx)⟩

theorem JReg.sub (hf : JReg S P f) (hg : JReg S P g) :
    JReg S P (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

end

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}

theorem JReg.mul (hf : JReg S P f) (hg : JReg S P g) :
    JReg S P (fun x => f x * g x) :=
  let ⟨_, jf⟩ := hf.jetNorm
  let ⟨_, jg⟩ := hg.jetNorm
  ⟨hf.reg.mul hg.reg, _, fun _ hx => (jf _ hx).mul (jg _ hx)⟩

theorem JReg.const_mul (hf : JReg S P f) (c : Col 𝕜) :
    JReg S P (fun x => c * f x) :=
  (JReg.const c).mul hf

end

theorem JReg.star {f : X → 𝓒} (hf : JReg S P f) :
    JReg S P (fun x => star (f x)) :=
  let ⟨_, j⟩ := hf.jetNorm
  ⟨hf.reg.star, _, fun _ hx => (j _ hx).star⟩

end AsymptoticField

end

end OAI.Analysis
