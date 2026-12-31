module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Taylor

/-!
# Countable compactness for global regular functions

Within **fixed** jet bounds, countable systems of closed conditions
(e.g., sup bounds for some residuals, including through prescribed times)
are solvable if all finite subsystems are. Use smooth lifting and saturation.

For flexibility we can add varying jet requirements to the system: one
global symbol constraint per condition. As soon as even one such constraint
holds, we have the tameness to descend.

Two applications here: intersection of nested balls; division by
weights with relative jet bounds (`exists_factor`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

namespace SmoothRepresentative

variable [Scale]
section
variable {X E Y : Type} {F : ℕ → Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X (fun _ => E)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [Model Y F]

/-- Predicate on regular functions, closed when tested on smooth representatives. -/
public def SMClosed (P : (X → Y) → Prop) : Prop :=
  ∃ C, NClosed C ∧ ∀ ⦃f g⦄, SMRep g f → (P f ↔ C g)

namespace SMClosed

variable {ι : Type*} [Countable ι]

public lemma all {P : ι → (X → Y) → Prop} (h : ∀ i, SMClosed (P i)) :
    SMClosed (fun f => ∀ i, P i f) := by
  choose C hc he using h
  exact ⟨_, NClosed.forall_countable hc, fun _ _ hg => forall_congr' (fun i => he i hg)⟩

public lemma and {P Q : (X → Y) → Prop} (h : SMClosed P) (k : SMClosed Q) :
    SMClosed (fun f => P f ∧ Q f) := by
  obtain ⟨_, hc, he⟩ := h
  obtain ⟨_, kc, ke⟩ := k
  exact ⟨_, hc.and kc, fun _ _ hg => and_congr (he hg) (ke hg)⟩

public lemma congr {P Q : (X → Y) → Prop} (h : SMClosed P) (hpq : ∀ f, P f ↔ Q f) :
    SMClosed Q :=
  (show P = Q from funext fun f => propext (hpq f)) ▸ h

/-- Symbol constraint on smooth representatives. Also entails
tameness. `tight_iff` below translates to the jet constraint. -/
def Tight (A w : ℝ) (g : ∀ i, E → F i) : Prop :=
  ∀ x : RepresentativeSequence E, PolyGrowth x → ∀ k : ℕ,
    (Ev i, ContDiffAt ℝ k (g i) (x i)) ∧
    (fun i => iteratedFDeriv ℝ k (g i) (x i)) ≼ scalePower (Real.log A - Real.log w * k)

lemma tight_closed (A w : ℝ) : NClosed (Tight (E := E) (F := F) A w) := by
  unfold Tight; ns_closed

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

lemma tight_iff {A w : ℝ} {f : X → Y} {g} (ha : 0 < A) (hw : 0 < w) (hg : SMRep g f) :
    (∀ x, JetBound {v | ‖v‖ ≤ w} f x A) ↔ Tight A w g := by
  conv_lhs => rw [← Real.exp_log hw, ← Real.exp_log ha]
  constructor
  · intro h x hx k
    obtain ⟨t, ht⟩ := (poly_iff_represents (X := X)).mp hx
    exact ⟨(hg.tameOn trivial ht).contDiffAt k,
      (SMRepOn.cjet_iff_growth hg isOpen_univ trivial ht).mp (h t) k⟩
  · intro h t
    have ht := represents_reprSeq t
    exact (SMRepOn.cjet_iff_growth hg isOpen_univ trivial ht).mpr (fun k => (h _ ht.poly k).2)

/-- Countable compactness with global jet constraints. -/
public theorem compact [Nonempty ι] [FiniteDimensional ℝ E] [∀ i, CompleteSpace (F i)]
    {A w : ι → ℝ} {P : ι → (X → Y) → Prop}
    (ha : ∀ i, 0 < A i) (hw : ∀ i, 0 < w i) (hc : ∀ i, SMClosed (P i))
    (h : ∀ s : Finset ι, ∃ f, Regular f ∧ ∀ i ∈ s,
      (∀ x, JetBound {v | ‖v‖ ≤ w i} f x (A i)) ∧ P i f) :
    ∃ f, Regular f ∧ ∀ i, (∀ x, JetBound {v | ‖v‖ ≤ w i} f x (A i)) ∧ P i f := by
  choose C hc he using hc
  have : ∃ g, ∀ i, Tight (A i) (w i) g ∧ C i g := by
    refine saturation_countable (fun i => (tight_closed ..).and (hc i)) ?_
    intro s
    obtain ⟨f, hf, hfs⟩ := h s
    obtain ⟨g, hg, _⟩ := RegOn.exists_sMRep hf
    exact ⟨g, fun i hi => ⟨(tight_iff (ha i) (hw i) hg).mp (hfs i hi).1,
      (he i hg).mp (hfs i hi).2⟩⟩
  obtain ⟨g, hg⟩ := this
  have ht : TameOn g (Set.univ : Set X) := fun _ _ _ hx =>
    let h := (hg Classical.ofNonempty).1 _ hx.poly
    ⟨fun k => (h k).1, fun k => ⟨_, (h k).2⟩⟩
  obtain ⟨f, hf⟩ := ht.exists_sMRepOn Y
  exact ⟨f, hf.regOn, fun i => ⟨(tight_iff (ha i) (hw i) hf).mpr (hg i).1,
    (he i hf).mpr (hg i).2⟩⟩

/-- A uniform bound on a nearly-internal residual is closed. -/
public lemma residual {σ : X → X} {u : X × Y → Y}
    (hσ : NearlyInternal σ) (hu : NearlyInternal u) {A : ℝ} (ha : 0 < A) :
    SMClosed (fun f => ∀ x, ‖u (x, f (σ x))‖ ≤ A) := by
  obtain ⟨s, hs⟩ := hσ
  obtain ⟨v, hv⟩ := hu
  refine ⟨fun g => ∀ x : RepresentativeSequence E, PolyGrowth x →
    (fun i => v i (x i, g i (s i (x i)))) ≼ scalePower (Real.log A), by ns_closed, ?_⟩
  intro f g hg
  conv_lhs => rw [← Real.exp_log ha]
  constructor
  · intro h x hx
    obtain ⟨t, ht⟩ := (poly_iff_represents (X := X)).mp hx
    exact (hv trivial (ht.prod (hg.repOn trivial
      (hs trivial ht)))).norm_le_exp_iff.mp (h t)
  · intro h t
    have ht := represents_reprSeq t
    exact (hv trivial (ht.prod (hg.repOn trivial
      (hs trivial ht)))).norm_le_exp_iff.mpr (h _ ht.poly)

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X fun _ => E] in
/-- Equality on an open patch. -/
public lemma eqOn {u : X → Y} {S : Set X} (hu : NearlyInternalOn u S) (hs : OpenRep S) :
    SMClosed (fun f => Set.EqOn f u S) := by
  refine ⟨_, NearlyInternalOn.nClosed_repOn hu hs, fun _ _ hg => ⟨?_, ?_⟩⟩
  · intro h x t ht hx
    rw [← h ht]
    exact hg.repOn trivial hx
  · exact fun h t ht => (hg.repOn trivial (represents_reprSeq t)).eq (h ht (represents_reprSeq t))

/-- Intersection property for nested ball constraints within a
closed condition, with fixed jet bounds. -/
public theorem nest [FiniteDimensional ℝ E] [∀ i, CompleteSpace (F i)]
    {P : (X → Y) → Prop} (hc : SMClosed P)
    {w A : ℝ} {f : ℕ → X → Y} {r : ℕ → ℝ}
    (hw : 0 < w) (ha : 0 < A) (hr : ∀ i, 0 < r i)
    (hf : ∀ i, Regular (f i) ∧ (∀ x, JetBound {z | ‖z‖ ≤ w} (f i) x A) ∧ P (f i))
    (hn : ∀ i j, i ≤ j → ∀ x, ‖f j x - f i x‖ ≤ r i) :
    ∃ g, Regular g ∧ (∀ x, JetBound {z | ‖z‖ ≤ w} g x A) ∧ P g ∧
      ∀ i x, ‖g x - f i x‖ ≤ r i := by
  have hd i : SMClosed (fun g => ∀ x, ‖g x - f i x‖ ≤ r i) :=
    residual .id (NearlyInternalOn.id.snd.sub ((hf i).1.ni.after NearlyInternalOn.id.fst)) (hr i)
  refine (compact (fun _ => ha) (fun _ => hw) (fun i => hc.and (hd i)) ?_).imp
    (fun g h => ⟨h.1, (h.2 0).1, (h.2 0).2.1, fun i => (h.2 i).2.2⟩)
  intro I
  let j := I.sup id
  exact ⟨_, (hf j).1, fun i hi =>
    ⟨(hf j).2.1, (hf j).2.2, hn i j (Finset.le_sup (f := id) hi)⟩⟩

end SMClosed
end

/-! ## Application: division by a weight -/

open Set
open scoped FastCol

/-- Divide by a weight with relative jet bounds (also where the weight
vanishes). A uniform bound on the quotient follows just from pointwise
dominance and extends to a full jet bound by interpolation. -/
public theorem exists_factor {v : 𝓡 → 𝓡} {f : 𝓡 → 𝓒} {A B r : ℝ}
    (ha : 0 ≤ A) (hr : 0 < r) (hv : Regular v) (hf : Regular f)
    (pos : ∀ x, 0 ≤ v x)
    (jv : ∀ x, JetBound {z | ‖z‖ ≤ r} v x ‖v x‖)
    (jf : ∀ x, JetBound {z | ‖z‖ ≤ r} f x B)
    (bd : ∀ x, ‖f x‖ ≤ A * ‖v x‖) :
    ∃ g : 𝓡 → 𝓒, Regular g ∧ (∀ x, JetBound {z | ‖z‖ ≤ r} g x A) ∧
      ∀ x, algebraMap 𝓡 𝓒 (v x) * g x = f x := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨fun _ => 0, .const _, fun _ => .zero le_rfl, fun x =>
      (mul_zero _).trans (norm_le_zero_iff.mp (by simpa using bd x)).symm⟩
  -- Require arbitrarily small residual.
  obtain ⟨e, anti, ep, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hc i : SMClosed (fun g => ∀ x, ‖f x - (v x : 𝓒) * g x‖ ≤ e i) :=
    SMClosed.residual .id ((hf.ni.after NearlyInternalOn.id.fst).sub
      ((hv.ni.after NearlyInternalOn.id.fst).ofReal.mul NearlyInternalOn.id.snd)) (ep i)
  refine (SMClosed.compact (fun _ => ha) (fun _ => hr) hc ?_).imp fun g h =>
    ⟨h.1, (h.2 0).1, fun x => (sub_eq_zero.mp (norm_le_zero_iff.mp
      (ge_of_tendsto' lim (fun i => (h.2 i).2 x)))).symm⟩
  intro I
  -- Approximate by dividing with small positive shift of denominator.
  let δ := cpowN (Real.log (e (I.sup id) / A))
  have hp : 0 < δ := cpowN_pos _
  have hp' := norm_pos_iff.mpr hp.ne'
  let d x : 𝓒 := ↑(v x + δ)
  have low x : max ‖v x‖ ‖δ‖ ≤ ‖d x‖ := by
    rw [show d x = _ from rfl, norm_algebraMap', um_add_nonneg (pos x) hp.le]
  have low' x := hp'.trans_le ((le_max_right ..).trans (low x))
  have ne x := norm_pos_iff.mp (low' x)
  let g x := f x * (d x)⁻¹
  have hg : Regular g := hf.mul ((hv.add (.const _)).ofReal.inv fun x _ => ne x)
  have cost x : ‖g x‖ ≤ A := by
    rw [show g x = _ from rfl, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (low' x)]
    exact (bd x).trans (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (low x)) ha.le)
  refine ⟨g, hg, fun i hi => ⟨fun x => hg.interp isOpen_univ subset_rfl
    (.of_isUpperSet isUpperSet_univ) (B := B * ‖δ‖⁻¹) ?_ (fun x _ => cost x) x trivial, ?_⟩⟩
  · exact fun x _ => (jf x).mul ((((jv x).add (JetBound.const δ)).ofReal.inv (ne x) (low x)).mono
      (inv_anti₀ hp' (le_max_right ..)))
  · intro x
    rw [show f x = d x * g x by rw [show g x = _ from rfl, mul_left_comm,
      mul_inv_cancel₀ (ne x), mul_one]]
    unfold d
    rw [map_add, add_mul, add_sub_cancel_left, norm_mul, norm_algebraMap']
    refine (mul_le_mul_of_nonneg_left (cost x) hp'.le).trans ?_
    rw [norm_cpowN, Real.exp_log (div_pos (ep _) ha), div_mul_cancel₀ _ ha.ne']
    exact anti.antitone (Finset.le_sup (f := id) hi)

end SmoothRepresentative

end OAI.Analysis.AsymptoticField
