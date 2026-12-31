module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.OneHarmonicField
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.VectorIdentities

/-!
# Paying for changes of coordinates

* Composition estimates for spatial costs of charts; also for
  the finer `Resolution` cost of arrays. A gain of δ for positive
  orders is preserved in composition with postmaps.
* Relabeling and gluing for trajectory charts.
* Velocity control under affine changes of frame.

Shared by the II–III slot construction and IV transport.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open TwoRegionControl Analysis.AsymptoticField Return Set Metric
open scoped FastCol

variable [Scale]

namespace TwoRegionControl

variable {A B C δ : ℝ}

namespace Assembly

abbrev Frame := AsymptoticVector3 → AsymptoticVector3

def Affordable (L : Set AsymptoticVector3) (A : ℝ) (f : Frame) : Prop :=
  ∀ x ∈ L, JetBound (closedBall 0 A⁻¹) f x A

variable {f g : Frame} {x : AsymptoticVector3} {L U : Set AsymptoticVector3}

lemma offset_after (hf : CJetOffset (closedBall 0 A⁻¹) f x (A * δ))
    (hg : CJetOffset (closedBall 0 B⁻¹) g (f x) B)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : A ^ 2 * B ≤ C) :
    CJetOffset (closedBall 0 C⁻¹) (g ∘ f) x (C * δ) := by
  have hf' : CJetOffset (closedBall 0 C⁻¹) f x (B⁻¹ * δ) :=
    hf.narrow_ball (by trop [ha, hb, hc]) (by trop [ha, hb, hc]) (by trop [ha, hb, hc, hd])
  have hg' : CJetOffset (closedBall 0 (B⁻¹ * δ)) g (f x) (C * δ) :=
    hg.narrow_ball (by trop [hb, hd]) (by trop [hb, hd, hd']) (by trop [ha, hb, hc, hd])
  exact hg'.comp (hf'.toMap.mono fun _ hv => mem_closedBall_zero_iff.mpr hv)

theorem Affordable.after (hf : Affordable L A f) (hg : Affordable U B g)
    (hm : MapsTo f L U) (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : A ^ 2 * B ≤ C) :
    Affordable L C (g ∘ f) := by
  intro x hx
  have j := offset_after (δ := 1) ((hf x hx).toOffset.mono (mul_one A).symm.le)
    (hg _ (hm hx)).toOffset ha hb zero_lt_one le_rfl hc
  rw [mul_one] at j
  exact j.cjet ((hg _ (hm hx)).norm.trans (by trop [ha, hb, hc]))

theorem Affordable.id (ha : 1 ≤ A) (h : ∀ x ∈ L, ‖x‖ ≤ A) :
    Affordable L A id :=
  fun x hx => JetBound.id (h x hx)
    (fun _ hv => (mem_closedBall_zero_iff.mp hv).trans (by trop [ha]))

end Assembly

open Assembly

variable [Params] {Q : 𝓡} {tight : Prop} {f : Fin 3 → Frame}

namespace Resolution

theorem congr {g} (h : Resolution Q A δ tight f) (e : ∀ i, EqOn (g i) (f i) (slab i)) :
    Resolution Q A δ tight g where
  scale := h.scale
  positive i _ hs := CJetOffset.congr (h.positive i _ hs)
    ((e i).eventuallyEq_of_mem ((isOpen_slab i).mem_nhds hs))
  co i _ _ hx hy := by rw [e _ hx, e _ hy]; exact h.co i hx hy
  gap ne _ _ hx hy := by rw [e _ hx, e _ hy]; exact h.gap ne hx hy
  span ne _ _ hx hy ok := by rw [e _ hx, e _ hy]; exact h.span ne hx hy ok

theorem relax (h : Resolution Q A δ tight f) {tight' : Prop} (e : tight → tight') :
    Resolution Q A δ tight' f where
  __ := h
  span ne _ _ hx hy ok := h.span ne hx hy (fun h => ok (e h))

theorem affordable (h : Resolution Q A δ tight f) (i)
    (ha : 1 ≤ A) (hm : ∀ x ∈ slab i, ‖f i x‖ ≤ A) :
    Affordable (slab i) A (f i) := by
  intro x hx
  have j : CJetOffset (closedBall 0 A⁻¹) (f i) x (A * δ) := h.positive i _ hx
  exact (j.mono (mul_le_of_le_one_right (by trop [ha]) h.scale.2)).cjet (hm x hx)

theorem after {g : Frame} {U} (h : Resolution Q A δ tight f) (hq : Q ≠ 0)
    (hm : ∀ i, MapsTo (f i) (slab i) U)
    (jet : ∀ x ∈ U, CJetOffset (closedBall 0 B⁻¹) g x B)
    (co : ∀ x y, x ∈ U → y ∈ U → ‖x - y‖ ≤ B * ‖g x - g y‖)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : A ^ 2 * B ≤ C) :
    Resolution Q C δ tight (fun i => g ∘ f i) := by
  have hd : 0 < δ := lt_of_lt_of_le (by positivity) h.scale.1
  refine ⟨h.scale, fun i _ hs => offset_after (h.positive i _ hs)
    (jet _ (hm i hs)) ha hb hd h.scale.2 hc, ?_, ?_, ?_⟩
  · intro i _ _ hx hy
    simp only [Function.comp_apply]
    trop [ha, hb, hc, h.co i hx hy, co _ _ (hm i hx) (hm i hy)]
  · intro i j ne _ _ hx hy
    simp only [Function.comp_apply]
    trop [ha, hb, hc, h.gap ne hx hy, co _ _ (hm i hx) (hm j hy)]
  · intro i j ne _ _ hx hy ok
    simp only [Function.comp_apply]
    trop [hd, ha, hb, hc, h.span ne hx hy ok, co _ _ (hm i hx) (hm j hy)]

end Resolution
end TwoRegionControl

/-! ## Trajectory charts -/

namespace Return.Rides

variable {I J : Set 𝓡} {L L' : Set AsymptoticVector3} {v F G : Wind} {A B C : ℝ}

lemma mono (h : Rides I L A v F) (ht : J ⊆ I) (hL : L' ⊆ L) (ha : 0 < A) (hc : A ≤ B) :
    Rides J L' B v F where
  ni := h.ni.mono (prod_mono ht hL)
  reg _ hs := (h.reg _ (ht hs)).mono hL
  jet _ hs _ hx :=
    ((h.jet _ (ht hs) _ (hL hx)).mono hc).mono_set
      (closedBall_subset_closedBall (inv_anti₀ ha hc))
  sound := h.sound.mono ht
    (by
      rintro t _ y ⟨x, hx, hy⟩
      exact ⟨x, hL hx, closedBall_subset_closedBall (inv_anti₀ ha hc) hy⟩)
    (inv_anti₀ ha hc) hc
  traj _ hx := (h.traj _ (hL hx)).mono ht

lemma congr_path (h : Rides I L A v F) (ho : IsOpen L)
    (e : ∀ t ∈ I, EqOn (G t) (F t) L) : Rides I L A v G where
  ni := h.ni.congr fun _ hp => e _ hp.1 hp.2
  reg t ht := (h.reg t ht).congr (e t ht)
  jet t ht x hx := (h.jet t ht x hx).congr ((e t ht).eventuallyEq_of_mem (ho.mem_nhds hx))
  sound := h.sound.mono Subset.rfl
    (by
      rintro t ht y ⟨x, hx, hy⟩
      exact ⟨x, hx, by rwa [← e t ht hx]⟩)
    le_rfl le_rfl
  traj x hx := (h.traj x hx).congr (fun t ht => e t ht hx)

lemma relabel (h : Rides I L A v F) {g}
    (hm : MapsTo g L' L) (hr : RegularOn g L')
    (hj : ∀ x ∈ L', JetBound (closedBall 0 B⁻¹) g x B)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : B ^ 2 * A ≤ C) :
    Rides I L' C v (fun t => F t ∘ g) where
  ni := h.ni.comp (NearlyInternalOn.id.fst.prod (hr.ni.comp NearlyInternalOn.id.snd fun _ hp => hp.2))
    fun _ hp => ⟨hp.1, hm hp.2⟩
  reg t ht := (h.reg t ht).comp hr hm
  jet t ht := Assembly.Affordable.after hj (h.jet t ht) hm hb ha hc
  sound := by
    have k : A ≤ C := by trop [ha, hb, hc]
    have l := inv_anti₀ (zero_lt_one.trans_le ha) k
    refine h.sound.mono Subset.rfl ?_ l k
    rintro t ht y ⟨x, hx, hy⟩
    exact ⟨_, hm hx, closedBall_subset_closedBall l hy⟩
  traj _ hx := h.traj _ (hm hx)

lemma glue {a b c} (h : Rides (Icc a b) L A v F) (k : Rides (Icc b c) L A v G)
    (ho : IsOpen L) (e : EqOn (F b) (G b) L) :
    ∃ H, Rides (Icc a c) L A v H ∧
      (∀ t ≤ b, EqOn (H t) (F t) L) ∧ (∀ t, b ≤ t → EqOn (H t) (G t) L) := by
  let H t := if t ≤ b then F t else G t
  have l t (ht : t ≤ b) : EqOn (H t) (F t) L := fun _ _ => congrFun (ite_eq_left ht) _
  have r t (ht : b ≤ t) : EqOn (H t) (G t) L := by
    rcases ht.eq_or_lt with rfl | lt
    · exact (l _ le_rfl).trans e
    · exact fun _ _ => congrFun (ite_eq_right lt.not_ge) _
  exact ⟨H, (h.congr_path ho (fun _ ht => l _ ht.2)).join
    (k.congr_path ho (fun _ ht => r _ ht.1)), l, r⟩

end Return.Rides

/-! ## Frame changes -/

variable {I J : Set 𝓡} {d d' : 𝓡 → Set AsymptoticVector3} {v : Wind} {r M r' M' : ℝ}

theorem Return.Sound.reframe (h : Sound I d r M v)
    {s : 𝓡 → 𝓡} (hs : NearlyInternalOn s J) (time : MapsTo s J I)
    {p : 𝓡 → AsymptoticVector3} (hp : NearlyInternalOn p J) (a b : 𝓡)
    (maps : ∀ t ∈ J, MapsTo (fun x => p t + a • x) (d' t) (d (s t)))
    (hr : ‖a‖ * r' ≤ r) (hM : ‖b‖ * M ≤ M') :
    Sound J d' r' M' (fun t x => b • v (s t) (p t + a • x)) where
  ni := (NearlyInternalOn.const b).smul
    (h.ni.comp ((hs.comp NearlyInternalOn.id.fst fun _ h => h.1).prod
    ((hp.comp NearlyInternalOn.id.fst fun _ h => h.1).add
      ((NearlyInternalOn.const a).smul NearlyInternalOn.id.snd)))
      fun _ h => ⟨time h.1, maps _ h.1 h.2⟩)
  reg _ ht := (RegularOn.const b).smul ((h.reg _ (time ht)).comp
    ((RegularOn.const _).add ((RegularOn.const a).smul RegularOn.id)) (maps _ ht))
  div _ ht _ hx := by
    rw [cdiv_smul_post, cdiv_on_affine, h.div _ (time ht) _ (maps _ ht hx), smul_zero, smul_zero]
  jet t ht x hx := by
    let L := a • ContinuousLinearMap.id 𝓡 AsymptoticVector3
    have hm : MapsTo L (closedBall 0 r') (closedBall 0 r) := by
      intro v hv
      rw [mem_closedBall_zero_iff] at hv ⊢
      change ‖a • v‖ ≤ _
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans hr
    exact ((JetBound.const b).smul
      (JetBound.comp_affine (p t) L (h.jet _ (time ht) _ (maps _ ht hx)) hm)).mono hM

namespace TwoRegionControl.Assembly

theorem sound_affine (h : Sound I d r M v) (p : AsymptoticVector3) (a b : 𝓡)
    (maps : ∀ t ∈ I, ∀ x ∈ d' t, p + a • x ∈ d t)
    (hr : ‖a‖ * r' ≤ r) (hM : ‖b‖ * M ≤ M') :
    Sound I d' r' M' (fun t x => b • v t (p + a • x)) :=
  h.reframe NearlyInternalOn.id (fun _ ht => ht) (NearlyInternalOn.const p) a b maps hr hM

end TwoRegionControl.Assembly
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
