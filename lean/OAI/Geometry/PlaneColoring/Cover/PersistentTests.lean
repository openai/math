module

public import OAI.Geometry.PlaneColoring.Cover.StationaryPersistence
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence

/-!
# Persistent tests

Use one family of tests to cover all the persistence needs. A witness is
a unit pair in a fixed compact set from a countable basis (closures of base
opens), with palette requirements at each point and on an arc (possibly a
point) at a prescribed radius around the first point.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Geometry.PlaneColoring.Cover

def DirectionalReturns (H : Cover) : Prop :=
  Dense {t : ℝ | ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
    Tendsto (fun i => H.shift ((n i : ℝ) • ray t)) atTop (𝓝 H)}

namespace Tests
open Bornology

abbrev Box := {U : countableBasis (ℂ × ℂ) // IsCompact (closure U.1)}

lemma box_subset {p : ℂ × ℂ} {W} (hW : W ∈ 𝓝 p) :
    ∃ b : Box, p ∈ closure b.val.1 ∧ closure b.val.1 ⊆ W := by
  obtain ⟨K,hK,hp,hsub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hW)
  obtain ⟨U,hU,hpU,hUK⟩ :=
    (isBasis_countableBasis _).mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hc := closure_minimal hUK hK.isClosed
  exact ⟨⟨⟨U,hU⟩, hK.of_isClosed_subset isClosed_closure hc⟩,
    subset_closure hpU, hc.trans (hsub.trans interior_subset)⟩

abbrev Index := Box × Set Color × Set Color × Set Color × ℕ × ℚ × ℚ

def arc (n : ℕ) (x : ℂ) (t : ℝ) := x + (n : ℝ) • ray t

def event : Index → Set Cover
  | (b,P,Q,R,n,l,r) => {H |
      ∃ p ∈ closure b.val.1, dist p.1 p.2 = 1 ∧
        (∀ a ∈ P, p.1 ∈ H a) ∧ (∀ a ∈ Q, p.2 ∈ H a) ∧
        ∀ t ∈ Icc (l:ℝ) (r:ℝ), ∀ a ∈ R, arc n p.1 t ∈ H a}

lemma closed_event (i : Index) : IsClosed (event i) := by
  obtain ⟨b,P,Q,R,n,l,r⟩ := i
  dsimp [event]
  apply isClosed_proj b.2
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (by fun_prop) continuous_const).inter (IsClosed.inter
    (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_mem_of continuous_fst (by fun_prop) a) (IsClosed.inter
        (isClosed_iInter fun a => isClosed_iInter fun _ =>
          isClosed_mem_of continuous_fst (by fun_prop) a)
        (isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun a =>
          isClosed_iInter fun _ => isClosed_mem_of continuous_fst (by unfold arc; fun_prop) a)))

lemma local_event (i : Index) : IsLocal (event i) := by
  obtain ⟨b,P,Q,R,n,l,r⟩ := i
  let W := closure b.val.1
  let S := Prod.fst '' W ∪ Prod.snd '' W ∪
    (fun z : (ℂ × ℂ) × ℝ => arc n z.1.1 z.2) '' (W ×ˢ Icc (l:ℝ) (r:ℝ))
  have hc : IsCompact S :=
    ((b.2.image continuous_fst).union (b.2.image continuous_snd)).union
      ((b.2.prod isCompact_Icc).image (by unfold arc; fun_prop))
  refine ⟨S,hc.isBounded,?_⟩
  rintro H K he ⟨p,hp,hd,hx,hy,hz⟩
  exact ⟨p,hp,hd,
    fun a ha => (he _ (Or.inl (Or.inl ⟨p,hp,rfl⟩)) a).mp (hx a ha),
    fun a ha => (he _ (Or.inl (Or.inr ⟨p,hp,rfl⟩)) a).mp (hy a ha),
    fun t ht a ha => (he _ (Or.inr ⟨(p,t), ⟨hp,ht⟩, rfl⟩) a).mp (hz t ht a ha)⟩

variable {H : Cover} (h : ∀ i, Persists (event i) H)
include h

lemma persists {x y : ℂ} (hxy : dist x y = 1)
    {U V : Set ℂ} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y)
    {B : Set ℂ} (hB : IsBounded B) (n : ℕ) (l r : ℚ) (R : Set Color)
    (hz : ∀ t ∈ Icc (l:ℝ) (r:ℝ), ∀ a ∈ R, arc n x t ∈ H a) :
    ∀ᶠ K in 𝓝 H, AgreeOff B K H →
      ∃ x' ∈ U, ∃ y' ∈ V, dist x' y' = 1 ∧ (∀ a, x ∈ H a → x' ∈ K a) ∧
        (∀ a, y ∈ H a → y' ∈ K a) ∧
        ∀ t ∈ Icc (l:ℝ) (r:ℝ), ∀ a ∈ R, arc n x' t ∈ K a := by
  obtain ⟨b,hb,hsub⟩ := box_subset (prod_mem_nhds hu hv)
  let i : Index := (b,{a | x ∈ H a},{a | y ∈ H a},R,n,l,r)
  have he : H ∈ event i := ⟨(x,y),hb,hxy,fun _ => id,fun _ => id,hz⟩
  filter_upwards [h i he B hB] with K hK hag
  obtain ⟨p,hp,he'⟩ := hK hag
  exact ⟨_, (hsub hp).1, _, (hsub hp).2, he'⟩

omit h in
lemma rat_interval {t : ℝ} {U} (hu : U ∈ 𝓝 t) :
    ∃ l r : ℚ, Icc (l:ℝ) (r:ℝ) ∈ 𝓝 t ∧ Icc (l:ℝ) (r:ℝ) ⊆ U := by
  obtain ⟨a,b,_,hab,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  have hint := mem_interior_iff_mem_nhds.mpr hab
  rw [interior_Icc] at hint
  obtain ⟨l,hal,hlt⟩ := exists_rat_btwn hint.1
  obtain ⟨r,htr,hrb⟩ := exists_rat_btwn hint.2
  exact ⟨l,r,Icc_mem_nhds hlt htr,(Icc_subset_Icc hal.le hrb.le).trans hsub⟩

lemma good (hr : DirectionalReturns H) : H.Good := by
  have hd (x : ℂ) : dist x (x+1) = 1 := by simp
  refine ⟨?_,?_,?_,?_,hr⟩
  · intro x U hu B hB
    filter_upwards [persists h (hd x) hu univ_mem hB 0 0 0 ∅ (by simp)] with K hK e
    obtain ⟨z,hz,_,_,_,hz',_⟩ := hK e
    exact ⟨z,hz,hz'⟩
  · intro x y hxy U V hu hv B hB
    filter_upwards [persists h hxy hu hv hB 0 0 0 ∅ (by simp)] with K hK e
    obtain ⟨z,hz,w,hw,hd',hz',hw',_⟩ := hK e
    exact ⟨z,hz,w,hw,hd',hz',hw'⟩
  · intro q x U hu B hB
    filter_upwards [persists h (hd x) hu univ_mem hB 1 q q
      {a | x + ray q ∈ H a} (by simp [arc])] with K hK e
    obtain ⟨z,hz,_,_,_,hz',_,harc⟩ := hK e
    exact ⟨z,hz,hz', by simpa [arc] using harc⟩
  · intro n x t U hu p hp B hB
    have hc : Continuous (fun z : ℂ × ℝ => arc n z.1 z.2) := by unfold arc; fun_prop
    obtain ⟨V,hV,W,hW,hsub⟩ :=
      mem_nhds_prod_iff.mp ((hc.tendsto (x,t)) hu)
    obtain ⟨l,r,ht,hpl⟩ := rat_interval hp
    filter_upwards [persists h (hd x) hV univ_mem hB n l r p (fun _ hs => hpl hs)]
      with K hK e
    obtain ⟨z,hz,_,_,_,_,_,harc⟩ := hK e
    use z
    filter_upwards [hW,ht] with s hs hs'
    exact ⟨hsub (a := (z,s)) ⟨hz,hs⟩, harc s hs'⟩

end Tests

lemma tests_law (law : HasLaw) :
    ∃ μ : ProbabilityMeasure Cover, Stationary μ ∧
      ∀ᵐ H ∂(μ : Measure Cover), DirectionalReturns H → H.Good := by
  have := (countable_countableBasis (ℂ × ℂ)).to_subtype
  obtain ⟨μ,hμ,h⟩ := persistence_law law Tests.event Tests.closed_event Tests.local_event
  refine ⟨μ,hμ,?_⟩
  filter_upwards [h] with H hH using Tests.good hH

end OAI.Geometry.PlaneColoring.Cover
