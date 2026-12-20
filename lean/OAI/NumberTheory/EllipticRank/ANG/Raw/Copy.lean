module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Type
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Width

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B : Type} {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {x : Station C α} {b : Booth C α} {u : Config S K α} {k l : Sector ι}

private lemma offer_copy (x : Station C α) {P Q : Finset (Space ι)}
    (ne : P.Nonempty) (sub : P ⊆ Q)
    (h : ∀ y ∈ P, u.Holds (a.site y) f) :
    Offer (cold x) u (∑ y ∈ Q, record (a.site y) f)
      ((gwidth Q - gwidth P) * rangeLog f) := by
  have G : (∑ y ∈ Q, record (K := K) (a.site y) f).Good :=
    (good_sum ..).mpr fun _ _ => good_record
  refine ⟨G, fun {z} gz => ?_⟩
  rw [cold_q _ (gz.add G),cold_q _ gz]
  apply le_of_tendsto_of_tendsto (x.ready.roll.tendsto _ (gz.add G))
    ((x.ready.roll.tendsto _ gz).add_const _)
  filter_upwards [Clock.eventually_ge 0] with t ht
  have cp := C.copy .cold (x.ready.trial_valid gz ht) a ne sub
    (f := f ∘ x.reel.port) (fun y m => by
      rw [Reel.trial_cfg]
      exact ((h y m).add.pull _).add_left)
  rw [rangeLog_comp _ x.ready.onto] at cp
  simp only [Shot.bill, Reel.trial_q, sub_add_eq_add_sub]
  apply sub_le_sub_right
  simpa only [Reel.trial_cfg, map_add, map_sum, pull_record, add_assoc] using cp

lemma Offer.close {v : Config S K α} {c : ℝ} {I : Type*} {L : Filter I} [L.NeBot]
    {g : I → ℝ} (t : Tendsto g L (𝓝 c)) (h : ∀ᶠ i in L, Offer b u v (g i)) :
    Offer b u v c := by
  refine .of_le_all fun d hd => ?_
  obtain ⟨_,o,e⟩ := (h.and (t.eventually (gt_mem_nhds hd))).exists
  exact o.weaken e.le

/-- Cold-copying increment given other free taps. Assumes only zero solo
on faces. -/
lemma offer_sharp {U V : Finset (Face ι)}
    (h : ∀ r ∈ k.faces, solo x a f r = 0)
    (ne : U.Nonempty) (sub : U ⊆ V) (mem : p ∈ V)
    (paid : ∀ q ∈ U, Knows (cold x) u a f q) :
    Offer (cold x) u (tap a f p)
      ((∫ s in k.carrier, faceTop V (dir s) - faceTop U (dir s) ∂angular ι) *
        rangeLog f) := by
  apply Offer.close ((width_limit k ne sub).mul_const _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e : Offer (cold x) u (∑ y ∈ camp k t U, record (a.site y) f) 0 := by
    refine (Offer.sum _ _ (fun _ => 0) ?_).weaken (by simp)
    intro y m
    simp only [camp, Sector.normals, Finset.mem_union, Finset.mem_image] at m
    rcases m with ⟨_, ⟨q,m,rfl⟩, rfl⟩ | ⟨q,m,rfl⟩
    · rw [← map_smul]
      refine (Offer.base.copy (a := a) (t • q)).weaken ?_
      change 0 + solo x _ _ _ ≤ _
      rw [zero_add,sub_zero,solo_smul _ _ _ ht,h _ m,mul_zero]
    · exact paid _ m
  have m : dual ι p ∈ camp k t V :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)
  have j := e.then_offer (offer_copy x (a := a) (f := f) (camp_nonempty ..)
    (show camp k t U ⊆ camp k t V by unfold camp; gcongr)
    (fun _ m => (holds_sum m holds_record).add_left))
  exact (j.fetch (holds_sum m holds_record)).weaken (by simp)

/-- Positive-part angular integral. -/
def rise (k : Sector ι) (p : Face ι) :=
  ∫ s in k.carrier, max (p (dir s)) 0 ∂angular ι

lemma solo_le_rise (h : ∀ r ∈ k.faces, solo x a f r = 0) (p) :
    solo x a f p ≤ rise k p * rangeLog f := by
  have e := (offer_sharp h (Finset.singleton_nonempty 0)
    (Finset.subset_insert p _) (Finset.mem_insert_self ..)
    (u := 0) (by simpa using Offer.base)).cold
  simp only [faceTop_sup (Finset.singleton_nonempty _),
    faceTop_sup (Finset.insert_nonempty ..),
    Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.sup'_singleton, zero_apply, sub_zero] at e
  exact e

lemma Hue.faces (h : Hue a x k f) : ∀ r ∈ k.faces, solo x a f r = 0 :=
  fun r m => h _ (fun _ s => Sector.mem_iff_faces.mp s r m)

lemma Hue.solo_le_rise (h : Hue a x k f) (p) :
    solo x a f p ≤ rise k p * rangeLog f :=
  ANG.solo_le_rise h.faces p

lemma Hue.of_faces (h : ∀ r ∈ k.faces, solo x a f r = 0) : Hue a x k f := by
  intro p hp
  have e : rise k p = 0 := by
    rw [rise,setIntegral_congr_fun k.compact.measurableSet
      (g := fun _ => 0) (fun s m => max_eq_right (hp s m)),integral_zero]
  exact le_antisymm ((ANG.solo_le_rise h p).trans (by rw [e,zero_mul])) (solo_nonneg ..)

lemma rise_vert (k : Sector ι) : rise k (coord none) = k.mass := by
  simp [rise, Sector.mass]
  rfl

lemma vert_solo (a : Chart S ι) (x : Station C α) (f : α → A) :
    solo x a f (coord none) = x.reel.H f := by
  rw [solo,tap,← one_smul ℝ (coord none),here_vertical]
  rfl

lemma Hue.capacity (h : Hue a x k f) :
    x.reel.H f ≤ k.mass * rangeLog f := by
  simpa [vert_solo,rise_vert] using h.solo_le_rise (coord none)

end OAI.NumberTheory.EllipticRank.ANG
