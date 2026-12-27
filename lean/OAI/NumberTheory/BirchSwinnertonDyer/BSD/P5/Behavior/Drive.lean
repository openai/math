module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.All

/-!
Analytic continuation of holomorphic elements.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
open scoped unitInterval

variable {P : ℂ → ℝ} {x y z : ℂ} {f g f' g' : ℂ → ℂ} {γ : Path x y} {F G : I → ℂ → ℂ}

lemma branch_iff : Branch f γ F ↔ BSDSpec.P5.Branch f γ F :=
  ⟨fun h => ⟨h.start,h.analytic,h.coherent⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

lemma Branch.unique (h : Branch f γ F) (k : Branch f γ G) (t : I) :
    F t =ᶠ[𝓝 (γ t)] G t := by
  let p (t : I) := F t =ᶠ[𝓝 (γ t)] G t
  have loc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have : ∀ᶠ z in 𝓝 (γ s), (F s =ᶠ[𝓝 z] G s) ↔ p s := by
      by_cases e : p s
      · simp only [e, iff_true]
        exact eventually_eventually_nhds.mpr e
      · filter_upwards [eventually_nhdsWithin_iff.mp
          (((h.analytic s).eventually_eq_or_eventually_ne (k.analytic s)).resolve_left e)]
          with z hz
        refine ⟨fun he => ?_, fun hp => (e hp).elim⟩
        by_cases h : z = γ s
        · subst z; exact he
        exact (hz h he.eq_of_nhds).elim
    filter_upwards [γ.continuous.continuousAt.eventually this,h.coherent s,k.coherent s]
      with u hu hf hg
    refine propext ((Iff.intro ?_ ?_).trans hu)
    · exact fun he => hf.trans (EventuallyEq.trans he hg.symm)
    · exact fun he => hf.symm.trans (he.trans hg)
  change p t
  rw [loc.apply_eq_of_preconnectedSpace t 0]
  unfold p
  rw [γ.source]
  exact h.start.trans k.start.symm

def Drive (f : ℂ → ℂ) (γ : Path x y) (g : ℂ → ℂ) : Prop :=
  ∃ F, Branch f γ F ∧ F 1 =ᶠ[𝓝 y] g

lemma Branch.drive (h : Branch f γ F) : Drive f γ (F 1) :=
  ⟨F,h,EventuallyEq.rfl⟩

namespace Drive

lemma congr₁ (h : Drive f γ g) (e : f =ᶠ[𝓝 x] f') : Drive f' γ g := by
  obtain ⟨_,h,e'⟩ := h
  exact ⟨_,{ h with start := h.start.trans e },e'⟩

lemma congr₂ (h : Drive f γ g) (e : g =ᶠ[𝓝 y] g') : Drive f γ g' := by
  obtain ⟨_,h,e'⟩ := h
  exact ⟨_,h,e'.trans e⟩

lemma unique (h : Drive f γ g) (k : Drive f γ g') : g =ᶠ[𝓝 y] g' := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,k,k'⟩ := k
  exact h'.symm.trans ((by simpa using h.unique k 1 : _ =ᶠ[𝓝 y] _).trans k')

lemma single (ha : ∀ t, AnalyticAt ℂ f (γ t)) : Drive f γ f :=
  ⟨fun _ => f,⟨EventuallyEq.rfl,ha,fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩,
    EventuallyEq.rfl⟩

lemma mul (h : Drive f γ g) (k : Drive f' γ g') : Drive (f*f') γ (g*g') := by
  obtain ⟨F,h,h'⟩ := h
  obtain ⟨G,k,k'⟩ := k
  refine ⟨fun t => F t * G t,⟨h.start.mul k.start,
    fun t => (h.analytic t).mul (k.analytic t),fun t => ?_⟩, h'.mul k'⟩
  filter_upwards [h.coherent t,k.coherent t] with u h k
  exact h.mul k

lemma scale (h : Drive f γ g) (c : ℂ) :
    Drive (fun z => c * f z) γ (fun z => c * g z) :=
  (single fun _ => analyticAt_const (v := c)).mul h

lemma symm (h : Drive f γ g) : Drive g γ.symm f := by
  obtain ⟨F,h,h'⟩ := h
  refine ⟨fun t => F (σ t),⟨by simpa using h',fun _ => h.analytic _,?_⟩,by simpa using h.start⟩
  exact fun t => unitInterval.continuous_symm.continuousAt.eventually (h.coherent (σ t))

lemma trans {δ : Path y z} (h : Drive f γ g) (k : Drive g δ g') :
    Drive f (γ.trans δ) g' := by
  obtain ⟨F,h,h'⟩ := h
  obtain ⟨G,k,k'⟩ := k
  let l (t : I) : I := projIcc _ _ zero_le_one (2 * t)
  let r (t : I) : I := projIcc _ _ zero_le_one (2 * t - 1)
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have left {t : I} (ht : (t:ℝ) ≤ 1/2) : γ.trans δ t = γ (l t) := by
    simpa [Path.extend_apply _ t.prop] using! γ.extend_trans_of_le_half δ ht
  have right {t : I} (ht : ¬ (t:ℝ) ≤ 1/2) : γ.trans δ t = δ (r t) := by
    simpa [Path.extend_apply _ t.prop] using! γ.extend_trans_of_half_le δ (le_of_not_ge ht)
  refine ⟨fun t => if (t:ℝ) ≤ 1/2 then F (l t) else G (r t),⟨?_,?_,?_⟩,?_⟩
  · simpa [l] using h.start
  · intro t
    split
    · rw [left ‹_›]
      exact h.analytic _
    · rw [right ‹_›]
      exact k.analytic _
  · intro t
    have e := hl.continuousAt.eventually (h.coherent (l t))
    have e' := hr.continuousAt.eventually (k.coherent (r t))
    rcases lt_trichotomy (t:ℝ) (1/2) with ht|ht|ht
    · filter_upwards [e, continuous_subtype_val.continuousAt.eventually (gt_mem_nhds ht)]
        with s he hs
      rw [_root_.ite_eq_left ht.le,_root_.ite_eq_left (le_of_lt hs),left (le_of_lt hs)]
      exact he
    · have join : F (l t) =ᶠ[𝓝 (δ (r t))] G (r t) := by
        norm_num [l,r,ht]
        exact h'.trans k.start.symm
      filter_upwards [e,e',(δ.continuous.comp hr).continuousAt.eventually
        (eventually_eventually_nhds.mpr join)] with s he he' j
      rw [_root_.ite_eq_left ht.le]
      split
      · rw [left ‹_›]
        exact he
      · rw [right ‹_›]
        exact EventuallyEq.trans j he'
    · filter_upwards [e', continuous_subtype_val.continuousAt.eventually (lt_mem_nhds ht)]
        with s he hs
      rw [_root_.ite_eq_right ht.not_ge,_root_.ite_eq_right (not_le.mpr hs),right (not_le.mpr hs)]
      exact he
  · norm_num [r]
    exact k'

lemma represents (h : Drive f γ g) (ha : Atomic P) (hf : Represents P f x) :
    Represents P g y := by
  obtain ⟨_,h,h'⟩ := h
  have he := h.represents ha hf 1
  rw [γ.target] at he
  exact he.congr h'

end Drive

lemma Represents.nat (h : Represents P f x) (ha : Atomic P) : ∃ n : ℕ, residue P x = n := by
  rw [((ha.at_point x).congr_all h.germ).2.1,
    residue_log_norm h.analytic.meromorphicAt,h.analytic.meromorphicOrderAt_eq]
  cases analyticOrderAt f x with
  | top => exact ⟨0, by simp⟩
  | coe n => exact ⟨n, by simp⟩

lemma Represents.unit (h : Represents P f x) (ha : Atomic P) (hx : residue P x = 0) :
    UnitGerm (regular P) f x := ⟨h.analytic,h.modulus ha hx⟩

lemma unit_nonzero (h : UnitGerm P f x) : f x ≠ 0 :=
  norm_ne_zero_iff.mp (h.2.self_of_nhds ▸ exp_ne_zero _)

lemma residue_of_unit (ha : Atomic P) (h : UnitGerm (regular P) f x) :
    residue P x = 0 :=
  (AtomicAt.of_harmonic_eq (h.1.harmonicAt_log_norm (unit_nonzero h))
    (represents_of_unit ha h).germ).2.1

lemma germ_iff (ha : Atomic P) (x) :
    residue P x = 0 ↔ ∃ f, UnitGerm (regular P) f x := by
  refine ⟨fun hx => ?_, fun ⟨_,h⟩ => residue_of_unit ha h⟩
  obtain ⟨_,_,_,h⟩ := exists_represents_at (ha.at_point x) (r := 0) (by simp [hx])
  exact ⟨_,h.unit ha hx⟩

section
variable {v w : ℂ → ℝ} {δ : Path x x} {a b : ℝ}

lemma turn_zero : turn 0 = 1 := by simp [turn]

lemma turn_add (a b) : turn (a+b) = turn a * turn b := by
  simp [turn,mul_add,Complex.exp_add]

lemma turn_ne (a) : turn a ≠ 0 := Complex.exp_ne_zero _

/-- Existence of a representative with given monodromy. -/
def Returns (δ : Path x x) (v : ℂ → ℝ) (a : ℝ) : Prop :=
  ∃ f, UnitGerm v f x ∧ Drive f δ (fun z => turn a * f z)

lemma Returns.drive (h : Returns δ (regular P) a) (ha : Atomic P)
    (hf : UnitGerm (regular P) f x) :
    Drive f δ (fun z => turn a * f z) := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨c,_,e⟩ := (represents_of_unit ha hf).phase (represents_of_unit ha hg) ha
  refine ((h.scale c).congr₁ e.symm).congr₂ ?_
  filter_upwards [e] with z hz
  rw [hz,mul_left_comm]

lemma Returns.single (hf : UnitGerm v f x) (ha : ∀ t, AnalyticAt ℂ f (δ t)) :
    Returns δ v 0 := ⟨_,hf,by simpa only [turn_zero,one_mul] using Drive.single ha⟩

lemma Returns.add (h : Returns δ v a) (k : Returns δ w b) :
    Returns δ (fun z => v z + w z) (a+b) := by
  obtain ⟨f,⟨hf,hf'⟩,h⟩ := h
  obtain ⟨g,⟨hg,hg'⟩,k⟩ := k
  refine ⟨f*g,⟨hf.mul hg,?_⟩,(h.mul k).congr₂ ?_⟩
  · filter_upwards [hf',hg'] with z hz hw
    simp [hz,hw,exp_add]
  · filter_upwards with z
    simp only [turn_add,Pi.mul_apply]
    ring

lemma Returns.sum {ι : Type*} {s : Finset ι} {v : ι → ℂ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Returns δ (v i) (a i)) :
    Returns δ (fun z => ∑ i ∈ s, v i z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact single (f := fun _ => 1) ⟨analyticAt_const,by simp⟩ (fun _ => analyticAt_const)
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
