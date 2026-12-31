module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Patching

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Face
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Patching across time seams

Give rays their circular topology, faces the Stone topology via absolute value.
Then a step function on rays is locally constant away from finitely many
seams. A germ assignment given by such a function can be approximated in
the patching sense: one can demand any finitely many safe closed sets
(where both t and the input step are continuous). In the local realization
hypothesis it suffices to work where t is continuous.
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

variable {p : ℕ} [Fact p.Prime]

namespace Face

instance : TopologicalSpace (Face p) :=
  .induced (fun w => (w.abv : AlgClosure ℚ → ℝ)) inferInstance

lemma embedding : IsEmbedding (fun w : Face p => (w.abv : AlgClosure ℚ → ℝ)) :=
  ⟨⟨rfl⟩, fun _ _ e => Face.ext (DFunLike.coe_injective e)⟩

instance : T2Space (Face p) := embedding.t2Space

lemma continuous_abv (x : AlgClosure ℚ) : Continuous (fun w : Face p => w.abv x) :=
  (continuous_apply x).comp embedding.continuous

def turn (w : Face p) (g : AbsGal ℚ) : Face p where
  abv := w.abv.comp g.toRingHom.injective
  abv_rat x := by
    change w.abv (g (algebraMap ℚ _ x)) = _
    rw [AlgEquiv.commutes, w.abv_rat]

lemma turn_surjective (w : Face p) : Function.Surjective w.turn := by
  intro w'
  obtain ⟨g,hg⟩ := (rat p).toPlace.exists_gal_abv _ _ w'.abv_rat w.abv_rat
  exact ⟨g, Face.ext <| DFunLike.ext _ _ hg⟩

lemma continuous_turn (w : Face p) : Continuous w.turn := by
  rw [embedding.isInducing.continuous_iff]
  apply continuous_pi
  intro x
  change Continuous (fun g : AbsGal ℚ => w.abv (g x))
  apply continuous_iff_continuousAt.mpr
  intro g
  have h : ∀ᶠ σ in 𝓝 (1 : AbsGal ℚ), σ x = x :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ) x).mem_nhds (Subgroup.one_mem _)
  have hm : Tendsto (fun σ => g⁻¹ * σ) (𝓝 g) (𝓝 1) := by
    simpa using tendsto_const_nhds (x := g⁻¹) |>.mul (tendsto_id (x := 𝓝 g))
  exact tendsto_const_nhds.congr' ((hm.eventually h).mono <| by
    intro σ hσ
    change w.abv (g x) = w.abv (σ x)
    nth_rw 1 [← hσ]
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left])

instance : CompactSpace (Face p) := by
  cases isEmpty_or_nonempty (Face p) with
  | inl => infer_instance
  | inr h =>
    obtain ⟨w⟩ := h
    exact w.turn_surjective.compactSpace w.continuous_turn

lemma closed_loc (K : LField) (v : FinPlace K) :
    IsClosed {w : Face p | w.loc K = v} := by
  convert isClosed_iInter (fun x : K => isClosed_eq
    (continuous_abv (p := p) (K.emb x)) (continuous_const (y := v.toPlace.abv x))) using 1
  ext w
  simp only [mem_ofPred_eq,mem_iInter,← abv_loc]
  exact ⟨fun h => by rw [h]; simp,
    fun h => Place.finite.inj <| Place.ext h⟩

lemma eventually_loc (w : Face p) (K : LField) :
    ∀ᶠ w' in 𝓝 w, w'.loc K = w.loc K := by
  have e := ((finite_range_loc p K).sdiff (t := {w.loc K})).isClosed_biUnion
    (fun v _ => closed_loc (p := p) K v)
  filter_upwards [e.isOpen_compl.mem_nhds (by simp; exact fun _ h e => h e.symm)] with w' hw'
  by_contra h
  exact hw' (mem_iUnion₂.mpr ⟨w'.loc K,⟨⟨w',rfl⟩, h⟩, rfl⟩)

end Face

abbrev Wheel (p : ℕ) := AddCircle (Real.log p)

namespace Ray

local instance logFact : Fact (0 < Real.log p) :=
  ⟨Real.log_pos <| by exact_mod_cast (Fact.out : p.Prime).one_lt⟩

def wheel (x : Ray p) : Wheel p := x.t

def coordinates (x : Ray p) := (x.face, x.wheel)

instance : TopologicalSpace (Ray p) :=
  .induced coordinates inferInstance

lemma t_range (x : Ray p) : x.t ∈ Ico 0 (0 + Real.log p) :=
  ⟨x.nonneg, by simpa using x.lt⟩

lemma wheel_inj {x y : Ray p} : x.wheel = y.wheel ↔ x.t = y.t :=
  AddCircle.coe_eq_coe_iff_of_mem_Ico x.t_range y.t_range

lemma homeo : IsHomeomorph (coordinates (p := p)) := by
  have emb : IsEmbedding (coordinates (p := p)) :=
    ⟨⟨rfl⟩, fun _ _ e => Ray.ext (congrArg Prod.fst e)
      (wheel_inj.mp (congrArg Prod.snd e))⟩
  have surj : Function.Surjective (coordinates (p := p)) := by
    rintro ⟨w,t⟩
    obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico t
    exact ⟨⟨w,s,hs.1,hs.2⟩,rfl⟩
  exact isHomeomorph_iff_isEmbedding_surjective.mpr ⟨emb,surj⟩

instance : T2Space (Ray p) := homeo.isEmbedding.t2Space

instance : CompactSpace (Ray p) := homeo.homeomorph coordinates |>.symm.compactSpace

lemma continuous_face : Continuous (face (p := p)) := homeo.continuous.fst

lemma continuous_wheel : Continuous (wheel (p := p)) := homeo.continuous.snd

lemma continuousAt_t {x : Ray p} (hx : x.wheel ≠ 0) : ContinuousAt t x := by
  have h : t = (fun z : Ray p => (AddCircle.equivIco _ 0 z.wheel).val) := by
    funext z
    rw [wheel, AddCircle.equivIco_coe_eq z.t_range]
  rw [h]
  exact continuous_subtype_val.continuousAt.comp <|
    (AddCircle.continuousAt_equivIco _ 0 (by rwa [AddCircle.coe_zero])).comp
      continuous_wheel.continuousAt

/-- Neighborhood where face fixed to level and local time lift varies little. -/
lemma eventually_chart (x : Ray p) (K : GField)
    (a b : ℝ) (hx : ∃ z ∈ Ioo a b, (z : Wheel p) = x.wheel) :
    ∀ᶠ y in 𝓝 x, y.face.loc K = x.face.loc K ∧
      ∃ z ∈ Ioo a b, (z : Wheel p) = y.wheel := by
  refine (continuous_face.continuousAt.eventually (x.face.eventually_loc K)).and ?_
  change ∀ᶠ y in 𝓝 x, y.wheel ∈ (fun z : ℝ => (z : Wheel p)) '' Ioo a b
  exact continuous_wheel.continuousAt
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds hx)

/-- Closed parts on which both the standard coordinate t is continuous
and f is locally constant. -/
structure Safe {B : Type*} (f : Steps (Ray p) B) (K : Set (Ray p)) : Prop where
  closed : IsClosed K
  cont : ContinuousOn t K
  step : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, f y = f x

variable {B : Type*} {f : Steps (Ray p) B} {K L : Set (Ray p)}

lemma Safe.empty : Safe f ∅ :=
  ⟨isClosed_empty, continuousOn_empty _, by simp⟩

lemma Safe.union (h : Safe f K) (k : Safe f L) : Safe f (K ∪ L) := by
  have all {U} (hU : Safe f U) (x) : ∀ᶠ y in 𝓝[U] x, f y = f x := by
    by_cases hx : x ∈ U
    · exact hU.step x hx
    · have : 𝓝[U] x = ⊥ := by
        rwa [← notMem_closure_iff_nhdsWithin_eq_bot, hU.closed.closure_eq]
      simp [this]
  refine ⟨h.closed.union k.closed, h.cont.union_of_isClosed k.cont h.closed k.closed, fun x _ => ?_⟩
  rw [nhdsWithin_union]
  exact eventually_sup.mpr ⟨all h x, all k x⟩

def seam (y : Wheel p) : Set (Ray p) := {x | x.wheel = y}

lemma safe_seam (f : Steps (Ray p) B) (z : Wheel p) : Safe f (seam z) := by
  have eq {x y : Ray p} (hx : x ∈ seam z) (hy : y ∈ seam z) : x.t = y.t :=
    wheel_inj.mp (Eq.trans hx hy.symm)
  refine ⟨isClosed_eq continuous_wheel continuous_const, fun x hx =>
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono (fun _ hy => eq hx hy)), ?_⟩
  intro x hx
  obtain ⟨L,s,h⟩ := (step_iff _).mp f.step
  filter_upwards [continuous_face.continuousWithinAt.eventually (x.face.eventually_loc L),
    eventually_mem_nhdsWithin] with y e hy
  exact h ⟨e,fun _ _ => by rw [eq hx hy]⟩

lemma safe_away (f : Steps (Ray p) B) :
    ∃ s : Finset (Wheel p), ∀ K, IsClosed K → (∀ z ∈ s, Disjoint K (seam z)) →
      Safe f K := by
  classical
  obtain ⟨L,r,h⟩ := (step_iff _).mp f.step
  refine ⟨insert 0 (r.image (fun x : ℝ => (x : Wheel p))), ?_⟩
  intro K hc hd
  have ht (x : Ray p) (hx : x ∈ K) := continuousAt_t
    (show x.wheel ≠ 0 from disjoint_left.mp (hd 0 (by simp)) hx)
  refine ⟨hc,fun x hx => (ht x hx).continuousWithinAt, fun x hx => ?_⟩
  have stable (a : ℝ) (ha : a ∈ r) : ∀ᶠ y in 𝓝 x, y.t < a ↔ x.t < a := by
    have hne : x.t ≠ a := fun he =>
      disjoint_left.mp (hd a <| Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
        hx (show x.wheel = a from congrArg _ he)
    rcases lt_or_gt_of_ne hne with h|h
    · simpa only [h, iff_true] using (ht x hx).eventually (gt_mem_nhds h)
    · exact ((ht x hx).eventually (lt_mem_nhds h)).mono fun _ hy =>
        iff_of_false (not_lt.mpr (le_of_lt hy)) h.not_gt
  apply Eventually.filter_mono nhdsWithin_le_nhds
  exact ((continuous_face.continuousAt.eventually (x.face.eventually_loc L)).and
    ((eventually_all_finset r).mpr stable)).mono fun _ ⟨e,h'⟩ => h ⟨e,h'⟩

lemma Safe.cover (f : Steps (Ray p) B) (s : Finset (Set (Ray p))) :
    ∃ L, Safe f L ∧ ∀ K ∈ s, Safe f K → K ⊆ L := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨_,empty,by simp⟩
  | @insert K s _ ih =>
    obtain ⟨L,hL,h⟩ := ih
    by_cases hk : Safe f K
    · refine ⟨K ∪ L,hk.union hL, fun M hm hs => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact subset_union_left
      · exact (h M hm hs).trans subset_union_right
    · exact ⟨L,hL,fun M hm hs => h M
        ((Finset.mem_insert.mp hm).resolve_left (fun e => hk (e ▸ hs))) hs⟩

end Ray

namespace Patching

variable {S : Type*} [Ring S] (g : Patching (Ray p) S)
variable {B : Type*} (σ : ∀ x, B → g.germ x)

def Fits (s : Finset (Set (Ray p))) (f : Steps (Ray p) B) (a : S) : Prop :=
  ∀ K ∈ s, Ray.Safe f K → ∀ x ∈ K, g.at_ x a = σ x (f x)

theorem ray_patch (R : Subring S) (h : g.Separates R)
    (localize : ∀ b (K : Set (Ray p)), ContinuousOn Ray.t K → ∀ x ∈ K,
      ∃ a ∈ R, ∀ᶠ y in 𝓝[K] x, g.at_ y a = σ y b)
    (s : Finset (Set (Ray p))) (f : Steps (Ray p) B) : ∃ a ∈ R, g.Fits σ s f a := by
  obtain ⟨K,hK,hk⟩ := Ray.Safe.cover f s
  obtain ⟨a,ha,e⟩ := h.patch hK.closed.isCompact (fun x => σ x (f x))
    (fun x hx => by
      obtain ⟨a,ha,e⟩ := localize (f x) _ hK.cont x hx
      exact ⟨a,ha, (e.and (hK.step x hx)).mono (fun y ⟨g,k⟩ => by rw [g,k])⟩)
  exact ⟨a,ha,fun L hL hs x hx => e x (hk L hL hs hx)⟩

theorem ray_near {ι : Type*} {l : Filter ι}
    (f : Steps (Ray p) B) (a : ι → S)
    (ha : ∀ s, ∀ᶠ i in l, g.Fits σ s f (a i)) :
    g.Near Ray.seam l a (fun x => σ x (f x)) := by
  have ok (K) (hk : Ray.Safe f K) :=
    (ha {K}).mono fun _ hi => hi K (Finset.mem_singleton_self K) hk
  obtain ⟨s,hs⟩ := Ray.safe_away f
  exact ⟨fun y => ok _ (Ray.safe_seam f y),
    s,fun K hc hd => ok K (hs K hc hd)⟩
