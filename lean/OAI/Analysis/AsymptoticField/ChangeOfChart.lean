module

public import OAI.Analysis.AsymptoticField.MovingDomain
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Embedding


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace MovingDomain

/-! ## Compact containment -/
section
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
variable {A : Type} {A₀ : ℕ → Type} [Model A A₀]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]

section
variable {S K L U : Set X}

lemma Inset.sub (h : Inset S K) : K ⊆ S := by
  obtain ⟨_, _, h₁, h₂⟩ := h
  exact h₁.trans h₂

lemma Inset.mono (h : Inset S K) (h₁ : S ⊆ U) (h₂ : L ⊆ K) : Inset U L := by
  obtain ⟨_, hk, hs, ht⟩ := h
  exact ⟨_, hk, h₂.trans hs, ht.trans h₁⟩

lemma Inset.left (h : Inset S K) (h₁ : S ⊆ U) : Inset U K := h.mono h₁ .rfl

lemma Inset.right (h : Inset S K) (h₂ : L ⊆ K) : Inset S L := h.mono .rfl h₂

lemma Inset.empty : Inset S ∅ := ⟨_, kSet_empty, .rfl, empty_subset _⟩

lemma Inset.of_kSet (hk : KSet K) (hs : K ⊆ S) : Inset S K := ⟨_, hk, .rfl, hs⟩

lemma Inset.union (h : Inset S K) (g : Inset S L) : Inset S (K ∪ L) := by
  obtain ⟨_, hk, hs, ht⟩ := h
  obtain ⟨_, gk, gs, gt⟩ := g
  exact ⟨_, hk.union gk, union_subset_union hs gs, union_subset ht gt⟩

lemma Inset.prod {V P : Set T} (h : Inset S K) (g : Inset V P) :
    Inset (S ×ˢ V) (K ×ˢ P) := by
  obtain ⟨_, hk, hs, ht⟩ := h
  obtain ⟨_, gk, gs, gt⟩ := g
  exact ⟨_, hk.prod gk, prod_mono hs gs, prod_mono ht gt⟩

variable [Scale]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

lemma Inset.image {f : X → E} (h : Inset S K) (hf : NearlyInternalOn f S) :
    Inset (f '' S) (f '' K) := by
  obtain ⟨_, hk, hs, ht⟩ := h
  exact ⟨_, hk.image (hf.mono ht), image_mono hs, image_mono ht⟩

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

lemma Inset.isBounded (h : Inset S K) : Bornology.IsBounded K := by
  obtain ⟨_, hk, hs, _⟩ := h
  exact hk.isBounded.subset hs

lemma Inset.isClosed (h : Inset S K) (hu : IsOpen (S \ K)) : IsClosed K := by
  obtain ⟨L, hk, h₁, h₂⟩ := h
  rw [show K = L \ (S \ K) by grind]
  exact hk.isClosed.sdiff hu

/-- Pullback, restricted by another compact containment. -/
lemma Inset.preimage {S K : Set E} {U B : Set X} {f : X → E}
    (h : Inset S K) (ho : OpenRep S) (hu : OpenRep U)
    (hf : NearlyInternalOn f U) (g : Inset U B) :
    Inset (U ∩ f ⁻¹' S) (B ∩ f ⁻¹' K) := by
  obtain ⟨L, hl, hkl, hls⟩ := h
  obtain ⟨C, hc, hbc, hcu⟩ := g
  -- Points of C mapping to L: closed predicate on representatives.
  -- Interpolate into the outer open.
  have hnot := (hu.inter_preimage hf hl.cSet.openRep_compl).nOpen.not
  obtain ⟨_, ⟨p, hp⟩, h₁, h₂⟩ := (hc.closed_reps.and hnot).interpolation
    (hu.inter_preimage hf ho).nOpen (by
      rintro _ ⟨⟨x, hx, r⟩, hn⟩
      have : f x ∈ L := by_contra fun hf => hn ⟨x, ⟨hcu hx, hf⟩, r⟩
      exact ⟨x, ⟨hcu hx, hls this⟩, r⟩)
  refine ⟨shadow (fun i => {x | p i x}), ⟨_, ?_, rfl⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨_, _, r⟩ := h₂ u ((hp u).mpr hu)
    exact ⟨_, r⟩
  · intro x hx
    obtain ⟨u, r⟩ := exists_represents x
    exact ⟨u, (hp u).mp (h₁ u ⟨⟨x, hbc hx.1, r⟩, fun hn =>
      ((Rep.mem_iff r).mpr hn).2 (hkl hx.2)⟩), r⟩
  · rintro x ⟨u, hu, r⟩
    exact (Rep.mem_iff r).mpr (h₂ u ((hp u).mpr hu))

end

/-- Change of parameter base map. -/
def feed (f : A → T) (p : A × X) : T × X := (f p.1, p.2)

section
variable {U V : Set T} {S K L : Set (T × X)}

lemma Inlage.left (h : Inlage U S K) (hs : S ⊆ L)
    (ho : OpenRep L) (hl : ∀ ⦃p⦄, p ∈ L → p.1 ∈ U) : Inlage U L K :=
  ⟨h.op_base, ho, hl, h.sub.trans hs, fun _ hb hu => (h.inner hb hu).left hs⟩

lemma Inlage.union (h : Inlage U S K) (g : Inlage U S L) : Inlage U S (K ∪ L) :=
  ⟨h.op_base, h.op, h.time, union_subset h.sub g.sub, fun _ hb hu => by
    rw [union_inter_distrib_right]
    exact (h.inner hb hu).union (g.inner hb hu)⟩

lemma Inlage.prod {W C : Set X} (hu : OpenRep U) (hw : OpenRep W)
    (h : Inset W C) : Inlage U (U ×ˢ W) (U ×ˢ C) :=
  ⟨hu, hu.prod hw, fun _ hp => hp.1, prod_mono .rfl h.sub,
    fun _ hb hs =>
      ((Inset.of_kSet hb hs).prod h).right fun _ hp => ⟨hp.2.1, hp.1.2⟩⟩

lemma Inlage.world (h : Inlage U S K) : S ⊆ U ×ˢ univ :=
  fun _ hp => ⟨h.time hp, trivial⟩

variable [Scale]
variable [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelVectorSpace T T₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup A] [NormedSpace 𝓡 A] [ModelVectorSpace A A₀]

lemma Inset.slice (h : Inset S K) (ho : OpenRep S) (t : T) :
    Inset (fibre S t) (fibre K t) := by
  have hb := (h.image (f := Prod.snd) (by fun_prop)).left (subset_univ _)
  have hi := h.preimage ho OpenRep.univ (f := Prod.mk t) (by fun_prop) hb
  exact hi.mono inter_subset_right fun x hx => ⟨⟨(t, x), hx, rfl⟩, hx⟩

lemma Inlage.slice (h : Inlage U S K) (t : T) : Inset (fibre S t) (fibre K t) := by
  by_cases ht : t ∈ U
  · have g := (h.inner kSet_singleton (singleton_subset_iff.mpr ht)).slice h.op t
    exact g.right fun _ hx => ⟨hx, rfl, trivial⟩
  · exact Inset.empty.right fun _ hx => (ht (h.time (h.sub hx))).elim

omit [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelVectorSpace T T₀] in
lemma Inlage.full (h : Inlage U S K) : Inlage U (U ×ˢ univ) K :=
  h.left h.world (h.op_base.prod .univ) fun _ hp => hp.1

lemma Inlage.base (h : Inlage U S K) {D : Set A} {f : A → T} (hd : OpenRep D)
    (hf : NearlyInternalOn f D) (hm : MapsTo f D U) :
    Inlage D ((D ×ˢ univ) ∩ (feed f) ⁻¹' S) ((D ×ˢ univ) ∩ feed f ⁻¹' K) := by
  have hg : NearlyInternalOn (feed f) (D ×ˢ (univ : Set X)) := by
    have := hf.comp (f := @Prod.fst A X) (S := D ×ˢ univ) (by fun_prop) fun _ hp => hp.1
    unfold feed
    exact this.prod (by fun_prop)
  have he : OpenRep (D ×ˢ (univ : Set X)) := hd.prod .univ
  refine ⟨hd, he.inter_preimage hg h.op, fun _ hp => hp.1.1, fun _ hp => ⟨hp.1, h.sub hp.2⟩, ?_⟩
  intro B hb hs
  have hi := h.inner (hb.image (hf.mono hs)) (image_subset_iff.mpr (hs.trans hm))
  have hx := (hi.image (f := Prod.snd) (by fun_prop)).left (subset_univ _)
  apply (hi.preimage h.op he hg ((Inset.of_kSet hb hs).prod hx)).right
  rintro p ⟨⟨-, hp⟩, hb, -⟩
  have hr : feed f p ∈ K ∩ ((f '' B) ×ˢ univ) := ⟨hp, ⟨_, hb, rfl⟩, trivial⟩
  exact ⟨⟨hb, ⟨_, hr, rfl⟩⟩, hr⟩

lemma Inlage.restrict (h : Inlage U S K) (hv : OpenRep V) (hs : V ⊆ U) :
    Inlage V (S ∩ (V ×ˢ univ)) (K ∩ (V ×ˢ univ)) := by
  rw [inter_comm S, inter_comm K]
  exact h.base (f := id) hv (by fun_prop) hs

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] in
/-- Over each member of a countable parameter cover the core fits compactly. -/
lemma Inlage.cover (h : Inlage U S K) :
    ∃ W : ℕ → Set T, U = ⋃ i, W i ∧
      ∀ i, OpenRep (W i) ∧ Inset S (K ∩ (W i ×ˢ univ)) := by
  obtain ⟨W, B, he, g⟩ := OpenRep.cover h.op_base
  refine ⟨W, he, fun i => ⟨(g i).1, ?_⟩⟩
  apply (h.inner (g i).2.1 (g i).2.2.2).right
  exact inter_subset_inter .rfl (prod_mono (g i).2.2.1 .rfl)

end

end

/-! ## Support and extension by zero -/
section
open Function

variable {T X E : Type}

section
variable [Zero E] {S K L : Set X} {f g : X → E} {x : X}

lemma Inside.eq_zero (h : Inside S K f) (hs : x ∈ S) (hn : x ∉ K) :
    f x = 0 := by_contra fun hne => hn (h hs hne)

lemma inside_iff : Inside S K f ↔ ∀ x ∈ S, x ∉ K → f x = 0 :=
  ⟨fun h _ => h.eq_zero, fun h _ hx hne => by_contra fun hn => hne (h _ hx hn)⟩

lemma Inside.zero : Inside S K (fun _ => (0 : E)) := inside_iff.mpr fun _ _ _ => rfl

lemma Inside.mono (h : Inside S K f) (hs : L ⊆ S) : Inside L K f :=
  fun _ hx => h (hs hx)

lemma Inside.weaken (h : Inside S K f) (hs : K ⊆ L) : Inside S L f :=
  fun _ hx hne => hs (h hx hne)

lemma Inside.inter (h : Inside S K f) (g : Inside S L f) : Inside S (K ∩ L) f :=
  fun _ hx hne => ⟨h hx hne, g hx hne⟩

lemma Inside.congr (h : Inside S K f) (he : EqOn g f S) : Inside S K g :=
  inside_iff.mpr fun _ hx hn => (he hx).trans (h.eq_zero hx hn)

lemma Inside.support (h : Inside univ K f) : support f ⊆ K := fun _ => h trivial

lemma Inside.support_inter (h : Inside S K f) : S ∩ Function.support f ⊆ K :=
  fun _ hx => h hx.1 hx.2

lemma Inside.indicator (h : Inside S K f) : Inside univ K (S.indicator f) :=
  fun _ _ hne => h.support_inter (by rwa [← support_indicator])

lemma Inside.eventually_zero [TopologicalSpace X] (h : Inside S K f)
    (ho : IsOpen (S \ K)) (hs : x ∈ S) (hn : x ∉ K) : f =ᶠ[𝓝 x] 0 :=
  (eventually_mem_set.mpr (ho.mem_nhds (show x ∈ S \ K from ⟨hs, hn⟩))).mono fun _ hy =>
    h.eq_zero hy.1 hy.2

lemma Inside.of_local [TopologicalSpace X] {A : Type} [Zero A] {g : X → A}
    (h : Inside S K f) (ho : IsOpen (S \ K))
    (hg : ∀ x ∈ S, f =ᶠ[𝓝 x] 0 → g x = 0) : Inside S K g :=
  inside_iff.mpr fun _ hx hn => hg _ hx (h.eventually_zero ho hx hn)

lemma Inside.slice {S K : Set (T × X)} {f : T × X → E} (h : Inside S K f)
    (t : T) : Inside (fibre S t) (fibre K t) (freeze f t) :=
  fun _ hx hne => h hx hne

lemma Inside.of_imp {A : Type} [Zero A] {g : X → A}
    (h : Inside S K f) (hg : ∀ x ∈ S, f x = 0 → g x = 0) : Inside S K g :=
  inside_iff.mpr fun _ hx hn => hg _ hx (h.eq_zero hx hn)

end

section
variable {S K : Set X} {f g : X → E}

lemma Inside.neg [NegZeroClass E] (h : Inside S K f) : Inside S K (fun x => -f x) :=
  h.of_imp fun _ _ he => by rw [he, neg_zero]

lemma Inside.add [AddZeroClass E] (h : Inside S K f) (k : Inside S K g) :
    Inside S K (fun x => f x + g x) :=
  inside_iff.mpr fun _ hx hn => by rw [h.eq_zero hx hn, k.eq_zero hx hn, add_zero]

lemma Inside.sub [AddGroup E] (h : Inside S K f) (k : Inside S K g) :
    Inside S K (fun x => f x - g x) :=
  inside_iff.mpr fun _ hx hn => by rw [h.eq_zero hx hn, k.eq_zero hx hn, sub_zero]

lemma Inside.smul [Zero E] [SMulZeroClass T E] (h : Inside S K f) (a : X → T) :
    Inside S K (fun x => a x • f x) :=
  h.of_imp fun _ _ he => by rw [he, smul_zero]

variable [Scale] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma Inside.cd (h : Inside S K f) (ho : IsOpen (S \ K)) (d : X) :
    Inside S K (dirDerivWithin univ d f) :=
  h.of_local ho fun x _ he => by
    simp [AsymptoticField.dirDerivWithin, he.fderiv_eq (𝕜 := 𝓡)]

end

variable [Scale]
variable {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelVectorSpace T T₀]
variable {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

section
variable {S K : Set X} {f : X → E}

lemma Inset.gap (h : Inset S K) :
    ∃ V, OpenRep V ∧ Sᶜ ⊆ V ∧ V ⊆ Kᶜ := by
  obtain ⟨_, hk, h₁, h₂⟩ := h
  exact ⟨_, hk.cSet.openRep_compl, compl_subset_compl.mpr h₂, compl_subset_compl.mpr h₁⟩

lemma Inset.reg (h : Inset S K) (ho : OpenRep S) (hr : RegularOn f S)
    (hi : Inside univ K f) : Regular f := by
  obtain ⟨_, hk, h₁, h₂⟩ := h
  exact IsChange.regular_of_support ho hk h₂ hr (fun _ hn => h₁ (hi trivial hn))

lemma Inset.regular_indicator (h : Inset S K) (ho : OpenRep S) (hr : RegularOn f S)
    (hi : Inside S K f) : Regular (S.indicator f) :=
  h.reg ho (hr.congr fun _ hx => indicator_of_mem hx _) hi.indicator

end

variable {U : Set T} {S K : Set (T × X)} {f : T × X → E}

lemma Inlage.gap (h : Inlage U S K) :
    ∃ V, OpenRep V ∧ S ∪ V = U ×ˢ univ ∧ V ⊆ Kᶜ := by
  obtain ⟨W, he, g⟩ := h.cover
  choose V h₀ h₁ h₂ using fun i => (g i).2.gap
  refine ⟨⋃ i, V i ∩ (W i ×ˢ univ),
    .iUnion fun i => (h₀ i).inter ((g i).1.prod .univ), ?_, ?_⟩
  · apply Subset.antisymm (union_subset h.world ?_)
    · rw [he]
      rintro p ⟨hp, -⟩
      by_cases hs : p ∈ S
      · exact .inl hs
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact .inr (mem_iUnion.mpr ⟨i, h₁ i hs, hi, trivial⟩)
    · rw [he]
      exact iUnion_subset fun i _ hx => ⟨mem_iUnion.mpr ⟨i, hx.2.1⟩, trivial⟩
  · exact iUnion_subset fun i _ hx hn => h₂ i hx.1 ⟨hn, hx.2⟩

lemma Inlage.reg (h : Inlage U S K) (hr : RegularOn f S) (hi : Inside (U ×ˢ univ) K f) :
    RegularOn f (U ×ˢ univ) := by
  obtain ⟨V, hv, he, h₂⟩ := h.gap
  rw [← he] at hi ⊢
  refine hr.union ?_ h.op hv
  exact (RegularOn.const (0 : E)).congr fun _ hx =>
    hi.eq_zero (.inr hx) (h₂ hx)

lemma Inlage.reg_indicator (h : Inlage U S K) (hr : RegularOn f S) (hi : Inside S K f) :
    RegularOn (S.indicator f) (U ×ˢ univ) :=
  h.reg (hr.congr fun _ hp => indicator_of_mem hp _) (hi.indicator.mono (subset_univ _))

end

end MovingDomain

/-! ## Charts -/

open MovingDomain

variable [Scale] {S K T : Set AsymptoticVector3}
  {Y Z : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}
variable {E : Type} [NormedAddCommGroup E] {f g : AsymptoticVector3 → E}

lemma MovingDomain.put_off (hx : x ∉ Y '' S) : put S Y f x = 0 :=
  indicator_of_notMem hx _

namespace SpatialIntegral.IsChange

lemma isOpen (h : IsChange S Y) : IsOpen S := h.op.isOpen

lemma nhds (h : IsChange S Y) (hx : x ∈ S) : S ∈ 𝓝 x :=
  h.isOpen.mem_nhds hx

lemma regAt (h : IsChange S Y) (hx : x ∈ S) : RegularAt Y x :=
  h.reg.regAt (h.nhds hx)

lemma jacobian_congr (h : IsChange S Y) (he : EqOn Z Y S) (hx : x ∈ S) :
    jacobianWithin univ Z x = jacobianWithin univ Y x :=
  jacobianWithin_congr (he.eventuallyEq_of_mem (h.nhds hx))

lemma mono (h : IsChange S Y) (ho : OpenRep T) (hs : T ⊆ S) : IsChange T Y :=
  ⟨ho, h.reg.mono hs, h.inj.mono hs, fun _ hx => h.det _ (hs hx)⟩

lemma congr (h : IsChange S Y) (he : EqOn Z Y S) : IsChange S Z :=
  ⟨h.op, h.reg.congr he, h.inj.congr he.symm,
   fun _ hx => by rw [h.jacobian_congr he hx]; exact h.det _ hx⟩

lemma comp (g : IsChange T Z) (h : IsChange S Y) (hm : MapsTo Y S T) :
    IsChange S (Z ∘ Y) := by
  refine ⟨h.op, g.reg.comp h.reg hm, g.inj.comp h.inj hm, fun x hx => ?_⟩
  rw [jacobianWithin_comp (g.regAt (hm hx)).diff (h.regAt hx).diff, Matrix.det_mul]
  exact mul_ne_zero (g.det _ (hm hx)) (h.det _ hx)

lemma put_apply (h : IsChange S Y) (hx : x ∈ S) : put S Y f (Y x) = f x :=
  h.chartPush_apply hx

lemma eventually_put (h : IsChange S Y) (f : AsymptoticVector3 → E) (hx : x ∈ S) :
    (put S Y f ∘ Y) =ᶠ[𝓝 x] f :=
  mem_of_superset (h.nhds hx) fun _ hz => h.put_apply hz

lemma put_unique (h : IsChange S Y) (he : ∀ x ∈ S, g (Y x) = f x)
    (hz : ∀ y, y ∉ Y '' S → g y = 0) : put S Y f = g := by
  funext y
  by_cases hy : y ∈ Y '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [h.put_apply hx, he _ hx]
  · rw [put_off hy, hz _ hy]

lemma put_congr (h : IsChange S Y) (hy : EqOn Z Y S) (he : EqOn g f S) :
    put S Z g = put S Y f := by
  apply (h.congr hy).put_unique
  · intro x hx; rw [hy hx, h.put_apply hx, he hx]
  · rw [hy.image_eq]
    exact fun _ => put_off

lemma inside_put (h : IsChange S Y) (hi : Inside S K f) :
    Inside univ (Y '' K) (put S Y f) :=
  fun _ _ hn => h.support_chartPush hi.support_inter hn

lemma put_restrict (h : IsChange S Y) (ho : OpenRep T) (hs : T ⊆ S)
    (hi : Inside S T f) : put T Y f = put S Y f :=
  (h.mono ho hs).put_unique (fun _ hx => h.put_apply (hs hx))
    fun _ => (h.inside_put hi).eq_zero trivial

lemma put_comp (g : IsChange T Z) (h : IsChange S Y) (hm : MapsTo Y S T) :
    put S (Z ∘ Y) f = put T Z (put S Y f) := by
  apply (g.comp h hm).put_unique
  · intro x hx; rw [Function.comp_apply, g.put_apply (hm hx), h.put_apply hx]
  · rw [image_comp]
    have hi : Inside S S f := fun _ hx _ => hx
    exact fun _ => (g.inside_put ((h.inside_put hi).mono (subset_univ T))).eq_zero trivial

lemma inset_image (h : IsChange S Y) (hk : Inset S K) : Inset (Y '' S) (Y '' K) :=
  hk.image h.reg.ni

lemma eventually_put_off (h : IsChange S Y) (hk : Inset S K) (hi : Inside S K f)
    (hx : x ∉ Y '' S) : put S Y f =ᶠ[𝓝 x] 0 := by
  obtain ⟨_, hv, h₁, h₂⟩ := (h.inset_image hk).gap
  filter_upwards [hv.isOpen.mem_nhds (h₁ hx)] with _ hy
  exact (h.inside_put hi).eq_zero trivial (h₂ hy)

lemma inverse_rule (h : IsChange S Y) (he : LeftInvOn Z Y S) (hx : x ∈ S) :
    jacobianWithin univ Z (Y x) * jacobianWithin univ Y x = 1 := by
  have hr := h.reg.leftInv h.op h.bijective he
  rw [← jacobianWithin_comp (hr.regAt (h.opImage.isOpen.mem_nhds ⟨_, hx, rfl⟩)).diff
    (h.regAt hx).diff, jacobianWithin_congr
      (he.eqOn.eventuallyEq_of_mem (h.nhds hx)), jacobianWithin_id]

lemma inverse (h : IsChange S Y) (he : LeftInvOn Z Y S) : IsChange (Y '' S) Z := by
  refine ⟨h.opImage, h.reg.leftInv h.op h.bijective he,
    he.rightInvOn_image.injOn, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact left_ne_zero_of_mul (by rw [← Matrix.det_mul, h.inverse_rule he hx]; simp)

variable [NormedSpace 𝓡 E] {E₀ : ℕ → Type} [Model E E₀]

lemma reg_put_image (h : IsChange S Y) (hr : RegularOn f S) :
    RegularOn (put S Y f) (Y '' S) :=
  h.reg_chartPush_image hr

lemma regularAt_put (h : IsChange S Y) (hf : RegularOn f S) (hx : x ∈ S) :
    RegularAt (put S Y f) (Y x) :=
  (h.reg_put_image hf).regAt (h.opImage.isOpen.mem_nhds ⟨_, hx, rfl⟩)

variable [ModelVectorSpace E E₀]

lemma regular_put (h : IsChange S Y) (hk : Inset S K) (hr : RegularOn f S)
    (hi : Inside S K f) : Regular (put S Y f) :=
  (h.inset_image hk).reg h.opImage (h.reg_put_image hr) (h.inside_put hi)

lemma spaceable_put (h : IsChange S Y) (hk : Inset S K) (hr : NearlyInternalOn f S)
    (hi : Inside S K f) : Spaceable (put S Y f) := by
  obtain ⟨_, hc, ht, hs⟩ := hk
  exact h.spaceable_chartPush hc hs hr (hi.weaken ht).support_inter

end SpatialIntegral.IsChange

namespace MovingDomain

lemma put_map {F : Type} [NormedAddCommGroup F] (φ : E → F) (hz : φ 0 = 0) :
    put S Y (fun x => φ (f x)) x = φ (put S Y f x) :=
  congrFun (indicator_comp_of_zero (f := f ∘ Function.invFunOn Y S) hz) _

@[simp] lemma put_zero (S : Set AsymptoticVector3)
    (Y : AsymptoticVector3 → AsymptoticVector3) : put S Y (fun _ => (0 : E)) = 0 :=
  indicator_zero _ _

lemma put_add :
    put S Y (fun x => f x + g x) = fun x => put S Y f x + put S Y g x :=
  indicator_add _ _ _

lemma put_sub :
    put S Y (fun x => f x - g x) = fun x => put S Y f x - put S Y g x :=
  indicator_sub _ _ _

lemma put_smul {R : Type} [SMulZeroClass R E] (a : R) :
    put S Y (fun x => a • f x) = fun x => a • put S Y f x :=
  funext fun _ => put_map (a • ·) (smul_zero a)

lemma put_norm_le {A : ℝ}
    (ha : 0 ≤ A) (hb : ∀ x ∈ S, ‖f x‖ ≤ A) (y) :
    ‖put S Y f y‖ ≤ A := by
  by_cases h : y ∈ Y '' S
  · rw [put, chartPush, indicator_of_mem h]
    exact hb _ (Function.invFunOn_mem h)
  · rwa [put_off h, norm_zero]

namespace Place

lemma mono (h : Place S Y) (ho : OpenRep T) (hs : T ⊆ S) : Place T Y :=
  ⟨h.toIsChange.mono ho hs, fun _ hx => h.vol _ (hs hx)⟩

lemma congr (h : Place S Y) (he : EqOn Z Y S) : Place S Z :=
  ⟨h.toIsChange.congr he, fun _ hx => by rw [h.jacobian_congr he hx]; exact h.vol _ hx⟩

lemma comp (g : Place T Z) (h : Place S Y) (hm : MapsTo Y S T) : Place S (Z ∘ Y) :=
  ⟨g.toIsChange.comp h.toIsChange hm, fun _ hx => by
    rw [jacobianWithin_comp (g.regAt (hm hx)).diff (h.regAt hx).diff, Matrix.det_mul,
      g.vol _ (hm hx), h.vol _ hx, mul_one]⟩

lemma inverse (h : Place S Y) (he : LeftInvOn Z Y S) : Place (Y '' S) Z := by
  refine ⟨h.toIsChange.inverse he, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hd := congrArg Matrix.det (h.inverse_rule he hx)
  rwa [Matrix.det_mul, h.vol _ hx, mul_one, Matrix.det_one] at hd

lemma build (ho : OpenRep S) (hr : RegularOn Y S) (hi : InjOn Y S)
    (hv : ∀ x ∈ S, (jacobianWithin univ Y x).det = 1) : Place S Y :=
  ⟨⟨ho, hr, hi, fun _ hx => (hv _ hx).symm ▸ one_ne_zero⟩, hv⟩

lemma id (ho : OpenRep S) : Place S id :=
  build ho (by fun_prop) (injOn_id _) fun _ _ => by simp

end Place

end MovingDomain

/-! ## Densities -/

variable [NormedSpace 𝓡 E]

lemma MovingDomain.denPush_off (hx : x ∉ Y '' S) : denPush S Y f x = 0 :=
  put_off hx

namespace SpatialIntegral.IsChange

lemma denPush_apply (h : IsChange S Y) (hx : x ∈ S) :
    denPush S Y f (Y x) = |(jacobianWithin univ Y x).det|⁻¹ • f x :=
  h.put_apply hx

lemma denPush_congr (h : IsChange S Y) (hy : EqOn Z Y S) (he : EqOn g f S) :
    denPush S Z g = denPush S Y f :=
  h.put_congr hy fun _ hx => by rw [h.jacobian_congr hy hx, he hx]

lemma inside_denPush (h : IsChange S Y) (hi : Inside S K f) :
    Inside univ (Y '' K) (denPush S Y f) :=
  h.inside_put (hi.smul _)

lemma denPush_comp (g : IsChange T Z) (h : IsChange S Y) (hm : MapsTo Y S T) :
    denPush S (Z ∘ Y) f = denPush T Z (denPush S Y f) := by
  apply (g.comp h hm).put_unique
  · intro x hx
    rw [Function.comp_apply, g.denPush_apply (hm hx), h.denPush_apply hx,
      jacobianWithin_comp (g.regAt (hm hx)).diff (h.regAt hx).diff,
      Matrix.det_mul, abs_mul, mul_inv, mul_smul]
  · rw [image_comp]
    have hi : Inside S S f := fun _ hx _ => hx
    exact fun _ => (g.inside_denPush ((h.inside_denPush hi).mono (subset_univ T))).eq_zero trivial

lemma reg_inv_abs_det (h : IsChange S Y) :
    RegularOn (fun x => |(jacobianWithin univ Y x).det|⁻¹) S :=
  h.regularOn_abs_det.inv fun _ hx => abs_ne_zero.mpr (h.det _ hx)

variable {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]

lemma regular_denPush (h : IsChange S Y) (hk : Inset S K) (hr : RegularOn f S)
    (hi : Inside S K f) : Regular (denPush S Y f) :=
  h.regular_put hk (h.reg_inv_abs_det.smul hr) (hi.smul _)

end SpatialIntegral.IsChange

lemma MovingDomain.Place.denPush_eq (h : Place S Y) : denPush S Y f = put S Y f :=
  h.put_congr (eqOn_refl _ _) fun _ hx => by rw [h.vol _ hx, abs_one, inv_one, one_smul]

end AsymptoticField

end

end OAI.Analysis
