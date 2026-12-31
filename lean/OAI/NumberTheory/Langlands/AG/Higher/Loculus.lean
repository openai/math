module

public import OAI.NumberTheory.Langlands.AG.Higher.Fibers
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Loci and generic points on k-point sets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W : Space k}
    {S T : Set X.Pt} {s t : Set X.BasePts} {u : Set Y.BasePts}

/-- Intrinsic presentation as the locus of a k-point condition.
Use for locally closed s and Good spaces. -/
structure Patch [BM (Space k)] (j : Y ⟶ X) (s : Set X.BasePts) : Prop where
  mono : Mono j
  mem (y : Y.BasePts) : j.app y ∈ s
  lifts {Z : Space k} [Good Z] (f : Z ⟶ X) :
    (∀ z : Z.BasePts, f.app z ∈ s) → ∃ a : Z ⟶ Y, a ≫ j = f

abbrev co (s : Set X.BasePts) : loc s ⟶ X := locus.incl _

namespace Patch
variable [BM (Space k)] {j : Y ⟶ X}

lemma inj (h : Patch j s) :
    Function.Injective (j.app : Y.BasePts → X.BasePts) :=
  have := h.mono
  app_injective j

lemma comp (h : Patch j s) {a : Z ⟶ Y} (ha : Patch a u) :
    Patch (a ≫ j) (j.app '' u) where
  mono := have := h.mono; have := ha.mono; inferInstance
  mem z := ⟨_, ha.mem z, rfl⟩
  lifts f hf := by
    obtain ⟨b,rfl⟩ := h.lifts f (fun z => by
      obtain ⟨_,_,e⟩ := hf z; exact e ▸ h.mem _)
    obtain ⟨c,rfl⟩ := ha.lifts b fun z => by
      obtain ⟨y,hy,e⟩ := hf z; exact h.inj e ▸ hy
    exact ⟨c,rfl⟩

lemma base (h : Patch j s) {a : W ⟶ Z} {b : W ⟶ Y} {g : Z ⟶ X}
    (sq : IsPullback a b g j) : Patch a (g.app ⁻¹' s) where
  mono := sq.mono_fst_of_mono h.mono
  mem x := by
    change (a ≫ g).app x ∈ s
    rw [sq.w]
    exact h.mem _
  lifts f hf := by
    obtain ⟨_,e⟩ := h.lifts (f ≫ g) hf
    exact ⟨_,sq.lift_fst _ _ e.symm⟩

lemma of_comp (h : Patch j s) {a : Z ⟶ Y} (ha : Patch (a ≫ j) t) :
    Patch a (j.app ⁻¹' t) where
  mono := have := ha.mono; mono_of_mono a j
  mem x := ha.mem x
  lifts f hf := by
    have := h.mono
    obtain ⟨_,e⟩ := ha.lifts (f ≫ j) hf
    exact ⟨_, (cancel_mono j).mp e⟩

lemma id (X : Space k) : Patch (𝟙 X) Set.univ :=
  ⟨inferInstance, fun _ => trivial, fun f _ => ⟨f,rfl⟩⟩

lemma iso [Good Y] [Good Z] (h : Patch j s) {a : Z ⟶ X} (ha : Patch a s) :
    ∃ e : Y ≅ Z, e.hom ≫ a = j := by
  obtain ⟨f,hf⟩ := ha.lifts j h.mem
  obtain ⟨g,hg⟩ := h.lifts a ha.mem
  have := h.mono; have := ha.mono
  exact ⟨⟨f,g,(cancel_mono j).mp (by rw [Category.assoc,hg,hf]; rfl),
    (cancel_mono a).mp (by rw [Category.assoc,hf,hg]; rfl)⟩, hf⟩

end Patch

variable [BM (Space k)] [PlotAPI k] [Good X]

lemma all_tr (h : IsConstructible S) (he : ∀ x, x ∈ tr S) (x) : x ∈ S :=
  of_tr_sub .univ h (fun y _ => he y) (Set.mem_univ x)

omit [Good X] in
lemma patch_locus (h : IsConstructible S) :
    Patch (locus.incl S) (tr S) where
  mono := inferInstance
  mem y := locus.mem (ratPt y)
  lifts f hf := ⟨locus.lift f (all_tr (h.pre_noeth (continuous_ptMap f)) hf),rfl⟩

lemma patch (h : IsConstructible s) : Patch (co s) s := by
  simpa only [tr_coat h] using patch_locus (coat_c s)

variable [Good Y] {j : Y ⟶ X}

lemma tr_range (f : Y ⟶ X) :
    tr (Set.range (ptMap f)) = Set.range f.app := by
  simpa [tr] using tr_image f .univ

lemma c_range (f : Y ⟶ X) :
    IsConstructible (Set.range (f.app : Y.BasePts → X.BasePts)) := by
  simpa using c_image f .univ

lemma cp_range (f : Y ⟶ X) :
    IsConstructible (Set.range (ptMap f)) := by
  simpa using PlotAPI.image f .univ

lemma uc_closed {f : Y ⟶ X} (hf : UniversallyClosed f) :
    IsClosedMap (f.app : Y.BasePts → X.BasePts) := by
  intro s hs
  rw [← tr_coat hs.cstr, ← tr_image f (coat_c s)]
  exact (hf.isClosedMap _ (coat_closed hs)).preimage (rat_cont X)

lemma open_patch (h : OpenImm j) : Patch j (Set.range j.app) where
  mono := h.mono
  mem y := Set.mem_range_self y
  lifts f hf := h.exists_lift _ (of_tr_sub (cp_range f) (cp_range j)
    (by rw [tr_range,tr_range]; rintro z ⟨z,rfl⟩; exact hf z))

lemma open_range (h : OpenImm j) :
    IsOpen (Set.range (j.app : Y.BasePts → X.BasePts)) := by
  rw [← tr_range]
  exact h.pt.isOpen_range.preimage (rat_cont X)

namespace Patch

lemma loc_iso (h : Patch j s) (hs : IsLocallyClosed s) :
    ∃ e : Y ≅ loc s, e.hom ≫ co s = j :=
  have := loc_good hs
  h.iso (patch hs.cstr)

lemma pt (h : Patch j s) (hs : IsLocallyClosed s) :
    Set.range (ptMap j) = coat s := by
  obtain ⟨e,rfl⟩ := h.loc_iso hs
  rw [ptMap_comp', Set.range_comp,
    Set.range_eq_univ.mpr (show Function.Surjective (ptMap e.hom) from (ptHomeo e).surjective), Set.image_univ]
  exact range_ptMap_onSet _

lemma range (h : Patch j s) (hs : IsLocallyClosed s) : Set.range j.app = s := by
  rw [← tr_range,h.pt hs,tr_coat hs.cstr]

lemma uc (h : Patch j s) (hs : IsClosed s) : UniversallyClosed j := by
  obtain ⟨e,rfl⟩ := h.loc_iso hs.isLocallyClosed
  exact (ClosedImm.of_isIso _).universallyClosed.comp
    (PlotAPI.locus_uc (coat_closed hs))

lemma op (h : Patch j s) (hs : IsOpen s) : OpenImm j := by
  obtain ⟨e,rfl⟩ := h.loc_iso hs.isLocallyClosed
  exact (OpenImm.of_isIso _).comp (openImm_onSet (coat_open hs))

lemma pemb (h : Patch j s) (hs : IsLocallyClosed s) :
    IsEmbedding (ptMap j) := by
  obtain ⟨e,rfl⟩ := h.loc_iso hs
  rw [ptMap_comp']
  exact (PlotAPI.locus_emb (coat_lc hs)).comp (ptHomeo e).isEmbedding

lemma emb (h : Patch j s) (hs : IsLocallyClosed s) :
    IsEmbedding (j.app : Y.BasePts → X.BasePts) :=
  .of_comp (rat_app _) (rat_cont X) ((h.pemb hs).comp (rat_emb Y))

lemma image (h : Patch j s) (hs : IsLocallyClosed s) (hu : IsLocallyClosed u) :
    IsLocallyClosed (j.app '' u) :=
  hu.image (h.emb hs).isInducing (by rwa [h.range hs])

omit [Good X] [Good Y] [PlotAPI k] in
lemma sub [Good Z] (h : Patch j s) {a : Z ⟶ X} (ha : Patch a t) (he : t ⊆ s) :
    ∃ b : Z ⟶ Y, b ≫ j = a ∧ Patch b (j.app ⁻¹' t) := by
  obtain ⟨b,rfl⟩ := h.lifts a (fun z => he (ha.mem z))
  exact ⟨_,rfl,h.of_comp ha⟩

lemma pullback [Good Z] [Good W] (h : Patch j s) {g : Z ⟶ X}
    {a : W ⟶ Z} (ha : Patch a (g.app ⁻¹' s)) :
    ∃ b : W ⟶ Y, IsPullback a b g j := by
  have sq := pb.isPullback g j
  obtain ⟨e,he⟩ := ha.iso (h.base sq)
  subst a
  exact ⟨e.hom ≫ pb.snd g j, sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)⟩

end Patch

lemma wt_finite : Thin s 0 ↔ s.Finite := by
  constructor
  · intro h
    suffices ∀ W : Closeds X.BasePts, Thin (W : Set X.BasePts) 0 → (W:Set _).Finite from
      (this ⟨closure s,isClosed_closure⟩ (by change wt (closure s) ≤ _; rwa [wt_closure])).subset subset_closure
    intro W
    apply wellFounded_lt.induction W; clear W; intro W ih hs
    by_cases hi : IsPreirreducible (W : Set X.BasePts)
    · rcases (W : Set X.BasePts).eq_empty_or_nonempty with e|⟨x,hx⟩
      · rw [e]; exact Set.finite_empty
      have := wt_dense hi (Set.singleton_subset_iff.mpr hx) (by rw [wt_singleton]; exact hs)
      rw [isClosed_singleton.closure_eq] at this
      exact (Set.finite_singleton _).subset this
    simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hi
    obtain ⟨u,v,cu,cv,e,a,b⟩ := hi
    have he : (W : Set _) = (W:Set _) ∩ u ∪ (W:Set _) ∩ v := by
      rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left e]
    rw [he]
    exact (ih (W ⊓ ⟨u,cu⟩) (inf_lt_left.mpr (show ¬ W ≤ ⟨u,cu⟩ from a)) (hs.sub Set.inter_subset_left)).union
      (ih (W ⊓ ⟨v,cv⟩) (inf_lt_left.mpr (show ¬ W ≤ ⟨v,cv⟩ from b)) (hs.sub Set.inter_subset_left))
  · intro h
    induction s,h using Set.Finite.induction_on with
    | empty => exact .empty _
    | @insert x _ _ _ ih =>
      rw [← Set.singleton_union]
      exact (show Thin {x} 0 by rw [Thin,wt_singleton]; exact le_rfl).union ih

open Filter

/-- Generic k-point: small means lower weight in s. -/
def wide (s : Set X.BasePts) : Filter X.BasePts where
  sets := {t | s.Nonempty → wt (s \ t) < wt s}
  univ_sets := fun hs => by
    rw [Set.sdiff_univ,wt_empty]
    exact bot_lt_iff_ne_bot.mpr (wt_bot.not.mpr hs.ne_empty)
  sets_of_superset ha e hs := lt_of_le_of_lt (wt_mono (Set.sdiff_subset_sdiff_right e)) (ha hs)
  inter_sets ha hb hs := by
    rw [Set.sdiff_inter,wt_union]
    exact sup_lt_iff.mpr ⟨ha hs,hb hs⟩

lemma wide_ne (hs : s.Nonempty) : (wide s).NeBot := by
  constructor; intro e
  have hh : ∅ ∈ wide s := by rw [e]; trivial
  have := hh hs; simp at this

lemma wide_self (s : Set X.BasePts) : s ∈ wide s := by
  intro hs
  rw [Set.sdiff_self,wt_empty]
  exact bot_lt_iff_ne_bot.mpr (wt_bot.not.mpr hs.ne_empty)

lemma wide_avoid (h : wt t < wt s) :
    ∀ᶠ x in wide s, x ∉ t := by
  change tᶜ ∈ wide s
  intro _
  rw [Set.sdiff_compl]
  exact (wt_mono Set.inter_subset_right).trans_lt h

lemma wide_open {P : X.BasePts → Prop} (h : ∀ᶠ x in wide s, P x) :
    ∃ U ∈ wide s, IsOpen U ∧ ∀ x ∈ s ∩ U, P x := by
  refine ⟨(closure (s \ {x | P x}))ᶜ, ?_, isClosed_closure.isOpen_compl,
    fun x hx => by_contradiction fun e => hx.2 (subset_closure ⟨hx.1,e⟩)⟩
  intro hs
  rw [Set.sdiff_compl]; exact (wt_mono Set.inter_subset_right).trans_lt
    (by rw [wt_closure]; exact h hs)

lemma wide_fiber (f : Y ⟶ X) (h : IsConstructible u)
    {a d : ℤ} (hb : Thin u (d+a)) (hs : (a : WithBot ℤ) ≤ wt s) :
    ∀ᶠ x in wide s, Thin (u ∩ f.app ⁻¹' {x}) d := by
  let t := {x | ¬ Thin (u ∩ f.app ⁻¹' {x}) d}
  have ct : IsConstructible t := c_level f h (fun e => ¬e ≤ d)
  let v := u ∩ f.app ⁻¹' t
  have e : f.app '' v = t := by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨y,hy,rfl⟩; exact hy.2
    rcases (u ∩ f.app ⁻¹' {x}).eq_empty_or_nonempty with he|⟨y,hy,he⟩
    · exact (hx (by rw [he]; exact .empty _)).elim
    obtain rfl : f.app y = x := he
    exact ⟨_, ⟨hy,hx⟩,rfl⟩
  have le : wt t + ((d+1 : ℤ) : WithBot ℤ) ≤ wt v := by
    rw [← e]
    apply fiber_lower f (h.inter (c_pre _ ct))
    rw [e]; intro x hx
    apply le_trans _ (wt_mono (show u ∩ f.app ⁻¹' {x} ⊆ v ∩ f.app ⁻¹' {x} by
      rintro y ⟨hy, (he : f.app y = x)⟩; subst x; exact ⟨⟨hy,hx⟩,rfl⟩))
    have : ¬ wt (u ∩ f.app ⁻¹' {x}) ≤ (d : WithBot ℤ) := hx
    generalize wt (u ∩ f.app ⁻¹' {x}) = b at this ⊢
    cases b
    · exact (this bot_le).elim
    rw [WithBot.coe_le_coe] at this ⊢
    omega
  have : wt t < wt s := by
    by_contra! h
    have := (add_le_add (hs.trans h) le_rfl).trans (le.trans (hb.sub Set.inter_subset_left))
    rw [← WithBot.coe_add,WithBot.coe_le_coe] at this
    omega
  exact (wide_avoid this).mono fun _ h => not_not.mp h

lemma wide_window (h : IsPreirreducible s) (ho : IsOpen t) (ht : (s ∩ t).Nonempty) :
    t ∈ wide s := by
  intro _
  by_contra! he
  have l := (wt_dense h Set.sdiff_subset he).trans
    (closure_minimal (by exact fun _ hx => hx.2) ho.isClosed_compl)
  obtain ⟨_,hx,hx'⟩ := ht; exact l hx hx'

lemma wide_cstr (h : IsPreirreducible s) (ht : IsConstructible t) :
    t ∈ wide s ∨ tᶜ ∈ wide s := by
  induction ht using IsConstructible.empty_union_induction with
  | open_retrocompact t o _ =>
    by_cases he : (s ∩ t).Nonempty
    · exact .inl (wide_window h o he)
    exact .inr (mem_of_superset (wide_self s) (fun _ hx hy => he ⟨_,hx,hy⟩))
  | union _ _ _ _ ih jh =>
    rcases ih with ih|ih
    · exact .inl (mem_of_superset ih Set.subset_union_left)
    rcases jh with jh|jh
    · exact .inl (mem_of_superset jh Set.subset_union_right)
    exact .inr (by rw [Set.compl_union]; exact inter_mem ih jh)
  | compl _ _ ih => rw [compl_compl,or_comm]; exact ih

lemma wide_full (h : IsPreirreducible s) (ht : IsConstructible t) (hsub : t ⊆ s)
    (hwt : wt s ≤ wt t) : t ∈ wide s := by
  rcases wide_cstr h ht with he|he
  · exact he
  intro hs; have := he hs
  rw [Set.sdiff_compl, Set.inter_eq_self_of_subset_right hsub] at this
  exact (this.not_ge hwt).elim
