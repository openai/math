module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Generation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cut.Intersections

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {X Y Z W : Sch R} {f : R →+* S}

structure Defines (I : Idl X) (u : Y ⟶ X) : Prop where
  closed : IsClosedImmersion u.scheme.left
  range {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) :
    x ∈ Set.range (u.app f) ↔ I.val x = ⊥

lemma le_test {A B : Ideal S}
    (h : ∀ {T : Type} [CommRing T] (i : S →+* T), B.map i = ⊥ → A.map i = ⊥) :
    A ≤ B := by
  simpa only [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, le_refl, forall_true_left]
    using h (Ideal.Quotient.mk B)

lemma eq_test {A B : Ideal S}
    (h : ∀ {T : Type} [CommRing T] (i : S →+* T), A.map i = ⊥ ↔ B.map i = ⊥) :
    A = B :=
  (le_test (fun i => (h i).mpr)).antisymm (le_test (fun i => (h i).mp))

lemma exists_defines (u : Y ⟶ X) [IsClosedImmersion u.scheme.left] :
    ∃ I : Idl X, Defines I u := by
  choose v h using fun {S} [CommRing S] {f : R →+* S} (x : X.pt f) => u.exists_ideal x
  simp only [← Ideal.map_eq_bot_iff_le_ker] at h
  refine ⟨⟨fun x => v x, fun x i e => eq_test (fun j => ?_)⟩,inferInstance,fun x => ?_⟩
  · rw [← h _ _ rfl,Sch.map_map,h,Ideal.map_map]
  · simpa using! h x (.id _) rfl

namespace Defines

variable {I J : Idl X} {u : Y ⟶ X}

lemma mono (h : Defines I u) : Mono u := by
  have := h.closed
  exact (Sch.mono_scheme_iff _).mp inferInstance

lemma inj (h : Defines I u) : Function.Injective (u.app f) :=
  (Sch.mono_iff_app _).mp h.mono f

lemma im_inj (h : Defines I u) : Function.Injective (im u) := by
  have := h.closed
  exact u.scheme.left.isClosedEmbedding.injective

lemma zero (h : Defines I u) : I.pull u = ⊥ :=
  Idl.ext_val fun y => (h.range _).mp ⟨y,rfl⟩

lemma factor (h : Defines I u) (v : Z ⟶ X) :
    (∃ t : Z ⟶ Y, t ≫ u = v) ↔ I.pull v = ⊥ := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [Idl.pull_comp,h.zero,Idl.pull_bot]
  intro e
  choose g hg using fun {S} [CommRing S] {f : R →+* S} (z : Z.pt f) =>
    (h.range (v.app _ z)).mpr (show (I.pull v).val z = ⊥ by rw [e]; rfl)
  exact ⟨⟨fun _ z => g z, fun i e z => h.inj (by rw [u.naturality,hg,hg,v.naturality])⟩,
    Sch.hom_ext fun _ z => hg z⟩

lemma le (h : Defines I u) (J : Idl X) :
    J ≤ I ↔ J.pull u = ⊥ := by
  refine ⟨fun e => bot_unique ((Idl.pull_mono e u).trans_eq h.zero),
    fun e p => le_test (fun i z => ?_)⟩
  obtain ⟨y,m⟩ := (h.range _).mpr ((I.nat _ i rfl).symm.trans z)
  exact (J.nat _ i rfl).trans (by rw [← m,← Idl.val_pull,e]; rfl)

lemma unique (h : Defines I u) (g : Defines J u) : I = J :=
  le_antisymm ((g.le _).mpr h.zero) ((h.le _).mpr g.zero)

lemma pull {p : W ⟶ Y} {q : W ⟶ Z} {v : Z ⟶ X}
    (h : Defines I u) (sq : Sch.PtPullback p q u v) :
    Defines (I.pull v) q where
  closed := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.scheme h.closed
  range z := by
    rw [Idl.val_pull,← h.range]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨p.app _ w, congr($(sq.w).app _ w)⟩
    · rintro ⟨y,e⟩
      obtain ⟨w,_,rfl⟩ := sq.lift y z e
      exact Set.mem_range_self w

lemma pb {p : W ⟶ Y} {q : W ⟶ Z} {v : Z ⟶ X}
    (h : Defines I u) (g : Defines (I.pull v) q) (e : p ≫ u = q ≫ v) :
    Sch.PtPullback p q u v where
  w := e
  ext _ r := g.inj r
  lift y z r := by
    obtain ⟨w,rfl⟩ := (g.range z).mpr ((h.range _).mp ⟨y,r⟩)
    exact ⟨w,h.inj ((congr($(e).app _ w)).trans r.symm),rfl⟩

lemma pbLift {q : W ⟶ Z} {v : Z ⟶ X}
    (h : Defines I u) (g : Defines (I.pull v) q) :
    ∃ p : W ⟶ Y, Sch.PtPullback p q u v := by
  obtain ⟨p,e⟩ := (h.factor (q ≫ v)).mpr g.zero
  exact ⟨p,h.pb g e⟩

lemma mem (h : Defines I u) (q) : im u q ∈ I.V := by
  rw [← Idl.mem_pull,h.zero, Idl.mem,Idl.st_bot]
  exact bot_ne_top

lemma lift (h : Defines I u) {p} (hp : p ∈ I.V) : ∃ q, im u q = p := by
  obtain ⟨K,_,a,x,rfl⟩ := Sch.exists_support_field p
  obtain ⟨y,rfl⟩ := (h.range x).mpr
    ((Ideal.eq_bot_or_top _).resolve_right ((I.support x).mpr hp))
  exact ⟨_,(Sch.support_app u y).symm⟩

lemma V (h : Defines I u) : I.V = Set.range (im u) :=
  Set.Subset.antisymm (fun _ => h.lift) (Set.range_subset_iff.mpr h.mem)

lemma surj (h : Defines I u) {p q} (e : im u q = p) :
    Function.Surjective (sm u e) := by
  have := h.closed
  subst p
  change Function.Surjective (u.stalkMap rfl).toRingHom
  rw [u.stalkMap_eq]
  exact u.scheme.left.stalkMap_surjective q

lemma ker (h : Defines I u) {p q} (e : im u q = p) :
    RingHom.ker (sm u e) = I.st p := by
  apply le_antisymm _ ((Ideal.map_eq_bot_iff_le_ker _).mp
    (by rw [← Idl.st_pull,h.zero,Idl.st_bot]))
  let j := Ideal.Quotient.mkₐ R (I.st p)
  have ne : I.st p ≠ ⊤ := e ▸ h.mem q
  have : Nontrivial (_ ⧸ I.st p) := Ideal.Quotient.nontrivial_iff.mpr ne
  have := IsLocalHom.of_surjective j.toRingHom Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective j.toRingHom Ideal.Quotient.mk_surjective
  obtain ⟨y,w⟩ := (h.range (X.mapPts j (X.localPt p))).mpr
    ((I.nat _ _ j.comp_algebraMap).symm.trans
      ((Ideal.map_eq_bot_iff_le_ker _).mpr Ideal.mk_ker.ge))
  have b : Y.support y = q := h.im_inj (by
    rw [e,im,← Sch.support_app,w]
    exact (Sch.support_map_localPt_iff _ _).mpr ‹_›)
  obtain ⟨i,rfl⟩ := Sch.exists_mapPts_localPt (x:=y) (p:=q) (by rw [b])
  have eq : i.comp (sm u e) = j := by
    apply X.localPt_inj' p
    rw [← Sch.mapPts_mapPts,sm_pt,← Sch.NatHom.onPts_mapPts]
    exact w
  intro r hr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change j r = 0
  rw [← eq,AlgHom.comp_apply,RingHom.mem_ker.mp hr,map_zero]

end Defines

lemma defines_cuts {ι : Type} [Finite ι] {C : ι → Cut X} {u : Y ⟶ X} :
    Defines (⨆ i, sign (C i).s) u ↔ Cut.CutBy C u := by
  constructor
  · exact fun h => ⟨h.mono,fun x => by simp [h.range, sign_zero, Cut.Zero]⟩
  · exact fun h => ⟨h.closed,fun x => by simp [h.range, sign_zero, Cut.Zero]⟩

lemma defines_one {c : Cut X} {u : Y ⟶ X} :
    Defines (sign c.s) u ↔ Cut.CutBy c.single u := by
  rw [← defines_cuts]
  simp only [Cut.single, iSup_const]

lemma defines_zero (c : Cut X) : Defines (sign c.s) c.ι :=
  defines_one.mpr c.cutBy_ι

lemma Idl.zero [IsNoetherianRing R] [QuasiCompact X.scheme.hom]
    (I : Idl X) (h : QProj X) :
    ∃ (Y : Sch R) (u : Y ⟶ X), Defines I u := by
  obtain ⟨M,ι,_,t,rfl⟩ := I.generated h
  exact ⟨_,_,(defines_cuts (C:=fun i => ⟨M,t i⟩)).mpr (Cut.cutBy_meet (fun i => ⟨M,t i⟩))⟩

lemma Defines.equations {I : Idl X} {u : Y ⟶ X} (h : Defines I u)
    (x : X.pt f) (K : Ideal S)
    (eq : ∀ {T : Type} [CommRing T] (i : S →+* T),
      X.map i rfl x ∈ Set.range (u.app _) ↔ K ≤ RingHom.ker i) :
    I.val x = K :=
  eq_test fun i => by rw [I.nat _ _ rfl, ← h.range, eq, Ideal.map_eq_bot_iff_le_ker]

open IsLocalRing
variable {k : Type} [Field k] {X Y : Sch k}

set_option backward.isDefEq.respectTransparency false in
private lemma field_base (p : X.scheme.left) :
    ∃ e : CommRingCat.of k ≅ (Spec (.of k)).presheaf.stalk (X.scheme.hom p),
      algebraMap k (X.stalk p) = (X.scheme.hom.stalkMap p).hom.comp e.hom.hom := by
  have aux (x : Spec (.of k)) :
      ∃ e : CommRingCat.of k ≅ (Spec (.of k)).presheaf.stalk x,
        Spec.map e.hom = (Spec (.of k)).fromSpecStalk x := by
    have h : x = closedPoint k := Subsingleton.elim (α:=PrimeSpectrum k) _ _
    subst x
    exact ⟨(stalkClosedPointIso _).symm,Spec_stalkClosedPointIso _⟩
  obtain ⟨e,eq⟩ := aux (X.scheme.hom p)
  refine ⟨e,spMap_injective ?_⟩
  rw [spMap_comp]
  change spMap (spPreimage _) = Spec.map (X.scheme.hom.stalkMap p) ≫ Spec.map e.hom
  rw [eq,Scheme.SpecMap_stalkMap_fromSpecStalk,spMap_spPreimage]

lemma field_formally (p : X.scheme.left) :
    (X.scheme.hom.stalkMap p).hom.FormallySmooth ↔ Algebra.FormallySmooth k (X.stalk p) := by
  obtain ⟨e,h⟩ := field_base p
  rw [← RingHom.formallySmooth_algebraMap,h]
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso e.hom _).symm

lemma field_ess [LocallyOfFiniteType X.scheme.hom] (p : X.scheme.left) :
    Algebra.EssFiniteType k (X.stalk p) := by
  obtain ⟨e,h⟩ := field_base p
  rw [← RingHom.essFiniteType_algebraMap,h]
  exact (RingHom.EssFiniteType.respectsIso.cancel_left_isIso e.hom _).mpr
    (LocallyOfFiniteType.stalkMap _ _)

lemma smooth_iff [LocallyOfFiniteType X.scheme.hom] :
    Smooth X.scheme.hom ↔ ∀ p, Algebra.FormallySmooth k (X.stalk p) := by
  have : LocallyOfFinitePresentation X.scheme.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← top_le_iff]
  simp only [← field_formally]
  exact ⟨fun h p => @h p trivial, fun h p _ => h p⟩

instance field_fine [Smooth X.scheme.hom] (p : X.scheme.left) : Fine k (X.stalk p) := by
  have := smooth_iff.mp ‹_› p
  have := field_ess p
  exact ⟨⟩

def Idl.Neat (I : Idl X) : Prop :=
  ∀ p, Clean k (I.st p)

lemma Defines.smooth {I : Idl X} {u : Y ⟶ X} [Smooth X.scheme.hom] (h : Defines I u) :
    Smooth Y.scheme.hom ↔ I.Neat := by
  have := h.closed
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have atpt (q) : Clean k (I.st (im u q)) ↔ Algebra.FormallySmooth k (Y.stalk q) := by
    rw [← h.ker rfl]
    exact clean_ker_iff (h.surj rfl)
  rw [smooth_iff]
  simp only [← atpt]
  refine ⟨fun g p => ?_, fun g q => g _⟩
  by_cases hp : p ∈ I.V
  · obtain ⟨q,rfl⟩ := h.lift hp; exact g q
  · rw [(I.not_mem _).mp hp]
    exact ⟨0,⟨by simp,by simp [sq]⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
