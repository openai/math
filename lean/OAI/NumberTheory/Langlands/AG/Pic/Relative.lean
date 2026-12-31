module

public import OAI.NumberTheory.Langlands.AG.AmpleAbsolute
public import OAI.NumberTheory.Langlands.AG.QuasiAffine
public import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Relative ampleness in terms of Picard classes
-/

public section

open OAI.NumberTheory.Langlands

open _root_.CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG.Pic

open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

structure IsRelAmple (f : X ⟶ Y) (ξ : Pic X) : Prop where
  ample_sq {U V : Space k} {i : U ⟶ X} {b : U ⟶ V} {j : V ⟶ Y}
    (sq : IsPullback i b f j) (h : IsAffine V) : (pull i ξ).IsAmple

variable {f : X ⟶ Y} {g : Y ⟶ Z} {ξ η : Pic X}

lemma isRelAmple_cls {L : QC.Line X} : IsRelAmple f L.cls ↔ RelAmple f L :=
  ⟨fun h _ _ _ _ _ sq ha => isAmple_cls.mp (h.ample_sq sq ha),
   fun h => ⟨fun sq ha => isAmple_cls.mpr (h sq ha)⟩⟩

lemma isRelAmple_zero : IsRelAmple f 0 ↔ QuasiAffine f :=
  isRelAmple_cls

lemma isRelAmple_pos_iff {n : ℤ} (hn : 0 < n) :
    IsRelAmple f (n • ξ) ↔ IsRelAmple f ξ := by
  constructor <;> intro h <;> constructor <;> intro _ _ _ _ _ sq ha
  · simpa only [map_zsmul, isAmple_pos_iff hn] using h.ample_sq sq ha
  · rw [map_zsmul, isAmple_pos_iff hn]
    exact h.ample_sq sq ha

namespace IsRelAmple

lemma representable (h : IsRelAmple f ξ) : Representable f :=
  fun _ _ _ _ _ sq => (h.ample_sq sq (.spec _)).scheme

lemma quasiCompact (h : IsRelAmple f ξ) : QuasiCompact f := by
  intro _ _ _ _ _ sq
  have ha := h.ample_sq sq (.spec _)
  have := ha.scheme
  have := ha.compact
  exact isQuasiCompact _

lemma base (h : IsRelAmple f ξ) {a : W ⟶ X} {b : W ⟶ Z} {j : Z ⟶ Y}
    (sq : IsPullback a b f j) : IsRelAmple b (pull a ξ) where
  ample_sq t hz := by
    rw [← pull_comp]
    exact h.ample_sq (t.paste_horiz sq) hz

lemma pb (h : IsRelAmple f ξ) (j : Z ⟶ Y) :
    IsRelAmple (pb.snd f j) (pull (pb.fst f j) ξ) :=
  h.base (pb.isPullback _ _)

lemma ample (h : IsRelAmple f ξ) (hy : IsAffine Y) : ξ.IsAmple := by
  rw [← pull_id ξ]
  exact h.ample_sq (.of_horiz_isIso ⟨(Category.id_comp f).trans (Category.comp_id _).symm⟩) hy

lemma of_affine [TargetLocal (k := k) Affine] (hf : Affine f) (ξ : Pic X) : IsRelAmple f ξ where
  ample_sq sq ha := isAmple_affine ((hf.base sq).isAffine ha) _

lemma pull_affine (h : IsRelAmple f ξ) {i : Z ⟶ X} (hi : Affine i) :
    IsRelAmple (i ≫ f) (pull i ξ) where
  ample_sq {U V a b j} sq ha := by
    let t := pb.isPullback f j
    have hc := (h.ample_sq t ha).pull_affine (hi.base (sq.of_bot' t))
    rwa [← pull_comp, t.lift_fst, pull_comp] at hc

lemma of_comp (h : IsRelAmple (f ≫ g) ξ) (hg : Separated g) : IsRelAmple f ξ := by
  simpa only [← pull_comp, pb.lift_fst, pb.lift_snd, pull_id] using
    (h.pb g).pull_affine (hg.graph (f := f) rfl).affine

lemma of_ample (h : ξ.IsAmple) (hy : Separated (toPt Y)) : IsRelAmple f ξ where
  ample_sq sq ha :=
    h.pull_affine ((Affine.of_comp (ha.affine IsAffine.pt _) hy).base sq.flip)

lemma iff_affine (hy : IsAffine Y) : IsRelAmple f ξ ↔ ξ.IsAmple :=
  ⟨fun h => h.ample hy, fun h => of_ample h (hy.affine IsAffine.pt _).separated⟩

lemma factor {V U : Space k} {j : V ⟶ Y}
    (h : IsRelAmple (pb.snd f j) (pull (pb.fst f j) ξ))
    {b : U ⟶ Z} {a : U ⟶ X} {t : Z ⟶ Y} (sq : IsPullback a b f t)
    (i : Z ⟶ V) (e : i ≫ j = t) : IsRelAmple b (pull a ξ) := by
  subst t
  let q := pb.isPullback f j
  simpa only [← pull_comp, q.lift_fst] using h.base (sq.of_right' q)

variable [TargetLocal (k := k) Affine]

lemma add (h : IsRelAmple f ξ) (h' : IsRelAmple f η) : IsRelAmple f (ξ + η) where
  ample_sq sq ha := by rw [map_add]; exact (h.ample_sq sq ha).add (h'.ample_sq sq ha)

lemma add_free (h : IsRelAmple f ξ) (h' : η.Free) : IsRelAmple f (ξ + η) where
  ample_sq sq ha := by rw [map_add]; exact (h.ample_sq sq ha).add_free (h'.pull _)

lemma add_pull (h : IsRelAmple f ξ) (μ : Pic Y) : IsRelAmple f (ξ + pull f μ) where
  ample_sq sq ha := by
    rw [map_add, ← pull_comp, sq.w, pull_comp]
    exact (h.ample_sq sq ha).add_free ((free_affine ha _).pull _)

variable [ProjFacts k]

lemma all (h : IsRelAmple f 0) (ξ : Pic X) : IsRelAmple f ξ where
  ample_sq sq ha := isAmple_all (by simpa only [map_zero] using h.ample_sq sq ha) _

lemma separated [TargetLocal (k := k) Separated] (h : IsRelAmple f ξ) : Separated f := by
  apply TargetLocal.mk_local h.representable.relZariski
  intro _ y
  apply ZLocal.of_forall
  intro _ φ
  have := (h.ample_sq (pb.isPullback f (ofPoint (Y.map φ y))) (.spec _)).qcSepScheme
  exact AG.separated _

end IsRelAmple

end OAI.NumberTheory.Langlands.AG.Pic

/-! ## Locality and ampleness over an ample base
-/

open _root_.CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG.Pic

open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

/-- Locally relatively ample near a point. -/
@[expose] def IsRelAmpleNear (f : X ⟶ Y) (ξ : Pic X) (q : Y.Pt) : Prop :=
  ∃ (U : Space k) (j : U ⟶ Y), OpenImm j ∧ q ∈ Set.range (ptMap j) ∧
    IsRelAmple (pb.snd f j) (pull (pb.fst f j) ξ)

variable {f : X ⟶ Y} {ξ : Pic X} {μ : Pic Y}

lemma IsRelAmple.near (h : IsRelAmple f ξ) (p : Y.Pt) : IsRelAmpleNear f ξ p :=
  ⟨_, _, .of_isIso (𝟙 Y), ⟨p, ptMap_id p⟩, h.pb _⟩

lemma IsRelAmpleNear.base {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y} (sq : IsPullback a b f g)
    {p : Z.Pt} (h : IsRelAmpleNear f ξ (ptMap g p)) : IsRelAmpleNear b (pull a ξ) p := by
  obtain ⟨_, j, hj, hp, ha⟩ := h
  refine ⟨_, _, hj.pb_fst g, ?_, ?_⟩
  · rw [(pb.isPullback _ _).range_ptMap]
    exact hp
  · rw [← pull_comp]
    exact ha.factor ((pb.isPullback _ _).paste_horiz sq) _ (pb.isPullback _ _).w.symm

variable [ProjFacts k] [TargetLocal (k := k) Affine] [TargetLocal (k := k) Separated]

lemma eventually_isAmple_of_local (hz : RelZariski f) (hm : μ.IsAmple)
    (h : ∀ q, IsRelAmpleNear f ξ q) :
    ∀ᶠ n : ℤ in atTop, (ξ + n • pull f μ).IsAmple := by
  have := hm.qcSepScheme
  have : QcSepScheme X := by
    apply QcSepScheme.of_base (f := f)
    · exact TargetLocal.of_open_at Representable hz fun q =>
        let ⟨_, _, hj, hq, ha⟩ := h q
        ⟨_, _, hj, hq, ha.representable⟩
    · exact TargetLocal.of_open_at QuasiCompact hz fun q =>
        let ⟨_, _, hj, hq, ha⟩ := h q
        ⟨_, _, hj, hq, ha.quasiCompact⟩
    · exact TargetLocal.of_open_at Separated hz fun q =>
        let ⟨_, _, hj, hq, ha⟩ := h q
        ⟨_, _, hj, hq, ha.separated⟩
  refine ClearsCuts.eventually_isAmple
    (SectionExtension.clearsCuts (sectionExtension X)) fun p => ?_
  obtain ⟨_, j, hj, hq, ha⟩ := h (ptMap f p)
  obtain ⟨V, hc, hp, hs, hv⟩ := hm.basis hj.isOpen hq
  obtain ⟨l, hl⟩ := hj.exists_lift (Y.onSet V).ι ((range_ptMap_onSet _).le.trans hs)
  refine ⟨_, _, hv.openImm.pb_fst f, ?_⟩
  rw [(pb.isPullback _ _).range_ptMap, range_ptMap_onSet]
  exact ⟨hp, hc.pull f, ((ha.factor (pb.isPullback _ _) l hl).ample hv.affine).positive⟩

lemma IsRelAmple.eventually_isAmple (h : IsRelAmple f ξ) (hm : μ.IsAmple) :
    ∀ᶠ n : ℤ in atTop, (ξ + n • pull f μ).IsAmple :=
  eventually_isAmple_of_local h.representable.relZariski hm h.near

lemma isRelAmple_of_local (hz : RelZariski f) (h : ∀ q, IsRelAmpleNear f ξ q) :
    IsRelAmple f ξ where
  ample_sq sq ha := by
    obtain ⟨_, hn⟩ := (eventually_isAmple_of_local (hz.base sq) (isAmple_affine ha 0)
      (fun _ => (h _).base sq)).exists
    simpa only [map_zero, smul_zero, add_zero] using hn

lemma IsRelAmple.eventually_comp_sq {η : Pic Z} {g : Z ⟶ X} (hg : IsRelAmple g η)
    (hf : IsRelAmple f ξ) {V : Space k} {j : V ⟶ Y}
    {i : W ⟶ Z} {b : W ⟶ V} (t : IsPullback i b (g ≫ f) j) (ha : IsAffine V) :
    ∀ᶠ n : ℤ in atTop, (pull i (η + n • pull g ξ)).IsAmple := by
  let sq := pb.isPullback f j
  let sq' := t.of_bot' sq
  refine ((hg.base sq').eventually_isAmple (hf.ample_sq sq ha)).mono fun n hn => ?_
  rw [map_add, map_zsmul, ← pull_comp, sq'.w, pull_comp]
  exact hn

variable [IsScheme Y] [CompactSpace Y.Pt]

lemma eventually_isRelAmple_of_chart {ι : Type*} {l : Filter ι} {c : ι → Pic X}
    (hz : RelZariski f)
    (h : ∀ a : Chart Y, ∀ᶠ n in l, (pull (pb.fst f a.ι) (c n)).IsAmple) :
    ∀ᶠ n in l, IsRelAmple f (c n) := by
  suffices ∀ᶠ n in l, ∀ q, IsRelAmpleNear f (c n) q from
    this.mono fun _ => isRelAmple_of_local hz
  refine eventually_forall_compact fun p => ?_
  obtain ⟨a, hp⟩ := Chart.cover p
  exact ⟨_, a.openImm.isOpen, a.range_ptMap.ge hp,
    (h a).mono fun _ hn _ hq => ⟨_, _, a.openImm, hq, (IsRelAmple.iff_affine (.spec _)).mpr hn⟩⟩

lemma IsRelAmple.perturb (h : IsRelAmple f ξ) (η : Pic X) :
    ∀ᶠ n : ℤ in atTop, IsRelAmple f (η + n • ξ) := by
  refine eventually_isRelAmple_of_chart h.representable.relZariski fun a => ?_
  simp only [map_add, map_zsmul]
  exact (h.ample_sq (pb.isPullback _ _) (.spec _)).perturb _

lemma IsRelAmple.eventually_comp {η : Pic Z} {g : Z ⟶ X} (hg : IsRelAmple g η)
    (hf : IsRelAmple f ξ) :
    ∀ᶠ n : ℤ in atTop, IsRelAmple (g ≫ f) (η + n • pull g ξ) := by
  have hr := hg.representable.comp hf.representable
  refine eventually_isRelAmple_of_chart hr.relZariski fun a => ?_
  exact hg.eventually_comp_sq hf (pb.isPullback _ _) (.spec _)

end OAI.NumberTheory.Langlands.AG.Pic

/-! ## Products and pullback along quasi-affine maps
-/

open _root_.CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG.Pic

open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}
  [ProjFacts k] [TargetLocal (k := k) Affine] [TargetLocal (k := k) Separated]

lemma IsRelAmple.product {f : X ⟶ Z} {g : Y ⟶ Z} {ξ : Pic X} {η : Pic Y}
    (hf : IsRelAmple f ξ) (hg : IsRelAmple g η)
    {a : W ⟶ X} {b : W ⟶ Y} (sq : IsPullback a b f g) :
    IsRelAmple (a ≫ f) (pull a ξ + pull b η) where
  ample_sq t ha := by
    have t' := t
    rw [sq.w] at t'
    obtain ⟨n, hn, h, h'⟩ := ((eventually_gt_atTop 0).and
      (((hg.base sq.flip).eventually_comp_sq hf t ha).and
        ((hf.base sq).eventually_comp_sq hg t' ha))).exists
    apply (isAmple_pos_iff (n := n+1) (by omega)).mp
    have hs := h.add h'
    rw [← map_add] at hs
    rw [← map_zsmul, add_smul, one_smul, smul_add]
    convert hs using 2
    ac_rfl

lemma IsRelAmple.pull {f : X ⟶ Y} {g : Y ⟶ Z} {ξ : Pic Y}
    (hg : IsRelAmple g ξ) (hf : IsRelAmple f 0) : IsRelAmple (f ≫ g) (pull f ξ) where
  ample_sq t ha := by
    obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (hf.eventually_comp_sq hg t ha)).exists
    simpa only [zero_add, map_zsmul, isAmple_pos_iff hn] using h

lemma IsAmple.pull {f : X ⟶ Y} {ξ : Pic Y}
    (h : ξ.IsAmple) (hf : IsRelAmple f 0) : (pull f ξ).IsAmple :=
  (((IsRelAmple.iff_affine (f := toPt Y) .pt).mpr h).pull hf).ample .pt

omit [TargetLocal (k := k) Separated] in
lemma isRelAmple_zero_of_immersion {f : X ⟶ Y} (hf : Immersion f) (hq : QuasiCompact f) :
    IsRelAmple f 0 where
  ample_sq t ha := by
    rw [map_zero]
    have := ha.scheme
    refine ⟨(hf.base t).representable.scheme, ((hq.base t).isQuasiCompact ha.isQuasiCompact).compact, ?_⟩
    obtain ⟨_, i, j, hi, hj, _⟩ := hf.base t
    have he := isAmple_affine ha 0
    have hp := ClearsCuts.pull_open he.clearsCuts he.positive hj
    simpa only [map_zero] using hp.pull_affine hi.affine

end OAI.NumberTheory.Langlands.AG.Pic

/-! ## Universally closed map -/

namespace OAI.NumberTheory.Langlands.AG.Pic

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}
  [ProjFacts k] [TargetLocal (k := k) Affine] {ξ : Pic X}

lemma IsRelAmple.affine_away (h : IsRelAmple f ξ) (hf : UniversallyClosed f)
    {U : Set X.Pt} (hu : ξ.PCut U) : Affine ((X.onSet U).ι ≫ f) := by
  intro A T a b j sq
  let s := pb.isPullback f j
  exact AffineLocus.pullback
    ((h.ample_sq s (.spec _)).affine_pCut (hf.base s) (.spec _) (hu.pull _)) (sq.of_bot' s)

lemma IsAmple.affine_near (h : ξ.IsAmple) (hf : UniversallyClosed f) (hy : IsAffine Y)
    {p : Y.Pt} (hp : (ptMap f ⁻¹' {p}).Finite) :
    ∃ (V : Space k) (j : V ⟶ Y), OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ Affine (pb.snd f j) := by
  obtain ⟨U, hu, _, hs⟩ := h.avoid hp isOpen_univ (Set.subset_univ _)
  have ha := h.affine_pCut hf hy hu
  let V := (ptMap f '' Uᶜ)ᶜ
  let j := (Y.onSet V).ι
  refine ⟨_, j, openImm_onSet (hf.isClosedMap _ ha.isOpen.isClosed_compl).isOpen_compl,
    (range_ptMap_onSet _).ge (by rintro ⟨_, hx, hx'⟩; exact hx (hs hx')), ?_⟩
  let s := pb.isPullback f j
  let i := (X.onSet U).ι
  have hr : Set.range (ptMap (pb.fst f j)) ⊆ Set.range (ptMap i) := by
    rw [s.range_ptMap]
    dsimp only [i, j]
    rw [range_ptMap_onSet, range_ptMap_onSet]
    exact fun x hx => by_contra fun hx' => hx ⟨x, hx', rfl⟩
  obtain ⟨a, ha'⟩ := ha.openImm.exists_lift _ hr
  have t : IsPullback a (𝟙 _) i (pb.fst f j) :=
    .of_vert_isIso_mono ⟨ha'.trans (Category.id_comp _).symm⟩
  exact Category.id_comp (pb.snd f j) ▸ (ha.affine.affine hy _).base (t.paste_vert s)

lemma IsRelAmple.affine_of_finite [IsScheme Y]
    (h : IsRelAmple f ξ) (hf : UniversallyClosed f)
    (hfib : ∀ p : Y.Pt, ∃ q, p ⤳ q ∧ (ptMap f ⁻¹' {q}).Finite) : Affine f := by
  refine TargetLocal.of_open_at Affine h.representable.relZariski fun p => ?_
  obtain ⟨q, hs, hq⟩ := hfib p
  obtain ⟨a, ha⟩ := Chart.cover q
  rw [← a.range_ptMap] at ha
  obtain ⟨z, rfl⟩ := ha
  let t := pb.isPullback f a.ι
  have hz : (ptMap (pb.snd f a.ι) ⁻¹' {z}).Finite := by
    refine (hq.preimage (a.openImm.pb_fst f).pt.injective.injOn).subset ?_
    exact fun _ hx => t.pt_comm _ |>.trans (congrArg (ptMap a.ι) hx)
  obtain ⟨_, j, hj, hz, hja⟩ := (h.ample_sq t (.spec _)).affine_near (hf.base t) (.spec _) hz
  refine ⟨_, _, hj.comp a.openImm, hs.mem_open (hj.comp a.openImm).isOpen ?_, ?_⟩
  · rw [ptMap_comp', Set.range_comp]
    exact ⟨z, hz, rfl⟩
  · exact BaseStable.factor Affine ((pb.isPullback _ _).paste_horiz t) hja
      (pb.isPullback _ _) _ (Category.id_comp _)

end OAI.NumberTheory.Langlands.AG.Pic
