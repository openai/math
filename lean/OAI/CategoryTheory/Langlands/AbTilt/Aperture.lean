module

import OAI.NumberTheory.Langlands.AbelSbBasic

public import OAI.CategoryTheory.Langlands.Tilt

/-!
# Subobjects after positive cut

Subobjects of a cut are represented by high objects with low-kernel arrows.
For maps between cuts carrying designated subobjects, their restriction
lifts to a map in the original category.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.AbTilt

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {s : TorsionPair C} (t : AbTilt s)
variable {X Y Z : C}

theorem cut_inj (h : s.high X) {f g : Mor X Y} (e : t.cut.map f = t.cut.map g) :
    f = g := by
  have k : s.pos.map f = s.pos.map g := t.resolves.faithful e
  refine (s.isIso_incl h).cancel_left.mp ?_
  change s.into X ≫ₐ _ = s.into X ≫ₐ _
  rw [← s.nat, ← s.nat,k]

theorem cut_full (h : s.high X) (f : Mor (t.cut X) (t.cut Y)) :
    ∃ g : Mor X Y, t.cut.map g = f := by
  obtain ⟨k,hk⟩ := t.resolves.full (X := s.pos X) (Y := s.pos Y) f
  let i := (s.isIso_incl h).iso
  let g := i.inv ≫ₐ s.inc.map k ≫ₐ s.into Y
  suffices e : s.pos.map g = k from ⟨g,(congrArg t.i.map e).trans hk⟩
  suffices s.inc.map (s.pos.map g) = s.inc.map k from this
  refine s.into_monic.cancel.mp ?_
  rw [s.nat]
  exact i.hom_inv_seq _

theorem cut_zero_iff : IsZeroA (t.cut X) ↔ s.low X := by
  refine ⟨fun h => s.low_iff.mpr fun Y hy f => t.cut_inj hy ?_, t.cut_low⟩
  rw [AF.map_zero, ← Mor.seq_aid (t.cut.map f), h, Mor.seq_zero]

theorem cut_monic (f : Mor X Y) :
    (t.cut.map f).Monic ↔ s.low f.ker.obj := by
  obtain ⟨e,m⟩ := t.leftExact f.exact_ker f.ker.incl_monic
  rw [← t.cut_zero_iff,e.monic_iff]
  constructor
  · intro h
    refine m.cancel.mp ?_
    rw [h,Mor.seq_zero,Mor.seq_zero]
  · intro h
    rw [← Mor.aid_seq (t.cut.map _),h,Mor.zero_seq]

theorem cut_epi {f : Mor X Y} (h : (t.cut.map f).Epic) (hy : s.high Y) :
    f.Epic := by
  have k := ((t.epic (s.pos.map f)).mp h).1
  have v : (s.inc.map (s.pos.map f) ≫ₐ s.into Y).Epic := k.seq (s.isIso_incl hy).epic
  rw [s.nat] at v
  exact v.of_seq

theorem cut_reflect {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA (t.cut.map f) (t.cut.map g))
    (hx : s.high X) (hy : s.high Y) (hz : s.high Z) : ShortExactA f g :=
  (t.reflect_short (f := s.pos.map f) (g := s.pos.map g) h).of_iso
    (s.isIso_incl hx).iso (s.isIso_incl hy).iso (s.isIso_incl hz).iso
    (s.nat f) (s.nat g)

/-- The cut of an arrow, contravariant target condition via factoring. -/
def shadow (f : Mor X Y) : Sb (t.cut Y) := (t.cut.map f).range

theorem shadow_seq (f : Mor X Y) (g : Mor Y Z) :
    t.shadow (f ≫ₐ g) = (t.cut.map g).push (t.shadow f) := by
  rw [shadow,AF.map_seq,Mor.range_seq]
  rfl


section Opening

theorem opened (u : Sb (t.cut X)) :
    ∃ (Y : C) (f : Mor Y X), s.high Y ∧ (t.cut.map f).Monic ∧ t.shadow f = u := by
  obtain ⟨A,⟨e⟩⟩ := t.resolves.sub (X := s.pos X) u.incl u.incl_monic
  let d := (t.round.app A).trans e
  obtain ⟨f,h⟩ := t.cut_full (X := s.inc A) A.2 (d.hom ≫ₐ u.incl)
  refine ⟨_,f,A.2,?_,?_⟩
  · rw [h]
    exact d.hom_monic.seq u.incl_monic
  · rw [shadow,h,d.hom_epic.range_seq,u.range_incl]

/-- A coherent lift of a subobject of the cut. -/
def window (u : Sb (t.cut X)) : C := (t.opened u).choose

def out (u : Sb (t.cut X)) : Mor (t.window u) X :=
  (t.opened u).choose_spec.choose

theorem high (u : Sb (t.cut X)) : s.high (t.window u) :=
  (t.opened u).choose_spec.choose_spec.1

theorem mono (u : Sb (t.cut X)) : (t.cut.map (t.out u)).Monic :=
  (t.opened u).choose_spec.choose_spec.2.1

theorem low (u : Sb (t.cut X)) : s.low (t.out u).ker.obj :=
  (t.cut_monic _).mp (t.mono u)

theorem shadow_out (u : Sb (t.cut X)) : t.shadow (t.out u) = u :=
  (t.opened u).choose_spec.choose_spec.2.2

def openedIso (u : Sb (t.cut X)) : IsoA (t.cut (t.window u)) u.obj :=
  (t.mono u).iso u.incl_monic ((t.shadow_out u).trans u.range_incl.symm)

theorem openedIso_incl (u : Sb (t.cut X)) :
    (t.openedIso u).hom ≫ₐ u.incl = t.cut.map (t.out u) :=
  Mor.Monic.iso_hom ..

end Opening


theorem cancel (hx : s.high X) {k : Mor Y Z} (hk : (t.cut.map k).Monic)
    {f g : Mor X Y} (h : f ≫ₐ k = g ≫ₐ k) : f = g :=
  t.cut_inj hx (hk.cancel.mp (by rw [← AF.map_seq,← AF.map_seq,h]))

theorem ext_out (hx : s.high X) {u : Sb (t.cut Y)} {f g : Mor X (t.window u)}
    (h : f ≫ₐ t.out u = g ≫ₐ t.out u) : f = g :=
  t.cancel hx (t.mono u) h

theorem factor_iff (hx : s.high X) {g : Mor Y Z} (hg : (t.cut.map g).Monic)
    (f : Mor X Z) :
    t.shadow f ≤ t.shadow g ↔ ∃ k, k ≫ₐ g = f := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := t.cut_full hx (hg.lift _ h)
    exact ⟨k, t.cut_inj hx (by erw [AF.map_seq,hk,Mor.Monic.lift_seq])⟩
  · rintro ⟨k,rfl⟩
    rw [shadow_seq]
    exact Mor.push_le_range ..

theorem through (hx : s.high X) (u : Sb (t.cut Y)) (f : Mor X Y) :
    t.shadow f ≤ u ↔ ∃ k, k ≫ₐ t.out u = f := by
  rw [← t.factor_iff hx (t.mono u) f,t.shadow_out]

theorem epic_cut_of_same {f : Mor X Y} {g : Mor Y Z} (hg : (t.cut.map g).Monic)
    (h : t.shadow (f ≫ₐ g) = t.shadow g) : (t.cut.map f).Epic := by
  refine Mor.epic_iff_range.mpr (hg.push_injective ?_)
  rw [shadow_seq] at h
  rw [Mor.push_top]
  exact h

theorem match_iso {f : Mor X Z} {g : Mor Y Z} (hx : s.high X) (hy : s.high Y)
    (hf : (t.cut.map f).Monic) (hg : (t.cut.map g).Monic)
    (h : t.shadow f = t.shadow g) :
    ∃ e : IsoA X Y, e.hom ≫ₐ g = f := by
  obtain ⟨p,hp⟩ := (t.factor_iff hx hg f).mp h.le
  obtain ⟨q,hq⟩ := (t.factor_iff hy hf g).mp h.ge
  refine ⟨⟨p,q,t.cancel hx hf ?_, t.cancel hy hg ?_⟩,hp⟩
  · rw [Mor.seq_assoc,hq,hp,Mor.aid_seq]
  · rw [Mor.seq_assoc,hp,hq,Mor.aid_seq]


section Track

theorem tracks (u : Sb (t.cut X)) (v : Sb (t.cut Y)) (f : Mor X Y) :
    (t.cut.map f).Sends u v ↔ ∃ g, g ≫ₐ t.out v = t.out u ≫ₐ f := by
  rw [← t.through (t.high u), shadow_seq,shadow_out,Mor.sends_iff_push]

variable {u : Sb (t.cut X)} {v : Sb (t.cut Y)} {w : Sb (t.cut Z)}
    {f : Mor X Y} {g : Mor Y Z}

/-- The lifted map on windows. -/
def track (hf : (t.cut.map f).Sends u v) : Mor (t.window u) (t.window v) :=
  ((t.tracks _ _ _).mp hf).choose

theorem track_out (hf : (t.cut.map f).Sends u v) :
    t.track hf ≫ₐ t.out v = t.out u ≫ₐ f :=
  ((t.tracks _ _ _).mp hf).choose_spec

theorem push_epic (hf : (t.cut.map f).Sends u v)
    (h : (t.cut.map f).push u = v) :
    (t.cut.map (t.track hf)).Epic :=
  t.epic_cut_of_same (t.mono v)
    (by rw [track_out,shadow_seq,shadow_out,shadow_out,h])

theorem track_epic (hf : (t.cut.map f).Sends u v)
    (h : (t.cut.map f).push u = v) :
    (t.track hf).Epic :=
  t.cut_epi (t.push_epic hf h) (t.high v)

theorem track_monic_cut (hf : (t.cut.map f).Sends u v)
    (hm : (t.cut.map f).Monic) : (t.cut.map (t.track hf)).Monic := by
  refine Mor.Monic.of_seq (g := t.cut.map (t.out v)) ?_
  rw [← AF.map_seq,track_out,AF.map_seq]
  exact (t.mono u).seq hm

/-- Restricted pull-push short exact sequence. -/
theorem track_short (hm : f.Monic) (he : ExactA f g)
    (hf : (t.cut.map f).Sends u v) (hg : (t.cut.map g).Sends v w)
    (hu : (t.cut.map f).pull v = u) (hw : (t.cut.map g).push v = w) :
    ShortExactA (t.track hf) (t.track hg) := by
  obtain ⟨e,m⟩ := t.leftExact he hm
  refine t.cut_reflect
    ⟨t.track_monic_cut hf m,ExactA.iff_range.mpr ?_,t.push_epic hg hw⟩
    (t.high u) (t.high v) (t.high w)
  have left : (t.cut.map (t.out u)).range = u := t.shadow_out _
  have mid : (t.cut.map (t.out v)).range = v := t.shadow_out _
  apply (t.mono v).push_injective
  rw [← Mor.range_seq, ← (t.mono w).ker_seq (t.cut.map (t.track hg)),
    ← AF.map_seq,track_out,AF.map_seq,Mor.range_seq,left,
    ← AF.map_seq,track_out,AF.map_seq,Mor.ker_seq,
    Mor.push_pull,mid]
  rw [← hu,Mor.push_pull,e.range,inf_comm]

theorem track_monic (hm : f.Monic) (hf : (t.cut.map f).Sends u v)
    (hu : (t.cut.map f).pull v = u) : (t.track hf).Monic := by
  have he : ExactA f f.range.proj := ExactA.iff_range.mpr (by simp)
  exact (t.track_short hm he hf (Mor.sends_iff_push.mpr le_rfl) hu rfl).monic

end Track

theorem cut_into (X : C) : (t.cut.map (s.into X)).IsIso := by
  change (t.i.map (s.pos.map _)).IsIso
  rw [s.pos_into]
  exact t.i.map_isIso (IsoA.hom_isIso _)

theorem shadow_into (g : Mor Y Z) :
    t.shadow (s.into Y ≫ₐ g) = t.shadow g := by
  rw [shadow, AF.map_seq,(t.cut_into Y).epic.range_seq]
  rfl

/-- Take the positive kernel and obtain a presentation of the window. -/
theorem window_short {f : Mor X Y} {g : Mor Y Z} (hm : f.Monic) (he : ExactA f g)
    {u : Sb (t.cut Z)} (hu : t.shadow g = u) :
    ∃ k, k ≫ₐ t.out u = s.into Y ≫ₐ g ∧ ShortExactA (s.inc.map (s.pos.map f)) k := by
  have h : t.shadow (s.into Y ≫ₐ g) = u := (t.shadow_into g).trans hu
  obtain ⟨k,e⟩ := (t.through (X := s.inc (s.pos Y)) (s.part_high Y) u (s.into Y ≫ₐ g)).mp h.le
  have ep := t.epic_cut_of_same (f := k) (t.mono u)
    (by rw [e,h,shadow_out])
  refine ⟨k,e,t.cut_reflect ⟨?_,?_,ep⟩ (s.part_high X) (s.part_high Y) (t.high u)⟩
  · exact t.leftExact.map_monic (by
      refine Mor.Monic.of_seq (g := s.into Y) ?_
      rw [s.nat]
      exact s.into_monic.seq hm)
  · apply (ExactA.seq_mono (t.mono u)).mp
    rw [← AF.map_seq,e,AF.map_seq]
    refine (t.leftExact he hm).1.of_iso
      (t.cut_into X).iso.symm (t.cut_into Y).iso.symm (.refl _) ?_ ?_
    · refine (t.cut_into X).iso.hom_isIso.cancel_left.mp ?_
      simp only [IsoA.symm_hom,IsoA.hom_inv_seq]
      rw [← Mor.seq_assoc, Mor.IsIso.iso_hom, ← AF.map_seq, ← s.nat, AF.map_seq,
        Mor.seq_assoc]
      erw [(t.cut_into Y).iso.hom_inv,Mor.seq_aid]
    · exact (Mor.seq_aid _).trans ((t.cut_into Y).iso.inv_hom_seq _).symm

/-- Image followed by restriction to a kernel: alternatively impose the
kernel before taking the image. -/
theorem pull_shadow {K U : C} {i : Mor X Y} {d : Mor Y Z} {k : Mor K U}
    (a : Mor U Y) (b : Mor K X) (mi : i.Monic) (mk : k.Monic)
    (ei : ExactA i d) (ek : ExactA k (a ≫ₐ d))
    (e : b ≫ₐ i = k ≫ₐ a) :
    (t.cut.map i).pull (t.shadow a) = t.shadow b := by
  obtain ⟨hi,m⟩ := t.leftExact ei mi
  have h : t.shadow k = (t.cut.map (a ≫ₐ d)).ker :=
    (t.leftExact ek mk).1.range
  rw [AF.map_seq,Mor.ker_seq] at h
  apply m.push_injective
  rw [Mor.push_pull, ← t.shadow_seq,e,t.shadow_seq,h,Mor.push_pull,hi.range,inf_comm]
  rfl

variable {D : Ac}

/-- Functorial lift of a subobject family. -/
def focus (F : AF D C) (u : ∀ X, Sb (t.cut (F X)))
    (h : ∀ {X Y} (f : Mor X Y), (t.cut.map (F.map f)).Sends (u X) (u Y)) : AF D C where
  obj X := t.window (u X)
  map f := t.track (h f)
  map_aid X := t.ext_out (t.high _) (by rw [t.track_out,F.map_aid,Mor.aid_seq,Mor.seq_aid])
  map_seq f g := t.ext_out (t.high _) (by
    rw [Mor.seq_assoc,t.track_out,t.track_out,← Mor.seq_assoc,t.track_out]
    rw [F.map_seq,Mor.seq_assoc])
  map_add f g := t.ext_out (t.high _) (by
    rw [Mor.add_seq,t.track_out,t.track_out,t.track_out,F.map_add,Mor.seq_add])

end OAI.CategoryTheory.Langlands.AbTilt
