module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreFerry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink.Epic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm.Swell.CrestImpl

/-! # Shrink arrows and their epicity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open P2 Wide Log Depth

namespace Shore

variable {R : Realization} {X Y Z : Shore R}

namespace Hom

/-- Stability conditions at shrinks, for evaluation in
various categories. -/
structure Crest (f : X ⟶ Y) : Prop where
  betti : IsSplitEpi f.betti
  reaches (q) : f.Reaches q q
  allows (p k) : f.Allows p k k
  band (p k l) :
    IsSplitEpi ((f.band p).app (allows p k) (allows p l))
  localMap (q v) : IsSplitEpi ((reaches q).rep.localMap v)
  actΓ (q s a hs) : IsSplitEpi ((reaches q).rep.actΓ s a a hs)
  actY (q s a hs) : IsSplitEpi ((reaches q).rep.actY s a a hs)

namespace Crest

variable {f : X ⟶ Y} (h : f.Crest)

include h

lemma epi : Epi f := by
  have := h.betti
  apply (Shore.betti R).epi_of_epi_map
  change Epi f.betti
  infer_instance

lemma in_set (S) : f.In S := fun p _ => h.allows p 0

lemma pays (q a) : f.Pays q a q a :=
  ⟨h.reaches q, fun p => h.allows p _⟩

lemma sectionMap (q a) : IsSplitEpi (h.pays q a).sectionMap :=
  h.actΓ ..

end Crest
end Hom

lemma Hom.Rep.band_zero {f : X ⟶ Y} {m : X.sea 0 ⟶ Y.sea 0} (h : f.Rep m)
    (p : Nat.Primes) :
    f.band p = (floorMap m p).push (rat R) (X.can p 0) (Y.can p 0) := by
  simpa only [slide_refl,Category.id_comp,Category.comp_id] using h.slide_band p

private lemma pushTest {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X Y : Band C} {x : X.CanPush F} {y : Y.CanPush F}
    {m : X ⟶ Y} {n : X.push F x ⟶ Y.push F y}
    (e : n = m.push F x y) {k l k' l' : ℝ}
    (a : n.Allows k k') (b : n.Allows l l')
    (c : m.Allows k k') (d : m.Allows l l') :
    n.app a b = F.map (m.app c d) := by
  subst n; exact Band.Hom.push_app ..

lemma Hom.Rep.band_zero_app {f : X ⟶ Y} {m : X.sea 0 ⟶ Y.sea 0} (h : f.Rep m)
    {p : Nat.Primes} {k l k' l' : ℝ}
    (hk : f.Allows p k k') (hl : f.Allows p l l') :
    (f.band p).app hk hl =
      (rat R).map ((floorMap m p).app (hk.atRep h) (hl.atRep h)) :=
  pushTest (rat R) (h.band_zero p) hk hl (hk.atRep h) (hl.atRep h)

end Shore

namespace Calm

open Shore

variable {R : Realization} {X Y : Calm R} {f : X ⟶ Y}

/-- Levelwise tame epicity. -/
def Swell (f : X ⟶ Y) : Prop :=
  ∀ q, ∃ e : Epic (f.app q),
    Epic.Tame R.W.tameA Place.sizeR (0 : Unit → ℝ) (fun _ => e)

namespace Swell

lemma fits (h : Swell f) : Fits f 0 := by
  intro q
  rw [Fee.shift_zero]
  exact (h q).choose.fits

lemma allows (h : Swell f) (p k) : f.carry.Allows p k k :=
  h.fits.carry_allows (by simp)


lemma band (h : Swell f) (p k l) :
    IsSplitEpi ((f.carry.band p).app (h.allows p k) (h.allows p l)) := by
  rw [(f.rep 0).band_zero_app]
  exact ⟨⟨((h 0).choose.band (Y.frame 0) (.finite p) k l).map (rat R)⟩⟩

lemma localMap (h : Swell f) (q v) :
    IsSplitEpi ((f.sea q).localMap v) := by
  exact splitLocal f q _ (h q).choose_spec v

lemma actΓ (h : Swell f) (q s a hs) :
    IsSplitEpi ((f.sea q).actΓ s a a hs) := by
  exact splitΓ f q _ (h q).choose_spec s a hs

lemma actY (h : Swell f) (q s a hs) :
    IsSplitEpi ((f.sea q).actY s a a hs) := by
  exact splitY f q _ (h q).choose_spec s a hs

lemma crest (h : Swell f) (b : IsSplitEpi f.bettiL) : f.carry.Crest where
  reaches := f.reaches
  betti := b
  allows := h.allows
  band := h.band
  localMap q v := by rw [(f.reaches q).eq (f.rep q)]; exact h.localMap q v
  actΓ q s a hs := by rw [(f.reaches q).eq (f.rep q)]; exact h.actΓ ..
  actY q s a hs := by rw [(f.reaches q).eq (f.rep q)]; exact h.actY ..

end Swell
end Calm


namespace Ribbon.Shrink

variable {C : Context} {X Y : Ribbon} (h : X.Shrink Y)
variable (hx : X.Valid C) (hy : Y.Valid C)

include h

lemma steer : X.Steer Y :=
  ⟨h.le,h.base.le,h.root⟩

lemma via : X.Via Y := h.steer.via

lemma withTag (x) : (X.tag x).Shrink (Y.tag x) :=
  ⟨h.face,h.root,h.base,rfl,h.scale,h.spoke⟩

lemma swell (A : Primary) : Calm.Swell (hx.steer hy h.steer A) :=
  fun _ => ⟨_,(h.withTag _).tame (hx.tag _) (hy.tag _)⟩

lemma crest (A : Primary) : (hx.ferry hy h.via A).Crest := by
  have b : IsSplitEpi (hx.ferry hy h.via A).betti :=
    (h.swell hx hy (.template A.obj)).localMap 0 Shore.arch
  rw [hx.ferry_steer hy h.steer] at b ⊢
  exact (h.swell hx hy A).crest b

end Ribbon.Shrink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
