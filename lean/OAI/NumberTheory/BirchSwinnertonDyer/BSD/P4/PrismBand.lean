module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RaysPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Photo

/-!
# Good-band sector action

At a prime where all spokes are short, pass from the Atlantic action
to an action with no loss at *real* band endpoints. Restriction to
a band preserves the sector algebra and unclip identities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Time Rays

namespace SectorProj

open Wide
open Band.Hom

variable {C : Type*} [Category* C] [Preadditive C]
  {ι : Type*} {I J : Finset ι} {X Y : Band C}
  (P : SectorProj I X)

/-- Strict sector action on a band. -/
def Strict : Prop :=
  ∀ s, (P.cut s).Fits 1

/-- Pass to a particular interval. -/
def interval (hp : P.Strict) (k l : ℝ) : SectorProj I (X.B k l) where
  cut s := (P.cut s).app ((hp s).refl k) ((hp s).refl l)
  empty := by rw [congr_app P.empty, app_zero]
  inter hs ht := by rw [congr_app (P.inter hs ht), app_app]
  compl hs := by rw [congr_app (P.compl hs), ← app_sub]
  univ := by rw [congr_app P.univ, app_id_self]

lemma interval_cut (hp : P.Strict) (k l : ℝ) (s) :
    (P.interval hp k l).cut s = (P.cut s).app ((hp s).refl k) ((hp s).refl l) :=
  rfl

variable {P} {Q : SectorProj J Y} (hp : P.Strict) (hq : Q.Strict)
    {k l k' l' : ℝ}

lemma interval_supported {u} (h : P.SupportedOn u) (k l) :
    (P.interval hp k l).SupportedOn u := by
  intro s hs hd
  rw [interval_cut, congr_app (h hs hd), app_zero]

lemma interval_tight (h : P.Tight) (k l) : (P.interval hp k l).Tight := by
  obtain ⟨_, hc, hs⟩ := h
  exact ⟨_, hc, interval_supported hp hs k l⟩

@[reassoc] lemma interval_square {f : X ⟶ Y}
    {s : Set (ι → ℝ)} (h : P.cut s ≫ f = f ≫ Q.cut s)
    (a : f.Allows k k') (b : f.Allows l l') :
    (P.interval hp k l).cut s ≫ f.app a b =
      f.app a b ≫ (Q.interval hq k' l').cut s := by
  rw [interval_cut, interval_cut, app_app, congr_app h, app_app]

lemma free_of_interval (h : ∀ k l, (P.interval hp k l).Free) :
    P.Free := by
  intro Y i hi j hj ne a f s
  refine Band.Hom.ext_app _ _ ?_
  intro k i' j' l b c _ _
  rw [app_zero]
  apply h i' l hi hj ne a
  intro ε pos
  rw [interval_cut, app_app, congr_app (s ε pos)]

end SectorProj

namespace Rays

/-- The band functor, at a prime. -/
abbrev harbor (C : Context) (p : Nat.Primes) :
    Ribbon.Ocean C ⥤ Wide.Band (Log.Raw C.R.A) :=
  Atlantic.finiteFunctor (.finite p) (by simp)

end Rays

namespace Ribbon

variable {C : Context} {X Y Z : Ribbon}
    (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)
    {p : Nat.Primes} {s : Times}

namespace Valid

/-- Sector action at a prime. At a good prime, also descends to
every interval. -/
abbrev finitePrism (p : Nat.Primes) :
    SectorProj X.star.face (X.raysBand C p) :=
  hx.prism.image (harbor C p)

lemma finitePrism_cut (p s) :
    (hx.finitePrism p).cut s = atFinite (hx.prism.cut s) p :=
  rfl

lemma finitePrism_strict (hp : X.ShortAt p) : (hx.finitePrism p).Strict :=
  hx.prism_strict hp

lemma finitePrism_supported (p) : (hx.finitePrism p).SupportedOn X.times :=
  SectorProj.image_supported _ hx.prism_supported

lemma finitePrism_tight (p) : (hx.finitePrism p).Tight :=
  hx.prism_tight.image _

variable (hp : X.ShortAt p) (k l : ℝ)

/-- Good-band sector action. -/
def bandPrism (hp : X.ShortAt p) (k l : ℝ) :
    SectorProj X.star.face ((X.raysBand C p).B k l) :=
  (hx.finitePrism p).interval (hx.finitePrism_strict hp) k l

lemma bandPrism_cut (s) :
    (hx.bandPrism hp k l).cut s =
      ((hx.finitePrism p).cut s).app
        ((hx.finitePrism_strict hp s).refl k)
        ((hx.finitePrism_strict hp s).refl l) :=
  rfl

lemma bandPrism_supported : (hx.bandPrism hp k l).SupportedOn X.times :=
  SectorProj.interval_supported _ (hx.finitePrism_supported _) _ _

lemma bandPrism_tight : (hx.bandPrism hp k l).Tight :=
  SectorProj.interval_tight _ (hx.finitePrism_tight _) _ _

open Wide.Band CategoryTheory.Limits

lemma finitePrism_junk (p) (h : ¬ IsSector X.star.face s) :
    (hx.finitePrism p).cut s = 0 := by
  rw [finitePrism, SectorProj.image_cut, hx.prism_junk h, Functor.map_zero]

lemma bandPrism_junk (h : ¬ IsSector X.star.face s) :
    (hx.bandPrism hp k l).cut s = 0 := by
  rw [bandPrism_cut, Hom.congr_app (hx.finitePrism_junk p h), Hom.app_zero]

variable {k l} {a b : ℝ}

@[reassoc] lemma bandPrism_tr (hk : a ≤ k) (hl : b ≤ l) (s) :
    (hx.bandPrism hp k l).cut s ≫ (X.raysBand C p).tr hk hl =
      (X.raysBand C p).tr hk hl ≫ (hx.bandPrism hp a b).cut s := by
  simp [bandPrism_cut]

@[reassoc] lemma bandPrism_app (hp' : Y.ShortAt p)
    {f : X.raysBand C p ⟶ Y.raysBand C p}
    (h : (hx.finitePrism p).cut s ≫ f = f ≫ (hy.finitePrism p).cut s)
    (hk : f.Allows k a) (hl : f.Allows l b) :
    (hx.bandPrism hp k l).cut s ≫ f.app hk hl =
      f.app hk hl ≫ (hy.bandPrism hp' a b).cut s :=
  SectorProj.interval_square _ _ h hk hl

variable (k l)

@[reassoc] lemma bandPrism_trim (g : X.Shrink Y) (s) :
    (hx.bandPrism hp k l).cut s ≫ hx.bandTrim hy p k l g =
      hx.bandTrim hy p k l g ≫ (hy.bandPrism (g.shortAt hp) k l).cut s := by
  by_cases hs : IsSector X.star.face s
  · apply hx.bandPrism_app
    change (harbor C p).map (hx.prism.cut s) ≫ (harbor C p).map (hx.trim hy g) =
      (harbor C p).map (hx.trim hy g) ≫ (harbor C p).map (hy.prism.cut s)
    rw [← Functor.map_comp, hx.prism_trim hy g hs, Functor.map_comp]
  · rw [hx.bandPrism_junk _ _ _ hs, hy.bandPrism_junk _ _ _ (g.face ▸ hs),
      zero_comp, comp_zero]

@[reassoc] lemma bandPrism_trim_of_times (g : X.Shrink Y)
    (hs : IsSector X.star.face s) (e : Y.times ⊆ s) :
    (hx.bandPrism hp k l).cut s ≫ hx.bandTrim hy p k l g =
      hx.bandTrim hy p k l g := by
  rw [bandPrism_trim, (hy.bandPrism_supported ..).cover (g.face ▸ hs) e,
    SectorProj.univ, Category.comp_id]

@[reassoc] lemma bandPrism_trim_empty (g : X.Shrink Y)
    (hs : IsSector X.star.face s) (e : Disjoint s Y.times) :
    (hx.bandPrism hp k l).cut s ≫ hx.bandTrim hy p k l g = 0 := by
  rw [bandPrism_trim, hy.bandPrism_supported _ _ _ (g.face ▸ hs) e, comp_zero]

/-- Clip inverse on a good band. -/
def bandUnclip (hp : X.ShortAt p) (k l : ℝ) (g : X.Clip Y s) :
    (Y.raysBand C p).B k l ⟶ (X.raysBand C p).B k l :=
  (atFinite (hx.unclip hy g) p).app
    ((hx.unclip_strict hy g hp).refl k)
    ((hx.unclip_strict hy g hp).refl l)

@[reassoc] lemma trim_bandUnclip (g : X.Clip Y s) :
    hx.bandTrim hy p k l g.toShrink ≫ hx.bandUnclip hy hp k l g =
      (hx.bandPrism hp k l).cut s := by
  have e : (res C X Y).localMap (.finite p) ≫ atFinite (hx.unclip hy g) p =
      (hx.finitePrism p).cut s :=
    congrArg ((harbor C p).map) (hx.trim_unclip hy g)
  rw [bandTrim, bandUnclip, Hom.app_app, Hom.congr_app e, bandPrism_cut]

@[reassoc] lemma bandUnclip_trim (g : X.Clip Y s) :
    hx.bandUnclip hy hp k l g ≫ hx.bandTrim hy p k l g.toShrink =
      (hy.bandPrism (g.toShrink.shortAt hp) k l).cut s := by
  have e : atFinite (hx.unclip hy g) p ≫ (res C X Y).localMap (.finite p) =
      (hy.finitePrism p).cut s :=
    congrArg ((harbor C p).map) (hx.unclip_trim hy g)
  rw [bandTrim, bandUnclip, Hom.app_app, Hom.congr_app e, bandPrism_cut]

@[reassoc] lemma bandUnclip_prism (g : X.Clip Y s) :
    hx.bandUnclip hy hp k l g ≫ (hx.bandPrism hp k l).cut s =
      hx.bandUnclip hy hp k l g := by
  have e : atFinite (hx.unclip hy g) p ≫ (hx.finitePrism p).cut s =
      atFinite (hx.unclip hy g) p :=
    congrArg ((harbor C p).map) (hx.unclip_prism hy g)
  rw [bandUnclip, bandPrism_cut, Hom.app_app, Hom.congr_app e]

@[reassoc] lemma bandPrism_unclip (g : X.Clip Y s) :
    (hy.bandPrism (g.toShrink.shortAt hp) k l).cut s ≫ hx.bandUnclip hy hp k l g =
      hx.bandUnclip hy hp k l g := by
  rw [← bandUnclip_trim, Category.assoc, trim_bandUnclip, bandUnclip_prism]

/-- Any section of the shrink can be used to unclip. -/
lemma bandUnclip_eq (g : X.Clip Y s)
    {f : (Y.raysBand C p).B k l ⟶ (X.raysBand C p).B k l}
    (h : f ≫ hx.bandTrim hy p k l g.toShrink = 𝟙 _) :
    hx.bandUnclip hy hp k l g =
      f ≫ (hx.bandPrism hp k l).cut s := by
  rw [← hx.trim_bandUnclip hy hp k l g, ← Category.assoc, h, Category.id_comp]

variable {k l}

@[reassoc] lemma bandUnclip_tr (g : X.Clip Y s)
    (hk : a ≤ k) (hl : b ≤ l) :
    hx.bandUnclip hy hp k l g ≫ (X.raysBand C p).tr hk hl =
      (Y.raysBand C p).tr hk hl ≫ hx.bandUnclip hy hp a b g := by
  simp [bandUnclip]

/-- Square transport across band clip. -/
lemma bandUnclip_square
    (g : X.Clip Y s)
    {X' Y' : Ribbon} {p' : Nat.Primes}
    (hx' : X'.Valid C) (hy' : Y'.Valid C) (hp' : X'.ShortAt p') (g' : X'.Clip Y' s)
    {f : (X.raysBand C p).B k l ⟶ (X'.raysBand C p').B a b}
    {t : (Y.raysBand C p).B k l ⟶ (Y'.raysBand C p').B a b}
    (h : (hx.bandPrism hp k l).cut s ≫ f = f ≫ (hx'.bandPrism hp' a b).cut s)
    (sq : f ≫ hx'.bandTrim hy' p' a b g'.toShrink =
      hx.bandTrim hy p k l g.toShrink ≫ t) :
    hx.bandUnclip hy hp k l g ≫ f = t ≫ hx'.bandUnclip hy' hp' a b g' := by
  have := hx.bandTrim_split hy p k l g.toShrink
  rw [← cancel_epi (hx.bandTrim hy p k l g.toShrink), trim_bandUnclip_assoc,
    h, ← Category.assoc _ t, ← sq, Category.assoc, trim_bandUnclip]

end Valid
end Ribbon

namespace Rays

open Ribbon Depth.RankCat

/-- Rank laws for good bands. Included for internal staging
of proofs; API with no such hypothesis is in `PrismBandRank`. -/
structure Photometric (C : Context) : Prop where
  /-- Exact support inside the spread of the footprint. -/
  over {X : Ribbon} (hx : X.Valid C) {p} (hp : X.ShortAt p) (k l) (s : Times) :
    ((hx.bandPrism hp k l).cut s).over (C.inBlock (X.axes C))
  /-- Root boxes. -/
  box {X : Ribbon} (hx : X.Valid C) {p} (hp : X.ShortAt p) (k l)
      {s : ℝ → Set ℝ} (hs : ∀ i ∈ X.leaves, (s i).OrdConnected) :
    rk ((hx.bandPrism hp k l).cut (X.rootBox s)) = X.exposure C k l s
  /-- Tilted slab bound, with explicit dependence on all coordinates. -/
  slab {X : Ribbon} (hx : X.Valid C) {p} (hp : X.ShortAt p) (k l)
      {i j} (hi : i ∈ X.leaves) (hj : j ∈ X.star.face) (ne : i ≠ j)
      {M : ℝ} (hM : ∀ g t, X.star.spoke i g t ≤ M)
      {a b : ℝ} (le : a ≤ b) :
    rk ((hx.bandPrism hp k l).cut {t | t i - t j ∈ Set.Icc a b}) ≤
      X.flare C k l i * M * (b - a)
  /-- Comparison: proportionality on root boxes implies proportionality
  for every sector of the retained face. -/
  compare {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
      {p p'} (hp : X.ShortAt p) (hp' : Y.ShortAt p') {k l k' l'}
      (h : X.star.face ⊆ Y.star.face) {c : ℝ} (hc : 0 ≤ c)
      (boxes : ∀ s : ℝ → Set ℝ, (∀ i ∈ X.leaves, (s i).OrdConnected) →
        rk ((hy.bandPrism hp' k' l').cut (X.rootBox s)) =
          rk ((hx.bandPrism hp k l).cut (X.rootBox s)) * c)
      {s} (hs : IsSector X.star.face s) :
    rk ((hy.bandPrism hp' k' l').cut s) =
      rk ((hx.bandPrism hp k l).cut s) * c

end Rays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
