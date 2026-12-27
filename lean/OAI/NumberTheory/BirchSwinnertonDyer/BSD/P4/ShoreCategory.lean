module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Atlantic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.RawPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.OnePlace

/-! # The meromorphic arrow category and representatives -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open P2 Wide Log Depth

namespace Shore

variable {R : Realization} {X Y Z : Shore R} {q r t : ℝ}

abbrev arch : Place ℚ := .infinite ()

abbrev Sea (R : Realization) :=
  Atlantic arch Place.sizeR R.W.tameA (Raw.pack R.A)

abbrev sea (X : Shore R) (q : ℝ) : Sea R :=
  ⟨X.X q,X.frame q,X.tame_frame q⟩

abbrev LA (X : Shore R) (q : ℝ) (v : Place ℚ) : L R :=
  (X.sea q).LA v

lemma Wet.lifts {m : X.X q ⟶ Y.X r} (h : Wet m) :
    Atlantic.Lifts (X.sea q) (Y.sea r) m := h

/-- Smooth representatives -/
abbrev smooth (m : X.X q ⟶ Y.X r) (h : Wet m) : X.sea q ⟶ Y.sea r :=
  Atlantic.ofSmooth _ _ m h

/-- Comparison to Betti Laurent space at infinity. -/
abbrev beta (X : Shore R) (q : ℝ) : X.LA q arch ⟶ X.B :=
  (X.single.betaR q).toHom

instance (X : Shore R) (q) : Mono (X.beta q) := X.single.betaR_mono q
instance (X : Shore R) (q) : Epi (X.beta q) := X.single.betaR_epi q

/-- Cutoff transition -/
abbrev rise (X : Shore R) (h : q ≤ r) : X.sea q ⟶ X.sea r :=
  smooth (X.inc h) (X.wet_inc h)

@[reassoc]
lemma rise_beta (X : Shore R) (h : q ≤ r) :
    (X.rise h).localMap arch ≫ X.beta r = X.beta q :=
  byLiteral (X.wet_inc_beta h)


/-- Compatibility used to define representatives; tests ∞ component. -/
def Links (a : X.B ⟶ Y.B) (m : X.sea q ⟶ Y.sea r) : Prop :=
  X.beta q ≫ a = m.localMap arch ≫ Y.beta r

/-- A Betti Laurent morphism that admits representatives.
By definition this is a rank-`L` arrow, and the same is
required at the representatives. Point is, this is exactly
what we know in the applications. -/
@[ext]
structure Hom (X Y : Shore R) where
  betti : X.B ⟶ Y.B
  lift (q : ℝ) : ∃ (r : ℝ) (m : X.sea q ⟶ Y.sea r), Links betti m

namespace Links

variable {a a' : X.B ⟶ Y.B} {b : Y.B ⟶ Z.B}
    {m m' : X.sea q ⟶ Y.sea r} {n : Y.sea r ⟶ Z.sea t}

lemma comp (h : Links a m) (k : Links b n) : Links (a ≫ b) (m ≫ n) := by
  unfold Links
  rw [← Category.assoc, h, Category.assoc, k, ← Category.assoc]
  rfl

lemma id (X : Shore R) (q) : Links (𝟙 _) (𝟙 (X.sea q)) := by simp [Links]

lemma zero : Links 0 (0 : X.sea q ⟶ Y.sea r) := by simp [Links]

lemma add (h : Links a m) (k : Links a' m') : Links (a+a') (m+m') := by
  unfold Links
  rw [Preadditive.comp_add,h,k,← Preadditive.add_comp]; rfl

lemma neg (h : Links a m) : Links (-a) (-m) := by
  unfold Links
  rw [Preadditive.comp_neg,h,← Preadditive.neg_comp]; rfl


lemma rise (X : Shore R) (h : q ≤ r) : Links (𝟙 _) (X.rise h) := by
  unfold Links
  rw [rise_beta, Category.comp_id]

lemma post (h : Links a m) (l : r ≤ t) : Links a (m ≫ Y.rise l) :=
  Category.comp_id a ▸ h.comp (rise Y l)

end Links

instance : Category (Shore R) where
  Hom := Hom
  id X := ⟨𝟙 _, fun q => ⟨q,_,Links.id X q⟩⟩
  comp f g := ⟨f.betti ≫ g.betti, fun q => by
    obtain ⟨r,_,h⟩ := f.lift q
    obtain ⟨t,_,k⟩ := g.lift r
    exact ⟨t,_,h.comp k⟩⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

theorem ext {f g : X ⟶ Y} (e : f.betti = g.betti) : f = g := Hom.ext e

section

local instance : Zero (X ⟶ Y) :=
  ⟨⟨0, fun _ => ⟨0,_,Links.zero⟩⟩⟩

local instance : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.betti + g.betti, fun q => by
    obtain ⟨r,_,h⟩ := f.lift q
    obtain ⟨t,_,k⟩ := g.lift q
    exact ⟨max r t,_,(h.post (le_max_left ..)).add (k.post (le_max_right ..))⟩⟩⟩

local instance : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨-f.betti, fun q => by
    obtain ⟨r,_,h⟩ := f.lift q
    exact ⟨r,_,h.neg⟩⟩⟩

instance : Preadditive (Shore R) where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add _ := ext (zero_add _)
    add_zero _ := ext (add_zero _)
    add_assoc _ _ _ := ext (add_assoc ..)
    neg_add_cancel _ := ext (neg_add_cancel _)
    add_comm _ _ := ext (add_comm ..)
  }
  add_comp _ _ _ _ _ _ := ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := ext (Preadditive.comp_add ..)

end

@[instance_reducible]
def betti (R : Realization) : Shore R ⥤ L R where
  obj X := X.B
  map f := f.betti
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Realization) : (betti R).Additive where
  map_add := rfl

instance (R : Realization) : (betti R).Faithful where
  map_injective := ext

@[simp] lemma id_betti (X : Shore R) : Hom.betti (𝟙 X) = 𝟙 _ := rfl

@[simp] lemma comp_betti (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).betti = f.betti ≫ g.betti := rfl

@[simp] lemma zero_betti : (0 : X ⟶ Y).betti = 0 := rfl
@[simp] lemma add_betti (f g : X ⟶ Y) : (f+g).betti = f.betti + g.betti := rfl
@[simp] lemma neg_betti (f : X ⟶ Y) : (-f).betti = -f.betti := rfl


@[simp] lemma sub_betti (f g : X ⟶ Y) : (f-g).betti = f.betti - g.betti :=
  (betti R).map_sub

lemma sum_betti {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).betti = ∑ i ∈ s, (f i).betti :=
  (betti R).map_sum ..

/-- One-place test at infinity. -/
lemma sea_ext {A B : Sea R} {m n : A ⟶ B}
    (e : m.localMap arch = n.localMap arch) : m = n := by
  exact Atlantic.local_ext arch e

namespace Hom

/-- At the specified cutoffs, this Atlantic arrow represents this morphism. -/
def Rep (f : X ⟶ Y) (m : X.sea q ⟶ Y.sea r) : Prop :=
  Links f.betti m

def Reaches (f : X ⟶ Y) (q r : ℝ) : Prop :=
  ∃ m : X.sea q ⟶ Y.sea r, f.Rep m

theorem reaches (f : X ⟶ Y) (q : ℝ) : ∃ r, f.Reaches q r := f.lift q

variable {f f' : X ⟶ Y} {g : Y ⟶ Z}
variable {m m' : X.sea q ⟶ Y.sea r} {n : Y.sea r ⟶ Z.sea t}

namespace Rep

@[reassoc] lemma beta (h : f.Rep m) :
    X.beta q ≫ f.betti = m.localMap arch ≫ Y.beta r := h

theorem unique (h : f.Rep m) (k : f.Rep m') : m = m' :=
  sea_ext ((cancel_mono _).mp (h.beta.symm.trans k.beta))


theorem ext (h : f.Rep m) (k : f'.Rep m) : f = f' :=
  Shore.ext ((cancel_epi _).mp (h.beta.trans k.beta.symm))

lemma injective (h : f.Rep m) (k : f'.Rep m') : m = m' ↔ f = f' :=
  ⟨by rintro rfl; exact h.ext k, by rintro rfl; exact h.unique k⟩

lemma id (X : Shore R) (q) : Rep (𝟙 X) (𝟙 (X.sea q)) := Links.id ..

lemma rise (X : Shore R) (l : q ≤ r) : Rep (𝟙 X) (X.rise l) := Links.rise ..

lemma comp (h : f.Rep m) (k : g.Rep n) : (f ≫ g).Rep (m ≫ n) :=
  Links.comp h k

lemma zero : Rep 0 (0 : X.sea q ⟶ Y.sea r) := Links.zero

lemma add (h : f.Rep m) (k : f'.Rep m') : (f+f').Rep (m+m') :=
  Links.add h k

lemma neg (h : f.Rep m) : (-f).Rep (-m) := Links.neg h

lemma sub (h : f.Rep m) (k : f'.Rep m') : (f-f').Rep (m-m') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)} {m : I → (X.sea q ⟶ Y.sea r)}
    (h : ∀ i ∈ s, (f i).Rep (m i)) :
    (∑ i ∈ s, f i).Rep (∑ i ∈ s, m i) := by
  rw [Rep,Links,sum_betti,Preadditive.comp_sum,
    Atlantic.Hom.localMap_sum,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i e => (h i e).beta


lemma post (h : f.Rep m) (l : r ≤ t) : f.Rep (m ≫ Y.rise l) :=
  Links.post h l

lemma pre (h : f.Rep m) (l : t ≤ q) : f.Rep (X.rise l ≫ m) := by
  simpa using (rise X l).comp h

@[reassoc]
lemma compare (h : f.Rep m)
    {q' r'} {m' : X.sea q' ⟶ Y.sea r'} (k : f.Rep m')
    (a : q ≤ q') (b : r ≤ r') :
    m ≫ Y.rise b = X.rise a ≫ m' :=
  (h.post b).unique (k.pre a)

lemma reaches (h : f.Rep m) : f.Reaches q r := ⟨_,h⟩

end Rep

namespace Reaches

def rep (h : f.Reaches q r) : X.sea q ⟶ Y.sea r :=
  h.choose

theorem spec (h : f.Reaches q r) : f.Rep h.rep :=
  h.choose_spec

lemma eq (h : f.Reaches q r) (k : f.Rep m) : h.rep = m :=
  h.spec.unique k

@[reassoc]
lemma beta (h : f.Reaches q r) :
    X.beta q ≫ f.betti = h.rep.localMap arch ≫ Y.beta r :=
  h.spec.beta

lemma mono (h : f.Reaches q r) {q' r'} (a : q' ≤ q) (b : r ≤ r') :
    f.Reaches q' r' :=
  ((h.spec.post b).pre a).reaches

lemma post (h : f.Reaches q r) (b : r ≤ t) : f.Reaches q t :=
  h.mono le_rfl b

lemma pre (h : f.Reaches q r) (a : t ≤ q) : f.Reaches t r :=
  h.mono a le_rfl


lemma id (X : Shore R) (l : q ≤ r) : Reaches (𝟙 X) q r :=
  (Rep.rise X l).reaches

lemma comp (h : f.Reaches q r) (k : g.Reaches r t) : (f ≫ g).Reaches q t :=
  (h.spec.comp k.spec).reaches

lemma zero : Reaches (0 : X ⟶ Y) q r := Rep.zero.reaches

lemma add (h : f.Reaches q r) (k : f'.Reaches q r) : (f+f').Reaches q r :=
  (h.spec.add k.spec).reaches

lemma neg (h : f.Reaches q r) : (-f).Reaches q r := h.spec.neg.reaches

lemma sub (h : f.Reaches q r) (k : f'.Reaches q r) : (f-f').Reaches q r :=
  (h.spec.sub k.spec).reaches

lemma sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)}
    (h : ∀ i ∈ s, (f i).Reaches q r) :
    (∑ i ∈ s, f i).Reaches q r :=
  Finset.sum_induction _ (Reaches · q r) (fun _ _ => add) zero h

@[reassoc] lemma rep_comp (h : f.Reaches q r) (k : g.Reaches r t) :
    h.rep ≫ k.rep = (h.comp k).rep :=
  (h.spec.comp k.spec).unique (h.comp k).spec

@[reassoc] lemma rep_rise (h : f.Reaches q r) (l : r ≤ t) :
    h.rep ≫ Y.rise l = (h.post l).rep :=
  (h.spec.post l).unique (h.post l).spec

@[reassoc] lemma rise_rep (h : f.Reaches q r) (l : t ≤ q) :
    X.rise l ≫ h.rep = (h.pre l).rep :=
  (h.spec.pre l).unique (h.pre l).spec

end Reaches
end Hom

@[simp] lemma rise_refl (X : Shore R) (q) : X.rise (le_refl q) = 𝟙 _ :=
  (Hom.Rep.rise X _).unique (.id ..)

@[reassoc (attr := simp)] lemma rise_rise (X : Shore R) (a : q ≤ r) (b : r ≤ t) :
    X.rise a ≫ X.rise b = X.rise (a.trans b) :=
  ((Hom.Rep.rise X a).post b).unique (.rise ..)

end Shore

namespace Calm

open Shore

variable {R : Realization} {X Y Z : Calm R}

/-- Sea arrow of a calm arrow, any cutoff. -/
abbrev Hom.sea (f : X ⟶ Y) (q) : X.sea q ⟶ Y.sea q :=
  smooth _ (f.wet q)

lemma Hom.links (f : X ⟶ Y) (q) : Links f.bettiL (f.sea q) :=
  byLiteral (betaLA_bettiLA f q)

/-- Calm to meromorphic. -/
def Hom.carry (f : X ⟶ Y) : X.toShore ⟶ Y.toShore :=
  ⟨f.bettiL, fun q => ⟨q,_,f.links q⟩⟩

lemma Hom.rep (f : X ⟶ Y) (q) : f.carry.Rep (f.sea q) := f.links q

lemma Hom.reaches (f : X ⟶ Y) (q) : f.carry.Reaches q q :=
  (f.rep q).reaches

@[simp] lemma carry_betti (f : X ⟶ Y) : f.carry.betti = f.bettiL := rfl

@[simp] lemma id_carry (X : Calm R) : Hom.carry (𝟙 X) = 𝟙 _ :=
  Shore.ext (id_bettiL _)


@[simp] lemma comp_carry (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).carry = f.carry ≫ g.carry :=
  Shore.ext (comp_bettiL ..)

@[simp] lemma add_carry (f g : X ⟶ Y) :
    (f+g).carry = f.carry + g.carry :=
  Shore.ext (add_bettiL ..)

@[instance_reducible]
def carry (R : Realization) : Calm R ⥤ Shore R where
  obj X := X.toShore
  map f := f.carry
  map_id := id_carry
  map_comp := comp_carry

instance (R : Realization) : (carry R).Additive where
  map_add := add_carry ..

lemma carry_injective {f g : X ⟶ Y} (e : f.carry = g.carry) : f = g :=
  ext_bettiL (congrArg Shore.Hom.betti e)

instance (R : Realization) : (carry R).Faithful where
  map_injective := carry_injective

@[simp] lemma zero_carry : (0 : X ⟶ Y).carry = 0 :=
  (carry R).map_zero X Y

@[simp] lemma neg_carry (f : X ⟶ Y) : (-f).carry = -f.carry :=
  (carry R).map_neg

@[simp] lemma sub_carry (f g : X ⟶ Y) :
    (f-g).carry = f.carry - g.carry :=
  (carry R).map_sub

lemma sum_carry {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).carry = ∑ i ∈ s, (f i).carry :=
  (carry R).map_sum ..

@[simp] lemma id_sea (X : Calm R) (q) :
    Hom.sea (𝟙 X) q = 𝟙 _ :=
  Atlantic.ofSmooth_id _


@[simp] lemma comp_sea (f : X ⟶ Y) (g : Y ⟶ Z) (q) :
    (f ≫ g).sea q = f.sea q ≫ g.sea q :=
  (Atlantic.ofSmooth_comp (f.wet q).lifts (g.wet q).lifts).symm

@[simp] lemma add_sea (f g : X ⟶ Y) (q) :
    (f+g).sea q = f.sea q + g.sea q :=
  Atlantic.ofSmooth_add (f.wet q).lifts (g.wet q).lifts

@[instance_reducible]
def atSea (R : Realization) (q : ℝ) : Calm R ⥤ Sea R where
  obj X := X.sea q
  map f := f.sea q
  map_id X := id_sea X q
  map_comp f g := comp_sea f g q

instance (R : Realization) (q) : (atSea R q).Additive where
  map_add := add_sea ..

lemma sea_injective {f g : X ⟶ Y} (q) (e : f.sea q = g.sea q) : f = g :=
  carry_injective (((f.rep q).injective (g.rep q)).mp e)

instance (R : Realization) (q) : (atSea R q).Faithful where
  map_injective := sea_injective q

@[reassoc]
lemma sea_rise (f : X ⟶ Y) {q r} (h : q ≤ r) :
    f.sea q ≫ Y.rise h = X.rise h ≫ f.sea r :=
  (f.rep q).compare (f.rep r) h h

end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
