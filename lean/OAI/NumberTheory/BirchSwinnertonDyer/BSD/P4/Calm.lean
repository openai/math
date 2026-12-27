module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Object
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-! # Level-preserving morphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open P2 Wide

/-- Shores with **smooth** maps at all cutoffs, preserving level.
They need not preserve all pole bounds but pay a fixed additive fee.
This will embed in the meromorphic category. -/
structure Calm (R : Realization) extends Shore R

/-- See `Calm`. -/
abbrev Shore.calm {R : Realization} (X : Shore R) : Calm R := ⟨X⟩

namespace Calm

variable {R : Realization}

/-- Pointwise fee (additive shift). -/
abbrev Flat {X Y : Tide (Place ℚ) (Log.Raw R.A)} (m : X ⟶ Y)
    (a : Pole (Place ℚ)) :=
  ∀ q, (m.app q).Fits (Fee.shift a)

/-- Ordinary tameness as cutoff varies polynomially. -/
def Steady {I : Type} (u : I → ℝ) {X Y : I → Tide (Place ℚ) (Log.Raw R.A)}
    (m : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃J : Type⦄ (v : J → ℝ) (s : J → I), Poly v (u ∘ s) →
    ∀ ⦃q⦄, Poly v q →
      MapTame R.W.tameA Place.sizeR v (fun j => (m (s j)).app (q j))

@[ext] structure Hom (X Y : Calm R) where
  tide : X.toTide ⟶ Y.toTide
  flat : ∃ a, Flat tide a
  steady : Steady (0 : Unit → ℝ) (fun _ => tide)


namespace Flat

variable {X Y Z : Tide (Place ℚ) (Log.Raw R.A)}
variable {m m' : X ⟶ Y} {n : Y ⟶ Z} {a b : Pole (Place ℚ)}

theorem mono (hm : Flat m a) (h : a ≤ b) : Flat m b :=
  fun q => (hm q).mono ((Fee.shift_le_shift ..).mpr h)

theorem id (X : Tide (Place ℚ) (Log.Raw R.A)) : Flat (𝟙 X) 0 := by
  intro q
  rw [Fee.shift_zero,Tide.id_app]
  exact .id _

theorem comp (hm : Flat m a) (hn : Flat n b) : Flat (m ≫ n) (a+b) := by
  intro q
  rw [add_comm,Fee.shift_add]
  exact (hm q).comp (hn q)

theorem zero (a : Pole (Place ℚ)) : Flat (0 : X ⟶ Y) a :=
  fun _ => .zero _ _ _

theorem add (hm : Flat m a) (hn : Flat m' a) : Flat (m+m') a :=
  fun q => (hm q).add (hn q)

theorem neg (hm : Flat m a) : Flat (-m) a :=
  fun q => (hm q).neg

end Flat


namespace Steady

variable {I J : Type} {u : I → ℝ}
variable {X Y : I → Tide (Place ℚ) (Log.Raw R.A)}
variable {m : ∀ i, X i ⟶ Y i}

theorem reindex (h : Steady u m) (s : J → I) : Steady (u ∘ s) (fun j => m (s j)) :=
  fun _ v r => h v (s ∘ r)

theorem mono (h : Steady u m) {w} (e : Poly w u) : Steady w m :=
  fun _ v r l => h v r (l.trans (e.comp _))

theorem app (h : Steady u m) {q} (hq : Poly u q) :
    MapTame R.W.tameA Place.sizeR u (fun i => (m i).app (q i)) :=
  h u id (.refl _) hq

theorem zero : Steady u (fun i => (0 : X i ⟶ Y i)) :=
  fun _ _ _ _ _ _ => MapTame.zero

theorem neg (h : Steady u m) : Steady u (fun i => -m i) :=
  fun _ _ _ e _ mq => (h _ _ e mq).neg

end Steady

/-- Calm gauge: objects and smooth arrow through log cutoffs,
with specified fee envelope. -/
structure Still {I : Type} (u : I → ℝ) (X Y : I → Shore R)
    (m : ∀ i, (X i).toTide ⟶ (Y i).toTide) (a : I → Pole (Place ℚ)) : Prop where
  source : Shore.Tame u X
  target : Shore.Tame u Y
  steady : Steady u m
  small : SmallPole Place.sizeR u a
  flat (i) : Flat (m i) (a i)

namespace Still

variable {I J : Type} {u : I → ℝ} {X Y Z : I → Shore R}
variable {m m' : ∀ i, (X i).toTide ⟶ (Y i).toTide} {n : ∀ i, (Y i).toTide ⟶ (Z i).toTide}
variable {a b : I → Pole (Place ℚ)}

theorem reindex (h : Still u X Y m a) (s : J → I) :
    Still (u ∘ s) (X ∘ s) (Y ∘ s) (fun j => m (s j)) (a ∘ s) :=
  ⟨h.source.reindex s, h.target.reindex s, h.steady.reindex s, h.small.comp s, fun _ => h.flat _⟩

theorem mono (h : Still u X Y m a) {w} (e : Poly w u) :
    Still w X Y m a :=
  ⟨h.source.mono e, h.target.mono e, h.steady.mono e, h.small.mono e, h.flat⟩

theorem point (h : Still u X Y m a) (i : I) :
    Still (0 : Unit → ℝ) (fun _ => X i) (fun _ => Y i) (fun _ => m i) (fun _ => a i) :=
  (h.reindex fun _ => i).mono (.const ..)

theorem le (h : Still u X Y m a) (small : SmallPole Place.sizeR u b) (l : a ≤ b) :
    Still u X Y m b :=
  { h with small := small, flat := fun i => Flat.mono (h.flat i) (l i) }

theorem congr (h : Still u X Y m a) (hm : ∀ i, m i = m' i) :
    Still u X Y m' a :=
  funext hm ▸ h


theorem id (t : Shore.Tame u X) :
    Still u X X (fun _ => 𝟙 _) 0 :=
  ⟨t,t,fun _ _ r e _ mq => MapTame.id (((t.reindex r).mono e).frame mq),
   .zero ..,fun _ => Flat.id _⟩

theorem zero (tx : Shore.Tame u X) (ty : Shore.Tame u Y) (ha : SmallPole Place.sizeR u a) :
    Still u X Y (fun _ => 0) a :=
  ⟨tx,ty,.zero,ha,fun _ => Flat.zero _⟩

theorem neg (h : Still u X Y m a) :
    Still u X Y (fun i => -m i) a :=
  { h with steady := h.steady.neg, flat := fun i => Flat.neg (h.flat i) }

theorem comp (h : Still u X Y m a) (k : Still u Y Z n b) :
    Still u X Z (fun i => m i ≫ n i) (a+b) where
  source := h.source
  target := k.target
  small := h.small.add k.small
  flat i := Flat.comp (h.flat i) (k.flat i)
  steady := by
    intro J v r e q mq
    have hm := (h.reindex r).mono e
    have hn := (k.reindex r).mono e
    exact (hm.steady.app mq).comp (hn.steady.app mq) (hm.source.frame mq) (hn.target.frame mq)
      (.shift hm.small) (.shift hn.small) (fun i => hm.flat i _) (fun i => hn.flat i _)

theorem add (h : Still u X Y m a) (k : Still u X Y m' a) :
    Still u X Y (fun i => m i + m' i) a := by
  refine { h with flat := fun i => Flat.add (h.flat i) (k.flat i), steady := ?_ }
  intro J v r e q mq

  have hm := (h.reindex r).mono e
  have hn := (k.reindex r).mono e
  exact (hm.steady.app mq).add (hn.steady.app mq) (hm.source.frame mq) (hm.target.frame mq)
    (.shift hm.small) (fun i => hm.flat i _) (fun i => hn.flat i _)

theorem add_sup (h : Still u X Y m a) (k : Still u X Y m' b) :
    Still u X Y (fun i => m i + m' i) (a ⊔ b) :=
  let l := h.small.sup k.small
  (h.le l le_sup_left).add (k.le l le_sup_right)

end Still

variable {X Y Z : Calm R}

abbrev Single (X Y : Calm R) (m : X.toTide ⟶ Y.toTide) (a : Pole (Place ℚ)) :=
  Still (0 : Unit → ℝ) (fun _ => X.toShore) (fun _ => Y.toShore) (fun _ => m) (fun _ => a)

theorem Hom.exists_still (f : Hom X Y) : ∃ a, Single X Y f.tide a :=
  let ⟨a,h⟩ := f.flat
  ⟨a,X.tame,Y.tame,f.steady,.const .., fun _ => h⟩

/-- Calm arrow from a single estimate. -/
abbrev ofSingle (m : X.toTide ⟶ Y.toTide) (h : ∃ a, Single X Y m a) : Hom X Y :=
  ⟨m, ⟨_, h.choose_spec.flat ()⟩, h.choose_spec.steady⟩


instance : Category (Calm R) where
  Hom := Hom
  id X := ofSingle (𝟙 _) ⟨0, Still.id X.tame⟩
  comp f g := ofSingle (f.tide ≫ g.tide) (by
    obtain ⟨a,h⟩ := f.exists_still
    obtain ⟨b,k⟩ := g.exists_still
    exact ⟨a+b,h.comp k⟩)
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

theorem ext {f g : X ⟶ Y} (e : f.tide = g.tide) : f = g :=
  Hom.ext e

@[simp] lemma id_tide (X : Calm R) : Hom.tide (𝟙 X) = 𝟙 _ := rfl

@[simp] lemma comp_tide (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).tide = f.tide ≫ g.tide := rfl

instance : Zero (X ⟶ Y) :=
  ⟨ofSingle 0 ⟨0, Still.zero X.tame Y.tame (.zero ..)⟩⟩

instance : Add (X ⟶ Y) :=
  ⟨fun f g => ofSingle (f.tide + g.tide) (by
    obtain ⟨a,h⟩ := f.exists_still
    obtain ⟨b,k⟩ := g.exists_still
    exact ⟨_, h.add_sup k⟩)⟩

instance : Neg (X ⟶ Y) :=
  ⟨fun f => ofSingle (-f.tide) (by
    obtain ⟨a,h⟩ := f.exists_still
    exact ⟨_, h.neg⟩)⟩

@[simp] lemma zero_tide : (0 : X ⟶ Y).tide = 0 := rfl
@[simp] lemma add_tide (f g : X ⟶ Y) : (f + g).tide = f.tide + g.tide := rfl
@[simp] lemma neg_tide (f : X ⟶ Y) : (-f).tide = -f.tide := rfl

instance : Preadditive (Calm R) where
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

/-- Underlying Tide arrow. -/
@[instance_reducible] def forget (R : Realization) :
    Calm R ⥤ Tide (Place ℚ) (Log.Raw R.A) where
  obj X := X.toTide
  map f := f.tide
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Realization) : (forget R).Additive where
  map_add := rfl

instance (R : Realization) : (forget R).Faithful where
  map_injective := ext

@[simp] lemma sub_tide (f g : X ⟶ Y) : (f-g).tide = f.tide - g.tide :=
  (forget R).map_sub (f := f) (g := g)

lemma sum_tide {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i : X ⟶ Y).tide = ∑ i ∈ s, (f i).tide :=
  (forget R).map_sum f s

/-- Short for component of underlying Tide arrow. -/
abbrev Hom.app (f : X ⟶ Y) (q) : X.X q ⟶ Y.X q := f.tide.app q

/-- Additive-shift envelope. -/
abbrev Fits (f : X ⟶ Y) (a : Pole (Place ℚ)) :=
  Flat f.tide a

/-- Test a family at a specified shift envelope. -/
abbrev Good {I : Type} (u : I → ℝ) {X Y : I → Calm R}
    (f : ∀ i, X i ⟶ Y i) (a : I → Pole (Place ℚ)) :=
  Still u (fun i => (X i).toShore) (fun i => (Y i).toShore) (fun i => (f i).tide) a

namespace Fits

variable {f f' : X ⟶ Y} {g : Y ⟶ Z}
variable {a b : Pole (Place ℚ)}

lemma mono (h : Fits f a) (l : a ≤ b) : Fits f b := Flat.mono h l
lemma zero (a) : Fits (0 : X ⟶ Y) a := Flat.zero a
lemma id (X : Calm R) : Fits (𝟙 X) 0 := Flat.id _
lemma comp (h : Fits f a) (k : Fits g b) : Fits (f ≫ g) (a+b) := Flat.comp h k
lemma add (h : Fits f a) (k : Fits f' a) : Fits (f+f') a := Flat.add h k
lemma neg (h : Fits f a) : Fits (-f) a := Flat.neg h

end Fits


abbrev Tame {I : Type} (u : I → ℝ) (X : I → Calm R) :=
  Shore.Tame u (fun i => (X i).toShore)

namespace Good

variable {I J : Type} {u : I → ℝ} {X Y Z : I → Calm R}
variable {f f' : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
variable {a b : I → Pole (Place ℚ)}

lemma flat (h : Good u f a) (i : I) : Fits (f i) (a i) := Still.flat h i

lemma reindex (h : Good u f a) (r : J → I) :
    Good (u ∘ r) (fun j => f (r j)) (a ∘ r) := Still.reindex h r

lemma mono (h : Good u f a) {w} (l : Poly w u) :
    Good w f a := Still.mono h l

lemma le (h : Good u f a) (hb : SmallPole Place.sizeR u b) (l : a ≤ b) :
    Good u f b := Still.le h hb l

lemma zero (hx : Tame u X) (hy : Tame u Y) (ha : SmallPole Place.sizeR u a) :
    Good u (fun _ => 0 : ∀ i, X i ⟶ Y i) a := Still.zero hx hy ha

lemma id (hx : Tame u X) : Good u (fun i => 𝟙 (X i)) 0 := Still.id hx

lemma comp (h : Good u f a) (k : Good u g b) :
    Good u (fun i => f i ≫ g i) (a+b) := Still.comp h k

lemma add (h : Good u f a) (k : Good u f' a) : Good u (fun i => f i + f' i) a :=
  Still.add h k

lemma neg (h : Good u f a) : Good u (fun i => -f i) a := Still.neg h

end Good
end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
