module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Hom

/-!
## The wide system category

We assume `[Nonempty V]` for preadditivity and for the application rules
on high sections. For faithfulness any one band suffices if `[Nontrivial V]`.
-/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z : Wide V C}
variable {a b c : Pole V}

namespace Intertwines

open Band.Hom

theorem id (X : Wide V C) (ha : X.High a) (ab : a ≤ b) :
    Intertwines (X:=X) (Y:=X) (fun _ ↦ 𝟙 _) ha (ha.mono ab) (X.inc ha ab) where
  allows v := Allows.id _ (neg_le_neg (ab v))
  test v l := by
    refine ⟨l,Allows.id _ le_rfl,?_⟩
    rw [app_id _ (neg_le_neg (ab v)) le_rfl]
    simp

variable {m s : ∀ v, X.band v ⟶ Y.band v} {n : ∀ v, Y.band v ⟶ Z.band v}
variable {e e' : X.E a ⟶ Y.E b} {f : Y.E b ⟶ Z.E c}
variable {ha : X.High a} {hb : Y.High b} {hc : Z.High c}

theorem comp (hm : Intertwines m ha hb e) (hn : Intertwines n hb hc f) :
    Intertwines (fun v ↦ m v ≫ n v) ha hc (e ≫ f) where
  allows v := (hm.allows v).comp (hn.allows v)
  test v l'' := by
    obtain ⟨l',al',h'⟩ := hn.test v l''
    obtain ⟨l,al,h⟩ := hm.test v l'
    refine ⟨l,al.comp al',?_⟩
    rw [← app_app (hm.allows v) al (hn.allows v) al', ← Category.assoc, h,
      Category.assoc, h', Category.assoc]

theorem zero (ha : X.High a) (hb : Y.High b) : Intertwines (fun _ ↦ 0) ha hb 0 where
  allows _ := Allows.zero ..
  test _ l := ⟨l,Allows.zero ..,by simp⟩

theorem neg (hm : Intertwines m ha hb e) : Intertwines (fun v ↦ -m v) ha hb (-e) where
  allows v := (hm.allows v).neg
  test v l := by
    obtain ⟨_,al,h⟩ := hm.test v l
    exact ⟨_,al.neg,by simp [app_neg (hm.allows v) al,h]⟩

theorem add (hm : Intertwines m ha hb e) (hs : Intertwines s ha hb e') :
    Intertwines (fun v ↦ m v + s v) ha hb (e+e') where
  allows v := (hm.allows v).add (hs.allows v)
  test v l := by
    obtain ⟨f,p,q⟩ := (m v).both (s v)
    obtain ⟨_,h⟩ := f.edge_high l
    refine ⟨_,(p.allows h).add (q.allows h),?_⟩
    rw [app_add (hm.allows v) (p.allows h) (hs.allows v) (q.allows h)]
    rw [Preadditive.comp_add, hm.square, hs.square, Preadditive.add_comp]

end Intertwines

namespace Hom

instance : Category (Wide V C) where
  id X := {
    localMap := fun _ ↦ 𝟙 _
    fee := ⟨1,fun _ ↦ Band.Hom.Fits.id _⟩
    preserves := fun ha ↦ ⟨_,ha,_, Intertwines.id X ha le_rfl⟩ }
  comp m n := {
    localMap := fun v ↦ m.localMap v ≫ n.localMap v
    fee :=
      let ⟨f,hf⟩ := m.fits; let ⟨g,hg⟩ := n.fits
      ⟨g*f,fun v ↦ (hf v).comp (hg v)⟩
    preserves := fun ha ↦
      let ⟨_,hb,_,hm⟩ := m.preserves ha
      let ⟨_,hc,_,hn⟩ := n.preserves hb
      ⟨_,hc,_,hm.comp hn⟩ }
  id_comp m := ext _ _ fun v ↦ Category.id_comp (m.localMap v)
  comp_id m := ext _ _ fun v ↦ Category.comp_id (m.localMap v)
  assoc m n q := ext _ _ fun v ↦ Category.assoc (m.localMap v) (n.localMap v) (q.localMap v)

@[simp] theorem localMap_id (X : Wide V C) (v : V) : localMap (𝟙 X) v = 𝟙 _ := rfl

@[simp] theorem localMap_comp (m : X ⟶ Y) (n : Y ⟶ Z) (v : V) :
    localMap (m ≫ n) v = m.localMap v ≫ n.localMap v := rfl

theorem Fits.id (X : Wide V C) : Fits (𝟙 X) 1 := fun _ ↦ Band.Hom.Fits.id _

theorem Allows.id (X : Wide V C) (ab : a ≤ b) : Allows (𝟙 X) a b := (Fits.id X).le ab

variable {m s : X ⟶ Y} {n : Y ⟶ Z}

theorem Fits.comp {f g} (hm : m.Fits f) (hn : n.Fits g) : Fits (m ≫ n) (g*f) :=
  fun v ↦ (hm v).comp (hn v)

theorem Allows.comp (h : m.Allows a b) (h' : n.Allows b c) : Allows (m ≫ n) a c :=
  fun v ↦ (h v).comp (h' v)

variable [Nonempty V]

@[reassoc] theorem onE_id (X : Wide V C) (ha : X.High a) (ab : a ≤ b) :
    onE (𝟙 X) ha (ha.mono ab) (Allows.id X ab) = X.inc ha ab :=
  (intertwines ..).unique (Intertwines.id X ha ab)

@[simp] theorem onE_id_self (X : Wide V C) (ha : X.High a) :
    onE (𝟙 X) ha ha (Allows.id X le_rfl) = 𝟙 _ := by
  rw [onE_id X ha le_rfl, Data.inc_refl]

@[reassoc] theorem onE_onE (ha : X.High a) (hb : Y.High b) (hc : Z.High c)
    (h : m.Allows a b) (h' : n.Allows b c) :
    m.onE ha hb h ≫ n.onE hb hc h' = onE (m ≫ n) ha hc (h.comp h') :=
  ((m.intertwines ..).comp (n.intertwines ..)).unique (intertwines (m ≫ n) ..)

instance : Zero (X ⟶ Y) where
  zero := {
    localMap := fun _ ↦ 0
    fee := ⟨1, fun _ ↦ Band.Hom.Fits.zero _ _ _⟩
    preserves := fun ha ↦
      let ⟨_,hb,_⟩ := Y.exists_high_ge 0
      ⟨_,hb,_, Intertwines.zero ha hb⟩ }

instance : Neg (X ⟶ Y) where
  neg m := {
    localMap := fun v ↦ -m.localMap v
    fee := let ⟨_,h⟩ := m.fits; ⟨_,fun v ↦ (h v).neg⟩
    preserves := fun ha ↦
      let ⟨_,hb,_,hm⟩ := m.preserves ha
      ⟨_,hb,_,hm.neg⟩ }

instance : Add (X ⟶ Y) where
  add m n := {
    localMap := fun v ↦ m.localMap v + n.localMap v
    fee := let ⟨_,p,q⟩ := m.both n; ⟨_,fun v ↦ (p v).add (q v)⟩
    preserves := fun {a} ha ↦
      let ⟨_,hb,p,q⟩ := m.both_high n a
      ⟨_,hb,_,(m.intertwines ha hb p).add (n.intertwines ha hb q)⟩ }

@[simp] theorem localMap_zero (X Y : Wide V C) (v : V) : (0 : X ⟶ Y).localMap v = 0 := rfl

omit [Nonempty V] in
@[simp] theorem localMap_neg (m : X ⟶ Y) (v : V) :
    (-m).localMap v = -m.localMap v := rfl

@[simp] theorem localMap_add (m s : X ⟶ Y) (v : V) :
    (m+s).localMap v = m.localMap v + s.localMap v := rfl

instance : AddCommGroup (X ⟶ Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add m := ext _ _ fun _ ↦ by simp
  add_zero m := ext _ _ fun _ ↦ by simp
  neg_add_cancel m := ext _ _ fun _ ↦ by simp
  add_comm m n := ext _ _ fun _ ↦ by simp [add_comm]
  add_assoc m n p := ext _ _ fun _ ↦ by simp [add_assoc]

instance : Preadditive (Wide V C) where
  add_comp _ _ _ _ _ _ := ext _ _ fun _ ↦ by simp [Preadditive.add_comp]
  comp_add _ _ _ _ _ _ := ext _ _ fun _ ↦ by simp [Preadditive.comp_add]

@[simp] theorem localMap_sub (m s : X ⟶ Y) (v : V) :
    (m-s).localMap v = m.localMap v - s.localMap v := by simp [sub_eq_add_neg]

@[simp] theorem Allows.zero (X Y : Wide V C) (a b) : (0 : X ⟶ Y).Allows a b :=
  fun _ ↦ Band.Hom.Allows.zero ..

omit [Nonempty V] in
theorem Allows.neg (h : m.Allows a b) : (-m).Allows a b := fun v ↦ (h v).neg

theorem Allows.add (h : m.Allows a b) (h' : s.Allows a b) : (m+s).Allows a b :=
  fun v ↦ (h v).add (h' v)

theorem Allows.sub (h : m.Allows a b) (h' : s.Allows a b) : (m-s).Allows a b :=
  sub_eq_add_neg m s ▸ h.add h'.neg

@[simp] theorem Fits.zero (X Y : Wide V C) (f) : (0 : X ⟶ Y).Fits f :=
  fun _ ↦ Band.Hom.Fits.zero _ _ _

omit [Nonempty V] in
theorem Fits.neg {f} (h : m.Fits f) : (-m).Fits f := fun v ↦ (h v).neg

theorem Fits.add {f} (h : m.Fits f) (h' : s.Fits f) : (m+s).Fits f :=
  fun v ↦ (h v).add (h' v)

theorem Fits.sub {f} (h : m.Fits f) (h' : s.Fits f) : (m-s).Fits f :=
  sub_eq_add_neg m s ▸ h.add h'.neg

variable (ha : X.High a) (hb : Y.High b)

@[simp] theorem onE_zero : (0 : X ⟶ Y).onE ha hb (Allows.zero _ _ _ _) = 0 :=
  (intertwines ..).unique (Intertwines.zero ..)

@[reassoc] theorem onE_neg (h : m.Allows a b) :
    (-m).onE ha hb h.neg = -m.onE ha hb h :=
  (intertwines ..).unique (m.intertwines ..).neg

@[reassoc] theorem onE_add (h : m.Allows a b) (h' : s.Allows a b) :
    (m+s).onE ha hb (h.add h') = m.onE ha hb h + s.onE ha hb h' :=
  (intertwines ..).unique ((m.intertwines ..).add (s.intertwines ..))

@[reassoc] theorem onE_sub (h : m.Allows a b) (h' : s.Allows a b) :
    (m-s).onE ha hb (h.sub h') = m.onE ha hb h - s.onE ha hb h' := by
  rw [congr_onE (sub_eq_add_neg ..), onE_add ha hb h h'.neg, onE_neg ha hb h', sub_eq_add_neg]

variable {ι : Type*} (p : ι → (X ⟶ Y))

@[simp] theorem localMap_sum (t : Finset ι) (v : V) :
    (∑ i ∈ t, p i).localMap v = ∑ i ∈ t, (p i).localMap v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h,ih]

theorem Allows.sum (t : Finset ι) (h : ∀ i, (p i).Allows a b) :
    (∑ i ∈ t, p i).Allows a b := by
  intro v; rw [localMap_sum]; exact Band.Hom.Allows.sum _ _ (fun i ↦ h i v)

theorem Fits.sum {f} (t : Finset ι) (h : ∀ i, (p i).Fits f) :
    (∑ i ∈ t, p i).Fits f := by
  intro v; rw [localMap_sum]; exact Band.Hom.Fits.sum _ _ (fun i ↦ h i v)

@[reassoc] theorem onE_sum (t : Finset ι) (h : ∀ i, (p i).Allows a b) :
    (∑ i ∈ t, p i).onE ha hb (Allows.sum p t h) = ∑ i ∈ t, (p i).onE ha hb (h i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [congr_onE (Finset.sum_empty ..), onE_zero, Finset.sum_empty]
  | insert i t hi ih =>
    rw [congr_onE (Finset.sum_insert hi), onE_add _ _ (h i) (Allows.sum p t h),
      ih, Finset.sum_insert hi]

end Hom
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
