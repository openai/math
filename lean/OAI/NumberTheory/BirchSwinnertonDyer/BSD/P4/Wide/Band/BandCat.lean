module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandHom

/-! ## The preadditive category of bands -/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide.Band

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z W : Band C}
variable {i j k l i' j' k' l' : ℝ}

namespace Rep

def id (X : Band C) : Rep X X where
  Allows k l := l ≤ k
  mono h a b := b.trans (h.trans a)
  exists_toll := ⟨1,by simp⟩
  app hk hl := X.tr hk hl
  tr_app _ _ _ _ := X.tr_tr ..
  app_tr _ _ _ _ := X.tr_tr ..

end Rep

namespace Hom

variable (m : X ⟶ Y) (n : Y ⟶ Z)

/-- Factorization of an allowance through two maps. -/
def Via (k k' : ℝ) := ∃ i, m.Allows k i ∧ n.Allows i k'

variable {m n}

theorem Via.mono (h : Via m n k k') (a : k ≤ l) (b : l' ≤ k') : Via m n l l' :=
  let ⟨_,c,d⟩ := h
  ⟨_,c.mono a le_rfl,d.mono le_rfl b⟩

def viaApp (hk : Via m n k k') (hl : Via m n l l') : X.B k l ⟶ Z.B k' l' :=
  m.app hk.choose_spec.1 hl.choose_spec.1 ≫ n.app hk.choose_spec.2 hl.choose_spec.2


theorem Allows.min (a : m.Allows i k) (b : m.Allows j k) : m.Allows (i ⊓ j) k :=
  (le_total i j).elim (fun h ↦ by rwa [inf_eq_left.mpr h])
    (fun h ↦ by rwa [inf_eq_right.mpr h])

theorem Allows.max (a : m.Allows k i) (b : m.Allows k j) : m.Allows k (i ⊔ j) :=
  (le_total i j).elim (fun h ↦ by rwa [sup_eq_right.mpr h])
    (fun h ↦ by rwa [sup_eq_left.mpr h])

theorem via_eq (a : m.Allows k i) (b : m.Allows l j) (c : n.Allows i k') (d : n.Allows j l')
    (a' : m.Allows k i') (b' : m.Allows l j') (c' : n.Allows i' k') (d' : n.Allows j' l') :
    m.app a b ≫ n.app c d = m.app a' b' ≫ n.app c' d' := by
  rw [← n.tr_app inf_le_left inf_le_left (c.min c') (d.min d'),
    ← n.tr_app inf_le_right inf_le_right (c.min c') (d.min d')]
  rw [m.app_tr_assoc,m.app_tr_assoc]

theorem viaApp_eq (a : m.Allows k i) (b : m.Allows l j) (c : n.Allows i k') (d : n.Allows j l') :
    viaApp (m:=m) (n:=n) ⟨_,a,c⟩ ⟨_,b,d⟩ = m.app a b ≫ n.app c d := via_eq ..

variable (m n)

def compRep : Rep X Z where
  Allows := Via m n
  mono := Via.mono
  exists_toll := by
    obtain ⟨f,hf⟩ := m.fits
    obtain ⟨g,hg⟩ := n.fits
    refine ⟨g*f,fun k ↦ ?_⟩
    rw [Toll.mul_edge]
    exact ⟨_,hf k,hg _⟩
  app := viaApp
  tr_app ak al hk hl := by
    obtain ⟨_,a,c⟩ := hk
    obtain ⟨_,b,d⟩ := hl
    rw [viaApp_eq a b c d, tr_app_assoc]
    exact (viaApp_eq ..).symm
  app_tr hk hl ak al := by
    obtain ⟨_,a,c⟩ := hk
    obtain ⟨_,b,d⟩ := hl
    rw [viaApp_eq a b c d, Category.assoc, app_tr]
    exact (viaApp_eq ..).symm

instance : CategoryStruct (Band C) where
  id X := (Rep.id X).hom
  comp m n := (compRep m n).hom

theorem Allows.id (X : Band C) (a : i ≤ k) : (𝟙 X : X ⟶ X).Allows k i := (Rep.id X).allows a

theorem Fits.id (X : Band C) : (𝟙 X : X ⟶ X).Fits 1 := by
  intro k
  apply Allows.id
  simp

@[reassoc] theorem app_id (X : Band C) (a : i ≤ k) (b : j ≤ l) :
    (𝟙 X : X ⟶ X).app (Allows.id _ a) (Allows.id _ b) = X.tr a b :=
  (Rep.id X).hom_app a b

@[simp] theorem app_id_self (X : Band C) (k l : ℝ) :
    (𝟙 X : X ⟶ X).app (Allows.id _ (le_refl k)) (Allows.id _ (le_refl l)) = 𝟙 _ := by
  rw [app_id X le_rfl le_rfl, BandData.tr_refl]

variable {m n}

theorem Allows.comp (a : m.Allows k i) (b : n.Allows i k') : Allows (m ≫ n) k k' :=
  (compRep m n).allows ⟨_,a,b⟩

theorem Fits.comp {f g} (hm : m.Fits f) (hn : n.Fits g) : Fits (m ≫ n) (g*f) := by
  intro k
  rw [Toll.mul_edge]
  exact (hm k).comp (hn _)

@[reassoc] theorem app_app
    (a : m.Allows k i) (b : m.Allows l j) (c : n.Allows i k') (d : n.Allows j l') :
    m.app a b ≫ n.app c d = app (m ≫ n) (a.comp c) (b.comp d) :=
  ((compRep m n).hom_app ⟨_,a,c⟩ ⟨_,b,d⟩ |>.trans (viaApp_eq a b c d)).symm

variable (m n)

instance : Category (Band C) where
  id_comp {X Y} m := ext _ _ fun k l ↦ by
    obtain ⟨_,a⟩ := m.low k
    obtain ⟨_,b⟩ := m.high l
    have e := (app_app (Allows.id X le_rfl) (Allows.id X le_rfl) a b).symm
    rw [app_id_self, Category.id_comp] at e
    exact ⟨_,_,_,_,a,b,e⟩
  comp_id {X Y} m := ext _ _ fun k l ↦ by
    obtain ⟨_,a⟩ := m.low k
    obtain ⟨_,b⟩ := m.high l
    have e := (app_app a b (Allows.id Y le_rfl) (Allows.id Y le_rfl)).symm
    rw [app_id_self, Category.comp_id] at e
    exact ⟨_,_,_,_,a,b,e⟩
  assoc m n p := ext _ _ fun k l ↦ by
    obtain ⟨i,a⟩ := m.low k
    obtain ⟨j,c⟩ := n.low i
    obtain ⟨_,e⟩ := p.low j
    obtain ⟨i',f⟩ := p.high l
    obtain ⟨j',d⟩ := n.high i'
    obtain ⟨_,b⟩ := m.high j'
    have h := Category.assoc (m.app a b) (n.app c d) (p.app e f)
    simp only [app_app] at h
    exact ⟨_,_,_,_,_,_,h⟩

theorem ext_fits {p q : X ⟶ Y} {f} (hp : p.Fits f) (hq : q.Fits f)
    (h : ∀ k l, p.app (hp k) (hp l) = q.app (hq k) (hq l)) : p = q := by
  refine ext _ _ fun k l ↦ ?_
  obtain ⟨j,hj⟩ := f.edge_high l
  refine ⟨_,_,hp k,hp.allows hj,hq k,hq.allows hj,?_⟩
  simpa using (h k j) =≫ Y.tr le_rfl hj

open Preadditive Limits

def zeroRep (X Y : Band C) : Rep X Y where
  Allows _ _ := True
  mono _ _ _ := trivial
  exists_toll := ⟨1,fun _ ↦ trivial⟩
  app _ _ := 0
  tr_app _ _ _ _ := comp_zero
  app_tr _ _ _ _ := zero_comp

def negRep : Rep X Y where
  Allows := m.Allows
  mono := Allows.mono
  exists_toll := m.fits
  app a b := -m.app a b
  tr_app _ _ _ _ := by simp
  app_tr _ _ _ _ := by simp

variable (s : X ⟶ Y)

def addRep : Rep X Y where
  Allows k l := m.Allows k l ∧ s.Allows k l
  mono h a b := ⟨h.1.mono a b,h.2.mono a b⟩
  exists_toll := let ⟨_,a,b⟩ := m.both s; ⟨_,fun k ↦ ⟨a k,b k⟩⟩
  app a b := m.app a.1 b.1 + s.app a.2 b.2
  tr_app _ _ _ _ := by simp [comp_add]
  app_tr _ _ _ _ := by simp [add_comp]

instance : Zero (X ⟶ Y) := ⟨(zeroRep X Y).hom⟩
instance : Neg (X ⟶ Y) := ⟨fun m ↦ m.negRep.hom⟩
instance : Add (X ⟶ Y) := ⟨fun m s ↦ (m.addRep s).hom⟩

@[simp] theorem Allows.zero (X Y : Band C) (k l) : (0 : X ⟶ Y).Allows k l :=
  (zeroRep X Y).allows trivial

@[simp] theorem Fits.zero (X Y : Band C) (f) : (0 : X ⟶ Y).Fits f :=
  fun _ ↦ Allows.zero ..

@[simp] theorem app_zero (X Y : Band C) (k l k' l') :
    (0 : X ⟶ Y).app (Allows.zero _ _ k k') (Allows.zero _ _ l l') = 0 :=
  (zeroRep X Y).hom_app trivial trivial

variable {m s}

theorem Allows.neg (a : m.Allows k i) : (-m).Allows k i := m.negRep.allows a

theorem Allows.add (a : m.Allows k i) (b : s.Allows k i) : (m+s).Allows k i :=
  (m.addRep s).allows ⟨a,b⟩

theorem Fits.neg {f} (hm : m.Fits f) : (-m).Fits f := fun k ↦ (hm k).neg

theorem Fits.add {f} (hm : m.Fits f) (hs : s.Fits f) : (m+s).Fits f := fun k ↦ (hm k).add (hs k)

@[reassoc] theorem app_neg (a : m.Allows k i) (b : m.Allows l j) :
    (-m).app a.neg b.neg = -m.app a b := m.negRep.hom_app a b

@[reassoc] theorem app_add (a : m.Allows k i) (b : m.Allows l j)
    (c : s.Allows k i) (d : s.Allows l j) :
    (m + s).app (a.add c) (b.add d) = m.app a b + s.app c d :=
  (m.addRep s).hom_app ⟨a,c⟩ ⟨b,d⟩

instance : AddCommGroup (X ⟶ Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add m := by
    obtain ⟨_,a⟩ := m.fits
    refine ext_fits ((Fits.zero _ _ _).add a) a fun k l ↦ ?_
    rw [app_add (Allows.zero ..) (Allows.zero ..) (a k) (a l), app_zero, zero_add]
  add_zero m := by
    obtain ⟨_,a⟩ := m.fits
    refine ext_fits (a.add (Fits.zero _ _ _)) a fun k l ↦ ?_
    rw [app_add (a k) (a l) (Allows.zero ..) (Allows.zero ..), app_zero, add_zero]
  neg_add_cancel m := by
    obtain ⟨_,a⟩ := m.fits
    refine ext_fits (a.neg.add a) (Fits.zero _ _ _) fun k l ↦ ?_
    rw [app_add (a.neg k) (a.neg l) (a k) (a l), app_neg (a k) (a l), app_zero, neg_add_cancel]
  add_comm m s := by
    obtain ⟨_,a,b⟩ := m.both s
    refine ext_fits (a.add b) (b.add a) fun k l ↦ ?_
    rw [app_add (a k) (a l) (b k) (b l), app_add (b k) (b l) (a k) (a l), add_comm]
  add_assoc m s t := by
    obtain ⟨_,a,b,c⟩ : ∃ f, m.Fits f ∧ s.Fits f ∧ t.Fits f :=
      let ⟨_,a,b⟩ := m.both s
      let ⟨_,c⟩ := t.fits
      ⟨_,a.mono le_sup_left,b.mono le_sup_left,c.mono le_sup_right⟩
    refine ext_fits ((a.add b).add c) (a.add (b.add c)) fun k l ↦ ?_
    rw [app_add (a.add b k) (a.add b l) (c k) (c l),
        app_add (a k) (a l) (b.add c k) (b.add c l),
        app_add (a k) (a l) (b k) (b l), app_add (b k) (b l) (c k) (c l), add_assoc]

instance : Preadditive (Band C) where
  add_comp _ _ _ m s n := ext _ _ fun k l ↦ by
    obtain ⟨f,u,v⟩ := m.both s
    obtain ⟨_,e⟩ := n.low (f.edge k)
    obtain ⟨i,g⟩ := n.high l
    obtain ⟨_,h⟩ := f.edge_high i
    have a := u k
    have b := u.allows h
    have c := v k
    have d := v.allows h
    have eq := app_add_assoc a b c d (n.app e g)
    rw [add_comp, app_app, app_app, app_app,
        ← app_add (a.comp e) (b.comp g) (c.comp e) (d.comp g)] at eq
    exact ⟨_,_,_,_,_,_,eq⟩
  comp_add _ _ _ m n s := ext _ _ fun k l ↦ by
    obtain ⟨f,u,v⟩ := n.both s
    obtain ⟨i,e⟩ := m.low k
    obtain ⟨j,h⟩ := f.edge_high l
    obtain ⟨_,g⟩ := m.high j
    have a := u i
    have b := u.allows h
    have c := v i
    have d := v.allows h
    have eq := m.app e g ≫= app_add a b c d
    rw [comp_add, app_app, app_app, app_app,
        ← app_add (e.comp a) (g.comp b) (e.comp c) (g.comp d)] at eq
    exact ⟨_,_,_,_,_,_,eq⟩

@[reassoc] theorem congr_app (h : m = s) (a : m.Allows k i) (b : m.Allows l j) :
    m.app a b = s.app (h ▸ a) (h ▸ b) := by subst s; rfl

theorem Allows.sub (a : m.Allows k i) (b : s.Allows k i) : (m-s).Allows k i :=
  sub_eq_add_neg m s ▸ a.add b.neg

theorem Fits.sub {f} (hm : m.Fits f) (hs : s.Fits f) : (m-s).Fits f :=
  fun k ↦ (hm k).sub (hs k)

@[reassoc] theorem app_sub (a : m.Allows k i) (b : m.Allows l j)
    (c : s.Allows k i) (d : s.Allows l j) :
    (m-s).app (a.sub c) (b.sub d) = m.app a b - s.app c d := by
  rw [congr_app (sub_eq_add_neg m s), app_add a b c.neg d.neg, app_neg c d, sub_eq_add_neg]

variable {ι : Type*} (p : ι → (X ⟶ Y))

/-- Sums indexed by finite types (or over a finset, with hypotheses
on all indices). For a subset one can use its subtype as `ι`. -/
theorem Allows.sum (t : Finset ι) (a : ∀ r, (p r).Allows k i) :
    (∑ r ∈ t, p r).Allows k i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert r t h ih => rw [Finset.sum_insert h]; exact (a _).add ih

theorem Fits.sum {f} (t : Finset ι) (a : ∀ r, (p r).Fits f) :
    (∑ r ∈ t, p r).Fits f := fun _ ↦ Allows.sum p t (fun _ ↦ a _ _)

@[reassoc] theorem app_sum (t : Finset ι) (a : ∀ r, (p r).Allows k i) (b : ∀ r, (p r).Allows l j) :
    (∑ r ∈ t, p r).app (Allows.sum p t a) (Allows.sum p t b) =
      ∑ r ∈ t, (p r).app (a r) (b r) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [congr_app (Finset.sum_empty ..), app_zero, Finset.sum_empty]
  | insert r t h ih =>
    rw [congr_app (Finset.sum_insert h), app_add (a r) (b r) (Allows.sum p t a) (Allows.sum p t b),
      ih, Finset.sum_insert h]

theorem app_eq (a : m.Allows k i) (b : m.Allows j l)
    (c : s.Allows k i) (d : s.Allows j l) :
    m.app a b = s.app c d ↔ (m-s).Allows k l := by
  rw [← sub_eq_zero, ← app_sub a b c d, app_eq_zero]

theorem Fits.inf {f g} (hf : m.Fits f) (hg : m.Fits g) : m.Fits (f ⊓ g) := by
  intro k; rw [Toll.inf_edge]; exact (hf k).max (hg k)

theorem fits_one_iff : m.Fits 1 ↔ ∀ k, m.Allows k k := by simp [Fits]

theorem Fits.le (h : m.Fits 1) (hi : i ≤ k) : m.Allows k i :=
  (fits_one_iff.mp h k).mono le_rfl hi

theorem Fits.refl (h : m.Fits 1) (k) : m.Allows k k := h.le le_rfl

end Hom

namespace Rep

/-- Constructor using a fixed toll. -/
def ofToll (f : Toll)
    (a : ∀ {k i l j : ℝ}, i ≤ f.edge k → j ≤ f.edge l → (X.B k l ⟶ Y.B i j))
    (h₁ : ∀ {k l k' l' i j} (ak : k' ≤ k) (al : l' ≤ l) (hi : i ≤ f.edge k') (hj : j ≤ f.edge l'),
      X.tr ak al ≫ a hi hj = a (hi.trans (f.edge_mono ak)) (hj.trans (f.edge_mono al)))
    (h₂ : ∀ {k l i j i' j'} (hi : i ≤ f.edge k) (hj : j ≤ f.edge l) (ai : i' ≤ i) (aj : j' ≤ j),
      a hi hj ≫ Y.tr ai aj = a (ai.trans hi) (aj.trans hj)) :
    Rep X Y where
  Allows k i := i ≤ f.edge k
  mono h a b := b.trans (h.trans (f.edge_mono a))
  exists_toll := ⟨f,fun _ ↦ le_rfl⟩
  app := a
  tr_app := h₁
  app_tr := h₂

/-- Constructor using endpoint-preserving maps. -/
def strict
    (a : ∀ k l, X.B k l ⟶ Y.B k l)
    (h : ∀ {k l i j} (ai : i ≤ k) (aj : j ≤ l),
      X.tr ai aj ≫ a _ _ = a _ _ ≫ Y.tr ai aj) :
    Rep X Y where
  Allows k i := i ≤ k
  mono h a b := b.trans (h.trans a)
  exists_toll := ⟨1,by simp⟩
  app hk hl := a _ _ ≫ Y.tr hk hl
  tr_app _ _ _ _ := by rw [← Category.assoc, h]; simp
  app_tr _ _ _ _ := by simp

theorem strict_fits (a : ∀ k l, X.B k l ⟶ Y.B k l) (h) :
    (strict a h).hom.Fits 1 :=
  Hom.fits_one_iff.mpr fun k ↦ (strict a h).allows (le_refl k)

@[reassoc] theorem strict_app (a : ∀ k l, X.B k l ⟶ Y.B k l) (h) (k l) :
    (strict a h).hom.app ((strict_fits a h).refl k) ((strict_fits a h).refl l) = a k l :=
  ((strict a h).hom_app (le_refl k) (le_refl l)).trans (by simp [strict])

end Rep
end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
