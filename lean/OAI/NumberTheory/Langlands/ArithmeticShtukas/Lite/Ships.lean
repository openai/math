module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Buzz
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display

/-! # Lite: transport of single objects and capped charges -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open CategoryTheory
open DG

variable {K : ℝ}

section

variable {A B C : DGCat.{0}} {f : A ⟶ B} {g : B ⟶ C} {X : A.Obj} {Y : B.Obj} {Z : C.Obj}

/-- Ships one object to another, up to isomorphism. -/
def Ships (f : A ⟶ B) (X : A.Obj) (Y : B.Obj) : Prop := Nonempty (f.obj X ≅ Y)

lemma Ships.refl (X : A.Obj) : Ships (𝟙 A) X X := ⟨DMap.objId A X⟩

lemma Ships.trans (h : Ships f X Y) (k : Ships g Y Z) : Ships (f ≫ g) X Z :=
  ⟨DMap.objComp .. ≪≫ g.h.mapIso h.some ≪≫ k.some⟩

lemma Ships.inv [IsIso f] (h : Ships f X Y) : Ships (inv f) Y X :=
  ⟨(CategoryTheory.inv f).h.mapIso h.some.symm ≪≫ (f.hUnit.app X).symm⟩

variable [Stable A] [Stable B] [Stable C]
    {P : Price A.triCat} {Q : Price B.triCat}
    {x : A.triCat → ℂ} {y : B.triCat → ℂ} {z : C.triCat → ℂ}

lemma map_fee (h : IsCharge y) : IsCharge (C := A.triCat) (y ∘ f.obj) :=
  fun _ _ _ e => h (e.map f.exact)

omit [Stable A] [Stable B] in
lemma comp_fee (h : IsCharge z) :
    z ∘ (f ≫ g).obj = (z ∘ g.obj) ∘ f.obj :=
  funext fun X => h.iso (DMap.objComp f g X)

lemma inv_fee [IsIso f] (h : IsCharge y) (r : y ∘ f.obj = x) :
    x ∘ (inv f).obj = y := by
  subst x
  exact funext fun Y => h.iso (f.hCounit.app Y)

lemma show_cap (s : f.Shows P Q 1) (c : Q.Capped y K) (r : y ∘ f.obj = x) : P.Capped x K := by
  subst x
  refine ⟨map_fee c.charge, c.nn, fun X => ?_⟩
  rw [← (DMap.shows_one.mp s).mass]
  exact c.bound _

lemma Ships.measure (h : Ships f X Y) (s : f.Shows P Q 1) (c : IsCharge y)
    (r : y ∘ f.obj = x) :
    SSP.measure Q y Y = SSP.measure P x X :=
  measure_display (DMap.shows_one.mp s) c (congrFun r) h.some

lemma silent (h : Ships f X Y) (s : f.Shows P Q 1) (c : IsCharge y)
    (r : y ∘ f.obj = 0) :
    (SSP.measure Q y Y).2 = 0 := by rw [h.measure s c r]; exact measure_zero _

lemma silent_square {D : DGCat.{0}} [Stable D] (i : C ⟶ A) (j : D ⟶ B) [IsIso i]
    (d : C ⟶ D) (q : i ≫ f = d ≫ j)
    (c : IsCharge y) {w : D.triCat → ℂ} (r : y ∘ j.obj = w) (a : w ∘ d.obj = 0) :
    y ∘ f.obj = 0 := by
  have : (y ∘ f.obj) ∘ i.obj = 0 := by rw [← comp_fee c, q, comp_fee c, r, a]
  exact (inv_fee (map_fee c) this).symm

end

open LatticeModifications Lab Catalog Filter Topology

variable {ι : Type} {L : Lab ι} {z : ι → ℂ} {d : ℕ}

lemma shows {a b : Venue L} {f : a.C ⟶ b.C}
    (s : a.Passport b (.id ι) 1 f) (ha : a.P.Bench d) (hb : b.P.Bench d)
    (hz : z ∈ L.tube) : f.Shows (a.P.price z) (b.P.price z) 1 :=
  s.shows ha hb hz (.self hz)

/-! ### Sample transport -/

variable {I : Type} {U : UFrame I} {a : Venue L} {b : I → Venue L}

/-- An Era wage at the root calculated from wages on a family of rows. -/
def stipend (f : a.C ⟶ (family U b).book.C) (y : ∀ i, (b i).C.triCat → ℂ) :
    a.C.triCat → ℂ :=
  (family U b).bup.functional y ∘ f.obj

variable [Price.InitialAPI] [BUP.Law] [BookLaw]
    {x : a.C.triCat → ℂ} {y : ∀ i, (b i).C.triCat → ℂ} {f : a.C ⟶ (family U b).book.C}

theorem stipend_pass (hz : z ∈ L.tube) (ha : a.P.Bench d)
    (hb : (family U b).Stock d)
    (p : a.Passport (family U b).book (.id ι) 1 f)
    (c : ∀ᶠ i in U.f, ((b i).P.price z).Capped (y i) K)
    (r : stipend f y = x) :
    (a.P.price z).Capped x K ∧
    ∀ {X : a.C.triCat} {Y : ∀ i, (b i).C.triCat},
      Hears (K := (family U b).bup) (S := a.C.triCat) f.h X Y →
      Tendsto (fun i => SSP.measure ((b i).P.price z) (y i) (Y i)) U.f
        (𝓝 (SSP.measure (a.P.price z) x X)) := by
  have := hb.ci
  have m := hb.inPrint.family_matches hz
  have s : f.Shows (a.P.price z) ((family U b).bup.nowPrice (fun i => (b i).P.price z)) 1 := by
    rw [← hb.inPrint.family_price hz]
    exact shows p ha hb.inPrint.bench hz
  change (family U b).bup.functional y ∘ f.obj = x at r
  exact ⟨show_cap s (functional_cap m c) r, fun h =>
    h.measure m (DMap.shows_one.mp s) c (congrFun r)⟩
