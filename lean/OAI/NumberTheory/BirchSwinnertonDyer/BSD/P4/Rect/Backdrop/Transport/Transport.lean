module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Clout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Stem.ProtoPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal

/-!
# Strong price transfers

If an object has two identifications, we can price their change by
crossing along any arrow that is a priced split epi in both models
(`carry`). The arrow upstairs and the identifications don't need to
be priced themselves. We also prepare graded (prototype) instances
of priced split epis.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Transport
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {ι : Type} {u : ι → ℝ}
variable {X X' W W' V V' : ι → QA C}

variable (u) in
abbrev Price (f : ∀ i, X i ⟶ X' i) := (hard C).GoodMap u f

variable (u) in
structure Paid (e : ∀ i, X i ≅ X' i) : Prop where
  hom : Price u (fun i ↦ (e i).hom)
  inv : Price u (fun i ↦ (e i).inv)

variable (u) in
structure Funded (f : ∀ i, X i ⟶ X' i) : Prop where
  price : Price u f
  split : ∃ g : ∀ i, X' i ⟶ X i, Price u g ∧ ∀ i, g i ≫ f i = 𝟙 _

/-- Arrow in models. -/
def via {x y w z : QA C} (a : x ≅ w) (f : x ⟶ y) (b : y ≅ z) : w ⟶ z :=
  a.inv ≫ f ≫ b.hom

lemma via_eq {x y w z : QA C} {a : x ≅ w} {f : x ⟶ y} {b : y ≅ z} {g : w ⟶ z}
    (e : f ≫ b.hom = a.hom ≫ g) : via a f b = g := by
  rw [via,e,Iso.inv_hom_id_assoc]

lemma via_cancel {x y w z : QA C} (a : x ≅ w) (b : y ≅ z) {f : x ⟶ y} {g : y ⟶ x}
    (e : f ≫ g = 𝟙 _) : via a f b ≫ via b g a = 𝟙 _ := by
  rw [via,via,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc f,e,Category.id_comp,Iso.inv_hom_id]

lemma via_lower {x y w z : QA C} (a : x ≅ w) (b : y ≅ z) (f : x ⟶ y) :
    a.hom ≫ via a f b ≫ b.inv = f := by simp [via]

namespace Funded

variable {f : ∀ i, X i ⟶ X' i}

lemma congr (h : Funded u f) {g} (e : ∀ i, f i = g i) : Funded u g :=
  funext e ▸ h

lemma comp (h : Funded u f) {g : ∀ i, X' i ⟶ V i} (k : Funded u g) :
    Funded u (fun i ↦ f i ≫ g i) := by
  obtain ⟨s,ps,hs⟩ := h.split
  obtain ⟨t,pt,ht⟩ := k.split
  refine ⟨h.price.comp k.price,_,pt.comp ps,fun i ↦ ?_⟩
  rw [Category.assoc,← Category.assoc (s i),hs,Category.id_comp,ht]

lemma test (h : Funded u f) {g : ∀ i, X' i ⟶ V i}
    (p : Price u (fun i ↦ f i ≫ g i)) : Price u g := by
  obtain ⟨s,ps,hs⟩ := h.split
  exact (ps.comp p).congr (fun i ↦ by rw [← Category.assoc,hs,Category.id_comp])

lemma reverse (h : Funded u f) {g : ∀ i, X' i ⟶ X i} (e : ∀ i, f i ≫ g i = 𝟙 _) :
    Funded u g := by
  obtain ⟨s,p,k⟩ := h.split
  refine ⟨p.congr (fun i ↦ ?_),f,h.price,e⟩
  rw [← Category.id_comp (g i), ← k i,Category.assoc,e,Category.comp_id]

end Funded

variable {a : ∀ i, X i ≅ W i} {a' : ∀ i, X' i ≅ W' i}
variable {b : ∀ i, X i ≅ V i} {b' : ∀ i, X' i ≅ V' i}

lemma Paid.locally (h : Locally (fun r ↦ Paid (u ∘ r) (fun i ↦ a (r i)))) : Paid u a :=
  ⟨.locally (h.mono (fun _ k ↦ k.hom)), .locally (h.mono (fun _ k ↦ k.inv))⟩

lemma Paid.to_fund (p : Paid u a) : Funded u (fun i ↦ (a i).hom) :=
  ⟨p.hom,_,p.inv,fun _ ↦ Iso.inv_hom_id _⟩

lemma Paid.symm (p : Paid u a) : Paid u (fun i ↦ (a i).symm) :=
  ⟨p.inv,p.hom⟩

variable {f : ∀ i, X i ⟶ X' i}

lemma lower (p : Paid u a) (p' : Paid u a') (h : Price u (fun i ↦ via (a i) (f i) (a' i))) :
    Price u f :=
  (p.hom.comp (h.comp p'.inv)).congr (fun _ ↦ via_lower ..)

lemma lower_funded (p : Paid u a) (p' : Paid u a')
    (h : Funded u (fun i ↦ via (a i) (f i) (a' i))) :
    Funded u f :=
  (p.to_fund.comp (h.comp p'.symm.to_fund)).congr (fun _ ↦ via_lower ..)

variable (u a b) in
/-- Price on a change of model. -/
abbrev Change :=
  Paid u (fun i ↦ (a i).symm ≪≫ b i)

lemma Paid.change (p : Paid u a) (q : Paid u b) : Change u a b :=
  ⟨p.inv.comp q.hom,q.inv.comp p.hom⟩

lemma Paid.of_change (p : Paid u a) (h : Change u a b) : Paid u b :=
  ⟨(p.hom.comp h.hom).congr (fun _ ↦ Iso.hom_inv_id_assoc ..),
   (h.inv.comp p.inv).congr (fun i ↦ by simp)⟩

/-- Transfer price on changes of model across an arrow. -/
lemma carry (h : Change u a b)
    (p : Funded u (fun i ↦ via (a i) (f i) (a' i)))
    (q : Funded u (fun i ↦ via (b i) (f i) (b' i))) :
    Change u a' b' :=
  ⟨p.test ((h.hom.comp q.price).congr (fun i ↦ by simp [via])),
    q.test ((h.inv.comp p.price).congr (fun i ↦ by simp [via]))⟩

/-! ## Graded instances -/

variable (u) in
/-- Priced sections with support. -/
abbrev Sections (s : ι → Set ℝ) (h : ∀ i, X i ⟶ X' i) :=
  ∃ v : ∀ i, X' i ⟶ X i, Crisp u v ∧
    (∀ i, (v i).over (C.inBlockQ (s i))) ∧ ∀ i, v i ≫ h i = 𝟙 _

private lemma supply {s : ι → Set ℝ} (h : ∀ i, X i ⟶ X' i) (p : Prop)
    (sec : p → Sections u s h) :
    ∃ v : ∀ i, X' i ⟶ X i, p → Crisp u v ∧
      (∀ i, (v i).over (C.inBlockQ (s i))) ∧ ∀ i, v i ≫ h i = 𝟙 _ := by
  by_cases hp : p
  · exact (sec hp).imp fun _ k _ ↦ k
  exact ⟨fun _ ↦ 0, fun k ↦ False.elim (hp k)⟩

open Stem

variable {S T : ι → Stem C} {Y : Primary} {P : ι → Pool C} {s : ι → Set ℝ}

lemma price_link (P : ι → Pool C) (r : Rate u S Y) (t : Rate u T Y)
    (g : ∀ i, (S i).Links (T i))
    (p : ∀ j, 0 < j → j ≤ Y.height → Crisp u (fun i ↦ g i j)) :
    Price u (fun i ↦ (S i).link (T i) (P i) Y (g i)) :=
  Crisp.hard (r.link P t g p)

lemma fund_link (r : Rate u S Y) (t : Rate u T Y)
    (z : ∀ i, FreshZone (P i) (s i))
    (hs : ∀ i, (S i).Alive (s i)) (ht : ∀ i, (T i).Alive (s i))
    (g : ∀ i, (S i).Links (T i))
    (p : ∀ j, 0 < j → j ≤ Y.height → Crisp u (fun i ↦ g i j))
    (sec : ∀ j, 0 < j → j ≤ Y.height → Sections u s (fun i ↦ g i j)) :
    Funded u (fun i ↦ (S i).link (T i) (P i) Y (g i)) := by
  choose v b using (fun j ↦ supply _ (0 < j ∧ j ≤ Y.height) (fun h ↦ sec j h.1 h.2))
  refine ⟨price_link P r t g p,_,
    (price_link P t r (fun i j ↦ v j i) (fun j l h ↦ (b j ⟨l,h⟩).1)),fun i ↦ ?_⟩
  rw [(z i).link_link (ht i) (hs i) _ _ _ (fun j l h ↦ (b j ⟨l,h⟩).2.1 i),
    ← (z i).link_id (ht i)]
  apply link_congr
  exact fun j l h ↦ (b j ⟨l,h⟩).2.2 i

lemma fund_shot (r : Rate u S Y)
    (z : ∀ i, FreshZone (P i) (s i)) (hs : ∀ i, (S i).Alive (s i))
    (H : ∀ i, Knot ((S i).q Y.height) ((P i).D Y).rational (X i))
    (t : ∀ i, (H i).Tight) (k : Knot.Tame (cold C) (.basic u) H)
    (p : ∀ j, 0 < j → ∀ l : j ≤ Y.height, Crisp u (fun i ↦ (S i).res l))
    (sec : ∀ j, 0 < j → ∀ l : j ≤ Y.height, Sections u s (fun i ↦ (S i).res l)) :
    Funded u (fun i ↦ (S i).shot (P i) Y (H i)) := by
  choose v b using (fun j (l : j ≤ Y.height) ↦ supply _ (0 < j) (fun h ↦ sec j h l))
  let w : ∀ i, (S i).Hooks Y.height := fun i {_} l ↦ v _ l i
  refine ⟨Crisp.hard (r.shot le_rfl k p),_,Crisp.hard
    (r.rack le_rfl k w (fun j h l ↦ (b j l h).1)),fun i ↦ ?_⟩
  exact (z i).rack_shot (hs i) (t i) le_rfl (w i)
    (fun h l ↦ (b _ l h).2.1 i)
    (fun h l ↦ (b _ l h).2.2 i)

/-! ## Pool allocation -/

lemma supply_free (C : Context) (m : ∀ i, (s i).Countable) :
    ∃ R : ι → Pool C, ∀ i, Free (R i) (s i) := by
  choose R h using (fun i ↦ Pool.exists_disjoint C (m i))
  exact ⟨R, fun i ↦ (h i).mono_left (R i).active_subset_supp⟩

lemma supply_extra (z : ∀ i, FreshZone (P i) (s i)) (m : ∀ i, (s i).Finite) :
    ∃ R : ι → Pool C, (∀ i, Free (R i) (s i)) ∧
      ∀ i, FreshZone (P i) (s i ∪ (R i).active) := by
  obtain ⟨R,q⟩ := supply_free C (fun i ↦ (m i).countable.union (P i).countable_active)
  refine ⟨R, fun i ↦ (q i).mono_right Set.subset_union_left,
    fun i ↦ ⟨Set.union_subset (z i).axes (R i).active_subset,
      Set.disjoint_union_right.mpr ⟨(z i).free,(q i).symm.mono_left Set.subset_union_right⟩⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Transport
