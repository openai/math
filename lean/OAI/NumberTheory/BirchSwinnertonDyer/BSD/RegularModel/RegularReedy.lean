module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Data.Finset.Interval
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Range
import Mathlib.Basic.Finite.Prod

/-!
# A homogeneous pro-object

For a category with finite limits, zero maps and a coverage (identities cover,
covers compose, covers satisfy Ore, right factors of covers cover), we build an
inverse system with:
* cofinite directed poset of indices;
* transition maps covers;
* every object covered from some stage;
* for any cover into any stage, the transition from some later stage factors
  through the cover;
* any morphism between stages extends to an endomorphism of the diagram (allowing
  reindexing).

Construction: recursively along a poset of finite subsets. At every node the
map to the matching object can be taken to be any cover; we use this freedom to
schedule covering and lifting tasks.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.RegularModel

universe u v w

variable (C : Type u) [Category.{v} C]

structure Coverage where
  good {X Y : C} : (X ⟶ Y) → Prop
  id (X) : good (𝟙 X)
  comp {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : good f → good g → good (f ≫ g)
  factor {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) : good (f ≫ g) → good g
  ore {X Y Z} (f : X ⟶ Z) (g : Y ⟶ Z) : good g →
    ∃ (W : C) (p : W ⟶ X) (q : W ⟶ Y), good p ∧ p ≫ f = q ≫ g

structure Tower (I : Type w) [PartialOrder I] where
  obj : I → C
  tr {i j} : i ≤ j → (obj j ⟶ obj i)
  tr_refl (i) : tr (le_refl i) = 𝟙 _
  tr_comp {i j k} (h : i ≤ j) (h' : j ≤ k) : tr h' ≫ tr h = tr (h.trans h')

attribute [simp] Tower.tr_refl

variable {C} {I : Type w} [PartialOrder I]

-- An endomorphism. The indexing function is monotone (needn't be cofinal).
structure Tower.Endo (D : Tower C I) where
  reindex : I → I
  map (i) : D.obj (reindex i) ⟶ D.obj i
  mono : Monotone reindex
  comm {i j} (h : i ≤ j) :
    map j ≫ D.tr h = D.tr (mono h) ≫ map i

structure Tower.Rich (D : Tower C I) (G : Coverage C) : Prop where
  good {i j} (h : i ≤ j) : G.good (D.tr h)
  cover (X : C) : ∃ (i : I) (f : D.obj i ⟶ X), G.good f
  lift {i X} (f : X ⟶ D.obj i) (hf : G.good f) :
    ∃ (j : I) (h : i ≤ j) (g : D.obj j ⟶ X), g ≫ f = D.tr h
  extend {i j} (f : D.obj j ⟶ D.obj i) :
    ∃ e : D.Endo,
      (⟨e.reindex i, e.map i⟩ : Σ a, D.obj a ⟶ D.obj i) = ⟨j,f⟩

namespace Reedy

variable (G : Coverage C)

/-- Property achieved by recursion. -/
structure Presents (D : Tower C I) : Prop where
  cover (X : C) : ∃ (i : I) (f : D.obj i ⟶ X), G.good f
  lift {i X} (f : X ⟶ D.obj i) (hf : G.good f) :
    ∃ (j : I) (h : i ≤ j) (g : D.obj j ⟶ X), g ≫ f = D.tr h
  reedy {i : I} {X : C} (f : ∀ j : Set.Iio i, X ⟶ D.obj j)
    (cone : ∀ j k : Set.Iio i, ∀ h : j < k, f k ≫ D.tr (show j.val ≤ k.val from h.le) = f j) :
    ∃ (W : C) (p : W ⟶ X) (q : W ⟶ D.obj i), G.good p ∧
      ∀ j : Set.Iio i, q ≫ D.tr (show j.val ≤ i from le_of_lt j.property) = p ≫ f j

variable {G} {D : Tower C I}

-- Every transition is good. Start with the identity cone at i, extend to
-- larger and larger lower sets within ↓ j, one node at a time by reedy.
private theorem tr_good [LocallyFiniteOrderBot I] [HasZeroMorphisms C]
    (D' : Presents G D) {i j} (h : i ≤ j) : G.good (D.tr h) := by
  classical
  let cones : Set (Set I) := {s | s ⊆ Set.Iic j ∧ i ∈ s ∧ IsLowerSet s ∧
    ∃ (X : C) (p : ∀ k, X ⟶ D.obj k), G.good (p i) ∧
      ∀ a b, b ∈ s → ∀ hab : a ≤ b, p b ≫ D.tr hab = p a}
  have start : cones.Nonempty := by
    refine ⟨Set.Iic i, fun _ h' => le_trans h' h, le_rfl, fun _ _ => le_trans,
      D.obj i, fun k => if hk : k ≤ i then D.tr hk else 0, ?_, ?_⟩
    · dsimp only; rw [_root_.dite_eq_left le_rfl, D.tr_refl]; exact G.id _
    · intro a b hb hab
      dsimp only; rw [_root_.dite_eq_left (show b ≤ i from hb), _root_.dite_eq_left (hab.trans hb), D.tr_comp]
  have fin : cones.Finite := (Set.finite_Iic j).powerset.subset (fun _ h => h.1)
  obtain ⟨s,⟨hs,hi,low,X,p,hp,cone⟩,max⟩ := fin.exists_maximal start
  by_cases hj : j ∈ s
  · exact G.factor (p j) _ (by rw [cone i j hj]; exact hp)
  exfalso
  obtain ⟨k,⟨hkj,hk⟩,min⟩ :=
    (show (Set.Iic j \ s).Finite from (Set.finite_Iic j).sdiff).exists_minimal ⟨j, le_rfl, hj⟩
  have pred {a} (ha : a < k) : a ∈ s := by
    by_contra hx
    exact ha.not_ge (min ⟨ha.le.trans hkj,hx⟩ ha.le)
  obtain ⟨W,f,q,hf,fac⟩ := D'.reedy (fun a : Set.Iio k => p a)
    (fun a b hab => cone a b (pred b.property) hab.le)
  let p' : ∀ a, W ⟶ D.obj a := Function.update (fun a => f ≫ p a) k q
  have pk : p' k = q := Function.update_self ..
  have ps {a} (ha : a ∈ s) : p' a = f ≫ p a :=
    Function.update_of_ne (show a ≠ k by rintro rfl; contradiction) ..
  have ext : insert k s ∈ cones := by
    refine ⟨Set.insert_subset hkj hs, .inr hi, ?_, W, p', by rw [ps hi]; exact G.comp hf hp, ?_⟩
    · rintro b a hab (rfl|hb)
      · exact hab.eq_or_lt.imp_right (fun e => pred e)
      · exact .inr (low hab hb)
    · intro a b hb hab
      rcases hab.eq_or_lt with rfl|lt
      · simp
      rcases hb with e|hb
      · subst b
        rw [pk, ps (pred lt)]
        exact fac ⟨a,lt⟩
      · rw [ps hb, ps (low hab hb), Category.assoc, cone a b hb]
  exact hk ((show insert k s ⊆ s from max ext (Set.subset_insert k s)) (.inl rfl))

private theorem recursion [WellFoundedLT I] {A : I → Type*} [∀ i, Nonempty (A i)]
    (P : ∀ i, (∀ j : Set.Iio i, A j) → A i → Prop)
    (step : ∀ i (f : ∀ j : Set.Iio i, A j),
      (∀ j : Set.Iio i, P j (fun k => f ⟨k, lt_trans k.property j.property⟩) (f j)) →
      ∃ a, P i f a) :
    ∃ f : ∀ i, A i, ∀ i, P i (fun j => f j) (f i) := by
  classical
  let F (i : I) (f : ∀ j, j < i → A j) :=
    Classical.epsilon (P i (fun j => f j j.property))
  refine ⟨wellFounded_lt.fix F, fun i => ?_⟩
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    rw [wellFounded_lt.fix_eq F i]
    exact Classical.epsilon_spec (step i _ (fun j => ih j j.property))

-- Construct an endomorphism by recursion. To extend to a new node:
-- choose a common domain (later stage) for all predecessors and use
-- matching surjectivity plus lifting.
private theorem endo [WellFoundedLT I] [LocallyFiniteOrderBot I]
    (bd : ∀ s : Set I, s.Finite → BddAbove s)
    (D' : Presents G D) {i j} (f : D.obj j ⟶ D.obj i) :
    ∃ e : D.Endo,
      (⟨e.reindex i, e.map i⟩ : Σ a, D.obj a ⟶ D.obj i) = ⟨j,f⟩ := by
  let A (k) := Σ a, D.obj a ⟶ D.obj k
  have : ∀ k, Nonempty (A k) := fun k => ⟨⟨k,𝟙 _⟩⟩
  let P (k) (s : ∀ l : Set.Iio k, A l) (x : A k) : Prop :=
    (∀ h : k ≤ i, x = ⟨j, f ≫ D.tr h⟩) ∧
     ∀ l : Set.Iio k, ∃ h : (s l).1 ≤ x.1,
       x.2 ≫ D.tr (le_of_lt (show l.val < k from l.property)) = D.tr h ≫ (s l).2
  have sol : ∃ s : ∀ i, A i, ∀ k, P k (fun l => s l) (s k) := by
    refine recursion P ?_
    intro k s ih
    by_cases hk : k ≤ i
    · refine ⟨⟨j, f ≫ D.tr hk⟩, fun _ => rfl, fun l => ?_⟩
      rw [(ih l).1 ((le_of_lt l.property).trans hk)]
      exact ⟨le_rfl, by simp [D.tr_comp]⟩
    obtain ⟨a,ha⟩ := bd _ (Set.finite_range (fun l => (s l).1))
    have le (l : Set.Iio k) : (s l).1 ≤ a := ha ⟨l,rfl⟩
    have cone (l m : Set.Iio k) (h : l < m) :
        (D.tr (le m) ≫ (s m).2) ≫ D.tr (show l.val ≤ m.val from h.le) =
        D.tr (le l) ≫ (s l).2 := by
      obtain ⟨h',e⟩ := (ih m).2 ⟨l,h⟩
      rw [Category.assoc, e, ← Category.assoc, D.tr_comp]
    obtain ⟨W,p,q,hp,fac⟩ := D'.reedy _ cone
    obtain ⟨b,hb,t,ht⟩ := D'.lift p hp
    refine ⟨⟨b,t ≫ q⟩, fun h => (hk h).elim, fun l => ⟨(le l).trans hb, ?_⟩⟩
    dsimp only
    rw [Category.assoc, fac, ← Category.assoc, ht, ← Category.assoc, D.tr_comp]
  obtain ⟨s,hs⟩ := sol
  have hmono : Monotone (fun k => (s k).1) := by
    intro l k h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((hs k).2 ⟨l,lt⟩).choose
  refine ⟨⟨_, fun k => (s k).2, hmono, ?_⟩, ?_⟩
  · intro l k h
    rcases h.eq_or_lt with rfl|lt
    · simp
    exact ((hs k).2 ⟨l,lt⟩).choose_spec
  · change s i = _
    simpa using (hs i).1 le_rfl

-- Weak limit of an arbitrary finite graph (composition not needed).
private theorem graph [Finite I] [HasFiniteLimits C] (X : I → C)
    (d : ∀ ⦃i j : I⦄, i < j → (X j ⟶ X i)) :
    ∃ (B : C) (π : ∀ i, B ⟶ X i),
      (∀ i j (h : i < j), π j ≫ d h = π i) ∧
      ∀ (W : C) (f : ∀ i, W ⟶ X i), (∀ i j (h : i < j), f j ≫ d h = f i) →
        ∃ p : W ⟶ B, ∀ i, p ≫ π i = f i := by
  let Y := fun e : {e : I × I // e.1 < e.2} => X e.val.1
  let l : ∏ᶜ X ⟶ ∏ᶜ Y := Pi.lift (fun e => Pi.π X e.val.2 ≫ d e.property)
  let r : ∏ᶜ X ⟶ ∏ᶜ Y := Pi.lift (fun e => Pi.π X e.val.1)
  refine ⟨equalizer l r, fun i => equalizer.ι l r ≫ Pi.π X i, ?_, ?_⟩
  · intro i j h
    simpa only [l, r, Category.assoc, Pi.lift_comp_π] using
      equalizer.condition_assoc l r (Pi.π Y ⟨(i,j), h⟩)
  · intro W f cone
    have e : Pi.lift f ≫ l = Pi.lift f ≫ r := by
      apply Pi.hom_ext
      intro a
      simpa only [l, r, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc] using
        cone _ _ a.property
    exact ⟨equalizer.lift _ e, by simp only [equalizer.lift_ι_assoc, Pi.lift_comp_π, implies_true]⟩

variable (C) in
private structure Node (i : I) where
  X : C
  arrow (j : Set.Iio i) (Y : C) : X ⟶ Y

variable (G)

private structure Task (X : C) where
  dom : C
  map : dom ⟶ X
  good : G.good map

private abbrev Tag := C ⊕ (∀ X, Task G X)

private def Req {i : I} (Y : Set.Iio i → C) (X : C) (π : ∀ j, X ⟶ Y j) :
    Option (Set.Iio i × Tag G) → Prop
  | none => True
  | some (_, .inl Z) => ∃ f : X ⟶ Z, G.good f
  | some (j, .inr T) => ∃ f : X ⟶ (T (Y j)).dom, f ≫ (T (Y j)).map = π j

private theorem meet [HasZeroMorphisms C] [HasFiniteLimits C] {i : I}
    (Y : Set.Iio i → C) (B : C) (b : ∀ j, B ⟶ Y j) (r : Option (Set.Iio i × Tag G)) :
    ∃ (X : C) (p : X ⟶ B), G.good p ∧ Req G Y X (fun j => p ≫ b j) r := by
  rcases r with _ | ⟨j, Z|T⟩
  · exact ⟨B, 𝟙 B, G.id _, trivial⟩
  · refine ⟨B ⨯ Z, prod.fst, G.factor (prod.lift (𝟙 _) 0) _ ?_,
      prod.snd, G.factor (prod.lift 0 (𝟙 _)) _ ?_⟩
    · rw [prod.lift_fst]; exact G.id _
    · rw [prod.lift_snd]; exact G.id _
  · obtain ⟨X,p,q,hp,e⟩ := G.ore (b j) _ (T _).good
    exact ⟨X,p,hp,q,e.symm⟩

private structure Step {i : I} (r : Option (Set.Iio i × Tag G))
    (s : ∀ j : Set.Iio i, Node C (j : I)) (x : Node C i) : Prop where
  coh (j k : Set.Iio i) (h : j < k) :
    x.arrow k _ ≫ (s k).arrow ⟨j,h⟩ _ = x.arrow j (s j).X
  req : Req G (fun j => (s j).X) x.X (fun j => x.arrow j _) r
  fill {Z : C} (f : ∀ j, Z ⟶ (s j).X)
    (cone : ∀ j k (h : j < k), f k ≫ (s k).arrow ⟨j,h⟩ _ = f j) :
    ∃ (W : C) (p : W ⟶ Z) (q : W ⟶ x.X), G.good p ∧ ∀ j, q ≫ x.arrow j _ = p ≫ f j

variable [HasZeroMorphisms C] [HasFiniteLimits C]

private theorem step [LocallyFiniteOrderBot I] {i : I} (r)
    (s : ∀ j : Set.Iio i, Node C (j : I)) :
    ∃ x : Node C i, Step G r s x := by
  classical
  let Y := fun j => (s j).X
  obtain ⟨B,b,coh,lift⟩ := graph Y (fun {j k} h => (s k).arrow ⟨j,h⟩ _)
  obtain ⟨X,e,good,req⟩ := meet G Y B b r
  let x : Node C i := ⟨X, fun j => Function.update (fun _ => 0) (Y j) (e ≫ b j)⟩
  have arr (j) : x.arrow j (s j).X = e ≫ b j := by simp [x,Y]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro j k h
    rw [arr, arr, Category.assoc, coh j k h]
  · simp only [arr]
    exact req
  · intro Z f cone
    obtain ⟨g,fac⟩ := lift Z f cone
    obtain ⟨W,p,q,hp,h⟩ := G.ore g e good
    refine ⟨W,p,q,hp,fun j => ?_⟩
    rw [arr, ← Category.assoc, ← h, Category.assoc, fac]

private theorem build [Nonempty I] [LocallyFiniteOrderBot I] [WellFoundedLT I]
    (r : ∀ i : I, Option (Set.Iio i × Tag G))
    (schedule : ∀ i t, ∃ (j : I) (h : i < j), r j = some (⟨i,h⟩,t)) :
    ∃ D : Tower C I, Presents G D := by
  classical
  have : ∀ i : I, Nonempty (Node C i) := fun _ => ⟨⟨⊤_ C, fun _ _ => 0⟩⟩
  obtain ⟨x,hx⟩ := recursion (fun i => Step G (r i)) (fun i s _ => step G _ s)
  let tr {i j} (h : i ≤ j) : (x j).X ⟶ (x i).X :=
    if h' : i < j then (x j).arrow ⟨i,h'⟩ _
    else eqToHom (by rw [h.eq_or_lt.resolve_right h'])
  have lt {i j} (h : i < j) : tr h.le = (x j).arrow ⟨i,h⟩ _ := _root_.dite_eq_left h
  have refl (i) : tr (le_refl i) = 𝟙 _ := by simp [tr]
  let D : Tower C I := {
    obj i := (x i).X
    tr := fun h => tr h
    tr_refl := refl
    tr_comp := by
      intro i j k hij hjk
      rcases hij.eq_or_lt with rfl|h
      · rw [refl, Category.comp_id]
      rcases hjk.eq_or_lt with rfl|g
      · rw [refl, Category.id_comp]
      rw [lt g, lt h, lt (h.trans g)]
      exact (hx k).coh ⟨i,h.trans g⟩ ⟨j,g⟩ h
  }
  have lt {i j} (h : i < j) : D.tr h.le = (x j).arrow ⟨i,h⟩ _ := lt h
  refine ⟨D, ?_, ?_, ?_⟩
  · intro Y
    obtain ⟨j,h,e⟩ := schedule (Classical.ofNonempty) (.inl Y)
    have req := (hx j).req
    rw [e] at req
    exact ⟨j,req⟩
  · intro i Y f hf
    let t : Task G (D.obj i) := ⟨Y,f,hf⟩
    let T : ∀ X, Task G X := Function.update (fun X => ⟨X,𝟙 _, G.id _⟩) _ t
    have ht : T (D.obj i) = t := Function.update_self ..
    obtain ⟨j,h,e⟩ := schedule i (.inr T)
    refine ⟨j,h.le,?_⟩
    have req := (hx j).req
    rw [e] at req
    change ∃ g : D.obj j ⟶ (T (D.obj i)).dom, g ≫ (T (D.obj i)).map = _ at req
    rw [ht] at req
    rw [lt h]
    exact req
  · intro i Y f cone
    obtain ⟨W,p,q,hp,h⟩ := (hx i).fill f (by
      intro j k h
      have a := cone j k h
      rw [lt (show j.val < k.val from h)] at a
      exact a)
    refine ⟨W,p,q,hp,fun j => ?_⟩
    rw [lt (show j.val < i from j.property)]
    exact h j

private theorem schedule (A : Type*) :
    ∃ r : ∀ i : Finset (ℕ × A), Option (Set.Iio i × A),
      ∀ i t, ∃ (j : Finset (ℕ × A)) (h : i < j), r j = some (⟨i,h⟩,t) := by
  classical
  let P (j : Finset (ℕ × A)) := ∃ b ∈ j, ∀ a ∈ j, a.1 ≤ b.1
  refine ⟨fun j => if h : P j then
    some (⟨j.erase h.choose, Finset.erase_ssubset h.choose_spec.1⟩, h.choose.2) else none, ?_⟩
  intro i t
  let b := (i.sup Prod.fst + 1,t)
  have lt (a) (h : a ∈ i) : a.1 < b.1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) h)
  have nb : b ∉ i := fun h => (lt b h).false
  let j := insert b i
  have bj : b ∈ j := Finset.mem_insert_self ..
  have h : P j := by
    refine ⟨b,bj,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|hai
    · exact le_rfl
    exact (lt a hai).le
  have e : h.choose = b := by
    rcases Finset.mem_insert.mp h.choose_spec.1 with e|mem
    · exact e
    exact ((lt _ mem).not_ge (h.choose_spec.2 b bj)).elim
  refine ⟨j,Finset.ssubset_insert nb,?_⟩
  dsimp only
  rw [_root_.dite_eq_left h]
  refine congrArg some (Prod.ext (Subtype.ext ?_) (show h.choose.2 = b.2 from congrArg Prod.snd e))
  change j.erase h.choose = i
  rw [e]
  exact Finset.erase_insert nb

end Reedy

open Reedy in
theorem exists_rich [HasZeroMorphisms C] [HasFiniteLimits C] (G : Coverage C) :
    ∃ (I : Type (max u v)) (_ : PartialOrder I) (D : Tower C I),
      Nonempty I ∧ IsDirectedOrder I ∧ D.Rich G := by
  classical
  obtain ⟨r,h⟩ := schedule (Tag G)
  obtain ⟨D,hD⟩ := build G r h
  refine ⟨_, _, D, inferInstance, inferInstance, tr_good hD, hD.cover, hD.lift, endo ?_ hD⟩
  intro s hs
  exact ⟨hs.toFinset.sup id, fun _ ha => Finset.le_sup (f := id) (hs.mem_toFinset.mpr ha)⟩

end BSD.RegularModel

end OAI.NumberTheory.BirchSwinnertonDyer
