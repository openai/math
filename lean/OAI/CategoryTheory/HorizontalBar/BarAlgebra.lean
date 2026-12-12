import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import OAI.CategoryTheory.DG.DerivedBimodules

/-!
Horizontal algebras and bimodules specify operations on strings of each length and compatible
splitting maps.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

open _root_.CategoryTheory MonoidalCategory DG
variable {i j k l m n : ℕ}

/-- Coordinate convention for simplex morphisms. -/
structure SimplexMap (n m : ℕ) where
  cut : ℕ → ℕ
  mono : Monotone cut
  le : ∀ i, cut i ≤ n
  top : ∀ i, m ≤ i → cut i = cut m

namespace SimplexMap

instance : CoeFun (SimplexMap n m) (fun _ => ℕ → ℕ) := ⟨cut⟩

theorem ext {f g : SimplexMap n m} (h : ∀ i, i ≤ m → f i = g i) : f = g := by
  have e : f.cut = g.cut := funext fun i => by
    rcases le_total i m with s|s
    · exact h i s
    · rw [f.top i s, g.top i s, h m le_rfl]
  cases f; cases g; congr

def id (n : ℕ) : SimplexMap n n where
  cut i := min i n
  mono := fun _ _ h => min_le_min h le_rfl
  le _ := min_le_right ..
  top i h := by rw [min_eq_right h, min_self]

theorem id_at (hi : i ≤ n) : id n i = i := min_eq_left hi

/-- Diagrammatic order. -/
def seq (f : SimplexMap n m) (g : SimplexMap m k) : SimplexMap n k where
  cut i := f (g i)
  mono := f.mono.comp g.mono
  le _ := f.le _
  top i h := congrArg _ (g.top i h)

def rev (f : SimplexMap n m) : SimplexMap n m where
  cut i := n - f (m - i)
  mono := fun _ _ h => Nat.sub_le_sub_left (f.mono (Nat.sub_le_sub_left h m)) n
  le _ := Nat.sub_le ..
  top _ h := by rw [Nat.sub_eq_zero_of_le h, Nat.sub_self]

structure Splits (f : SimplexMap n m) (p : SimplexMap i j) (r : SimplexMap k l) : Prop where
  fst : ∀ a, a ≤ j → f a = p a
  snd : ∀ a, a ≤ l → f (j + a) = i + r a

end SimplexMap

/-- Strand preserving the *right* endpoint cut. -/
structure LastPreserving (n m : ℕ) extends SimplexMap n m where
  last : cut m = n

namespace LastPreserving

instance : CoeFun (LastPreserving n m) (fun _ => ℕ → ℕ) := ⟨fun f => f.cut⟩

def id (n : ℕ) : LastPreserving n n := ⟨.id n, SimplexMap.id_at le_rfl⟩

def seq (f : LastPreserving n m) (g : LastPreserving m k) : LastPreserving n k :=
  ⟨f.toSimplexMap.seq g.toSimplexMap, (congrArg _ g.last).trans f.last⟩

end LastPreserving

/-- Strand preserving *both* endpoint cuts. These are ordinary monotone maps of letter sets. -/
structure ActiveMap (n m : ℕ) extends LastPreserving n m where
  first : cut 0 = 0

namespace ActiveMap

instance : CoeFun (ActiveMap n m) (fun _ => ℕ → ℕ) := ⟨fun f => f.cut⟩

def id (n : ℕ) : ActiveMap n n := ⟨.id n, SimplexMap.id_at (Nat.zero_le _)⟩

def seq (f : ActiveMap n m) (g : ActiveMap m k) : ActiveMap n k :=
  ⟨f.toLastPreserving.seq g.toLastPreserving, (congrArg _ g.first).trans f.first⟩

def rev (f : ActiveMap n m) : ActiveMap n m where
  toSimplexMap := f.toSimplexMap.rev
  first := by
    change n - f (m - 0) = 0
    rw [Nat.sub_zero, f.last, Nat.sub_self]
  last := by
    change n - f (m - m) = n
    rw [Nat.sub_self, f.first, Nat.sub_zero]

theorem rev_rev (f : ActiveMap n m) : f.rev.rev = f := by
  suffices f.rev.rev.toSimplexMap = f.toSimplexMap by
    have h (f g : ActiveMap n m) : f.toSimplexMap = g.toSimplexMap → f = g := by
      rcases f with ⟨⟨_, _⟩, _⟩; rcases g with ⟨⟨_, _⟩, _⟩; rintro rfl; rfl
    exact h _ _ this
  refine SimplexMap.ext fun i hi => ?_
  change n - (n - f (m - (m - i))) = f i
  rw [Nat.sub_sub_self hi, Nat.sub_sub_self (f.le i)]

end ActiveMap

/-- Moves and cuts of a word diagram. No horizontal reversal. -/
structure SegalData (x : ℕ → BigradedDG.Morita.DGAlgebra)
    (eps : x 0 ≅ 𝟙_ BigradedDG.Morita.DGAlgebra) where
  act {i j : ℕ} (f : ActiveMap i j) : x i ⟶ x j
  split {n : ℕ} (i j : ℕ) (h : i + j = n) : x n ⟶ x i ⊗ x j
  act_id (i : ℕ) : act (.id i) = 𝟙 _
  act_seq {i j k : ℕ} (f : ActiveMap i j) (g : ActiveMap j k) :
    act (f.seq g) = act f ≫ act g
  act_split {i j k l n m : ℕ} {f : ActiveMap n m} {p : ActiveMap i k} {q : ActiveMap j l}
    (h : i + j = n) (e : k + l = m)
    (s : f.toSimplexMap.Splits p.toSimplexMap q.toSimplexMap) :
    act f ≫ split k l e = split i j h ≫ (act p ⊗ₘ act q)
  split_zero (i : ℕ) :
    split i 0 rfl = (ρ_ _).inv ≫ _ ◁ eps.inv
  zero_split (i : ℕ) :
    split 0 i (Nat.zero_add i) = (λ_ _).inv ≫ eps.inv ▷ _
  coassoc {n : ℕ} (i j k a b : ℕ)
    (p : i + j = a) (q : j + k = b) (h : a + k = n) (e : i + b = n) :
    split a k h ≫ split i j p ▷ _ ≫ (α_ _ _ _).hom =
      split i b e ≫ _ ◁ split j k q
  weakEq {n : ℕ} (i j : ℕ) (h : i + j = n) : WeakEq (split i j h)

/-- A horizontal algebra. -/
structure BarAlgebra where
  obj : ℕ → BigradedDG.Morita.DGAlgebra
  unitIso : obj 0 ≅ 𝟙_ BigradedDG.Morita.DGAlgebra
  forward : SegalData obj unitIso
  backward : SegalData obj unitIso
  backward_act {i j : ℕ} (f : ActiveMap i j) : backward.act f = forward.act f.rev
  backward_split {n : ℕ} (i j : ℕ) (h : i + j = n) (g : j + i = n) :
    backward.split i j h = forward.split j i g ≫ (β_ _ _).hom

namespace BarAlgebra

def rev (A : BarAlgebra) : BarAlgebra where
  obj := A.obj
  unitIso := A.unitIso
  forward := A.backward
  backward := A.forward
  backward_act f := by rw [A.backward_act, ActiveMap.rev_rev]
  backward_split i j h g := by
    rw [A.backward_split j i g h, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

structure Map (A B : BarAlgebra) where
  app (n : ℕ) : A.obj n ⟶ B.obj n
  act {i j : ℕ} (f : ActiveMap i j) :
    A.forward.act f ≫ app j = app i ≫ B.forward.act f
  split {n : ℕ} (i j : ℕ) (h : i + j = n) :
    app n ≫ B.forward.split i j h = A.forward.split i j h ≫ (app i ⊗ₘ app j)

variable {A B C : BarAlgebra}

theorem Map.ext {f g : Map A B} (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Category BarAlgebra where
  Hom := Map
  id A := { app := fun _ => 𝟙 _
            act := fun f => by rw [Category.id_comp, Category.comp_id]
            split := fun i j _ => by rw [id_tensorHom_id, Category.comp_id, Category.id_comp] }
  comp f g := {
    app := fun n => f.app n ≫ g.app n
    act := fun i => by
      rw [←Category.assoc, f.act, Category.assoc, g.act, Category.assoc]
    split := fun i j _ => by
      rw [Category.assoc, g.split, ←Category.assoc, f.split,
        Category.assoc, tensorHom_comp_tensorHom] }
  id_comp f := Map.ext fun _ => Category.id_comp _
  comp_id f := Map.ext fun _ => Category.comp_id _
  assoc f g h := Map.ext fun _ => Category.assoc ..

def eval (n : ℕ) : BarAlgebra ⥤ BigradedDG.Morita.DGAlgebra where
  obj A := A.obj n
  map f := f.app n
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Equivalent to all lengths. -/
instance : Relative BarAlgebra := Relative.via (eval 1)

def reverse : BarAlgebra ⥤ BarAlgebra where
  obj := rev
  map {A B} f := {
    app := f.app
    act := fun g => by
      change A.backward.act g ≫ _ = _ ≫ B.backward.act g
      rw [A.backward_act, B.backward_act, f.act]
    split := fun i j h => by
      have e := (Nat.add_comm j i).trans h
      change _ ≫ B.backward.split i j h = A.backward.split i j h ≫ _
      erw [A.backward_split i j h e, B.backward_split i j h e, ←Category.assoc,
        f.split, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality]; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end BarAlgebra

/-! ## Right actions -/

/-- Right module in word coordinates. -/
structure ModuleAction (A : BarAlgebra) (x : ℕ → BigradedDG.Morita.DGAlgebra) where
  act {i j : ℕ} (f : LastPreserving i j) : x i ⟶ x j
  split {n : ℕ} (i j : ℕ) (h : i + j = n) : x n ⟶ x i ⊗ A.obj j
  act_id (i : ℕ) : act (.id i) = 𝟙 _
  act_seq {i j k : ℕ} (f : LastPreserving i j) (g : LastPreserving j k) :
    act (f.seq g) = act f ≫ act g
  act_split {i j k l n m : ℕ} {f : LastPreserving n m} {p : LastPreserving i k} {q : ActiveMap j l}
    (h : i + j = n) (e : k + l = m)
    (s : f.toSimplexMap.Splits p.toSimplexMap q.toSimplexMap) :
    act f ≫ split k l e = split i j h ≫ (act p ⊗ₘ A.forward.act q)
  split_zero (i : ℕ) :
    split i 0 rfl = (ρ_ _).inv ≫ _ ◁ A.unitIso.inv
  coassoc {n : ℕ} (i j k a b : ℕ)
    (p : i + j = a) (q : j + k = b) (h : a + k = n) (e : i + b = n) :
    split a k h ≫ split i j p ▷ _ ≫ (α_ _ _ _).hom =
      split i b e ≫ _ ◁ A.forward.split j k q
  weakEq {n : ℕ} (i j : ℕ) (h : i + j = n) : WeakEq (split i j h)

namespace ModuleAction

variable {A B : BarAlgebra} {x y : ℕ → BigradedDG.Morita.DGAlgebra}

structure UnitLift (M : ModuleAction A x) where
  app (n : ℕ) : A.obj n ⟶ x n
  act {i j : ℕ} (f : ActiveMap i j) :
    A.forward.act f ≫ app j = app i ≫ M.act f.toLastPreserving
  split {n : ℕ} (i j : ℕ) (h : i + j = n) :
    app n ≫ M.split i j h = A.forward.split i j h ≫ app i ▷ _

abbrev HasUnitLift (M : ModuleAction A x) := Nonempty M.UnitLift

/-- Module-map property. -/
structure RespectsAction (M : ModuleAction A x) (N : ModuleAction B y)
    (g : A ⟶ B) (app : ∀ n, x n ⟶ y n) : Prop where
  act {i j : ℕ} (f : LastPreserving i j) :
    M.act f ≫ app j = app i ≫ N.act f
  split {n : ℕ} (i j : ℕ) (h : i + j = n) :
    app n ≫ N.split i j h = M.split i j h ≫ (app i ⊗ₘ g.app j)

namespace RespectsAction
variable {M : ModuleAction A x} {N : ModuleAction B y}

/-- Identity and composition. -/
theorem id (M : ModuleAction A x) : M.RespectsAction M (𝟙 _) (fun _ => 𝟙 _) where
  act f := by rw [Category.comp_id, Category.id_comp]
  split i j h := by
    change _ = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]

theorem comp {C : BarAlgebra} {z : ℕ → BigradedDG.Morita.DGAlgebra} {P : ModuleAction C z}
    {f : A ⟶ B} {g : B ⟶ C} {u : ∀ n, x n ⟶ y n} {v : ∀ n, y n ⟶ z n}
    (hu : M.RespectsAction N f u) (hv : N.RespectsAction P g v)
    {j : A ⟶ C} (h : f ≫ g = j) :
    M.RespectsAction P j (fun n => u n ≫ v n) where
  act i := by rw [←Category.assoc, hu.act, Category.assoc, hv.act, Category.assoc]
  split i k _ := by
    rw [Category.assoc, hv.split, ←Category.assoc, hu.split,
      Category.assoc, tensorHom_comp_tensorHom, ←h]
    rfl

end RespectsAction
end ModuleAction

/-!
## Bimodules

Both legs are right actions.
-/

/-- These laws are those of two commuting right actions. -/
structure Bimodule (A B : BarAlgebra) where
  obj : ℕ → ℕ → BigradedDG.Morita.DGAlgebra
  leftAction (r : ℕ) : ModuleAction A (obj · r)
  rightAction (l : ℕ) : ModuleAction B (obj l)
  hasUnitLiftL : (leftAction 0).HasUnitLift
  hasUnitLiftR : (rightAction 0).HasUnitLift
  act_act {i j k l : ℕ} (f : LastPreserving i k) (g : LastPreserving j l) :
    (leftAction j).act f ≫ (rightAction k).act g = (rightAction i).act g ≫ (leftAction l).act f
  actL {m k n : ℕ} (f : LastPreserving m k) (i j : ℕ) (h : i + j = n) :
    (leftAction n).act f ≫ (rightAction k).split i j h =
      (rightAction m).split i j h ≫ (leftAction i).act f ▷ _
  actR {m k n : ℕ} (f : LastPreserving m k) (i j : ℕ) (h : i + j = n) :
    (rightAction n).act f ≫ (leftAction k).split i j h =
      (leftAction m).split i j h ≫ (rightAction i).act f ▷ _
  split_comm {m n : ℕ} (i j k l : ℕ) (h : i + j = m) (e : k + l = n) :
    (leftAction n).split i j h ≫ (rightAction i).split k l e ▷ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ (β_ _ _).hom =
    (rightAction m).split k l e ≫ (leftAction k).split i j h ▷ _ ≫ (α_ _ _ _).hom

namespace Bimodule
variable {A B A' B' A'' B'' : BarAlgebra}

def swap (M : Bimodule A B) : Bimodule B A where
  obj i j := M.obj j i
  leftAction := M.rightAction
  rightAction := M.leftAction
  hasUnitLiftL := M.hasUnitLiftR
  hasUnitLiftR := M.hasUnitLiftL
  act_act f g := (M.act_act g f).symm
  actL := M.actR
  actR := M.actL
  split_comm i j k l h e := by
    rw [←Category.assoc ((M.leftAction _).split k l e ▷ _),
      ←Category.assoc, ←M.split_comm, Category.assoc, Category.assoc,
      Category.assoc, ←MonoidalCategory.whiskerLeft_comp,
      SymmetricCategory.symmetry, whiskerLeft_id, Category.comp_id]

structure HomOver (M : Bimodule A B) (N : Bimodule A' B') (f : A ⟶ A') (g : B ⟶ B') where
  app (i j : ℕ) : M.obj i j ⟶ N.obj i j
  left (j : ℕ) : (M.leftAction j).RespectsAction (N.leftAction j) f (app · j)
  right (i : ℕ) : (M.rightAction i).RespectsAction (N.rightAction i) g (app i)

variable {M : Bimodule A B} {N : Bimodule A' B'} {P : Bimodule A'' B''}
  {f : A ⟶ A'} {g : B ⟶ B'} {f' : A' ⟶ A''} {g' : B' ⟶ B''}

theorem HomOver.ext {u v : M.HomOver N f g}
    (h : ∀ i j, u.app i j = v.app i j) : u = v := by
  cases u; cases v; congr; exact funext fun _ => funext (h _)

def HomOver.swap (u : M.HomOver N f g) : M.swap.HomOver N.swap g f where
  app i j := u.app j i
  left := u.right
  right := u.left

def HomOver.thenAlong (u : M.HomOver N f g) (v : N.HomOver P f' g')
    {f'' : A ⟶ A''} {g'' : B ⟶ B''}
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') : M.HomOver P f'' g'' where
  app i j := u.app i j ≫ v.app i j
  left j := (u.left j).comp (v.left j) hf
  right i := (u.right i).comp (v.right i) hg

instance : Category (Bimodule A B) where
  Hom M N := M.HomOver N (𝟙 _) (𝟙 _)
  id _ := {
    app := fun _ _ => 𝟙 _
    left := fun _ => .id _
    right := fun _ => .id _ }
  comp u v := u.thenAlong v (Category.id_comp _) (Category.id_comp _)
  id_comp _ := HomOver.ext fun _ _ => Category.id_comp _
  comp_id _ := HomOver.ext fun _ _ => Category.comp_id _
  assoc _ _ _ := HomOver.ext fun _ _ => Category.assoc ..

def eval (A B : BarAlgebra) (i j : ℕ) : Bimodule A B ⥤ BigradedDG.Morita.DGAlgebra where
  obj M := M.obj i j
  map u := u.app i j
  map_id _ := rfl
  map_comp _ _ := rfl

instance : Relative (Bimodule A B) := Relative.via (eval A B 0 0)

end Bimodule

end

end OAI.CategoryTheory.HorizontalBar

/-! ## Splitting strands -/

namespace OAI.CategoryTheory.HorizontalBar

open _root_.CategoryTheory

variable {i j k l m n : ℕ}

namespace LastPreserving

lemma ext_simplexMap {p q : LastPreserving n m} (h : p.toSimplexMap = q.toSimplexMap) : p = q := by
  cases p; cases q; cases h; rfl

lemma ext {p q : LastPreserving n m} (h : ∀ a ≤ m, p a = q a) : p = q :=
  ext_simplexMap (SimplexMap.ext h)

end LastPreserving

namespace ActiveMap

lemma ext_lastPreserving {p q : ActiveMap n m} (h : p.toLastPreserving = q.toLastPreserving) :
    p = q := by
  cases p; cases q; cases h; rfl

lemma ext_simplexMap {p q : ActiveMap n m} (h : p.toSimplexMap = q.toSimplexMap) : p = q :=
  ext_lastPreserving <| LastPreserving.ext_simplexMap h

lemma ext {p q : ActiveMap n m} (h : ∀ a ≤ m, p a = q a) : p = q :=
  ext_simplexMap (SimplexMap.ext h)

end ActiveMap

namespace SimplexMap

variable (f : SimplexMap n m)

lemma rev_apply (a) : f.rev a = n - f (m - a) := rfl

lemma seq_apply (g : SimplexMap m l) (a) : (f.seq g) a = f (g a) := rfl

lemma rev_rev : f.rev.rev = f := by
  refine ext fun a ha => ?_
  rw [rev_apply, rev_apply, Nat.sub_sub_self ha, Nat.sub_sub_self (f.le a)]

lemma rev_seq (g : SimplexMap m l) : (f.seq g).rev = f.rev.seq g.rev := by
  refine ext fun a _ => ?_
  rw [rev_apply, seq_apply, seq_apply, rev_apply f, rev_apply g,
    Nat.sub_sub_self (g.le _)]

lemma rev_id (n) : (id n).rev = id n := by
  refine ext fun a ha => ?_
  rw [rev_apply, id_at (Nat.sub_le ..), id_at ha, Nat.sub_sub_self ha]

lemma rev_last : f.rev m = n ↔ f 0 = 0 := by
  rw [rev_apply, Nat.sub_self]
  have := f.le 0; omega

lemma rev_first : f.rev 0 = 0 ↔ f m = n := by
  rw [rev_apply, Nat.sub_zero]
  have := f.le m; omega

lemma seq_id : f.seq (id _) = f :=
  ext fun _ ha => by rw [seq_apply, id_at ha]

lemma id_seq : (id _).seq f = f :=
  ext fun _ _ => by rw [seq_apply, id_at (f.le _)]

/-- Split, with length equations included. -/
structure Bisects (p : SimplexMap i j) (q : SimplexMap k l) : Prop
    extends f.Splits p q where
  src : i + k = n
  tgt : j + l = m

variable {f}

namespace Bisects

variable {p : SimplexMap i j} {q : SimplexMap k l}

theorem last (s : f.Bisects p q) : p j = i := by
  have h := s.snd 0 (Nat.zero_le _)
  rw [Nat.add_zero, s.fst j le_rfl] at h
  have := p.le j; omega

theorem cut (s : f.Bisects p q) : f j = i :=
  (s.fst _ le_rfl).trans s.last

theorem first (s : f.Bisects p q) : q 0 = 0 := by
  have h := s.snd 0 (Nat.zero_le _)
  rw [Nat.add_zero, s.cut] at h
  omega

theorem start (s : f.Bisects p q) : f 0 = 0 ↔ p 0 = 0 := by
  rw [s.fst _ (Nat.zero_le _)]

theorem finish (s : f.Bisects p q) : f m = n ↔ q l = k := by
  have h := s.snd l le_rfl
  rw [s.tgt] at h
  have := s.src
  constructor <;> intro e <;> omega

theorem rev (s : f.Bisects p q) : f.rev.Bisects q.rev p.rev where
  fst a ha := by
    rw [rev_apply, rev_apply]
    have e := s.tgt
    rw [show m - a = j + (l - a) by omega, s.snd _ (Nat.sub_le ..)]
    have := s.src; omega
  snd a ha := by
    rw [rev_apply, rev_apply]
    have e := s.tgt
    rw [show m - (l + a) = j - a by omega, s.fst _ (Nat.sub_le ..)]
    have := s.src
    have := p.le (j - a)
    omega
  src := (Nat.add_comm ..).trans s.src
  tgt := (Nat.add_comm ..).trans s.tgt

theorem unique_left {r t} {p' : SimplexMap i j} {q' : SimplexMap r t}
    (s : f.Bisects p q) (s' : f.Bisects p' q') :
    p = p' :=
  ext fun _ ha => (s.fst _ ha).symm.trans (s'.fst _ ha)

theorem unique_right {r t} {p' : SimplexMap r t} {q' : SimplexMap k l}
    (s : f.Bisects p q) (s' : f.Bisects p' q') :
    q = q' := by rw [←q.rev_rev, s.rev.unique_left s'.rev, rev_rev]

theorem seq {u v w} {g : SimplexMap m w}
    {r : SimplexMap j u} {t : SimplexMap l v}
    (s : f.Bisects p q) (s' : g.Bisects r t) :
    (f.seq g).Bisects (p.seq r) (q.seq t) where
  fst a ha := by rw [seq_apply,seq_apply,s'.fst _ ha,s.fst _ (r.le _)]
  snd a ha := by rw [seq_apply,seq_apply,s'.snd _ ha,s.snd _ (t.le _)]
  src := s.src
  tgt := s'.tgt

end Bisects

abbrev Twins (f : SimplexMap n m) (p : LastPreserving i j) (q : LastPreserving k l) : Prop :=
  f.Bisects p.toSimplexMap q.rev

theorem Twins.flip {p : LastPreserving i j} {q : LastPreserving k l}
    (s : f.Twins p q) : f.rev.Twins q p := by
  have h := s.rev
  rw [rev_rev] at h
  exact h

lemma id_bisects (e : i+j = n) : (id n).Bisects (id i) (id j) where
  fst a ha := by rw [id_at (n := n) (by omega),id_at ha]
  snd a ha := by rw [id_at (n := n) (by omega),id_at ha]
  src := e
  tgt := e

theorem parts_exact (f : SimplexMap n m) (hn : i+k = n) (hm : j+l = m) (he : f j = i) :
    ∃ p : SimplexMap i j, ∃ q : SimplexMap k l, f.Bisects p q := by
  let p : SimplexMap i j :=
    { cut := fun a => f (min a j)
      mono := f.mono.comp fun _ _ h => min_le_min h le_rfl
      le := fun _ => (f.mono (min_le_right ..)).trans he.le
      top := fun a h => by rw [min_eq_right h,min_self] }
  let q : SimplexMap k l :=
    { cut := fun a => f (j+a)-i
      mono := fun _ _ h =>
        Nat.sub_le_sub_right (f.mono (Nat.add_le_add_left h j)) i
      le := fun a => by have := f.le (j+a); omega
      top := fun a h => by rw [f.top _ (by omega), hm] }
  exact ⟨p, q, {
    fst := fun a ha => (congrArg f.cut (min_eq_left ha)).symm
    snd := fun a _ => (Nat.add_sub_of_le
      (he.ge.trans (f.mono (Nat.le_add_right _ a)))).symm
    src := hn, tgt := hm }⟩

theorem parts (f : SimplexMap n m) (hm : j+l = m) :
    ∃ i k, ∃ p : SimplexMap i j, ∃ q : SimplexMap k l, f.Bisects p q :=
  ⟨_, _, f.parts_exact (Nat.add_sub_of_le (f.le j)) hm rfl⟩

theorem twins (f : SimplexMap n m) (hm : j+l = m) :
    ∃ i k, ∃ p : LastPreserving i j, ∃ q : LastPreserving k l, f.Twins p q := by
  obtain ⟨i, k, p, q, h⟩ := f.parts hm
  refine ⟨_, _, ⟨p, h.last⟩, ⟨q.rev, h.rev.last⟩, ?_⟩
  change f.Bisects p q.rev.rev
  rw [rev_rev]
  exact h

namespace Bisects

variable {a b c d : ℕ}

/-- Rotation of two splits. -/
theorem rotate
    {x : SimplexMap a b} {p : SimplexMap i j} {q : SimplexMap k l} {r : SimplexMap c d}
    (s : f.Bisects x r) (t : x.Bisects p q) :
    ∃ y : SimplexMap (k+c) (l+d), f.Bisects p y ∧ y.Bisects q r := by
  have ts := t.src
  have tt := t.tgt
  have cs := s.src
  have ct := s.tgt
  obtain ⟨p', y, h⟩ := f.parts_exact
    (show i+(k+c) = n by omega)
    (show j+(l+d) = m by omega)
    ((s.fst _ (by omega)).trans t.cut)
  obtain rfl : p = p' := ext fun z hz => by
    rw [← t.fst z hz, ← s.fst z (by omega), h.fst z hz]
  refine ⟨y, h, {fst := ?_, snd := ?_, src := rfl, tgt := rfl}⟩

  · intro z hz
    apply Nat.add_left_cancel (n := i)
    rw [← h.snd z (by omega), s.fst _ (by omega), t.snd _ hz]
  · intro z hz
    apply Nat.add_left_cancel (n := i)
    rw [← h.snd (l+z) (by omega), ← Nat.add_assoc, tt,
      s.snd z hz, ← Nat.add_assoc, ts]

end Bisects

end SimplexMap

/-! ## Simplicial form -/

/-- A simplicial object evaluated on our n-letter string. -/
abbrev simplex (n : ℕ) : SimplexCategoryᵒᵖ :=
  Opposite.op (SimplexCategory.mk n)

namespace SimplexMap

def toHom (f : SimplexMap n m) : simplex n ⟶ simplex m :=
  Quiver.Hom.op <| SimplexCategory.Hom.mk {
    toFun := fun i => ⟨f i, Nat.lt_succ_of_le (f.le _)⟩
    monotone' := fun _ _ h => f.mono h
  }

def ofToHom {x y : SimplexCategoryᵒᵖ} (φ : x ⟶ y) :
    SimplexMap x.unop.len y.unop.len where
  cut i :=
    φ.unop.toOrderHom ⟨min i _, Nat.lt_succ_of_le (min_le_right _ _)⟩
  mono := fun _ _ h => φ.unop.toOrderHom.monotone (min_le_min h le_rfl)
  le _ := Nat.le_of_lt_succ (Fin.isLt _)
  top _ h := congrArg (fun a => (φ.unop.toOrderHom a).val)
    (Fin.ext ((min_eq_right h).trans (min_self _).symm))

lemma of_toHom (f : SimplexMap n m) : ofToHom f.toHom = f :=
  ext fun _ h => congrArg f.cut (min_eq_left h)

lemma toHom_of {x y : SimplexCategoryᵒᵖ} (φ : x ⟶ y) :
    (ofToHom φ).toHom = φ := by
  apply Quiver.Hom.unop_inj
  ext i
  exact congrArg (fun a => (φ.unop.toOrderHom a).val)
    (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

lemma toHom_seq (f : SimplexMap n m) (g : SimplexMap m j) :
    (f.seq g).toHom = f.toHom ≫ g.toHom := rfl

lemma of_comp {x y z : SimplexCategoryᵒᵖ} (φ : x ⟶ y) (ψ : y ⟶ z) :
    ofToHom (φ ≫ ψ) = (ofToHom φ).seq (ofToHom ψ) := by
  rw [← of_toHom ((ofToHom φ).seq (ofToHom ψ)), toHom_seq, toHom_of, toHom_of]

lemma toHom_rev (f : SimplexMap n m) :
    f.rev.toHom = SimplexCategory.rev.op.map f.toHom := by
  apply Quiver.Hom.unop_inj
  ext i
  change n - f (m - i) = (n + 1) - (f ((m + 1) - (i + 1)) + 1)
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

end SimplexMap

universe v u
variable {D : Type u} [Category.{v} D]

/-- Simplicial diagram constructed on strands. -/
def simplicialObj (X : ℕ → D)
    (F : ∀ {n m}, SimplexMap n m → (X n ⟶ X m))
    (h : ∀ n, F (.id n) = 𝟙 _)
    (q : ∀ {n m k} (f : SimplexMap n m) (g : SimplexMap m k),
      F (f.seq g) = F f ≫ F g) :
    SimplexCategoryᵒᵖ ⥤ D where
  obj x := X x.unop.len
  map f := F (.ofToHom f)
  map_id _ := h _
  map_comp f g := by rw [SimplexMap.of_comp,q]

lemma simplicialObj_map_toHom (X : ℕ → D)
    (F : ∀ {n m}, SimplexMap n m → (X n ⟶ X m))
    (h q) (f : SimplexMap n m) :
    (simplicialObj X F h q).map f.toHom = F f :=
  congrArg F (SimplexMap.of_toHom _)

def simplicialMap {X Y : SimplexCategoryᵒᵖ ⥤ D}
    (f : ∀ n, X.obj (simplex n) ⟶ Y.obj (simplex n))
    (h : ∀ {n m} (g : SimplexMap n m), X.map g.toHom ≫ f m = f n ≫ Y.map g.toHom) :
    X ⟶ Y where
  app x := f x.unop.len
  naturality x y g := by
    have t := h (.ofToHom g)
    rw [SimplexMap.toHom_of] at t
    exact t

end OAI.CategoryTheory.HorizontalBar
