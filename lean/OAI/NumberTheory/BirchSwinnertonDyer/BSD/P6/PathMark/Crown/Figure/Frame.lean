module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Products.Associator

@[expose] public noncomputable section

/-!
# Coordinate shuffles for block products
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Crown.Figure

/-- Order-preserving interleaving. -/
@[ext] structure Shuffle (a b r : ℕ) where
  L : Fin a → Fin r
  R : Fin b → Fin r
  left : StrictMono L
  right : StrictMono R
  dis : ∀ i j, L i ≠ R j
  size : a + b = r

namespace Shuffle

open Function

variable {a b c m n r : ℕ}

theorem bijective (s : Shuffle a b r) : Bijective (Sum.elim s.L s.R) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simpa using s.size⟩
  rintro (i|i) (j|j) h
  · exact congrArg _ (s.left.injective h)
  · cases s.dis _ _ h
  · cases s.dis _ _ h.symm
  · exact congrArg _ (s.right.injective h)

theorem induction (s : Shuffle a b r) {P : Fin r → Prop}
    (l : ∀ i, P (s.L i)) (u : ∀ j, P (s.R j)) (k : Fin r) : P k := by
  obtain ⟨i | j, rfl⟩ := s.bijective.2 k
  · exact l _
  · exact u _

theorem complement (s : Shuffle a b r) :
    Set.range s.R = (Set.range s.L)ᶜ := by
  ext k
  constructor
  · rintro ⟨j, rfl⟩ ⟨i, h⟩
    exact s.dis _ _ h
  · induction k using s.induction with
    | l i => exact fun h => (h ⟨i, rfl⟩).elim
    | u j => exact fun _ => ⟨j, rfl⟩

theorem inj : Injective (@L a b r) := by
  intro s t h
  refine Shuffle.ext h ((s.right.range_inj_of_wellFoundedLT t.right).mp ?_)
  rw [s.complement, t.complement, h]

instance : Finite (Shuffle a b r) := .of_injective L inj
instance : Fintype (Shuffle a b r) := .ofFinite _

def swap (s : Shuffle a b r) : Shuffle b a r :=
  ⟨s.R, s.L, s.right, s.left, fun i j => (s.dis j i).symm, (Nat.add_comm ..).trans s.size⟩

def swapEquiv : Shuffle a b r ≃ Shuffle b a r := ⟨swap, swap, fun _ => rfl, fun _ => rfl⟩

/-- Unshuffled, left block comes first. -/
def std (a b : ℕ) : Shuffle a b (a + b) where
  L := Fin.castAdd b
  R := Fin.natAdd a
  left _ _ h := h
  right _ _ h := Nat.add_lt_add_left h a
  dis i _ := ne_of_lt <| Fin.mk_lt_mk.mpr <| i.isLt.trans_le (Nat.le_add_right _ _)
  size := rfl

instance : Nonempty (Shuffle a b (a + b)) := ⟨std a b⟩

theorem nonempty (h : a + b = r) : Nonempty (Shuffle a b r) := by
  subst r
  infer_instance

def last (a : ℕ) : Shuffle a 0 a := std a 0
def first (a : ℕ) : Shuffle 0 a a := (last a).swap

instance : Subsingleton (Shuffle 0 a a) := ⟨fun _ _ => inj (funext fun i => Fin.elim0 i)⟩
instance : Subsingleton (Shuffle a 0 a) :=
  ⟨fun _ _ => swapEquiv.injective (Subsingleton.elim ..)⟩

open Finset in
theorem complete (size : a + b = r) {l : Fin a → Fin r} (left : StrictMono l) :
    ∃ s : Shuffle a b r, s.L = l := by
  let I := (univ.image l)ᶜ
  have h : I.card = b := by
    rw [card_compl, card_image_of_injective _ left.injective, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    omega
  exact ⟨⟨l, I.orderEmbOfFin h, left, (I.orderEmbOfFin h).strictMono,
    fun i j hx => (mem_compl.mp (I.orderEmbOfFin_mem h j))
      (mem_image.mpr ⟨i, mem_univ _, hx⟩), size⟩, rfl⟩

theorem factor (s : Shuffle a b r) {f : Fin c → Fin r}
    (h : StrictMono f) (d : ∀ i k, s.L i ≠ f k) :
    ∃ g : Fin c → Fin b, StrictMono g ∧ ∀ k, f k = s.R (g k) := by
  have p (k : Fin c) : f k ∈ Set.range s.R := by
    rw [s.complement]
    rintro ⟨i, hx⟩
    exact d i k hx
  choose g hg using p
  exact ⟨g, fun i j h' => s.right.lt_iff_lt.mp (by rw [hg, hg]; exact h h'),
    fun k => (hg k).symm⟩

/-- Two interleavings of three blocks produce the same final ordering. -/
structure Matches (i : Shuffle a b m) (j : Shuffle m c r)
    (k : Shuffle b c n) (l : Shuffle a n r) : Prop where
  A : ∀ x, j.L (i.L x) = l.L x
  B : ∀ x, j.L (i.R x) = l.R (k.L x)
  C : ∀ x, j.R x = l.R (k.R x)

theorem find_match (i : Shuffle a b m) (j : Shuffle m c r) (sz : b + c = n) :
    ∃ k : Shuffle b c n, ∃ l, Matches i j k l := by
  have sz' : a + n = r := by rw [← sz, ← Nat.add_assoc, i.size, j.size]
  obtain ⟨l, hl⟩ := complete sz' (j.left.comp i.left)
  obtain ⟨g, hg, eg⟩ := l.factor (j.left.comp i.right) (by
    rw [hl]; exact fun x y h => i.dis _ _ (j.left.injective h))
  obtain ⟨h, hh, eh⟩ := l.factor j.right (by rw [hl]; exact fun _ _ => j.dis _ _)
  refine ⟨⟨g, h, hg, hh, ?_, sz⟩, l, ⟨congrFun hl.symm, eg, eh⟩⟩
  intro x y he
  exact j.dis (i.R x) y ((eg x).trans (by rw [he, ← eh]))

variable {i : Shuffle a b m} {j : Shuffle m c r} {k k' : Shuffle b c n}
  {l l' : Shuffle a n r}

theorem Matches.swap (h : Matches i j k l) :
    Matches k.swap l.swap i.swap j.swap :=
  ⟨fun x => (h.C x).symm, fun x => (h.B x).symm, fun x => (h.A x).symm⟩

theorem Matches.uniq (h : Matches i j k l) (h' : Matches i j k' l') :
    k = k' ∧ l = l' := by
  have : l = l' := inj (funext fun x => (h.A x).symm.trans (h'.A x))
  subst l'
  exact ⟨inj (funext fun x => l.right.injective ((h.B x).symm.trans (h'.B x))), rfl⟩

/-- Reassociate iterated interleavings. -/
theorem reassociate (sz : a + b = m) (tz : b + c = n) :
    ∃ e : Shuffle a b m × Shuffle m c r ≃ Shuffle b c n × Shuffle a n r,
      ∀ p, Matches p.1 p.2 (e p).1 (e p).2 := by
  choose g h gh using fun (p : Shuffle a b m × Shuffle m c r) => find_match p.1 p.2 tz
  have bij : Bijective (fun p => (g p, h p)) := by
    constructor
    · intro p q eqn
      obtain ⟨eg, eh⟩ := Prod.mk.inj eqn
      have u := (gh p).swap
      rw [eg, eh] at u
      obtain ⟨e1, e2⟩ := u.uniq (gh q).swap
      exact Prod.ext (swapEquiv.injective e1) (swapEquiv.injective e2)
    · rintro ⟨u, v⟩
      obtain ⟨s, t, hst⟩ := find_match u.swap v.swap ((Nat.add_comm ..).trans sz)
      exact ⟨(s.swap, t.swap), Prod.ext_iff.mpr ((gh _).uniq hst.swap)⟩
  exact ⟨.ofBijective _ bij, gh⟩

end Shuffle

end BSD.P6.PathMark.Crown.Figure

/-!
# Merge coordinate spaces along a shuffle
-/

namespace BSD.P6.PathMark.Crown.Figure

open CategoryTheory

abbrev E (F : Type) [Field F] (n : ℕ) : ModuleCat F :=
  ModuleCat.of F (Fin n → F)

variable {F : Type} [Field F]
variable {a b c m n r : ℕ}

def proj (f : Fin a → Fin b) : E F b ⟶ E F a :=
  ModuleCat.ofHom (Y := Fin a → F)
    { toFun := fun x => x ∘ f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[reassoc] theorem proj_comp (f : Fin a → Fin b) (g : Fin b → Fin c) :
    proj (F := F) g ≫ proj f = proj (g ∘ f) := rfl

scoped instance (M : ModuleCat F) : Subsingleton (M ⟶ E F 0) := by
  constructor; intro f g
  ext x i
  exact Fin.elim0 i

scoped instance (M : ModuleCat F) : Subsingleton (E F 0 ⟶ M) := by
  constructor; intro f g
  ext x
  have : x = 0 := funext fun i => Fin.elim0 i
  subst x; simp

namespace Shuffle

variable {M : ModuleCat F} (s : Shuffle a b m)

def zip (x : Fin a → F) (y : Fin b → F) : Fin m → F :=
  Sum.elim x y ∘ (Equiv.ofBijective _ s.bijective).symm

omit [Field F] in
@[simp] theorem zip_L (x : Fin a → F) (y : Fin b → F) (i : Fin a) :
    s.zip x y (s.L i) = x i :=
  congrArg (Sum.elim x y) ((Equiv.ofBijective _ s.bijective).symm_apply_apply (.inl i))

omit [Field F] in
@[simp] theorem zip_R (x : Fin a → F) (y : Fin b → F) (i : Fin b) :
    s.zip x y (s.R i) = y i :=
  congrArg (Sum.elim x y) ((Equiv.ofBijective _ s.bijective).symm_apply_apply (.inr i))

def pair (f : M ⟶ E F a) (g : M ⟶ E F b) : M ⟶ E F m :=
  ModuleCat.ofHom (Y := Fin m → F) (X := M) {
    toFun x := s.zip (f.hom x) (g.hom x)
    map_add' _ _ := by
      rw [map_add, map_add]
      ext i; induction i using s.induction <;> simp
    map_smul' _ _ := by
      rw [map_smul, map_smul]
      ext i; induction i using s.induction <;> simp
  }

abbrev fst : E F m ⟶ E F a := proj s.L
abbrev snd : E F m ⟶ E F b := proj s.R

@[reassoc (attr := simp)] theorem pair_fst (f : M ⟶ E F a) (g : M ⟶ E F b) :
    s.pair f g ≫ s.fst = f := by
  ext x i
  exact s.zip_L _ _ _

@[reassoc (attr := simp)] theorem pair_snd (f : M ⟶ E F a) (g : M ⟶ E F b) :
    s.pair f g ≫ s.snd = g := by
  ext x i
  exact s.zip_R _ _ _

theorem out {f g : M ⟶ E F m}
    (h : f ≫ s.fst = g ≫ s.fst) (h' : f ≫ s.snd = g ≫ s.snd) : f = g := by
  ext x i
  induction i using s.induction with
  | l i => exact congrArg (fun f => (ModuleCat.Hom.hom f x : Fin a → F) i) h
  | u i => exact congrArg (fun f => (ModuleCat.Hom.hom f x : Fin b → F) i) h'

variable {a' b' c' m' n' r' : ℕ}

def block (s' : Shuffle a' b' m') (f : E F a ⟶ E F a') (g : E F b ⟶ E F b') :
    E F m ⟶ E F m' :=
  s'.pair (s.fst ≫ f) (s.snd ≫ g)

@[reassoc (attr := simp)] theorem block_fst
    (s' : Shuffle a' b' m') (f : E F a ⟶ E F a') (g : E F b ⟶ E F b') :
    s.block s' f g ≫ s'.fst = s.fst ≫ f := by simp [block]

@[reassoc (attr := simp)] theorem block_snd
    (s' : Shuffle a' b' m') (f : E F a ⟶ E F a') (g : E F b ⟶ E F b') :
    s.block s' f g ≫ s'.snd = s.snd ≫ g := by simp [block]

@[simp] theorem block_id : s.block s (𝟙 (E F a)) (𝟙 _) = 𝟙 _ := s.out (by simp) (by simp)

theorem block_comp {u v w : ℕ} (s' : Shuffle a' b' m') (s'' : Shuffle u v w)
    (f : E F a ⟶ E F a') (g : E F b ⟶ E F b')
    (f' : E F a' ⟶ E F u) (g' : E F b' ⟶ E F v) :
    s.block s' f g ≫ s'.block s'' f' g' = s.block s'' (f ≫ f') (g ≫ g') :=
  s''.out (by simp) (by simp)

theorem block_swap (s' : Shuffle a' b' m') (f : E F a ⟶ E F a') (g : E F b ⟶ E F b') :
    s.swap.block s'.swap g f = s.block s' f g := by
  refine s'.out ?_ ?_
  · rw [block_fst]; exact s.swap.block_snd ..
  · rw [block_snd]; exact s.swap.block_fst ..

@[simp] theorem block_last (f : E F a ⟶ E F a') (g : E F 0 ⟶ E F 0) :
    (last a).block (last a') f g = f := by
  have e (i : ℕ) : (last i).fst = 𝟙 (E F i) := rfl
  simpa only [e, Category.id_comp, Category.comp_id] using (last a).block_fst (last a') f g

variable {i : Shuffle a b m} {j : Shuffle m c r} {k : Shuffle b c n} {l : Shuffle a n r}

@[reassoc] theorem Matches.fst (p : Matches i j k l) :
    j.fst (F := F) ≫ i.fst = l.fst :=
  (proj_comp ..).trans (congrArg proj (funext p.A))

@[reassoc] theorem Matches.mid (p : Matches i j k l) :
    j.fst (F := F) ≫ i.snd = l.snd ≫ k.fst :=
  (proj_comp ..).trans ((congrArg proj (funext p.B)).trans (proj_comp ..).symm)

@[reassoc] theorem Matches.snd (p : Matches i j k l) :
    j.snd (F := F) = l.snd ≫ k.snd :=
  (congrArg proj (funext p.C)).trans (proj_comp ..).symm

theorem block_assoc
    {i' : Shuffle a' b' m'} {j' : Shuffle m' c' r'} {k' : Shuffle b' c' n'} {l' : Shuffle a' n' r'}
    (p : Matches i j k l) (q : Matches i' j' k' l')
    (f : E F a ⟶ E F a') (g : E F b ⟶ E F b') (h : E F c ⟶ E F c') :
    j.block j' (i.block i' f g) h = l.block l' f (k.block k' g h) := by
  refine j'.out (i'.out ?_ ?_) ?_
  · rw [block_fst, Category.assoc, block_fst, p.fst_assoc, Category.assoc, q.fst, block_fst]
  · rw [block_fst, Category.assoc, block_snd, p.mid_assoc, Category.assoc, q.mid]
    simp
  · rw [block_snd, p.snd, q.snd]
    simp

end Shuffle

end BSD.P6.PathMark.Crown.Figure

/-!
# The category of frames of width b in rank r
-/

namespace BSD.P6.PathMark.Crown.Figure

open CategoryTheory

/-- A b-frame in the coordinate space of rank r. -/
@[ext] structure Frame (F : Type) [Field F] (r b : ℕ) : Type 1 where
  i : E F b ⟶ E F r
  split : ∃ g, i ≫ g = 𝟙 _

variable {F : Type} [Field F] {a b c r : ℕ}

namespace Frame

def full (F : Type) [Field F] (b : ℕ) : Frame F b b :=
  ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩

def nil (F : Type) [Field F] (r : ℕ) : Frame F r 0 :=
  ⟨0, 0, Subsingleton.elim ..⟩

instance : Subsingleton (Frame F r 0) := ⟨fun _ _ => Frame.ext (Subsingleton.elim ..)⟩

def pre (x : Frame F r b) (y : Frame F b a) : Frame F r a :=
  ⟨y.i ≫ x.i, by
    obtain ⟨g, hg⟩ := x.split
    obtain ⟨h, hh⟩ := y.split
    exact ⟨g ≫ h, by
      rw [Category.assoc, ← Category.assoc x.i, hg, Category.id_comp, hh]⟩⟩

def post (x : Frame F r b) (g : E F r ⟶ E F r) [IsIso g] : Frame F r b :=
  pre ⟨g, inv g, IsIso.hom_inv_id g⟩ x

@[ext] structure Hom (x y : Frame F r b) where
  mat : E F r ⟶ E F r
  comm : x.i ≫ mat = y.i

instance : Category (Frame F r b) where
  Hom := Hom
  id x := ⟨𝟙 _, Category.comp_id _⟩
  comp f g := ⟨f.mat ≫ g.mat, by rw [← Category.assoc, f.comm, g.comm]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

variable {x y z : Frame F r b}

@[simp] theorem id_mat : Hom.mat (𝟙 x) = 𝟙 _ := rfl
@[simp] theorem comp_mat (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).mat = f.mat ≫ g.mat := rfl
@[simp] theorem eq_mat (h : x = y) : (eqToHom h).mat = 𝟙 _ := by subst y; rfl

def space : Frame F r b ⥤ ModuleCat F where
  obj _ := E F r
  map f := f.mat
  map_id _ := rfl
  map_comp _ _ := rfl

instance (f : x ⟶ y) [IsIso f] : IsIso f.mat :=
  inferInstanceAs (IsIso (space.map f))

def iso (e : E F r ≅ E F r) (h : x.i ≫ e.hom = y.i) : x ≅ y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by rw [← h]; simp⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

theorem functor_ext {C : Type*} [Category* C] {G H : C ⥤ Frame F r b}
    (obj : ∀ X, (G.obj X).i = (H.obj X).i)
    (map : ∀ {X Y} (f : X ⟶ Y), (G.map f).mat = (H.map f).mat) : G = H :=
  CategoryTheory.Functor.ext (fun X => Frame.ext (obj X))
    (fun _ _ _ => Hom.ext (by simp [map]))

/-- Pull back in the frame width. -/
def pull (u : Frame F b a) : Frame F r b ⥤ Frame F r a where
  obj x := x.pre u
  map f := ⟨f.mat, by change (u.i ≫ _) ≫ _ = u.i ≫ _; rw [Category.assoc, f.comm]⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

variable {a' b' c' m m' n n' r' : ℕ}

def block (s : Shuffle a b m) (t : Shuffle a' b' m') (x : Frame F a a') (y : Frame F b b') :
    Frame F m m' :=
  ⟨t.block s x.i y.i, by
    obtain ⟨g, hg⟩ := x.split
    obtain ⟨h, hh⟩ := y.split
    exact ⟨s.block t g h, by rw [Shuffle.block_comp, hg, hh, Shuffle.block_id]⟩⟩

/-- Join frames by direct sum, shuffling the rank coordinates by s and
the width coordinates by t. -/
def join (s : Shuffle a b m) (t : Shuffle a' b' m') :
    Frame F a a' × Frame F b b' ⥤ Frame F m m' where
  obj x := block s t x.1 x.2
  map f := ⟨s.block s f.1.mat f.2.mat,
    (Shuffle.block_comp ..).trans (by rw [f.1.comm, f.2.comm]; rfl)⟩
  map_id _ := Hom.ext (s.block_id)
  map_comp _ _ := Hom.ext (Shuffle.block_comp ..).symm

theorem join_pull {d e w : ℕ}
    (s : Shuffle a b m) (t : Shuffle a' b' m') (u : Shuffle d e w)
    (f : Frame F a' d) (g : Frame F b' e) :
    join s t ⋙ pull (block t u f g) = (pull f).prod (pull g) ⋙ join s u :=
  functor_ext (fun _ => Shuffle.block_comp ..) (fun _ => rfl)

theorem join_unit (z : Frame F 0 0) :
    (Prod.sectL _ z) ⋙ join (.last a) (.last b) = 𝟭 _ :=
  functor_ext (fun _ => Shuffle.block_last ..) (fun _ => Shuffle.block_last ..)

theorem join_assoc
    {s : Shuffle a b m} {t : Shuffle m c r} {u : Shuffle b c n} {v : Shuffle a n r}
    {s' : Shuffle a' b' m'} {t' : Shuffle m' c' r'} {u' : Shuffle b' c' n'} {v' : Shuffle a' n' r'}
    (p : Shuffle.Matches s t u v) (q : Shuffle.Matches s' t' u' v') :
    (join (F := F) s s').prod (𝟭 _) ⋙ join t t' =
      prod.associator _ _ _ ⋙ (𝟭 _).prod (join u u') ⋙ join v v' :=
  functor_ext (fun _ => Shuffle.block_assoc q p ..) (fun _ => Shuffle.block_assoc p p ..)

theorem join_point_swap (s : Shuffle a b m) (t : Shuffle a' b' m') (x : Frame F a a') :
    Prod.sectL _ x ⋙ join s.swap t.swap = Prod.sectR x _ ⋙ join s t :=
  functor_ext (fun _ => Shuffle.block_swap ..) (fun _ => Shuffle.block_swap ..)

def shuffleIso (s u : Shuffle a b m) : E F m ≅ E F m where
  hom := s.block u (𝟙 _) (𝟙 _)
  inv := u.block s (𝟙 _) (𝟙 _)
  hom_inv_id := by rw [Shuffle.block_comp]; simp
  inv_hom_id := by rw [Shuffle.block_comp]; simp

def joinIso (s u : Shuffle a b m) (t : Shuffle a' b' m') :
    join (F := F) s t ≅ join u t :=
  NatIso.ofComponents
    (fun _ => iso (shuffleIso s u)
      ((Shuffle.block_comp ..).trans (by rw [Category.comp_id, Category.comp_id]; rfl)))
    (fun _ => Hom.ext <| by
      change s.block s _ _ ≫ s.block u (𝟙 _) (𝟙 _) = s.block u (𝟙 _) (𝟙 _) ≫ u.block u _ _
      rw [Shuffle.block_comp, Shuffle.block_comp]
      simp)

theorem pull_full : pull (r := r) (full F b) = 𝟭 _ :=
  functor_ext (fun _ => Category.id_comp _) (fun _ => rfl)

theorem block_last (x : Frame F a a') (y : Frame F 0 0) :
    block (.last a) (.last a') x y = x :=
  Frame.ext (Shuffle.block_last ..)

end Frame

end BSD.P6.PathMark.Crown.Figure

end OAI.NumberTheory.BirchSwinnertonDyer
