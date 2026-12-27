module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Series

/-!
Clipping cells; coefficient maps; restricting spectator cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

variable {I J K : Type} {A B : Type*} [Ring A] [Ring B]

namespace LM

/-- Predicate that a matrix is diagonal. -/
def Diagonal (M : LM I A) : Prop := ∀ i j, i ≠ j → M.entry i j = 0

lemma diagonal_diagonal (f : Cell I → A) : (diagonal f).Diagonal :=
  fun i j h => by simp [entry_diagonal, h]

lemma Diagonal.eq {M : LM I A} (h : M.Diagonal) :
    M = diagonal (fun i => M.entry i i) := by
  ext i j
  rw [entry_diagonal]
  split
  · subst j; rfl
  · exact h _ _ ‹_›

lemma Diagonal.ext {M N : LM I A} (h : M.Diagonal) (k : N.Diagonal)
    (e : ∀ i, M.entry i i = N.entry i i) : M = N :=
  h.eq.trans ((congrArg diagonal (funext e)).trans k.eq.symm)

lemma Diagonal.mul_entry {M : LM I A} (h : M.Diagonal) (N : LM I A) (i j) :
    (M * N).entry i j = M.entry i i * N.entry i j := by
  conv_lhs => rw [h.eq, entry_diagonal_mul]

lemma Diagonal.entry_mul {M : LM I A} (h : M.Diagonal) (N : LM I A) (i j) :
    (N * M).entry i j = N.entry i j * M.entry j j := by
  conv_lhs => rw [h.eq, entry_mul_diagonal]

lemma Diagonal.onAxes {M : LM I A} (h : M.Diagonal) (e : I ↪ J) :
    (onAxes e M).Diagonal := by
  rw [h.eq, onAxes_diagonal]
  apply diagonal_diagonal


/-- Projection to a set of cells. -/
def crop (s : Set (Cell I)) : LM I A :=
  diagonal (fun i => if i ∈ s then 1 else 0)

/-- Projection to one cell. -/
def delta (m : Cell I) : LM I A := crop {m}

lemma diagonal_crop (s : Set (Cell I)) : (crop s : LM I A).Diagonal := diagonal_diagonal _

@[simp] lemma entry_crop_same (s : Set (Cell I)) (i) :
    (crop s : LM I A).entry i i = if i ∈ s then 1 else 0 := entry_diagonal_same ..

lemma entry_crop_mul (s : Set (Cell I)) (M : LM I A) (i j) :
    (crop s * M).entry i j = if i ∈ s then M.entry i j else 0 := by
  rw [crop, entry_diagonal_mul]; split <;> simp

lemma entry_mul_crop (M : LM I A) (s : Set (Cell I)) (i j) :
    (M * crop s).entry i j = if j ∈ s then M.entry i j else 0 := by
  rw [crop, entry_mul_diagonal]; split <;> simp

lemma diagonal_delta (m : Cell I) : (delta m : LM I A).Diagonal := diagonal_crop _

@[simp] lemma entry_delta_same (m : Cell I) (i) :
    (delta m : LM I A).entry i i = if i = m then 1 else 0 := by simp [delta]

lemma entry_delta_mul (m : Cell I) (M : LM I A) (i j) :
    (delta m * M).entry i j = if i = m then M.entry i j else 0 := by
  simp [delta, entry_crop_mul]

lemma entry_mul_delta (M : LM I A) (m : Cell I) (i j) :
    (M * delta m).entry i j = if j = m then M.entry i j else 0 := by
  simp [delta, entry_mul_crop]


section
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def
variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

lemma Diagonal.act_apply {M : LM I (End X)} (h : M.Diagonal) (x : Series I X) (i) :
    M.act x i = ap (End.coeHom (M.entry i i)) (x i) := by
  conv_lhs => rw [h.eq, act_diagonal]

@[simp] lemma act_crop (s : Set (Cell I)) (x : Series I X) (i) :
    (crop s).act x i = if i ∈ s then x i else 0 := by
  rw [crop, act_diagonal]
  split <;> simp

lemma act_delta (m : Cell I) (x : Series I X) :
    (delta m).act x = Series.single m (x m) := by
  ext i
  by_cases h : i = m <;> simp [delta, h]
end

/-! ### Maps of coefficients -/

/-- Sending entries along an additive map. -/
def map (M : LM I A) (f : A →+ B) : LM I B :=
  Proper.matrix (f := fun i j => f (M.entry i j))
    (M.proper.mono (fun _ _ => mt (fun h => by rw [h, map_zero])))

@[simp] lemma entry_map (M : LM I A) (f : A →+ B) (i j) :
    (M.map f).entry i j = f (M.entry i j) := rfl

def mapAdd (f : A →+ B) : LM I A →+ LM I B where
  toFun M := M.map f
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma mapAdd_apply (f : A →+ B) (M : LM I A) : mapAdd f M = M.map f := rfl


lemma map_diagonal (g : Cell I → A) (f : A →+ B) :
    (diagonal g).map f = diagonal (fun i => f (g i)) := by
  ext i j
  by_cases h : i = j <;> simp [entry_diagonal, h]

lemma map_onAxes (e : I ↪ J) (M : LM I A) (f : A →+ B) :
    (onAxes e M).map f = onAxes e (M.map f) := by
  ext i j
  by_cases h : Off e i j <;> simp [entry_onAxes, h]

lemma map_mul_of (M N : LM I A) (f : A →+ B)
    (h : ∀ i k j, f (M.entry i k * N.entry k j) = f (M.entry i k) * f (N.entry k j)) :
    (M * N).map f = M.map f * N.map f := by
  ext i j
  rw [entry_map, entry_mul, entry_mul, map_finsum _ (M.mul_finite N i j)]
  exact finsum_congr (fun k => h i k j)

lemma map_one_of (f : A →+ B) (h : f 1 = 1) :
    (1 : LM I A).map f = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [entry_one, hij, h]

def mapRing (f : A →+* B) : LM I A →+* LM I B where
  __ := mapAdd f.toAddMonoidHom
  map_one' := map_one_of _ (map_one f)
  map_mul' _ _ := map_mul_of _ _ _ (fun _ _ _ => map_mul f _ _)

lemma mapRing_apply (f : A →+* B) (M : LM I A) :
    mapRing f M = M.map f.toAddMonoidHom := rfl

@[simp] lemma entry_mapRing (f : A →+* B) (M : LM I A) (i j) :
    (mapRing f M).entry i j = f (M.entry i j) := rfl


lemma map_injective {f : A →+ B} (hf : Injective f) :
    Injective (fun M : LM I A => M.map f) := by
  intro M N e
  exact ext (fun i j => hf (congrArg (fun x => x.entry i j) e))

lemma mapRing_onAxes (e : I ↪ J) (M : LM I A) (f : A →+* B) :
    mapRing f (onAxes e M) = onAxes e (mapRing f M) :=
  map_onAxes ..

lemma mapRing_diagonal (g : Cell I → A) (f : A →+* B) :
    mapRing f (diagonal g) = diagonal (fun i => f (g i)) :=
  map_diagonal g f.toAddMonoidHom

@[simp] lemma mapRing_crop (s : Set (Cell I)) (f : A →+* B) :
    mapRing f (crop s) = crop s := by
  unfold crop
  rw [mapRing_diagonal]
  congr
  funext i
  split <;> simp

@[simp] lemma mapRing_delta (m : Cell I) (f : A →+* B) :
    mapRing f (delta m) = delta m :=
  mapRing_crop ..

@[simp] lemma entry_nsmul (M : LM I A) (n : ℕ) (i j) :
    (n • M).entry i j = n • M.entry i j :=
  map_nsmul (entryAdd i j) ..

@[simp] lemma entry_zsmul (M : LM I A) (n : ℤ) (i j) :
    (n • M).entry i j = n • M.entry i j :=
  map_zsmul (entryAdd i j) ..


lemma natCast_eq_zero (n : ℕ) (hn : (n : A) = 0) : (n : LM I A) = 0 := by
  rw [← map_natCast (diagonal (A := A) (I := I))]
  have : (n : Cell I → A) = 0 := by ext; simp [hn]
  rw [this, map_zero]

/-- Restrict to rows and columns with given spectator coordinates. -/
def block (M : LM J A) (e : I ↪ J) (x y : Cell J) : LM I A :=
  Proper.matrix (f := fun i j => M.entry (plug e x i) (plug e y j)) (M.proper.block e x y)

@[simp] lemma entry_block (M : LM J A) (e : I ↪ J) (x y : Cell J) (i j) :
    (M.block e x y).entry i j = M.entry (plug e x i) (plug e y j) := rfl

def blockAdd (e : I ↪ J) (x y : Cell J) : LM J A →+ LM I A where
  toFun M := M.block e x y
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma blockAdd_apply (M : LM J A) (e : I ↪ J) (x y : Cell J) :
    blockAdd e x y M = M.block e x y := rfl

lemma block_onAxes (e : I ↪ J) (x y : Cell J) (M : LM I A) :
    (onAxes e M).block e x y = if Off e x y then M else 0 := by
  ext i j
  by_cases h : Off e x y <;> simp [h, entry_onAxes]

end LM

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
