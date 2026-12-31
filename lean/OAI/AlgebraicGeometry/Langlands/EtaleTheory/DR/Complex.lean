module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Maps
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.ULift

/-! # De Rham complexes (including stupid truncations) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open Forms

/-- Interval: at least lo, up to an upper cut. -/
structure Band where
  lo : ℕ
  sees : ℕ → Prop
  mono {i j : ℕ} : i ≤ j → sees j → sees i

def tail (n : ℕ) : Band := ⟨n,fun _ => True,fun _ h => h⟩
abbrev full := tail 0

def short (a b : ℕ) : Band := ⟨a,(· < b),fun h => lt_of_le_of_lt h⟩
abbrev head := short 0
abbrev spot (n : ℕ) := short n (n+1)

variable {I J L : Band} {i j k : ℕ}

instance : Preorder Band where
  le I J := I.lo ≤ J.lo ∧ ∀ i, I.sees i → J.sees i
  le_refl _ := ⟨le_rfl,fun _ h => h⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun i hi => k.2 i (h.2 i hi)⟩

lemma tail_le {a b} (h : a ≤ b) : tail a ≤ tail b := ⟨h,fun _ h => h⟩
lemma head_le {a b} (h : a ≤ b) : head a ≤ head b :=
  ⟨le_rfl,fun _ h' => lt_of_lt_of_le h' h⟩

lemma head_full (d : ℕ) : head d ≤ full := ⟨le_rfl,fun _ _ => trivial⟩
lemma full_tail (d : ℕ) : full ≤ tail d := tail_le (Nat.zero_le _)

/-- Cuts allowing multiplication. -/
structure Sends (I J L : Band) : Prop where
  lo : L.lo ≤ I.lo + J.lo
  left {i j : ℕ} : J.lo ≤ j → L.sees (i+j) → I.sees i
  right {i j : ℕ} : I.lo ≤ i → L.sees (i+j) → J.sees j

lemma Sends.swap (s : Sends I J L) : Sends J I L :=
  ⟨Nat.add_comm I.lo J.lo ▸ s.lo,
    fun h k => s.right h (Nat.add_comm .. ▸ k), fun h k => s.left h (Nat.add_comm .. ▸ k)⟩

lemma self (I) : Sends I I I :=
  ⟨by omega, fun _ => I.mono (by omega), fun _ => I.mono (by omega)⟩

lemma acts (I) : Sends full I I :=
  ⟨by omega, fun _ _ => trivial, fun _ => I.mono (by omega)⟩

lemma tails {a b c : ℕ} (h : c ≤ a + b) : Sends (tail a) (tail b) (tail c) :=
  ⟨h,fun _ _ => trivial,fun _ _ => trivial⟩

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {f : R →+* A} {g : S →+* B}

open Classical in
def term (I : Band) (f : R →+* A) (i : ℕ) : Submodule A (Forms f) :=
  if I.lo ≤ i ∧ I.sees i then grade f i else ⊥

def piece (I : Band) (f : R →+* A) (i : ℕ) : Ab := .of (ULift (term I f i))

def val : piece I f i →+ Forms f where
  toFun x := x.down.val
  map_zero' := rfl
  map_add' _ _ := rfl

lemma val_inj : Function.Injective (val (I:=I) (f:=f) (i:=i)) :=
  fun _ _ h => ULift.ext _ _ (Subtype.ext h)

lemma graded (x : piece I f i) : val x ∈ grade f i := by
  have h : term I f i ≤ grade f i := by unfold term; split <;> simp
  exact h x.down.prop

lemma active {x : piece I f i} (hx : x ≠ 0) : I.lo ≤ i ∧ I.sees i := by
  by_contra hn
  apply hx
  have : val x ∈ term I f i := x.down.prop
  rw [term, ite_eq_right hn] at this
  exact val_inj this

lemma val_ext {x y : piece I f i} (h : I.sees i → val x = val y) : x = y := by
  by_contra hn
  exact hn (val_inj (h (active (sub_ne_zero.mpr hn)).2))

open Classical in
def put (I : Band) (i : ℕ) (x : Forms f) (hx : x ∈ grade f i)
    (hl : x ≠ 0 → I.lo ≤ i) : piece I f i :=
  if h : I.sees i then
    ⟨x, by
      by_cases hz : x = 0
      · simp [hz]
      rw [term, ite_eq_left ⟨hl hz, h⟩]; exact hx⟩
  else 0

lemma val_put (x : Forms f) (hx hl) (h : I.sees i) : val (put I i x hx hl) = x := by
  erw [put, dite_eq_left h]; rfl

lemma range_val (hl : I.lo ≤ i) (h : I.sees i)
    (x : Forms f) (hx : x ∈ grade f i) :
    ∃ y : piece I f i, val y = x :=
  ⟨_,val_put x hx (fun _ => hl) h⟩

def putHom {M : Type*} [AddCommGroup M] (I : Band) (i : ℕ)
    (p : M →+ Forms f) (hp : ∀ x, p x ∈ grade f i)
    (hl : ∀ x, p x ≠ 0 → I.lo ≤ i) : M →+ piece I f i where
  toFun x := put I i (p x) (hp x) (hl x)
  map_zero' := val_ext fun h => by rw [val_put _ _ _ h, map_zero, map_zero]
  map_add' _ _ := val_ext fun h => by
    rw [val_put _ _ _ h, map_add, map_add, val_put _ _ _ h, val_put _ _ _ h]

lemma val_putHom {M : Type*} [AddCommGroup M] (h : I.sees i)
    (p : M →+ Forms f) (hp hl) (x) : val (putHom I i p hp hl x) = p x :=
  val_put _ (hp x) (hl x) h

def diff (I : Band) (f : R →+* A) (i : ℕ) : piece I f i →+ piece I f (i+1) :=
  putHom _ _ ((d f).comp val) (fun x => d_mem (graded x))
    (fun _ h => (active (ne_zero_of_map h)).1.trans (Nat.le_succ _))

lemma val_diff (x : piece I f i) (h : I.sees (i+1)) :
    val (diff I f i x) = d f (val x) :=
  by rw [diff, val_putHom h]; rfl

abbrev complex (I : Band) (f : R →+* A) : Cx where
  X := piece I f
  d := diff I f
  d_d _ x := val_ext fun h => by
    rw [val_diff _ h, val_diff _ (I.mono (Nat.le_succ _) h), d_d, map_zero]

lemma val_d (x : (complex I f).X i) (h : I.sees (i+1)) :
    val ((complex I f).d i x) = d f (val x) := val_diff x h

variable {σ : A →+* B}

def migrate (l : J ≤ I) (h : Allows f g σ) (i : ℕ) : piece I f i →+ piece J g i :=
  putHom _ _ ((map σ h).toAddMonoidHom.comp val) (fun x => map_mem σ h (graded x))
    (fun _ hx => l.1.trans (active (ne_zero_of_map hx)).1)

lemma val_migrate (l : J ≤ I) (h : Allows f g σ) (x : piece I f i) (w : J.sees i) :
    val (migrate l h i x) = map σ h (val x) := by
  rw [migrate, val_putHom w]; rfl

def transition (l : J ≤ I) (h : Allows f g σ) :
    (complex I f).Hom (complex J g) where
  f := migrate l h
  comm i x := val_ext fun w => by
    rw [val_d _ w, val_migrate _ _ _ w,
      val_migrate _ _ _ (J.mono (Nat.le_succ i) w), val_d _ (l.2 _ w), map_d]

lemma val_transition (l : J ≤ I) (h : Allows f g σ) (x : piece I f i) (w : J.sees i) :
    val ((transition l h).f i x) = map σ h (val x) := val_migrate l h x w

def mul (s : Sends I J L) (e : i+j=k) (x : piece I f i) (y : piece J f j) :
    piece L f k :=
  put L k (val x * val y)
    (e ▸ mul_mem_grade (graded x) (graded y))
    (fun h => e ▸ s.lo.trans (Nat.add_le_add
      (active (ne_zero_of_map (left_ne_zero_of_mul h))).1
      (active (ne_zero_of_map (right_ne_zero_of_mul h))).1))

lemma val_mul (s : Sends I J L) (e : i+j=k) (x : piece I f i) (y : piece J f j)
    (h : L.sees k) : val (mul s e x y) = val x * val y := by rw [mul, val_put _ _ _ h]

def mulHom (s : Sends I J L) (f : R →+* A) (e : i+j=k) :
    piece I f i →+ piece J f j →+ piece L f k :=
  bi (mul s e) (fun _ _ _ => val_ext fun h => by simp [val_mul _ _ _ _ h, add_mul])
    (fun _ _ _ => val_ext fun h => by simp [val_mul _ _ _ _ h, mul_add])

lemma val_mulHom (s : Sends I J L) (e : i+j=k) (x : piece I f i) (y : piece J f j)
    (h : L.sees k) : val (mulHom s f e x y) = val x * val y := val_mul s e x y h

def prod (s : Sends I J L) (f : R →+* A) :
    (complex I f).Pair (complex J f) (complex L f) where
  cup := mulHom s f
  d_cup {i j k} e x y := by
    subst k
    by_cases hx : x = 0
    · subst x; simp
    by_cases hy : y = 0
    · subst y; simp
    refine val_ext fun h => ?_
    rw [val_d _ h, val_mulHom _ _ _ _ (L.mono (Nat.le_succ _) h), map_add, map_zsmul,
      val_mulHom _ _ _ _ h, val_mulHom _ _ _ _ h,
      val_d x (s.left (active hy).1 (L.mono (by omega) h)),
      val_d y (s.right (active hx).1 h), d_mul (graded x)]
    rfl

lemma val_prod (s : Sends I J L) (e : i+j=k) (x : (complex I f).X i)
    (y : (complex J f).X j) (h : L.sees k) :
    val ((prod s f).cup e x y) = val x * val y := val_mul s e x y h

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
