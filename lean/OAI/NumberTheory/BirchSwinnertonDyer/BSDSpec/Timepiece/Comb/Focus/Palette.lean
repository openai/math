module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Countable.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus

open scoped Classical

variable {A B : Type*} [Ring A] [Ring B]

/-- A relation, closed under ring operations. We use it to
stamp the image in an extremal representation of all data that
can be lifted across a palette of coefficients. -/
structure Stamp (A B : Type*) [Ring A] [Ring B] where
  Says : (ℕ → A) → B → Prop
  unique {x y z} : Says x y → Says x z → y = z
  zero : Says (fun _ => 0) 0
  one : Says (fun _ => 1) 1
  add' {x x' y y'} : Says x y → Says x' y' → Says (fun n => x n + x' n) (y + y')
  mul' {x x' y y'} : Says x y → Says x' y' → Says (fun n => x n * x' n) (y * y')
  neg' {x y} : Says x y → Says (fun n => -x n) (-y)

namespace Stamp

variable {s : Stamp A B} {x x' : ℕ → A} {y y' : B}

lemma Says.congr (h : s.Says x y) (he : ∀ n, x n = x' n) : s.Says x' y := by
  rw [← funext he]
  exact h

lemma Says.eq (h : s.Says x y) (h' : s.Says x' y') (he : ∀ n, x n = x' n) : y = y' :=
  s.unique (h.congr he) h'

lemma Says.add (h : s.Says x y) (h' : s.Says x' y') :
    s.Says (fun n => x n + x' n) (y + y') := s.add' h h'

lemma Says.mul (h : s.Says x y) (h' : s.Says x' y') :
    s.Says (fun n => x n * x' n) (y * y') := s.mul' h h'

lemma Says.neg (h : s.Says x y) : s.Says (fun n => -x n) (-y) := s.neg' h

lemma Says.sub (h : s.Says x y) (h' : s.Says x' y') :
    s.Says (fun n => x n - x' n) (y - y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Says.nsmul (h : s.Says x y) (k : ℕ) :
    s.Says (fun n => k • x n) (k • y) := by
  induction k with
  | zero => simpa only [zero_smul] using s.zero
  | succ k ih => simpa only [succ_nsmul] using ih.add h

lemma Says.commute (h : s.Says x y) (h' : s.Says x' y')
    (he : ∀ n, Commute (x n) (x' n)) : Commute y y' :=
  (h.mul h').eq (h'.mul h) he

/-- Joint ring lifting. -/
def ofRing {R : Type*} [Ring R] (eval : ℕ → R →+* A)
    (inj : ∀ {a b}, (∀ n, eval n a = eval n b) → a = b) (ρ : R →+* B) :
    Stamp A B where
  Says x y := ∃ m, (∀ n, eval n m = x n) ∧ ρ m = y
  unique := by
    rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact congrArg _ (inj fun n => (ha n).trans (hb n).symm)
  zero := ⟨0, fun _ => map_zero _, map_zero _⟩
  one := ⟨1, fun _ => map_one _, map_one _⟩
  add' := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun n => by rw [map_add, ha, hb], map_add _ _ _⟩
  mul' := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, fun n => by rw [map_mul, ha, hb], map_mul _ _ _⟩
  neg' := by
    rintro _ _ ⟨a, ha, rfl⟩
    exact ⟨-a, fun n => by rw [map_neg, ha], map_neg _ _⟩

/-! ### Carrying rails along -/

/-- The stamped elements coming from given subrings. -/
def range (s : Stamp A B) (R : ℕ → Subring A) : Subring B where
  carrier := {y | ∃ x, (∀ n, x n ∈ R n) ∧ s.Says x y}
  zero_mem' := ⟨_, fun _ => zero_mem _, s.zero⟩
  one_mem' := ⟨_, fun _ => one_mem _, s.one⟩
  add_mem' := by
    rintro _ _ ⟨_, h, k⟩ ⟨_, h', k'⟩
    exact ⟨_, fun n => add_mem (h n) (h' n), k.add k'⟩
  mul_mem' := by
    rintro _ _ ⟨_, h, k⟩ ⟨_, h', k'⟩
    exact ⟨_, fun n => mul_mem (h n) (h' n), k.mul k'⟩
  neg_mem' := by
    rintro _ ⟨_, h, k⟩
    exact ⟨_, fun n => neg_mem (h n), k.neg⟩

/-- A family of rails whose supporting rings are in scope
can be transported. -/
lemma rail (s : Stamp A B)
    (X : ℕ → Rail A) (R : ℕ → Subring A) (c : ℝ)
    (scale : ∀ n, (X n).scale = c)
    (mem : ∀ n m a, (X n).high m a ∈ R n)
    (binary : ∀ n, (X n).Binary (R n))
    (lift : ∀ z : ℕ → A, (∀ n, z n ∈ R n) → ∃ b, s.Says z b) :
    ∃ Y : Rail B, Y.scale = c ∧ (∀ m a, Y.high m a ∈ s.range R) ∧
      Y.Binary (s.range R) ∧
      ∀ m a, s.Says (fun n => (X n).high m a) (Y.high m a) := by
  choose H h using fun m a => lift _ (fun n => mem n m a)
  let Y : Rail B :=
    { scale := c
      pos := scale 0 ▸ (X 0).pos
      high := H
      high_mul m a b := ((h m a).mul (h m b)).eq (h m _) (fun n => (X n).high_mul ..)
      high_start m := (h m _).eq s.one (fun n => by rw [← scale n]; exact (X n).high_start _)
      high_stop m := (h m _).eq s.zero (fun n => by rw [← scale n]; exact (X n).high_stop _) }
  refine ⟨Y, rfl, fun m a => ⟨_, fun n => mem n m a, h m a⟩, ?_, h⟩
  intro m k i hi a b p q
  have part (u v) : s.Says (fun n => (X n).part m u v) (Y.part m u v) := (h ..).sub (h ..)
  have local_witness (n : ℕ) : ∃ x ∈ R n, ∃ y ∈ R n,
      x * y = (X n).part m a ((a + b) / 2) ∧ y * x = (X n).part m ((a + b) / 2) b := by
    have hh := binary n m k i hi
    rw [scale n] at hh
    exact hh
  choose x hx hy using local_witness
  choose y hy eqs using hy
  obtain ⟨x', sx⟩ := lift _ hx
  obtain ⟨y', sy⟩ := lift _ hy
  exact ⟨x', ⟨_, hx, sx⟩, y', ⟨_, hy, sy⟩,
    (sx.mul sy).eq (part ..) (fun n => (eqs n).1),
    (sy.mul sx).eq (part ..) (fun n => (eqs n).2)⟩

end Stamp

/-- The early axes together with a supply of fresh pairs. -/
structure Layout (G : Grid A) (E : Type) where
  axes : E ⊕ (ℕ × Bool) ↪ G.Axis
  kind : E → G.Kind

namespace Layout

open Function Function.Embedding

variable {G : Grid A} {E : Type} (L : Layout G E)

def early : G.Frame E :=
  ⟨inl.trans L.axes, L.kind⟩

def extra (n : ℕ) : Bool ↪ G.Axis :=
  ⟨fun b => L.axes (.inr (n, b)), fun _ _ h => by simpa using L.axes.injective h⟩

def late (k : G.Kind) (n : ℕ) : G.Frame Bool :=
  ⟨L.extra n, fun _ => k⟩

def frame (k : G.Kind) (n : ℕ) : G.Frame (E ⊕ Bool) :=
  let e : Bool ↪ ℕ × Bool := ⟨fun b => (n, b), fun _ _ h => by simpa using h⟩
  ⟨(sumMap (Embedding.refl _) e).trans L.axes, Sum.elim L.kind (fun _ => k)⟩

lemma along_inl (k : G.Kind) (n : ℕ) : (L.frame k n).along inl = L.early := rfl
lemma along_inr (k : G.Kind) (n : ℕ) : (L.frame k n).along inr = L.late k n := rfl

lemma kind_frame (k : G.Kind) (n : ℕ) :
    (L.frame k n).kind = Sum.elim L.kind (fun _ => k) := rfl

def guard (n : ℕ) : Subring A := G.reg (Finset.univ.map (L.extra n))

lemma frame_disjoint [Fintype E] (k : G.Kind) {m n : ℕ} (h : m < n) :
    Disjoint (Finset.univ.map (L.extra m))
      (Finset.univ.map (L.frame k n).axis) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨j, -, eq⟩ := Finset.mem_map.mp hi'
  cases j with
  | inl a =>
    change L.axes (.inl a) = L.axes (.inr (m, b)) at eq
    cases L.axes.injective eq
  | inr c =>
    change L.axes (.inr (n, c)) = L.axes (.inr (m, b)) at eq
    cases L.axes.injective eq
    exact lt_irrefl _ h

/-- The palette ring. -/
def palette : Subring (ℕ → A) where
  carrier := { x | ∀ n m, m < n → x n ∈ Subring.centralizer (L.guard m : Set A) }
  zero_mem' := fun _ _ _ => zero_mem _
  one_mem' := fun _ _ _ => one_mem _
  add_mem' hx hy n m h := add_mem (hx n m h) (hy n m h)
  mul_mem' hx hy n m h := mul_mem (hx n m h) (hy n m h)
  neg_mem' hx n m h := neg_mem (hx n m h)

/-- Read one coefficient. -/
def read (n : ℕ) : L.palette →+* A :=
  (Pi.evalRingHom _ n).comp L.palette.subtype

lemma read_inj {x y : L.palette} (h : ∀ n, L.read n x = L.read n y) : x = y :=
  Subtype.ext (funext h)

/-- Forget the first fresh pair. -/
def shift : L.palette →+* L.palette where
  toFun x := ⟨fun n => x.val (n + 1),
    fun n m h => x.property (n + 1) m (lt_trans h (Nat.lt_succ_self _))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma read_shift (n : ℕ) (x : L.palette) :
    L.read n (L.shift x) = L.read (n + 1) x := rfl

/-- Fixed elements, i.e. constant sequences. -/
def base : Subring L.palette := L.shift.eqLocus (RingHom.id _)

/-- A subring centralizing the shift. -/
def rear : Subring L.palette :=
  Subring.centralizer (Set.range L.shift)

lemma mem_rear_of (x : L.palette)
    (h : ∀ n y, (∀ z ∈ L.guard n, Commute z y) → Commute y (L.read n x)) :
    x ∈ L.rear := by
  rintro _ ⟨a, rfl⟩
  refine L.read_inj fun n => ?_
  rw [map_mul, map_mul, read_shift]
  exact h n _ (a.property (n + 1) n (Nat.lt_succ_self n))

lemma mem_palette_of [Fintype E] (k : G.Kind) (x : ℕ → A)
    (h : ∀ n y,
      (∀ z ∈ G.reg (Finset.univ.map (L.frame k n).axis), Commute y z) →
      Commute y (x n)) :
    x ∈ L.palette :=
  fun n _ lt y hy => h n y fun z hz => G.commute (L.frame_disjoint k lt) y hy z hz

def stamp (ρ : L.palette →+* B) : Stamp A B :=
  .ofRing L.read L.read_inj ρ

lemma stamp_exists (ρ : L.palette →+* B) (x : ℕ → A) (hx : x ∈ L.palette) :
    ∃ y, (L.stamp ρ).Says x y :=
  ⟨_, ⟨⟨x, hx⟩, fun _ => rfl, rfl⟩⟩

/-- Install fresh axes next to a prescribed configuration. -/
lemma exists_extend {I K : Type} [Fintype I] [Fintype K]
    (F : G.Frame I) (kind : K → G.Kind) :
    ∃ L : Layout G (I ⊕ K),
      L.early.along inl = F ∧ (∀ k, L.kind (.inr k) = kind k) := by
  have := G.infinite
  have him : ((Set.range F.axis)ᶜ : Set G.Axis).Infinite := (Set.finite_range _).infinite_compl
  have : Infinite ((Set.range F.axis)ᶜ : Set G.Axis) := him.to_subtype
  let e : K ⊕ (ℕ × Bool) ↪ ((Set.range F.axis)ᶜ : Set G.Axis) :=
    (nonempty_embedding_nat _).some.trans (Infinite.natEmbedding _)
  let f : I ⊕ (K ⊕ (ℕ × Bool)) → G.Axis := Sum.elim F.axis (fun k => e k)
  have hf : Injective f := by
    rintro (i | k) (j | l) h
    · exact congrArg _ (F.axis.injective h)
    · exact ((e l).property ⟨i, h⟩).elim
    · exact ((e k).property ⟨j, h.symm⟩).elim
    · exact congrArg _ (e.injective (Subtype.ext h))
  let ax := (Equiv.sumAssoc I K (ℕ × Bool)).toEmbedding.trans ⟨f, hf⟩
  exact ⟨⟨ax, Sum.elim F.kind kind⟩, rfl, fun _ => rfl⟩

lemma tracks [Fintype E] (ρ : L.palette →+* B) (k : G.Kind) :
    ∃ (t : E ⊕ Bool → Rail B) (S : E ⊕ Bool → Subring B),
      (∀ i, (t i).scale = G.size ((L.frame k 0).kind i)) ∧
      (∀ i m a, (t i).high m a ∈ S i) ∧
      (∀ i, (t i).Binary (S i)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, Commute x y) ∧
      ∀ i m a, (L.stamp ρ).Says
        (fun n => ((L.frame k n).track i).high m a) ((t i).high m a) := by
  let F := L.frame k
  let R i n := G.reg {(F n).axis i}
  have lift (i) (z : ℕ → A) (hz : ∀ n, z n ∈ R i n) : ∃ b, (L.stamp ρ).Says z b := by
    apply L.stamp_exists
    apply L.mem_palette_of k
    refine fun n _ h => h _ (G.mono ?_ (hz n))
    exact Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  choose t scale mem bin h using fun i =>
    Stamp.rail (L.stamp ρ) (fun n => (F n).track i) (R i) (G.size ((F 0).kind i))
      (fun _ => G.scale_rail ..) (fun _ => G.high_mem _ _) (fun _ => G.binary _ _) (lift i)
  refine ⟨_, _, scale, mem, bin, ?_, h⟩
  rintro i j ne _ ⟨_, hx, sx⟩ _ ⟨_, hy, sy⟩
  refine sx.commute sy (fun n => G.commute ?_ _ (hx n) _ (hy n))
  simpa using (F n).axis.injective.ne ne

end Layout

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus
