import OAI.Geometry.Skein.SignedDisk.Closure

/-!
Compatible boundary colorings describe noncrossing matchings and their through-strand width.
-/

/-! A `Coloring I` has marks indexed by `I`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace Disk.Matching

variable {I J K : Type}

structure Coloring (I : Type) where
  color : Type
  west : color → List Bool
  east : color → List Bool
  mark : I → color → Bool

namespace Coloring

def reindex (b : Coloring I) (r : J → I) : Coloring J :=
  ⟨_, b.west, b.east, fun j => b.mark (r j)⟩

abbrev erase (b : Coloring I) : Coloring Empty := b.reindex Empty.elim

structure Equivalence (b c : Coloring I) where
  e : b.color ≃ c.color
  west (x) : c.west (e x) = b.west x
  east (x) : c.east (e x) = b.east x
  mark (i x) : c.mark i (e x) = b.mark i x

def Similar (b c : Coloring I) : Prop := Nonempty (Equivalence b c)

variable {a b c : Coloring I}

namespace Equivalence

lemma similar (t : Equivalence b c) : b.Similar c := ⟨t⟩

def refl (b : Coloring I) : Equivalence b b :=
  ⟨.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def trans (t : Equivalence a b) (u : Equivalence b c) : Equivalence a c :=
  ⟨t.e.trans u.e,
    fun _ => (u.west _).trans (t.west _),
    fun _ => (u.east _).trans (t.east _),
    fun _ _ => (u.mark _ _).trans (t.mark _ _)⟩

def symm (t : Equivalence b c) : Equivalence c b :=
  ⟨t.e.symm,
    fun x => by rw [← t.west, Equiv.apply_symm_apply],
    fun x => by rw [← t.east, Equiv.apply_symm_apply],
    fun i x => by rw [← t.mark, Equiv.apply_symm_apply]⟩

def reindex (t : Equivalence b c) (r : J → I) : Equivalence (b.reindex r) (c.reindex r) :=
  ⟨t.e, t.west, t.east, fun i => t.mark (r i)⟩

end Equivalence

namespace Similar

def equivalence (h : Similar b c) : Equivalence b c := Classical.choice h

lemma refl (b : Coloring I) : Similar b b := (Equivalence.refl b).similar

lemma symm (h : Similar b c) : Similar c b := h.equivalence.symm.similar

lemma trans (h : Similar a b) (k : Similar b c) : Similar a c :=
  (h.equivalence.trans k.equivalence).similar

lemma reindex (h : Similar b c) (r : J → I) : Similar (b.reindex r) (c.reindex r) :=
  (h.equivalence.reindex r).similar

lemma erase (h : Similar b c) : Similar b.erase c.erase := h.reindex _

end Similar

/-- The number of feet, without directions. -/
def Width (b : Coloring I) (m n : ℕ) : Prop :=
  (∀ x, (b.west x).length = m) ∧ ∀ x, (b.east x).length = n

lemma Width.to {m n : ℕ} (w : Width b m n) (h : b.Similar c) : Width c m n := by
  let t := h.symm.equivalence
  exact ⟨fun _ => by rw [← t.west, w.left], fun _ => by rw [← t.east, w.right]⟩

/-- No disjoint circle. -/
def InjectiveBoundary (b : Coloring I) : Prop :=
  ∀ ⦃x y⦄, b.west x = b.west y → b.east x = b.east y → x = y

lemma InjectiveBoundary.to (w : InjectiveBoundary b) (h : b.Similar c) : InjectiveBoundary c := by
  let t := h.symm.equivalence
  intro _ _ l r
  exact t.e.injective (w (by rw [t.west, t.west, l]) (by rw [t.east, t.east, r]))

/-- Add a circle and a mark (`none`) on it. -/
def addCircle (b : Coloring I) : Coloring (Option I) where
  color := b.color × Bool
  west x := b.west x.1
  east x := b.east x.1
  mark i x := i.elim x.2 (fun j => b.mark j x.1)

def Equivalence.addCircle (t : Equivalence b c) : Equivalence b.addCircle c.addCircle :=
  ⟨Equiv.prodCongr t.e (.refl _), fun x => t.west x.1, fun x => t.east x.1,
    fun | none, _ => rfl | some i, x => t.mark i x.1⟩

lemma Similar.addCircle (h : Similar b c) : Similar b.addCircle c.addCircle :=
  h.equivalence.addCircle.similar

structure CompatibleColors (b : Coloring I) (c : Coloring J) where
  l : b.color
  r : c.color
  eq : b.east l = c.west r

lemma CompatibleColors.ext {b : Coloring I} {c : Coloring J} {x y : CompatibleColors b c}
    (l : x.l = y.l) (r : x.r = y.r) : x = y := by
  cases x; cases y; cases l; cases r; rfl

/-- Stack at the seam. -/
def stack (b : Coloring I) (c : Coloring J) : Coloring (I ⊕ J) where
  color := CompatibleColors b c
  west x := b.west x.l
  east x := c.east x.r
  mark k x := Sum.elim (fun i => b.mark i x.l) (fun j => c.mark j x.r) k

def horizontal (b : Coloring I) (c : Coloring J) : Coloring (I ⊕ J) where
  color := b.color × c.color
  west x := b.west x.1 ++ c.west x.2
  east x := b.east x.1 ++ c.east x.2
  mark k x := Sum.elim (fun i => b.mark i x.1) (fun j => c.mark j x.2) k

variable {b b' : Coloring I} {c c' : Coloring J}

namespace Equivalence

private def joined (t : Equivalence b b') (u : Equivalence c c') (x : CompatibleColors b c) :
    CompatibleColors b' c' :=
  ⟨t.e x.l, u.e x.r, by rw [t.east, u.west, x.eq]⟩

def stack (t : Equivalence b b') (u : Equivalence c c') :
    Equivalence (b.stack c) (b'.stack c') where
  e := ⟨joined t u, joined t.symm u.symm,
    fun _ => CompatibleColors.ext (t.e.symm_apply_apply _) (u.e.symm_apply_apply _),
    fun _ => CompatibleColors.ext (t.e.apply_symm_apply _) (u.e.apply_symm_apply _)⟩
  west x := t.west x.l
  east x := u.east x.r
  mark
    | .inl i, x => t.mark i x.l
    | .inr j, x => u.mark j x.r

def horizontal (t : Equivalence b b') (u : Equivalence c c') :
    Equivalence (b.horizontal c) (b'.horizontal c') where
  e := Equiv.prodCongr t.e u.e
  west x := congrArg₂ (· ++ ·) (t.west x.1) (u.west x.2)
  east x := congrArg₂ (· ++ ·) (t.east x.1) (u.east x.2)
  mark
    | .inl i, x => t.mark i x.1
    | .inr j, x => u.mark j x.2

end Equivalence

lemma Similar.stack (h : Similar b b') (k : Similar c c') :
    Similar (b.stack c) (b'.stack c') :=
  (h.equivalence.stack k.equivalence).similar

lemma Similar.horizontal (h : Similar b b') (k : Similar c c') :
    Similar (b.horizontal c) (b'.horizontal c') :=
  (h.equivalence.horizontal k.equivalence).similar

end Coloring

structure Pairing (I : Type) where
  name : Type
  west : List name
  east : List name
  mark : I → name

namespace Pairing

def coloring (s : Pairing I) : Coloring I where
  color := s.name → Bool
  west f := s.west.map f
  east f := s.east.map f
  mark i f := f (s.mark i)

section

variable {G : Type} [Group G]

/-- Alternating product. -/
def alternatingProduct : Bool → List G → G
  | _, [] => 1
  | b, x :: xs => (if b then x else x⁻¹) * alternatingProduct (!b) xs

end

/-- Charge conservation for each assignment into a group. -/
def Check (s : Pairing I) (G : Type) [Group G] : Prop :=
  ∀ f : s.name → G, alternatingProduct true (s.west.map f) = alternatingProduct true (s.east.map f)

structure Noncrossing (s : Pairing I) : Prop where
  finite : Finite s.name
  twice [BEq s.name] [LawfulBEq s.name] (a : s.name) : s.west.count a + s.east.count a ≤ 2
  tally : s.Check (Multiplicative ℤ)
  planar : s.Check (Equiv.Perm (Fin 3))

variable (s : Pairing I)

lemma width : s.coloring.Width s.west.length s.east.length :=
  ⟨fun _ => List.length_map _, fun _ => List.length_map _⟩

lemma noncrossing_of [b : BEq s.name] [LawfulBEq s.name] (finite : Finite s.name)
    (twice : ∀ a, s.west.count a + s.east.count a ≤ 2)
    (check : ∀ {G : Type} [Group G], s.Check G) : s.Noncrossing := by
  refine ⟨finite, ?_, check, check⟩
  intro b' lawful
  have : b = b' := by
    have : b.beq = b'.beq := by
      funext x y
      rw [Bool.eq_iff_iff]
      exact (@beq_iff_eq _ b _ _ _).trans (@beq_iff_eq _ b' _ _ _).symm
    cases b; cases b'; cases this; rfl
  subst b'
  exact twice

def reindex (r : J → I) : Pairing J :=
  ⟨s.name, s.west, s.east, fun j => s.mark (r j)⟩

lemma Noncrossing.reindex {s : Pairing I} (h : s.Noncrossing) (r : J → I) :
    (s.reindex r).Noncrossing :=
  ⟨h.finite, @h.twice, h.tally, h.planar⟩

def addCircle : Pairing (Option I) :=
  ⟨Option s.name, s.west.map some, s.east.map some, Option.map s.mark⟩

set_option backward.isDefEq.respectTransparency false in
lemma Check.addCircle {s : Pairing I} {G : Type} [Group G] (h : s.Check G) :
    s.addCircle.Check G := by
  intro f
  simp only [Pairing.addCircle, List.map_map]
  exact h _

private lemma addCircle_count [BEq (Option s.name)] [LawfulBEq (Option s.name)]
    (h : s.Noncrossing) (a : Option s.name) :
    (s.west.map some).count a + (s.east.map some).count a ≤ 2 := by
  classical
  cases a with
  | none =>
    rw [List.count_eq_zero.mpr (by simp), List.count_eq_zero.mpr (by simp)]
    decide
  | some a =>
    rw [List.count_map_of_injective _ _ (Option.some_injective _),
        List.count_map_of_injective _ _ (Option.some_injective _)]
    exact h.twice a

lemma Noncrossing.addCircle {s : Pairing I} (h : s.Noncrossing) : s.addCircle.Noncrossing := by
  have := h.finite
  exact ⟨inferInstanceAs (Finite (Option s.name)), fun {b} {law} => @addCircle_count _ s b law h,
    h.tally.addCircle, h.planar.addCircle⟩

lemma addCircle_similar : s.coloring.addCircle.Similar s.addCircle.coloring := by
  let e : s.coloring.addCircle.color ≃ s.addCircle.coloring.color :=
    ⟨fun x a => a.elim x.2 x.1, fun f => (fun a => f (some a), f none),
      fun _ => rfl, fun _ => funext (by rintro (_|a) <;> rfl)⟩
  exact ⟨⟨e, fun _ => List.map_map, fun _ => List.map_map, by rintro (_|i) x <;> rfl⟩⟩

/-- Through matching, arbitrary marks. -/
abbrev through (n : ℕ) (f : I → Fin n) : Pairing I :=
  ⟨Fin n, List.ofFn id, List.ofFn id, f⟩

lemma noncrossing_through (n : ℕ) (f : I → Fin n) : (through n f).Noncrossing := by
  refine noncrossing_of _ (inferInstanceAs (Finite (Fin n))) ?_ (fun _ => rfl)
  intro a
  have h : (through n f).west.Nodup := List.nodup_ofFn.mpr Function.injective_id
  show (through n f).west.count a + (through n f).west.count a ≤ 2
  rw [h.count]
  split <;> decide

end Pairing

def Coloring.TemperleyLieb (b : Coloring I) : Prop :=
  ∃ s : Pairing I, s.Noncrossing ∧ b.Similar s.coloring

lemma Pairing.Noncrossing.temperleyLieb {s : Pairing I}
    (h : s.Noncrossing) : s.coloring.TemperleyLieb :=
  ⟨s, h, .refl _⟩

namespace Coloring.TemperleyLieb

variable {b c : Coloring I}

lemma «to» (h : TemperleyLieb b) (e : b.Similar c) : TemperleyLieb c :=
  let ⟨s, hs, t⟩ := h; ⟨s, hs, e.symm.trans t⟩

lemma reindex (h : TemperleyLieb b) (r : J → I) : TemperleyLieb (b.reindex r) :=
  let ⟨s, hs, t⟩ := h; ⟨s.reindex r, hs.reindex r, t.reindex r⟩

lemma addCircle (h : TemperleyLieb b) : TemperleyLieb b.addCircle :=
  let ⟨s, hs, t⟩ := h; ⟨s.addCircle, hs.addCircle, t.addCircle.trans s.addCircle_similar⟩

lemma all (h : TemperleyLieb b) (p : Bool) : ∃ x,
    (∀ q ∈ b.west x, q = p) ∧ (∀ q ∈ b.east x, q = p) ∧ ∀ i, b.mark i x = p := by
  obtain ⟨s, _, e⟩ := h
  let t := e.symm.equivalence
  use t.e (fun _ => p)
  erw [t.west, t.east]
  exact ⟨by simp [Pairing.coloring], by simp [Pairing.coloring], fun i => t.mark i _⟩

lemma nonempty (h : TemperleyLieb b) : Nonempty b.color :=
  let ⟨x, _⟩ := h.all true; ⟨x⟩

end Coloring.TemperleyLieb

def Coloring.through (n : ℕ) : Coloring Empty where
  color := Fin n → Bool
  west := List.ofFn
  east := List.ofFn
  mark := Empty.elim

lemma Coloring.temperleyLieb_through (n : ℕ) : TemperleyLieb (through n) := by
  let s : Pairing Empty := .through n Empty.elim
  refine ⟨s, Pairing.noncrossing_through _ _, ⟨.mk (.refl _) ?_ ?_ (fun i => i.elim)⟩⟩ <;>
    intro f <;> exact List.map_ofFn

lemma Coloring.width_through (n : ℕ) : Width (through n) n n :=
  ⟨fun _ => List.length_ofFn, fun _ => List.length_ofFn⟩

lemma Coloring.injectiveBoundary_through (n : ℕ) : InjectiveBoundary (through n) :=
  fun _ _ h _ => List.ofFn_injective h

private lemma Coloring.ofFn_exists {n : ℕ} (l : List Bool) (h : l.length = n) :
    ∃ x : (through n).color, (through n).west x = l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

variable {b : Coloring I}

lemma Coloring.Width.stack_through {m n : ℕ} (h : b.Width m n) :
    ((b.stack (through n)).reindex Sum.inl).Similar b := by
  have bij : Function.Bijective (Coloring.CompatibleColors.l (b := b) (c := through n)) := by
    constructor
    · intro x y e
      exact Coloring.CompatibleColors.ext e (List.ofFn_injective (x.eq.symm.trans (by rw [e]; exact y.eq)))
    · intro l
      let ⟨r, eq⟩ := ofFn_exists _ (h.right l)
      exact ⟨⟨l, r, eq.symm⟩, rfl⟩
  exact ⟨.mk (.ofBijective _ bij) (fun _ => rfl) (fun x => x.eq) (fun _ _ => rfl)⟩

end Disk.Matching

end

end OAI.Geometry.ExoticSphere
