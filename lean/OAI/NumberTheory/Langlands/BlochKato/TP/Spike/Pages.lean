module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Volume

/-!
# The mixed bound uses only finitary PP operations

This file spells out a linear PP presentation over the three inputs (two lines
and the seam). Then we transfer pair seam and mixed bounds along PP comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Script

namespace Pages

variable {K : Type} [CommRing K] {V : Type} {l r : Lens V}
variable {X : Type} [AddCommGroup X]

/-- Pack two copies of the mixed column tensor and an error pair.
One copy is for row constraints and the other for column constraints. -/
abbrev Idx (l r : Lens V) := Bool × Option (r.Index ⊕ l.Index)

def Arity : Idx l r → Type
  | (_, none) => Unit
  | (_, some (.inl _)) => l.Index
  | (_, some (.inr _)) => r.Index

instance (i : Idx l r) : Finite (Arity i) :=
  match i with
  | (_, none) => inferInstanceAs (Finite Unit)
  | (_, some (.inl _)) => inferInstanceAs (Finite l.Index)
  | (_, some (.inr _)) => inferInstanceAs (Finite r.Index)

def parts (z : Set X) (a : Set (l.Index → X)) (b : Set (r.Index → X)) :
    (i : Idx l r) → Set (Arity i → X)
  | (_, none) => solo z
  | (_, some (.inl _)) => a
  | (_, some (.inr _)) => b

abbrev Coord (l r : Lens V) := Σ i : Idx l r, Arity i

abbrev err (x : Coord l r → X) (j : Bool) := x ⟨(j, none), ()⟩

abbrev lhs (x : Coord l r → X) (j : Bool) (i : l.Index) (k : r.Index) :=
  x ⟨(j, some (.inl k)), i⟩

abbrev rhs (x : Coord l r → X) (j : Bool) (i : l.Index) (k : r.Index) :=
  x ⟨(j, some (.inr i)), k⟩

variable (K l r) in
def eqn : Pen K (Coord l r) (Bool × l.Index × r.Index) where
  write x t := lhs x t.1 t.2.1 t.2.2 - rhs x t.1 t.2.1 t.2.2
  natural := by intros; rw [map_sub]

set_option backward.isDefEq.respectTransparency.types false in
variable (K) in
def output (m : Pattern l r) : Pen K (Coord l r) Bool where
  write x i := err x i + m.apply (lhs x) i
  natural := by intros; simp [Pattern.apply, lhs, err]

def entries (a : Bool → l.Index → r.Index → X) (e : Bool → X) : Coord l r → X
  | ⟨(j, none), _⟩ => e j
  | ⟨(j, some (.inl k)), i⟩ => a j i k
  | ⟨(j, some (.inr i)), k⟩ => a j i k

variable (K) in
theorem upTo [Module K X] (m : Pattern l r) (z : Set X)
    (a : Set (l.Index → X)) (b : Set (r.Index → X)) :
    {y | m.upTo z a b y} =
    (output K m).write '' (eqn K l r).kernel (bundleSet (parts z a b)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨u, ha, hb, rfl⟩, hz⟩
    refine ⟨entries u (y - m.apply u), ⟨?_, ?_⟩, ?_⟩

    · rintro ⟨j, _|k|i⟩
      · exact hz j
      · exact ha j k
      · exact hb j i
    · funext t
      exact sub_self (u t.1 t.2.1 t.2.2)
    · funext i
      exact sub_add_cancel (y i) (m.apply u i)
  · rintro ⟨x, ⟨h, e⟩, rfl⟩
    refine ⟨_, ⟨lhs x, fun j k => h (j, some (.inl k)), ?_, rfl⟩, ?_⟩
    · intro j i
      have he : lhs x j i = rhs x j i := funext fun k =>
        sub_eq_zero.mp (congrFun e (j, i, k))
      rw [he]
      exact h (j, some (.inr i))
    · intro i
      change err x i + _ - _ ∈ z
      rw [add_sub_cancel_right]
      exact h (i, none)

end Pages

variable {K : Type} [CommRing K] {V I : Type}
variable {X : Type} [AddCommGroup X] [Module K X]
variable {Y : Type} [AddCommGroup Y] [Module K Y]

variable (K) in
lemma pi_repr (s : I → Set X) :
    {x | ∀ i, x i ∈ s i} =
    (Pen.select K (fun i => (⟨i, ()⟩ : Σ _ : I, Unit))).write ''
      bundleSet (fun i => solo (s i)) := by
  ext x
  constructor
  · exact fun h => ⟨fun i => x i.1, fun i => h i, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact fun i => hy i

namespace Bridge

variable {c : Carpet K X} {d : Carpet K Y} {f : ℝ} {b : Bridge c d f}

lemma pi [Finite I] {s : I → Set X} {t : I → Set Y}
    (h : ∀ i, b.Rel (solo (s i)) (solo (t i))) :
    b.Rel {x | ∀ i, x i ∈ s i} {y | ∀ i, y i ∈ t i} := by
  rw [pi_repr K, pi_repr K]
  exact (b.bund h).image _

lemma upTo {l r : Lens V} (m : Pattern l r)
    {z : Set X} {z' : Set Y}
    {L : Set (l.Index → X)} {L' : Set (l.Index → Y)}
    {R : Set (r.Index → X)} {R' : Set (r.Index → Y)}
    (hz : b.Rel (solo z) (solo z')) (hl : b.Rel L L') (hr : b.Rel R R') :
    b.Rel {y | m.upTo z L R y} {y | m.upTo z' L' R' y} := by
  rw [Pages.upTo K, Pages.upTo K]
  apply Rel.image
  apply Rel.kernel
  apply bund
  rintro ⟨_, _|_|_⟩
  · exact hz
  · exact hl
  · exact hr

lemma within {l r : Lens V} {m : Pattern l r}
    {z : Set X} {z' : Set Y}
    {L : Set (l.Index → X)} {L' : Set (l.Index → Y)}
    {R : Set (r.Index → X)} {R' : Set (r.Index → Y)} {a : ℝ}
    (hf : 0 ≤ f)
    (hz : b.Rel (solo z) (solo z')) (hl : b.Rel L L') (hr : b.Rel R R')
    (h : m.Within c.rank z L R a) :
    m.Within d.rank z' L' R' (a * f) := by
  have h₂ : b.Rel {x : Bool → X | ∀ i, x i ∈ z} {y | ∀ i, y i ∈ z'} := pi fun _ => hz
  erw [Pattern.Within, (upTo m hz hl hr).rank, h₂.rank, ← add_mul]
  exact mul_le_mul_of_nonneg_right h hf

end Bridge
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Bridge

open Script ED Catalog Filter

variable {K : Type} [CommRing K]
variable {X : Type} [AddCommGroup X] [Module K X]
variable {Y : Type} [AddCommGroup Y] [Module K Y]
variable {a : Carpet K X} {a' : Carpet K Y} {f : ℝ}
variable {b : Bridge a a' f}

lemma Pair.inf_fin {A : AddSubgroup X} {A' : AddSubgroup Y}
    (h : b.Pair A A') {I : Type} (s : Finset I) {p : I → AddSubgroup X} {p' : I → AddSubgroup Y}
    (hp : ∀ i, b.Pair (p i) (p' i)) : b.Pair (A ⊓ s.inf p) (A' ⊓ s.inf p') := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_left_comm, inf_left_comm A']
    exact (hp i).inf ih

variable {D V P : Type} [AddCommGroup P] {c : Catalog D P}
variable {W : (Bool → P) → AddSubgroup X} {W' : (Bool → P) → AddSubgroup Y}

lemma pair_sieve (c : Catalog D P) (h : ∀ p, b.Pair (W p) (W' p)) (d p u) :
    b.Pair (c.sieve W d p u) (c.sieve W' d p u) :=
  (h p).inf_fin _ (fun _ => Pair.sup (h _) (h _))

variable {Z : D → (Bool → P) → AddSubgroup X} {Z' : D → (Bool → P) → AddSubgroup Y}

lemma pair_seam (h : ∀ p, b.Pair (W p) (W' p)) (ha : c.Arrives a W Z)
    (ha' : c.Arrives a' W' Z') {d} (hd : c.Good d) (p) :
    (b.close (atTop (α := Finset (P × P)))).Pair (Z d p) (Z' d p) := by
  have hj := pair_sieve c h d p
  exact ⟨_, _, hj,
    ⟨ha.nice hd p, fun u => (hj u).left, fun _ => solo_le.2 (ha.le hd p _), ha.limit hd p⟩,
    ⟨ha'.nice hd p, fun u => (hj u).right, fun _ => solo_le.2 (ha'.le hd p _), ha'.limit hd p⟩⟩

variable [Preorder P]

lemma sharp (hf : 0 ≤ f) (h : ∀ p, b.Pair (W p) (W' p))
    (hz : ∀ {d}, c.Good d → ∀ p, b.Pair (Z d p) (Z' d p))
    (hs : c.Sharp W Z a.size 1) :
    c.Sharp W' Z' a'.size f where
  pull hd hp := ((h _).inf (hz hd _)).eq (hz hd _) (hs.pull hd hp)
  lower hd hr hx hy := by
    rw [(hz hd _).size]
    exact mul_le_mul_of_nonneg_right (by simpa using hs.lower hd hr hx hy) hf
  upper hd hr := by
    rw [(hz hd _).size]
    exact mul_le_mul_of_nonneg_right ((hs.upper hd hr).trans (mul_one _).le) hf
  high hd hr hx hy := by
    rw [(hz hd _).size, hs.high hd hr hx hy, mul_one]
  guard g x y z p q := (hz z _).le ((hz x _).sup (hz y _)) (hs.guard g x y z p q)

variable [Division] [TorsionData]
variable {Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X)}
variable {Γ' : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → Y)}

lemma volume {μ : MixedRate D V} (hf : 0 ≤ f)
    (h : ∀ p, b.Pair (W p) (W' p))
    (hg : ∀ i (l : Lens V), l.Valid → ∀ p, b.Rel (Γ i l p) (Γ' i l p))
    (hv : c.Volume μ a W Z Γ 1)
    (ha' : c.Arrives a' W' Z') :
    c.Volume μ a' W' Z' Γ' f := by
  have hz := fun {d} => pair_seam (d := d) h hv.arrives ha'
  refine ⟨ha', sharp hf (fun p => (h p).close _) hz hv.sharp, ?_⟩
  intro d p l r m neg L test
  exact within hf (hz test.good p) ((hg _ _ test.left _).close _) ((hg _ _ test.right _).close _)
    (by simpa using hv.mixed test)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Bridge
