module

public import OAI.NumberTheory.HeckeWeil.G.Copies

/-!
# Amplification to common-width stacks

The equal-shape stack of `OAI.NumberTheory.HeckeWeil.G.Blocks` alone cannot assemble a direct
sum of different widths. We express heterogeneous stacking via
a *test after a finite repetition*. The test only uses permutations
and equal-shape stacks. As a result every operation preserving these
(including the specialization, despite not preserving meets or joins)
will respect heterogeneous stacking.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

universe u v

/-- Partition of `K` into rows of widths `J i`. -/
structure Partition {I : Slots} (J : I → Slots) (K : Slots) where
  leg (i : I) : J i ↪ K
  disj (i i' : I) (h : i ≠ i') (j : J i) (j' : J i') : leg i j ≠ leg i' j'
  cover (k : K) : ∃ i j, leg i j = k

namespace Partition

variable {I : Slots} {J : I → Slots} {K : Slots} (p : Partition J K)

abbrev outer (_ : Partition J K) :=
  @Slots.of (Σ i, J i) _ ⟨⟨Classical.ofNonempty,Classical.ofNonempty⟩⟩

def equiv : p.outer ≃ K := Equiv.ofBijective (fun x => p.leg x.1 x.2) (by
  constructor
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    by_cases he : i = i'
    · subst i'
      cases (p.leg i).injective h
      rfl
    exact (p.disj _ _ he _ _ h).elim
  · intro k
    obtain ⟨i,j,h⟩ := p.cover k
    exact ⟨⟨i,j⟩,h⟩)

@[simp] theorem equiv_pair (i : I) (j : J i) : p.equiv ⟨i,j⟩ = p.leg i j := rfl

include p in theorem card :
    Fintype.card K = ∑ i, Fintype.card (J i) :=
  (Fintype.card_congr p.equiv).symm.trans Fintype.card_sigma

/-- Partition on tensoring the slots by a fixed right factor. -/
def prod (L : Slots) : Partition (fun i => (J i).prod L) (K.prod L) where
  leg i := (p.leg i).prodMap (.refl _)
  disj i i' h j j' e := p.disj i i' h j.1 j'.1 (congrArg Prod.fst e)
  cover := by
    rintro ⟨k,l⟩
    obtain ⟨i,j,rfl⟩ := p.cover k
    exact ⟨i,(j,l),rfl⟩

@[simp] theorem prod_leg (L : Slots) (i : I) (j : J i) (l : L) :
    (p.prod L).leg i (j,l) = (p.leg i j,l) := rfl

open Classical

/-- Common multiplier divisible by every row width. -/
def mult (_ : Partition J K) := Slots.of (∀ i, J i)

def factor (_ : Partition J K) (i : I) :=
  Slots.of (∀ i' : {i' // i' ≠ i}, J i')

def group (i : I) : (p.factor i).prod (J i) ≃ p.mult :=
  (Equiv.prodComm ..).trans (Equiv.piSplitAt i (fun i => (J i : Type))).symm

/-- Repeated heterogeneous stack as an equal-width stack, with this slot permutation. -/
def shuffle : p.outer.prod p.mult ≃ p.mult.prod K :=
  let unzip (i : I) : J i × p.mult ≃ (J i × J i) × p.factor i :=
    (Equiv.prodCongr (Equiv.refl _)
      ((p.group i).symm.trans (Equiv.prodComm ..))).trans (Equiv.prodAssoc ..).symm
  let swap (i : I) : Equiv.Perm (J i × p.mult) :=
    (unzip i).trans ((Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans (unzip i).symm)
  let d := Equiv.sigmaProdDistrib (fun i => (J i : Type)) p.mult
  (d.trans ((Equiv.sigmaCongrRight swap).trans d.symm)).trans
    ((Equiv.prodCongr p.equiv (Equiv.refl _)).trans (Equiv.prodComm ..))

theorem shuffle_apply (i : I) (j j' : J i) (n : p.factor i) :
    p.shuffle (⟨i,j⟩, p.group i (n,j')) = (p.group i (n,j), p.leg i j') := by
  simp [shuffle]
  rfl

end Partition

/-- Minimal structure of homogeneous arrays used for amplification. -/
structure Stack where
  Row : Slots → Type u
  perm {I J : Slots} : (I ≃ J) → Row I → Row J
  block {I J : Slots} : (I → Row J) → Row (I.prod J)

namespace Stack

instance : CoeFun Stack (fun _ => Slots → Type u) := ⟨Row⟩

variable (S : Stack)

structure Hom (T : Stack) where
  app (I) : S I → T I
  perm {I J : Slots} (e : I ≃ J) (x) : app J (S.perm e x) = T.perm e (app I x)
  block {I J : Slots} (x : I → S J) :
    app _ (S.block x) = T.block fun i => app J (x i)

variable {I : Slots} {J : I → Slots} {K : Slots}

def rep (M : Slots) (x : S K) : S (M.prod K) := S.block fun _ => x

def column (p : Partition J K) (x : ∀ i, S (J i)) (i : I) : S p.mult :=
  S.perm (p.group i) (S.rep _ (x i))

/-- The amplified array formed from the rows. -/
def amplified (p : Partition J K) (x : ∀ i, S (J i)) : S (p.mult.prod K) :=
  S.perm p.shuffle (S.block fun t => S.column p x t.1)

/-- Intrinsic test whether `z` is the heterogeneous stack. -/
def Test (p : Partition J K) (x : ∀ i, S (J i)) (z : S K) : Prop :=
  S.rep p.mult z = S.amplified p x

class HasCat : Prop where
  test {I : Slots} {J : I → Slots} {K} (p : Partition J K) (x : ∀ i, S (J i)) :
    ∃! z, S.Test p x z

def cat [S.HasCat] (p : Partition J K) (x : ∀ i, S (J i)) : S K :=
  (HasCat.test p x).exists.choose

theorem test_cat [S.HasCat] (p : Partition J K) (x : ∀ i, S (J i)) :
    S.Test p x (S.cat p x) := (HasCat.test p x).exists.choose_spec

variable {S}

theorem Test.eq_cat [S.HasCat] {p : Partition J K} {x : ∀ i, S (J i)}
    {z : S K} (h : S.Test p x z) :
    z = S.cat p x := (HasCat.test p x).unique h (S.test_cat ..)

namespace Hom

variable {T : Stack} (f : S.Hom T)

theorem rep (M : Slots) (x : S K) :
    f.app _ (S.rep M x) = T.rep M (f.app K x) := f.block _

theorem amplified (p : Partition J K) (x : ∀ i, S (J i)) :
    f.app _ (S.amplified p x) = T.amplified p fun i => f.app _ (x i) := by
  simp [Stack.amplified, column, f.perm, f.block, f.rep]

theorem test {p : Partition J K} {x : ∀ i, S (J i)} {z}
    (h : S.Test p x z) :
    T.Test p (fun i => f.app _ (x i)) (f.app _ z) := by
  rw [Test, ← f.rep, ← f.amplified, h]

theorem cat [S.HasCat] [T.HasCat] (p : Partition J K) (x : ∀ i, S (J i)) :
    f.app _ (S.cat p x) = T.cat p fun i => f.app _ (x i) :=
  (f.test (S.test_cat p x)).eq_cat

theorem test_iff (inj : ∀ I, Function.Injective (f.app I))
    (p : Partition J K) (x : ∀ i, S (J i)) (z) :
    T.Test p (fun i => f.app _ (x i)) (f.app _ z) ↔ S.Test p x z := by
  rw [Test, ← f.rep, ← f.amplified]
  exact (inj _).eq_iff

end Hom

section Measure

variable {R : Type*} [AddCommMonoid R]

/-- A measurement in total (not probability) units. -/
structure Measure (S : Stack) (R : Type*) [AddCommMonoid R] where
  val (I : Slots) : S I → R
  perm {I J : Slots} (e : I ≃ J) (x) : val _ (S.perm e x) = val _ x
  block {I J : Slots} (x : I → S J) : val _ (S.block x) = ∑ i, val _ (x i)

namespace Measure

variable (m : Measure S R)

theorem rep (M : Slots) (x : S K) :
    m.val _ (S.rep M x) = Fintype.card M • m.val _ x := by
  simp [Stack.rep, m.block]

theorem column (p : Partition J K) (x : ∀ i, S (J i)) (i : I) :
    m.val _ (S.column p x i) = Fintype.card (p.factor i) • m.val _ (x i) := by
  simp [Stack.column, m.perm, m.rep]

theorem amplified (p : Partition J K) (x : ∀ i, S (J i)) :
    m.val _ (S.amplified p x) = Fintype.card p.mult • ∑ i, m.val _ (x i) := by
  rw [Stack.amplified, m.perm, m.block, Finset.smul_sum]
  erw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp [m.column]
  have h : Fintype.card p.mult = Fintype.card (J i) * Fintype.card (p.factor i) := by
    rw [← Fintype.card_congr (p.group i), mul_comm]
    exact Fintype.card_prod ..
  rw [h, mul_smul]

theorem test [IsAddTorsionFree R] {p : Partition J K} {x : ∀ i, S (J i)} {z}
    (h : S.Test p x z) : m.val _ z = ∑ i, m.val _ (x i) := by
  apply nsmul_right_injective (Fintype.card_pos (α := p.mult)).ne'
  dsimp only
  rw [← m.rep, h, m.amplified]

theorem cat [S.HasCat] [IsAddTorsionFree R] (p : Partition J K) (x : ∀ i, S (J i)) :
    m.val _ (S.cat p x) = ∑ i, m.val _ (x i) := m.test (S.test_cat ..)

end Measure
end Measure

/-- Concrete subspace interpretation of a stack. -/
structure Code (S : Stack) (V : Type*) [AddCommGroup V] [Module ℚ V] where
  enc {K : Slots} : S K → Submodule ℚ (K → V)
  inj (K : Slots) : Function.Injective (@enc K)
  perm {K L : Slots} (e : K ≃ L) (x) (w) :
    w ∈ enc (S.perm e x) ↔ (fun k => w (e k)) ∈ enc x
  block {K L : Slots} (x : K → S L) (w) :
    w ∈ enc (S.block x) ↔ ∀ k, (fun l => w (k,l)) ∈ enc (x k)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Code

variable (c : S.Code V)

theorem rep (M : Slots) (x : S K) (w) :
    w ∈ c.enc (S.rep M x) ↔ ∀ m, (fun k => w (m,k)) ∈ c.enc x := c.block _ _

theorem amplified (p : Partition J K) (x : ∀ i, S (J i)) (w) :
    w ∈ c.enc (S.amplified p x) ↔
    ∀ m i, (fun j => w (m,p.leg i j)) ∈ c.enc (x i) := by
  rw [Stack.amplified,c.perm,c.block]
  simp only [Stack.column, c.perm, c.rep]
  constructor
  · intro h m i
    obtain ⟨⟨n,j⟩,rfl⟩ := (p.group i).surjective m
    simpa only [p.shuffle_apply] using h ⟨i,j⟩ n
  · rintro h ⟨i,j⟩ n
    simpa only [p.shuffle_apply] using h (p.group i (n,j)) i

theorem test_iff (p : Partition J K) (x : ∀ i, S (J i)) (z) :
    S.Test p x z ↔ ∀ w, w ∈ c.enc z ↔ ∀ i, (fun j => w (p.leg i j)) ∈ c.enc (x i) := by
  constructor
  · intro h w
    have t := c.rep p.mult z (fun k => w k.2)
    rw [h, c.amplified] at t
    simpa using t.symm
  · intro h
    apply c.inj
    ext w
    rw [c.rep, c.amplified]
    exact forall_congr' fun _ => h _

theorem cat [S.HasCat] (p : Partition J K) (x : ∀ i, S (J i)) (w) :
    w ∈ c.enc (S.cat p x) ↔ ∀ i, (fun j => w (p.leg i j)) ∈ c.enc (x i) :=
  (c.test_iff ..).mp (S.test_cat ..) w

include c in theorem unique {p : Partition J K} {x : ∀ i, S (J i)} {z z'}
    (h : S.Test p x z) (h' : S.Test p x z') : z = z' := by
  apply c.inj
  ext w
  rw [(c.test_iff ..).mp h w, (c.test_iff ..).mp h' w]

include c in theorem hasCat
    (h : ∀ {I : Slots} {J : I → Slots} {K} (p : Partition J K) (x : ∀ i, S (J i)),
      ∃ z, S.Test p x z) : S.HasCat where
  test p x :=
    let ⟨z,hz⟩ := h p x
    ⟨z,hz,fun _ ht => c.unique ht hz⟩

/-- A sufficient descent condition for heterogeneous stacking:
extracting a repeated array from its repetition. -/
theorem hasCat_of_descent
    (desc : ∀ (M K : Slots) (z : S (M.prod K)) (P : (K → V) → Prop),
      (∀ w, w ∈ c.enc z ↔ ∀ m, P fun k => w (m,k)) →
      ∃ x : S K, ∀ w, w ∈ c.enc x ↔ P w) :
    S.HasCat := by
  refine c.hasCat ?_
  intro I J K p x
  obtain ⟨z,h⟩ := desc p.mult K (S.amplified p x)
    (fun w => ∀ i, (fun j => w (p.leg i j)) ∈ c.enc (x i)) (c.amplified p x)
  exact ⟨z, (c.test_iff ..).mpr h⟩

end Code

/-- Keep a fixed number of inner slots as part of a row. -/
abbrev stretch (S : Stack) (L : Slots) : Stack where
  Row I := S (I.prod L)
  perm e x := S.perm (e.prodCongr (Equiv.refl _)) x
  block {I J} x := S.perm (Equiv.prodAssoc I J L).symm (S.block x)

namespace Code

variable (c : S.Code V)

def stretch (L : Slots) : (S.stretch L).Code (L → V) where
  enc {K} x := (c.enc x).comap (LinearEquiv.curry ℚ V K L).symm.toLinearMap
  inj K := by
    intro x y h
    apply c.inj
    ext w
    exact SetLike.ext_iff.mp h (fun k l => w (k,l))
  perm {K I} e x w :=
    c.perm (K := K.prod L) (L := I.prod L) (e.prodCongr (Equiv.refl L)) x fun i => w i.1 i.2
  block {K I} x w :=
    (c.perm (K := K.prod (I.prod L)) (L := (K.prod I).prod L)
      (Equiv.prodAssoc K I L).symm _ (fun i => w i.1 i.2)).trans (c.block x _)

include c in theorem stretch_test (p : Partition J K) (L : Slots)
    (x : ∀ i, S ((J i).prod L)) (z : S (K.prod L)) :
    (S.stretch L).Test p x z ↔ S.Test (p.prod L) x z := by
  rw [(c.stretch L).test_iff, c.test_iff]
  exact ⟨fun h w => h (fun k l => w (k,l)), fun h w => h (fun k => w k.1 k.2)⟩

end Code

theorem Hom.cat_stretch {T : Stack} [S.HasCat] [T.HasCat] {L : Slots}
    (f : S.Hom (T.stretch L)) (c : T.Code V)
    (p : Partition J K) (x : ∀ i, S (J i)) :
    f.app K (S.cat p x) = T.cat (p.prod L) (fun i => f.app _ (x i)) :=
  ((c.stretch_test ..).mp (f.test (S.test_cat ..))).eq_cat

end Stack
end OAI.NumberTheory.BSD.C02.Mosaic
