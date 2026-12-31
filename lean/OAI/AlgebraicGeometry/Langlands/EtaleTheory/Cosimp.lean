module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Delta
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Augment

/-! # Alternating differential on augmented semicosimplicial objects -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-- Augmented semicosimplicial abelian group. Index is cardinality. -/
structure CoAb where
  X : ℕ → Ab
  map {m n : ℕ} : Δ m n → (X m →+ X n)
  map_id (n : ℕ) (x : X n) : map (.id n) x = x
  map_comp {l m n} (g : Δ m n) (f : Δ l m) (x : X l) :
    map (g.comp f) x = map g (map f x)

namespace CoAb

open Finset

private lemma triangle {A : Type*} [AddCommGroup A]
    (f : ℕ → ℕ → A) (h : ∀ i j, i ≤ j → f i j = -f (j+1) i) (n : ℕ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range n, f i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    conv => lhs; lhs; arg 2; ext; rw [sum_range_succ]
    rw [sum_add_distrib, ih, zero_add, ← sum_add_distrib]
    exact sum_eq_zero fun i hi => neg_eq_iff_add_eq_zero.mp
      ((neg_eq_iff_eq_neg.mpr (h i n (Nat.lt_succ_iff.mp (mem_range.mp hi)))))

variable (A B : CoAb)

def alt (n : ℕ) : A.X n →+ A.X (n+1) :=
  ∑ i ∈ range (n+1), sgn i • A.map (.δ n i)

lemma alt_apply (n) (x) :
    A.alt n x = ∑ i ∈ range (n+1), sgn i • A.map (.δ n i) x := by
  simp [alt]

lemma alt_zero (x) : A.alt 0 x = A.map (.empty 1) x := by
  simp [alt_apply, Subsingleton.elim (Δ.δ 0 0) (.empty 1)]

lemma alt_alt (n) (x) : A.alt (n+1) (A.alt n x) = 0 := by
  rw [alt_apply]
  simp only [alt_apply, map_sum, map_zsmul, smul_sum, smul_smul, ← map_comp]
  apply triangle
  intro i j h
  rw [Δ.δ_comp i j h, sgn_succ, neg_mul, neg_smul, neg_neg, mul_comm (sgn i)]

@[instance_reducible]
def cx : Cx where
  X n := A.X (n+1)
  d n := A.alt (n+1)
  d_d n := A.alt_alt (n+1)

def aug : (Cx.one (A.X 0)).Hom A.cx :=
  Cx.augment (A.map (.empty 1)) (fun x => by rw [← alt_zero]; exact A.alt_alt ..)

lemma alt_naturality (f : ∀ n, A.X n →+ B.X n)
    (h : ∀ {m n} (α : Δ m n) x, B.map α (f m x) = f n (A.map α x))
    (n) (x) : B.alt n (f n x) = f (n+1) (A.alt n x) := by
  simp [alt_apply, h, map_zsmul]

structure Extra where
  h (n : ℕ) : A.X (n+1) →+ A.X n
  left (n : ℕ) (x) : h n (A.map (Δ.id n).skip x) = x
  natural {m n : ℕ} (α : Δ m n) (x) :
    h n (A.map α.take x) = A.map α (h m x)

namespace Extra
variable {A} (s : A.Extra)

lemma contract (n) (x) :
    s.h (n+1) (A.alt (n+1) x) + A.alt n (s.h n x) = x := by
  rw [alt_apply, sum_range_succ', map_add, Δ.δ_skip, sgn_zero, one_smul, s.left]
  simp [alt_apply, map_zsmul, Δ.δ_take, natural]

lemma exact (n) (x) (hx : A.alt (n+1) x = 0) : A.alt n (s.h n x) = x := by
  simpa [hx] using s.contract n x

include s in
lemma qi : A.aug.QI := by
  apply Cx.qi_augment
  · change Function.Injective (A.map (.empty 1))
    rw [Subsingleton.elim (Δ.empty 1) (Δ.id 0).skip]
    exact Function.LeftInverse.injective (s.left 0)
  · intro x hx
    exact ⟨s.h 0 x, (A.alt_zero _).symm.trans (s.exact 0 x hx)⟩
  · exact fun i x hx => ⟨_, s.exact (i+1) x hx⟩

end Extra
end CoAb

/-- Augmented semicosimplicial cochain complex. -/
structure CoCx where
  c : ℕ → Cx
  map {m n : ℕ} : Δ m n → (c m).Hom (c n)
  map_id (n j : ℕ) (x) : (map (.id n)).f j x = x
  map_comp {l m n} (g : Δ m n) (f : Δ l m) (j) (x) :
    (map (g.comp f)).f j x = (map g).f j ((map f).f j x)

namespace CoCx

variable (A B : CoCx)

@[instance_reducible]
def row (j : ℕ) : CoAb where
  X n := (A.c n).X j
  map α := (A.map α).f j
  map_id n := A.map_id n j
  map_comp g f := A.map_comp g f j

@[instance_reducible]
def bix : Bix where
  col n := A.c (n+1)
  d n :=
    { f j := (A.row j).alt (n+1)
      comm j x := ((A.row j).alt_naturality (A.row (j+1))
        (fun m => (A.c m).d j) (fun α y => ((A.map α).comm j y).symm) _ x).symm }
  d_d n j := (A.row j).alt_alt (n+1)

abbrev total := A.bix.total

def augment : Bix.Augment (A.c 0) A.bix where
  map := A.map (.empty 1)
  d j x := by
    change (A.row j).alt 1 ((A.row j).map (.empty 1) x) = 0
    rw [← CoAb.alt_zero, CoAb.alt_alt]

abbrev aug : (A.c 0).Hom A.total := A.augment.total

lemma aug_qi (h : ∀ j, (A.row j).aug.QI) : A.aug.QI :=
  A.augment.total_qi h

@[ext]
structure Hom where
  hom (n : ℕ) : (A.c n).Hom (B.c n)
  comm {m n} (α : Δ m n) (j : ℕ) (x) :
    (B.map α).f j ((hom m).f j x) = (hom n).f j ((A.map α).f j x)

namespace Hom

variable {A B} (f : A.Hom B)

def bix : A.bix.Hom B.bix where
  col n := f.hom (n+1)
  comm n j := (A.row j).alt_naturality (B.row j) (fun i => (f.hom i).f j)
    (fun α => f.comm α j) (n+1)

abbrev total : A.total.Hom B.total := f.bix.total

lemma total_qi (h : ∀ i, (f.hom (i+1)).QI) : f.total.QI :=
  f.bix.total_qi h

lemma total_aug (n) (x) :
    f.total.f n (A.aug.f n x) = B.aug.f n ((f.hom 0).f n x) :=
  A.augment.naturality B.augment (f.hom 0) f.bix
    (fun i y => (f.comm (.empty 1) i y).symm) n x

end Hom
end CoCx

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
