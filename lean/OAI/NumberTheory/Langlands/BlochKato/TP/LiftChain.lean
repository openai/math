module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.FlatMore
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Chains of complexes through p-power precisions

A `LiftChain` is a tower with terms `DC` (complexes). We define
`Flat` on the entire cochain tower. In this case the "up" maps are
automatic complex homomorphisms; we always have Budget on cycles,
and Flat descends to cycles if the next cohomology vanishes,
and to cohomology if neighboring cohomologies vanish.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function
open scoped DC Tower

variable {R : Type} [Ring R]

structure LiftChain (R : Type) [Ring R] where
  X : ℕ → DC R
  down : ∀ {m n}, m ≤ n → (X n ⟶d X m)
  down_self : ∀ n (x : X n), (down le_rfl).f x = x
  down_down : ∀ {l m n} (h : l ≤ m) (k : m ≤ n) x,
    (down h).f ((down k).f x) = (down (h.trans k)).f x

namespace LiftChain
variable (S T U : LiftChain R)

@[ext (iff := false)]
structure Hom (S T : LiftChain R) where
  f : ∀ n, S.X n ⟶d T.X n
  down_f : ∀ {m n} (h : m ≤ n) x, (T.down h).f ((f n).f x) = (f m).f ((S.down h).f x)

scoped infixr:25 " ⟶l " => Hom

def id : S ⟶l S where
  f n := (S.X n).id
  down_f _ _ := rfl


@[instance_reducible]
def all : Tower R where
  X n := (S.X n).ob
  down h := (S.down h).f
  down_self := S.down_self
  down_down := S.down_down

@[instance_reducible]
def part (i : ℤ) : Tower R where
  X n := .of _ ((S.X n).part i)
  down h := (S.down h).part i
  down_self _ x := Subtype.ext (S.down_self _ x.1)
  down_down h k x := Subtype.ext (S.down_down h k x.1)

@[instance_reducible]
def cycles (i : ℤ) : Tower R where
  X n := .of _ ((S.X n).cycles i)
  down h := (S.down h).cycles i
  down_self _ x := Subtype.ext (S.down_self _ x.1)
  down_down h k x := Subtype.ext (S.down_down h k x.1)

@[instance_reducible]
def H (i : ℤ) : Tower R where
  X n := (S.X n).H i
  down h := (S.down h).H i
  down_self n x := by
    rw [show S.down le_rfl = (S.X n).id from DC.Hom.ext_apply (S.down_self n)]
    simp
  down_down h k x := by
    rw [← LinearMap.comp_apply, ← DC.Hom.comp_H,
      show (S.down h).comp (S.down k) = _ from DC.Hom.ext_apply (S.down_down h k)]

def mkH (i : ℤ) : S.cycles i ⟶t S.H i where
  f n := (S.X n).mkH i
  down_f h := (S.down h).H_mkH i

variable {S T U}

def Hom.comp (g : T ⟶l U) (f : S ⟶l T) : S ⟶l U where
  f n := (g.f n).comp (f.f n)
  down_f h x := (g.down_f h _).trans (congrArg _ (f.down_f h x))


def Hom.all (f : S ⟶l T) : S.all ⟶t T.all where
  f n := (f.f n).f
  down_f := f.down_f

def Hom.part (f : S ⟶l T) (i : ℤ) : S.part i ⟶t T.part i where
  f n := (f.f n).part i
  down_f h x := Subtype.ext (f.down_f h x.1)

def Hom.cycles (f : S ⟶l T) (i : ℤ) : S.cycles i ⟶t T.cycles i where
  f n := (f.f n).cycles i
  down_f h x := Subtype.ext (f.down_f h x.1)

def Hom.H (f : S ⟶l T) (i : ℤ) : S.H i ⟶t T.H i where
  f n := (f.f n).H i
  down_f h x := by
    change (T.down h).H i _ = (f.f _).H i ((S.down h).H i x)
    rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, ← LinearMap.comp_apply,
      ← DC.Hom.comp_H, show (T.down h).comp _ = (f.f _).comp (S.down h) from
        DC.Hom.ext_apply (f.down_f h)]

variable (S)

def d : S.all ⟶t S.all where
  f n := (S.X n).d
  down_f h x := ((S.down h).d_f x).symm

def p (i : ℤ) : S.all ⟶t S.all where
  f n := (S.X n).p i
  down_f h x := ((S.down h).p_f i x).symm

abbrev Flat (m : ℕ) : Prop := S.all.Flat m

end LiftChain

namespace DC.Short
variable {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z} (s : Short f g)
include s

lemma cycles_injective (i : ℤ) : Injective (f.cycles i) :=
  fun x y e => Subtype.ext (s.inj x.2.1 y.2.1 (congrArg Subtype.val e))

lemma exact_cycles (i : ℤ) : Exact (f.cycles i) (g.cycles i) := by
  intro y
  constructor
  · intro e
    obtain ⟨x, hx, hxy⟩ := s.lift y.2.1 (congrArg Subtype.val e)
    exact ⟨⟨x, hx, s.cycle hx (by rw [hxy]; exact y.2.2)⟩, Subtype.ext hxy⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (s.zero x.2.1)

lemma ses_cycles (i : ℤ) (h : X.Van (i+1)) : SES (f.cycles i) (g.cycles i) := by
  refine ⟨s.cycles_injective _, s.exact_cycles _, fun z => ?_⟩
  obtain ⟨y, hy, hyz⟩ := s.surj z.2.1
  obtain ⟨x, hx, hf⟩ := s.lift (Y.homog_d rfl hy) (by rw [← g.d_f, hyz]; exact z.2.2)
  obtain ⟨w, hw, he⟩ := X.exists_primitive i rfl hx (s.cycle hx (by rw [hf, dd])) (h.elim ..)
  refine ⟨⟨y - f.f w, by
            rw [mem_cycles]; constructor
            · rw [map_sub, hy, f.homog hw]
            · rw [map_sub, f.d_f, he, hf, sub_self]⟩, Subtype.ext ?_⟩
  change g.f (y - f.f w) = _
  rw [map_sub, s.zero hw, sub_zero, hyz]

end DC.Short

namespace LiftChain.Flat

variable {p : ℕ} {S : LiftChain R}
variable (h : S.Flat p)
include h

def up (m k : ℕ) : S.X m ⟶d S.X (m+k) where
  f := h.step.up m k
  d_f := (S.d.respects h h).up m k
  p_f i := ((S.p i).respects h h).up m k

lemma up_short (m k : ℕ) :
    DC.Short (h.up m k) (S.down (Nat.le_add_left k m)) :=
  DC.Short.ofSES (h.up_SES m k)

lemma up_down (m k : ℕ) (x) :
    (h.up m k).f ((S.down (Nat.le_add_right m k)).f x) = p ^ k • x :=
  h.step.up_down m k x

lemma van_of_one (i : ℤ) (h1 : (S.X 1).Van i) (n : ℕ) : (S.X n).Van i := by
  induction n with
  | zero =>
    have he := h.step.subsingleton_zero
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := (S.X 0).mkH_surjective i x
    obtain ⟨b, rfl⟩ := (S.X 0).mkH_surjective i y
    exact congrArg _ (Subtype.ext (he.elim a.1 b.1))
  | succ n ih =>
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := ((h.up_short n 1).exact_H i x).mp (h1.elim ..)
    obtain ⟨b, rfl⟩ := ((h.up_short n 1).exact_H i y).mp (h1.elim ..)
    exact congrArg _ (ih.elim ..)

lemma part_flat (i : ℤ) : (S.part i).Flat p := by
  constructor
  · exact ⟨{
      u n := (h.up n 1).part i
      inj n := ((h.up_short n 1).part i).inj
      exact n := ((h.up_short n 1).part i).ex
      u_down n x := Subtype.ext (by simpa only [pow_one] using! h.up_down n 1 x.1)
    }⟩
  · rintro m n d
    obtain ⟨k, rfl⟩ : ∃ k, n = k+m := ⟨n-m, by omega⟩
    exact ((h.up_short k m).part i).surj

lemma cycles_budget (i : ℤ) : (S.cycles i).Budget p :=
  ⟨{
    u n := (h.up n 1).cycles i
    inj n := (h.up_short n 1).cycles_injective i
    exact n := (h.up_short n 1).exact_cycles i
    u_down n x := Subtype.ext (by simpa only [pow_one] using! h.up_down n 1 x.1)
  }⟩

lemma cycles_flat (i : ℤ) (h1 : (S.X 1).Van (i+1)) : (S.cycles i).Flat p := by
  refine ⟨h.cycles_budget i, ?_⟩
  intro m n d
  obtain ⟨k, rfl⟩ : ∃ k, n = k+m := ⟨n-m, by omega⟩
  exact ((h.up_short k m).ses_cycles i (h.van_of_one _ h1 k)).surj

lemma H_epi (i : ℤ) (h1 : (S.X 1).Van (i+1)) : (S.H i).Epi :=
  Tower.epi_of_surjective (h.cycles_flat i h1).epi (S.mkH i)
    (fun n => (S.X n).mkH_surjective i)

lemma H_budget (i : ℤ) (h1 : (S.X 1).Van (i-1)) : (S.H i).Budget p := by
  refine ⟨{
    u n := (h.up n 1).H i
    inj := ?_
    exact n := (h.up_short n 1).exact_H i
    u_down := ?_
  }⟩
  · intro n
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := ((h.up_short n 1).exact_δ_H (i-1) i (by omega) x).mp hx
    rw [h1.elim y 0, map_zero]
  · intro n x
    obtain ⟨y, rfl⟩ := (S.X (n+1)).mkH_surjective i x
    change (h.up n 1).H i ((S.down _).H i _) = _
    rw [DC.Hom.H_mkH, DC.Hom.H_mkH, ← map_nsmul]
    exact congrArg _ (Subtype.ext (by simpa only [pow_one] using! h.up_down n 1 y.1))

lemma H_flat (i : ℤ) (h1 : (S.X 1).Van (i-1)) (h2 : (S.X 1).Van (i+1)) :
    (S.H i).Flat p :=
  ⟨h.H_budget i h1, h.H_epi i h2⟩

end LiftChain.Flat

end OAI.NumberTheory.Langlands.BlochKato.TP
