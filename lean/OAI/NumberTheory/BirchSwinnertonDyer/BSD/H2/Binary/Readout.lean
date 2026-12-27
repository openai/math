module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.BitSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.BitLemmas
import Mathlib.Algebra.Group.Fin.Basic

/-!
# From finite-alphabet permutations to asymptotic labels

Cartesian powers normalized for a given scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory _root_.Filter Filter Topology

namespace BSD.H2.Binary
open Obs

/-- The groupoid of nonempty finite alphabets. -/
structure Alphabet where
  carrier : Type
  [finAlphabet : FinAlphabet carrier]

namespace Alphabet
instance : CoeSort Alphabet Type := ⟨carrier⟩
attribute [instance] finAlphabet

abbrev of (α : Type) [FinAlphabet α] : Alphabet := ⟨α⟩

variable {A B C D : Alphabet}

structure Hom (A B : Alphabet) where
  e : A ≃ B

instance : Groupoid Alphabet where
  Hom := Hom
  id _ := ⟨.refl _⟩
  comp f g := ⟨f.e.trans g.e⟩
  inv f := ⟨f.e.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp f := congrArg Hom.mk (Equiv.symm_trans_self f.e)
  comp_inv f := congrArg Hom.mk (Equiv.self_trans_symm f.e)

instance : CoeFun (A ⟶ B) (fun _ => A → B) := ⟨fun f => f.e⟩

@[ext] theorem hom_ext {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  congrArg Hom.mk (Equiv.ext h)

def iso (e : A ≃ B) : A ≅ B :=
  ⟨⟨e⟩, Groupoid.inv ⟨e⟩, Groupoid.comp_inv _, Groupoid.inv_comp _⟩

instance : MonoidalCategory Alphabet where
  tensorObj A B := of (A × B)
  tensorUnit := of Unit
  whiskerLeft _ _ _ f := ⟨Equiv.prodCongr (.refl _) f.e⟩
  whiskerRight f _ := ⟨Equiv.prodCongr f.e (.refl _)⟩
  tensorHom f g := ⟨Equiv.prodCongr f.e g.e⟩
  associator A B C := iso (.prodAssoc A B C)
  leftUnitor A := iso (.punitProd A)
  rightUnitor A := iso (.prodPUnit A)
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : SymmetricCategory Alphabet where
  braiding A B := iso (.prodComm A B)
  braiding_naturality_left _ _ := rfl
  braiding_naturality_right _ _ _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

@[simp] theorem id_apply (x : A) : (𝟙 A) x = x := rfl
@[simp] theorem comp_apply (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g) x = g (f x) := rfl
@[simp] theorem tensor_apply (f : A ⟶ C) (g : B ⟶ D) (x : (A ⊗ B : Alphabet)) :
    (f ⊗ₘ g) x = (f x.1, g x.2) := rfl
@[simp] theorem braiding_apply (x : (A ⊗ B : Alphabet)) :
    (β_ A B).hom x = (x.2, x.1) := rfl

end Alphabet

open P2.Count
attribute [local instance] FinAlphabet.finite FinAlphabet.nonempty

def encode (X : Type) [Finite X] [Nonempty X] : Letter :=
  have : NeZero (Nat.card X) := ⟨Nat.card_pos.ne'⟩
  .atom (Nat.card X) inferInstance

def decode (X : Type) [Finite X] [Nonempty X] : encode X ≃ X :=
  (Letter.Point.equiv _ _).trans (Finite.equivFin X).symm

variable (σ : Scale)

abbrev I (n : ℕ) := Fin ⌊σ.s n⌋₊

lemma rate_encode (A : Alphabet) :
    rate σ (fun n => Nat.card (encode (I σ n → A))) =
      ENNReal.ofReal (Real.log (Nat.card A)) := by
  apply rate_of_tendsto
  simp only [Nat.card_congr (decode _), Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow,
    mul_div_right_comm]
  simpa using (tendsto_nat_floor_div_atTop.comp σ.s_top).mul_const (Real.log (Nat.card A))

def register (A : Alphabet) : Label σ where
  val n := encode (I σ n → A)
  bounded := (rate_encode σ A).trans_ne ENNReal.ofReal_ne_top

theorem register_rate (A : Alphabet) :
    (register σ A).rate = Real.log (Nat.card A) := by
  dsimp only [Label.rate, register]
  rw [rate_encode, ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast Nat.card_pos))]

def wordE {σ : Scale} {A : Alphabet} {n : ℕ} : register σ A n ≃ (I σ n → A) :=
  decode _

def word {σ : Scale} {A : Alphabet} {n : ℕ} (x : register σ A n) : I σ n → A :=
  @wordE σ A n x

variable {A B : Alphabet}

theorem ext {C : Label σ} {f g : C ⟶ register σ A}
    (h : ∀ n x i, word (f n x) i = word (g n x) i) : f = g :=
  Label.hom_ext fun n x => wordE.injective (funext (h n x))

def move (f : A ⟶ B) : register σ A ⟶ register σ B :=
  ⟨fun _ => wordE.trans (((Equiv.refl _).arrowCongr f.e).trans wordE.symm)⟩

@[simp] theorem word_move (f : A ⟶ B) (n x i) :
    word (move σ f n x) i = f (word x i) := by
  exact congrFun (Equiv.apply_symm_apply wordE _) i

abbrev power : Alphabet ⥤ Label σ where
  obj := register σ
  map := move σ
  map_id _ := ext σ (fun _ _ _ => by simp)
  map_comp _ _ := ext σ (fun _ _ _ => by simp)

def pair (A B : Alphabet) :
    register σ A ⊗ register σ B ≅ register σ (A ⊗ B) :=
  Label.iso fun n =>
    (wordE.prodCongr wordE).trans
      ((Equiv.arrowProdEquivProdArrow ..).symm.trans (@wordE σ (A ⊗ B) n).symm)

@[simp] theorem word_pair (n) (x : (register σ A ⊗ register σ B) n) (i) :
    word ((pair σ A B).hom n x) i = (word x.1 i, word x.2 i) :=
  congrFun (Equiv.apply_symm_apply wordE _) i

def unit : (𝟙_ (Label σ)) ≅ register σ (𝟙_ Alphabet) :=
  Label.iso fun n =>
    (Equiv.ofUnique Unit (I σ n → Unit)).trans (@wordE σ (𝟙_ Alphabet) n).symm

section
variable {σ} {C D E : Label σ}
theorem left (f : C ⟶ D) (n) (x : (C ⊗ E) n) :
    (f ▷ E) n x = (f n x.1, x.2) := rfl
theorem right (f : C ⟶ D) (n) (x : (E ⊗ C) n) :
    (E ◁ f) n x = (x.1, f n x.2) := rfl
end

instance : (power σ).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal ⟨unit σ, pair σ, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    apply ext σ
    intro n x i
    simp only [power, Label.comp_apply, left, right, word_pair, word_move]
    rfl

instance : (power σ).Braided where
  braided A B := by
    change (pair σ A B).hom ≫ move σ _ = (β_ _ _).hom ≫ (pair σ B A).hom
    apply ext σ
    intro n x i
    simp only [Label.comp_apply, Label.braiding_apply, word_move, word_pair]
    rfl

open Opposite

def turn : Alphabet ⥤ Alphabetᵒᵖ where
  obj := op
  map f := (Groupoid.inv f).op
  map_id _ := rfl
  map_comp _ _ := rfl

instance : turn.Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal
    ⟨Iso.refl _, fun _ _ => Iso.refl _, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros; rfl

instance : turn.Braided where braided _ _ := rfl

/-! ## Control consequence

A Label isomorphism between two products inducing an isomorphism
on the partition given by the first coordinate. -/

section
variable {X Y X' Y' : Type} [Nonempty X] [Nonempty Y] [Nonempty Y']

lemma controlled_repr (e : X × Y ≃ X' × Y')
    (h : ∀ a b, a.1 = b.1 ↔ (e a).1 = (e b).1) :
    ∃ (g : X ≃ X') (t : Y ≃ Y') (f : X → Equiv.Perm Y),
      ∀ a, e a = (g a.1, t (f a.1 a.2)) := by
  inhabit X
  inhabit Y
  inhabit Y'
  let g x := (e (x, default)).1
  have hg (a) : g a.1 = (e a).1 := (h _ _).mp rfl
  have bi : Function.Bijective g := by
    refine ⟨fun _ _ he => (h _ _).mpr he, fun x => ?_⟩
    obtain ⟨a, ha⟩ := e.surjective (x, default)
    exact ⟨a.1, by rw [hg, ha]⟩
  have bib (x : X) : Function.Bijective (fun y => (e (x, y)).2) := by
    constructor
    · intro y y' hy
      exact congrArg Prod.snd (e.injective (Prod.ext ((h (x, y) (x, y')).mp rfl) hy))
    · intro y'
      obtain ⟨⟨x₀, y⟩, he⟩ := e.surjective (g x, y')
      have hx : x₀ = x := bi.1 (by simpa [he] using hg (x₀, y))
      subst x₀
      exact ⟨y, congrArg Prod.snd he⟩
  let tx (x : X) := Equiv.ofBijective _ (bib x)
  let t := tx default
  refine ⟨Equiv.ofBijective _ bi, t, fun x => (tx x).trans t.symm, fun a => ?_⟩
  exact Prod.ext (hg a).symm (t.apply_symm_apply ((tx a.1) a.2)).symm

end

lemma controls_first {σ : Option Scale} {X Y X' Y' : Label σ}
    {D : Device (Label σ)} {c d : D.Family}
    (hc : Device.Coherent c) (hd : Device.Coherent d)
    (h : Device.Control c d) (e : X ⊗ Y ≅ X' ⊗ Y')
    (he : ∀ n a b, a.1 = b.1 ↔ (e.hom n a).1 = (e.hom n b).1) :
    e ◃ (c X ⊗ₛ d Y) = c X' ⊗ₛ d Y' := by
  choose g t f hf using fun n => controlled_repr (e.hom.e n) (he n)
  have ee : e = Label.control f ≪≫ (Label.iso g ⊗ᵢ Label.iso t) :=
    Iso.ext (Label.hom_ext hf)
  rw [ee, Device.act_trans, h f, Device.act_tensor, hc.act, hd.act]

end BSD.H2.Binary

/-!
# Reading balanced observations in an anchored system

The controlled-permutation hypothesis is exactly what makes this
construction independent of how we coordinate each fiber.
-/

open CategoryTheory MonoidalCategory Functor.Monoidal

namespace BSD.H2.Binary
open Obs P2.Count

variable {P : Places} {G : Rig} {σ : Scale}
variable (S : Anchored P G σ) {A B : Alphabet}

abbrev Wire (S : Anchored P G σ) : Alphabet ⥤ G.Ob :=
  power σ ⋙ S.F

abbrev Point (A : Alphabet) := S.gen.pt ((Wire S).obj A)

/-- Full observation at temperature t. -/
def pole (t : ℝ) (A : Alphabet) : Point S A :=
  S.c none t (register σ A)

theorem move_pole (t : ℝ) (e : A ≅ B) :
    (Wire S).mapIso e ◃ pole S t A = pole S t B :=
  S.act_c none trivial ((power σ).mapIso e)

theorem pair_merge (x : Point S A) (y : Point S B) :
    μIso (Wire S) A B ◃ (x ⊗ₛ y) = S.act (pair σ A B) (S.ten x y) :=
  S.gen.act_trans (μIso S.F _ _) (S.F.mapIso (pair σ A B)) _

theorem pair_pole (t : ℝ) (A B : Alphabet) :
    μIso (Wire S) A B ◃ (pole S t A ⊗ₛ pole S t B) =
      pole S t (A ⊗ B) := by
  rw [pair_merge, pole, pole, S.ten_c _ trivial, S.act_c _ trivial]
  rfl

def Shows (o : Obs A) (x : Point S A) : Prop :=
  ∃ (X Y : Label σ) (e : X ⊗ Y ≅ register σ A),
    (∀ n a b, a.1 = b.1 ↔ ∀ i, o (word (e.hom n a) i) (word (e.hom n b) i)) ∧
    X.rate = o.entropy ∧
    S.act e (S.ten (S.c none 1 X) (S.c none 0 Y)) = x

theorem Shows.unique {o : Obs A} {x y : Point S A}
    (hx : Shows S o x) (hy : Shows S o y) : x = y := by
  obtain ⟨X, Y, e, he, _, rfl⟩ := hx
  obtain ⟨X', Y', e', he', _, rfl⟩ := hy
  let d := e ≪≫ e'.symm
  have ed : e = d ≪≫ e' := by simp [d]
  rw [ed] at he ⊢
  rw [Assignment.act_trans]
  congr 1
  exact controls_first ((S.coil none).coherent _ trivial)
    ((S.coil none).coherent _ trivial)
    ((S.coil none).control trivial trivial zero_le_one) d
    (fun n a b => (he n a b).trans (he' n _ _).symm)

theorem Shows.move {o : Obs A} {x : Point S A}
    (hx : Shows S o x) (e : A ≅ B) :
    Shows S (o.comap e.hom.e.symm) ((Wire S).mapIso e ◃ x) := by
  obtain ⟨X, Y, d, hd, hr, rfl⟩ := hx
  refine ⟨X, Y, d ≪≫ (power σ).mapIso e, ?_, by simpa, S.act_trans ..⟩
  intro n a b
  simpa [Functor.mapIso, power] using hd n a b

theorem Shows.pair {o : Obs A} {p : Obs B} {x : Point S A} {y : Point S B}
    (hx : Shows S o x) (hy : Shows S p y) :
    Shows S (A := A ⊗ B) (o.prod p) (μIso (Wire S) A B ◃ (x ⊗ₛ y)) := by
  obtain ⟨X, Y, e, he, re, rfl⟩ := hx
  obtain ⟨X', Y', e', he', re', rfl⟩ := hy
  refine ⟨X ⊗ X', Y ⊗ Y', shuffle4 .. ≪≫ (e ⊗ᵢ e') ≪≫ Binary.pair σ A B, ?_, ?_, ?_⟩
  · intro n a b
    simp only [Iso.trans_hom, Label.comp_apply, word_pair, Label.tensor_apply,
      tensorIso_hom, Obs.prod_rel, forall_and]
    exact Prod.ext_iff.trans
      ((he n (a.1.1, a.2.1) (b.1.1, b.2.1)).and (he' n (a.1.2, a.2.2) (b.1.2, b.2.2)))
  · rw [Label.rate_tensor, re, re']
    exact (Obs.entropy_prod ..).symm
  · have hd : S.act (shuffle4 X X' Y Y')
          (S.ten (S.c none 1 (X ⊗ X')) (S.c none 0 (Y ⊗ Y'))) =
        S.ten (S.ten (S.c none 1 X) (S.c none 0 Y))
          (S.ten (S.c none 1 X') (S.c none 0 Y')) := by
      rw [← S.ten_c _ trivial, ← S.ten_c _ trivial]
      exact (S.dev S.gen).act_shuffle4 ..
    rw [Assignment.act_trans, hd, Assignment.act_trans, Assignment.act_tensor, pair_merge]

theorem unit_const :
    S.c none 1 (𝟙_ _) = S.c none 0 (𝟙_ _) :=
  dist_eq_zero.mp (by simp only [S.dist_c, Label.rate_unit, Real.sqrt_zero, mul_zero])

theorem shows_full (A : Alphabet) : Shows S full (pole S 1 A) := by
  refine ⟨_, _, ρ_ _, ?_, by rw [register_rate, entropy_full], ?_⟩
  · intro n a b
    exact ⟨fun h i => congrArg (word · i) h, fun h => wordE.injective (funext h)⟩
  · rw [← unit_const, S.ten_c _ trivial, S.act_c _ trivial]
    rfl

private theorem shows_blank (A : Alphabet) : Shows S (A := A) blank 0 := by
  refine ⟨_, _, λ_ _, ?_, by simp, ?_⟩
  · exact fun _ _ _ => iff_of_true rfl (fun _ => trivial)
  · rw [unit_const, S.ten_c _ trivial, S.act_c _ trivial, S.c_zero]

theorem exists_shows (o : Obs A) : ∃ x, Shows S o x := by
  obtain ⟨U, V, _, _, e, rfl⟩ := o.exists_split
  have h := Shows.pair S (shows_full S (.of U)) (shows_blank S (.of V))
  rw [Obs.prod_blank] at h
  exact ⟨_, h.move S (Alphabet.iso e.symm)⟩

def sight (o : Obs A) : Point S A :=
  (exists_shows S o).choose

theorem shows_sight (o : Obs A) : Shows S o (sight S o) :=
  (exists_shows S o).choose_spec

theorem sight_full (A : Alphabet) : sight S full = pole S 1 A :=
  Shows.unique S (shows_sight ..) (shows_full ..)

theorem move_sight (e : A ≅ B) (o : Obs A) :
    (Wire S).mapIso e ◃ sight S o = sight S (o.comap e.hom.e.symm) :=
  Shows.unique S ((shows_sight ..).move S e) (shows_sight ..)

theorem pair_sight (o : Obs A) (p : Obs B) :
    μIso (Wire S) A B ◃ (sight S o ⊗ₛ sight S p) =
      sight S (A := A ⊗ B) (o.prod p) :=
  Shows.unique S ((shows_sight ..).pair S (shows_sight ..)) (shows_sight ..)

@[simp] theorem h_pole (t : ℝ) (A : Alphabet) : S.h (pole S t A) = 0 :=
  S.h_c trivial _

@[simp] theorem h_sight (o : Obs A) : S.h (sight S o) = 0 := by
  obtain ⟨X, Y, e, _, _, he⟩ := shows_sight S o
  change S.h (A := S.F.obj (register σ A)) _ = _
  rw [← he, Assignment.h_label_act, Assignment.h_label_ten, S.h_c trivial, S.h_c trivial,
    add_zero]

theorem norm_pole (t : ℝ) (A : Alphabet) :
    dist 0 (pole S t A) ^ 2 = t ^ 2 * Real.log (Nat.card A) := by
  let X := register σ A
  have hd := S.dist_c none X 0 t
  rw [S.c_zero] at hd
  change dist 0 (S.c none t X) ^ 2 = _
  rw [hd, mul_pow, sq_abs, Real.sq_sqrt X.rate_nonneg, register_rate]
  ring

theorem norm_sight (o : Obs A) :
    dist 0 (sight S o) ^ 2 = o.entropy := by
  obtain ⟨X, Y, e, _, hr, he⟩ := shows_sight S o
  rw [← he]
  change @dist (S.st none (register σ A)) _ 0 _ ^2 = _
  rw [← S.c_zero, ← S.act_c _ trivial e, S.dist_act, ← S.ten_c _ trivial, S.dist_ten_right,
    S.dist_c, mul_pow, Real.sq_sqrt X.rate_nonneg, hr]
  norm_num

theorem sight_full_plus (A : Alphabet) :
    CAT.plus (sight S full) (pole S (-1) A) = 0 := by
  rw [sight_full]
  apply Eq.symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [CAT.dist_zero_plus_sq, CAT.pair, norm_pole, norm_pole]
  let X := register σ A
  have hd : dist (pole S 1 A) (pole S (-1) A) = _ :=
    S.dist_c none X 1 (-1)
  rw [hd, mul_pow, sq_abs, Real.sq_sqrt X.rate_nonneg, register_rate]
  ring

theorem pole_mem (Q : Bouquet S) (t : ℝ) (A : Alphabet) :
    pole S t A ∈ Q.set none (register σ A) :=
  Q.anchor ..

theorem sight_mem (Q : Bouquet S) (o : Obs A) :
    sight S o ∈ Q.set none (register σ A) := by
  obtain ⟨X, Y, e, _, _, he⟩ := shows_sight S o
  rw [← he]
  exact Q.act e (Q.ten (Q.anchor ..) (Q.anchor ..))

end BSD.H2.Binary

end OAI.NumberTheory.BirchSwinnertonDyer
