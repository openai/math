module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Shoal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

abbrev Trio := Bool × Bool × Bool
abbrev Form := Trio → Bool

namespace Trio

def basis (x y z : Form) := ∀ p q, x p = x q → y p = y q → z p = z q → p=q
instance (x y z : Form) : Decidable (basis x y z) := inferInstanceAs (Decidable (∀ _ _ : Trio, _))

def a : Form := fun p => p.1
def b : Form := fun p => p.2.1
def c : Form := fun p => p.2.2
def d : Form := fun p => b p ^^ c p
def e : Form := fun p => c p ^^ a p
def f : Form := fun p => a p ^^ b p
def g : Form := fun p => a p ^^ b p ^^ c p

variable {L : Type*} [Lattice L] [IsModularLattice L] [OrderBot L]

theorem slice {X A D S : L} (h : X ≤ A ⊔ D) (k : D ≤ S) (j : A ⊓ S ≤ ⊥) :
    (X ⊔ A) ⊓ S ≤ D := calc
  _ ≤ (D ⊔ A) ⊓ S := inf_le_inf_right _ (sup_le (by rwa [sup_comm]) le_sup_right)
  _ ≤ D ⊔ A ⊓ S := IsModularLattice.sup_inf_le_assoc_of_le _ k
  _ ≤ D := sup_le le_rfl (j.trans bot_le)

def low : ℝˢ := 1/10
def mid : ℝˢ := 3/10
def high : ℝˢ := 8/10

theorem stop (C : Form → ℝˢ → L) (fan : ∀ x y z w : L, Fano x y z w)
    (anti : ∀ x, Antitone (C x))
    (xor : ∀ (w x y z : Form), basis x y z → (∀ p, w p = (x p ^^ y p)) →
      ∀ t s, low ≤ s → 2*s + 1/20 ≤ t → C w t ≤ C x s ⊔ C y s)
    (ind : ∀ x y z, basis x y z → C x low ⊓ (C y low ⊔ C z low) ≤ ⊥) :
    C g high ≤ ⊥ := by
  have k x : C x mid ≤ C x low := anti x (by norm_num [low,mid])
  have major x y z (h : basis x y z) (u : ∀ p, g p = (x p ^^ y p)) :
      C g high ≤ C x low ⊔ C y mid :=
    (xor _ _ _ _ h u high mid (by norm_num [low,mid]) (by norm_num [mid,high])).trans
      (sup_le_sup (k _) le_rfl)
  have minor (w : Form) x y z (h : basis x y z) (u : ∀ p, w p = (x p ^^ y p)) :
      C w mid ≤ C x low ⊔ C y low :=
    xor w _ _ _ h u mid low le_rfl (by norm_num [low,mid])
  have D := minor d b c a (by decide) (by decide)
  have E := minor e c a b (by decide) (by decide)
  have F := minor f a b c (by decide) (by decide)
  have A := major a d b (by decide) (by decide)
  have B := major b e c (by decide) (by decide)
  have H := major c f a (by decide) (by decide)
  have t : C g high ≤ C a low ⊔ C b low ⊔ C c low := by
    rw [sup_assoc]
    exact A.trans (sup_le_sup le_rfl D)
  have u : C g high ≤ C d mid ⊔ C e mid ⊔ C f mid :=
    (le_inf le_rfl t).trans (le_trans (fan ..) (sup_le_sup (sup_le_sup
      (slice A D (ind _ _ _ (by decide))) (slice B E (ind _ _ _ (by decide))))
      (slice H F (ind _ _ _ (by decide)))))
  have v := u.trans (sup_le (sup_le_sup (k _) (k _))
    (minor f d e g (by decide) (by decide)))
  exact (le_inf (anti g (by norm_num [low,high])) v).trans (ind g d e (by decide))
