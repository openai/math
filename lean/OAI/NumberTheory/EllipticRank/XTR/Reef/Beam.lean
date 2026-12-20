module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Trio

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

open scoped Classical

structure Ports (A : Type) where
  a : A
  b : A
  c : A
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Ports
variable {A : Type} (p : Ports A)
abbrev Msg (A) := A → Bool

def key (u : Msg A) : Trio := (u p.a,u p.b,u p.c)

def set (v : Trio → Trio) (u : Msg A) : Msg A :=
  let t := v (p.key u)
  fun i => if i = p.a then t.1 else if i = p.b then t.2.1 else if i = p.c then t.2.2 else u i

@[simp] theorem key_set (v u) : p.key (p.set v u) = v (p.key u) := by
  simp [key,set,p.ab.symm,p.ac.symm,p.bc.symm]

theorem perm_back (v : Equiv.Perm Trio) (u) : p.set v.symm (p.set v u) = u := by
  funext i
  rw [set]; simp only [key_set,Equiv.symm_apply_apply]
  split_ifs <;> simp_all [key,set]

def perm (v : Equiv.Perm Trio) : Equiv.Perm (Msg A) :=
  ⟨p.set v,p.set v.symm,p.perm_back v,p.perm_back v.symm⟩

theorem beam (x y z) (h : Trio.basis x y z) :
    ∃ v : Equiv.Perm (Msg A), ∀ u, p.key (v u) = (x (p.key u),y (p.key u),z (p.key u)) := by
  let f (i : Trio) := (x i,y i,z i)
  exact ⟨p.perm (Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j e; simp [f] at e; exact h i j e.1 e.2.1 e.2.2))),p.key_set _⟩

def braid : Equiv.Perm (Msg A) :=
  Function.Involutive.toPerm (fun u i => if i = p.a then u p.a ^^ u p.b else u i)
    (by intro u; funext i; by_cases h : i = p.a <;> simp [h,p.ab.symm])

end Ports

/-- Three distinct positions. -/
@[internal] def Pier (A : NSA.Obj.{0}) : NSA.Obj.{0} := ★(Ports A)

namespace Pier
variable {A : NSA.Obj.{0}} (p : Pier A)

@[internal] def fst : A := ★(p.a)
@[internal] def snd : A := ★(p.b)
@[internal] def thd : A := ★(p.c)
@[internal] def braid : HPerm (Packet A) := ★(p.braid)
@[internal] def pair : HFinset A := ★({p.a,p.b})

theorem ne12 : fst p ≠ snd p := by standardize; exact p.ab
theorem ne3 : thd p ∉ pair p := by standardize; simp [p.ac.symm,p.bc.symm]
theorem pair_size : HFinset.card (pair p) = 2 := by standardize; simp [p.ab]

theorem pure : Pure (braid p) (pair p) := by
  unfold Pure Preserves; standardize
  simp [Ports.braid,p.ab.symm]
  constructor
  · intro x y h; rw [h]; simp
  · right; grind

@[internal] def castForm (w : Form) : Sea A ⟶ᵢ Sea A :=
  ★(fun u r _ => w (p.key (u r)))

def At (w : Form) (q : HPerm (Sea A)) (i : A) :=
  ∀ u r, q u r i = castForm p w u r (fst p)

theorem beam (x y z) (h : Trio.basis x y z) :
    ∃ q, At p x q (fst p) ∧ At p y q (snd p) ∧ At p z q (thd p) := by
  unfold At; standardize
  obtain ⟨v,e⟩ := p.beam _ _ _ h
  exact ⟨Equiv.arrowCongr (Equiv.refl _) v,
    fun u r => congrArg Prod.fst (e (u r)),
    fun u r => congrArg (Prod.fst ∘ Prod.snd) (e (u r)),
    fun u r => congrArg (Prod.snd ∘ Prod.snd) (e (u r))⟩

theorem xor {x y w : Form} {q}
    (h : At p x q (fst p)) (k : At p y q (snd p)) (e : ∀ i, w i = (x i ^^ y i)) :
    At p w (hetrans q (align (braid p))) (fst p) := by
  unfold At at *; standardize with h k
  simp [Equiv.arrowCongr_apply,Ports.braid,h,k,e]
