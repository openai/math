module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Deck
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cost
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
namespace Deck
variable {L : ℝˢ} {c : Cable E (peak G) D (peak H) L}
variable {d : Deck E} {e : Deck D}

def Wed (d : Deck E) (c : Cable E (peak G) D (peak H) L) (e : Deck D) :=
  ∀ t, c.Wire (d.tok t) (e.tok t)

/-- Token wires sufficient to build deck. -/
theorem send {Y : Tok → D.Ray} (l : Legal Y)
    (h : ∀ t, c.Wire (d.tok t) (Y t)) :
    ∃ e : Deck D, e.tok = Y ∧ d.Wed c e :=
  ⟨⟨c.bay d.bay,Y,l,fun _ _ => Cable.Twin.out ⟨d.wave ..,h _,h _⟩⟩,rfl,h⟩

theorem Wed.duo (h : d.Wed c e) (t) :
    c.Twin d.bay (d.tok t) (d.tok (twin t)) (e.tok t) (e.tok (twin t)) :=
  ⟨d.duo t,h t,h _⟩

theorem Wed.path (h : d.Wed c e) (b q s j) :
    c.Twin d.bay (d.path b q s j) (d.path b q (rev s) j)
      (e.path b q s j) (e.path b q (rev s) j) :=
  ⟨d.path_wave ..,h _,h _⟩

theorem Wed.atom (h : d.Wed c e) (b q s i) :
    c.Twin d.bay (d.atom b q s i) (d.atom b q (rev s) i)
      (e.atom b q s i) (e.atom b q (rev s) i) :=
  ⟨d.atom_wave ..,(h _).bend rfl (dial_tame _ _) (dial_whole _ _),
    (h _).bend rfl (dial_tame _ _) (dial_whole _ _)⟩

/-- Program running sums persist: each step equation transmitted. -/
theorem Wed.plays (h : d.Wed c e) (p : d.Plays) : e.Plays where
  zero b q s := (h.path ..).eq .zero (p.zero b q s)
  step b q s i := ((h.path ..).add (h.atom ..) (h.path ..) (p.step b q s i).symm).symm

/-- Bound bent energies and also squared distances between tokens. -/
structure Expense (d : Deck E) (e : Deck D) (L : ℝˢ) : Prop where
  mild : polish.Mod L
  nn : 0 ≤ L
  energy (t) {f : Curve G} {g : Curve H} (eq : f.run = g.run) (m : f.Tame (peak G)) :
    ((e.tok t).bend g).energy.val ≤ₐ[polish.v] L * ((d.tok t).bend f).energy.val
  d2 (t u) : ((e.tok t).d2 (e.tok u)).val ≤ₐ[polish.v] L * ((d.tok t).d2 (d.tok u)).val

theorem Wed.expense (h : d.Wed c e)
    (dist : ∀ t u, ((e.tok t).d2 (e.tok u)).val ≤ₐ[(peak G).val]
      L * ((d.tok t).d2 (d.tok u)).val) :
    d.Expense e L where
  mild := by rtrop [c.budget]
  nn := by rtrop [c.budget]
  energy t _ _ eq m := by rtrop only [(h.duo t).energy eq m]
  d2 t u := by rtrop only [dist t u]

theorem Expense.trans {E' : Lab C} {d' : Deck E'} {M : ℝˢ}
    (h : d.Expense d' M) (k : d'.Expense e L) : d.Expense e (L*M) where
  mild := by trop [h.mild,k.mild]
  nn := mul_nonneg k.nn h.nn
  energy t _ _ eq m := by
    rw [mul_assoc]
    xtrop only [k.nn,k.mild,h.energy t rfl m,k.energy t eq m]
  d2 t u := by
    rw [mul_assoc]
    xtrop only [k.nn,k.mild,h.d2 t u,k.d2 t u]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {Ω' : NSA.Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω']
variable {W : B.Obj} {pos' : 0 < W.dim}

/-- Preserve matches between tokens along a sample permutation. -/
def Mirror (d : Deck (room Ω pos)) (e : Deck (room Ω' pos'))
    (g : HPerm Ω) (g' : HPerm Ω') :=
  ∀ t u, (d.tok t).pull g ≈ᵣ[peak G] d.tok u →
    (e.tok t).pull g' ≈ᵣ[peak H] e.tok u

/-- Token cuts allowed. -/
def Safe (d : Deck E) (ok : ∀ w, (E.V w).Sub → Prop) :=
  ∀ t w i, ok w ((d.tok t w).cut i)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
