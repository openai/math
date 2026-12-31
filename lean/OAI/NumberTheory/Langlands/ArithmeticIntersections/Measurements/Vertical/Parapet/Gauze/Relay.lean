module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Coarse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Send
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
Coarse renaming.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']
variable {Ls' : Ω → Type} {κ' : Casting Ls' L'} [∀ n, Finite (Ls' n)]

section
variable {c : LocalScene p N} {P : Probe c.D.data L} {K J : Kit c.s p N L}
variable {x : Book N} {b d r s : ℝ} {A B : Tray c.s p L} {v w : Waves c.s p L}
variable {a : Offer c.s p N L} {T : Stamp c.s p N L}

abbrev Once (P : Probe c.D.data L) (K : Kit c.s p N L) (a : Offer c.s p N L) (r : ℝ) :=
  PriceTag c P K a.site a.score a.val r

variable [Process] [Helpers]

lemma Once.rename (h : Once P K a r) (e : Equiv.Perm Var) :
    Once P (K.rename e) (a.rename e) r := by
  have l : (a.rename e).token.Legal (K.rename e).osc :=
    (Offer.token_legal ..).mpr (h.proper.rename h.good.toValid e)
  refine ⟨h.good.rename _, Tray.legal_option.mpr ((Offer.token_legal ..).mp l), ?_⟩
  intro _ _ g H hg k T ht
  have j := k.rename e.symm
  rw [Kit.pull_rename,Kit.rename_symm] at j
  change total _ _ _ ((((a.rename e).pull g).token).pair T) ≤ _
  have p : ((a.rename e).pull g).token.Legal H.osc :=
    (Offer.token_legal ..).mpr ((((Offer.token_legal ..).mp l).pull g).extend k.osc
      ((h.good.rename _).pull g).toValid hg.toValid)
  rw [← total_rename hg ht e.symm,← total_rename hg (p.pair ht) e.symm,
    Stamp.rename_pair,← Offer.token_rename,Offer.pull_rename,← Offer.rename_trans,
    Equiv.self_trans_symm,Offer.rename_refl]
  exact h.bound g (hg.rename _) j (ht.rename hg.toValid _)
end

section
variable {c : LocalScene p N} {P : Probe c.D.data L} {K J : Kit c.s p N L}
variable {x : Book N} {b d r s : ℝ} {A B : Tray c.s p L} {v w : Waves c.s p L}
variable {a : Offer c.s p N L} {T : Stamp c.s p N L}

lemma Nib.mul_bg (h : Nib c P K x A r) (Q) : Nib c (Q*P) K x A r where
  good := h.good
  legal := h.legal
  bound g _ hg k _ ht := by
    rw [Probe.pull_mul,total_mul_bg,total_mul_bg,← Probe.mul_shift]
    gcongr
    exact h.bound g hg k ht

end

variable {D : Stage p N κ} {w v : World D}
variable {x : Book N} {X Y Z : Raw p Ls} {b d : ℝ} {q : ℚ≥0}

lemma Coarse.rename [Process] [Helpers] (h : Coarse w x X b) (e : Perms Ω) :
    Coarse (w.rename e) x (Raw.rename e X) b where
  openX := (h.openX.and w.good).mono fun _ k => k.1.rename k.2 _
  all q _ k := (h.all q _ k).mono fun i a => by
    have g := Once.rename (a := Offer.step (D.c i).frame x (X i) b q) a (e i)
    rw [Offer.rename_step] at g
    exact g

lemma Coarse.pull (h : Coarse w x X b) (f : ∀ n, Ls' n → Ls n)
    (Q : ∀ n, Probe (D.c n).D.data (Ls' n)) :
    Coarse (pullWorld κ' f Q w) x (Raw.pull f X) b where
  openX := h.openX.mono fun _ k => k.pull _
  all q _ k := (h.all q _ k).mono fun n a => (a.pull (f n)).mul_bg _

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
