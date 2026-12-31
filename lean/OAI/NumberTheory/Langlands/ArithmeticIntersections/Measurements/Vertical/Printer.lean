module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ticket.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Run

/-!
# Printing trials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

omit [Finite L] [∀ n, Finite (Ls n)] in
private lemma relay_run {V R : Type} (x : V → Signal p M) (f : L → M)
    (e : Equiv.Perm Var) (r : R → QpBar p) (Q : Poly p (V ⊕ R)) :
    run (fun j l => MvPolynomial.rename e (x j (f l))) Q r =
      fun l => MvPolynomial.rename e (run x Q r (f l)) := by
  funext l
  unfold run
  induction Q using MvPolynomial.induction_on with
  | C v => rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]; exact (MvPolynomial.rename_C ..).symm
  | add Q W h k => rw [map_add,map_add, Pi.add_apply,Pi.add_apply,map_add,h,k]
  | mul_X Q j h =>
    rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,map_mul,h,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    congr 1
    cases j with
    | inl _ => rfl
    | inr _ => exact (MvPolynomial.rename_C ..).symm

variable [Finite M] [Nontrivial N]
variable [RawLaw] [Assembly.Theorem]
variable {a : Apt N} {P : UpgradeProgram p M}

set_option backward.isDefEq.respectTransparency.types false in
/-- An atlas for an upgrade program. -/
structure Printer (P : UpgradeProgram p M) (a : Apt N) where
  atlas : Atlas p a P.bit P.cut

namespace Printer

variable (A : Printer P a)
variable {b t : ℝ} {f : L → M} {D : Stage p N κ} {u v w : World D}

section
variable (c : LocalScene p N) (m : ℕ) (r : P.R → QpBar p)

/-- A basic upgrade trial as a ticket. -/
def ticket : Ticket c 0 (id : M → M) m where
  kit := (A.atlas.page c m).K
  offset := (A.atlas.page c m).offset
  signal := run (A.atlas.page c m).x P.polynomial r
  bounded := (A.atlas.valid c m).bounded
  live := run_live _ _ _ (A.atlas.valid c m).live

/-- Cost of a trial. -/
def trial (b : ℝ) := (A.ticket c m r).price b

variable [Process] [Helpers]

lemma record_le_trial (b) : (c.D.record (0,0) id).val ≤ A.trial c m r b :=
  (A.ticket c m r).record_le_price b

lemma one_le_trial (b) : 1 ≤ A.trial c m r b := (A.ticket c m r).one_le_price b

variable (t : ℝ) (f : L → M) (e : Equiv.Perm Var)

/-- A transported trial ticket. -/
def place : Ticket c t f m where
  kit := ((A.atlas.page c m).place t f e).K
  offset := (A.atlas.page c m).offset
  signal := run ((A.atlas.page c m).place t f e).x P.polynomial r
  bounded := ((A.atlas.valid c m).place t f e).bounded
  live := run_live _ _ _ ((A.atlas.valid c m).place t f e).live

lemma price_place (b) :
    (A.place c m r t f e).price b = (c.D.vert t (A.trial c m r b)).pull f :=
  Ticket.transport e (z := A.ticket c m r) (y := A.place c m r t f e) rfl
    (relay_run (A.atlas.page c m).x f e r P.polynomial) rfl _

end

variable [Process] [Helpers]

def stack (D : Stage p N κ) {m : Ω → ℕ} (hm : Tendsto m D.U atTop) (r : Ω → P.R → QpBar p)
    (t) (f : L → M) (e : Perms Ω) : Stack D t f where
  m := m
  tendsto := hm
  z n := A.place (D.c n) (m n) (r n) t (f ∘ κ n) (e n)


variable {m : Ω → ℕ} (hm : Tendsto m D.U atTop) (r : Ω → P.R → QpBar p)

lemma price_stack (t : ℝ) (f : L → M) (e : Perms Ω) (b : ℝ) :
    (A.stack D hm r t f e).price b =
      fun n => ((D.c n).D.vert t (A.trial (D.c n) (m n) (r n) b)).pull (f ∘ κ n) :=
  funext fun _ => A.price_place ..

lemma fits (hl : w.Ledger t f) : ∃ e, (A.stack D hm r t f e).Fits w := by
  choose e _ he using fun n => Kit.exists_apart (K := .empty)
    (A := ((A.atlas.page (D.c n) (m n)).K.shift t).pull (f ∘ κ n)) (B := w.k n)
  refine ⟨e,?_⟩
  filter_upwards [w.good,hl] with n hg hs
  exact ⟨hg,hs,Kit.empty_apart.mp (he n).symm⟩

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
