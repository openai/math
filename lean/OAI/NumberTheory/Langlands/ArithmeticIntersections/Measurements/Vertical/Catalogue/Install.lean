module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Operators
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Paginate

/-!
# Installing fresh pages in arbitrary contexts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

/-- Stamp of polynomial gates. -/
def gears (r : Rack s p L) : Stamp s p N L :=
  ⟨.one, fun _ _ _ => 1, r⟩

/-- Literal syntax for stamp contexts: gates, and requests that don't take
powers. A passive background per label can be used separately. -/
inductive Sleeve (M : Osc p L) : Stamp s p N L → Prop
  | rack (r : Rack s p L) (h : r.Legal M) :
      Sleeve M (gears r)
  | request (x : Book N) (a : Tray s p L) (t : ℝ) (h : ∀ i, Fits M t (a.val i)) :
      Sleeve M (a.stamp x)
  | pair {T U} (h : Sleeve M T) (k : Sleeve M U) : Sleeve M (T.pair U)

namespace Sleeve

variable {M M' : Osc p L} {T : Stamp s p N L}

lemma legal (h : Sleeve M T) : T.Legal M := by
  induction h with
  | rack _ h => exact ⟨h, fun _ _ => Osc.legal_one⟩
  | request _ _ _ h => exact Tray.Legal.stamp (fun i => (h i).proper) _
  | pair _ _ ih₁ ih₂ => exact ih₁.pair ih₂

lemma extend (hs : M.Sub M') (hm : M.Valid) (hm' : M'.Valid)
    (h : Sleeve M T) : Sleeve M' T := by
  induction h with
  | rack _ h => exact .rack _ (h.extend hs hm hm')
  | request _ _ t h => exact .request _ _ t (fun i => (h i).extend hs hm hm')
  | pair _ _ ih₁ ih₂ => exact ih₁.pair ih₂

end Sleeve

namespace Page

def Fresh (P Q : Page s p N L) := Disjoint P.osc.dom Q.osc.dom

lemma exists_fresh (P Q : Page s p N L) : ∃ e, P.Fresh (Q.rename e) := by
  let K : Kit s p N L := ⟨Q.osc, ∅⟩
  obtain ⟨e, _, h⟩ := Kit.exists_apart .empty K ⟨P.osc, ∅⟩
  exact ⟨e, (Kit.empty_apart.mp h).symm⟩

lemma Fresh.good {P Q : Page s p N L} (hf : P.Fresh Q) (hp : P.Good) (hq : Q.Good) :
    (P.append Q).Good :=
  hp.append hq (Osc.compat_of_disjoint hf)

variable [Process] [Helpers] [Finite L]
variable {c : LocalScene p N} {P : Page c.s p N L} {X : Type} [Finite X]
variable {T : Stamp c.s p N L} {g : L → X} {e : Equiv.Perm Var}

/-- Install Q independently into P. -/
theorem install {Q : Page c.s p N X} (hp : P.Good) (hq : Q.Good)
    (ht : T.Legal P.osc) (hf : P.Fresh ((Q.pull g).rename e))
    (B : Probe c.D.data L) :
    total c B ((P.append ((Q.pull g).rename e)).kit c.frame) T =
      total c B (P.kit c.frame) T * (bill c (Q.kit c.frame) .one).pull g := by
  have hr := (hq.pull g).rename e
  rw [kit_append, total_union_one (hp.kit _) (hr.kit _) hf ht,
    kit_rename, kit_pull]
  rw [← bill_pull (hq.kit _) Stamp.legal_one g, Stamp.pull_one,
    ← bill_rename ((hq.kit _).pull g) Stamp.legal_one e,
    show (Stamp.one : Stamp c.s p N L).rename e = .one by simp [Stamp.rename, Stamp.one]]

/-- Literal page contexts closed under installing any printed purchase.
In particular this applies to the purchases used for observations in W.
Equation as probes, hence also for prices, with the background `B` and
stamp `T` unchanged. -/
theorem install_printed {K : Kit c.s p N X} (h : Printed c K) (hk : K.Good)
    (hp : P.Good) (ht : Sleeve P.osc T) (g : L → X) :
    ∃ R, R.Good ∧ P.Fresh R ∧ (P.append R).Good ∧
      Sleeve (P.append R).osc T ∧
      ∀ B, total c B ((P.append R).kit c.frame) T =
        total c B (P.kit c.frame) T * (bill c K .one).pull g := by
  obtain ⟨Q, hq, rfl⟩ := printed_page h hk
  obtain ⟨e, hf⟩ := P.exists_fresh (Q.pull g)
  have hr := (hq.pull g).rename e
  have hg := hf.good hp hr
  exact ⟨_, hr, hf, hg,
    ht.extend Osc.sub_union_left hp.valid.toValid hg.valid.toValid,
    install hp hq ht.legal hf⟩

end Page

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
