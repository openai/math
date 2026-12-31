module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI

/-!
# Nullity facts: retaining the unary kernel

Paper 9 S8 application to unary. Here working entirely in relaxed degrees.
`Thin i` is vertical kernel if `i` = false, horizontal if true. This is
an auxiliary interface; no claim here relating to literal unary families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped NNReal

variable {D : DivSys} (F : Fam D)

/-- Cut killed by the free charge on the other axis. -/
def Thin (i : Bool) (x : F.Generic) : Prop := F.free.axis (!i) x = 0

/-- Score on thin cuts. -/
def ThinScore (i : Bool) (X : Score F.Generic) : Prop :=
  ∀ t, F.Thin i (X.ge t)

/-- Clean model: no χ cost (<0) and no change on the other axis. -/
structure Model.Clean {F : Fam D} (M : F.Model) (i : Bool) : Prop where
  chi : 0 ≤ M.chi
  off : M.axis (!i) = F.free.axis (!i)

/-- Two potentials (the single-axis degree and the sum degree) agree on a
sector of scores. Their proximal operations starting there agree too and land
in the sector; the sector is exactly the zero locus of the off-axis degree. -/
structure KernelEffects {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (T : Score2 L → Prop) (H E S : Concave (Score2 L)) : Prop where
  off {X} : T X ↔ X ∈ E.dom ∧ E X = 0
  off_le {X} (hx : X ∈ E.dom) : E X ≤ 0
  mem {X} (tx : T X) : X ∈ S.dom ↔ X ∈ H.dom
  eq {X} (tx : T X) (hx : X ∈ H.dom) : S X = H X
  prox {X} (tx : T X) {t} (ht : 0 < t) :
    T (H.prox t X) ∧ S.prox t X = H.prox t X

/-- Unary kernel rules for relaxed degrees. -/
structure NullityFacts : Prop where
  free_clean (i) : F.free.Clean i
  closed_thin (i) : IsClosed {x | F.Thin i x}
  thin_sup {i x y} : F.Thin i x → F.Thin i y → F.Thin i (x ⊔ y)
  thin_inf {i x y} : F.Thin i x → F.Thin i y → F.Thin i (x ⊓ y)
  thin_sSup {i s} : (∀ x ∈ s, F.Thin i x) → F.Thin i (sSup s)
  thin_sInf {i s} : (∀ x ∈ s, F.Thin i x) → F.Thin i (sInf s)

  prox {M : F.Model} {i} (hm : M.Clean i) {X : Score2 F.Generic}
      (h : F.ThinScore i X.toScore) {t : ℝ≥0} (ht : 0 < t) :
    F.ThinScore i ((M.axis i).potential.prox t X).toScore
  approximates {M : F.Model} {i} (hm : M.Clean i) {x} (h : F.Thin i x) :
    ∃ a : ℕ → F.Generic, (∀ n, F.Thin i (a n) ∧ F.Regular (a n)) ∧
      Tendsto a atTop (𝓝 x) ∧ Tendsto (fun n => M.axis i (a n)) atTop (𝓝 (M.axis i x))
  slice_hn {M : F.Model} {i} (hm : M.Clean i) {x y} (h : x ≤ y)
      (hx : F.Thin i x) (hy : F.Thin i y) (fx : M.axis i x ≠ ⊥) (fy : M.axis i y ≠ ⊥) (t) :
    F.Thin i (((M.axis i).slice' h).hn.ge t).val

  kernel {M : F.Model} {i} (hm : M.Clean i) {x y} (c : F.Cell x y)
      (hx : F.Thin i x) (hy : F.Thin i y) :
    M.chiOn x y = 0 ∧ KernelEffects (fun X => ∀ t, F.Thin i (X.ge t).val)
      ((M.axis i).slice' c.le).potential
      ((M.axis (!i)).slice' c.le).potential
      (((M.axis false).slice' c.le) + ((M.axis true).slice' c.le)).potential

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
