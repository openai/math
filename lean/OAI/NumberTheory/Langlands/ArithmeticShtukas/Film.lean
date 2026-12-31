module

public import OAI.NumberTheory.Langlands.Cyc.Disk
public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.Trial
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Disk interpolation: passive generic output

On a local scalar model ("passive" as opposed to active cloud), a varying
realization of a horizontal wire system as generic cuts. We use this on
the punctured disk; no assertion about zero. Normalized windows for this
realization read exact PP-trial lengths.

Here, widths are in natural-log units, swept by `Cyc.v`. A width `d`
is relative if the window used has duration `d * Cyc.v z`.

Paper 5, theorem axes:disklaw. Also jump estimate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime] {X : N}

/-- Generic realization over a local scalar model. -/
abbrev Still (S : WireSys N) (F : TFun N (FB C)) :=
  S.Emb (F.seq (genT C)).wireSys

namespace Still

/-- The generic subobject. -/
def genCut (s : Still S F) (x : S.pred X) : Sb (gen C (F X)) := s x

/-- The through cut in a specified window. -/
def cut (s : Still S F) (d : ℝ) (x : S.pred X) : Sb (win d (F X)) :=
  genRed d (genCut s x)

/-- PP trial using relative widths and ages. -/
def trial (s : Still S F) (v d : ℝ) (t : PPTrial S.pred ℝ X) :
    Sb (win (d * v) (F X)) :=
  t.read (S := (F.toAF.seq (win (d * v))).rankPP.toRawPP)
    (fun x => s.cut _ x)
    (fun r => (tau (r * v) _).range)

end Still

/-- Generic realization over the punctured disk. -/
structure Film (p : ℕ) [Fact p.Prime] (S : WireSys N) (F : TFun N (FB C)) where
  view : K p → Still S F

namespace Film

variable (f : Film p S F)

def genCut (z : K p) (x : S.pred X) : Sb (gen C (F X)) :=
  (f.view z).genCut x

def cut (z : K p) (d : ℝ) (x : S.pred X) : Sb (win d (F X)) :=
  (f.view z).cut d x

def trial (z : K p) (d : ℝ) (t : PPTrial S.pred ℝ X) :
    Sb (win (d * v z) (F X)) :=
  (f.view z).trial (v z) d t

/-- Exact moving-axis law: relative-width PP-trial lengths scale. -/
def Law : Prop :=
  ∀ ⦃X⦄ ⦃z z'⦄, Good z → Good z' → ∀ d (t : PPTrial S.pred ℝ X),
    rk (f.trial z d t) / v z = rk (f.trial z' d t) / v z'

/-- Jump estimate: window specialization contracts uniformly at high contact. -/
def Jump (x : S.pred X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, 0 < C' ∧
    ∀ ⦃z z'⦄, Good z → Good z' → ∀ ⦃d : ℝ⦄, 0 < d → Contact (C' * d) z z' →
      dist (f.cut z d x) (f.cut z' d x) ≤ ε * d

end Film
end OAI.NumberTheory.Langlands.ArithmeticShtukas
