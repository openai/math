module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Panel.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Caliber

/-!
# Collecting a prefix
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open Windows
open scoped ENNReal

/-- Meter the prefix, collecting into depth zero. Reading at
the prefix, then returning, is the identity there. But writing
can shear into the tail. -/
structure Spool (r : C → ℝ≥0∞) (X : Panel C T) (j : I → ℤ) where
  nonneg (i) : (X.seq i).Nonneg
  caliber : Caliber r T X.seq
  disk : I → C
  size : Caliber r T (dot T disk).seq
  s : X ⟶ dot T disk
  t : dot T disk ⟶ X
  pref_s : X.pref j ≫ s = s
  collect : s ≫ t ≫ X.pref j = X.pref j
  recover : t ≫ s ≫ t = t

namespace Spool

variable {r : C → ℝ≥0∞} {X : Panel C T} {j : I → ℤ} (p : Spool r X j)

attribute [reassoc] pref_s collect recover

abbrev reindex (e : J → I) : Spool r ((pull e).obj X) (j ∘ e) where
  nonneg k := p.nonneg (e k)
  caliber := p.caliber.reindex e
  disk := p.disk ∘ e
  size := p.size.reindex e
  s := (pull e).map p.s
  t := (pull e).map p.t
  pref_s := congrArg (pull e).map p.pref_s
  collect := congrArg (pull e).map p.collect
  recover := congrArg (pull e).map p.recover

end Spool
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
