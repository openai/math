module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Answer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Eval

/-! Analytic pin and local germ operator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol
open Delta P4 Depth Paired Germ

/-- Paired analytic complexes. -/
abbrev Pairs (S : Probe) [S.Saturated] := Pair (EntCat (Ban ℂ S)) ℤ

variable {S : Probe} [S.Saturated]

/-- Disk cohomology (defeq `P4.Relative.diskH`). -/
abbrev coho (i : Precision.Index) (D : Disk) (n : ℤ) :
    Pairs S ⥤ (i.site S).RAb :=
  Pair.mapFunctor ℤ (growth (O i D)) ⋙ Pair.complexFunctor _ ℤ ⋙
    HomologicalComplex.homologyFunctor _ _ n

abbrev diskObj (i : Precision.Index) (D : Disk) (Q : Pairs S)
    (n : ℤ) := (coho i D n).obj Q

abbrev diskMap (i : Precision.Index) (D : Disk) {Q : Pairs S} (f : Q ⟶ Q) :
    Acts (diskObj i D Q) := fun n => (coho i D n).map f

variable {s : Set Nat.Primes} (Y : Primary)

/-- Send an underlying coefficient endomorphism to an endomorphism of
the analytic pair. -/
abbrev onOp (F : Entries s ⥤ Pairs S) (hy : Entry s Y) (f : Y.obj ⟶ Y.obj) :
    F.obj ⟨Y, hy⟩ ⟶ F.obj ⟨Y, hy⟩ :=
  F.map (ObjectProperty.homMk (ObjectProperty.homMk f))


/-- Local model datum: a finite Banach object with a tame operator F,
together with operations indexing the coefficient compatibility of the
local answer. -/
structure Pin (S : Probe) [S.Saturated] (J : Type*) where
  B : Ban ℂ S
  finite : B.Finite
  phi : B ⟶ B
  op : J → (B ⟶ B)
  phi_tame : Tame phi
  op_tame (a) : Tame (op a)

namespace Pin

variable {J : Type*} (m : Pin S J)
variable (p : Nat.Primes)

abbrev X := Entire.of m.B

lemma phi_isEntire (t : ℝ) : IsEntire (Formal.atom t m.phi) :=
  (PMWeight.atom (fun _ => t) m.phi_tame).isEntire ()

/-- Local analytic monodromy. -/
def M : m.X ⟶ m.X := ⟨_, m.phi_isEntire (Real.log p)⟩

theorem M_series :
    (m.M p).series = Formal.atom (Real.log p) m.phi := rfl

theorem eval_M (z : ℂ) :
    (Entire.eval z).map (m.M p) = (p.val : ℂ)^(-z) • m.phi := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  rw [Entire.eval_map, M_series, Formal.eval_atom, Complex.cpow_def_of_ne_zero
    (by exact_mod_cast p.prop.ne_zero), Complex.ofReal_log hp.le, Complex.ofReal_natCast, neg_mul, mul_neg]

/-- Local germ differential. -/
abbrev d (i : Precision.Index) (D : Disk) :=
  (O i D).map (𝟙 m.X - m.M p)

/-- Analytic coefficient action. -/
def k (a : J) : m.X ⟶ m.X := Entire.const (m.op_tame a)

theorem k_series (a : J) :
    (m.k a).series = Formal.const (m.op a) := rfl

end Pin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
