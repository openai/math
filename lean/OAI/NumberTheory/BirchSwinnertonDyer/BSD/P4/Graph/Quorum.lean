module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Roc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bout.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Chime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HodgeWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frame


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Graph

open Rec Landing P3 P3.Raw

/-- Send local coordinates across the finite-place bridge. -/
def Fixture.forward {R : P2.Realization} {ι : Type} [Fintype ι] (p : Nat.Primes)
    {X Y : Log.Raw R.A} (v : Fixture ι (X.finite p) (Y.finite p)) :
    Fixture ι (berg p X) (berg p Y) where
  col i := bridgeF p (v.col i)
  row i := bridgeF p (v.row i)
  col_row_self i := by rw [← bridgeF_comp, v.col_row_self, bridgeF_id]
  col_row_ne h := by rw [← bridgeF_comp, v.col_row_ne h, bridgeF_zero]
  total := by
    simp_rw [← bridgeF_comp]
    exact (map_sum (bridgeFAdd p Y Y) (fun i => v.row i ≫ v.col i) _).symm.trans (by
      rw [v.total]
      exact bridgeF_id p Y)

structure Quorum (B : Basin) (Y : Primary) (ι : Type) [Fintype ι] where
  ms : ι → Marking Y
  basis : Lambda.Frame (B.pool.J Y) ι
  mild : basis.Mild

namespace Quorum

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]
variable (Q : Quorum B Y ι)

def atReal : Fixture ι (Sheet.base B.toContext).lamp.real (B.pool.J Y).real :=
  Q.basis.arch.pre
    ((Log.Raw.baseChange B.R.W.aAQ ⋙ Log.Raw.baseChange B.R.W.archAQ).mapIso (Sheet.flame _))

/-- In the local coordinates at infinity we read the marking columns as `M`. -/
def Readout (M : Matrix ι ι ℝ) : Prop :=
  ∀ i j, B.pool.wickCol (Q.ms i) ≫ Q.atReal.row j = M j i • 𝟙 _

variable (p : Nat.Primes)

def apiece : Fixture ι ((Sheet.base B.toContext).lamp.finite p) ((B.pool.J Y).finite p) :=
  (Q.basis.fin p).pre
    ((Log.Raw.baseChange B.R.W.aAQ ⋙ Log.Raw.baseChange (B.R.af p)).mapIso (Sheet.flame _))

def present : Fixture ι (berg p (Sheet.base B.toContext).lamp) (berg p (B.pool.J Y)) :=
  (Q.apiece p).forward p

lemma present_col (i : ι) : (Q.present p).col i = bridgeF p ((Q.apiece p).col i) := rfl
lemma present_row (i : ι) : (Q.present p).row i = bridgeF p ((Q.apiece p).row i) := rfl

/-- A bout admitting the marking coefficients too. -/
structure Call (s : Soundings) (S : Finset Nat.Primes) : Prop
    extends B.Bout Y s S where
  entries (i : ι) : Entry S (Q.ms i).E

variable {Q} {s : Soundings} {S : Finset Nat.Primes} (h : Q.Call s S)

abbrev Call.loft := (B.song Y).motif.loft h.stable

@[instance_reducible]
def Call.roc : Roc ι (Sheet.base B.toContext).lamp.bulb h.loft where
  cost := (B.song Y).motif.outlay h.stable
  pot := (B.song Y).motif.potent
  mark i := h.paint (Q.ms i)
  potent i := h.potent_paint (Q.ms i)
  cycle i := h.paint_d (h.entries i) (Entry.unit _)

abbrev Call.pre := h.roc.pre (ballastR B.R)

end Quorum

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
