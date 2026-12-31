module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Channel
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Peg
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing

/-!
# Decoded cap diagram data for FIN

A band set is the kit (with wing) and its underlying scalar cap
system, with the finite axes chosen. A trio chooses the board and depth of the
pilot and supplies two transfers on edges: movement at the chosen deep width,
and a paid wing flap at width 0. The eye theorem will ask for the flap and
an ancillary kit transfer to be envelope hops and for agreement after paying.
All the edge caps in this interface use the timer at the root axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

variable (U p ι) in
structure BandSet where
  kit : Kit p ι
  wing : kit.Wing
  g : Gleam p U (tack K)
  J : Finset ℕ

variable (B : BandSet U p ι)

namespace BandSet

variable (b : Board)

abbrev view (e : Edge B.J) (w : Win) : Venue p U where
  x := e.x
  y := e.y
  e := side K w
  lx n := B.g.lit n _
  ly n := B.g.lit n _

abbrev house (e : Edge B.J) := B.view e (b.win e)

abbrev vertex (x : ↥B.J) := booth U p x
abbrev edge (e : Edge B.J) := row (B.house b e)

variable (d : Holes)
abbrev root (e : Edge B.J) := B.edge b e (-drip K e.x d)
abbrev leaf (e : Edge B.J) := B.edge b e (-drip K e.y d)

end BandSet

structure Trio (b : Board) (d : Holes) where
  nonneg : 0 ≤ d
  pair (e) : (B.house b e).PairGood
  move (e) : (ι → (B.leaf b d e).signal) →ₗ[R] (ι → (B.root b d e).signal)
  fee : Edge B.J → Holes
  small (e) : fee e ≤ 0
  flap (e) : Matrix B.kit.Wide B.kit.Wide
    ((B.edge b e 0).line ⟶l (B.root b (fee e) e).line)

namespace Trio

variable {B} {b : Board} {d : Holes} (T : Trio B b d)

abbrev price (e) := -drip K (e.x : ℕ) (T.fee e)
abbrev paid (e) := B.edge b e (T.price e)

variable (e : Edge B.J)

lemma charge : 0 ≤ T.price e :=
  neg_nonneg.mpr (by simpa using drip_mono K e.x (T.small e))

include T in
lemma free (x : ℕ) : -drip K x d ≤ 0 :=
  neg_nonpos.mpr (drip_nonneg _ _ T.nonneg)

lemma cost (x : ℕ) : -drip K x d ≤ T.price e :=
  (T.free x).trans (T.charge e)

include T

lemma lift (x : ↥B.J) : (B.vertex x (-drip K x d)).To (B.vertex x 0) :=
  connect _ _ rfl le_rfl (T.free x)

lemma lanes (a : Paint K) :
    (B.vertex e.x a).To (B.edge b e a) ∧ (B.vertex e.y a).To (B.edge b e a) :=
  ⟨left (B.house b e) le_rfl,right (B.house b e) (T.pair e) le_rfl⟩

lemma pass : (B.leaf b d e).To (B.edge b e 0) :=
  connect _ _ rfl le_rfl (T.free _)

lemma pay : (B.root b d e).To (T.paid e) :=
  connect _ _ rfl le_rfl (T.cost _ _)

lemma coin : (B.edge b e 0).To (T.paid e) :=
  connect _ _ rfl le_rfl (T.charge _)

/-- Push the move to the paid width. -/
def Agrees
    (M : Matrix ι ι ((B.edge b e 0).line ⟶l (T.paid e).line)) : Prop :=
  ∀ v, duct p M (fun i => wire (T.pass e) (v i)) =
    fun i => wire (T.pay e) (T.move e v i)

end Trio

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
