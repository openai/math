module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Grant
public import OAI.NumberTheory.Langlands.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price

/-!
# Paying the granted price

For a unary stage with no auxiliary legs, the price contracts against
a single creator correspondence. At an arc-stage shape the creator
comes from the mosaic of the low and high letters. Here we keep
track of transporting this mosaic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Wall.Ordnance.ChartBook

open AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WTProgram

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {V : Lab.Venue (orthant σ)}

theorem Bounty.price_no_aux
    (p : (A.alcove d).Bounty V) (i : R.I) (no_aux : IsEmpty (S.profile i).Aux) (j : ℕ)
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word)
    (Z : V.C.Obj) (w) :
    p.price i j made Z w =
      p.income i j 0 (MarkCH.act _ (made 0) (MarkCH.std _ w)) Z := by
  rw [p.price_apply, show Finset.Iic (S.profile i).dim = {0} from ?_, Finset.sum_singleton]
  ext x
  rw [Finset.mem_Iic, Finset.mem_singleton]
  exact ⟨fun _ => Subsingleton.elim .., fun _ => (Subsingleton.elim ..).le⟩

end Wall.Ordnance.ChartBook
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

open AG AG.Space

namespace Config

variable (g l)

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale]

abbrev Creator :=
  (((g.arcForm l).profile ()).Aux → ℕ) → Corr p.val l.ground.k [] ((g.arcForm l).profile ()).word

/-- Signature needed of the creator correspondence. -/
def Issues (made : g.Creator l) : Prop :=
  ∀ w : l.Weight, g.grant l w =
    MarkCH.act (l.setting Unit).wtRep (made 0) (MarkCH.std _ (l.weightsUnit w))

omit [GenericKit] in
theorem issues_mosaic (made : g.Creator l)
    {a : Mosaic ((g.arcForm l).profile ()).word}
    (he : HEq a (g.d.mosaic g.setup.hn)) (he₀ : made 0 = a.create p.val l.ground.k) :
    g.Issues l made := by
  intro w
  rw [he₀]
  exact g.grant_mosaic l he w

end Config

namespace Sash

variable {b : Album x U} {B : (l.twilight floor).Tables} {k : Census}
    [Serre.Available.{0}]

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale]

variable [WTProgram (l.roster Unit)]
    (r : Sash g l floor) {made : g.Creator l} (paid : g.Issues l made)

include paid

/-- The grant earns the price. -/
theorem earning_grant (a : b.Snap) (j : ℕ) (c : Face) (n : Seal.Mode) (w : l.Weight) (Z) :
    r.earning (g.grant l w) n a j c Z =
      ((r.photo a j c).bounty n).price () (g.clock.totalDim / 2) made Z (l.weightsUnit w) := by
  rw [Ordnance.ChartBook.Bounty.price_no_aux _ _ (g.holder_no_aux l),paid]

variable [WTCoarsenAPI (l.roster Unit)] {r}
    {a : b.Snap} {j : ℕ} {c : Face}

/-- The grant earns the twilight price. -/
theorem Hired.earning_grant_late
    (rdy : r.Hired k) (tab : B.Enamel k)
    (reg : b.Registers (k.emblem l))
    (adm : (r.photo a j c).Admitted (k.emblem l))
    (prom : r.Prom a.t j c)
    (late : (l.twilight floor).Fits (a.t.venue.quake j))
    (n : Seal.Mode) (w : l.Weight) (Z) :
    r.earning (g.grant l w) n a j c Z =
      ((g.latePhoto B a j c).bounty n).price () (g.clock.totalDim / 2) made Z (l.weightsUnit w) := by
  rw [rdy.earning_late tab reg adm prom late,
    Ordnance.ChartBook.Bounty.price_no_aux _ _ (g.holder_no_aux l),paid]

variable {o : x.Slot H} {y : ℕ → g.setup.QuakeShape}
    {t : Terrain l y}

/-- At year's end, the honored grant is the twilight price. -/
theorem Hired.payout
    (rdy : r.Hired k) (tab : B.Enamel k)
    (v : o.Serves (k.emblem l))
    {f : Face} (le : c ⊆ f) (fit : t.Fits f)
    (prom : r.Prom t j c)
    (late : (l.twilight floor).Fits (t.venue.quake j))
    {W} (h : 1 ≤ W) (n : Seal.Mode) (w : l.Weight) (Z) :
    (r.honor (g.grant l w) n o).fee c f t W Z =
      ((g.latePhoto B (o.stop h t (P.film.pad f t)) j c).bounty n).price ()
        (g.clock.totalDim / 2) made Z (l.weightsUnit w) := by
  rw [r.honor_fee _ _ _ _ prom.slots _ h]
  exact rdy.earning_grant_late paid tab (v.year h)
    (rdy.issue v h (v.evergreen.spots prom.nonempty le fit) prom.toHolds).admitted
    prom late n w Z

end Sash
end OAI.NumberTheory.Langlands.ArithmeticShtukas
