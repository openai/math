module

public import OAI.NumberTheory.Langlands.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Slot.Cistern

/-! # Reading a fee from an annual spring

Use the same fountain (width family) as in the unaryWT comparison;
spray the plain desk in the twilight tables, at the visible arc.
The fee uses a different desk; concordance by recall on this same snap
at each width separately.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission AG
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {y : ℕ → g.setup.QuakeShape}

abbrev Config.lateOffice (g : Config F) {l : g.setup.Scope p}
    (B : (l.twilight floor).Tables) {y} (t : Terrain l y) (j : ℕ) :=
  B.table _ (g.sash_sound l (t.venue.tag j))

abbrev Config.lateDesk (g : Config F) {l : g.setup.Scope p}
    (B : (l.twilight floor).Tables) {y} (t : Terrain l y) (j : ℕ) (c : Face) :=
  (g.lateOffice B t j).plain c (t.sched.paint c)

namespace Sash

variable [Serre.Available.{0}] {o : x.Slot H} {k : Census}
    {B : (l.twilight floor).Tables} {r : Sash g l floor}
    {t : Terrain l y} {j : ℕ} {c : Face}

variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
    [WTCoarsenAPI (l.roster Unit)]

lemma Hired.spout
    (rdy : r.Hired k) (tab : B.Enamel k)
    (v : o.Serves (k.emblem l))
    (fit : t.Fits c) (prom : r.Prom t j c)
    (late : (l.twilight floor).Fits (t.venue.quake j))
    {W} (h : 1 ≤ W) (n : Seal.Mode) (z : g.HolderClass l) :
    (r.honor z n o).fee c c t W =
      ((o.fountain n).spray (g.lateDesk B t j c) t W).income () (g.clock.totalDim / 2) 0 z := by
  rw [r.honor_fee _ _ _ _ prom.slots _ h, Film.Fountain.spray,
    o.spring _ _ _ h _ _ prom.slots]
  exact rdy.earning_late tab (v.year h)
    (rdy.issue v h (v.evergreen.spots prom.nonempty le_rfl fit) prom.toHolds).admitted
    prom late z n

end Sash
end OAI.NumberTheory.Langlands.ArithmeticShtukas
