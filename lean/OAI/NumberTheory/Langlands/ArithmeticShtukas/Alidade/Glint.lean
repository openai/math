module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Daystar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Trace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Beam
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Spread

/-!
# Daystar at a given rate
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic
open Film.Fountain

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space Q.scope.ground.k)] [Biv (Space Q.scope.ground.k)]
variable [Good (pt Q.scope.ground.k)]
variable [MarkActionLaws d.p Q.scope.ground.k g.n g.setup.Emb]
variable [Crossing d.p Q.scope.ground.k g.n g.setup.Emb]
variable [WTProgram (Q.scope.roster Unit)]
variable {s : Sunset Q.scope} {roots : g.setup.Emb → Fin g.n → ℂˣ}

variable {p : AbsPlan g K} {x y : Palette g.clock mainU} {i j : R.Pad mainU}
    {X Y : Col → g.clock.Color} {l u : Fold g.d.Leg}

omit [Serre.Available] in
lemma Aim.aims {n} (w : Aim d l u X p R n x i) :
    Lens.Aims (ray d l u X) p R n x i := w

variable {b : s.Tables} {border : Legend.Patch Q.scope}
    {r : Q.RHitch R} {f : Q.film.Fountain D} {m : Multiplier} {n : ℕ}
    {a : Ticket Q.scope → Q.film.Tariff D}


structure Glint (b : s.Tables) (border : Legend.Patch Q.scope)
    (r : Q.RHitch R) (f : Q.film.Fountain D)
    (a : Ticket Q.scope → Q.film.Tariff D) (m : Multiplier) (n : ℕ) : Prop
    extends Daystar b border f a where
  crew : Crew D R d
  dawn : Dawn r border f m n (level r m f)

namespace Glint
variable (h : Glint b border r f a m n)
include h

theorem eligible (w : Aim d l u X p R n x i) : Eligible s l u X x.shape where
  fits := w.fits_bank _
  nonempty := w.look.ne
  sunset := h.horizon _ _ w.visit.left.nonneg
  divided := w.divided _
  brackets := w.brackets _
  visits := w.fits
  solo e := by subst u; exact w.valid ..

theorem face (w : Aim d l l X p R n x i) :
    Source border (leeward b l X x.shape) ((ray d l l X).terrain Q) n :=
  ⟨(h.eligible w).active h.ready w.look.slots,(h.eligible w).fits⟩

theorem verge (w : Aim d l u X p R n x i) :
    Source border (windward b l u X x.shape) ((ray d l u X).terrain Q) n :=
  ⟨(h.eligible w).active_pair h.ready w.look.slots,(h.eligible w).fits⟩

theorem trusted (w : Aim d l l X p R n x i) (M) :
    (leeward b l X x.shape).book.Trusted
      (((level r m f).pot p.vista i (ray d l l X) (leeward b l X x.shape)).stamp M) :=
  h.dawn.trusted w.aims (h.crew w.aims) (h.face w) _

theorem staff (w : Aim d l u X p R n x i) : (R.hub D x.shape i).Staffed :=
  h.crew w.aims

end Glint

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
