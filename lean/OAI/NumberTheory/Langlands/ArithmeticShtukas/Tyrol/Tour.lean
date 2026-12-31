module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.GatewayRide

/-! # Planning a full D trip and scoring it -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

structure Tour (T : Rail M f) (n : ℕ) (μ : Mist l y t)
    (w : Bool → Wing hp s f x b i) (d : Bronze M f x b i)
    (q : Series hp s x Q) (a : Q.dir.desk.Script) : Prop where
  post : Post T n x
  ready : Ready w d
  song : q.Sung μ T n
  elig : Q.dir.Eligible a

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a)

def Good (_ : Tour T n μ w d q a) (j : J) : Prop :=
  ∃ Y : Bay M Q (x.isle j), Y.Safe μ T n ∧
    ∀ e, Y.Hymn μ e (q e j)

lemma good : ∀ᶠ j in V.f, o.Good j := o.song

namespace Good

variable {o} {j} (h : o.Good j)
include h

abbrev bay := h.choose

lemma safe : h.bay.Safe μ T n := h.choose_spec.1

lemma hymn (e) : h.bay.Hymn μ e (q e j) := h.choose_spec.2 e

end Good
end Tour

namespace Bronze

/-- Fare gates over the final sample. -/
abbrev gates (M : Model t hp s l y) (x : Channel l y U V) (f : Face)
    (c : Cabin) (α : (x.hall c).Reads) :=
  M.booths f frame (x.hall c) (summit t f x c).data α


abbrev flight (d : Bronze M f x b i) (T : Rail M f)
    (c : Cabin) (α : {α // (x.hall c).Adept α}) :
    (home f b i).C ⟶ (mix V (gates M x f c α.val)).C :=
  d.climb T (summit t f x c) α ≫ T.scan V frame (x.hall c) (summit t f x c).data α.val

end Bronze

abbrev strand (j : J) := rowIn Index j

abbrev strandRead (x : Channel l y U V) (c : Cabin) (α : (x.hall c).Reads) (j : J) :
    (stop (x.isle j) c).Reads :=
  α.pre (strand j)

abbrev strandForm (x : Channel l y U V) (c : Cabin) (r : (x.hall c).Forms t) (j : J) :
    (stop (x.isle j) c).Forms t :=
  (x.hall c).form r (strand j)

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a)

open scoped Classical in
def wage (c : Cabin) (e : Deck frame) (r : (x.hall c).Forms t) (α : (x.hall c).Reads)
    (j : J) :
    (M.booths f frame (x.hall c) r α j).C.Obj → ℂ :=
  if h : o.Good j then
    h.bay.credit μ c e (strandForm x c r j) (strandRead x c α j) a
  else 0

abbrev fare (c : Cabin) (α : (x.hall c).Reads) :
    ∀ j, (Bronze.gates M x f c α j).C.Obj → ℂ :=
  o.wage c (baseCamp f) (summit t f x c).data α


def score (c : Cabin) (α : {α // (x.hall c).Adept α}) : (home f b i).C.Obj → ℂ :=
  Venue.bill V (Bronze.gates M x f c α.val) (d.flight T c α) (o.fare c α.val)

variable {o} {c : Cabin} {j : J}

lemma Good.wage (h : o.Good j) (e : Deck frame) (r : (x.hall c).Forms t) (α : (x.hall c).Reads) :
    o.wage c e r α j =
      h.bay.credit μ c e (strandForm x c r j) (strandRead x c α j) a :=
  dite_eq_left h

lemma Good.fare (h : o.Good j) (α : (x.hall c).Reads) :
    o.fare c α j =
      h.bay.royal μ c (strandRead x c α j) a :=
  h.wage _ _ α

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
