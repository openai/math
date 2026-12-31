module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Crane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Squall
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Douse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Joule

/-! A year-by-year pair with two EP estimates gives the shuttle. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks

public lemma AtMost.congr {I : Type} {U : UFrame I} {u v : I → ℝ} {x y : ℝ}
    (h : AtMost U u x) (e : ∀ i, v i = u i) (r : y = x) :
    AtMost U v y :=
  r ▸ (funext e) ▸ h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

namespace Trail
variable {k : a.Trail}

variable {Y : I → Tokens}

abbrev loadAsh (a : k.Lantern Y) (i) : (k.shore i).Ash (deg (Y i)) :=
  fun j => a ⟨i,j⟩

def Storm (k : a.Trail) (d : Logs a.engine Y) (t : k.Lantern Y) :=
  ∀ i, (k.shore i).Squall (a.j.level i) (d i) (loadAsh t i)

variable {d : Logs a.engine Y} {t : k.Lantern Y}

lemma Storm.red (r : k.Storm d t) : Red a.old.st d :=
  .of_forall fun i => (r i).left

lemma Storm.ruddy (r : k.Storm d t) : Red k.edict.st t :=
  .of_forall fun v => (r v.1).right v.2

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma top_drop {b : Bench} (s : Socket b) {X : b.N} (d : Coal X) :
    gap ⊤ (s.eye.eval.map d.p).range = s.drought d ⊤ := by
  rw [Socket.drought,s.rcyl_top]

lemma Storm.wet (r : k.Storm d t) (w : k.Safety Y μ) :
    Watered k.edict.st k.office.lamp (fun v => μ v.1) t := by
  refine ⟨r.ruddy,w.echo.climb ?_ w.hi.ge.cost⟩
  exact .of_forall fun i => (r i).rains.congr (fun j =>
    top_drop ((k.shore i).A.socket (a.j.level i)) (loadAsh t i j)) rfl

lemma Storm.sparks {Z} (r : k.Storm d t) (w : k.Safety A μ)
    (e : ∀ᶠ i in U.f, deg (A i) + deg (Y i) = deg (Z i))
    {H : a.Deeds A} {K : a.Deeds Z} {S T} (h : k.Loan μ H S) (g : k.Loan μ K T)
    (s : OneSpark a.old.st μ d H K) :
    OneSpark k.edict.st (fun v => μ v.1) t S T := by
  refine w.echo.climb ?_ (((Bill.Fits.cost s).add h.ge.cost).add g.le.cost)
  refine e.mono fun i e => ((r i).sparks e (H i) (K i) (k.stack S i) (k.stack T i)).congr ?_ ?_
  · exact fun j => (k.office.lamp ⟨i,j⟩).joule_spark (k.engine.R ⟨i,j⟩)
      ((k.shore i).A.socket _).fit ((k.shore i).A.rich _) _ _ _ e _ _ _
  · exact congrArg (fun x => x+_+_)
      ((a.office.lamp i).joule_spark (a.engine.R i) ((k.shore i).D.socket _).fit
        ((k.shore i).D.rich _) _ _ _ e _ _ _)

def Stormy (k : a.Trail) := ∀ i, (k.shore i).Thunder (a.j.level i)

lemma Stormy.logs (b : k.Stormy) (Y : I → Tokens) :
    ∃ (d : Logs a.engine Y) (t : k.Lantern Y), k.Storm d t := by
  choose d t h using fun i => b i (deg (Y i))
  exact ⟨d,fun v => t v.1 v.2,h⟩

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
