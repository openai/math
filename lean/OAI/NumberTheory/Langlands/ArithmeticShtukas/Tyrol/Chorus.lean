module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Meridian
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet.IncomePool

/-!
# Reducing to wages script by script

Pass to the pools of endpoint Bounties, thus comparing incomes
at the cost of comparing each wage. We don't require Wing routes
to have any low-level functor passports; pulling back functions
on objects suffices for this comparison.
-/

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
open AG Ordnance ChartBook WTProgram

variable {R : Roster} {D : Wall.Shape R} [BM (Space R.k)] [WTProgram R]
variable {A : Ordnance D} {d : Dial D f}
variable {i₀ : R.I} {j₀ : ℕ} {u₀ : (D.profile i₀).Aux → ℕ}
variable {z₀ : MarkCH A.D.wtRep (D.profile i₀).word}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

abbrev Chorus (hp : m.Polished) (s : g.Shop) (x : Channel l y U V)
    (A : Ordnance D) (d : Dial D f) :=
  ∀ e j, (A.alcove d).Bounty (goal hp s f (x.isle j) e)

namespace Chorus

variable (c : Chorus hp s x A d)

abbrev series (r : A.Rig) : Series hp s x ((A.alcove d).q r) :=
  fun e j => (c e j).wage r

abbrev mix (e : Bool) := Bounty.group V (V := destinations hp s f x e) (c e)

def Harmonic (μ : Mist l y t) (T : Rail M f) (n : ℕ) : Prop :=
  ∀ r, (A.alcove d).shelf.Active r → (series c r).Sung μ T n

variable (st : State A d i₀ j₀ u₀)

structure Maps (_ : State A d i₀ j₀ u₀) (z₀ : MarkCH A.D.wtRep (D.profile i₀).word)
    (a : Tariff hp s l) : Prop where
  fleet (e) : ∃ k, Bounty.Fleet V (V := destinations hp s f x e) (c e) k
  fee (e) : ∀ᶠ j in V.f, a.fees f f (x.yaw e) x.raw j =
    (c e j).income i₀ j₀ u₀ z₀

variable [Price.InitialAPI] [BookLaw]
variable {c st} {a : Tariff hp s l}

omit [Brew] [Blend] in
theorem pay (m : Maps c st z₀ a) (w : Wing hp s f x b i) (e) :
    w.pay a e = (w.route e).pull ((mix c e).income i₀ j₀ u₀ z₀) := by
  obtain ⟨_,h⟩ := m.fleet e
  rw [mix,h.income_pool st]
  apply congrArg (w.route e).pull
  exact BUP.take_ae_eq _ (m.fee e)

theorem compare (g : Crossing M f x μ T n)
    (hc : Maps c st z₀ a) (ha : Harmonic c μ T n)
    {w : Bool → Wing hp s f x b i} {r} (h : Ready (M := M) w r) :
    (w false).pay a false = (w true).pay a true := by
  rw [pay hc,pay hc]
  funext X
  let Y := fun e => ((w e).route e).h.obj X

  obtain ⟨_,c₁⟩ := hc.fleet false
  obtain ⟨_,c₂⟩ := hc.fleet true
  have t₁ := c₁.group_pays.trusted (Y false) c₁.crew.mix
  have t₂ := c₂.group_pays.trusted (Y true) c₂.crew.mix
  have eq := st.linear 1 0 t₁ t₂ t₁
    (fun _ _ hs => by
      rw [one_mul,zero_mul,add_zero]
      exact congrFun (g (ha _ hs.1) h hs.2) X)
    z₀
  rw [one_mul,zero_mul,add_zero] at eq
  exact eq

variable [CrossingLaw]

theorem winter (post : Post T n x)
    (hc : Maps c st z₀ a) (ha : Harmonic c μ T n) :
    Winter M f x a where
  alpine := post.alpine
  area _ c p v := (post.alpine.snow c p v).toArea
  compare _ _ p v e f l :=
    Chorus.compare (CrossingLaw.cross μ post) hc ha ⟨p,v,⟨_,_,_,e⟩,f,l⟩

end Chorus
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
