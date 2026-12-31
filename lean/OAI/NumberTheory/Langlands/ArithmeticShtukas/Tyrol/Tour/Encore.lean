module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Finale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Invoice

/-!
# Endpoint score of the tour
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
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a) {c k : Cabin}

open scoped Classical in
def tips (c : Cabin) (e : Bool) (j) :
    (stalls hp s f x c e j).C.Obj → ℂ :=
  if h : o.Good j then (h.hymn e c).choose.wage a else 0

variable [Price.InitialAPI] [BookLaw] [OfficeLaw]

lemma tips_funded (c : Cabin) (e : Bool) :
    Funded V (stalls hp s f x c e) (o.tips c e) :=
  Funded.wage o.elig o.post.ci (light S f) (o.good.mono fun _ h =>
    ⟨_,(h.hymn e c).choose_spec.1,dite_eq_left h⟩)

lemma epic_tips (c : Cabin) (e : Bool) (σ) :
    (spanEpic M f x c e σ).collect 1 (pool V _ (o.tips c e)) =
      pool V _ (o.fare c ((x.hall c).ep e σ)) := by
  have p := o.funded (Roof.single f o.post.valid_tempo 0)
    (o.post.mount c) ((x.hall c).ep e σ)
  refine Funded.via p.crew (o.tips_funded c e) _ (o.good.mono ?_)
  intro j h
  constructor
  · exact o.post.rail.epic.passport (h.safe.crown_peak o.post.main c).toPort
      (h.safe.leaf_clear o.post.main c e).toPageOK
  · rw [h.fare,tips,dite_eq_left h]
    exact ((h.hymn e c).choose_spec.2 a o.elig).2 (σ ∘ strand j)

variable [BareLaw]


lemma echo_tips (c : Cabin) (e : Bool) :
    (spanEcho hp s f x c e).collect 1 (pool V _ (o.tips c e)) =
      pool V (destinations hp s f x e) (fun j => q e j a) := by
  have law : (depot B).Law := bareLaw ..
  have ox := o.post.oxygen
  have src : Crew V (destinations hp s f x e) :=
    ⟨o.post.ci,inferInstance,light S f,o.good.mono fun _ h =>
      law.base.bench ((h.ring c e).age ox).grown⟩
  refine Funded.via src (o.tips_funded c e) _ (o.good.mono ?_)
  intro j h
  constructor
  · have k := h.ring c e
    exact law.replay.passport (f := c.fstBurst frame) ⟨(k.age ox).grown,(k.echoed.age ox).grown⟩
  · rw [tips,dite_eq_left h]
    exact ((h.hymn e c).choose_spec.2 a o.elig).1

lemma score_ep [Theme.GrowLaw]
    (c : Cabin) (e : Bool) (σ) :
    o.score c ((x.hall c).adeptEp e σ) = q.endpoint (w e) a e := by
  have r := (o.tips_funded c e).charge
  unfold score Series.endpoint Venue.bill
  erw [← o.epic_tips c e σ,← o.echo_tips c e,← DMap.collect_one,← DMap.collect_one,
    ← r.collect_comp_one,← r.collect_comp_one,o.finale]

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
