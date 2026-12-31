module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Invoice

/-!
# Scores agree upon recore

Rolling to the summit and paying the invoice is independent of
the exact camp of final tempo. Thus after swinging to the new
cabin we may settle at the new summit rather than at the painted
records in the ride square.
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

variable {p₁ p₂ : (x.hall c).Camp (stage V) t}

abbrev bill (p₁ : (x.hall c).Camp (stage V) t)
    (α : {α // (x.hall c).Adept α}) :=
  (d.climb T p₁ α).collect 1 (o.invoice c {flag f p₁.name} p₁.data α.val)

variable [Theme.GrowLaw] [Price.InitialAPI] [BookLaw] [OfficeLaw] [SealLaw]

omit [Theme.GrowLaw] [SealLaw] in
lemma score_eq (α : {α // (x.hall c).Adept α}) :
    o.score c α = o.bill (summit t f x c) α := by
  have ch := (o.funded (Roof.single f o.post.valid_tempo 0)
    (o.post.mount c) α.val).charge
  unfold score Venue.bill
  rw [← DMap.collect_one]
  exact ch.collect_comp_one (d.climb T (summit t f x c) α) _

open scoped Classical in
private lemma bill_tile {r} (j : ((x.hall c).chart (stage V) t f).Tile p₁ p₂ r)
    (t₁ : p₁.tempo = finalTempo V) (t₂ : p₂.tempo = finalTempo V)
    (α : {α // (x.hall c).Adept α}) :
    o.bill p₁ α = o.bill p₂ α := by

  have e₁ : p₁.card f = flagUp f p₁.name V := congrArg (Card.mk · f _) t₁
  have e₂ : p₂.card f = flagUp f p₂.name V := congrArg (Card.mk · f _) t₂
  have tv := o.post.valid_tempo
  have r₁ : Roof f {p₁.card f} {flag f p₁.name} := e₁.symm ▸ Roof.single f tv _
  have r₂ : Roof f {p₂.card f} {flag f p₂.name} := e₂.symm ▸ Roof.single f tv _
  have pair : Roof f {p₁.card f,p₂.card f} {flag f p₁.name,flag f p₂.name} := by
    rw [e₁,e₂]
    exact Roof.pair f tv j.ne
  have g := o.post.climate c
  have k₁ := g.incl j.inc₁
  have k₂ := g.incl j.inc₂
  have ch := o.invoice_charge pair k₁.tgt α.val
  rw [bill,bill,← o.hop_invoice r₁ pair k₁ (by simp), ← o.hop_invoice r₂ pair k₂ (by simp),
    ← ch.collect_comp_one, ← ch.collect_comp_one,
    ← o.ready.climb_trans o.post (g.dock j.src) (g.dock j.tgt)
      (t₁.symm ▸ o.ready.advance o.post c) j.step.1,
    Category.assoc (d.climb T p₁ α),o.post.expedition.tile g j]

lemma bill_eq {y : (x.hall c).Camp (stage V) t}
    (k : Dock f y) (t₂ : y.tempo = finalTempo V)
    (α : {α // (x.hall c).Adept α}) :
    o.score c α = o.bill y α := by
  have j := o.post.mount c
  obtain ⟨k',_,_,p₁,p₂⟩ := (o.post.expedition.valid (o.post.climate c)).via_hybrid
    j.apt k.apt t₂.ge (k := y.name + 1) (Nat.zero_ne_add_one _) (Nat.succ_ne_self _)
  have eq : hybrid (finalTempo V) y.tempo = finalTempo V :=
    congrArg (hybrid (finalTempo V)) t₂
  rw [o.score_eq]
  exact (o.bill_tile p₁ rfl eq α).trans (o.bill_tile p₂ eq t₂ α)

lemma score_recore {ρ : k.Reindex c}
    (α : {α // (x.hall c).Adept α}) (β : {β // (x.hall k).Adept β})
    (rel : Policy.Recore ρ α.val β.val) :
    o.score c α = o.score k β := by
  have h := o.post.mount c
  have h' : Dock f (M.draw (x := x.hall c) ρ (summit t f x c)) :=
    o.post.expedition.draw ρ h
  have g := Roof.single (V := V) f o.post.valid_tempo 0
  have ch := o.invoice_charge (c := k) g h' β.val
  erw [o.score_eq,o.bill_eq (c := k) h' rfl β,bill,
    ← o.swing_invoice g h rel,← ch.collect_comp_one,
    o.ready.climb_swing o.post h (o.ready.advance o.post c) rel]
  rfl

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
