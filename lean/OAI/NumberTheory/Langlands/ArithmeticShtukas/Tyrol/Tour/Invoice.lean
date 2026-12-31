module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Balcony
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Funded.PaidRange

/-! # Paying at a roof layout -/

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

abbrev invoice (c : Cabin) (e : Deck frame) (r : (x.hall c).Forms t)
    (α : (x.hall c).Reads) :=
  (T.scan V frame (x.hall c) r α).collect 1
    (pool V (M.booths f frame (x.hall c) r α) (o.wage c e r α))

variable [Price.InitialAPI] [BookLaw] [OfficeLaw]
variable {D₀ D₁ : Deck (stage V)} {e₀ e₁ : Deck frame}
variable {r r' : (x.hall c).Forms t}

lemma funded (g : Roof f D₀ e₀) (h : (x.hall c).Port t f D₀ r) (α) :
    Funded V (M.booths f frame (x.hall c) r α) (o.wage c e₀ r α) :=
  Funded.wage o.elig o.post.ci n <|
    (o.good.and (o.choir_rows g h)).mono fun _ ⟨v,p⟩ =>
      ⟨_,v.safe.certified p _,v.wage _ _ _⟩

lemma invoice_charge (g : Roof f D₀ e₀) (h : (x.hall c).Port t f D₀ r) (α) :
    IsCharge (C := ((M.pod (stage V) (x.hall c) f r).v α).C.triCat) (o.invoice c e₀ r α) :=
  (o.funded g h α).charge.collect _ _

variable [SealLaw]


lemma hop_invoice (g : Roof f D₀ e₀) (g' : Roof f D₁ e₁)
    (h : (x.hall c).Incl t f D₀ r D₁ r') (le : e₀ ⊆ e₁)
    (α) :
    (T.hop (stage V) (x.hall c) r r' α).collect 1 (o.invoice c e₁ r' α) =
      o.invoice c e₀ r α := by
  have s := o.funded g h.src α
  have t := o.funded g' h.tgt α
  have ae := o.choir_incl g g' h le
  rw [invoice,← t.charge.collect_comp_one,
    o.post.rail.square (o.choir g h.src) (o.choir g' h.tgt) h ae,
    t.charge.collect_comp_one]
  exact congrArg _ <| Funded.via s.crew t _ ((o.good.and ae).mono fun _ ⟨v,p⟩ =>
    ⟨(o.post.rail.hop p).passport _,by
      rw [v.wage,v.wage]
      exact v.safe.hop_credit o.elig p _⟩)

lemma swing_invoice (g : Roof f D₀ e₀)
    (h : (x.hall c).Port t f D₀ r)
    {ρ : k.Reindex c} {α : (x.hall c).Reads} {β : (x.hall k).Reads}
    (rel : Policy.Recore ρ α β) :
    (M.swing (stage V) (x.hall c) f ρ r α β).collect 1
        (o.invoice k e₀ (M.paint (x.hall c) ρ r) β) =
      o.invoice c e₀ r α := by
  have hh : (x.hall k).Port t f D₀ _ := o.post.paint.port h ρ
  have s := o.funded g h α
  have z := o.funded g hh β

  have eq := o.post.rail.recore.scan (o.choir g h) (o.choir g hh) rfl rel
  rw [invoice,Model.swing,← z.charge.collect_comp_one,← eq,z.charge.collect_comp_one]
  refine congrArg _ <| Funded.via s.crew z _ ?_
  filter_upwards [o.good,o.choir_rows g h,o.choir_rows g hh] with j v p b
  have rr : Policy.Recore ρ (strandRead x c α j) (strandRead x k β j) := by
    cases rel
    constructor
  refine ⟨o.post.rail.recore.passport p b rfl rr,?_⟩
  rw [v.wage,v.wage]
  exact v.safe.recore_credit o.elig p b rfl rr

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
