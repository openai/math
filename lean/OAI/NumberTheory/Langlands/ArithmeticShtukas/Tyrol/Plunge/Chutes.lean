module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Plunges

/-!
# Assembly on the epic
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p} [JacketKit]

variable {μ : Mist l y t} {c : t.DayRights s l y Flt} {f : Face}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Cart Rise

open Snowball Lab Venue Emission Emporium
namespace Tyrol

namespace Plunge

variable {x : Rise l y (Σ _ : I, J)}
variable (q : Plunge μ c f U V x)


/-- At good rows, demand clearance with pivots. -/
def checklist : Checklist q.D q.A :=
  fun i _ _ _ v => ∀ k : q.Good i,
    v.Good (q.chuteRow k).passer ∧ v.Pivots (q.chuteRow k).office.lamp

lemma cleared {a b : Sparse q.D.flat}
    {e : (sparse q.D.flat).graph.edge a b} {v : Cart.Invoice Sigma.fst q.A.flat e} {α β}
    (wx : a.val.width = v.x'.val.width) (wz : a.val.width = v.z.val.width)
    (wy : b.val.width = v.y'.val.width) (h : Adapted q.D q.A q.checklist v α β) :
    v.Good q.chute.passer := by
  refine ⟨wx,wz,wy,?_,?_⟩
  · apply U.eventually_bind.mpr
    filter_upwards [h,q.good] with i ki g
    obtain ⟨_,r⟩ := ki
    exact (r g).1.square
  · apply U.eventually_bind.mpr
    filter_upwards [h,q.good] with i ki g
    obtain ⟨_,r⟩ := ki
    exact (r g).1.triangle


lemma honors : Honors Sigma.fst q.D.flat q.A.flat := by
  obtain ⟨p,_⟩ := q.pact.ferry q.h q.chute
  exact p

lemma honors_rows : ∀ᶠ i in U.f, Honors Sigma.fst (q.D.row i) (q.A.row i) := by
  filter_upwards [q.good] with i g
  obtain ⟨p,_⟩ := q.pact.ferry g.h (q.chuteRow g)
  exact p

lemma account : Nonempty (Account q.chute.passer q.honors
    (.id (relief q.φ)) (((gens q.src).pre (putSparse _ _)).post q.u.h)
    q.showRep) := by
  obtain ⟨_,_,w⟩ := q.pact.ferry q.h q.chute
  exact w.has

variable [MallKit]

lemma posts : ∀ᶠ i in U.f, Posts q.D q.A q.checklist i := by
  filter_upwards [q.good] with i g
  have w := q.pact.mall g.h
  refine ⟨le_rfl,w.supplied,_,_,w.sells (q.chuteRow g),?_⟩
  exact fun a b _ => ⟨a,b⟩

def path [ClapLaw] : Pathway q.D q.A q.checklist where
  honors := q.honors
  rows := q.honors_rows
  bridge := q.chute.passer
  assembly := assembles q.D_valid q.A_valid (q.pact.mall q.h).supplied q.posts q.cleared

variable [LatchKit] [CanvasLaw] [CastLaw]

lemma boards : ∀ᶠ i in U.f, Nonempty (Pathway.Plank (.id (relief q.φ))
    q.checklist i ((q.lines i).post (q.v i).h) (q.acts i)) := by
  filter_upwards [q.good] with i g
  obtain ⟨p,_,w⟩ := q.pact.ferry g.h (q.chuteRow g)
  refine ⟨p,(q.chuteRow g).passer,w.has.some,?_⟩
  intro _ _ _ _ a
  exact ⟨(a g).1,q.pact.pay g.h (q.chuteRow g) p (a g).2⟩

theorem square [BareLaw] [ClapLaw] [SealLaw] [Price.InitialAPI] [BookLaw] :
    q.Square := by
  have w := q.path.square (X := q.X) (Y := q.Y)
    (s := q.lines) (t := q.acts) (g := q.v) (m := .id (relief q.φ))
    (B := q.src) (W := q.tgt) (src := .id _) (tgt := q.showRep)
    (left := q.L) (right := q.R) (f := q.u)
    q.pins q.boards q.left q.right q.X_crew q.Y_crew q.fare q.fares
    q.sings.trim q.tgt_bounded q.dense q.account.some
  exact w

end Plunge
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
