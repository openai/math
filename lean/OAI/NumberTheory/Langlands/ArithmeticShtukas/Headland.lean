module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD.Quay
public import OAI.NumberTheory.Langlands.Chinaware

/-!
# Every swarm is sheltered before leaving the endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac

open Cloud Vista

private lemma pack {C : Ac.{0}} [Abel C] {ι : Type} [Finite ι] {X Y : ι → C}
    (a : BiproData X) (b : BiproData Y) (q : ∀ i, Sq (X i) (Y i))
    (h : ∀ i, ∃ p : Pad (X i) (Y i), p.Fits (q i)) :
    Shelter (bundle a b q).hi := by
  choose p hp using h
  exact (stack_fits a b (.id _) (p := p) (q := q) hp).shelter

variable [Wires.ExtensionKit.{0,0}]

lemma Fleet.table_shelter (q : Fleet) (w) (p : q.PP) :
    Shelter (q.table w p).highA := by
  apply (q.ferry w).shelter
  intro i
  let a := q.bedA w (fun j => (q.setting w p j).X) i
  let b := (q.pier w p).a i
  change Shelter (((q.table w p).chartA i).pull ⊤)
  rw [Sq.pull_top]
  apply pack a b (fun j => (q.setting w p j).chartA i)
  intro j
  exact ⟨_, panelPad_fits (q.CA i) (q.A.eye w).eval _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open PIT Supply Place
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
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Arena

variable {a : Arena x t s U f D ι}

namespace Trail
variable (c : a.Trail) (p : Batch a.engine.N)


private lemma tusk_rim : (a.tusk p).q.rim false = (a.rd.quay p).top (a.j.dome t U) := by
  rw [Depot.top_eq]
  let d := a.rd.quay p
  let m := a.j.dome t U
  let q := fun i => a.rd.frame a.v (a.j.level i) (p i)
  change (m.plan.sq (High.air d.wall m) (High.air d.wire m) q).hi = _
  rw [ULPlan.sq_hi]
  exact congrArg _ (funext fun i => (a.rd.quay_fits a.v a.j.level p i).top)

lemma heartwood_top :
    (c.heartwood p).rim false =
      (a.rd.quay p).ceiling c.showpiece.ray (c.showpiece.rises a.j U) := by
  refine (c.firing.rim_home (a.tusk p) false).trans ?_
  exact congrArg (c.firing.rinse (a.tusk p)).down (tusk_rim p)

theorem shelter (cer : a.Ceramic) {x} (h : Swarm a.old.st x p) :
    Shelter ((a.rd.quay p).ceiling c.showpiece.ray (c.showpiece.rises a.j U)) := by
  rw [← c.heartwood_top,cer.gear c h]
  apply shelter_era
  intro i
  exact (c.foam i).table_shelter _ _

end Trail

def Anchor (a : Arena x t s U f D ι) (p : Batch a.engine.N) (z : x.Pose a.v) : Prop :=
  (a.rd.quay p).Protected z.ray (z.rises a.j U)

variable (p : Batch a.engine.N)

theorem Trail.anchor (c : a.Trail) (cer : a.Ceramic) {u} (h : Swarm a.old.st u p) :
    a.Anchor p c.showpiece :=
  (a.rd.quay p).protect _ _
    (.of_forall fun i => (c.showpiece.probe i).scalar)
    (c.shelter p cer h).time_taut

theorem anchor_guest {z : x.Pose a.v} (g : a.j.Guest a.v a.rd U z)
    (A : ∀ e s, a.Anchor p (x.pose a.v (x.ep e s))) : a.Anchor p z := by
  obtain ⟨e,g⟩ := g
  intro _ _ h
  let q := a.rd.quay p
  exact Coat.Program.Contrast.diamond q.wall g
    (q.top (a.j.dome t U)) (h.reduction q.wall).ker
    (fun s => A e s h)

theorem Ceramic.anchor [VelocityKit.{0}] (cer : a.Ceramic) (g : a.Ground) {u} (h : Swarm a.old.st u p)
    (w : x.Reads) : a.Anchor p (x.pose a.v w) :=
  anchor_guest p (a.j.guest _ _ _ _)
    (g.covers fun c => c.anchor p cer h)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
