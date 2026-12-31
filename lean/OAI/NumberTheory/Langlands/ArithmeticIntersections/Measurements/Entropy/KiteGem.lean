module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite.Flight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Warrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Gem

/-!
# Identifying the launch pad with the literal quiver

Even if sensors in another apartment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter NumberField MeasureTheory
open Real (log exp)
open scoped Topology RealInnerProductSpace Classical

set_option autoImplicit false

namespace Desk

variable [VerticalSystem] {V : Venue}

/-- Gem portfolio: read at ticks 0,1,2 and CENTER it. -/
def jewel {I L} [Finite L] (g : Gem V I L) (σ : Scale) : Pad V L :=
  (g.quiver.board (σ ∘ Fin.val)).vert (-g.forward (σ ∘ Fin.val))

end Desk

namespace Literal.Gem

def slots {ρ} (h : frame.Realizes ρ) : Kite.Slots :=
  ⟨ρ 0,ρ 1,ρ 2,h _ _ (show (0 : C) < 1 by decide),h _ _ (show (1 : C) < 2 by decide)⟩

def main : Kite.Slots := ⟨0,1,2,by decide,by decide⟩

variable [VerticalSystem] {V : Venue} {I X : Type}

def kite (g : Gem V I X) : Kite I X :=
  ⟨g.o,g.band,g.root,g.P,g.y⟩

abbrev sky (g : Gem V I X) : Venue := {V with ap := g.ap}

variable [Finite X] (g : Gem V I X)

lemma separates : g.quiver.Separates := by
  intro a b h
  exact h g.port (by simp [quiver])

lemma back_sled (τ) :
    g.back.half .sled τ =
      record (g.ap.site (τ 0 • -g.o.axis)) (sparkCode X) := by
  unfold back Rod.post Rod.bare Rod.half Rod.sled
  simp [Rod.site,Dial.tick,Apt.site,mul_comm,sparkCode]

lemma wall_sled (i τ) :
    (g.wall i).half .sled τ =
      record (g.ap.site (τ 0 • g.hood.wall g.o i)) (sparkCode X) := by
  unfold wall Rod.bare Rod.half Rod.sled
  simp [Rod.site,Dial.tick,Apt.site,mul_comm,sparkCode]


lemma start_sled (τ : C → ℝ) :
    g.initial.half .sled τ =
      ⨆ z : g.hood.vertices g.o (τ 0), record (g.ap.site z) (sparkCode X) := by
  rw [initial]
  have z :
      (Rod.post (V := V) 0 (info id)).half .sled τ = record (g.ap.site 0) (sparkCode X) := by
    simp [Rod.post,Rod.bare,Rod.half,Rod.sled,Rod.site,Apt.site,sparkCode]
  apply eq_of_forall_ge_iff
  intro S
  simp [z,g.back_sled,g.wall_sled,Quiver.half_finsum,
    Hood.vertices,g.hood.mem_wings,or_imp,forall_and,Hood.edgeVec]
  rw [Option.forall]
  simp [and_left_comm]

lemma port_sled (τ : C → ℝ) :
    g.port.half .sled τ = axis (sparkCode X) (g.o.sign * τ 2) := by
  simp [port,Rod.post,Rod.bare,Rod.half,Rod.sled,Rod.site,Apt.site,forward,Dial.tick,axis,sparkCode]

variable [Finite I]

lemma sled (τ : C → ℝ) :
    g.quiver.half .sled τ =
      (⨆ z : g.hood.vertices g.o (τ 0), record (g.ap.site z) (sparkCode X)) ⊔
        axis (sparkCode X) (g.o.sign * τ 2) := by
  simp only [quiver, Quiver.half_add, Quiver.half_finsum, Quiver.half_singleton,
    g.start_sled,g.port_sled]
  refine congrArg (· ⊔ _) (sup_eq_left.mpr ?_)
  apply iSup_le
  intro i
  apply le_iSup_of_le ⟨_,g.hood.vertices_zero _ _⟩
  simp [duplicate,Rod.half,Rod.sled,Rod.site,Apt.site,sparkCode]


def lid (p : Kite.Slots) (r : I → ℝ) : Stack V X :=
  g.kite.lid (V := g.sky) p r

set_option backward.isDefEq.respectTransparency.types false in
lemma lid_zero {ρ} (h : frame.Realizes ρ) (r σ) :
    g.lid (slots h) r σ 0 = g.quiver.half .lid (σ ∘ ρ) := by
  simp [quiver,initial,port,wall,back,Rod.post,Rod.bare,Quiver.half_finsum,
    Rod.half,Rod.lid,duplicate,lid,Kite.lid,Kite.mast,Pennant.panel]
  unfold Kite.form
  simp
  rfl

lemma crossing {ρ} (h : frame.Realizes ρ) (r) :
    shell g.quiver ρ (g.lid (slots h) r) = g.kite.fly (V := g.sky) g.hood (slots h) r := by
  funext σ d
  rw [shell,g.sled,sup_right_comm,Kite.fly,reveal_eq]
  simp [Post.send,Post.time,hub]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma crossing_jewel (a : g.ap = V.ap) (r : I → ℝ) :
    focus (g.kite.fly g.hood main r) (g.kite.crest main).clock = jewel g := by
  have hr : frame.Realizes Fin.val := fun _ _ => id
  have eq : shell g.quiver Fin.val (g.lid main r) = g.kite.fly (V := V) g.hood main r := by
    let f (ap : Apt V.N) : Stack V X := g.kite.fly (V := {V with ap}) g.hood main r
    calc
      _ = g.kite.fly (V := g.sky) g.hood main r := g.crossing hr r
      _ = _ := congrArg f a
  rw [← eq]
  funext σ
  rw [focus,Raster.vert,plate,shell,show g.lid main r σ 0 = _ from g.lid_zero hr _ _,← Quiver.split]
  simp [Kite.crest,Post.next,hub,jewel,forward,Dial.tick,main,kite]



end Literal.Gem
namespace Literal.Gem

variable [VerticalSystem] [SaveAPI] {V : Venue} {I X : Type}
  [Finite X] [Nonempty X] [Fintype I]
  (g : Gem V I X)

lemma cover {ρ} (h : frame.Realizes ρ) {r} (hr : 0 ≤ r) :
    Cover g.quiver ρ (g.lid (slots h) r) where
  zero := g.lid_zero h r
  stable := by
    have s := g.kite.stable (slots h) (V := g.sky) g.allowed hr
    refine ⟨s.sparse,?_,s.arc,s.ok⟩
    simp only [g.lid_zero]
    exact (g.quiver.fair_lid.stable ρ).shape
  slots := by
    intro x y e
    funext
    unfold lid Kite.lid
    rw [show x (slots h).t = _ from congrFun e 1]
    rfl

lemma funded (cl : ∀ p, g.kite.Cleared g.hood p g.sky g.fee) :
    Funded g.file := by
  intro ρ h
  obtain ⟨r,hr,b⟩ := g.kite.cleared_fly (V := g.sky) g.hood (slots h) g.allowed (cl _)
  have c := g.cover h hr
  refine ⟨_,g.kite.levy g.hood r,g.separates,c,c.sound g.separates,?_,?_,?_⟩ <;>
    erw [g.crossing]
  · exact b.drop
  · exact b.comparison
  · exact b.paid

set_option backward.isDefEq.respectTransparency.types false in
lemma fired (C : Cone) (r' : Lengths) (ap : g.ap = V.ap) (hood : g.hood = (C.hood r'))
    (cl : g.kite.Cleared g.hood main V g.fee) :
    ∃ (A : Stack V X) (r e : ℝ), plate A = jewel g ∧ Badge A r g.fee g.fee ∧
      Ready A {⟨hub g.o,sparkCode X,e⟩} ∧ g.kite.gain (C.hood r') ≤ e ∧
      (∀ w : View V, w.Typed (focus A 0) g.o C (sparkCode X)) ∧
      ∀ i (w : View V), w.Tag (focus A 0) g.P g.o (g.band i).a (g.band i).b 1 (g.y i) := by
  obtain ⟨r,hr,b⟩ := g.kite.cleared_fly _ _ g.allowed cl
  let d := (g.kite.crest main).clock
  have s := g.kite.ready g.hood main g.allowed hr
  have f := focus_lift (g.kite.fly (V := V) g.hood main r) d (-d)
  erw [add_neg_cancel d] at f
  refine ⟨liftBy (-d) (g.kite.fly g.hood main r),_,g.kite.yieldAt (V := V) g.hood main,
    g.crossing_jewel ap r,b.lift (-d),?_,(by rw [← hood]; exact g.kite.gain_le g.hood main g.allowed),?_,?_⟩
  · have u := s.lift (-d)
    simp [Cast.lift,Actor.lift,Post.lift] at u
    erw [add_neg_cancel d] at u
    exact u
  · rw [f,hood]
    exact g.kite.fly_typed _ _ _
  · rw [f]
    exact g.kite.fly_tags _ _

end Literal.Gem

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
