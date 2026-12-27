module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Tube

/-!
# One step of resolution on exact data

Functorial syzygy step with simultaneous choice for finitely many
short sequences; includes lowered dimension bound and control of
packability upon restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Coupon
open AlgebraicGeometry Fabric

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  {A : Aces C} {B : Aces D} {X U Y : QP ℚ}
  {F : C ⥤ Fabric X}
  {e : U ⟶ X} {p : X ⟶ Y} {c : Y.space.AffChart} {n : ℕ}

/-- Test finitely many short sequences with one parameter. -/
theorem eventually_short {I : Type*} {l : Filter I}
    {P : ∀ (_ : I) ⦃a b c : C⦄, (a ⟶ b) → (b ⟶ c) → Prop}
    (ha : A.Few)
    (h : ∀ ⦃a b c : C⦄ ⦃f : a ⟶ b⦄ ⦃g : b ⟶ c⦄,
      A.short f g → ∀ᶠ i in l, P i f g) :
    ∀ᶠ i in l, ∀ ⦃a b c : C⦄ ⦃f : a ⟶ b⦄ ⦃g : b ⟶ c⦄,
      A.short f g → P i f g := by
  have := ha.2.to_subtype
  have e : ∀ᶠ i in l, ∀ p : {p | A.Trail p},
      P i (p.1.map Aces.Peg.lm) (p.1.map Aces.Peg.mr) :=
    eventually_all.mpr fun p => h p.2
  exact e.mono fun _ k _ _ _ f g s => k ⟨Aces.Peg.walk f g, s⟩

structure Floss (A : Aces C) (e : U ⟶ X) (F : C ⥤ Fabric X) : Prop where
  short ⦃a b c : C⦄ ⦃f : a ⟶ b⦄ ⦃g : b ⟶ c⦄ :
    A.short f g → Short (F.map f) (F.map g)
  pack x : ((F.obj x).pull e).Pack

structure Plump (A : Aces C) (F : C ⥤ Fabric X) : Prop where
  short ⦃a b c : C⦄ ⦃f : a ⟶ b⦄ ⦃g : b ⟶ c⦄ :
    A.short f g → Short (F.map f) (F.map g)
  pack x : (F.obj x).Pack

theorem Floss.pre (h : Floss A e F) {G} (hok : B.OK A G) :
    Floss B e (G ⋙ F) :=
  ⟨fun _ _ _ _ _ k => h.short (hok k), fun _ => h.pack _⟩

theorem Plump.pre (h : Plump A F) {G} (hok : B.OK A G) :
    Plump B (G ⋙ F) :=
  ⟨fun _ _ _ _ _ k => h.short (hok k), fun _ => h.pack _⟩

theorem Plump.floss (h : Plump A F) (e : U ⟶ X) [IsOpenImmersion e.hom.scheme.left] :
    Floss A e F :=
  ⟨fun _ _ _ _ _ k => h.short k, fun x => (h.pack x).pull e⟩

variable [IsOpenImmersion e.hom.scheme.left]

theorem Floss.pull (h : Floss A e F) : Plump A (F ⋙ pulling e) :=
  ⟨fun _ _ _ _ _ k => (h.short k).pull e, h.pack⟩

theorem Floss.step (h : Floss A e F) (amp : Ample p) (base : Base p c) (few : A.Few)
    (k : ∀ x, Adequate p c (n+1) (F.obj x)) :
    ∃ G H : C ⥤ Fabric X, Plump A H ∧ Floss A e G ∧
    (∀ x, Adequate p c n (G.obj x)) ∧
    ∃ (a : G ⟶ H) (b : H ⟶ F), ∀ x, Short (a.app x) (b.app x) := by
  have := few.1
  obtain ⟨l, _, s, t⟩ := amp.steps base
  have s : ∀ᶠ d in l, ∀ x, Step p c d (F.obj x) :=
    eventually_all.mpr fun x => s (k x).ready
  have t := eventually_short (P := fun d _ _ _ f g => StepMap p d (F.map f) (F.map g))
    few (fun _ _ _ _ _ hs => t (h.short hs) (k _).ready (k _).ready (k _).ready)
  obtain ⟨d,s,t⟩ := (s.and t).exists
  refine ⟨F ⋙ syzygy p d, F ⋙ canopy p d,
    ⟨fun _ _ _ _ _ hs => (t hs).canopy_short, fun x => (s x).pack⟩,
    ⟨fun _ _ _ _ _ hs => (t hs).syzygy_short, fun x =>
      ((s x).short.pull e).pack ((s x).pack.pull e) (h.pack x)⟩,
    fun x => ⟨(s x).ready, (s x).short.low_left ((s x).pack.low n) (k x).low⟩,
    Functor.whiskerLeft F (sysInc p d),
    Functor.whiskerLeft F (canopyEval p d),
    fun x => (s x).short⟩

/-- Additive predicates proved by resolving. -/
theorem Floss.resolve
    (P : ∀ (F : C ⥤ Fabric X), Floss A e F → Prop)
    (plump : ∀ F (h : Plump A F), P F (h.floss e))
    (ses : ∀ G H F g h f, P G g → P H h →
      ∀ (a : G ⟶ H) (b : H ⟶ F), (∀ x, Short (a.app x) (b.app x)) → P F f)
    (amp : Ample p) (base : Base p c) (few : A.Few)
    (h : Floss A e F) (k : ∀ x, Adequate p c n (F.obj x)) :
    P F h := by
  induction n generalizing F with
  | zero =>
    exact plump F ⟨fun _ _ _ _ _ s => h.short s, fun x => low_zero.mp (k x).low⟩
  | succ n ih =>
    obtain ⟨G,H,hh,g,kg,a,b,s⟩ := h.step amp base few k
    exact ses G H F g (hh.floss e) h (ih g kg) (plump H hh) a b s

end Coupon


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
