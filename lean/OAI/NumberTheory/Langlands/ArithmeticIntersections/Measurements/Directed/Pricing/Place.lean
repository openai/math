module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Bare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Panel transformations

Two transformations: placement invariance, and taps (portwise
insertions).

## Placement invariance of panels

Time and color choices needn't affect gate choices. Colors merely recolor
the baths (we will use this comprehensive statement in voucher extraction).
Timestamps have a linear effect on the bill (also used in uniform boundedness).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac NNReal

variable {I : Type} {C : Ac.{0}} [Tensor C] {H : Type} {d : Pole} {L K : Label I} {H' : Type} {t : Timer I} {k : Kit C}

abbrev Tray.place {V : Type} (x : Tray I V H) (p : ℝ≥0 → ℝ≥0) (m : H → H') : Tray I V H' :=
  ⟨x.src.place p m,x.tgt.place p m,x.rate,x.bill⟩

abbrev Probe.place {A : I → C} (x : Probe H d L A) (p : ℝ≥0 → ℝ≥0) (m : H → H') :
    Probe H' d L A :=
  ⟨x.toTray.place p m,x.run⟩

namespace Panel

variable {P : Ports C} {x : Probe H d L (cable t P)}

lemma paint (h : Panel t k P x) (p : ℝ≥0 → ℝ≥0) (m : H → H') :
    Panel t k (P.recolor (p ∘ P.color)) (x.place p m) := by
  induction P using Ports.induction with
  | one => rw [h.as_one]; rfl
  | leaf =>
    obtain ⟨_,g,rfl⟩ := h.as_leaf
    exact leaf _ _ _ g
  | pair _ _ a b =>
    obtain ⟨_,_,u,v,rfl⟩ := h.as_pair
    exact (a u).pair (b v)

private lemma of_map {p : ℝ≥0 → ℝ≥0} (h : Panel t k (P.mapColor p) x) (m : H' → H) :
    ∃ y, Panel t k P y ∧ x = y.place p m := by
  induction P using Ports.induction with
  | one =>
    change Panel t k .one x at h
    exact ⟨_,one,h.as_one⟩
  | leaf X s c =>
    change Panel t k (.leaf X s (p c)) x at h
    obtain ⟨_,g,rfl⟩ := h.as_leaf
    exact ⟨_,leaf _ _ _ g,rfl⟩
  | pair P Q a b =>
    change Panel t k (P.mapColor p ⊗ₚ Q.mapColor p) x at h
    obtain ⟨_,_,u,v,rfl⟩ := h.as_pair
    obtain ⟨_,u',rfl⟩ := a u
    obtain ⟨_,v',rfl⟩ := b v
    exact ⟨_,u'.pair v',rfl⟩

lemma unpaint {p : ℝ≥0 → ℝ≥0} (h : Panel t k (P.recolor (p ∘ P.color)) x) (m : H' → H) :
    ∃ y, Panel t k P y ∧ x = y.place p m := by
  apply of_map
  unfold Ports.mapColor
  rw [Ports.vectors_eq]
  exact h


/-- Rheostat: a linear billing rule, accurate at the current placement,
normalized on constants, and reusable at any placement. -/
lemma meter (h : Panel t k P x) :
    ∃ b : (P.pos → ℝ) →ₗ[ℝ] ℝ, b P.time = x.bill ∧
      (∀ s, b (fun _ => s) = s * x.rate) ∧
      ∀ u, Panel t k (P.retime u) { x with bill := b u } := by
  induction P using Ports.induction with
  | one =>
    rw [h.as_one]
    exact ⟨0,rfl,fun _ => (mul_zero _).symm,fun _ => rfl⟩
  | leaf X s c =>
    obtain ⟨p,g,rfl⟩ := h.as_leaf
    exact ⟨(LinearMap.proj (φ := fun _ => ℝ) ()).smulRight p.rate,rfl,fun _ => rfl,
      fun u => leaf X (u ()) c g⟩
  | pair P Q a b =>
    obtain ⟨y,z,g,g',rfl⟩ := h.as_pair
    obtain ⟨b₁,e₁,k₁,r₁⟩ := a g
    obtain ⟨b₂,e₂,k₂,r₂⟩ := b g'
    exact ⟨b₁.comp (.funLeft ℝ ℝ Sum.inl) + b₂.comp (.funLeft ℝ ℝ Sum.inr),
      congrArg₂ (· + ·) e₁ e₂,
      fun s => (congrArg₂ (· + ·) (k₁ s) (k₂ s)).trans (mul_add ..).symm,
      fun u => ⟨_,_,r₁ (fun i => u (.inl i)),r₂ (fun i => u (.inr i)),rfl⟩⟩

lemma later (h : Panel t k P x) (s : ℝ) :
    Panel t k (P.mapTime (· + s)) { x with bill := x.bill + s*x.rate } := by
  obtain ⟨b,e,c,r⟩ := h.meter
  unfold Ports.mapTime
  rw [Ports.vectors_eq,← c,← e,← map_add]
  exact r _

lemma bill_eq (h : Panel t k P x) {s} (e : ∀ i, P.time i = s) :
    x.bill = s * x.rate := by
  obtain ⟨b,f,c,_⟩ := h.meter
  rw [← f,funext e,c]

lemma bare (h : Panel t k P x) [hp : IsEmpty P.pos] :
    x.src.Bare ∧ x.tgt.Bare := by
  induction P using Ports.induction generalizing hp with
  | one => rw [h.as_one]; exact ⟨trivial,trivial⟩
  | leaf X s c =>
    exact (hp.false ()).elim
  | pair P Q a b =>
    have : IsEmpty P.pos := ⟨fun i => hp.false (.inl i)⟩
    have : IsEmpty Q.pos := ⟨fun i => hp.false (.inr i)⟩
    obtain ⟨_,_,u,v,rfl⟩ := h.as_pair
    exact ⟨⟨(a u).1,(b v).1⟩,⟨(a u).2,(b v).2⟩⟩

end Panel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
## Portwise taps

Insert maps on the wires depending on (for instance) a slack label.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] {H : Type} {d : Pole} {L K : Label I} {t : Timer I} {k : Kit C}

namespace Jack

variable {X Y X' Y' A B : C}

def tap (a : Mor A A) (x : Jack d X Y A) : Jack d X Y A :=
  match d with
  | .send => x ≫ₐ Y ◁ₐ a
  | .take => X ◁ₐ a ≫ₐ x

lemma tap_id (x : Jack d X Y A) : x.tap (aid A) = x := by
  cases d
  · rw [tap,tMap_aid,Mor.seq_aid]
  · rw [tap,tMap_aid,Mor.aid_seq]

lemma tap_free {a} {x : Jack d X Y A} (af : k.Free a) (xf : k.Free x) :
    k.Free (x.tap a) := by
  cases d
  · exact xf.seq (af.wl _)
  · exact (af.wl _).seq xf

private lemma send {x y : Jack .send X Y A} {a : Mor A A} :
    Tie a (aid X) (aid Y) x y ↔ x.tap a = y := by
  change _ = aid X ≫ₐ y ↔ _
  rw [Mor.aid_seq]
  rfl

private lemma take {x y : Jack .take X Y A} {a : Mor A A} :
    Tie a (aid X) (aid Y) y x ↔ x.tap a = y := by
  change y ≫ₐ aid Y = _ ↔ _
  rw [Mor.seq_aid,eq_comm]
  rfl

lemma tap_pair (a : Mor A A) (b : Mor B B) (x : Jack d X Y A) (y : Jack d X' Y' B) :
    (x.pair y).tap (a ⊗ₐ b) = (x.tap a).pair (y.tap b) := by
  cases d
  · rw [← send, ← tMap_aid, ← tMap_aid]
    exact (send.mpr rfl).pair (send.mpr rfl)
  · rw [← take, ← tMap_aid, ← tMap_aid]
    exact (take.mpr rfl).pair (take.mpr rfl)

lemma attach_tap (a : Mor A A) (b : Mor B B) (f : Mor A B)
    (x : Jack .send X Y A) (y : Jack .take X' Y' B) :
    attach f (x.tap a) (y.tap b) = attach (a ≫ₐ f ≫ₐ b) x y := by
  have s := (Tie.refl (x.tap a)).attach ((take (x := y) (a := b)).mpr rfl)
    (m := f) (m' := f ≫ₐ b) (Mor.aid_seq _).symm
  have t := ((send (x := x) (a := a)).mpr rfl).attach (Tie.refl y)
    (m := a ≫ₐ f ≫ₐ b) (m' := f ≫ₐ b) (Mor.seq_aid _)
  rw [tMap_aid,tMap_aid,Sq,Mor.aid_seq,Mor.seq_aid] at s t
  exact s.trans t.symm

end Jack

def Adapter (k : Kit C) (P : Ports C) (a : Mor P.obj P.obj) : Prop :=
  ∃ v : ∀ i, Mor (P.wire i) (P.wire i), (∀ i, k.Free (v i)) ∧ a = P.shape.map v

namespace Adapter

lemma id (k : Kit C) (P : Ports C) : Adapter k P (aid _) :=
  ⟨fun _ => aid _,fun _ => k.free_id _,(Shape.map_aid ..).symm⟩

lemma one {a} (h : Adapter k .one a) : a = aid _ :=
  let ⟨_,_,h⟩ := h
  h

lemma leaf {X s c a} (h : Adapter k (.leaf X s c) a) : k.Free a := by
  obtain ⟨_,h,rfl⟩ := h
  exact h ()

lemma split {P Q a} (h : Adapter k (P ⊗ₚ Q) a) :
    ∃ b c, Adapter k P b ∧ Adapter k Q c ∧ a = b ⊗ₐ c := by
  obtain ⟨v,h,rfl⟩ := h
  exact ⟨_,_,⟨fun i => v (.inl i),fun i => h (.inl i),rfl⟩,
    ⟨fun i => v (.inr i),fun i => h (.inr i),rfl⟩,rfl⟩

end Adapter

abbrev Probe.tap {A : I → C} (x : Probe H d L A) (a : Payload L A A) :
    Probe H d L A :=
  ⟨x.toTray,fun i l => (x.run i l).tap (a i l)⟩

lemma Panel.tap {P : Ports C} {x : Probe H d L (cable t P)}
    {a : Payload L (cable t P) (cable t P)}
    (h : Panel t k P x) (ha : ∀ i l, Adapter k (P.pow (phase t i)) (a i l)) :
    Panel t k P (x.tap a) := by
  induction P using Ports.induction with
  | one =>
    rw [h.as_one]
    refine congrArg (Probe.mk _) (funext fun i => funext fun l => ?_)
    rw [(Adapter.one (ha i l)), Jack.tap_id]
  | leaf X s c =>
    obtain ⟨p,g,rfl⟩ := h.as_leaf
    let q : Palm d L (port t X) := { p with run := fun i l => (p.run i l).tap (a i l) }
    exact leaf X s c (p := q) ⟨g.src,g.tgt,g.rate,g.free.mono fun i f l =>
      Jack.tap_free (Adapter.leaf (X := port t X i) (s := s) (c := c) (ha i l)) (f l)⟩
  | pair P Q u v =>
    obtain ⟨y,z,h1,h2,rfl⟩ := h.as_pair
    choose b c hb hc e using fun i l => Adapter.split
      (P := P.pow _) (Q := Q.pow _) (ha i l)
    refine ⟨_,_,u h1 hb,v h2 hc, congrArg (Probe.mk _) (funext fun i => funext fun l => ?_)⟩
    rw [e]
    exact Jack.tap_pair ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
