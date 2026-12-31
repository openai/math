module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Leaf
import Mathlib.Analysis.Real.Cardinality

/-!
# External operators on leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [Bench A]

theorem Inside.box (i : Inside P) : Inside (P.box A) :=
  i.map (Post.box · A) fun g => (P.smul_box bs g).symm

variable {I J : Ivl S}

theorem Inside.lo (h : Inside I) : Inside I.lo := h.map Ivl.lo fun _ => rfl
theorem Inside.hi (h : Inside I) : Inside I.hi := h.map Ivl.hi fun _ => rfl

/-- External transformation of the predicate space (e.g. a gate). -/
structure Knob (S : Space) where
  run : Cut S → Cut S
  fixed {x} : Inside x → run x = x
  comm (g : Sym) (x) : run (pkt.mapSym g • x) = pkt.mapSym g • run x
  run_gap (x y) : (run x).gap (run y) = x.gap y
  image (a x) : run (a.image x) = (run a).image (run x)
  corect {I J : Ivl S} : Inside I → Inside J → ∀ x y,
    run (I.corect J x y) = I.corect J (run x) (run y)

namespace Knob

variable (k : Knob S)

theorem le (a b) : k.run a ≤ k.run b ↔ a ≤ b := by
  rw [← Cut.gap_eq_zero, k.run_gap, Cut.gap_eq_zero]

theorem has (i : Inside I) (h : I.Has a) : I.Has (k.run a) := by
  constructor
  · rw [← k.fixed i.lo, k.le]; exact h.1
  · rw [← k.fixed i.hi, k.le]; exact h.2

def leaf (x : Leaf A w) : Leaf A w where
  eval i e := k.run (x.eval i e)
  has i e := k.has i.box (x.has ..)
  pkt_eq i e g := by rw [← k.comm, Leaf.pkt_eq]
  twin i e j d _ u t := by rw [← x.twin i e j d u t, k.image, k.fixed t]

def turn (x : Fronds A) : Fronds A := fun w => k.leaf (x w)

theorem ev_turn (x : Fronds A) (i : Inside P) :
    ev (k.turn x) i = k.run (ev x i) := rfl

theorem turn_gap (x y : Fronds A) (w) :
    gap (k.turn x w) (k.turn y w) = gap (x w) (y w) := by
  obtain ⟨_,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  rw [← gap_ev _ _ i, ev_turn, ev_turn, k.run_gap, gap_ev]

theorem turn_le (x y : Fronds A) : k.turn x ≤ k.turn y ↔ x ≤ y :=
  forall_congr' fun w => by rw [← gap_eq_zero,turn_gap,gap_eq_zero]

def rename (S : Space) (g : Sym) : Knob S where
  run x := user.mapSym g • x
  fixed h := h.user_fixed g
  comm h x := by rw [← mul_smul, ← mul_smul, (lanes_comm h g).eq]
  run_gap := Cut.gap_smul _
  image := Cut.smul_image _
  corect i j x y := by rw [Cut.smul_corect, i.user_fixed, j.user_fixed]

end Knob

instance : MulAction Sym (Leaf A w) where
  smul g := (Knob.rename S g).leaf
  one_smul x := Leaf.ext fun i e => by
    change user.mapSym 1 • _ = _
    simp
  mul_smul g h x := Leaf.ext fun i e => by
    change user.mapSym (g*h) • _ = user.mapSym g • user.mapSym h • x.eval i e
    rw [map_mul, mul_smul]

theorem Leaf.eval_smul (g : Sym) (x : Leaf A w) (i : Inside P) (e) :
    (g • x).eval i e = user.mapSym g • x.eval i e := rfl

theorem ev_smul (g : Sym) (x : Fronds A) (i : Inside P) :
    ev (g • x) i = user.mapSym g • ev x i := rfl

theorem Leaf.supported (x : Leaf A w) : Supported x := by
  obtain ⟨_,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  obtain ⟨_,t,_,ht,s⟩ := lane_support (x.eval i rfl).supported
  refine ⟨_,ht,fun g fg => (eval_inj _ _ i rfl).mp (s _ ?_)⟩
  rintro _ (⟨w,_,rfl⟩|⟨w,h,rfl⟩)
  · simp
  · simp [fg w h]

open Cardinal

theorem mk_width : #Width ≤ 𝔠 := by
  change #(Bool → ℝ) ≤ _
  simp [mk_real, show (2:Cardinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, power_add]

theorem Fronds.supported (x : Fronds A) : Supported x :=
  (supported_pi mk_width).mpr (fun _ => Leaf.supported _)

theorem ev_support {x : Fronds A} {s t : Set Wire}
    (hs : Local s) (ht : Local t) (p : Supports (pkt '' s) P) (u : Supports t x)
    (i : Inside P) :
    Supports (pkt '' s ∪ user '' t) (ev x i) := by
  apply crop_support (Cut.supported _) hs ht
  · intro g fg
    have e := p (pkt.mapSym g) (by rintro _ ⟨w,h,rfl⟩; simp [fg w h])
    rw [ev_pkt]; exact congr_ev x e
  · intro g fg; rw [← ev_smul,u g fg]
where
  congr_ev {P Q : Post G ι} (x : Fronds A) (e : P = Q) {i : Inside P} {j : Inside Q} :
      ev x i = ev x j := by cases e; rfl

/-- Evaluation is fresh enough. -/
theorem ev_apart {α : Type*} [MulAction Sym α] {a : α} (inside : Inside a)
    (d : Apart a P) (x : Fronds A) (i : Inside P) :
    Apart a (ev x i) := by
  apply inside.apart_of d (Cut.supported _)
  intro g e; rw [ev_pkt]
  exact ev_support.congr_ev x e

theorem Inside.wires (i : Inside P) : P.wires ⊆ Set.range pkt :=
  let ⟨_,s,k⟩ := i
  ((P.supports_iff (s.image pkt)).mp k).trans (Set.image_subset_range _ _)

theorem ev_support' {x : Fronds A} {t : Set Wire}
    (ht : Local t) (u : Supports t x) (i : Inside P) :
    Supports (P.wires ∪ user '' t) (ev x i) := by
  have e : pkt '' (pkt ⁻¹' P.wires) = P.wires := Set.image_preimage_eq_of_subset i.wires
  rw [← e]
  exact ev_support (lane_local _ P.wires_local) ht (by rw [e]; exact P.supports) u i

theorem ev_ev_apart {x y : Fronds A} (h : Apart x y) (d : Apart P Q) (i : Inside P) (j : Inside Q) :
    Apart (ev x i) (ev y j) := by
  obtain ⟨s,t,hs,ht,u,v,w⟩ := h
  refine ⟨_,_,P.wires_local.union (hs.image user),Q.wires_local.union (ht.image user),
    ev_support' hs u i, ev_support' ht v j, ?_⟩
  have l : Disjoint (Set.range pkt) (Set.range user) :=
    Set.disjoint_left.mpr (by rintro _ ⟨w,rfl⟩ ⟨v,e⟩; exact pkt_user _ _ e.symm)
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨(P.apart_post Q).mp d, l.mono i.wires (Set.image_subset_range ..)⟩,
    l.symm.mono (Set.image_subset_range ..) j.wires, Set.disjoint_image_of_injective user.injective w⟩

end OAI.NumberTheory.Langlands.BlochKato.Square
