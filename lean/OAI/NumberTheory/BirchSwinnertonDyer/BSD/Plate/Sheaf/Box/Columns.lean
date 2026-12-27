module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.PushMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Quotient

/-!
# Normalized Godement columns

A packet is an abstract cofree step: a sheaf with an input and an evaluation
on stalks splitting the input, with sections freely assembled from evaluations
on points. It exists via push from discrete topology. Iterate on the cokernel
(shifted) to obtain columns with landing bounds tending to infinity; record
chain and stalk-splitting data for later construction of a postbox.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L]
  {A : Sheaf X}

namespace Box

/-- Cofree step on a single input A. -/
structure Packet (A : Sheaf X) where
  D : Sheaf X
  η : A.Hom D
  p (x) : (D.stalk x).Hom (A.stalk x)
  pη (x a) : p x (η.here x a) = a
  detect {x w} : D.Good x w → (∀ᶠ z in 𝓝 x, p z (w z) = 0) → w x = 0
  post {i : ℤ} {a : ∀ x, A.stalk x} :
    (∀ x, (A.stalk x).Deg i (a x)) →
    ∃ w, (∀ x, D.Good x w) ∧ (∀ x, (D.stalk x).Deg i (w x)) ∧
      ∀ x, p x (w x) = a x
  ge {k} : A.GE k → D.GE k

attribute [simp] Packet.pη

namespace Packet

structure Dot (X : Type) where
  val : X

instance : TopologicalSpace (Dot X) := ⊥
instance : DiscreteTopology (Dot X) := ⟨rfl⟩

def forget (X : Type) [TopologicalSpace X] : CMap (Dot X) X :=
  ⟨Dot.val, continuous_of_discreteTopology⟩

private theorem good_discrete [DiscreteTopology X] (x : X) (w) : A.Good x w := by
  obtain ⟨v,h,e⟩ := A.realize (w x)
  exact h.congr (by simpa [nhds_discrete])

theorem exists_packet (A : Sheaf X) : Nonempty (Packet A) := by
  let f := forget X
  let B := A.pull f
  let u := A.toPull f
  exact ⟨{
    D := B.push f
    η := u.toPush
    p x := B.fromPush f ⟨x⟩
    pη x a := u.fromPush_toPush ⟨x⟩ a
    ge h := (h.pull f).push
    detect {x _} g e := g.fromPush_zero.mpr ((f.tendsto_up x).eventually e)
    post {i a} da := by
      let s (y) : B.stalk y := a (f y)
      have ds (y) : (B.stalk y).Deg i (s y) := da _
      have hv (x) : B.Hovers f x s :=
        hovers_joint (.of_forall fun _ => good_discrete ..) (DG.joint_of_deg i ds)
      exact ⟨_, fun x => (hv x).swab, deg_swab ds,
        fun x => B.fromPush_swab f (y:=⟨x⟩) (hv x)⟩
  }⟩

/-- Shifted cokernel transition. -/
structure Step (P : Packet A) (B : Sheaf X) where
  q : P.D.Hom B 1
  j (x) : (B.stalk x).Hom (P.D.stalk x) (-1)
  qη (x a) : q.here x (P.η.here x a) = 0
  jq (x d) : j x (q.here x d) = d - P.η x (P.p x d)
  surjective : q.Surjective

namespace Step
variable {P : Packet A} {B : Sheaf X} (s : Step P B)

attribute [simp] qη

@[simp] theorem pj (x b) : P.p x (s.j x b) = 0 := by
  obtain ⟨d,rfl⟩ := s.surjective x b
  rw [s.jq,map_sub,P.pη,sub_self]

@[simp] theorem qj (x b) : s.q.here x (s.j x b) = b := by
  obtain ⟨d,rfl⟩ := s.surjective x b
  rw [s.jq,map_sub,s.qη,sub_zero]

include s
theorem ge {k} (h : A.GE k) : B.GE (k+1) := by
  exact fun x => ((P.ge h x).raise 1).of_surjective (s.q x).fromRaise (s.surjective x)

end Step

variable (P : Packet A)

/-- Successor input: shifted cokernel. -/
abbrev succ : Sheaf X := P.η.range.Quot.raise 1

def complement (x) : (P.D.stalk x).Hom (P.D.stalk x) :=
  (P.D.stalk x).id - (P.η x).comp (P.p x)

theorem complement_range (x) : ∀ d ∈ P.η.range x, P.complement x d = 0 := by
  rw [Map.range_apply]
  simp [DG.Hom.mem_range,complement]

def step : Step P P.succ where
  q := (P.η.range.Quot.raiser 1).composeRight P.η.range.mkQ
  j x := ((P.η.range x).liftQ (P.complement x) (P.complement_range x)).composeLeft
    (P.η.range.Quot.lower 1 x)
  qη x a := by
    change P.η.range.mkQ x (P.η x a) = 0
    rw [Sub.mkQ_eq_zero,Map.range_apply,DG.Hom.mem_range]
    exact ⟨_,rfl⟩
  jq x d := (P.η.range x).liftQ_mkQ (P.complement x) (P.complement_range x) d
  surjective x := P.η.range.surjective_mkQ x

end Packet

/-- Columns in a normalized resolution. -/
structure Columns (X : Type) [TopologicalSpace X] where
  input (n : ℕ) : Sheaf X
  pack (n) : Packet (input n)
  step (n) : (pack n).Step (input (n+1))

namespace Columns
variable (C : Columns X)

abbrev D (n) := (C.pack n).D
abbrev η (n) := (C.pack n).η
abbrev p (n) := (C.pack n).p
abbrev q (n) := (C.step n).q
abbrev j (n) := (C.step n).j

theorem ge {k} (h : (C.input 0).GE k) (n) : (C.input n).GE (k+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc]
    exact (C.step n).ge ih

theorem bdd : ∃ k, ∀ n, (C.D n).GE (k+n) :=
  let ⟨k,h⟩ := (C.input 0).exists_ge
  ⟨k, fun n => (C.pack n).ge (C.ge h n)⟩

theorem exists_columns (A : Sheaf X) : ∃ C : Columns X, C.input 0 = A := by
  let P (B : Sheaf X) := Classical.choice (Packet.exists_packet B)
  let S : ℕ → Sheaf X := Nat.rec A fun _ B => (P B).succ
  exact ⟨⟨S, fun n => P (S n), fun n => (P (S n)).step⟩, rfl⟩

/-- Horizontal differential. -/
def horizontal (n) : (C.D n).Hom (C.D (n+1)) 1 :=
  (C.η _).composeLeft (C.q n)

/-- Horizontal homotopy. -/
def back (n x) : ((C.D (n+1)).stalk x).Hom ((C.D n).stalk x) (-1) :=
  (C.j n x).composeRight (C.p _ x)

theorem horizontal_apply (n x d) :
    C.horizontal n x d = C.η _ x (C.q n x d) := rfl

theorem back_apply (n x d) :
    C.back n x d = C.j n x (C.p _ x d) := rfl

theorem horizontal_η (n x a) : C.horizontal n x (C.η n x a) = 0 := by
  rw [horizontal_apply, (C.step n).qη, map_zero]

theorem horizontal_horizontal (n x d) :
    C.horizontal (n+1) x (C.horizontal n x d) = 0 :=
  C.horizontal_η (n+1) x (C.q n x d)

theorem p_back (n x d) : C.p n x (C.back n x d) = 0 := (C.step n).pj ..

theorem back_back (n x d) : C.back n x (C.back (n+1) x d) = 0 := by
  rw [back_apply,p_back,map_zero]

theorem back_horizontal (n x d) :
    C.back n x (C.horizontal n x d) = d - C.η n x (C.p n x d) := by
  rw [horizontal_apply,back_apply,(C.pack _).pη,(C.step n).jq]

theorem horizontal_back (n x d) :
    C.horizontal n x (C.back n x d) = C.η _ x (C.p _ x d) := by
  rw [horizontal_apply, back_apply, (C.step n).qj]

theorem q_back (n x d) : C.q n x (C.back n x d) = C.p _ x d :=
  (C.step n).qj ..

/-- Post a column with specified adjacent (lower) tag. -/
theorem post_back (n) {i} {b : ∀ x, (C.D n).stalk x}
    (db : ∀ x, ((C.D n).stalk x).Deg (i-1) (b x))
    (pb : ∀ x, C.p n x (b x) = 0) :
    ∃ w, (∀ x, (C.D (n+1)).Good x w) ∧
      (∀ x, ((C.D (n+1)).stalk x).Deg i (w x)) ∧
      ∀ x, C.back n x (w x) = b x := by
  have dq (x) : ((C.input (n+1)).stalk x).Deg i (C.q n x (b x)) := by
    simpa using (C.q n x).deg (db x)
  obtain ⟨w,g,d,p⟩ := (C.pack (n+1)).post dq
  refine ⟨w,g,d,fun x => ?_⟩
  rw [back_apply,p,(C.step n).jq,pb,map_zero,sub_zero]

end Columns
end Box

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
