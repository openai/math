module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Fuse

/-!
# Global operations

We use paths for any global operator, including dock maps from the common
fabric and regenerative private multipliers on any of the three fabrics.
A global operator is defined on every cut.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path Trip

namespace Path

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H : Fabric R D} {K L M : Set D} {r s a b : D}

def wire (o : F.Op G ∅ r) (K) (i) : Path (stage F K i) (stage G K i) :=
  op (o.cut (Set.empty_subset K)) i

@[simp] theorem wire_fee (o : F.Op G ∅ r) (K) (i) : (wire o K i).fee = r := rfl

theorem wire_cut (o : F.Op G ∅ r) (h : K ⊆ L) (i) :
    wire o K i ≫ₛ cut G h i = cut F h i ≫ₛ wire o L i := by
  simpa only [wire, Fabric.Op.cut_cut] using
    (cut_op (o.cut (Set.empty_subset K)) h i).symm

theorem wire_drop (o : F.Op G ∅ r) (l : F.Pierce K L a) (m : G.Pierce K L a) (i) :
    wire o L i ≫ₛ drop G K L a i = drop F K L a i ≫ₛ wire o K (i+1) := by
  simpa only [wire, Fabric.Op.cut_cut] using
    op_drop l m (o.cut (Set.empty_subset K)) i

theorem wire_push (o : F.Op G ∅ r) (l : F.Div K L M a b) (m : G.Div K L M a b) (i) :
    wire o L i ≫ₛ push G K L M a b i = push F K L M a b i ≫ₛ wire o M i := by
  simpa only [wire, Fabric.Op.cut_cut] using
    (push_op l m (o.cut (Set.empty_subset K)) i).symm

theorem wire_comp (o : F.Op G ∅ r) (p : G.Op H ∅ s) (K) (i) :
    wire (p.comp o) K i = wire o K i ≫ₛ wire p K i := by
  unfold wire
  rw [Fabric.Op.cut_comp, op_comp]

theorem wire_pay (o : F.Op G ∅ r) (h : r ≤ s) (K) (i) :
    wire (o.pay h) K i = (wire o K i).pay h := by
  unfold wire Fabric.Op.cut
  rw [Fabric.Op.restrict_pay, op_pay]

theorem wire_swap (o : F.Op G ∅ r) (f : F.Op F ∅ s) (g : G.Op G ∅ s)
    (h : g.comp o = (o.comp f).pay (add_comm ..).le) (K) (i) :
    wire o K i ≫ₛ wire g K i = wire f K i ≫ₛ wire o K i := by
  rw [← wire_comp, ← wire_comp, h, wire_pay]
  exact (eq_of_same_fee (le_pay ..) (add_comm ..)).symm

theorem wire_idem (p : F.Op F ∅ 0) (h : p.comp p = p.pay (add_zero _).ge) (K) (i) :
    wire p K i ≫ₛ wire p K i = wire p K i := by
  rw [← wire_comp, h, wire_pay]
  exact (eq_of_same_fee (le_pay ..) (add_zero _).symm).symm

end Path


variable {I : ℕ → Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {R : Type} [Ring R] {D ι : Type}
variable {U F : Fabric R (HD I G)}
variable {x y z x' : ℕ} {K L : Set (HD I G)} {fee : HD I G}

namespace Trip

variable {J : Type} {r : Roll F J} {o : F.Op F ∅ fee} {a : Trip I G x y}

/-- A global scalar commutes with the trip on its seam. -/
def Silent (a : Trip I G x y) (r : Roll F J) (o : F.Op F ∅ fee) : Prop :=
  a.Hush r (o.cut (Set.empty_subset {a.flag}))

theorem Silent.at_cut (s : a.Silent r o) (h : a.Board F K) :
    a.Hush r (o.cut (Set.empty_subset K)) := by
  simpa only [Fabric.Op.cut, Fabric.Op.restrict_restrict] using
    Hush.restrict s (.refl _ _) h

theorem Silent.right (s : a.Silent r o) (D : Type) [DecidableEq D] :
    a.Silent (r.right D) o :=
  Hush.right s (.refl _ _) D

theorem Silent.ride [Fintype J] (s : a.Silent r o) (h : a.Board F K) (i) :
    a.ride r K i ≫ₛ (wire o K i).pow J = (wire o K i).pow J ≫ₛ a.ride r K i :=
  (s.at_cut h).ride i

variable {w : Roll F MonoT}

theorem Silent.atom (s : a.Silent w o) (h : a.Board F K) (i) :
    a.atom w K i ≫ₛ wire o K i = wire o K i ≫ₛ a.atom w K i :=
  (s.at_cut h).atom i

theorem Silent.dose (s : a.Silent w o) (c : a.Clear F K) (i) :
    a.dose w K i ≫ₛ wire o K (i+1) = wire o (a.add K) i ≫ₛ a.dose w K i :=
  square_join (wire_drop o c c i).symm (s.atom (a.added F K) i)

theorem Silent.pop [Fintype ι] {r : Roll F (D × ι)} (s : a.Silent r o) (c : a.Clear F K) (i) :
    a.pop r K i ≫ₛ (wire o K (i+1)).pow _ =
    (wire o (a.add K) i).pow ι ≫ₛ a.pop r K i :=
  square_join (pow_pair (wire_drop o c c i).symm _) ((s.at_cut (a.added F K)).give i)

end Trip

namespace Fuse

variable {s : Fuse I G x y z}

theorem chain_wire [Fintype ι] {r : Roll F (D × ι)} {w : Roll F MonoT}
    {o : F.Op F ∅ fee} (c : s.Good F K) (b : s.b.Silent r o) (g : s.g.Silent w o) :
    s.chain r w K ≫ₛ (wire o K d2).pow _ =
    (wire o (s.both K) 0).pow ι ≫ₛ s.chain r w K :=
  square_join (b.pop c.b d1) (pow_pair (g.dose c.g 0) _)

theorem wire_switch {t : Fuse I G x' y z} (o : U.Op F ∅ fee)
    (cu : Cross s t U K) (c : Cross s t F K) :
    wire o (s.both K) 0 ≫ₛ switch s t F K =
    switch s t U K ≫ₛ wire o (t.both K) 0 :=
  (square_join (wire_push o cu.dose c.dose 0).symm (wire_push o cu.high c.high 0).symm).symm

end Fuse
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
