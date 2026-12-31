module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot
public import OAI.NumberTheory.Langlands.Rack.Panel
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BTEnergy
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Rack.TransferAPI

/-!
# Tender: charged expressions in the panel-defect formulation

`Charge` (Snapshot) suffices for crops in a row component.
Here we generalize the criterion, to cover also crossings
between components, e.g. through a floor from a different component.
Accordingly, enrich the `Filmed` guarantee to `Rich`.

Probability prices for rows, cf. total-length `CellPaid`.
`Tender`: approximable by regular expressions performing up
to a panel defect that the excess of average fee will absorb.
`Money`: enough present and after static padding.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine Set Filter Topology MeasureTheory Rack Jensen
namespace Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    {A B : Row C}

def Earns {Ω : Type} (J : JensenTest Ω) (g : Gens S Ω)
    (x : Ω → S A) (m : Ω → ℝ) : Prop :=
  ∀ P : Panel J S, g ≤ P.m →
    HasBound x ∧ gap (x J.center) (P.T.map A x) ≤ J.source m - m J.center

structure Earnings (V : Set (BLine K)) (g : Gens S K)
    (u : K → S A) (m : K → ℝ) : Prop where
  reg : RegOn V u
  fee : RegOn V m
  earns {b : Box K} : b.set ⊆ V → ∀ J : b.Test, Earns J.test (sample g b) (fun z => u z) (fun z => m z)

variable (T : Theater K S)

/-- Local uniform d₁ approximation. -/
def Tender (u : K → S A) (m : K → ℝ) : Prop :=
  ∀ y ∈ T.U, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ T.U ∧
    ∀ ε : ℝ, 0 < ε → ∃ x n, Earnings V (T.gens V) x n ∧
      ∀ z, pt z ∈ V → gap (x z) (u z) ≤ ε ∧ gap (u z) (x z) ≤ ε ∧ |m z - n z| ≤ ε

structure Money (u : K → S A) (m : K → ℝ) : Prop where
  tender : T.Tender u m
  pad {B : Row C} (b : S B) : T.Tender (fun z => S.mul b (u z)) m

structure Take (W : Set K) (u : K → S A) (m : K → ℝ) : Prop where
  locally_const : ∀ z ∈ W, pt z ∈ T.U → ∀ᶠ w in 𝓝 z, u w = u z
  money : T.Money u m

/-- Extended version of `Filmed`. -/
def Rich [IsAlgClosed K] : Prop :=
  ∀ {A : Row C} {u : K → S A} {m} {r e : S A} {h c : ℝ} {μ : Measure ℝ} {x} {W},
    T.Lit u → T.Take W u m →
    e ≤ shift r h → μ.real (Ioi (-h)) ≤ c →
    T.TicketOn W x μ r e (c * (m x - gap e (u x))) u (fun z => c * m z)

variable {T}

section
variable {Ω : Type} {J : JensenTest Ω} {g : Gens S Ω}
  {x y z : Ω → S A} {m : Ω → ℝ}

lemma earns (p : Signed J S g .pos x) : Earns J g x (fun _ => 0) :=
  fun _ h => ⟨(p.performs h).bounded, by simp [(p.performs h).pos]⟩

lemma Earns.crop (p : Earns J g x m)
    (n : Signed J S g .neg y) (f : Signed J S g .pos z) :
    Earns J g (fun t => x t ⊓ y t ⊔ z t) (fun t => m t + gap (x t) (y t)) := by
  intro P h
  obtain ⟨bx,loss⟩ := p P h
  have nn := n.performs h
  have ff := f.performs h
  let w := fun t => x t ⊓ y t
  let u := fun t => w t ⊔ z t
  let T := P.T.map A
  have bw : HasBound w := bx.btInf nn.bounded
  have bu : HasBound u := bw.btSup ff.bounded
  have uz : z J.center ≤ T u := ff.pos.trans (T.mono ff.bounded bu (fun _ => le_sup_right))
  have wu := T.mono bw bu (fun _ => le_sup_left)
  have wy : T w ≤ y J.center := (T.mono bw nn.bounded (fun _ => inf_le_right)).trans nn.neg
  have e : gap (w J.center) (T w) + gap (x J.center) (y J.center) =
      gap (x J.center) (T w) := by
    dsimp only [w, gap]
    rw [inf_assoc, inf_eq_right.mpr wy]
    ring
  refine ⟨bu, ?_⟩
  change gap (w _ ⊔ z _) (T u) ≤ _
  rw [BT.gap_sup_of_le _ uz, Mean.add]
  refine (gap_anti_right wu _).trans ?_
  have j : gap (T x) (T w) ≤ J.source (fun t => gap (x t) (y t)) :=
    (T.gap_le bx bw).trans_eq (J.source.congr fun t => by simp [gap,w])
  change gap _ (T x) ≤ _ at loss
  linarith only [loss, j, e, gap_triangle (x J.center) (T x) (T w)]

end

variable {u P N F : K → S A} {m : K → ℝ}
  {U V : Set (BLine K)} {g g' : Gens S K}

lemma earnings (p : SignedOn S V g .pos P) : Earnings V g P (fun _ => 0) :=
  ⟨p.reg, .const 0, fun h J => earns (p.signed h J)⟩

lemma Earnings.crop (p : Earnings V g P m)
    (n : SignedOn S V g .neg N) (f : SignedOn S V g .pos F) :
    Earnings V g (fun t => P t ⊓ N t ⊔ F t) (fun t => m t + gap (P t) (N t)) :=
  ⟨(p.reg.inf n.reg).sup f.reg, p.fee.add (p.reg.gap n.reg),
    fun h J => (p.earns h J).crop (n.signed h J) (f.signed h J)⟩

lemma Earnings.restrict (h : Earnings V g u m) (s : U ⊆ V) (e : g ≤ g') :
    Earnings U g' u m :=
  ⟨h.reg.mono s, h.fee.mono s, fun b J P k => h.earns (b.trans s) J P fun D =>
    (image_mono (e D)).trans (k D)⟩

lemma Charge.tender (h : T.Charge u m) : T.Tender u m := by
  intro y hy
  obtain ⟨_, o, hv, s, ob⟩ := h y hy
  refine ⟨_, o, hv, s, fun ε he => ?_⟩
  obtain ⟨_, _, _, p, n, f, k⟩ := ob ε he
  exact ⟨_, _, (earnings p).crop n f, fun z hz => by simpa using k z hz⟩

lemma Charge.left (h : T.Charge u m) (b : S B) :
    T.Charge (fun z => S.mul b (u z)) m := by
  intro y hy
  obtain ⟨_, o, hv, s, ob⟩ := h y hy
  refine ⟨_, o, hv, s, fun ε he => ?_⟩
  obtain ⟨_, _, _, p, n, f, k⟩ := ob ε he
  exact ⟨_, _, _, SignedOn.mul (.const b) p, SignedOn.mul (.const b) n,
    SignedOn.mul (.const b) f, fun z hz => by
      simp only [← S.mul_inf_right, ← S.mul_sup_right, S.gap_mul_right]
      exact k z hz⟩

lemma Charge.money (h : T.Charge u m) : T.Money u m :=
  ⟨h.tender, fun _ => (h.left _).tender⟩

lemma CropOn.take {W} (h : T.CropOn W u m) : T.Take W u m :=
  ⟨h.locally_const, h.charge.money⟩

lemma Rich.filmed [IsAlgClosed K] (h : T.Rich) : T.Filmed :=
  fun p => h p.toLit p.take

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
