module

public import OAI.NumberTheory.Langlands.BlochKato.World.Poise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Correct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.CrossUse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
## Price laws for worlds
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mega Convolution
open scoped Pointwise

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

variable [LMS.CompletionTheory.{0}]
    {I : Nat.Primes → Prop} [Fintype (Subtype I)]
    (z l r' : ∀ p : Subtype I, W.Visit p.1)

variable [E.Regular]

theorem poise_eq :
    W.poise z =
      W.mega.totalMargin (fun p : Subtype I => W.spec p.1) Finset.univ (fun p => (z p).pt) := by
  funext X
  unfold poise tip totalMargin
  simp only [W.weight, one_mul]

variable [LMS.JTheory.{0}] [HaveCross]
    {u v : Set Wire}

theorem poise_correct (hu : Local u) (hs : ∀ p, Supports u (z p))
    (bounded : ∀ p, IsScalarBound 0 (z p)) :
    ∃ D, Price.Correct (W.stage.gauge 0) (W.poise z) u D := by
  rw [W.poise_eq]
  refine W.full.realizes.totalMargin_correct _ ?_ _ _ bounded hu ?_
  · exact fun _ _ h => W.coprime (Subtype.val_injective.ne h)
  intro t hz _ us c p
  obtain ⟨a,h⟩ := c.exists_sendL hz (show Lives _ (z p) from ⟨u,us,hu,hs p⟩)
  exact ⟨a,h.symm⟩

theorem poise_correctCross (hu : Local u) (hv : Local v)
    (hs : ∀ p, Supports u (l p)) (hr : ∀ p, Supports v (r' p))
    (pair : ∀ p, z p = (l p).tensor (r' p)) :
    Price.CorrectCross (W.stage.gauge 0) (W.poise z) (W.poise l) (W.poise r') u v := by
  rw [W.poise_eq, W.poise_eq, W.poise_eq]
  apply W.full.realizes.totalMargin_correctCross _ _ _ _ _ hu hv
  intro t hz hc us vs c p
  have h₁ : Lives t (l p) := ⟨u,us,hu,hs p⟩
  have h₂ : Lives tᶜ (r' p) := ⟨v,vs,hv,hr p⟩
  obtain ⟨a,ha⟩ := c.exists_sendL hz h₁
  obtain ⟨b,hb⟩ := c.exists_sendR hc h₂
  refine ⟨a,b,?_, ha.symm, hb.symm⟩
  rw [pair]
  exact c.pt_tensor hz hc h₁ h₂ ha hb

omit [E.Regular] in
theorem tip_pair (p : Nat.Primes) {x y : W.Visit p} {X : Cut W.mega.space}
    (hx : (W.stage.gauge 0).cut X ≠ ⊤) (d : Apart (x,X) y) :
    W.tip p (x.tensor y) X = W.tip p x X := by
  obtain ⟨t,hz,hc,l,r,⟨c⟩⟩ := W.mega.exists_split d
  have h₁ : Lives t x :=
    let ⟨_,a,b,e⟩ := l.fst
    ⟨_,b,a,e⟩
  have h₂ : Lives tᶜ y :=
    let ⟨_,a,b,e⟩ := r
    ⟨_,b,a,e⟩
  obtain ⟨a,ha⟩ := c.exists_sendL hz h₁
  obtain ⟨b,hb⟩ := c.exists_sendR hc h₂
  have su : LocatedIn tᶜ (Cut.unit : Cut W.mega.space) :=
    ⟨∅, Local.empty, Set.empty_subset _, Supports.unitK⟩
  have hu : (W.stage.gauge 0).cut Cut.unit ≠ ⊤ := by simp
  have h := (HaveCross.cross c W.full.realizes le_rfl le_rfl (.inr Cut.bare_unit)
    l.snd su l.snd su hx hu hx hu).marginLaw (W.spec p) a b
  rw [sup_idem, Cut.tensor_unit, ← Cut.axis_singleton_zero] at h
  rw [tip, tip, c.pt_tensor hz hc h₁ h₂ ha hb, ← ha]
  simp at h
  exact h

end OAI.NumberTheory.Langlands.BlochKato.World
