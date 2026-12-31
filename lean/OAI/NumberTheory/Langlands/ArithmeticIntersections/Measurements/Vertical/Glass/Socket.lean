module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.KitDefault

/-!
Feeding a tray into an extra gate tag. This is an erasure, so even if all
tray entries are used to construct a single gate entry there's no summation
loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

namespace Socket

abbrev Residue (G : Gate s p L) (A : Tray s p L) :=
  L → A.I × G.I → Block (Poly p Var) G.src G.dst

abbrev gate (G : Gate s p L) (A : Tray s p L) (S : Residue G A) : Gate s p L where
  time := G.time
  src := G.src
  dst := G.dst
  I := A.I × G.I
  score t := G.score t.2 - A.score t.1
  val := S

def Rebuild (G : Gate s p L) (A : Tray s p L) (S : Residue G A) : Prop :=
  ∀ l t, ∀ᶠ i in s.U, ∀ y x, G.val l t i y x = ∑ᶠ j, A.val j l i * S l (j,t) i y x

open Classical

section

variable {I J V E : Type}

/-- Contract repeated tray tag. -/
private def sew (t : (I × V) × (I × J)) : Option (V × J) :=
  if t.1.1 = t.2.1 then some (t.1.2,t.2.2) else none

private theorem sewn [Finite I] [Finite J] [Finite V] [AddCommMonoid E] [DecidableEq (V × J)]
    (f : (I × V) × (I × J) → E) (v : V) (j : J) :
    (∑ᶠ t, if sew t = some (v,j) then f t else 0) = ∑ᶠ i, f ((i,v),i,j) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite V
  have test (a : I) b c d : sew ((a,b),c,d) = some (v,j) ↔ b = v ∧ a = c ∧ d = j := by
    by_cases h : a = c <;> simp [sew,h]
  simp only [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,test,ite_and]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · exact fun _ _ h ↦ by simp [h.symm]
  · exact fun _ _ h ↦ by simp [h]

private theorem erasure [Finite I] [Finite J] (T : Tag N) (x : Book N)
    (a : I → ℝ) (b : I × J → ℝ) (w : J → ℝ) :
    Directed.Erasure ((.single x a ⊗ₜₛ T) ⊗ₜₛ .single x b).fmt
      (T ⊗ₜₛ .single x w).fmt (fun _ ↦ True) sew := by
  constructor
  · intro i _ h
    refine ⟨x, fun j _ e ↦ ?_⟩
    unfold sew at *
    rw [e.1.1 (by simp), e.2 (by simp)] at h
    split at h
    · contradiction
    · rw [ite_eq_right ‹_›]
  · intro i j _ _ k l hk hl y e
    unfold sew at hk hl
    split at hk <;> cases hk
    split at hl <;> cases hl
    exact ⟨e.1.2,fun h ↦ congrArg (Prod.snd : I × J → J) (e.2 h)⟩

end

variable [Process] [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L} {G : Gate c.s p L} {A : Tray c.s p L} {S : Residue G A}

private theorem feed (h : K.Good) (ht : T.Legal K.osc)
    (hg : G.Legal K.osc) (ha : A.Legal K.osc)
    (hs : (gate G A S).Legal K.osc) (r : Rebuild G A S) :
    c.frame.quoteGate c.reader K.osc T G ≤ c.frame.quoteGate c.reader K.osc
      ((A.stamp (0,G.time)).pair T) (gate G A S) := by
  refine iSup_mono fun q ↦ ?_
  let U := (A.stamp (N := N) (0,G.time)).pair T
  have hu : U.Legal K.osc := (ha.stamp _).pair ht
  refine le_trans (c.readerLaw.congr (Process.validGate _ _ _ h.toValid ht hg) ?_).le
    ((c.readerLaw.thin (Process.validGate _ noPenalty q h.toValid hu hs)
      (.refl _) (.refl _) sew _ (erasure ..) (by simp) 0 ?_).trans (by simp [Frame.capGate,U]))
  · rintro l ⟨v,t⟩
    filter_upwards [r l t] with i hi y x
    let : DecidableEq (T.tag.Val × G.I) := Classical.typeDecidableEq _
    rw [sewn, Frame.entriesGate, hi]
    let := Fintype.ofFinite A.I
    rw [finsum_eq_sum_of_fintype,Finset.mul_sum,map_sum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (T.tile ..),Stamp.tile,← mul_assoc (A.val ..)]
    rfl
  · rintro d hd l ⟨⟨j,v⟩,j',t⟩ u e
    simp [sew] at e
    rcases e with ⟨rfl,rfl⟩
    refine Eventually.of_forall fun i y x _ ↦ ?_
    rw [add_assoc _ ((U.tag ⊗ₜₛ (gate G A S).tag).score _)]
    refine add_le_add le_rfl ?_
    change T.tag.score v + G.score t ≤ A.score j + T.tag.score v + (G.score t - A.score j) + d
    linarith

theorem estimate [Nontrivial N] [Helpers] {P : Probe c.D.data L} {cost : ℝ}
    (h : K.Good) (ht : T.Legal K.osc) (hg : G.Legal K.osc)
    (ha : ReadyTray c P K (0,G.time) A)
    (hs : Fit K.osc (gate G A S) c.frame (K.RelV G.time) cost)
    (r : Rebuild G A S) :
    P * c.frame.quoteGate c.reader K.osc T G ≤ (total c P K T).shift cost := by
  apply (mul_le_mul_right ((feed h ht hg ha.legal hs.1 r).trans
    (kit_default h ((ha.legal.stamp _).pair ht) hs)) P).trans
  rw [Probe.mul_shift]
  exact Probe.shift_mono (ha.paid.le ht) le_rfl

end Socket
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
