module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Family

/-!
# Using the lifting and covariance assertions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer in
omit [Length C] in
/-- The Nakayama condition used in Liftable. -/
lemma reflects_of_mod (p n : ℕ) (hk : (p:End Y)^n = 0) {f : Y ⟶ X}
    (h : kernelSubobject f ≤ imageSubobject (p:End Y).coeHom)
    (e : End Y) (he : e*e=e) (hf : e.coeHom ≫ f = 0) : e = 0 := by
  have h₀ : imageSubobject e.coeHom ≤ imageSubobject (p:End Y).coeHom :=
    le_trans (by rw [Subobject.image_le_kernel_iff]; exact hf) h
  have hstep (k : ℕ) (hz : e * (p:End Y)^(k+1) = 0) : e * (p:End Y)^k = 0 := by
    rw [pow_succ, ← mul_assoc] at hz
    let d := e * (p:End Y)^k
    have hd : d * e = 0 := by
      change e.coeHom ≫ d.coeHom = 0
      rw [← Subobject.image_le_kernel_iff]
      exact h₀.trans (Subobject.image_le_kernel_iff.mpr hz)
    dsimp [d] at hd
    rwa [mul_assoc, ((Nat.cast_commute p e).pow_left k).eq, ← mul_assoc, he] at hd
  have hlast : e * (p:End Y)^0 = 0 :=
    Nat.decreasingInduction' (P := fun k ↦ e * (p:End Y)^k = 0)
      (fun k _ _ ↦ hstep k) (Nat.zero_le n) (by rw [hk,mul_zero])
  simpa using hlast

namespace Spin

variable {p : Nat.Primes} {S : Spin len p X} {z : End X}

def push (S : Spin len p X) (f : Phase p → Phase p) (hf : Measurable f) : Spin len p X :=
  ofEvents _ (S.isCountablyAdditive.push f hf)

lemma push_proj (S : Spin len p X) (f : Phase p → Phase p) (hf : Measurable f)
    {s} (hs : MeasurableSet s) :
    (S.push f hf).proj s = S.proj (f ⁻¹' s) := S.toEvents.push_apply _ hf hs

lemma Reads.push {B : Bool → Set (Phase p)} (f : Phase p → Phase p) (hf : Measurable f)
    (h : S.Reads z (fun b ↦ f ⁻¹' B b)) (hb : ∀ b, MeasurableSet (B b)) :
    (S.push f hf).Reads z B := by
  constructor
  · intro s
    by_cases hs : MeasurableSet s
    · rw [push_proj _ _ _ hs]; exact h.1 _
    · rw [null _ hs]; exact Commute.zero_right _
  · intro b
    simpa only [push_proj _ _ _ (hb b)] using h.2 b

end Spin

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
