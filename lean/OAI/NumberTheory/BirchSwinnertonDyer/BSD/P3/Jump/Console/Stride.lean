module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ConsoleBasic

/-!
# Forward steps, and shifts modulo stable error
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] {X : C} {u : Pitch}

namespace Console
variable {K : Type*} [Zero K] [One K] [Inv K] (k : Console K (End X) u)

/-- Forward jumps through jet order w on V, with speed box [lo,hi].
Modulo this jet kernel the shift agrees with T, allowing error E. -/
def Stride (V E : Subobject X) (a : K) (T : End X) (lo hi w : ℝ) : Prop :=
  ∀ ⦃I J⦄, I ≤ u.span → J ≤ u.span → J.length ≤ w →
    J.fst ≤ I.fst + lo → I.snd + hi ≤ J.snd →
    Sends (k.shift J - T) (V ⊓ k.band I) (k.van a w ⊔ E)

variable {k} {E : Subobject X} {x y : El X} {I : NonemptyInterval ℝ}

lemma Stable.sup {S T} (h : k.Stable S) (g : k.Stable T) : k.Stable (S ⊔ T) :=
  fun _ ha => (h.mem ha).sup (g.mem ha)

lemma Stable.van_sup (h : k.Stable E) (c d) :
    x ∈ k.van c d ⊔ E ↔ k.tay c d ❯ x ∈ E := by
  rw [FM.mem_sup]
  refine ⟨?_, fun hx => ⟨_,k.sub_tay c d x,_,hx,?_⟩⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    rw [map_add,k.mem_van.mp hy,zero_add]
    exact h.tay _ _ hz
  · simp

/-- Shift uniqueness, robust modulo stable error. -/
lemma Stable.shift_sub (h : k.Stable E) (hi : I ≤ u.span) (hy : y ∈ k.band I)
    (he : x - y ∈ k.van 1 I.length ⊔ E) :
    k.shift I ❯ x - y ∈ E := by
  have hs := h.shift I ((h.van_sup ..).mp he)
  rw [← mul_act,k.shift_tay hi,map_sub,k.shift_fix hi hy] at hs
  exact hs

end Console
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
