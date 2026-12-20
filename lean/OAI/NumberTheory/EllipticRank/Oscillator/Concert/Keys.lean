module
public import OAI.NumberTheory.RankCircuits.Ramp.HChannel
public import OAI.NumberTheory.RankCircuits.Leaf.Pairing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

/-- Channel word data: at the leaves, channels on Packet. -/
abbrev Keys (E : EC.Env) := ℕˢ ⟶ᵢ HChannel (Packet E)

section

variable {P B C : Obj.{0}}

/-- Channel law determined by reading X. -/
@[internal] def Keyed (X : P ⟶ᵢ B) (K : HChannel P) := ★(Factors K.k X)

theorem keyed_iff (X : P ⟶ᵢ B) (K : HChannel P) :
    Keyed X K ↔ ∀ x y, X x = X y → HChannel.k K x = HChannel.k K y := by
  standardize; rfl

theorem Keyed.of {X : P ⟶ᵢ B} {K} (h : Keyed X K)
    {Y : P ⟶ᵢ C} (e : hFactors X Y) : Keyed Y K := by
  standardize with h e; exact h.trans e

theorem Keyed.prod {X : P ⟶ᵢ B} {K L} (h : Keyed X K) (k : Keyed X L) :
    Keyed X (HChannel.prod K L) := by
  standardize with h k
  intro x y e
  change (K.k x).prod (L.k x) = (K.k y).prod (L.k y)
  rw [h e,k e]

end

variable {E : EC.Env}

/-- Joint channels evaluated leafwise. -/
@[internal] def jointKeys (k l : Keys E) : Keys E :=
  ★(fun n => (k n).prod (l n))

variable {B : Obj.{0}}

/-- Read at each leaf. -/
@[internal] def sees [f : HFinite B] (x : fixed ℕ ⟶ᵢ Packet E ⟶ᵢ B) : Keys E :=
  ★(letI := f; fun n => Channel.delta (x n))

/-- Read a common reading. -/
@[internal] def reads [f : HFinite B] (x : Packet E ⟶ᵢ B) : Keys E :=
  sees (B:=B) ★(fun _ => x)

theorem jointKeys_val (k l : Keys E) (n : ℕˢ) :
    jointKeys k l n = HChannel.prod (k n) (l n) := by standardize; rfl

theorem sees_val [HFinite B] (x : fixed ℕ ⟶ᵢ Packet E ⟶ᵢ B) (n : ℕˢ) :
    sees x n = HChannel.delta (x n) := by standardize; rfl

theorem reads_val [HFinite B] (x : Packet E ⟶ᵢ B) (n : ℕˢ) :
    reads x n = HChannel.delta x := by standardize; rfl
