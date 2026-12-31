module

public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.Jensen.TameDefs

/-!
# Regularity of markings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

variable [LMS.RevalueAPI.{0}] {B : Base}
local notation "K(" p ")" => Tilt p (Cp p)

structure SoundAt (m : Marking B) (p : Nat.Primes) : Prop where
  tame (e) {S : Study K(p)} {U} : S.Domain U →
    ∀ ⦃A x⦄, x ∈ m p e S U A → Jensen.TameOn U x
  anti (e) {S : Study K(p)} {U V} :
    S.Domain U → S.Domain V → V ⊆ U → m p e S U ≤ m p e S V

def Sound (m : Marking B) : Prop :=
  ∀ p, SoundAt m p

variable {m n : Marking B} {p : Nat.Primes}

theorem SoundAt.sup (hm : m.SoundAt p) (hn : n.SoundAt p) :
    SoundAt (m ⊔ n) p where
  tame e _ _ dom _ _ hx := by
    rcases hx with hm' | hn'
    · exact hm.tame e dom hm'
    · exact hn.tame e dom hn'
  anti e _ _ _ h k sub :=
    sup_le_sup (hm.anti e h k sub) (hn.anti e h k sub)

theorem Sound.sup (hm : m.Sound) (hn : n.Sound) : Sound (m ⊔ n) :=
  fun p => (hm p).sup (hn p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
