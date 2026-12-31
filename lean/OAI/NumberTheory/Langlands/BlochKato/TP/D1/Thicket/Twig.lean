module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Copse

/-!
# Iterate pullback reconstruction of sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
  {κ : I → Cardinal.{0}} {T : Point.Transfer src u s κ}

open Studio

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G : ∀ i, Fabric (src i).R D} {J : Set D} {a b c d : D}
  {H : D → Prop} {t : Thicket T F G J H}

lemma Thicket.Twig.below {l : d ≤ a} {m : a ≤ c} {r : b ≤ c}
    (i : t.Twig a) (j : t.Twig b) (k : t.Twig c)
    (f : Copse T F J l m r) (g : Copse T G J l m r) :
    Nonempty (t.Twig d) := by
  have pair : ∀ x, x ∈ Set.range (grow T F J l 0) ↔ i.low x ∈ Set.range (grow T G J l 0) := by
    intro x
    rw [f.test, g.test, i.transport k m]
    exact match_range _ (j.transport k r) _
  obtain ⟨low,eq⟩ := pair_range f.mono g.mono pair
  obtain ⟨v,hv,u,inj⟩ := i.rooted
  refine ⟨low, ?_, v,hv,l.trans u, ?_⟩
  · intro z h le x
    obtain ⟨w,hw,n,p⟩ := t.join hv h
    apply t.inj h hw p
    rw [t.transport h hw,grow_grow,grow_grow,
      ← grow_grow T l (u.trans n),eq,i.weld hw,grow_grow]
  · intro x y xy
    apply g.mono
    apply inj
    rwa [grow_grow,grow_grow]

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
