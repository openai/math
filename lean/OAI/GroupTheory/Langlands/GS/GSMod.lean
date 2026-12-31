module

public import OAI.GroupTheory.Langlands.GS
public import OAI.GroupTheory.Langlands.GC.GMod.Descend

/-!
# Modules over G_S
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GS

open NumberTheory.Langlands

open GC

variable {K : Type} [Field K] [NumberField K] (S : Finset (Place K))

/-- An absolute module descends to G_S. -/
def Descends (A : GMod (AbsGal K)) : Prop :=
  ∀ g, pi S g = 1 → ∀ x, A.ρ g x = x

theorem descends_iff (A : GMod (AbsGal K)) [T1Space A] :
    Descends S A ↔
      ∀ v : FinPlace K, v.toPlace ∉ S → ∀ τ ∈ AbsGal.inertia v.Comp,
        ∀ x, A.ρ (v.loc.galMap τ) x = x := by
  constructor
  · exact fun h v hv _ hτ ↦ h _ (loc_inertia S v hv hτ)
  · intro h g hg
    apply (A.mem_ker g).mp
    refine Kill.mem _ _ A.isClosed_ker ?_ hg
    rintro _ ⟨v,hv,τ,hτ,rfl⟩
    exact (A.mem_ker _).mpr (h v hv τ hτ)

variable {S} {A B : GMod (AbsGal K)} (d : Descends S A)

namespace Descends

/-- The descended module (unchanged carrier). -/
abbrev down (d : Descends S A) : GMod (GS S) :=
  A.down (pi S) (openQuotient S) d

theorem down_act (g x) : d.down.ρ (pi S g) x = A.ρ g x :=
  A.down_act _ _ _ _ _

theorem down_loc_act (v : Place K) (g x) :
    d.down.ρ (loc S v g) x = A.ρ (v.loc.galMap g) x := d.down_act _ _

/-- Identify inflation with original. -/
def back : GMod.Hom (d.down.res (pi S)) A where
  f := AddMonoidHom.id _
  cont := continuous_id
  comm := d.down_act

theorem back_f (x) : d.back.f x = x := rfl

include d in
theorem mono {T} (h : S ⊆ T) : Descends T A :=
  fun g hg ↦ d g (by rw [← restrict_pi h,hg,map_one])

def hom (e : Descends S B) (f : GMod.Hom A B) : GMod.Hom d.down e.down where
  f := f.f
  cont := f.cont
  comm g x := by
    obtain ⟨g,rfl⟩ := surjective S g
    rw [down_act,down_act,f.comm]

end Descends
end OAI.GroupTheory.Langlands.GS
