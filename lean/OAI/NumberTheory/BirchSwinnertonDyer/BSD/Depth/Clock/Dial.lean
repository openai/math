module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Exp

/-!
# Lifting clocks

A clock on the underlying object with lifts of all bit arrows
is itself a flag-valued clock; the exponential agrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock
open _root_.CategoryTheory CategoryTheory P3.Vol FlagBan

variable {P : Probe} [P.Saturated] {X : PropCat (FlagBan ℝ P)}
    (y : Clock ((propU ℝ P).obj X))

section Lift
variable (f : ℕ → (X ⟶ X)) (e : ∀ n, (y.bits.bit n).asHom = (propU ℝ P).map (f n))

def bitsUp (e : ∀ n, (y.bits.bit n).asHom = (propU ℝ P).map (f n)) : Bit X where
  bit := f
  idem n := by
    change f n ≫ f n = f n
    apply (propU ℝ P).map_injective
    rw [Functor.map_comp, ← e]
    exact y.bits.idem n
  commute m n := by
    change f n ≫ f m = f m ≫ f n
    apply (propU ℝ P).map_injective
    rw [Functor.map_comp,Functor.map_comp, ← e, ← e]
    exact y.bits.commute m n

theorem bits_tame : Clock.Tame (bitsUp y f e) := by
  obtain ⟨l,a,b,c,d⟩ := y.tame
  refine ⟨l,a,b,c,(U_reflects ℝ P).dWt ?_⟩
  simpa only [e] using! d

abbrev hoist : Clock X :=
  ⟨y.face, bitsUp y f e, bits_tame y f e⟩

end Lift

attribute [local irreducible] FlagBan.instPreadditive

variable (x : Clock X) (h : y.face = x.face)
    (e : ∀ n, (y.bits.bit n).asHom = (propU ℝ P).map (x.bits.bit n).asHom)

include e in
private theorem dtime_U :
    y.bits.dtime.asHom = (propU ℝ P).map x.bits.dtime.asHom := by
  apply MatSystem.hom_ext
  apply y.hasSum.unique
  have eq (n : ℕ) :
      (y.bits.term n).asHom = (propU ℝ P).map (x.bits.term n).asHom := by
    change Bit.mesh (n+1) • (y.bits.bit n).asHom = (propU ℝ P).map (Bit.mesh (n+1) • (x.bits.bit n).asHom)
    rw [Functor.map_smul,e]
  simp only [eq]
  exact x.hasSum.map (Mat.mapAddHom (U ℝ P)) (Mat.continuous_map _ (U_preserves.{0} ℝ P).continuous)

include e h

theorem time_U :
    y.time.asHom = (propU ℝ P).map x.time.asHom := by
  let F := propU ℝ P
  rw [time_asHom,time_asHom,h,F.map_add,F.map_smul,F.map_smul,
    F.map_id,dtime_U y x e]

theorem exp_U :
    y.exp = (pmU ℝ P).map x.exp := by
  apply PMCat.series_ext
  rw [series_exp, show y.time = (propU ℝ P).map x.time from time_U y x h e, ← Formal.map_Exp]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock
