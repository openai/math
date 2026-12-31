module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Stabilizer

/-!
# Starting motions in the distinguished block
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Config

variable (g)

omit [Evaluators K]

/-- Insert motions at the distinguished block. -/
def start : (Fin g.n → ZF K g.ι) →ₜ* (g.d.High → TimeGroup K) where
  toFun x i := if (g.d.pos.symm i).1 = g.block then
    ZF.subtype K g.ι (x (g.d.pos.symm i).2) else 1
  map_one' := by funext i; simp
  map_mul' x y := by
    funext i
    dsimp
    split <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    split
    · exact (ZF.subtype K g.ι).continuous.comp (continuous_apply _)
    · exact continuous_const

variable (x : Fin g.n → ZF K g.ι)

lemma start_pos (b i) :
    g.start x (g.d.pos (b,i)) =
      if b = g.block then ZF.subtype K g.ι (x i) else 1 := by
  change (if (g.d.pos.symm (g.d.pos (b,i))).1 = g.block then
    ZF.subtype K g.ι (x (g.d.pos.symm (g.d.pos (b,i))).2) else 1) = _
  simp

lemma fixes_start : g.Fixes (g.start x) := by
  intro j
  obtain ⟨⟨b,i⟩,rfl⟩ := g.d.pos.surjective j
  rw [start_pos]
  split
  · rename_i hb
    rw [hb, g.d.highLetter_pos, g.get_block]
    exact (g.perm_σ₀_iff _).mpr ⟨_,rfl⟩
  · simp

lemma start_single (i) (z : ZF K g.ι) :
    g.start (Pi.mulSingle i z) = Pi.mulSingle (g.pos i) (ZF.subtype K g.ι z) := by
  funext j
  obtain ⟨⟨b,k⟩,rfl⟩ := g.d.pos.surjective j
  simp only [start_pos, Pi.mulSingle_apply, pos, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
