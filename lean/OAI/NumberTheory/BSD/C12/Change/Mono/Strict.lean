module
public import OAI.NumberTheory.BSD.C12.Change.Mono.Ladder
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C03.Zero
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C12.Change.Mono.Kernel
import OAI.NumberTheory.BSD.C12.BLex.StrictCogen

/-! # Strict monicity -/

public section
namespace OAI.NumberTheory.BSD.C12.Change.Triple.Live

open RankCircuits.EC (Geo)
open AG AC Function
open scoped ComplexOrder

variable {E : Geo} {A : AC} {P : Triple}
variable {T : BLex (widthChart E P.scope) A} {σ : ℝ}

variable [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI] [LexPSD]
variable [LexLength]

/-- At u = 0 the rank vanishes by monotonicity. -/
theorem ray_zero (h : P.Live T σ) (c : ℚ) :
    Subsingleton (T.over.eval (P.ray c 0)) := by
  change Subsingleton (T.eval (P.ray c 0)).obj
  rw [← Bundle.rank_eq_zero]
  refine le_antisymm ?_ (Bundle.rank_nonneg _)
  by_contra! he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  rw [← h.rank_ray c (by exact_mod_cast hq : 0 < q)] at hq'
  refine hq'.not_ge (T.gen.vol_mono (P.ray_valid ..) (P.ray_valid ..) ?_)
  rw [ray, ray, zero_smul, ← Rat.cast_smul_eq_qsmul ℝ q]
  exact add_le_add_right (smul_nonneg hq.le P.delta_nonneg) _

variable [EncodeAPI] {f g : MarkVal}

theorem ray_injective (h : P.Live T σ)
    (hf : f ∈ marks E P.delta) (hg : g ∈ marks E P.delta) (hn : NoBase f g)
    (c : ℚ) (n : ℕ) :
    Injective (T.over.act (P.ray c n) (P.ray c n + P.delta) f) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    have := h.ray_zero c
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    rw [Nat.cast_succ, ← ray_step]
    exact T.over.act_injective_next _ P.delta_valid hf hg hn ih

theorem strict [stage.SetupAPI] [LexCogenAPI] (h : P.Live T σ)
    (hf : f ∈ marks E P.delta) (hg : g ∈ marks E P.delta) (hn : NoBase f g)
    (U) :
    let i := (T.over.shiftMap P.delta_valid hf).app U
    Injective i ∧ TF i.range.quot := by
  refine (T.over.shiftMap P.delta_valid hf).strict_mono_of_cogen (P.cogen E) ?_ U
  intro n
  change let i := (T.over.shiftMap P.delta_valid hf).eval (P.ladder n)
         Injective i ∧ TF i.range.quot
  rw [ladder, LexMod.shiftMap_eval]
  refine ⟨h.ray_injective hf hg hn _ _, ?_⟩
  refine (T.act _ _ f).isStrict_semistable (h.semi_ray _ (by positivity)) ?_
  rw [ray_step]
  exact h.semi_ray _ (by positivity)

end OAI.NumberTheory.BSD.C12.Change.Triple.Live
