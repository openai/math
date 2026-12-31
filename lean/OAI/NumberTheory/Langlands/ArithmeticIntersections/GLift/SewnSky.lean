module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Sewn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PersistenceSky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.PasteSector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.LMS.Paste

/-! # Arbitrary measurable pasting in the BX sky -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open Arith Persistence _root_.MeasureTheory

variable {B : Base} [B.Valid] {K : LabelKit} [HaveSys] [QevalAPI] [HaveGroupingKit]

/-- BX sky pasting. Use VoteAPI.sectors as the last argument. -/
theorem sewn {N : Sky K B.R} [N.Grouped] (G : GLift N) [G.Sound] (v : B.R.Place)
    (vote : ∀ (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] [Nonempty ι]
      (s : v.Eval → ι), Continuous s → (∀ i, 0 < v.law.real {e | s e = i}) →
      ∃ w : ι → B.R.Place, v.Groups w ∧ ∀ i e, e.Picks (w i) ↔ s e = i) :
    Sewn (G.horizon v) where
  toValid := G.horizon_valid _
  clopen S hs := by
    obtain ⟨κ,hκ⟩ := B.exists_ec
    exact (QevalAPI.paste hκ
      ⟨fun n => B.prime (Infinite.natEmbedding _ n),
        fun _ _ h => B.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e))⟩
      v).clopen v.allBounded hs
  patch := by
    intro ι _ u hu A x hx
    let J := Set.range u
    let s e : J := ⟨_, Set.mem_range_self (f := u) e⟩
    have top (j) : IsOpen {e | s e = j} := by simpa only [s, Subtype.ext_iff] using hu j.val
    let : TopologicalSpace ι := ⊥
    let : DiscreteTopology ι := ⟨rfl⟩
    have : Nonempty J := ⟨s Classical.ofNonempty⟩
    have cs : Continuous s := by
      exact (IsLocallyConstant.iff_isOpen_fiber.mpr top).continuous
    have pos (j : J) : 0 < v.law.real {e | s e = j} := by
      obtain ⟨e,h⟩ := j.prop
      exact ENNReal.toReal_pos ((top j).measure_pos v.law ⟨e,Subtype.ext h⟩).ne'
        (measure_ne_top _ _)
    obtain ⟨w,hg,vote⟩ := vote J s cs pos
    obtain ⟨y,he⟩ := Sky.Grouped.exists_state hg (fun i => N.res _ (x i.val))
    have hy := Sky.Grouped.reg_of_parts hg y (fun i => by
      rw [he]
      exact (N.restricts (hg.sector i)).reg (hx _))
    exact ⟨y,hy,fun e => N.eval_eq_of_res_eq (hg.sector (s e)) hy (hx _) (he _)
      ((vote _ _).mpr rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
