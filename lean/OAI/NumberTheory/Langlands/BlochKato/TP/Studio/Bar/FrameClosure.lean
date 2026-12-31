module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Steady

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Function DC

variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

variable {F : Fabric R (Twist P S)} {η : E →ₗ[R] F.A} {g : t.Wind}
variable (c : t.Cast X F η) (h : t.Fueled X g)

namespace Cast

include c h

private lemma slack {K : Set D} (fin : K.Finite) (reg : F.Reg K)
    (z : Temp) (U : Set ℕ) {n}
    (raw : ∀ d, t.Raw z U d → z.Bound n (F.slot K d)) :
    ∀ d, z.test t U d → z.Bound n (F.slot K d) := by
  apply g.slack z h.ok U _ raw
  intro d i
  refine (c.still h fin reg i d).mono ?_
  intro ε k cap p hp lp v j hj
  obtain ⟨⟨_,x⟩,⟨_,y⟩⟩ := k cap p hp lp
  cases z
  · exact (y.van_iff _).mp (v j hj)
  · exact (x.van_iff _).mpr (v j hj)

private lemma align : F.Aligned t.bed := by
  have reg : F.Reg ∅ := fun _ hx => hx.elim
  refine ⟨h.ok.bed,c.pos,c.covered h,?_,?_⟩
  · intro d I cold
    exact (Temp.Bound.empty (z := .cold)).mp
      (slack c h Set.finite_empty reg .cold I
        (fun _ r => Temp.Bound.empty.mpr (c.raw_lower h I _ r)) d cold)
  · intro d I hot
    exact (Temp.Bound.empty (z := .hot)).mp
      (slack c h Set.finite_empty reg .hot (I : Set ℕ)ᶜ
        (fun _ r => Temp.Bound.empty.mpr (c.raw_upper h I _ r)) d hot)

private lemma boosting (a) (w : F.Loom t.bed a) (b : F.Bounds t.bed a) :
    F.Boost t.bed a where
  lower {l} hl {d} I hI cold := by
    refine slack c h l.cuts_finite (w.reg ⟨_,hl,rfl⟩) .cold I ?_ d cold
    rintro e ⟨_,pay,f⟩
    exact b.beside_lower hl I hI (pay.subset (Set.subset_univ _))
      (fun i hi => le_neg.mp (f i hi))
  upper {l} hl {d} I hI hot := by
    refine slack c h l.cuts_finite (w.reg ⟨_,hl,rfl⟩) .hot _ ?_ d hot
    rintro e ⟨_,pay,f⟩
    exact b.beside_upper hl I hI (pay.subset (Set.subset_univ _))
      (fun i hi hj => f i (not_or.mpr ⟨hi,hj⟩))

end Cast

theorem portal : Portal where
  law c h := ⟨Cast.align c h, Cast.boosting c h⟩

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
