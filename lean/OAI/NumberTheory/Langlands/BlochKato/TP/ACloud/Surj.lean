module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Tests
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone.Diagonal

/-! Embedding is onto if ball preimages bounded after cheap restrictions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable (A : ACloud E X) (B : ACloud E Y)
variable (f : X →ₗ[E.R] Y)

/-- If an ambient linear map (injective on tame) can lift bounded vectors with a radius bound
at arbitrarily low cost, then it admits actual preimages for tame vectors.
Contrast mere density or isomorphism in a rank category.
-/
theorem surjective_of_cost (inj : InjOn f A.tame)
    (lift : ∀ r c, 0 < c → ∃ s, E.h (B.ball r) (f '' A.ball s) ≤ c) :
    (B.tame : Set Y) ⊆ f '' A.tame := by
  intro y hy
  let T n := A.ball n ∩ (f ⁻¹' MulAction.orbit E.M y)
  let R n := (fun x => (f x,x)) '' T n
  have ef := E.equivar_linearMap f
  have tc (n) : E.Compact (T n) := A.stone.inter (A.compact _)
    (A.stone.preimage B.stone ef (E.compact_orbit y))
  have rc (n) : E.Compact (R n) := (tc n).image (ef.prodMk (.id E X))
  have cheap (c) (hc : 0 < c) :
      ∃ s, E.cost {m | m • y ∈ f '' A.ball s} ≤ c := by
    obtain ⟨r,w⟩ := hy _ (ENNReal.half_pos hc.ne')
    obtain ⟨s,h⟩ := lift r _ (ENNReal.half_pos hc.ne')
    refine ⟨s,(E.payBind w ?_).trans (ENNReal.add_halves _).le⟩
    intro m hm
    simp only [mul_smul]
    exact (E.le_h hm _).trans h
  obtain ⟨x,b⟩ := B.stone.fill A.stone (x := y) (fun n => rc n) (by
    intro i c hc
    obtain ⟨s,h⟩ := cheap c hc
    obtain ⟨j,hj⟩ := exists_nat_ge s
    refine ⟨i+j,Nat.le_add_right ..,E.payMono h ?_⟩
    rintro m ⟨z,hz,he⟩
    have : z ∈ T (i+j:ℕ) := ⟨A.mono (hj.trans (Nat.cast_le.mpr (Nat.le_add_left ..))) hz,
      ⟨m,he.symm⟩⟩
    exact ⟨(f z,z),⟨z,this,rfl⟩,he⟩)
  refine ⟨x,?_,?_⟩
  · intro c hc
    obtain ⟨s,h⟩ := cheap c hc
    refine ⟨s,b _ ((B.stone.prod A.stone).preimage A.stone Point.equivar_snd
      (A.compact s)) c (Eventually.of_forall fun n => E.h_le.mpr ?_)⟩
    rintro _ ⟨z,⟨hz,m,hm⟩,rfl⟩
    refine E.payMono ((E.valid.residual m _).trans h) ?_
    rintro p ⟨u,hu,e⟩
    change m • y = _ at hm
    change p • z ∈ A.ball _
    rw [mul_smul, hm, ← ef _ _] at e
    exact (inj (A.bounded hu) (A.bounded (A.stable _ p hz)) e) ▸ hu
  · have g := (B.stone.prod A.stone).equalizer B.stone
      (ef.comp Point.equivar_snd) Point.equivar_fst
    suffices (y,x) ∈ {p | f p.2 = p.1} from this
    refine E.valid.reflect (B.stone.prod A.stone) g (nonpos_iff_eq_zero.mp (b _ g 0 ?_))
    filter_upwards with n
    apply ((rc _).stable.h_subset _).le
    rintro _ ⟨_,_,rfl⟩
    rfl

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
