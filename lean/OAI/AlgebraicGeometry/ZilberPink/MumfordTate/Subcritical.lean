module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.SummandInequality

/-! # Singleton-line weight shift -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open FlagInterpolation

variable {I : Type} [DecidableEq I] [Fintype I]
variable {S : Summand I} {v : I → ℤ} {F : Tape ℂ I} {w : I → ℤ}

def BelowThreshold (w : I → ℤ) (v : I → ℤ) : Prop := ∀ i, v i ≠ 0 → w i ≤ 0

omit [DecidableEq I] [Fintype I] in
lemma submerged_iff :
    BelowThreshold w v ↔ (Int.cast ∘ v : _ → ℂ) ∈ std (-w) 0 := by
  simp [mem_std, BelowThreshold]
  exact forall_congr' (fun i => by omega)

omit [DecidableEq I] [Fintype I] in
lemma JumpBound.not_zero {v : I → ℂ} {p} (b : JumpBound F p v) : v ≠ 0 :=
  fun h => b.2 (h ▸ zero_mem _)

lemma deck_break {N} (h : Fits N F) (b : JumpBound F 0 (Int.cast ∘ v))
    (l : S.over ℂ = ℂ ∙ (Int.cast ∘ v)) :
    deck S F = std 0 := by
  ext p y
  have m := post_mem S ℂ y
  rw [l, Submodule.mem_span_singleton] at m
  obtain ⟨c,t⟩ := m
  change post S ℂ *ᵥ y ∈ F p ↔ _
  rw [mem_std, ← t]
  by_cases u : p ≤ 0
  · exact ⟨fun _ i lt => (lt.not_ge u).elim,fun _ => h.anti u ((F _).smul_mem _ b.1)⟩
  constructor
  · intro e
    have z : c = 0 := by
      by_contra ne
      exact b.2 (h.anti (by omega : 0+1 ≤ p) (((F p).smul_mem_iff ne).mp e))
    have g : y = 0 := post_injective S ℂ (by rw [← t,z,zero_smul,mulVec_zero])
    exact g ▸ fun _ _ => rfl
  · intro e
    rw [t, show y = 0 from funext fun i => e i (lt_of_not_ge u), mulVec_zero]
    exact zero_mem _

lemma rings_break {N} (h : Fits N F) (b : JumpBound F 0 (Int.cast ∘ v))
    (l : S.over ℂ = ℂ ∙ (Int.cast ∘ v))
    {i} (ne : v i ≠ 0) (nw : 0 ≤ w i) :
    Rings S w F := by
  refine ⟨fun _ => i,?_,?_⟩
  · have a : S.s.card = 1 := by
      rw [← S.finrank_over (R:=ℂ),l,finrank_span_singleton b.not_zero]
    let : Unique S.s := (Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa)).some
    rw [det_unique]
    have : Int.cast ∘ v ∈ S.over ℂ := l.symm ▸ Submodule.mem_span_singleton_self _
    rw [S.over_eq_range] at this
    obtain ⟨y,e⟩ := this
    have f : (post S ℂ *ᵥ y) i ≠ 0 := ne_of_eq_of_ne (congrFun e i) (Int.cast_ne_zero.mpr ne)
    rw [mulVec,dotProduct,Fintype.sum_unique] at f
    exact Int.cast_ne_zero.mp (left_ne_zero_of_mul f)
  · rw [deck_break h b l, Shows.one.ht]
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => nw

variable {i : FI} {X : AffineSystem i} {Z : Hall} {f : Pass Z X.H} {e : TensorExpr}

local notation "up" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

lemma StableLine.wake {v} (h : StableLine X f e v) :
    ∃ S d, Wake (gammaOn X f e) v S d ∧ S.over ℂ = ℂ ∙ (Int.cast ∘ v) := by
  let A : Matrix (e.idx X.n) Unit ℤ := Matrix.of fun i _ => v i
  obtain ⟨S,d,_,g⟩ := Summand.exists_fullSpan A
  refine ⟨S,d,⟨g.d_pos,?_,?_⟩,?_⟩
  · intro t
    rw [← S.map_mem_over_iff (algebraMap ℤ_[2] ℚ_[2]) (IsFractionRing.injective ..), ← up_action]
    obtain ⟨c,q⟩ := h t
    rw [q]
    exact (S.over _).smul_mem _ (S.map_mem_over (Int.castRingHom ℚ_[2]) (g.col_mem ()))
  · intro x hx
    rw [Nat.cast_smul_eq_nsmul, ← one_smul ℤ_[2] (d • x)]
    refine g.smul_mem _ _ (fun _ => ?_) hx
    rw [one_smul]
    refine Submodule.subset_span ⟨1,?_⟩
    simp
    rfl
  · rw [g.over_eq_span (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr g.d_pos.ne'))]
    rw [Set.range_unique]
    rfl

lemma trim {N} (h : Fits N F) (g : InScale N w)
    (b : JumpBound F 0 (Int.cast ∘ v)) (l : S.over ℂ = ℂ ∙ (Int.cast ∘ v)) :
    ∃ m : ℤ, m.natAbs ≤ N ∧ BelowThreshold (fun i => w i - m) v ∧
      Rings S (fun i => w i - m) F := by
  let T := Finset.univ.filter fun i => v i ≠ 0
  have t i : i ∈ T ↔ v i ≠ 0 := by simp [T]
  have ne : T.Nonempty := by
    obtain ⟨i,n⟩ := Function.ne_iff.mp b.not_zero
    exact ⟨i,(t _).mpr (Int.cast_ne_zero.mp n)⟩
  obtain ⟨i,hi,top⟩ := T.exists_max_image w ne
  exact ⟨w i, by have := g i; omega, fun j n => sub_nonpos.mpr (top _ ((t _).mpr n)),
    rings_break h b l ((t _).mp hi) (sub_nonneg.mpr le_rfl)⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
