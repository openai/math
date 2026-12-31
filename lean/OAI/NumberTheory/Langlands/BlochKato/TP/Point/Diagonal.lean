module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Interpolation modulo several submodules

Used to solve simultaneous sector equations and packet gluing problems (TP Y).
The obstruction length = sum of the individual drops minus the joint drop.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open scoped ENNReal
variable (E : Point) {X : Type} [AddCommGroup X] [Module E.R X]
variable {A B C : Submodule E.R X}

/-- Codimension of `A ⊓ B` in `A`, real version for finite-length `A`. -/
def drop (A B : Submodule E.R X) : ℝ := (E.h (A : Set X) B).toReal

theorem drop_nonneg (A B : Submodule E.R X) : 0 ≤ E.drop A B :=
  ENNReal.toReal_nonneg

theorem h_fin (ha : E.length A ≠ ⊤) (B : Submodule E.R X) :
    E.h (A : Set X) B ≠ ⊤ := by
  rw [length_submodule] at ha
  exact ne_top_of_le_ne_top ha (E.h_mono (Set.Subset.refl _) (Set.singleton_subset_iff.mpr B.zero_mem))

theorem drop_mono {D : Submodule E.R X} (hb : E.length B ≠ ⊤)
    (hab : A ≤ B) (hdc : D ≤ C) : E.drop A C ≤ E.drop B D :=
  ENNReal.toReal_mono (E.h_fin hb D) (E.h_mono hab hdc)

theorem force_drop (ha : E.length A ≠ ⊤) (B : Submodule E.R X) {x : X} (hx : x ∈ A) :
    E.Force (E.drop A B) (fun m => m • x ∈ B) :=
  Force.of_h (B := B) (E.drop_nonneg ..)
    (ENNReal.ofReal_toReal (E.h_fin ha B)).symm.le hx

theorem drop_eq (ha : E.length A ≠ ⊤) (hb : B ≤ A) :
    E.drop A B = (E.length A).toReal - (E.length B).toReal := by
  have hb' := ne_top_of_le_ne_top ha (E.length_mono hb)
  unfold drop
  rw [← E.h_add_length hb, ENNReal.toReal_add (E.h_fin ha B) hb', add_sub_cancel_right]

theorem drop_chain (ha : E.length A ≠ ⊤) (hb : B ≤ A) (hc : C ≤ B) :
    E.drop B C = E.drop A C - E.drop A B := by
  have hb' := ne_top_of_le_ne_top ha (E.length_mono hb)
  rw [E.drop_eq hb' hc, E.drop_eq ha hb, E.drop_eq ha (hc.trans hb), sub_sub_sub_cancel_left]

theorem Force.of_small {p : E.M → Prop}
    (h : ∀ ε : ℝ, 0 < ε → E.Force ε p) : E.Force 0 p := by
  refine ⟨le_rfl, ?_⟩
  rw [ENNReal.ofReal_zero]
  by_contra! hc
  obtain ⟨d, dp, hd⟩ := exists_between hc
  have dne := ne_top_of_lt hd
  exact hd.not_ge (by simpa [ENNReal.ofReal_toReal dne] using
    (h _ (ENNReal.toReal_pos dp.ne' dne)).2)

variable {ι : Type} [Fintype ι]

theorem length_piSubmodule {Y : ι → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
    (V : ∀ i, Submodule E.R (Y i)) :
    E.length (Submodule.pi Set.univ V) = ∑ i, E.length (V i) := by
  let e : Submodule.pi Set.univ V ≃ₗ[E.R] (∀ i, V i) :=
    { toFun v i := ⟨v.1 i, v.2 i trivial⟩
      invFun x := ⟨fun i => x i, fun i _ => (x i).2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [E.length_equiv e, E.length_pi]

variable {F : Submodule E.R X} {W : ι → Submodule E.R X}

private theorem diagonal_core (hw : ∀ i, E.length (W i) ≠ ⊤)
    (hf : ∀ i, F ≤ W i) (K : ι → Submodule E.R X)
    (c : ℝ) (hc : (∑ i, E.drop (W i) (K i)) - E.drop F (⨅ i, K i) ≤ c)
    (v : ι → X) (hv : ∀ i, v i ∈ W i) :
    E.Force c (fun m => ∃ x ∈ F, ∀ i, m • v i - x ∈ K i) ∧
      (E.Stone X → E.Compact (F : Set X) → (∀ i, E.Compact (K i : Set X)) →
        c ≤ 0 → ∃ x ∈ F, ∀ i, v i - x ∈ K i) := by
  let d : X →ₗ[E.R] (∀ i, X ⧸ K i) := LinearMap.pi fun i => (K i).mkQ
  let A := Submodule.pi Set.univ fun i => (W i).map (K i).mkQ
  let B := F.map d
  have ker : d.ker = ⨅ i, K i := by simp [d, LinearMap.ker_pi]
  have ba : B ≤ A := by
    rintro _ ⟨x, hx, rfl⟩ i _
    exact ⟨x, hf i hx, rfl⟩
  have la : E.length A = ∑ i, E.h (W i : Set X) (K i) := by
    simp only [A, length_piSubmodule, length_map_mkQ]
  have fin i := E.h_fin (hw i) (K i)
  have ha : E.length A ≠ ⊤ := la ▸ ENNReal.sum_ne_top.mpr fun i _ => fin i

  have price : E.drop A B ≤ c := by
    have lb := E.length_map F d
    rw [ker] at lb
    rw [E.drop_eq ha ba, la, lb, ENNReal.toReal_sum (fun i _ => fin i)]
    exact hc
  let t : ∀ i, X ⧸ K i := fun i => (K i).mkQ (v i)
  have ht : t ∈ A := fun i _ => ⟨_, hv i, rfl⟩
  have pay := (E.force_drop ha B ht).mono price
  constructor
  · apply pay.imp
    rintro m ⟨x, hx, he⟩
    refine ⟨x, hx, fun i => ?_⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (K i).mkQ _ = 0
    rw [map_sub, E.equivar_linearMap, sub_eq_zero]
    exact (congrFun he i).symm
  · intro stone cf ck hzero
    have sy := Stone.pi fun i => stone.module_quotient (ck i)
    have ht' : t ∈ B := (pay.mono hzero).reflect sy (cf.map d)
    obtain ⟨x, hx, he⟩ := ht'
    refine ⟨x, hx, fun i => ?_⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (K i).mkQ _ = 0
    rw [map_sub, sub_eq_zero]
    exact (congrFun he i).symm

/-- Force simultaneous interpolation by `F`, with cost equal to the length
of the obstruction quotient. -/
theorem force_diagonal (hw : ∀ i, E.length (W i) ≠ ⊤)
    (hf : ∀ i, F ≤ W i) (K : ι → Submodule E.R X)
    (v : ι → X) (hv : ∀ i, v i ∈ W i) :
    E.Force ((∑ i, E.drop (W i) (K i)) - E.drop F (⨅ i, K i))
      (fun m => ∃ x ∈ F, ∀ i, m • v i - x ∈ K i) :=
  (E.diagonal_core hw hf K _ le_rfl v hv).1

/-- Length test for interpolation, i.e. surjectivity of the diagonal map to
the product of quotients. -/
theorem diagonal (hw : ∀ i, E.length (W i) ≠ ⊤)
    (hf : ∀ i, F ≤ W i)
    (stone : E.Stone X) (cf : E.Compact (F : Set X))
    {K : ι → Submodule E.R X} (ck : ∀ i, E.Compact (K i : Set X))
    (ineq : ∑ i, E.drop (W i) (K i) ≤ E.drop F (⨅ i, K i))
    (v : ι → X) (hv : ∀ i, v i ∈ W i) :
    ∃ x ∈ F, ∀ i, v i - x ∈ K i :=
  (E.diagonal_core hw hf K 0 (sub_nonpos.mpr ineq) v hv).2 stone cf ck le_rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
