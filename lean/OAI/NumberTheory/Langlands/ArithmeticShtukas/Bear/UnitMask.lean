module

public import OAI.NumberTheory.Langlands.LatticeModifications.Delta
import OAI.NumberTheory.Langlands.LatticeModifications.Revenue.Unit

/-! Over a singleton mask, collection at Ω has exactly the quotient by K Ω as its target. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

variable {C : Ac} [Abel C] [Measured C]
variable {V : C} {K : Set Unit → Sb V}

open Classical in
private theorem exists_assembly (h : K ⊥ = ⊤) (Ω : Set Unit) :
    ∃ d : DeltaData (Set Unit) V, ∃ μ, Assembly Ω K μ d.β := by
  let b (i : Set Unit) : Mor V (K Ω).quot := if i = ⊥ then 0 else (K Ω).proj
  let μ (i : Set Unit) := len C (K i).quot
  have h0 : μ ⊥ = 0 := by
    have e := (len C).sb_add_quot (⊤ : Sb V)
    rw [Length.sb_top] at e
    simpa only [μ,h] using add_eq_left.mp e
  have rv := Revenue.of_unit h h0 rfl
  have z (i : Set Unit) (eq : Ω = ⊥) : b i = 0 := by
    simp only [b]
    split
    · rfl
    · apply Mor.ext
      intro x
      rw [Mor.zero_apply, ← Mor.mem_ker, Sb.ker_proj]
      rw [eq,h]
      simp
  refine ⟨⟨_,b⟩,μ, ?_⟩
  change Assembly Ω K μ b
  refine { toMaskBound := rv.toMaskBound
           add := ⟨by simp [b], ?_⟩
           supp := ?_
           kill := ?_
           attains := rfl
           generates := ?_ }
  · intro i j dj
    rcases Revenue.unit_cases i with rfl | rfl
    · simp [b]
    · have : j = ⊥ := le_bot_iff.mp (dj le_top le_rfl)
      subst j
      simp [b]
  · intro i
    rcases Revenue.unit_cases Ω with rfl | rfl
    · rw [z _ rfl, z _ rfl]
    · rw [show Set.univ ⊓ i = i from top_inf_eq i]
  · intro i
    rcases Revenue.unit_cases i with rfl | rfl
    · simp [b]
    · simpa [b] using rv.anti (show Ω ≤ Set.univ from le_top)
  · intro S g
    have gb := g Set.univ
    rw [show b Set.univ = (K Ω).proj by simp [b]] at gb
    exact top_unique ((K Ω).proj_epic.range.ge.trans gb)

theorem unit_assembly (h : K ⊥ = ⊤) (Ω : Set Unit) :
    ∃ μ, Assembly Ω K μ (collect Ω K).β :=
  Classical.epsilon_spec (exists_assembly h Ω)

theorem collect_unit (h : K ⊥ = ⊤) (Ω : Set Unit) :
    ((collect Ω K).β Ω).Epic ∧ ((collect Ω K).β Ω).ker = K Ω := by
  let b := (collect Ω K).β
  obtain ⟨μ,a⟩ : ∃ μ, Assembly Ω K μ b := unit_assembly h Ω
  have epi : (b Ω).Epic := by
    apply Mor.epic_iff_range.mpr
    refine a.generates _ ?_
    intro i
    rcases Revenue.unit_cases i with rfl | rfl
    · simp only [a.add.bot, Mor.range_zero, bot_le]
    · have : b Ω = b Set.univ := (congrArg b (inf_top_eq Ω)).symm.trans (a.supp _)
      rw [this]
  have le := a.kill Ω
  refine ⟨epi,(Measured.faithful.sb_eq le (le_antisymm ((len C).sb_mono le) ?_)).symm⟩
  apply le_of_add_le_add_right (a := len C ((b Ω).ker.quot))
  erw [(len C).sb_add_quot, ← Length.rk_eq_quot_ker, Length.rk_epic _ epi,a.attains]
  exact ((len C).sb_add_quot _).ge.trans (add_le_add le_rfl (a.bound Ω))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
