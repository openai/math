module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Match
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.ArchBlocks

/-!
# From profiles to character comparison

Finite: the character of the WD Weil part is obtained by evaluating
a torus Laurent polynomial. Infinite: the shape labels give the two
character formulas.
-/

public noncomputable section

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open LocalWeil GlobalLanglandsGroup

private lemma trace_eq {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    {ρ : G →* GLC n} {P : Param G} (e : P.rep.Iso (asRep ρ)) (g : G) :
    (ρ g).val.trace = P.char g := by
  rw [← char_asRep, ← e.char, Param.char_rep]

private lemma evaluate_weilPart {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    (w : W) (P : Param (W × SU2)) :
    Evaluate (HasTime.time w) (fun z => P.char (w, SU2.torus z)) (P.weilPart.char w) := by
  induction P using Param.sp_induction with
  | zero => exact ⟨0, by simp⟩
  | add P Q hp hq =>
    obtain ⟨a, a₁, a₂⟩ := hp
    obtain ⟨b, b₁, b₂⟩ := hq
    refine ⟨a + b, ?_, ?_⟩
    · intro z
      simp only [Param.char_add, Pi.add_apply, a₁, b₁, Multiset.map_add, Multiset.sum_add]
    · simp only [Param.weilPart_add, Param.char_add, Pi.add_apply, a₂, b₂,
        Multiset.map_add, Multiset.sum_add]
  | sp A h _ =>
    let wt (i : Fin (h + 1)) : ℤ := h - 2 * (i.val : ℤ)
    refine ⟨Finset.univ.val.map (fun i => (wt i, A.char w)), ?_, ?_⟩
    · intro z
      simp only [Param.char_sp, SU2.char_sym_torus, Finset.mul_sum, Multiset.map_map]
      rfl
    · dsimp only
      rw [Param.weilPart_sp, ← Fin.sum_univ_eq_sum_range, Param.char_sum, Finset.sum_apply,
        Multiset.map_map]
      change _ = ∑ i, A.char w * (Real.exp (-HasTime.time w / 2) : ℂ) ^ wt i
      apply Finset.sum_congr rfl
      intro i _
      rw [Param.char_twist, mul_comm, Complex.ofReal_exp, ← Complex.exp_int_mul]
      congr 2
      simp only [wt]
      push_cast
      ring

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K]

lemma weilTrace_of_profile [LocCompatible K] (v : FinPlace F)
    {n : ℕ} (P : UCusp F n) (ρ : ZF K ι →ₜ* GLC n) (h : Profile K ι P ρ) :
    WeilTrace (scene K ι) v ρ (P.params.finite v).weilPart.char := by
  intro w
  change Evaluate (locFin K ι v (w, 1)).1.toAdd
    (fun z => (ρ (locFin K ι v (w, SU2.torus z))).val.trace) _
  have e (wu) : (ρ (locFin K ι v wu)).val.trace = (P.params.finite v).char wu :=
    trace_eq (h.1 v) wu
  simp_rw [LocCompatible.time_fin, ntime_apply_na, e]
  exact evaluate_weilPart w _

lemma infinite_comparison (p : Profiles K ι) (d : HaveDictionary) (v : InfinitePlace F) :
    InfiniteComparison (scene K ι) v := by
  intro n hn π ρ m s hs z
  have : NeZero n := ⟨hn⟩
  obtain ⟨P, i, h⟩ := p n π ρ m
  let Q := P.params.infinite v
  obtain ⟨valid, labels⟩ := ((d F n).arch P i v s).mp hs
  have eq : Q.archBlocks = s.labels := by
    apply Param.archBlocks_eq
    · intro b hb
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
      exact (valid j).1
    · rw [labels]
      rfl
  rw [← eq, ← Q.char_ofComplex, ← Q.char_arch_neg]
  exact ⟨trace_eq (h.2 v) _, trace_eq (h.2 v) _⟩

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
