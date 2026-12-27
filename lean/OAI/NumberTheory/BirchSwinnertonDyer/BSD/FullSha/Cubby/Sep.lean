module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Arith

/-!
# Separating a cubby into branches

Integral injection with torsion cokernel. Generically the age cuts
compose across the branches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits
open P2 P2.H SharedCat
open Classical

variable {k : Knob} {s : Stage k} {K₀ K : Level} {h : K₀ ≤ K}

namespace Cubby

variable (c : Cubby s h) {A : Arith} (T : Tape A)

variable (σ : Branch h)

/-- Whole height on branches of a set. -/
def paint (a : Finset (Branch h)) : Profile :=
  ∑ τ ∈ a, c.box.pulse K τ.color

lemma paint_empty : c.paint ∅ = 0 := Finset.sum_empty
lemma paint_singleton : c.paint {σ} = c.box.pulse K σ.color := Finset.sum_singleton ..

lemma paint_nonneg (a) : 0 ≤ c.paint a :=
  Finset.sum_nonneg fun _ _ => c.box.pulse_nonneg _ _

lemma paint_insert {a} (hne : σ ∉ a) :
    c.paint (insert σ a) = c.box.pulse K σ.color + c.paint a :=
  Finset.sum_insert hne

lemma paint_insert_sup {a} (hne : σ ∉ a) :
    c.paint (insert σ a) = c.box.pulse K σ.color ⊔ c.paint a := by
  rw [paint_insert _ _ hne]
  ext z
  rw [Profile.add_apply, Profile.sup_apply, FreqBox.pulse_apply]
  split_ifs with hc
  · have hz : c.paint a z = 0 := by
      rw [paint, Profile.sum_apply]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [FreqBox.pulse_apply, _root_.ite_eq_right]
      intro he
      exact hne ((Subtype.ext (inv_injective (he.2.symm.trans hc.2)) : τ = σ) ▸ hτ)
    rw [hz, add_zero, max_eq_left c.box.pos.le]
  · rw [zero_add, max_eq_right (show 0 ≤ c.paint a z from c.paint_nonneg a z)]

lemma paint_univ : c.paint Finset.univ = c.box.pulse K₀ 1 := by
  ext z
  rw [paint,Profile.sum_apply,FreqBox.pulse_apply]
  split_ifs with hc
  · let τ : Branch h := ⟨(K.res z.g)⁻¹, show Level.restr h _ = 1 by
      rw [map_inv,Level.restr_res,hc.2,inv_one]⟩
    have hτ : K.res z.g = τ.color := (inv_inv _).symm
    rw [Finset.sum_eq_single_of_mem τ (Finset.mem_univ _),
      FreqBox.pulse_apply, _root_.ite_eq_left (And.intro hc.1 hτ)]
    intro σ _ hne
    rw [FreqBox.pulse_apply, _root_.ite_eq_right]
    exact fun he => hne (Subtype.ext (inv_injective (he.2.symm.trans hτ)))
  · refine Finset.sum_eq_zero fun σ _ => ?_
    rw [FreqBox.pulse_apply, _root_.ite_eq_right]
    exact fun he => hc ⟨he.1, by rw [← Level.restr_res h, he.2, σ.restr_color]⟩

lemma paint_mono : Monotone c.paint :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => c.box.pulse_nonneg _ _

lemma paint_le (a) : c.paint a ≤ c.box.pulse K₀ 1 :=
  (c.paint_mono (Finset.subset_univ a)).trans_eq c.paint_univ

def sep : A.C := ⨁ c.branch T

def part : Parts (c.branch T) (c.sep T) := Parts.ofBiproduct _

/-- Inclusion into the separated sum. -/
def diag : c.S T ⟶ c.sep T := (c.part T).lift (c.proj T)

@[reassoc]
lemma diag_π : c.diag T ≫ (c.part T).π σ = c.proj T σ := (c.part T).lift_π ..

def total : A.C := cokernel (c.diag T)
def vent : c.sep T ⟶ c.total T := cokernel.π (c.diag T)

instance : Epi (c.vent T) := by unfold vent total; infer_instance

@[reassoc] lemma diag_vent : c.diag T ≫ c.vent T = 0 := cokernel.condition _

variable [T.Base]

instance : Bundle (c.sep T) := by unfold sep; infer_instance

lemma mass_sep : mass (c.sep T) = c.μ := by
  rw [(c.part T).mass_eq_sum]
  simp_rw [mass_branch]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_comm]
  simpa only [Nat.card_eq_fintype_card] using c.m_mul_card

lemma le_kernel_paint (a) (u : Cut (T.obj c.w)) :
    u ≤ T.kernel c.w (c.paint a) ↔ ∀ σ ∈ a, u ≤ pullCut (c.fork T σ) ⊥ := by
  induction a using Finset.induction_on with
  | empty => simp [paint_empty]
  | @insert σ a h ih =>
    rw [paint_insert_sup _ _ h, T.kernel_sup _ (c.box.pulse_nonneg _ _) (c.paint_nonneg _),
      le_inf_iff, ih, Finset.forall_mem_insert, pull_fork_bot]

lemma pull_diag_bot : pullCut (c.diag T) ⊥ = ⊥ := by
  apply le_bot_iff.mp
  apply (Subobject.pull_le_pull_iff (A.η.map (c.π T))).mp
  rw [← pullCut, ← pullCut, pull_π_bot, ← paint_univ, le_kernel_paint]
  intro σ _
  rw [← π_proj, ← diag_π, pullCut_comp, pullCut_comp]
  exact pullCut_mono _ (pullCut_mono _ bot_le)

instance : IsIso (A.η.map (c.diag T)) := by
  have hm : Mono (A.η.map (c.diag T)) := by
    rw [← Subobject.kernel_eq_bot_iff, ← Subobject.pull_bot]
    exact c.pull_diag_bot T
  apply isIso_of_mono_of_len_le
  change mass _ ≤ mass _
  rw [mass_sep,mass_S]

instance : Mono (c.diag T) := (mono_generic_iff _).mp inferInstance

lemma shortExact :
    (ShortComplex.mk _ _ (c.diag_vent T)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

lemma deg_sep : deg (c.sep T) = deg (c.S T) + deg (c.total T) :=
  deg_shortExact (c.shortExact T)

instance : Torsion (c.total T) := by
  rw [← mass_eq_zero]
  have hm : mass (c.sep T) = mass (c.S T) + mass (c.total T) :=
    mass_shortExact (c.shortExact T)
  rw [mass_sep, mass_S] at hm
  exact (left_eq_add.mp hm)

lemma diag_age (i : unitInterval) :
    pushCut (c.diag T) (c.age T i) =
      (c.part T).gen.stack (fun σ => c.ageB T σ i) := by
  have hle : pushCut (c.diag T) (c.age T i) ≤
      (c.part T).gen.stack (fun σ => c.ageB T σ i) := by
    rw [Parts.le_stack]
    intro σ
    rw [Parts.gen_π, ← pushCut, ← pushCut_comp, diag_π]
    exact c.proj_age_le T σ i
  apply eq_of_le_of_size_le hle
  rw [size_pushCut,pull_diag_bot,inf_bot_eq,size_bot,sub_zero,
    size_age,Parts.size_stack_gen]
  simp_rw [size_ageB]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← c.m_mul_card]
  exact le_of_eq (by ring)

lemma proj_age (i : unitInterval) :
    pushCut (c.proj T σ) (c.age T i) = c.ageB T σ i := by
  rw [← diag_π,pushCut_comp,diag_age,Parts.pushCut_π_stack]

end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
