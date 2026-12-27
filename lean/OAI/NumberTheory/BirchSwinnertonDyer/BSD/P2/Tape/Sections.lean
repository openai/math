module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Both

/-!
# Diagonal

For the section rules in general see `Gamma`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory

namespace BSD.P2.Tape
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level} {p : Profile}

theorem diagonal (hp : p.Lsc) (hF : p.AtLevel F) : T.Diagonal F p := by
  exact K10.Far.conclude T hp hF

theorem clear_diag (a b) (hp : 0 ≤ p) : Clear (T.diag a b p) :=
  let ⟨_, hF⟩ := p.level
  (T.core_kernel b hp hF).clear_Γ a

theorem size_diag (a b) (hp : 0 ≤ p) :
    size (T.diag a b p) = Hcut (T.kernel b p) a :=
  let ⟨_, hF⟩ := p.level
  (T.core_kernel b hp hF).size_Γ a

theorem Hcut_kernel_right (a b) (hp : 0 ≤ p) (z) :
    Hcut (T.kernel b (p.right z)) (z.R * a) = z.R * Hcut (T.kernel b p) a :=
  let ⟨_, hF⟩ := p.level
  (T.orbit_kernel b hp hF).Hcut a z

theorem pull_radix_left_diag {a a'} (r : Nat.Primes) (h : a ≤ a') (b) (hp : 0 ≤ p) :
    pullCut (T.radix r a a' ▷ T.obj b) (T.diag a' b p) = T.diag a b p :=
  let ⟨_, hF⟩ := p.level
  (T.core_kernel b hp hF).pull_radix_Γ r h

theorem pull_radix_right_diag (a) {b b'} (r : Nat.Primes) (h : b ≤ b') (hp : 0 ≤ p) :
    pullCut (T.obj a ◁ T.radix r b b') (T.diag a b' p) = T.diag a b p := by
  obtain ⟨_, hF⟩ := p.level
  rw [diag, diag, ← (T.core_kernel b' hp hF).Γ_pull, T.pull_radix_kernel _ h hp]

theorem diag_sup (a b) {q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    T.diag a b (p ⊔ q) = T.diag a b p ⊓ T.diag a b q := by
  obtain ⟨_, hFp, hFq⟩ := p.common_level q
  rw [diag, T.kernel_sup b hp hq]
  exact (T.core_kernel b hp hFp).Γ_inf (T.core_kernel b hq hFq) a

theorem diag_antitone (a b) {q : Profile} (hp : 0 ≤ p) (hle : p ≤ q) :
    T.diag a b q ≤ T.diag a b p := by
  rw [← inf_eq_right, ← T.diag_sup a b hp (hp.trans hle), sup_eq_right.mpr hle]

omit [H.Good A] in
open MeasureTheory in
theorem diag_congr (a b) {q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p =ᵐ[volume] q) :
    T.diag a b p = T.diag a b q := by
  rw [diag, diag, T.kernel_congr b hp hq he]

theorem Hcut_kernel_zero (b) (hp : p.Lsc) : Hcut (T.kernel b p) p.nu = 0 :=
  let ⟨_, hF⟩ := p.level
  (T.diagonal hp hF).Hcut_zero b

theorem transpose_diag (a b) (hp : p.Lsc) :
    pushCut (β_ _ _).hom (T.diag a b p) = T.diag b a p.transpose := by
  obtain ⟨_, hF⟩ := p.level
  exact (T.diagonal hp hF).transpose a b

theorem diag_prior_le_rect (a b) (hp : p.Lsc) {m n f g : Profile}
    (hm : m.Basic) (hn : n.Basic) (hf : f.Basic) (hg : g.Basic) (h : p.TestPair f g) :
    T.diag a b p ⊓ (T.kernel a m ⊗ₖ T.kernel b n) ≤ T.rect a b (m + f) (n + g) := by
  obtain ⟨_, hF⟩ := p.level
  exact (T.diagonal hp hF).prior_rect hm hn hf hg h a b

theorem diag_le_rect (a b) (hp : p.Lsc) {f g : Profile}
    (hf : f.Basic) (hg : g.Basic) (h : p.TestPair f g) :
    T.diag a b p ≤ T.rect a b f g := by
  have hz : Profile.Basic 0 := ⟨le_rfl, 0, by simp⟩
  have he := T.diag_prior_le_rect a b hp hz hz hf hg h
  rwa [kernel_zero, kernel_zero, tensorCut_top_top, inf_top_eq, zero_add, zero_add] at he

theorem le_diag_of_packets {a b} {Z : Cut (T.obj a ⊗ T.obj b)}
    (hp : p.Lsc) (hF : p.AtLevel F)
    (h : ∀ f g : Profile, f.AtLevel F → g.AtLevel F → f.IsPacket → g.IsPacket →
      p.StrictPair f g → Z ≤ T.rect a b f g) : Z ≤ T.diag a b p :=
  (T.diagonal hp hF).generation h

theorem size_diag_inf_tensor_kernel (a b) (hp : p.Lsc) {m n : Profile}
    (hm : m.Basic) (hn : n.Basic) :
    size (T.diag a b p ⊓ (T.kernel a m ⊗ₖ T.kernel b n)) =
      size (T.diag (a - m.mu) (b - n.mu) p) := by
  obtain ⟨_, hF⟩ := p.level
  exact (T.diagonal hp hF).prior_size hm hn a b

theorem diag_compare {q : Profile} (hp : p.Lsc) (hq : q.Lsc)
    (hpF : p.AtLevel F) (hqF : q.AtLevel F) (h : q.StrictlyInside p) :
    ∃ δ > 0, ∀ {f : Profile}, f.Lsc → f.AtLevel F → f.Within F 1 δ → ∀ a b,
      T.diag a b p ≤ T.rect a b f q ∧
      ∀ Z : Cut (T.obj a ⊗ T.obj b), Rational Z → Z ≤ T.rect a b f p →
        cutDeg Z + f.nu * dirDist Z (T.diag a b q) ≤ cutDeg (Z ⊓ T.diag a b q) :=
  (T.diagonal hp hpF).compare hq hqF h

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
