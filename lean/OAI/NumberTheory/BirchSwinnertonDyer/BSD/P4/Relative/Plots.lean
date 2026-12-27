module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Solo

/-!
# Comparing potentials via germ cohomology

`Plots i b φ` means the normalized potential φ computes Euler of
the b-projected disk cohomology, with precision index i.
This characterizes φ almost everywhere and permits comparisons and
decompositions. An entire sector family does this for `b` if it models
the masked pivots at germ level (e.g. at visible speeds).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
open SharedCat _root_.CategoryTheory CategoryTheory Limits
open Depth P3 P3.Paired Vol Jensen Germ Potential
open Filter MeasureTheory

variable {S : Probe} [S.Saturated] (i : Precision.Index)
variable {Q : Pair (EntCat (Ban ℂ S)) ℤ} (b : Q ⟶ Q)


/-- Disk realization on lanes. -/
abbrev diskRealization (D : Disk) : EntCat (Ban ℂ S) ⥤ (i.site S).RAb := growth (O i D)

/-- Disk cohomology. -/
abbrev diskH (D : Disk) := readH (diskRealization (S := S) i D)

/-- Normalized potential with disk curvature given by projected disk cohomology.
`mass` packages local finiteness, summability, and curvature identity. -/
structure Plots (φ : ℂ → ℝ) : Prop where
  normalized : Normalized φ
  mass : ∃ μ, HasCurvature φ μ ∧
    ∀ D, HasEuler LengthInf.chosen (fun n => (diskH i D n).map b) (μ.eval D.set)

namespace Plots
variable {i b}
variable {Q' : Pair (EntCat (Ban ℂ S)) ℤ} {b' : Q' ⟶ Q'}
variable {φ φ' ψ : ℂ → ℝ}

lemma tracks (h : Plots i b φ) {μ : Mass} (hμ : HasCurvature φ μ) (D : Disk) :
    HasEuler LengthInf.chosen (fun n => (diskH i D n).map b) (μ.eval D.set) := by
  obtain ⟨ν,hν,hD⟩ := h.mass
  rw [hμ.eval_eq hν D.compact (Set.subset_univ _)]
  exact hD D

lemma congr (h : Plots i b φ) (e : φ =ᵐ[volume] φ') : Plots i b φ' where
  normalized := h.normalized.congr e
  mass := by
    obtain ⟨μ,hμ,hD⟩ := h.mass
    exact ⟨_, hμ.congr (aeOn_univ.mpr e), hD⟩

lemma of_rank (h : Plots i b φ)
    (he : ∀ D n, erk ((diskH i D n).map b) = erk ((diskH i D n).map b')) :
    Plots i b' φ := by
  obtain ⟨_,hμ,hD⟩ := h.mass
  exact ⟨h.normalized, _, hμ, fun D => (hD D).congr (he D)⟩

lemma of_iso (h : Plots i b φ)
    (e : ∀ D n, (diskH i D n).obj Q ≅ (diskH i D n).obj Q')
    (he : ∀ D n, (diskH i D n).map b ≫ (e D n).hom = (e D n).hom ≫ (diskH i D n).map b') :
    Plots i b' φ := by
  obtain ⟨_,hμ,hD⟩ := h.mass
  exact ⟨h.normalized, _, hμ, fun D => (hD D).iso (e D) (he D)⟩

lemma unique (h : Plots i b φ) (h' : Plots i b φ') : φ =ᵐ[volume] φ' := by
  obtain ⟨_,hμ,hD⟩ := h.mass
  obtain ⟨_,hν,hD'⟩ := h'.mass
  exact h.normalized.unique h'.normalized hμ hν fun z r hr =>
    (hD ⟨z,r,hr.le⟩).unique (hD' _)


/-- Variation by a normalized correction, reduced to an identity of Euler numbers. -/
lemma eq_add (h : Plots i b φ) (h' : Plots i b' φ')
    (hψ : Normalized ψ) {ρ : Mass} (hρ : HasCurvature ψ ρ)
    (w : ∀ (D : Disk) (x y : ℝ),
      HasEuler LengthInf.chosen (fun n => (diskH i D n).map b) x →
      HasEuler LengthInf.chosen (fun n => (diskH i D n).map b') y →
      x = y + ρ.eval D.set) :
    φ =ᵐ[volume] φ' + ψ := by
  obtain ⟨_,hμ,hD⟩ := h.mass
  obtain ⟨_,hν,hD'⟩ := h'.mass
  refine h.normalized.unique (h'.normalized.add hψ) hμ (hν.add hρ) (fun z r hr => ?_)
  have hc := isCompact_closedBall z r
  rw [Mass.eval_add (hν.finite.total hc (Set.subset_univ _))
    (hρ.finite.total hc (Set.subset_univ _))]
  exact w ⟨z,r,hr.le⟩ _ _ (hD _) (hD' _)

lemma decomposition (h : Plots i b φ) (h' : Plots i b' φ')
    {H : Pair (EntCat (Ban ℂ S)) ℤ} (ht : Plots i (𝟙 H) ψ)
    {n : ℕ} (s : ∀ (D : Disk) (x y z : ℝ),
      let H' := diskRealization (S := S) i D
      Tracks H' LengthInf.chosen b x → Tracks H' LengthInf.chosen b' y →
      Tracks H' LengthInf.chosen (𝟙 H) z → x = y + (n : ℝ) * z) :
    φ =ᵐ[volume] φ' + (n : ℝ) • ψ := by
  obtain ⟨_,hμ,hD⟩ := ht.mass
  refine h.eq_add h' (ht.normalized.smul _) (hμ.smul _) ?_
  intro D x y hx hy
  rw [Mass.eval_smul]
  exact s D _ _ _ hx hy (hD D)

end Plots

section
variable {C : Type*} [Category* C] [Abelian C] {X X' Y Y' Z Z' : C}

/-- Kernel and cokernel agree up to isomorphism. -/
structure SameDefect (f : X ⟶ X') (g : Y ⟶ Y') : Prop where
  ker : Nonempty (kernel f ≅ kernel g)
  coker : Nonempty (cokernel f ≅ cokernel g)

namespace SameDefect

variable {f : X ⟶ X'} {g : Y ⟶ Y'} {k : Z ⟶ Z'}

@[refl] lemma refl (f : X ⟶ X') : SameDefect f f := ⟨⟨.refl _⟩,⟨.refl _⟩⟩

@[symm] lemma symm (h : SameDefect f g) : SameDefect g f :=
  ⟨⟨h.ker.some.symm⟩,⟨h.coker.some.symm⟩⟩

lemma trans (h : SameDefect f g) (h' : SameDefect g k) : SameDefect f k :=
  ⟨⟨h.ker.some ≪≫ h'.ker.some⟩,⟨h.coker.some ≪≫ h'.coker.some⟩⟩

lemma of_square {a : X ⟶ Y} {b : X' ⟶ Y'} (h : BicartesianSq f a b g) :
    SameDefect f g := by
  have := isIso_kernel_map_of_isPullback h.toIsPullback
  have := isIso_cokernel_map_of_isPushout h.toIsPushout
  exact ⟨⟨asIso (kernel.map _ _ _ _ h.w)⟩, ⟨asIso (cokernel.map _ _ _ _ h.w)⟩⟩


lemma rotate {p : X ⟶ X} {q : Y ⟶ Y} (a : X ⟶ Y) (b : Y ⟶ X)
    (hp : a ≫ b = p - 𝟙 _) (hq : b ≫ a = q - 𝟙 _) :
    SameDefect p q :=
  .of_square (bicartesian_of_lowering b hp hq)

lemma mono (h : SameDefect f g) (hf : Mono f) : Mono g := by
  rw [Preadditive.mono_iff_isZero_kernel] at hf ⊢
  exact hf.of_iso h.ker.some.symm

lemma transfer [LengthInf C] (h : SameDefect f g) (hf : Mono f) :
    Mono g ∧ elen (cokernel g) = elen (cokernel f) :=
  ⟨h.mono hf, (LengthInf.std C).len_iso h.coker.some.symm⟩

end SameDefect
end

/-- Level comparison identifies defects for emitted and growth pivots. -/
lemma SameDefect.level (D : Disk) {X : EntCat (Ban ℂ S)} {p : X ⟶ X}
    {f : stage X ⟶ stage X} {s : Speed} (hf : Acts p s s f)
    (hp : SpeedSlack (p - 𝟙 _) s s) :
    SameDefect ((O i D).map f) ((diskRealization i D).map p) :=
  .of_square (Lv.rootSquare i D hf hp)

namespace Plots

variable {b} {X : ℤ → Entire (Ban ℂ S)} {f : ∀ n, X n ⟶ X n}


/-- The determinant potential computes Euler numbers if each lane operator
models the growth realization of the masked pivot on germ kernel and cokernel. -/
lemma of_sector (hb : b ≫ b = b) (hf : Sector f)
    (h : ∀ D n, let u := (O i D).map (f n)
                let p := (diskRealization i D).map ((Q.mask b hb).blocks.p n)
                Mono u → Mono p ∧ elen (cokernel p) = elen (cokernel u)) :
    Plots i b (pot f) := by
  refine ⟨hf.normalized, _, hf.hasCurvature, fun D => ?_⟩
  refine Tracks.of_pivot (F := diskRealization i D) hb _
    (hf.mass_lt_top D.compact) (hf.eval D.compact).symm ?_
  intro n
  have hn := hf.nuc n
  have hu := hf.exists_ld_ne_bot n
  obtain ⟨hm, hlen⟩ := h D n (mono_O i D hn hu)
  exact ⟨hm, hlen.trans (elen_cokernel_O i D hn hu)⟩

lemma of_visible (hb : b ≫ b = b) {s : ℤ → Speed}
    (hv : (Q.mask b hb).Visible s) (hf : Sector hv.pair.blocks.p) :
    Plots i b (pot hv.pair.blocks.p) :=
  of_sector i hb hf fun D n =>
    (SameDefect.level i D (hv.acts_p n) (hv.pivot n)).transfer

end Plots
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
