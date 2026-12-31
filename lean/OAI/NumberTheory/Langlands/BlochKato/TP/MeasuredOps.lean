module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Lip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-! # Measured layers: compactness, finiteness and splitting lengths -/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {A : Spectrum R}
variable {E : Point} [Module E.R R]

namespace Spectrum

theorem compact_part [A.Resonates E] (h : E.Stone R) (I : Band) :
    E.Compact (A.part I : Set R) := by
  suffices (A.part I : Set R) = Set.range (A.slice I) by
    rw [this]; exact h.range (A.equiv_slice E _)
  exact Set.ext fun x =>
    ⟨fun hx => ⟨_, A.mem_part.mp hx⟩, by rintro ⟨y,rfl⟩; exact A.slice_mem_part ..⟩

theorem dime_sup {X Y : AddSubgroup R} (ht : E.Tidy X) (hu : E.Tidy Y)
    {I J : Band} (hx : X ≤ A.part I) (hy : Y ≤ A.part J) (h : I.hi ≤ J.lo) :
    E.dime (X ⊔ Y) = E.dime X + E.dime Y := by
  rw [← ht.valuation hu, ((A.disjoint_part h).mono hx hy).eq_bot, E.dime_bot, zero_add]

end Spectrum

variable {U : Type} {p : ℝ → U} {I J H : Band}

namespace Layer.Measured

section

variable [Preorder U] {L : Layer A U} (m : L.Measured E)
include m

theorem dime_split (hi : I.Pos) (h : I.Split J H) (d : U) :
    E.dime (L.level I d) = E.dime (L.level J d) + E.dime (L.level H d) := by
  rw [L.split h]
  exact Spectrum.dime_sup (m.tidy (hi.mono h.left) _) (m.tidy (hi.mono h.right) _)
    (L.le_part _ _) (L.le_part _ _) h.mid.le

variable [A.Resonates E]

theorem compact_family (I : Band) (p : ℝ → U) : E.Compact (L.family I p : Set R) := by
  have eq : (L.family I p : Set R) =
      (A.part I : Set R) ∩ ⋂ J, ⋂ (_ : J ≤ I), ⋂ d, ⋂ (_ : ∀ r ∈ J.range, p r ≤ d),
        A.slice J ⁻¹' (L.level J d : Set R) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    exact L.mem_family
  rw [eq]
  refine m.stone.inter (Spectrum.compact_part m.stone _) ?_
  exact m.stone.iInter fun J => m.stone.iInter fun _ =>
    m.stone.iInter fun d => m.stone.iInter fun _ =>
      m.stone.preimage m.stone (A.equiv_slice E _) (m.compact ..)

theorem tidy_family_of_upper (hi : I.Pos) {d : U} (hu : ∀ r ∈ I.range, p r ≤ d) :
    E.Tidy (L.family I p) :=
  (m.tidy hi d).of_le (L.family_le_level hu) (m.compact_family ..)

end

variable [AddCommGroup U] [Module ℝ U] [A.Resonates E]

section

variable [PartialOrder U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {L : Layer A U} (m : L.Measured E)
include m

theorem tidy_family (hi : I.Pos) (hp : I.Lip p) : E.Tidy (L.family I p) := by
  obtain ⟨_,h⟩ := hp.exists_bound
  exact m.tidy_family_of_upper hi h

theorem dime_family_split (hi : I.Pos) (hp : I.Lip p) (h : I.Split J H) :
    E.dime (L.family I p) = E.dime (L.family J p) + E.dime (L.family H p) := by
  rw [L.family_split h]
  exact Spectrum.dime_sup (m.tidy_family (hi.mono h.left) (hp.mono h.left))
    (m.tidy_family (hi.mono h.right) (hp.mono h.right))
    (L.family_le_part _ _) (L.family_le_part _ _) h.mid.le

end

variable [Lattice U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {L : Layer A U} (m : L.Measured E)
include m

theorem tidy_ribbon (hi : I.Pos) (s d : U) : E.Tidy (L.ribbon I s d) :=
  m.tidy_family hi (I.lip_affine ..)

theorem tidy_ray (hi : I.Pos) (d : U) : E.Tidy (L.ray I d) :=
  m.tidy_family hi (I.lip_smul _)

end Layer.Measured

namespace Budget

variable [AddCommGroup U] [Lattice U]
variable (B : Budget R U) (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

theorem family_compact (I : Band) (p : ℝ → U) : E.Compact (B.family I p : Set R) :=
  (B.measured E).compact_family ..

variable [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

theorem family_tidy (hi : I.Pos) (hp : I.Lip p) : E.Tidy (B.family I p) :=
  (B.measured E).tidy_family hi hp

theorem ribbon_tidy (hi : I.Pos) (s d : U) : E.Tidy (B.ribbon I s d) :=
  (B.measured E).tidy_ribbon hi s d

theorem ray_tidy (hi : I.Pos) (d : U) : E.Tidy (B.ray I d) :=
  (B.measured E).tidy_ray hi d

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
