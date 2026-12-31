module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Climate

/-!
# Tags and address reassignment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open Filter Topology

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Cells of a tag partition, as far as payout is concerned. The piece
for tag j will pay, at zero aperture, π times the average fee from
offsets in `region j`. -/
structure Lots (G W J : Type) where
  share : J → ℝ
  region : J → Set G
  center : J → G
  avg : J → W → W

namespace Lots
variable {J : Type}

def forward (L : Lots G W J) (g : G) (j : J) : G := (L.center j)⁻¹ * g

variable [Fintype J]

structure Fits (t : Climate G W) (U : Set G) (L : Lots G W J) : Prop where
  nonneg (j) : 0 ≤ L.share j
  total : ∑ j, L.share j = 1
  average (j) : t.Average (L.region j) (L.avg j)
  fits (j) : L.center j ∈ U
  region (j) : L.region j ⊆ U

/-- Gauge smallness ensures that forwarding addresses by tag representative
doesn't blur too much. Needed with ε→0. -/
def Sharp (l : G → ℝ) (V : Set G) (n : ℕ) (ε : ℝ) (L : Lots G W J) : Prop :=
  ∀ g ∈ V, ∀ j, ∀ x ∈ L.region j, (n:ℝ)^4 * l (g⁻¹ * (x * L.forward g j)) ≤ ε


theorem blur {t : Climate G W} {U : Set G} {L : Lots G W J}
    {l : G → ℝ} {V : Set G} {n : ℕ} {ε : ℝ}
    (fit : Fits t U L) (sharp : Sharp l V n ε L)
    {g : G} (hg : g ∈ V) (w : W) (f : W →L[ℝ] ℝ) {m : ℝ} (hm : 0 ≤ m)
    {H : Subgroup G} (hv : g ∈ H) (hu : U ⊆ (H : Set G))
    (modulus : ∀ x ∈ H, |f (t.shift g (t.shift x w - w))| ≤ ((n:ℝ)^4 * l x) * m) :
    |(∑ j, L.share j * f (L.avg j (t.shift (L.forward g j) w))) -
      f (t.shift g w)| ≤ ε * m := by
  have fill (x : ℝ) : x = ∑ j, L.share j * x := by rw [← Finset.sum_mul,fit.total,one_mul]
  rw [fill (f (t.shift g w)), fill (ε*m), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (fit.nonneg j)]
  refine mul_le_mul_of_nonneg_left ((fit.average j).bound f ?_) (fit.nonneg j)
  intro x hx
  have hh : g⁻¹ * (x * L.forward g j) ∈ H := H.mul_mem (H.inv_mem hv)
    (H.mul_mem (hu (fit.region j hx)) (H.mul_mem (H.inv_mem (hu (fit.fits j))) hv))
  simpa only [map_sub, t.stack, mul_inv_cancel_left] using
    (modulus _ hh).trans (mul_le_mul_of_nonneg_right (sharp g hg j x hx) hm)

end Lots

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
