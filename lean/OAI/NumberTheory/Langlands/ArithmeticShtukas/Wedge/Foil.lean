module

public import OAI.NumberTheory.Langlands.ScenePack
import OAI.NumberTheory.Langlands.DG.Linear
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.HeartCost
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Reading the rank in a foil

Use any good metal itself as the foil, with mint coming from
its degree-zero heart. Rank and length there are computed entirely
from masses (and costs), so e.g. rank profiles on bounded ultraproducts
can be read via these without abelian completion or pp formulas on kernels.
-/

@[expose] public section

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open CategoryTheory DG LatticeModifications Filter Topology

lemma foil_matrix (M : Metal) : QLinear M.heart := by
  constructor
  intro X n hn
  have ne : (n : ℚ) ≠ 0 := by positivity
  use .heart ((n : ℚ)⁻¹ • 𝟙 X.1)
  constructor
  · change (n • 𝟙 X.1) ≫ ((n : ℚ)⁻¹ • 𝟙 X.1) = 𝟙 X.1
    rw [Linear.comp_smul, Category.comp_id, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ ne]
  · change ((n : ℚ)⁻¹ • 𝟙 X.1) ≫ (n • 𝟙 X.1) = 𝟙 X.1
    rw [Linear.smul_comp, Category.id_comp, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ ne]

abbrev boardHeart {M : Metal} (g : M.Good) : Heart where
  C := M.heart
  measured := g.integral.iMeasured
  qLinear := foil_matrix M

abbrev foil {M : Metal} (g : M.Good) : Mint (boardHeart g) where
  metal := M
  lift := .id _

lemma foil_good {M : Metal} (g : M.Good) : (foil g).Good 1 where
  metal := g
  exact := .id _
  pos := one_pos
  mass X := by
    rw [one_mul]
    exact (g.integral.sine_iHeart X).symm

/-- Rank formula for an arbitrary unit-scale mint. -/
def foilWeight (M : Metal) {X Y : M.C.Obj} (f : X ⟶ Y) : ℝ :=
  (M.price.mass X + M.price.mass Y - M.price.cost f) / 2

lemma foil_weight {H : Heart} {A : Mint H} (g : A.Good 1) {X Y : H.C} (f : Mor X Y) :
    (len H.C).rk f = foilWeight A.metal (A.up.map f) := by
  have hm (Z) : A.metal.price.mass (A.lift Z).1 = len H.C Z :=
    (g.mass Z).trans (one_mul _)
  change _ = (A.metal.price.mass (A.lift X).1 + A.metal.price.mass (A.lift Y).1 -
    A.metal.price.cost (A.lift.map f).unheart) / 2
  rw [Price.cost_heart_len g.exact _ hm, hm, hm]
  have h : (len H.C).rk f + len H.C f.range.quot = len H.C Y :=
    (len H.C).sb_add_quot _
  linarith

variable {I : Type} {U : UFrame I} [U.CI] [BUP.Law] (M : I → Metal)
open Metal

-- See also PriceTrim; give the short specialized arguments here to save imports.
lemma pack_mass (X : (bup U M).pre.Obj) :
    Tendsto (fun i => (M i).price.mass (X.1 i)) U.f
      (𝓝 ((pack U M).price.mass ((bup U M).ob X))) :=
  (matchesNow U M).mass_limit ((matchesNow U M).aligned_now X)

lemma pack_cost {X Y : (bup U M).pre.Obj} (f : X ⟶ Y) :
    Tendsto (fun i => (M i).price.cost (((bup U M).eval i).h.map f)) U.f
      (𝓝 ((pack U M).price.cost ((bup U M).q.h.map f))) := by
  let := (matchesNow U M).valid.pre_stable
  obtain ⟨Z,g,t⟩ := (bup U M).pre.triCat.cone f
  rw [(pack U M).price.cost_eq ((bup U M).q.exact t)]
  exact (pack_mass M Z).congr (fun i =>
    ((M i).price.cost_eq (((bup U M).eval i).exact t)).symm)

lemma pack_weight {X Y : (bup U M).pre.Obj} (f : X ⟶ Y) :
    Tendsto (fun i => foilWeight (M i) (((bup U M).eval i).h.map f)) U.f
      (𝓝 (foilWeight (pack U M) ((bup U M).q.h.map f))) :=
  (((pack_mass M X).add (pack_mass M Y)).sub (pack_cost M f)).div_const 2

lemma pack_heart (g : ∀ i, (M i).Good) (X : (bup U M).pre.Obj)
    (h : ∀ i, (M i).price.Ioc (-1/2) (-1/2+1) (X.1 i)) :
    (pack U M).price.Ioc (-1/2) (-1/2+1) ((bup U M).ob X) := by
  have lo : (pack U M).price.Ge 0 ((bup U M).ob X) := by
    rw [Price.ge_iff_r]
    intro q q0
    refine tendsto_nhds_unique ((matchesNow U M).tendsto_r q X)
      (tendsto_const_nhds.congr fun i => ?_)
    exact ((M i).price.ge_iff_r.mp ((g i).integral.pure_iHeart ⟨_,h i⟩).1 q q0).symm
  refine ⟨lo (by norm_num), ?_⟩
  rw [Price.low_iff_r]
  intro q q0
  exact tendsto_nhds_unique ((matchesNow U M).tendsto_r q X)
    (tendsto_const_nhds.congr fun i => ((M i).price.low_iff_r.mp (h i).2 q q0).symm)

omit [U.CI] [BUP.Law] in
lemma pack_bulk (X : ∀ i, (M i).heart) {m : ℝ}
    (h : Tendsto (fun i => (M i).price.mass (X i).1) U.f (𝓝 m)) :
    (bup U M).Bulk (fun i => (X i).1) :=
  (matchesNow U M).bulk.mpr ⟨
    ⟨_,_,Eventually.of_forall (fun i => (X i).2)⟩,
    ⟨m+1, h.eventually (ge_mem_nhds (lt_add_one m))⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
