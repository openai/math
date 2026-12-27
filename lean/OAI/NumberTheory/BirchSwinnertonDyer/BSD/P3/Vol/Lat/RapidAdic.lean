module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.RapidLoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.AdicDenom

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sigma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

open SharedCat
attribute [local irreducible] Adic.Hat Frac.functor

variable [P.Saturated] (p : Nat.Primes) {U : P.C}

section

variable (X : Lat P)

/-- Shrinking sequence of adic lattices. -/
def depth (n : ℕ) := Part.image ⊤ ((p.val ^ n) • X.unitι p)

section
omit [P.Saturated]
lemma depth_eq (n : ℕ) : X.depth p n = (X.unitPart p).image (p.val ^ n • 𝟙 _) := by
  rw [depth,unitPart,← Part.image_comp]
  simp

@[simp] lemma depth_zero : X.depth p 0 = X.unitPart p := by simp [depth,unitPart]

lemma depth_add (m n : ℕ) :
    X.depth p (m+n) = (X.depth p m).image (p.val ^ n • 𝟙 _) := by
  rw [depth_eq,depth_eq,← Part.image_comp]
  simp [add_comm m n,pow_add,mul_smul]

lemma depth_anti : Antitone (X.depth p) := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : p.val ^ (m+k) • X.unitι p =
      (p.val ^ k • 𝟙 _) ≫ (p.val ^ m • X.unitι p) := by
    simp [pow_add,mul_smul]
  rw [depth,e,Part.image_comp]
  exact Part.image_mono _ le_top

lemma loc_unit (x : X.adic p U) :
    Loc (fun g => ∃ n : ℕ, (X.unitPart p) (p.val ^ n • (X.adic p).res g x)) := by
  refine (Frac.loc_block _ _ x).mono ?_
  rintro V g ⟨n,y,hy⟩
  exact ⟨n,hy ▸ Part.mem_image _ (Part.top_apply y)⟩

lemma pow_iso (n : ℕ) : IsIso (p.val ^ n • 𝟙 (X.adic p)) :=
  (Frac.isLocal_obj (some p.val) (X.unit p)).isIso_block 0 n

end

variable {X} {Y : Lat P}

lemma h_depth (f : X ⟶ Y) (n : ℕ) :
    h (X.unitPart p) ((Y.depth p n).preimage (f.adic p)) ≤
      f.denom + ENNReal.ofReal (f.rank * (n * Real.log p.val)) := by
  have := Y.pow_iso p n
  have pp := pow_pos p.2.pos n
  let g := ((p.val ^ n : ℕ) : ℚ)⁻¹ • f
  have he : p.val ^ n • g = f := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (by positivity) _
  have eq : f.adic p = g.adic p ≫ (p.val ^ n • 𝟙 _) := by
    simp [← nsmul_adic,he]
  rw [depth_eq,eq,Part.preimage_comp,Part.preimage_image_of_mono,← h_image]
  refine (g.adicDenom_le p).trans ?_
  simpa [g,Real.log_pow] using f.denom_inv_smul_le _ pp

end

namespace GradedSeries

variable {I : Type*} {u : I → ℝ} {J : I → Type} {G : Grading u J}
  {X Y : I → Lat P} {F : ∀ i, J i → (X i ⟶ Y i)}

lemma sum_depth (hF : GradedSeries G F) (i : I)
    {a : Sigma J → ℕ} (ha : Poly G.cost (fun t => (a t : ℝ))) :
    ∑' j, h ((X i).unitPart p)
      (((Y i).depth p (a ⟨i,j⟩)).preimage ((F i j).adic p)) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun j => h_depth p (F i j) (a ⟨i,j⟩)))
  rw [ENNReal.tsum_add,ENNReal.add_ne_top]
  refine ⟨hF.sum_denom i, ?_⟩
  refine Grading.Decays.tsum_ne_top (G := G)
    (f := fun t => ENNReal.ofReal ((F t.1 t.2).rank * (a t * Real.log p.val))) ?_ i
    (fun _ => ENNReal.ofReal_ne_top)
  simp only [ENNReal.ofReal_mul (Hom.rank_nonneg _)]
  exact hF.decay.mul_poly (by simpa using ha.mul (Poly.const _ (Real.log p.val)))

lemma loc_adic (h : GradedSeries G F) (i : I) (x : (X i).adic p U)
    {a : Sigma J → ℕ} (ha : Poly G.cost (fun t => (a t : ℝ))) :
    Loc (fun g => ∀ᶠ j in cofinite, (Y i).depth p (a ⟨i,j⟩)
      ((F i j).adic p (((X i).adic p).res g x))) := by
  have := G.countable i
  refine ((X i).loc_unit p x).bind ?_
  rintro V g ⟨n,hn⟩
  refine (cost_support_loc _ _ (h.sum_depth p i (a := fun t => a t + n)
    (by simpa using ha.add (Poly.const _ n))) hn).mono ?_
  rintro W b ⟨s,hs⟩
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with j hj
  have := (Y i).pow_iso p n
  rw [← Part.preimage_image_of_mono (depth p _ _) (p.val ^ n • 𝟙 _),← depth_add]
  simpa using hs j hj

end GradedSeries

namespace Rapid

variable {I : Type*} {u : I → ℝ} {X Y : I → Lat P}
  {F : ∀ i, ℕ → (X i ⟶ Y i)} {f : ∀ i, X i ⟶ Y i}

lemma loc_adic (h : Rapid u F) (lim : ∀ i, Converges (F i) (f i))
    (i : I) (x : (X i).adic p U) :
    Loc (fun g => ∀ᶠ n : ℕ in atTop, (Y i).depth p n
      ((F i n).adic p (((X i).adic p).res g x) - (f i).adic p (((X i).adic p).res g x))) := by
  simpa [Nat.cofinite_eq_atTop] using (h.series_error lim).loc_adic p i x
    (a := fun t => t.2) (Grading.nat u).cost_deg

end Rapid
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
