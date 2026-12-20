module

public import OAI.NumberTheory.BSD.C08.Scale.Gamma
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Core.GermAPI
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C08.Diag.Bound
import OAI.NumberTheory.BSD.C08.Core.Measure
import OAI.NumberTheory.BSD.C08.Scale.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Algebraic laws and masked leakage of sections

Fill for GammaLaws.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD
namespace GammaProof

open HeckeWeil.AR ShaFiniteness Stage Obj

/-! ## Transport

Section transfer under maps (preimage formula when each test cut is
a preimage). Allow a map between any two tape-coefficient fibers;
no degree integrality is needed for this step, only the test hypothesis.
-/

variable {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
  [GammaTheory]
  {T : Kernel A G} (hT : T.Good R)
  {B C : A.Bundle} {X : B.Cut}

include hT

-- Absorb tape normalization into the accuracy.
lemma pass_to (w : ℝ) (hX : R.Core B X)
    {c : ℝ} (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ z (P : Profile G), P.Thin z r →
      gap (T.Γ R w B X) ((T.K w P).cross (R.tr B X z)) ≤ c * P.mass * ε := by
  obtain ⟨r, hr, h⟩ := hT.passes_Γ w hX (c * ε / T.rho)
    (div_pos (mul_pos hc hε) hT.rho_pos)
  refine ⟨r, hr, fun z P hP => (h z P hP).trans_eq ?_⟩
  rw [mul_comm T.rho, mul_assoc, mul_div_cancel₀ _ hT.rho_pos.ne']
  ring

section

variable {S : Kernel A G} (hS : S.Good R) {w v : ℝ}

include hS

section

variable {Y : C.Cut} {d : ℝ}
  (f : (T.tape w ⊗ᵦ B).fiber ⟶ₒ (S.tape v ⊗ᵦ C).fiber)

lemma map_Γ_le (hX : R.Core B X) (hd : 0 < d)
    (hf : ∀ z (P : Profile G), P.Thin z d →
      (T.K w P).cross (R.tr B X z) ≤ f.comap ((S.K v P).cross (R.tr C Y z))) :
    f.map (T.Γ R w B X) ≤ S.Γ R v C Y := by
  apply Kernel.Passes.le_Γ
  intro ε hε
  obtain ⟨r, hr, h⟩ := pass_to hT w hX hS.rho_pos ε hε
  refine ⟨min d r, lt_min hd hr, fun z P hP => ?_⟩
  rw [Hom.gap_map]
  exact (gap_anti_right _ (hf z P (hP.mono (min_le_left ..)))).trans
    (h z P (hP.mono (min_le_right ..)))

lemma eq_comap (hX : R.Core B X) (hY : R.Core C Y) (hd : 0 < d)
    (hf : ∀ z (P : Profile G), P.Thin z d →
      (T.K w P).cross (R.tr B X z) = f.comap ((S.K v P).cross (R.tr C Y z))) :
    T.Γ R w B X = f.comap (S.Γ R v C Y) := by
  apply le_antisymm
  · exact Hom.map_le.mp (map_Γ_le hT hS f hX hd (fun z P hP => (hf z P hP).le))
  apply Kernel.Passes.le_Γ
  intro ε hε
  obtain ⟨r, hr, h⟩ := pass_to hS v hY hT.rho_pos ε hε
  refine ⟨min d r, lt_min hd hr, fun z P hP => ?_⟩
  rw [hf z P (hP.mono (min_le_left ..))]
  exact (Hom.gap_comap_le_comap ..).trans (h z P (hP.mono (min_le_right ..)))

end

lemma map_Γ_le_tape (f : (T.tape w).fiber ⟶ₒ (S.tape v).fiber)
    (hf : ∃ r > 0, ∀ (P : Profile G) (z : Z G), P.Thin z r →
      f.map (T.K w P) ≤ S.K v P)
    (hX : R.Core B X) :
    (f ⊗ₕ B.fiber.id).map (T.Γ R w B X) ≤ S.Γ R v B X := by
  obtain ⟨r, hr, h⟩ := hf
  refine map_Γ_le hT hS _ hX hr (fun z P hP => ?_)
  rw [Hom.comap_cross, Hom.id_comap]
  exact Cut.cross_mono (Hom.map_le.mp (h P z hP)) le_rfl

lemma Γ_eq_comap_tape (f : (T.tape w).fiber ⟶ₒ (S.tape v).fiber)
    (hf : ∃ r > 0, ∀ (P : Profile G) (z : Z G), P.Thin z r →
      T.K w P = f.comap (S.K v P))
    (hX : R.Core B X) :
    T.Γ R w B X = (f ⊗ₕ B.fiber.id).comap (S.Γ R v B X) := by
  obtain ⟨r, hr, h⟩ := hf
  refine eq_comap hT hS _ hX hX hr (fun z P hP => ?_)
  rw [Hom.comap_cross, Hom.id_comap, h P z hP]

end

variable [CoreAPI] (w : ℝ)

lemma Γ_comap (f : B ⟶ᵦ C) (hB : B.Neutral) {Y : C.Cut} (hY : R.Core C Y) :
    T.Γ R w B (f.fiber.comap Y) =
      ((T.tape w).fiber.id ⊗ₕ f.fiber).comap (T.Γ R w C Y) := by
  have := hT.eqDist
  refine eq_comap hT hT _ (hY.comap f hB) hY zero_lt_one (fun z P _ => ?_)
  rw [Hom.comap_cross, Hom.id_comap, hY.tr_comap f hB]

/-! ## Finite intersections; clear coefficients -/

lemma Γ_mono {Y : B.Cut} (hX : R.Core B X) (hY : R.Core B Y) (hXY : X ≤ Y) :
    T.Γ R w B X ≤ T.Γ R w B Y := by
  have := hT.eqDist
  apply Kernel.Passes.le_Γ
  intro ε hε
  obtain ⟨r, hr, h⟩ := hT.passes_Γ w hX ε hε
  refine ⟨r, hr, fun z P hP => le_trans ?_ (h z P hP)⟩
  exact gap_anti_right _ (Cut.cross_mono le_rfl ((hX.tr_le_tr hY z).mpr hXY))

lemma Γ_inf {Y : B.Cut} (hX : R.Core B X) (hY : R.Core B Y) :
    T.Γ R w B (X ⊓ Y) = T.Γ R w B X ⊓ T.Γ R w B Y := by
  have := hT.eqDist
  apply le_antisymm
  · exact le_inf (Γ_mono hT w (hX.inf hY) hX inf_le_left)
      (Γ_mono hT w (hX.inf hY) hY inf_le_right)
  apply Kernel.Passes.le_Γ
  intro ε hε
  obtain ⟨r, hr, hx⟩ := hT.passes_Γ w hX (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hy⟩ := hT.passes_Γ w hY (ε / 2) (half_pos hε)
  refine ⟨min r s, lt_min hr hs, fun z P hP => ?_⟩
  rw [hX.tr_inf hY, Cut.cross_inf]
  refine (gap_inf_le ..).trans ((add_le_add (hx z P (hP.mono (min_le_left ..)))
    (hy z P (hP.mono (min_le_right ..)))).trans_eq ?_)
  rw [← mul_add, add_halves]

lemma Γ_clear (hX : B.Clear X) :
    T.Γ R w B X = ⊤ ⊗ₛ X := by
  have := hT.eqDist
  symm
  apply eq_of_len
  · apply Kernel.Passes.le_Γ
    intro ε hε
    refine ⟨1, zero_lt_one, fun z P _ => ?_⟩
    rw [R.tr_clear hX, gap_of_le (Cut.tens_le_cross_right ..)]
    exact mul_nonneg (mul_nonneg hT.rho_pos.le P.mass_nonneg) hε.le
  rw [Cut.len_top_tens, hT.len_Γ w (R.core_clear hX),
    show (T.tape w).fiber.vol = _ from hT.rank w, mul_assoc]
  refine mul_le_mul_of_nonneg_left (B.D.callOn_le (fun U _ hU => ?_)) hT.rho_pos.le
  rw [AC.Bundle.d_D]
  cash only [hX.neutral.price_nonpos U, len_mono hU, len_nonneg U]

/-! ## Cylinder

Cylinder of section passes directly. For equality use the section length
formula and tilted convolution (to know capacity scales on cylinders,
even for non-code cuts).
-/

lemma Γ_cyl (hX : R.Core B X) (hC : C.Neutral) :
    T.Γ R w (B ⊗ᵦ C) (X ⊗ₛ ⊤) =
      (Obj.assoc (T.tape w).fiber B.fiber C.fiber).hom.map (T.Γ R w B X ⊗ₛ ⊤) := by
  have := hT.eqDist
  have htop := R.core_top hC
  symm
  apply eq_of_len_eq
  · apply Kernel.Passes.le_Γ
    intro ε hε
    let δ := ε / (C.rank + 1)
    have hδ : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos C.rank_nonneg zero_lt_one)
    have hδ' : δ * C.rank ≤ ε := by unfold δ; cash only [hε, C.rank_nonneg]
    obtain ⟨r, hr, h⟩ := hT.passes_Γ w hX δ hδ
    refine ⟨r, hr, fun z P hP => ?_⟩
    rw [hX.tr_tens htop, R.tr_top hC, ← Cut.cross_bot (R.tr B X z),
      ← map_assoc_cross, Iso.hom_gap_map, Cut.cross_bot, Cut.gap_tens_left]
    apply le_trans (mul_le_mul_of_nonneg_right (h z P hP) (len_nonneg _))
    rw [mul_assoc (T.rho * P.mass)]
    exact mul_le_mul_of_nonneg_left hδ' (mul_nonneg hT.rho_pos.le P.mass_nonneg)
  rw [Iso.hom_len_map, Cut.len_tens_top, hT.len_Γ w hX,
    hT.len_Γ w (hX.tens htop), AC.Bundle.callOn_tens_top _ hC,
    mul_comm C.rank, ← mul_assoc]
  rfl

/-! ## Masked leakage

Compare high test with low test at the germ of phase 1; the low one uses
an intersection for the tape condition. After short specialization, the
low tape and coefficient cuts almost land respectively in their high
counterparts. Hence leakage at high test bounded by leakage at low test.
Lemma bound_gap_cross here also uses fixed visibility, for exactness on
high data.

In the resulting (generic) rank ultralimit, use the unmasked leakage
estimate on representatives. Uniform in kernels and in preceding profile;
actually the very same leakage bound works for the masked version.
-/

open Filter Topology

omit hT
variable [KernelCrossAPI] [GermAPI] [AC.BarePlace.EvalGap] [R.Rich]

lemma leak_mask (hX : R.Core B X) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ {S : Kernel A G} (_ : S.Good R) (v : ℝ) {P Q : Profile G} (_ : P ≤ Q)
      {z : Z G}, (Q - P).Thin z r →
      gap (S.Γ R v B X ⊓ S.K v P ⊗ₛ ⊤) ((S.K v Q).cross (R.tr B X z)) ≤
        S.rho * (Q.mass - P.mass) * ε := by
  obtain ⟨r, hr, h⟩ := hX.uniform_Γ ε hε
  obtain ⟨g, hg⟩ := R.exists_germ 1
  refine ⟨r, hr, ?_⟩
  intro S hS v P Q hPQ z hthin
  have hvert := (R.core_clear (hS.clear_Γ v hX)).inf
    ((hS.core_K v P).tens (R.core_top hX.neutral))
  trans gap ((S.tape v ⊗ᵦ B).fix (S.Γ R v B X ⊓ S.K v P ⊗ₛ ⊤))
    (((S.tape v).upRect B).cross (S.high v P ⊓ S.low v (Q - P))
      (B.up fun n => R.tr B X (z * Rot.τ n)))
  · apply g.bound_gap_cross hvert.visible (hS.core_K v Q).visible (hX.tr z).visible
    · -- Tape: crossing
      simpa only [add_tsub_cancel_of_le hPQ, Kernel.high] using
        hS.red_gap_tendsto g hg v P (Q - P)
    · -- Coefficient: core alignment
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      obtain ⟨d, hd, hd'⟩ := Rot.matches_iff.mp hX.family.aligns (δ / 2) (half_pos hδ)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ge_mem_nhds (mul_pos hd z.freq_pos))] with b hb hb'
      change 0 < b at hb
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (gap_nonneg ..) hb.le)]
      apply lt_of_le_of_lt _ (half_lt_self hδ)
      rw [div_le_iff₀' hb]
      apply le_trans (gap_le_d1 ..)
      rw [← dist_eq_d1, dist_comm]
      simpa only [hg, inv_one, mul_one] using hd' g z b hb hb'
  · unfold Kernel.high Kernel.low AC.Bundle.fix
    rw [← AC.Bundle.up_inf, ← AC.Bundle.up_cross]
    refine le_of_tendsto ((S.tape v ⊗ᵦ B).up_gap _ _) (Eventually.of_forall fun n => ?_)
    rw [Cut.inf_cross]
    have hu := h S hS v _ _ (hthin.tr (Rot.τ n))
    rw [Profile.mass_tr, Profile.mass_sub_of_le hPQ] at hu
    rw [inf_comm ((S.K v P).cross _)]
    refine (gap_inf_le ..).trans ?_
    rw [gap_of_le (Cut.tens_le_cross_left ..), add_zero]
    exact hu

end GammaProof

open GammaProof

public theorem gammaLaws [GammaTheory] [CoreAPI] [KernelCrossAPI] [GermAPI]
    [AC.BarePlace.EvalGap] : GammaLaws where
  Γ_clear := fun hT w => fun hX => Γ_clear hT w hX
  Γ_mono := fun hT w => fun hX hY h => Γ_mono hT w hX hY h
  Γ_inf := fun hT w => fun hX hY => Γ_inf hT w hX hY
  Γ_comap := fun hT w => fun f hB => fun hY => Γ_comap hT w f hB hY
  Γ_cyl := fun hT w => fun hX hC => Γ_cyl hT w hX hC
  map_Γ_le_tape := fun hT => fun hS => fun f hf => fun hX => map_Γ_le_tape hT hS f hf hX
  Γ_eq_comap_tape := fun hT => fun hS => fun f hf => fun hX => Γ_eq_comap_tape hT hS f hf hX
  leak_mask := fun hX ε hε => leak_mask hX ε hε

end OAI.NumberTheory.BSD
