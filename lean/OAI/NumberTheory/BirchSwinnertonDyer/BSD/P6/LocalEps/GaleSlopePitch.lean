module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Braid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Mates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ZLattice.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.PerfectOn.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exact

/-!
# Anchoring elliptic BK volumes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module _root_.CategoryTheory CategoryTheory Common Common.Hodge P4
open scoped BSD.ModuleTop

variable (p : Nat.Primes)
local notation "K" => base p
local notation "k" => ℚ_[p]
open North

private lemma two
    (V : CRep k (Gp p)) (b : Basis (Fin 2) k (DR K V))
    (h : Weights K V 0 1)
    (h0 : Tangent.mk K V (b 0) = 0)
    (h1 : Tangent.mk K V (b 1) ≠ 0) :
    DR.Adapted («K» := K) (V := V) b (wt 0) := by
  intro a x
  unfold wt
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · rw [bot_unique ((DR.fil_anti K V (show 1-0 ≤ -a by omega)).trans h.2.le),
      Submodule.mem_bot]
    refine ⟨?_, fun h => b.repr.injective ?_⟩
    · rintro rfl; simp
    · rw [map_zero]
      ext i
      exact h i (by omega)
  · have hz := congrArg (Tangent.mk K V) (b.sum_repr x)
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul, h0, smul_zero, zero_add] at hz
    rw [neg_zero, ← Tangent.mk_eq_zero, ← hz, smul_eq_zero, or_iff_left h1]
    refine ⟨fun hy i hi => ?_, fun hy => hy _ (by simp)⟩
    obtain rfl : i = 1 := by omega
    exact hy
  · rw [top_unique (h.1.ge.trans (DR.fil_anti K V (by omega)))]
    exact iff_of_true Submodule.mem_top (fun i haw => by omega)

variable (E : EC ℚ)
local notation "Y" => SampleSeed.ell E
local notation "X" => E.cof.localRep p
local notation "W" => MatRep.V X

lemma ell_weights : Weights K W 0 1 :=
  (GS.lieComparison K _).weights.iso (E.vpCofIsoAt p p).symm

namespace North.Early

abbrev seed : Basis E.cof.ι k (DR K W) := (Y).bp 0 p

def order : Fin 2 ≃ E.cof.ι :=
  (Equiv.swap 1 0).trans (SampleSeed.frames.ellBase E).e

abbrev ellHue : Hue p where
  V := W
  b := (Pi.basisFun k E.cof.ι).reindex (order E).symm
  d := (seed p E).reindex (order E).symm

local notation "R" => ellHue p E
local notation "L" => MatRep.zLattice X

lemma mates : (R).c.Mates L := by
  intro x
  change (∃ y : E.cof.ι → ℤ_[p], (fun i => (y i : k)) = x) ↔ _
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  have a (i : Fin 2) : (R).c.b.equivFun x i = x (order E i) := by
    simp [Hue.c, ellHue]
  simp_rw [a]
  rw [(order E).forall_congr_right (q := fun i => ‖x i‖ ≤ 1)]
  exact ⟨by rintro ⟨y,rfl⟩ i; exact (y i).2, fun h => ⟨fun i => ⟨_,h i⟩,rfl⟩⟩

private lemma adapt : (R).Adapt 0 := by
  let F := SampleSeed.frames.ellBase E
  refine two p _ _ (ell_weights p E) ?_ ?_
  · change Tangent.mk K W ((R).d 0) = 0
    simp only [ellHue, order, Basis.reindex_apply, Equiv.symm_symm,
      Equiv.trans_apply, Equiv.swap_apply_right]
    apply (E.cofLieChart p).injective
    rw [map_zero]
    exact F.project_p_zero p
  · simp only [ellHue, order, Basis.reindex_apply, Equiv.symm_symm,
      Equiv.trans_apply, Equiv.swap_apply_left]
    intro h
    have r :
        E.cofLieChart p (Tangent.mk K W (seed p E (F.e 0))) =
          E.lieExtend k (F.gen ()) := F.project_p p
    rw [h, map_zero] at r
    exact F.gen.ne_zero () (E.lieExtend_injective k (r.symm.trans (map_zero _).symm))

private lemma norm_seed :
    ((X).columns .dr K (seed p E)).det * BDR.t p = 1 := by
  rw [← pow_one (BDR.t p)]
  exact (Y).bp_norm 0 p

private lemma seed_gram :
    (Matrix.of fun i j => (E.cofPairAt p p).dr K (seed p E i) (seed p E j)).det = 1 := by
  apply (algebraMap k (BDR p)).injective
  have h := (X).dr_gram (E.cofPairAt p p)
    (E.luff.castInt k) (E.cofPairAt_apply p p) (seed p E)
  rw [E.luff_cast_det, map_one, mul_one, zpow_one, E.card_cof, ← mul_pow, mul_comm (BDR.t p),
    norm_seed, one_pow] at h
  exact h.trans (map_one _).symm

lemma gram :
    (Matrix.of fun i j => (E.cofPairAt p p).dr K ((R).d i) ((R).d j)).det = 1 := by
  simp only [ellHue, Basis.reindex_apply, Equiv.symm_symm]
  exact (Matrix.det_submatrix_equiv_self (order E)
    (Matrix.of fun i j => (E.cofPairAt p p).dr K (seed p E i) (seed p E j))).trans (seed_gram p E)

private lemma tau_seed {u : (R).Frame} (hu : (R).BK 0 u) :
    (X).zLattice.tau u = 0 :=
  (E.cofPairAt_perfect p p).tau_eq_zero
    (E.cof_isDR p) (E.cof_noCrisFixed p) hu
    ((congrArg Padic.valuation (gram p E)).trans Padic.valuation_one)

private lemma det_w (n : ℕ) :
    (((seed p E).map (DR.twist K W n)).map
      (D.mapIso .dr K (E.cof.shiftIso n p p).symm)).det ((Y).bp n p) = 1 := by
  refine (X).det_twisted ((E.cof.shift n).localRep p) n (E.cof.shiftIso n p p).symm
    (fun _ => rfl) _ _ 1 (by simpa only [pow_one] using norm_seed p E) ?_
  rw [E.card_cof]
  exact (Y).bp_norm n p

lemma move (n : ℕ) (hn : 0 < n) {v}
    (hv : ((R).atT n).BK n v) :
    (E.cof.shift n).feeP p ((Y).bp n p) = ((L).tateTwist n).tau v := by
  rw [← CRep.ZLattice.tau_reindex _ _ (order E)]
  refine CRep.ZLattice.tau_exp ((L).tateTwist n) ((E.cof.shift n).localRep p).zLattice
    (E.cof.shiftIso n p p).symm (E.cof.shiftIntIso n p p).symm (fun _ => rfl)
    ?_ _ (det_w p E n)
  intro i
  have h := hv.pos ((order E).symm i) (by unfold wt; omega)
  rw [Basis.reindex_apply]
  -- de Rham basis
  refine Eq.trans ?_ h
  congr 2
  simp [Hue.atT, ellHue]
  rfl

lemma factors (z : ℤ) (hz : z ≠ -1) (hz' : -z ≠ -1)
    (U : CRep k (Gp p)) [Module.Finite k U] [IsModuleTopology k U]
    (i : U ≅ (W).tateTwist p z) :
    Regular U 1 ∧
      ((euler U).eval 1 = (E.pFactor p z : k) ∧
        (euler (U.tateDual p)).eval 1 = (E.pFactor p (-z) : k)) ∧
      delta U 1 = padicValRat p (E.pFactor p z) - padicValRat p (E.pFactor p (-z)) := by
  have a : (euler U).eval 1 = (E.pFactor p z : k) := by
    rw [eval_euler, one_smul]
    exact (Y).det_diagonal p _ z i
  have b : (euler (U.tateDual p)).eval 1 = (E.pFactor p (-z) : k) := by
    rw [eval_euler, one_smul]
    exact (Y).det_diagonal p _ (-z) (E.dualTwist p p z i)
  rw [Regular, delta, inv_one, a, b, Padic.valuation_ratCast, Padic.valuation_ratCast]
  have nz (z : ℤ) (h : z ≠ -1) : (E.pFactor p z : k) ≠ 0 :=
    Rat.cast_ne_zero.mpr ((Y).compatible.pFactor_ne_zero p h)
  exact ⟨⟨nz z hz, nz (-z) hz'⟩, ⟨rfl,rfl⟩, rfl⟩

lemma nice : (R).Nice where
  int := (mates p E).integral
  dr := E.cof_isDR p
  ad := adapt p E
  reg n hn := (factors p E n (by omega) (by omega) _ (Iso.refl _)).1

lemma framed : Nonempty (R).Frames := by
  have h := nice p E
  have make n (hn : Reg n) : ∃ x, ((R).atT n).BK n x :=
    (h.ad_atT n).exists_isBK (h.dr_atT n)
      (h.reg n hn).noCrisFixed (h.reg n hn).dual_noCrisFixed
  choose x hx using make
  exact ⟨x,hx⟩

end North.Early
open North.Early

lemma ell_positive (n : ℕ) (hn : 1 ≤ n) :
    Positive ((W).tateTwist p n) := by
  refine ⟨(E.cof_isDR p).twist n, ?_⟩
  have h := (ell_weights p E).twist n
  exact bot_unique ((DR.fil_anti _ _ (by omega)).trans h.2.le)

/-- Alternate short anchor, via self-duality at the seed rather than Λ. -/
theorem fee_of_slope (n : ℕ) (hn : 2 ≤ n) (S : Slope p) :
    ((E.cof.shift n).feeP p ((Y).bp n p) : ℝ) =
      ((padicValRat p (E.pFactor p n) - padicValRat p (E.pFactor p (-(n : ℤ))) : ℤ) : ℝ) -
        n * S.s ((W).tateTwist p n) -
        (Padic.valuation (((n - 1).factorial : k) * (n.factorial : k)) : ℝ) := by
  obtain ⟨hr,-,e⟩ := factors p E 0 (by decide) (by decide) W ((W).tateTwistZeroIso p).symm
  rw [neg_zero, sub_self] at e
  obtain ⟨hrn,-,en⟩ := factors p E n (by omega) (by omega) _ (Iso.refl _)
  have toll := toll_zero_one p n (wt 0) (.inl ⟨rfl,rfl⟩)
  obtain ⟨u, hu⟩ := (nice p E).ad.exists_isBK (E.cof_isDR p) hr.noCrisFixed hr.dual_noCrisFixed
  obtain ⟨x⟩ := framed p E
  have hv := x.bk n (.inl (by omega))
  rw [move p E n (by omega) hv, ← toll, ← en]
  have w : wt ↑n = fun i => wt 0 i + ↑n := by ext; simp [wt]
  rw [Hue.BK, w] at hv
  have h := S.tone W n (X).zLattice _ (wt 0) u _ (E.cof_isDR p) hu hv
    (fun _ => by unfold wt; omega) (by omega) hr hrn
  rw [tau_seed p E hu, e, sub_self, sub_sub, zero_sub] at h
  rw [sub_sub, ← neg_add_eq_sub]
  exact sub_eq_iff_eq_add.mp h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
