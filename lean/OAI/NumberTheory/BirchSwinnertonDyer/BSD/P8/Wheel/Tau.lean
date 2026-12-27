module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tuple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Boundary

/-!
# The trace fiber classes and local image criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

open CRep

namespace Step

variable {W} {V : Wheel E m} (L : Step W V)

/-- Class of the trace fiber. -/
def tau : V.X.pts ℚ →+ L.A.galPts.H1 :=
  L.tr_exact.boundary

lemma tau_eq_zero (y) :
    L.tau y = 0 ↔ ∃ x, L.tr.onPts ℚ x = y :=
  L.tr_exact.exact_boundary_left _

lemma exact_tau_i : Function.Exact L.tau L.i.onGalPts.H1 :=
  L.tr_exact.exact_boundary_right

lemma tau_eq_mk_iff (y) (c : L.A.galPts.Z1) :
    L.tau y = H1.mk c ↔
      ∃ x : W.X.pts Ω, L.tr.onPts Ω x = V.X.extend ℚ Ω y ∧
        ∀ σ : GalAbs ℚ, L.i.onPts Ω (c σ) = σ • x - x :=
  L.tr_exact.boundary_eq_mk_iff _ _

lemma tau_pow (y) (a : ℕ) :
    L.tau ((V.s ^ a).onPts ℚ y) = (L.sa ^ a).onGalPts.H1 (L.tau y) :=
  L.tr_exact.boundary_map L.tr_exact _ _ _ (L.pow_i a).symm (L.pow_tr a).symm _

lemma tau_nsmul (y) : (n / m) • L.tau y = 0 := by
  rw [← map_nsmul, tau_eq_zero]
  exact ⟨L.Δ.onPts ℚ y, congrArg (fun f => f.onPts ℚ y) L.Δ_tr⟩

/-- Everywhere locally in the trace image. -/
def IsLocal (y : V.X.pts ℚ) : Prop :=
  ∀ v : Place ℚ, ∃ x, L.tr.onPts v.Completion x = V.X.extend ℚ v.Completion y

lemma tau_mem_sha (y) : L.tau y ∈ L.A.sha ↔ L.IsLocal y :=
  L.tr_exact.boundary_mem_sha _

lemma local_of_eq_zero {y} (h : L.tau y = 0) : L.IsLocal y := by
  rw [← tau_mem_sha, h]
  exact L.A.sha.zero_mem

lemma local_zero : L.IsLocal 0 := L.local_of_eq_zero (map_zero L.tau)

variable {L} {y z : V.X.pts ℚ}

lemma IsLocal.add (hy : L.IsLocal y) (hz : L.IsLocal z) : L.IsLocal (y + z) := by
  rw [← tau_mem_sha] at *
  rw [map_add]
  exact L.A.sha.add_mem hy hz

lemma IsLocal.sub (hy : L.IsLocal y) (hz : L.IsLocal z) : L.IsLocal (y - z) := by
  rw [← tau_mem_sha] at *
  rw [map_sub]
  exact L.A.sha.sub_mem hy hz

lemma IsLocal.nsmul (hy : L.IsLocal y) (k : ℕ) : L.IsLocal (k • y) := by
  rw [← tau_mem_sha] at *
  rw [map_nsmul]
  exact L.A.sha.nsmul_mem hy _

lemma IsLocal.pow (hy : L.IsLocal y) (k : ℕ) : L.IsLocal ((V.s ^ k).onPts ℚ y) := by
  rw [← tau_mem_sha] at *
  rw [tau_pow]
  exact (L.sa ^ k).maps_sha hy

variable (L)

def shaTau (y) (hy : L.IsLocal y) : L.A.Sha :=
  ⟨L.tau y, (L.tau_mem_sha y).mpr hy⟩

lemma val_shaTau (hy : L.IsLocal y) : (L.shaTau y hy).val = L.tau y := rfl

lemma shaTau_add (hy : L.IsLocal y) (hz : L.IsLocal z) :
    L.shaTau (y + z) (hy.add hz) = L.shaTau y hy + L.shaTau z hz :=
  Subtype.ext (map_add L.tau y z)

lemma shaTau_nsmul (hy : L.IsLocal y) (k : ℕ) :
    L.shaTau (k • y) (hy.nsmul k) = k • L.shaTau y hy :=
  Subtype.ext (map_nsmul L.tau _ _)

lemma pow_shaTau (hy : L.IsLocal y) (a : ℕ) :
    (L.sa ^ a).onSha (L.shaTau y hy) =
      L.shaTau ((V.s ^ a).onPts ℚ y) (hy.pow a) :=
  Subtype.ext (L.tau_pow y a).symm

lemma fixed_shaTau (hy : L.IsLocal y) :
    (L.sa ^ m).onSha (L.shaTau y hy) = L.shaTau y hy :=
  Subtype.ext ((L.tau_pow y m).symm.trans (by rw [V.s_pow]; rfl))

lemma nsmul_shaTau (hy : L.IsLocal y) :
    (n / m) • L.shaTau y hy = 0 :=
  Subtype.ext (L.tau_nsmul y)

lemma i_onSha_eq_zero (x : L.A.Sha) :
    L.i.onSha x = 0 ↔ ∃ y hy, L.shaTau y hy = x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (L.exact_tau_i x.val).mp (congrArg Subtype.val h)
    exact ⟨y, (L.tau_mem_sha _).mp (by rw [hy]; exact x.property), Subtype.ext hy⟩
  · rintro ⟨y, _, rfl⟩
    exact Subtype.ext (L.exact_tau_i.apply_apply_eq_zero y)

end Step

/-! ### Canonical absolute representative, using slot zero as lift -/

section

variable (y : E.pts ℚ)

lemma exists_rep0 :
    ∃ c, W.absolute.tau y = H1.mk c ∧
      ∀ σ : GalAbs ℚ, W.absolute.i.onPts Ω (c σ) =
        W.slot (.id _ _) (W.χm σ) (E.extend ℚ Ω y) -
          W.slot (.id _ _) 0 (E.extend ℚ Ω y) := by
  obtain ⟨c, hc, hc'⟩ := W.absolute.tr_exact.exists_boundary_cocycle y
    (y := W.slot (.id _ _) 0 (E.extend ℚ Ω y)) (W.aug_slot (.id _ _) 0 _)
  refine ⟨c, hc, fun σ => ?_⟩
  have e := hc' σ
  change W.absolute.i.onPts Ω (c σ) = σ • _ - _ at e
  rw [e, smul_slot, zero_add, GS.smul_extend]

def rep0 : W.absolute.A.galPts.Z1 := (W.exists_rep0 y).choose

lemma mk_rep0 : H1.mk (W.rep0 y) = W.absolute.tau y :=
  (W.exists_rep0 y).choose_spec.1.symm

lemma i_rep0 (σ) :
    W.absolute.i.onPts Ω (W.rep0 y σ) =
      W.slot (.id _ _) (W.χm σ) (E.extend ℚ Ω y) -
        W.slot (.id _ _) 0 (E.extend ℚ Ω y) :=
  (W.exists_rep0 y).choose_spec.2 σ

lemma d_sum_rep0 (σ) :
    W.absolute.A.galPtsEquiv (W.rep0 y σ) =
      ∑ j ∈ Finset.range (W.χm σ).val,
        W.absolute.d.onPts Ω (W.slot (.id _ _) j (E.extend ℚ Ω y)) := by
  apply W.absolute.i_injective
  change W.absolute.i.onPts Ω (W.rep0 y σ) = _
  rw [i_rep0, map_sum]
  simp_rw [Step.i_d_onPts, pow_one, s_slot, ← Nat.cast_succ]
  rw [Finset.sum_range_sub (fun j => W.slot (.id _ _) (j : ℕ) (E.extend ℚ Ω y))]
  rw [Nat.cast_zero, ZMod.natCast_zmod_val]

end

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
