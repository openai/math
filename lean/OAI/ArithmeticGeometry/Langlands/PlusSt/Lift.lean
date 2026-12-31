module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Construct
public import OAI.ArithmeticGeometry.Langlands.PlusSt.Jet
import OAI.NumberTheory.Langlands.LocalWD.Matrix
import OAI.ArithmeticGeometry.Langlands.PeriodInertia
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Constructing a positive lifting frame

Variant of raw and split constructions with rational coefficients.
The F and N matrices here are over unramified constants.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands WeightMonodromy

open FF Filter Topology Lift Polynomial LocalWD
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {ι : Type}

local notation "k" => ℚ_[p]

section

variable {A : Type} [CommRing A] [Algebra ℚ_[p] A]

private abbrev ins : A →ₐ[k] k ⊗[k] A := Algebra.TensorProduct.includeRight

private theorem bij_ins : Function.Bijective (ins (p := p) (A := A)) :=
  (Algebra.TensorProduct.lid k A).symm.bijective

private theorem ins_matrix (U : Matrix ι ι (k ⊗[k] A)) : ∃ u : Matrix ι ι A, u.map ins = U := by
  choose f hf using (bij_ins (A := A) (p := p)).2
  exact ⟨U.map f, Matrix.ext fun _ _ => hf _⟩

end

variable [PeriodRings] [PeriodRingFacts] [Theory] [Theta] [PeriodRealization]

variable (p) in
private abbrev hat : Poly p →ₐ[k] St p k := (inclL p k).comp ins

private theorem hat_C (x : Plus p) :
    hat p (C x) = ins (algebraMap _ (BSt p) (BCris.ofPlus p x)) := congrArg ins (incl_C _)

private theorem hat_t (w : ℕ) :
    hat p (C (t p (Cp p) .allPlus ^ w)) = ts p k ^ w := by
  rw [map_pow, map_pow, hat_C, BCris.ofPlus_t]
  rfl

section

variable (P : Matrix ι ι (Poly p))

private theorem hat_neg :
    (-P).map (hat p) = -(P.map (hat p)) := Matrix.ext fun _ _ => map_neg (hat p) _

private theorem hat_smul (r : k) :
    (r • P).map (hat p) = r • P.map (hat p) := Matrix.ext fun _ _ => map_smul (hat p) r _

private theorem hat_diff :
    (P.map derivative).map (hat p) = -((P.map (hat p)).map (N p k)) :=
  mincl_diff (P.map ins)

private theorem hat_phi :
    (P.map (Frame.phi p)).map (hat p) = (P.map (hat p)).map (φ p k 1) := by
  rw [← phi_frame]
  exact mincl_phi (P.map ins)

private theorem hat_gal (g : Gp p) :
    (P.map (Frame.galois p g)).map (hat p) = (P.map (hat p)).map (gal p k g) := by
  rw [← galois_frame]
  exact mincl_gal (P.map ins) _

end

variable [TLaws]

private theorem hat_ext {P Q : Matrix ι ι (Poly p)}
    (h : P.map (hat p) = Q.map (hat p)) : P = Q :=
  Matrix.map_injective (f := ⇑(hat p)) ((inclL_injective p k).comp bij_ins.1) h

variable [Divisors]

private theorem smooth_scalar (x : St p k) (hx : ∀ᶠ g in 𝓝 1, gal p k g x = x) :
    ∃ a, Frame.FiniteFrob p a ∧ hat p (C a) = x := by
  obtain ⟨x, rfl⟩ := bij_ins.2 x
  have hs : ∀ᶠ g : Gp p in 𝓝 1, g • x = x := hx.mono fun g hg => bij_ins.1 hg
  obtain ⟨a, rfl⟩ := BSt.smooth x hs
  let g := AbsGal.aFrob k
  have hg : periodUnram.IsFrob g := periodUnram.isFrob_aFrob p
  obtain ⟨b, hb⟩ := lifts_cris (BCris.unram p a) (fun i => by
    rw [BCris.phi_zpow_unram hg, BCris.smul_unram, BCris.map_unram]
    exact BdR.bar_mem_fil _)
  have hc : MapClusterPt 1 atTop (fun i : ℕ => g ^ i) :=
    mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.mpr (one_mem _)
  obtain ⟨n, hn, hn'⟩ := ((hc.frequently hs).and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨b, ⟨n, hn', BCris.ofPlus_injective p ?_⟩, by rw [hat_C, hb, BSt.cris_unram]⟩
  rw [← zpow_natCast, ← phi_zpow_ofPlus, hb, BCris.phi_zpow_unram hg, zpow_natCast]
  apply BCris.injective
  rw [IsScalarTower.algebraMap_apply _ (BSt p),
    IsScalarTower.algebraMap_apply (BCris p) (BSt p) (BdR p),
    ← BSt.smul_cris, BSt.cris_unram, hn]

variable [Fintype ι] {ρ : Gp p → Matrix ι ι ℚ_[p]}
variable {Y Z : Matrix ι ι (St p ℚ_[p])}

private theorem smooth_transition (h : Smooth (𝓝 1) id ρ Y) (hz : Cosmooth (𝓝 1) id ρ Z) :
    ∃ F : Matrix ι ι (Plus p), (∀ i j, Frame.FiniteFrob p (F i j)) ∧
      (F.map C).map (hat p) = Z * Y := by
  have e : ∀ᶠ g in 𝓝 1, (Z * Y).map (gal p k g) = Z * Y := by
    filter_upwards [h, hz] with g h hg
    simp only [id_eq] at h hg
    rw [Matrix.map_mul, hg, Matrix.mul_assoc, h]
  choose F hf hf' using (fun i j =>
    smooth_scalar ((Z * Y) i j) (e.mono fun _ he => Matrix.ext_iff.mpr he i j))
  exact ⟨Matrix.of F, hf, Matrix.ext hf'⟩

variable [DecidableEq ι]
variable {P Q : Matrix ι ι (Poly p)} {w : ℕ}

private theorem extend (h : Smooth (𝓝 1) id ρ Y) (hyz : Y * Z = 1)
    (hp : P.map (hat p) = Z) (hq : Q.map (hat p) = ts p k ^ w • Y)
    (s : Frame.Split w P Q) : Nonempty (Lift.Frame ρ w) := by
  have hz := h.inv hyz
  obtain ⟨F, hf, ef⟩ := smooth_transition
    (h.map (φ p k 1).toLinearMap (fun g => gal_phi g _)) hz
  change _ = Z * (Y.map (φ p k 1)) at ef
  obtain ⟨R, hr, er⟩ := smooth_transition (h.map _ gal_N) hz
  have en : Y.map (N p k) = Y * (R.map C).map (hat p) := by
    rw [er, ← mul_assoc, hyz, one_mul]
  have eφ : Y.map (φ p k 1) = Y * (F.map C).map (hat p) := by
    rw [ef, ← mul_assoc, hyz, one_mul]
  refine ⟨⟨P, Q, F, R, hf, hr, hat_ext ?_, hat_ext ?_, hat_ext ?_,
    hat_ext ?_, hat_ext ?_, hz.mono (fun g hg => hat_ext ?_), s⟩⟩
  · rw [Matrix.map_mul, hp, hq, Matrix.smul_mul, hyz, map_scale, map_one_mat, hat_t]
  · rw [Matrix.map_mul, hat_diff, hp, N_inv hyz en, neg_neg]
  · rw [hat_diff, hat_neg, Matrix.map_mul, hq, N_scale, en, Matrix.smul_mul]
  · rw [Matrix.map_mul, hat_phi, hp, phi_inv hyz eφ]
  · rw [hat_phi, hat_smul, Matrix.map_mul, hq, phi_scale, eφ, Matrix.smul_mul]
  · rw [hat_gal, Matrix.map_mul, map_alg, hp]
    exact hg

omit [Theory] [Theta] [PeriodRealization] [TLaws] [Divisors] [PeriodRingFacts] in
private theorem drop_dvd {x : BdRPlus p} {n : ℕ} (h : tDRPlusL p k ^ n ∣ ins x) :
    BdRPlus.t p ^ n ∣ x := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y, rfl⟩ := bij_ins.2 y
  refine ⟨y, (bij_ins (p := p)).1 ?_⟩
  rw [hy, map_mul, map_pow]
  rfl

public theorem frame_of_lifts (h : Smooth (𝓝 1) id ρ Y) (hyz : Y * Z = 1)
    {U V : Matrix ι ι (ℚ_[p] ⊗[ℚ_[p]] Poly p)}
    (hu : U.map (inclL p ℚ_[p]) = ts p ℚ_[p] ^ w • Y)
    (hv : V.map (inclL p ℚ_[p]) = Z)
    {D A : Matrix ι ι (ℚ_[p] ⊗[ℚ_[p]] QpBar p)} {j : ι → ℕ}
    (hs : D * A = 1) (hj : ∀ a, j a ≤ w)
    (hc : ∀ a b, (Y.map (st p ℚ_[p]) * D.map (bar p ℚ_[p])) a b ∈ fil p ℚ_[p] (-j b))
    (hr : ∀ a b, (A.map (bar p ℚ_[p]) * Z.map (st p ℚ_[p])) a b ∈ fil p ℚ_[p] (j a)) :
    Nonempty (Lift.Frame ρ w) := by
  obtain ⟨Q, rfl⟩ := ins_matrix U
  obtain ⟨P, rfl⟩ := ins_matrix V
  obtain ⟨D, rfl⟩ := ins_matrix D
  obtain ⟨A, rfl⟩ := ins_matrix A
  refine extend (P := P) (Q := Q) h hyz hv hu (Jet.split (M := A) (N := D) hj ?_ ?_ ?_).some
  · exact Matrix.map_injective bij_ins.1 (by dsimp only; rw [Matrix.map_mul, hs, map_one_mat])
  · intro a b
    apply drop_dvd
    rw [← Matrix.map_apply (f := ins), Matrix.map_mul]
    exact row_dvd_bias (V := P.map ins) (Q := A.map ins) (Z := Z) (w := 0)
      (by rw [hv, pow_zero, one_smul]) (by simpa using hr a b)
  · intro a b
    apply drop_dvd
    rw [← Matrix.map_apply (f := ins), Matrix.map_mul]
    exact col_dvd_bias (P := D.map ins) hu (by
      rw [Nat.cast_sub (hj b), sub_right_comm, sub_self, zero_sub]; exact hc a b)

end OAI.ArithmeticGeometry.Langlands.PlusSt
