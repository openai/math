module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-!
# Density of the cyclotomic separable closure

Let L be an algebraically closed subfield of the tilt containing ε.
Apply θ to W(O_L), whose image is p-saturated (using the cyclotomic
generator of ker θ). After inverting p and completing, we get a
subfield of Cp with the same precision-one valuation ring as L.
Thus it too is algebraically closed; hence it is all of Cp. Therefore
L is dense.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Cyc
open Common.Hodge

variable {p : Nat.Primes}

namespace Dense

open WittVector AInf

section Witt

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

variable (i : LocalInt L →+* TiltInt p) (hi : ∀ x, ‖(i x).val‖ = ‖x.val‖)
  (he : epsilon p ∈ i.range)

private def w : WittVector p (LocalInt L) →+* AInf p :=
  toWitt.symm.toRingHom.comp (WittVector.map i)

private def j : WittVector p (LocalInt L) →+* CpInt p :=
  θ.comp (w i)

private lemma w_teich (a : LocalInt L) : w i (teichmuller p a) = teich (i a) := by
  apply toWitt.injective
  change toWitt (toWitt.symm (WittVector.map i _)) = _
  rw [RingEquiv.apply_symm_apply, map_teichmuller, toWitt_teich]

private lemma j_teich (a : LocalInt L) :
    j i (teichmuller p a) = TiltInt.sharp (i a) := by rw [j, RingHom.comp_apply, w_teich, θ_teich]

private lemma red_w (a : WittVector p (LocalInt L)) :
    red (w i a) = i (constantCoeff a) := by
  rw [← constantCoeff_toWitt]
  change constantCoeff (toWitt (toWitt.symm (WittVector.map i _))) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

private def q (p : Nat.Primes) := trunc (K := Cp p) p 1

private def s := (sliceCut 0 (le_refl 1)).comp i

private lemma red_j (a : WittVector p (LocalInt L)) :
    q p (j i a) = s i (constantCoeff a) := by
  change trunc p 1 (θ (w i a)) = trunc p 1 (TiltInt.sharp (i (constantCoeff a)))
  rw [← red_w, trunc_eq]
  simpa using (valp_le_iff_dvd p _ _).mpr (θ_mod (w i a))

include hi in
private lemma val_i (a : LocalInt L) : Tilt.v (i a).val = valp p a.val := by
  change negLogNorm .. = negLogNorm ..
  unfold negLogNorm
  rw [hi]

variable [CharP (LocalInt L) p] [PerfectRing (LocalInt L) p]

include he in
private lemma xi_mem : xi p 0 ∈ (w i).range := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨a, rfl⟩ := (frobeniusEquiv _ p).surjective a
  change i (a ^ _) = _ at ha
  rw [map_pow, ← TiltInt.phi_apply] at ha
  rw [xi, u, ← ha, ← phi_teich, ← RingAut.mul_apply, ← zpow_add_one,
    sub_add_cancel, zpow_zero, RingAut.one_apply, ← w_teich]
  exact Subring.sum_mem _ (fun _ _ => (w i).range.pow_mem ⟨_, rfl⟩ _)

include hi he

private lemma saturated (a : WittVector p (LocalInt L))
    (ha : 1 ≤ Cp.v (j i a).val) : ∃ b, j i a = (p : CpInt p) * j i b := by
  obtain ⟨d,hd⟩ := xi_mem i he
  have h : (p : CpInt p) ∣ θ (w i a) :=
    (valp_le_iff_dvd p _ _).mp (by simpa)
  obtain ⟨c,hc⟩ : constantCoeff d ∣ constantCoeff a := by
    rw [← valp_le_iff_dvd p, valp_le_valp_iff, ← hi, ← hi (constantCoeff d),
      ← valp_le_valp_iff p, ← red_w, ← red_w, hd, valp_red_xi, zpow_zero]
    exact (dvd_θ _).mp h
  have hmem : (a - d * teichmuller p c) ∈ RingHom.ker constantCoeff := by
    rw [RingHom.mem_ker, map_sub, map_mul, hc]
    exact sub_self _
  rw [ker_constantCoeff, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have hz : j i d = 0 := by rw [j, RingHom.comp_apply, hd, θ_xi]
  exact ⟨b, by rw [sub_eq_iff_eq_add.mp hb, map_add, map_mul, map_natCast, map_mul,
    hz, zero_mul, add_zero]⟩

omit [CharP (LocalInt L) p] [PerfectRing (LocalInt L) p] he in
private lemma v_j_small (a : WittVector p (LocalInt L))
    (ha : Cp.v (j i a).val < 1) :
    valp p (constantCoeff a).val = Cp.v (j i a).val := by
  have h : 1 ≤ Cp.v ((j i a).val - (TiltInt.sharp (i (constantCoeff a))).val) :=
    trunc_eq.mp (red_j i a)
  have h' := Cp.v.map_sub_eq_of_lt_left (ha.trans_le h)
  rw [sub_sub_cancel] at h'
  rw [← h', TiltInt.coe_sharp, Tilt.valp_sharp]
  exact (val_i i hi _).symm

private lemma normalize (a : WittVector p (LocalInt L)) :
    ∃ b, Cp.v (j i (b*a)).val = max 1 (Cp.v (j i a).val) := by
  rcases lt_or_ge (Cp.v (j i a).val) 1 with h|h
  · obtain ⟨d,hd⟩ := xi_mem i he
    have vd : valp p (constantCoeff d).val = 1 := by
      rw [← val_i i hi, ← red_w, hd, valp_red_xi, zpow_zero]; rfl
    have va := v_j_small i hi a h
    obtain ⟨c,hc⟩ : constantCoeff a ∣ constantCoeff d :=
      (valp_le_iff_dvd p _ _).mp (by rw [vd, va]; exact h.le)
    use teichmuller p c
    rw [max_eq_left h.le, map_mul, j_teich, MulMemClass.coe_mul,
      Cp.v.map_mul, TiltInt.coe_sharp, Tilt.valp_sharp, val_i i hi, ← va, add_comm]
    rw [hc, MulMemClass.coe_mul, AddValuation.map_mul] at vd
    exact vd
  · exact ⟨1, by rw [one_mul, max_eq_right h]⟩

private lemma ratio (x : CpInt p) (n : ℕ) (a b : WittVector p (LocalInt L))
    (h : j i a = j i b * x) (hb : Cp.v (j i b).val ≤ n) :
    q p x ∈ (s i).range := by
  induction n generalizing a b with
  | zero =>
    rw [Nat.cast_zero] at hb
    have vz := le_antisymm hb ((valp_nonneg p).mpr (j i b).property)
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp ((valp_eq_zero_iff_isUnit p _).mp
      ((v_j_small i hi b (by simp [vz])).trans vz))
    refine ⟨c * constantCoeff a, ?_⟩
    rw [map_mul, ← red_j, h, map_mul, ← mul_assoc, red_j, mul_comm _ (s i (constantCoeff b)),
      ← map_mul, hc, map_one, one_mul]
  | succ n ih =>
    obtain ⟨c,hc⟩ := normalize i hi he b
    have hb1 := (le_max_left _ _).trans_eq hc.symm
    have heq : j i (c*a) = j i (c*b) * x := by rw [map_mul, h, ← mul_assoc, ← map_mul]
    obtain ⟨a',ha'⟩ := saturated i hi he (c*a) <| by
      rw [heq, MulMemClass.coe_mul, Cp.v.map_mul]
      exact hb1.trans (le_add_of_nonneg_right ((valp_nonneg p).mpr x.property))
    obtain ⟨b',hb'⟩ := saturated i hi he (c*b) hb1
    rw [ha', hb', mul_assoc] at heq
    apply ih a' b' (mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) heq)
    rw [hb', MulMemClass.coe_mul, Cp.v.map_mul] at hc
    rw [show Cp.v (p : CpInt p).val = 1 by simp] at hc
    apply (WithTop.add_le_add_iff_left (show (1 : WithTop ℝ) ≠ ⊤ by simp)).mp
    rw [hc]
    exact max_le (le_add_of_nonneg_right (by simp)) (by simpa [add_comm] using hb)

omit hi he in
private def j' := (localSubring (Cp p)).subtype.comp (j i)

omit hi he in
private def K := (Subfield.closure (Set.range (j' i))).topologicalClosure

private lemma q_mem (x : CpInt p) (hx : x.val ∈ K i) : q p x ∈ (s i).range := by
  have hp : 0 < ‖(p : Cp p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
  obtain ⟨y,hy,he'⟩ := (Metric.mem_closure_iff.mp hx) _ hp
  rw [dist_eq_norm, ← valp_lt_valp_iff p, valp_p] at he'
  have yn : ‖y‖ ≤ 1 := by
    apply (valp_nonneg p).mp
    rw [← sub_sub_cancel x.val y]
    exact (le_min ((valp_nonneg p).mpr x.property) ((show (0:WithTop ℝ) ≤ 1 by simp).trans he'.le)).trans
      (Cp.v.map_sub _ _)
  obtain ⟨a,b,hb,e⟩ := fraction_of_mem_closure (j' i) Set.Subset.rfl hy
  obtain ⟨n,hn⟩ : ∃ n : ℕ, Cp.v (j' i b) ≤ n := by
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp ((valp_lt_top p).mpr hb).ne
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact ⟨n, by simpa [← hr] using WithTop.coe_le_coe.mpr hn.le⟩
  rw [show q p x = q p ⟨y,yn⟩ from trunc_eq.mpr he'.le]
  exact ratio i hi he _ n a b (Subtype.ext e) hn

end Witt

private lemma all_mem (S : Subfield (Cp p)) (h : IsClosed (S : Set (Cp p))) [IsAlgClosed S]
    (x : Cp p) : x ∈ S := by
  refine (Cp.denseRange p).induction_on x h (fun y => ?_)
  have hh (a : ℚ_[p]) : algebraMap _ (Cp p) a ∈ S := by
    refine (Padic.denseRange_ratCast p).induction_on a
      (h.preimage (continuous_algebraMap ..)) ?_
    intro r; rw [map_ratCast]; simp
  let := ((algebraMap _ _).codRestrict S hh).toAlgebra
  have : IsScalarTower ℚ_[p] S (Cp p) := .of_algebraMap_eq' rfl
  have ha : IsAlgebraic S (algebraMap _ (Cp p) y) :=
    (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ_[p] _ (Cp p))
      (Algebra.IsAlgebraic.isAlgebraic y)).tower_top S
  obtain ⟨z,hz⟩ := minpoly.degree_eq_one_iff.mp
    (IsAlgClosed.degree_eq_one_of_irreducible S (minpoly.irreducible ha.isIntegral))
  exact hz ▸ z.property

private def sub {C : Type*} [NormedField C] [IsUltrametricDist C] (S : Subfield C) :
    LocalInt S →+* LocalInt C :=
  (S.subtype.comp (localSubring S).subtype).codRestrict (localSubring C) (fun x => x.property)

private lemma all_prec {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [IsAlgClosed L] (i : LocalInt L →+* TiltInt p) (hi : ∀ x, ‖(i x).val‖ = ‖x.val‖)
    (he : epsilon p ∈ i.range) (x : CpInt p) : q p x ∈ (s i).range := by
  have : CharP (LocalInt L) p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff (TiltInt p), ← map_natCast i]
    refine ⟨fun h => by rw [h, map_zero], fun h => Subtype.ext ?_⟩
    simpa [h] using (hi n).symm⟩
  have : PerfectRing (LocalInt L) p := by
    refine PerfectRing.ofSurjective _ _ (fun y => ?_)
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq y.val p.2.pos
    have h : ‖z‖ ≤ 1 := by
      by_contra! h
      have := one_lt_pow₀ h p.2.ne_zero
      rw [← norm_pow, hz] at this
      exact this.not_ge y.property
    exact ⟨⟨z,h⟩, Subtype.ext hz⟩
  let S := K i
  have hc : IsClosed (S : Set (Cp p)) := isClosed_closure
  have hp : 0 < ‖(p : Cp p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have hp' : ‖(p : Cp p)‖ < 1 := (valp_pos p).mp (by simp)
  let : NontriviallyNormedField S := .mk ⟨(p : S)⁻¹, by
    rw [norm_inv]; simpa using (one_lt_inv₀ hp).mpr hp'⟩
  have : CompleteSpace S := hc.completeSpace_coe
  have : IsAlgClosed S := by
    refine isAlgClosed_of_prec hp hp' ((q p).comp (sub S)) (s i) ?_ ?_ ?_
    · apply le_antisymm
      · rintro _ ⟨y,rfl⟩
        exact q_mem i hi he (sub S y) y.val.property
      · rintro _ ⟨a,rfl⟩
        let b := j i (teichmuller p a)
        have hb : b.val ∈ S := Subfield.le_topologicalClosure _
          (Subfield.subset_closure ⟨teichmuller p a, rfl⟩)
        exact ⟨⟨⟨b.val,hb⟩, b.property⟩, red_j i (teichmuller p a)⟩
    · intro y
      change trunc p 1 (sub S y) = 0 ↔ ‖(sub S y).val‖ ≤ _
      rw [trunc_eq_zero, ← valp_le_valp_iff p, valp_p]; rfl
    · intro a
      change trunc p 1 (TiltInt.sharp (i a)) = 0 ↔ _
      rw [← hi a, ← Tilt.norm_sharp, trunc_eq_zero, TiltInt.coe_sharp,
        ← valp_le_valp_iff p, valp_p]; rfl
  exact q_mem i hi he x (all_mem S hc _)

private lemma dense_alg (p : Nat.Primes) : Dense (alg (F p) : Set (Tilt p)) := by
  let S := alg (F p)
  have mp : (param p).val ∈ S := sep_le_alg (le_sep (param_mem p))
  let z : S := ⟨_, mp⟩
  have zp : 0 < ‖z‖ := norm_pos_iff.mpr (fun h =>
    param_ne_zero p (Subtype.ext (congrArg S.subtype h)))
  let : NontriviallyNormedField S := .mk ⟨z⁻¹, by
    rw [norm_inv]; exact (one_lt_inv₀ zp).mpr (param_small p)⟩
  have he : epsilon p ∈ (sub S).range := by
    have me : (epsilon p).val ∈ S := sep_le_alg (le_sep (epsPow_mem p 1))
    exact ⟨⟨⟨_, me⟩, (epsilon p).property⟩, rfl⟩
  have hm (x : TiltInt p) : x.val ∈ S.topologicalClosure := by
    change _ ∈ closure (S : Set (Tilt p))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε (param_small p)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (N * depth p) (p_gt p)
    obtain ⟨a,ha⟩ := all_prec (sub S) (fun _ => rfl) he (slice n x)
    let b := sub S a ^ ((p:ℕ)^n)
    refine ⟨b.val, S.pow_mem a.val.property _, ?_⟩
    have eq : q p (slice n x) = q p (slice n b) := by
      rw [slice_pow, ← ha]; rfl
    have hv := (slice_diff n (le_refl 1) x b).mp (trunc_eq.mp eq)
    rw [mul_one] at hv
    rw [dist_eq_norm]
    rw [← norm_pow] at hN
    apply lt_of_le_of_lt _ hN
    apply (v_le_iff (x := param p ^ N) (y := x-b)).mp
    rw [v_pow (v_param p)]
    exact (WithTop.coe_le_coe.mpr hn.le).trans hv
  intro x
  change x ∈ S.topologicalClosure
  rcases le_or_gt ‖x‖ 1 with h|h
  · exact hm ⟨x,h⟩
  · have h' : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    rw [← inv_inv x]
    exact S.topologicalClosure.inv_mem (hm ⟨_,h'⟩)

end Dense

/-- The separable closure of the cyclotomic field is dense in the tilt. -/
public theorem dense (p : Nat.Primes) : Dense (sep (F p) : Set (Tilt p)) :=
  dense_sep ⟨_, param_mem p⟩ (show 0 < ‖(param p).val‖ from
    norm_pos_iff.mpr (fun h => param_ne_zero p (Subtype.ext h)))
    (param_small p) (Dense.dense_alg p)

end BSD.P3.Cyc

/-!
# Untilt of an endomorphism fixing ε
-/

namespace BSD.P3.Cyc
open Common.Hodge
variable {p : Nat.Primes}

namespace Untilt
open AInf

private lemma of_cont (f : Cp p →+* Cp p) (hf : Continuous f) :
    ∃ g : Gp p, ∀ x, f x = g • x := by
  have hc := continuous_algebraMap ℚ_[p] (Cp p)
  have comm (x : ℚ_[p]) : f (algebraMap _ _ x) = algebraMap _ _ x := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (isClosed_eq (hf.comp hc) hc) (fun r => ?_)
    simp
  let f' : Cp p →ₐ[ℚ_[p]] Cp p := { f with commutes' := comm }
  let g : Gp p := f'.restrictNormal' (PadicAlgCl p)
  refine ⟨g, fun x => (Cp.denseRange p).induction_on x
    (isClosed_eq hf (continuous_const_smul g)) (fun y => ?_)⟩
  rw [Cp.smul_algebraMap]
  exact (f'.restrictNormal_commutes _ y).symm

private lemma int_inv {K : Type*} [NormedField K] [IsUltrametricDist K] {P : K → Prop}
    (int : ∀ x : LocalInt K, P x.val) (inv : ∀ x, P x → P x⁻¹) (x : K) : P x := by
  rcases le_or_gt ‖x‖ 1 with h|h
  · exact int ⟨x,h⟩
  · have h' : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    rw [← inv_inv x]; exact inv _ (int ⟨_,h'⟩)

private lemma of_int (f : CpInt p →+* CpInt p) (hf : ∀ x, ‖(f x).val‖ = ‖x.val‖) :
    ∃ g : Gp p, ∀ x, f x = g • x := by
  let f' := (localSubring _).subtype.comp f
  have fi : Function.Injective f' := (injective_iff_map_eq_zero f').mpr (by
    intro x hx
    change (f x).val = 0 at hx
    exact Subtype.ext (by simpa [hx] using (hf x).symm))
  let F : Cp p →+* Cp p := IsFractionRing.lift fi
  have eq (x) : F x.val = (f x).val := IsFractionRing.lift_algebraMap fi x
  have hn (x) : ‖F x‖ = ‖x‖ := by
    induction x using int_inv with
    | int x => rw [eq,hf]
    | inv x ih => rw [map_inv₀, norm_inv, ih, norm_inv]
  have hi : Isometry F :=
    Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, hn, dist_eq_norm]
  obtain ⟨g,hg⟩ := of_cont F hi.continuous
  exact ⟨g, fun x => Subtype.ext ((eq x).symm.trans (hg _))⟩

private lemma of_tilt (f : TiltInt p →+* TiltInt p) (hf : ∀ x, ‖(f x).val‖ = ‖x.val‖)
    (he : f (epsilon p) = epsilon p) : ∃ g : Gp p, ∀ x, f x = g • x := by
  let F := toWitt.symm.toRingHom.comp ((WittVector.map f).comp toWitt.toRingHom)
  have ft (x) : F (teich x) = teich (f x) := by
    apply toWitt.injective
    simp [F, toWitt_teich, WittVector.map_teichmuller]
  have fxi : F (xi p 0) = xi p 0 := by
    rw [xi, u, phi_zpow_teich]
    have fs := ringAut_intertwine TiltInt.phi TiltInt.phi f
      (fun x => map_pow f x (p:ℕ)) (0-1) (epsilon p)
    simp only [map_sum, map_pow, ft, fs, he]
  have hh : RingHom.ker θ ≤ RingHom.ker (θ.comp F) := by
    rw [ker_θ, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
      fxi, θ_xi]
  let u := θ.liftOfSurjective (θ_surjective p) ⟨_, hh⟩
  have us (x) : u (TiltInt.sharp x) = TiltInt.sharp (f x) := by
    rw [← θ_teich]
    unfold u
    rw [RingHom.liftOfSurjective_comp_apply]
    exact show θ (F (teich x)) = _ by rw [ft, θ_teich]
  have hu (x) : ‖(u x).val‖ = ‖x.val‖ := by
    obtain ⟨x,rfl⟩ := TiltInt.sharp_surjective x
    simp [us, TiltInt.coe_sharp, hf]
  obtain ⟨g,hg⟩ := of_int u hu
  refine ⟨g, fun x => Subtype.ext (Tilt.ext (fun n => ?_))⟩
  obtain ⟨x,rfl⟩ := (iterateFrobeniusEquiv _ p n).surjective x
  suffices slice n (f (x^((p:ℕ)^n))) = slice n (g • (x^((p:ℕ)^n))) from congrArg Subtype.val this
  rw [slice_smul, map_pow, slice_pow, slice_pow, ← us, hg]

end Untilt

open Untilt

public theorem untilt (σ : Tilt p →+* Tilt p) (h : ∀ x, ‖σ x‖ = ‖x‖)
    (he : σ (epsilon p).val = (epsilon p).val) : ∃ g : Gp p, ∀ x, σ x = g • x := by
  let f := (σ.comp (localSubring _).subtype).codRestrict (localSubring _)
    fun x => (h _).trans_le x.property
  obtain ⟨g,hg⟩ := of_tilt f (fun x => h _) (Subtype.ext he)
  refine ⟨g, fun x => ?_⟩
  induction x using int_inv with
  | int x => exact congrArg Subtype.val (hg x)
  | inv x ih => rw [map_inv₀, ih, smul_inv'']

public lemma ext_Gp {g h : Gp p} (e : ∀ x : TiltInt p, g • x = h • x) : g = h := by
  have e' (x : CpInt p) : g • x = h • x := by
    obtain ⟨x,rfl⟩ := TiltInt.sharp_surjective x
    rw [← TiltInt.sharp_smul, ← TiltInt.sharp_smul, e]
  have e'' (x : Cp p) : g • x = h • x := by
    induction x using int_inv with
    | int x => exact congrArg Subtype.val (e' x)
    | inv x ih => rw [smul_inv'', ih, smul_inv'']
  ext x
  apply (algebraMap _ (Cp p)).injective
  rw [← Cp.smul_algebraMap, ← Cp.smul_algebraMap, e'']

end BSD.P3.Cyc

end OAI.NumberTheory.BirchSwinnertonDyer
