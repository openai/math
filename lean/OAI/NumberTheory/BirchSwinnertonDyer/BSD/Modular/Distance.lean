module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# Rigidity of traces

At q away from odd p: with abelian residual inertia action, inertia
traces unique among rational lifts, except at p = 3 with repeated
residual eigenvalue (possibility of a primitive-third-root shift).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

variable {p : Nat.Primes}

private lemma cp_lt : ‖(p.val : Cp p)‖ < 1 :=
  by simpa using ((Reduces.natCast (p := p) p.val).eq_iff Reduces.zero).mp (by simp)

private lemma order_ppow {z : (Cp p)ˣ} (hf : IsOfFinOrder z) (hz : ‖z.val - 1‖ < 1) :
    ∃ k : ℕ, orderOf z = p.val ^ k := by
  obtain ⟨k,n,hn,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf.orderOf_pos.ne' p.val p.2.ne_one
  have : NeZero n := ⟨fun he => hn (he ▸ dvd_zero _)⟩
  refine ⟨k,Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (Units.ext ?_)) ⟨n,e⟩⟩
  apply Common.root_eq_one (n := n)
  · exact (Reduces.natCast n).norm_eq_one ((CharP.cast_eq_zero_iff _ p.val n).not.mpr hn)
  · exact congrArg Units.val (show (z ^ (p.val ^ k)) ^ n = 1 by rw [← pow_mul,← e,pow_orderOf_eq_one])
  · rw [Units.val_pow_eq_pow_val]
    suffices ∀ m : ℕ, Reduces (z.val ^ m) 1 from ((this _).eq_iff Reduces.one).mp rfl
    intro m
    induction m with
    | zero => rw [pow_zero]; exact Reduces.one
    | succ m ih => simpa [pow_succ] using ih.mul (Reduces.one.close hz)

private lemma third {z : (Cp p)ˣ} (hp : 2 < p.val) (hf : IsOfFinOrder z) (hz : z ≠ 1)
    (h : ‖z.val - 1‖ ^ 2 ≤ ‖(p.val : Cp p)‖) :
    p.val = 3 ∧ z ^ 3 = 1 ∧ ‖z.val - 1‖ ^ 2 = ‖(p.val : Cp p)‖ := by
  have lt : ‖z.val - 1‖ < 1 := by nlinarith [h.trans_lt cp_lt]
  obtain ⟨_ | k,e⟩ := order_ppow hf lt
  · rw [pow_zero,orderOf_eq_one_iff] at e; contradiction
  have hprim : IsPrimitiveRoot z.val (p.val ^ (k+1)) := by
    rw [← e,← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  have hnorm := Common.norm_one_sub_primitive _ _ hprim
  rw [norm_sub_rev,Nat.totient_prime_pow_succ p.2] at hnorm
  have hd : p.val ^ k * (p.val - 1) ≤ 2 := by
    by_contra! hgt
    exact (h.trans_eq hnorm.symm).not_gt (pow_lt_pow_right_of_lt_one₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hz (Units.ext he))) lt hgt)
  have hk : k = 0 := by
    by_contra hc
    have : 1 < p.val ^ k := one_lt_pow₀ p.2.one_lt hc
    nlinarith [show 1 < p.val - 1 by omega]
  subst k
  simp only [pow_zero,one_mul] at hd hnorm
  have he : p.val - 1 = 2 := by omega
  rw [he] at hnorm
  exact ⟨by omega,by rw [← show orderOf z = 3 by simpa [show p.val = 3 by omega] using e,pow_orderOf_eq_one],hnorm⟩

variable {z w : (Cp p)ˣ}

lemma norm_voice_z (hz : IsOfFinOrder z) : ‖z.val‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg _) zero_le_one hz.orderOf_pos.ne').mp (by
    rw [← norm_pow,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,
      Units.val_one,norm_one,one_pow])

lemma norm_voice_sub (hz : IsOfFinOrder z) (w : (Cp p)ˣ) :
    ‖voice z - voice w‖ = ‖z.val - w.val‖ * ‖z.val - (w⁻¹).val‖ := by
  rw [← norm_mul,← voice_sub,norm_mul,norm_voice_z hz,one_mul]

private lemma gap (hp : 2 < p.val) (hz : IsOfFinOrder z) (hw : IsOfFinOrder w)
    (hne : z ≠ w) :
    ‖(p.val : Cp p)‖ < ‖z.val - w.val‖ ^ 2 ∨
    (p.val = 3 ∧ ‖z.val - w.val‖ ^ 2 = ‖(p.val : Cp p)‖) := by
  refine or_iff_not_imp_left.mpr ?_
  rw [not_lt]
  have e : ‖(z/w).val - 1‖ = ‖z.val - w.val‖ := by
    rw [Units.val_div_eq_div_val, div_sub_one w.ne_zero,norm_div,norm_voice_z hw,div_one]
  rw [← e]
  intro h
  obtain ⟨h3,_,he⟩ := third hp (by rw [div_eq_mul_inv]; exact hz.mul hw.inv) (div_ne_one.mpr hne) h
  exact ⟨h3,he⟩

private lemma distances {x y b : ℝ} {P : Prop}
    (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x*y ≤ b)
    (h₁ : b < x^2 ∨ P ∧ x^2 = b) (h₂ : b < y^2 ∨ P ∧ y^2 = b) :
    P ∧ x^2 = b ∧ y^2 = b := by
  have h₃ : x^2 * y^2 ≤ b*b := by
    rw [← mul_pow,← pow_two]; gcongr
  have by' : b ≤ y^2 := h₂.elim le_of_lt (fun h => h.2.ge)
  rcases h₁ with hlt | ⟨hP,hx⟩
  · exact (h₃.not_gt (mul_lt_mul hlt by' hb (sq_nonneg _))).elim
  rcases h₂ with hlt | ⟨_,hy⟩
  · rw [hx] at h₃
    exact (h₃.not_gt (by gcongr)).elim
  exact ⟨hP,hx,hy⟩

private lemma voice_dist (hp : 2 < p.val) (hz : IsOfFinOrder z) (hw : IsOfFinOrder w)
    (hne : voice z ≠ voice w)
    (h : ‖voice z - voice w‖ ≤ ‖(p.val : Cp p)‖) :
    p.val = 3 ∧ ‖voice w ^ 2 - 4‖ < 1 := by
  rw [norm_voice_sub hz] at h
  rw [Ne,voice_eq,not_or] at hne
  obtain ⟨h3,h₁,h₂⟩ := distances (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero))
    (norm_nonneg _) (norm_nonneg _) h (gap hp hz hw hne.1) (gap hp hz hw.inv hne.2)
  have lt : ‖w.val - (w⁻¹).val‖ < 1 := by
    rw [← sub_add_sub_cancel _ z.val]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
    · rw [norm_sub_rev]
      nlinarith [h₁.trans_lt cp_lt]
    · nlinarith [h₂.trans_lt cp_lt]
  refine ⟨h3,?_⟩
  rw [show voice w ^ 2 - 4 = (w.val - (w⁻¹).val) ^ 2 by
        unfold voice; linear_combination 4 * w.mul_inv, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) lt (by decide)

private lemma voice_two (hp : 2 < p.val) (hz : IsOfFinOrder z)
    (hne : voice z ≠ 2) (h : ‖voice z - 2‖ ≤ ‖(p.val : Cp p)‖) :
    p.val = 3 ∧ voice z = -1 ∧ ‖voice z - 2‖ = ‖(p.val : Cp p)‖ := by
  have h' : ‖voice z - 2‖ = ‖z.val - 1‖ ^ 2 := by
    rw [← voice_one,norm_voice_sub hz,inv_one,Units.val_one,pow_two]
  have hz' : z ≠ 1 := fun he => hne (by rw [he,voice_one])
  obtain ⟨h3,hc,hd⟩ := third hp hz hz' (h'.symm.trans_le h)
  refine ⟨h3,?_,h'.trans hd⟩
  have hmul : (z.val - 1) * (z.val * (voice z + 1)) = 0 := by
    have hcc : z.val ^ 3 = 1 := congrArg Units.val hc
    unfold voice
    linear_combination hcc + (z.val - 1) * z.mul_inv
  rw [mul_eq_zero,sub_eq_zero,mul_eq_zero] at hmul
  exact eq_neg_of_add_eq_zero_left ((hmul.resolve_left fun he => hz' (Units.ext he)).resolve_left z.ne_zero)

lemma norm_of_red_zero {t : ℤ_[p]} (h : algebraMap ℤ_[p] (ZMod p) t = 0) :
    ‖t‖ ≤ ‖(p.val : ℤ_[p])‖ := by
  rw [red_eq_zero, PadicInt.norm_lt_one_iff_dvd] at h
  obtain ⟨x,rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

namespace LocalRestore

variable {q : Nat.Primes} {r : GRep (Gq q) (ZMod p)} {ρ η : GRep (Gq q) ℤ_[p]}

lemma red_tr (h : LocalRestore r ρ) (τ : Gq q) :
    algebraMap ℤ_[p] (ZMod p) (ρ.tr τ) = r.tr τ := by rw [← h.red,GRep.extend_tr]

variable (hp : 2 < p.val) (hne : q ≠ p) (hr : r.AbelianInertia)
variable (h : LocalRestore r ρ) {τ : Gq q} (ht : τ ∈ Iq q)

private lemma get_z (hne : q ≠ p) (hr : r.AbelianInertia)
    (h : LocalRestore r ρ) (ht : τ ∈ Iq q) :
    ∃ z : (Cp p)ˣ, IsOfFinOrder z ∧ voice z = algebraMap ℤ_[p] (Cp p) (ρ.tr τ) := by
  obtain ⟨z,hz⟩ := exists_voice ((ρ.extend (Cp p)).tr τ)
  exact ⟨z,h.lift.finite_voice hne hr ht hz, hz.trans (GRep.extend_tr ..)⟩

include hp hne hr h ht

lemma tr_unique (h' : LocalRestore r η)
    (hu : p.val ≠ 3 ∨ r.tr τ ^ 2 ≠ 4) : ρ.tr τ = η.tr τ := by
  by_contra hc
  obtain ⟨z,hz,hze⟩ := get_z hne hr h ht
  obtain ⟨w,hw,hwe⟩ := get_z hne hr h' ht
  have hn : voice z ≠ voice w := by
    rw [hze,hwe]; exact (zcp_injective p).ne hc
  obtain ⟨h3,hd⟩ := voice_dist hp hz hw hn (by
    rw [hze,hwe,← map_sub,← map_natCast (algebraMap ℤ_[p] (Cp p)),norm_zcp,norm_zcp]
    exact norm_of_red_zero (by rw [map_sub,h.red_tr,h'.red_tr,sub_self]))
  rw [hwe,← map_pow,← map_ofNat (algebraMap ℤ_[p] (Cp p)),← map_sub,
    norm_zcp,← red_eq_zero,map_sub,map_pow,h'.red_tr,map_ofNat,sub_eq_zero] at hd
  exact (hu.resolve_left (not_not.mpr h3)) hd

private lemma tr_repeat_aux (hrτ : r.tr τ = 2) (hn : ρ.tr τ ≠ 2) :
    p.val = 3 ∧ ρ.tr τ = -1 ∧ ‖ρ.tr τ - 2‖ = ‖(p.val : ℤ_[p])‖ := by
  obtain ⟨z,hz,hze⟩ := get_z hne hr h ht
  have hv : voice z ≠ 2 := by
    rw [hze,← map_ofNat (algebraMap ℤ_[p] (Cp p))]
    exact (zcp_injective p).ne hn
  have ht' := voice_two hp hz hv
  rw [hze,← map_ofNat (algebraMap ℤ_[p] (Cp p)),← map_sub,
    ← map_natCast (algebraMap ℤ_[p] (Cp p)),norm_zcp,norm_zcp] at ht'
  obtain ⟨h3,he,hd⟩ := ht' (norm_of_red_zero (by rw [map_sub,h.red_tr,hrτ,map_ofNat,sub_self]))
  exact ⟨h3,zcp_injective p (by rw [he,map_neg,map_one]),hd⟩

lemma tr_repeat (hrτ : r.tr τ = 2) :
    ρ.tr τ = 2 ∨ (p.val = 3 ∧ ρ.tr τ = -1) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨h3,he,_⟩ := tr_repeat_aux hp hne hr h ht hrτ hn
  exact ⟨h3,he⟩

lemma tr_unip (hrτ : r τ = 1) : ρ.tr τ = 2 := by
  by_contra hn
  obtain ⟨_,_,hd⟩ := tr_repeat_aux hp hne hr h ht (by rw [GRep.tr,hrτ,Mat.trace_one]) hn
  let A := ρ τ - 1
  have he : A.det = 2 - ρ.tr τ := by
    change (ρ τ - 1).det = 2 - (ρ τ).trace
    have hm := Mat.det_sub_scalar (ρ τ) 1
    rw [one_smul,h.cyclo.Iq hne ht] at hm
    rw [hm]; ring
  have hz (i j) : algebraMap ℤ_[p] (ZMod p) (A i j) = 0 := by
    suffices (algebraMap ℤ_[p] (ZMod p)).mapMatrix A = 0 from congrArg (fun M => M i j) this
    rw [show A = ρ τ - 1 from rfl, map_sub,map_one,sub_eq_zero]
    exact show ρ.extend (ZMod p) τ = _ from by rw [h.red,hrτ]
  have hm (i j k l) : ‖A i j * A k l‖ < ‖(p.val : ℤ_[p])‖ := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (norm_of_red_zero (hz ..)) (norm_nonneg _))
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero))
        ((red_eq_zero _).mp (hz ..)))
  rw [norm_sub_rev,← he,Matrix.det_fin_two,sub_eq_add_neg] at hd
  apply hd.not_lt
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (hm ..) ?_)
  rw [norm_neg]
  exact hm ..

end LocalRestore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
