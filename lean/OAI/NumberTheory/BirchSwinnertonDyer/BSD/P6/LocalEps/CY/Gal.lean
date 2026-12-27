module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cyclo

/-!
# Γ-action preserves Laurent levels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open IsUltrametricDist

lemma approx_pow (x : S p J) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖(1+x)^k - 1 - (k : S p J)*x‖ ≤ ‖x‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,
      show (1+x)^k*(1+x)-1-(↑k+1)*x = ((1+x)^k-1-↑k*x)*(1+x)+↑k*x*x by ring]
    refine (norm_add_le_max ..).trans (max_le
      ((norm_mul_le ..).trans ?_) ((norm_mul_le ..).trans ?_))
    · exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_add_le_max ..).trans (max_le (by simp) hx))).trans ih
    · rw [sq]
      exact mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans
        (mul_le_of_le_one_left (norm_nonneg _) (S.norm_natCast_le _))) (norm_nonneg _)

namespace S

variable {n : ℕ}

lemma X_mul_neg_one (h : Ready p J n) : X p J n * mon p J n (-1) = 1 := by
  rw [← mon_one h,← mon_add]; simp

lemma step_error (h : Ready p J n) : ‖1-X p J n * mon p J (n+1) (-(p.val:ℤ))‖ < 1 := by
  have H := h.mono (Nat.le_succ _)
  have d : ‖mon p J (n+1) (-(p.val:ℤ))‖ < p.val := by
    simpa [norm_mon H, norm_mon h, rad_pow_step] using norm_neg_one_lt h
  have a := diff_pow_p _ (norm_X_lt H).le
  rw [X_step,add_sub_cancel_left, norm_sub_rev, ← mon_nat H] at a
  conv_lhs => arg 1; lhs; rw [← mon_zero (n+1), ← add_neg_cancel (p.val:ℤ), mon_add]
  rw [← sub_mul]
  exact (norm_mul_le ..).trans_lt ((mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans_lt
    ((inv_mul_lt_iff₀ (one_pos.trans (Ready.p1 p))).mpr (by simpa)))

lemma pow_error_pt {s : Rad} (h : Ready p (Band.pt s) n) (k : ℕ) :
    ‖((1+X p (Band.pt s) n)^k - 1) * mon p (Band.pt s) n (-1) - k‖ ≤
      ‖X p (Band.pt s) n‖ := by
  have hx := approx_pow _ (norm_X_lt h).le k
  rw [show (↑k : S p (Band.pt s))=k*X p (Band.pt s) n*mon p (Band.pt s) n (-1) by
        rw [mul_assoc,X_mul_neg_one h,mul_one],← sub_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
  rw [sq,mul_assoc,← norm_mul,X_mul_neg_one h,norm_one,mul_one]

lemma pow_error (h : Ready p J n) (k : ℕ) :
    ‖((1+X p J n)^k - 1) * mon p J n (-1) - k‖ < 1 := by
  rw [norm_boundary]
  simp only [map_add,map_sub,map_mul,map_pow,map_natCast,map_one,res_mon h,res_X]
  exact max_lt ((pow_error_pt (h.sub J.pt_lo) k).trans_lt (norm_X_lt (h.sub J.pt_lo)))
    ((pow_error_pt (h.sub J.pt_hi) k).trans_lt (norm_X_lt (h.sub J.pt_hi)))

lemma gal_X_eq (g : Gp p) (k : ℕ) (e : chiQp p g = k) :
    gal g (X p J n) = (1+X p J n)^k - 1 := by
  rw [← gal_X g k e,map_add,map_one,add_sub_cancel_left]

lemma gal_mem (h : Ready p J n) (g : Gp p) {x : S p J} (hx : x ∈ level p J n) :
    gal g x ∈ level p J n := by
  refine closure_minimal ?_ (level_closed.preimage (continuous_gal.comp
    (continuous_id.prodMk (continuous_const (y:=x))))) (chiNat_dense p g)
  rintro g ⟨k,e⟩
  change gal g x ∈ level p J n
  refine level_ind x hx (level_closed.preimage (continuous_gal_right _)) ?_ ?_ ?_
  · intro i
    let u := Units.map (gal g).toMonoidHom (U p J n)
    have eu : u.val=(1+X p J n)^k-1 := by rw [show u.val=gal g (U p J n).val from rfl, U_eq h, gal_X_eq g k e]
    have m : u.val ∈ level p J n := by
      rw [eu]; exact sub_mem (pow_mem (add_mem (one_mem _) (X_mem h)) _) (one_mem _)
    have k1 : ‖(k : ℚ_[p])‖=1 := by rw [← e, chiQp_apply]; exact PadicInt.norm_units _
    rw [mon, show gal g (((U p J n)^i).val) = (u^i).val from map_unit_pow (gal g).toMonoidHom _ _ rfl _]
    refine unit_zpow_mem _ m (inv_mem _ _ m _ (Subalgebra.smul_mem _
      (mon_mem n (-1)) (k:ℚ_[p])⁻¹) ?_) i
    have k0 : (k:ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by simp [k1])
    rw [norm_sub_rev, ← one_mul ‖_‖,← k1,← norm_smul,smul_sub,mul_smul_comm,smul_inv_smul₀ k0,eu]
    rw [Nat.cast_smul_eq_nsmul,nsmul_one,k1]
    exact pow_error h k
  · intro _ _ a b; rw [map_add]; exact add_mem a b
  · intro _ _ a; rw [map_smul]; exact Subalgebra.smul_mem _ a _

/-- Torsion part of cyclotomic group. Index manually by q : Qp. -/
def tors (p : Nat.Primes) : Finset ℚ_[p] :=
  (finite_H'_image p).toFinset

lemma mem_tors {x : ℚ_[p]} : x ∈ tors p ↔ ∃ g ∈ H' p, chiQp p g=x :=
  Set.Finite.mem_toFinset _

open Classical in
def lift {p : Nat.Primes} (x : ℚ_[p]) : Gp p :=
  if h : x ∈ tors p then (mem_tors.mp h).choose else 1

lemma lift_spec {x : ℚ_[p]} (h : x ∈ tors p) :
    lift x ∈ H' p ∧ chiQp p (lift x)=x := by
  rw [lift,_root_.dite_eq_left h]
  exact (mem_tors.mp h).choose_spec

def tr (x : S p J) : S p J :=
  ∑ a ∈ tors p, gal (lift a) x

def Fixed (x : S p J) : Prop := ∀ g ∈ H' p, gal g x=x

lemma card_ne (p : Nat.Primes) : ((tors p).card:ℚ_[p]) ≠0 := by
  have : 1 ∈ tors p := mem_tors.mpr ⟨_,(H' p).one_mem,map_one _⟩
  exact_mod_cast (Finset.card_pos.mpr ⟨_,this⟩).ne'

def av : S p J →L[ℚ_[p]] S p J where
  toFun x := ((tors p).card:ℚ_[p])⁻¹ • tr x
  map_add' := by simp [tr, Finset.sum_add_distrib]
  map_smul' c x := by simp [tr, ← Finset.smul_sum, smul_comm c]
  cont := by unfold tr; fun_prop

lemma av_apply (x : S p J) : av x = ((tors p).card:ℚ_[p])⁻¹ • tr x := rfl

lemma av_eq {x : S p J} (h : Fixed x) : av x=x := by
  rw [av_apply,tr,Finset.sum_congr rfl (fun _ ha => h _ (lift_spec ha).1), Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ (card_ne p)]

lemma tr_mul_left {x : S p J} (hx : Fixed x) (y : S p J) : tr (x*y)=x*tr y := by
  unfold tr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul,hx _ (lift_spec ha).1]

lemma av_mul_left {x : S p J} (hx : Fixed x) (y : S p J) : av (x*y)=x*av y := by
  rw [av_apply,av_apply,tr_mul_left hx,mul_smul_comm]

lemma mul_mem_tors {g : Gp p} (h : g ∈ H' p) (a) (ha : a ∈ tors p) :
    chiQp p g*a ∈ tors p := by
  obtain ⟨j,hj,rfl⟩ := mem_tors.mp ha
  exact mem_tors.mpr ⟨_,mul_mem h hj,map_mul ..⟩

lemma fixed_tr (x : S p J) : Fixed (tr x) := by
  intro g hg
  unfold tr
  rw [map_sum]
  refine Finset.sum_nbij' (fun a => chiQp p g*a) (fun a => chiQp p g⁻¹*a)
    ?_ ?_ ?_ ?_ ?_
  · exact mul_mem_tors hg
  · exact mul_mem_tors ((H' p).inv_mem hg)
  · intro a _; rw [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]
  · intro a _; rw [←mul_assoc,←map_mul,mul_inv_cancel,map_one,one_mul]
  · intro a ha
    rw [← gal_mul]
    exact gal_eq _ _ (by rw [map_mul,(lift_spec ha).2,(lift_spec (mul_mem_tors hg a ha)).2]) _

lemma fixed_av (x : S p J) : Fixed (av x) := by
  intro g h
  rw [av_apply, map_smul,fixed_tr x g h]

lemma gal_comm (g h : Gp p) (x : S p J) : gal g (gal h x) = gal h (gal g x) := by
  rw [← gal_mul, ← gal_mul]; exact gal_eq _ _ (by rw [map_mul,map_mul,mul_comm]) _

lemma gal_av (g : Gp p) (x : S p J) : gal g (av x) = av (gal g x) := by
  rw [av_apply,av_apply,tr,tr,map_smul,map_sum]
  simp_rw [gal_comm g]

lemma res_av (e : J ≤ I) (x : S p I) : res e (av x) = av (res e x) := by
  rw [av_apply,av_apply,tr,tr,map_smul,map_sum]
  simp_rw [res_gal]

lemma av_mem (h : Ready p J n) {x} (hx : x ∈ level p J n) : av x ∈ level p J n :=
  Subalgebra.smul_mem _ (sum_mem fun _ _ => gal_mem h _ hx) _

end S
end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
