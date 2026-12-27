module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual.DLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Gal

/-!
# Constructing the Laurent residue

The log derivation on a Laurent level is bounded and kills constant
coefficients. Thus via the dlog calculation the levelwise residues are
compatible. Extend a single bounded functional from their joint graph.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.ResImpl

open Common.Hodge Filter

variable {p : Nat.Primes} {J : Band} {m n : ℕ}
local notation "K" => ℚ_[p]

section Abstract
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]

private def pw {R : Type} [Monoid R] (x : Rˣ) (i : ℤ) := (x^i).val

private theorem lm_zero {R : Type} [Monoid R] (x : Rˣ) : pw x 0 = 1 := by simp [pw]

private theorem lm_add {R : Type} [Monoid R] (x : Rˣ) (i j : ℤ) :
    pw x (i+j) = pw x i * pw x j := by simp [pw,zpow_add]

variable {u : Aˣ}

private theorem induction_lm (h : Frame p 1 (pw u)) {P : A → Prop} (closed : IsClosed {x | P x})
    (e : ∀ i, P (pw u i))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : K) x, P x → P (c • x)) (x : A) : P x := by
  refine closure_minimal ?_ closed (h.dense x)
  intro x hx
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨i,rfl⟩; exact e i) (by simpa using smul 0 _ (e 0))
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) hx

variable [IsUltrametricDist A] [CompleteSpace A]

private def dc (h : Frame p 1 (pw u)) : A →L[K] A :=
  h.extend (fun i => i • pw u i)

private theorem dc_lm (h : Frame p 1 (pw u)) (i : ℤ) :
    dc h (pw u i) = i • pw u i := by
  refine h.extend_e (d := 1) _ ?_ _
  intro j
  rw [← Int.cast_smul_eq_zsmul K]
  exact (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right (Padic.norm_int_le_one _) (norm_nonneg _))

private theorem leibniz (h : Frame p 1 (pw u)) :
    ∀ x y, dc h (x*y) = x * dc h y + y * dc h x := by
  refine induction_lm h ?_ ?_ ?_ ?_
  · simp only [_root_.Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
  · intro i
    refine induction_lm h (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_ ?_
    · intro j
      rw [← lm_add, dc_lm, dc_lm, dc_lm, lm_add, add_smul, mul_smul_comm,
        mul_smul_comm, mul_comm (pw u j), add_comm]
    · intro y z hy hz; rw [mul_add, map_add, hy, hz, map_add, mul_add, add_mul]; abel
    · intro c y hy; rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm, smul_mul_assoc, smul_add]
  · intro a b ha hb y; rw [add_mul, map_add, ha, hb, map_add, add_mul, mul_add]; abel
  · intro c a ha y; rw [smul_mul_assoc, map_smul, ha, map_smul, mul_smul_comm, smul_mul_assoc, smul_add]

private def deriv (h : Frame p 1 (pw u)) : Derivation K A A :=
  ⟨(dc h).toLinearMap, show dc h 1 = 0 by rw [← lm_zero u, dc_lm, zero_smul], leibniz h⟩

private def ct (h : Frame p 1 (pw u)) : A →L[K] K :=
  h.coord 0

private theorem ct_deriv (h : Frame p 1 (pw u)) :
    ∀ x, ct h (deriv h x) = 0 := by
  change ∀ x, ct h (dc h x) = 0
  refine induction_lm h (isClosed_eq ((ct h).continuous.comp (dc h).continuous) continuous_const)
    ?_ ?_ ?_
  · intro i; rw [dc_lm, map_zsmul, ct, Frame.coord_e]
    split
    · subst i; rw [zero_smul]
    · rw [smul_zero]
  · intro _ _ a b; rw [map_add,map_add,a,b,add_zero]
  · intro _ _ a; rw [map_smul,map_smul,a,smul_zero]

omit [IsUltrametricDist A] [CompleteSpace A] in
private theorem norm_ct [NormOneClass A] (h : Frame p 1 (pw u)) (x : A) :
    ‖ct h x‖ ≤ ‖x‖ := by
  have e := h.norm_coord_le 0 x
  have : ‖pw u 0‖ = 1 := by rw [lm_zero,norm_one]
  rwa [this, mul_one, one_mul] at e

private theorem internal [NormOneClass A] (h : Frame p 1 (pw u)) (hx : ‖u.val‖ < 1) :
    ∃ r : A →L[K] K, (∀ a, ‖r a‖ ≤ ‖a‖) ∧
      ∀ (v : Aˣ) (k d : ℕ), 1 + v.val = (1 + u.val)^k →
        ∀ c : K, ‖1 - c • (v.val * pw u (-(d:ℤ)))‖ < 1 → ∀ i : ℤ,
          k * r (pw v i * (1 + v.val)) = if i = -1 then (d:K) else 0 := by
  let y := Units.oneSub (-u.val) (by simpa using hx)
  have hy : y.val = 1 + u.val := sub_neg_eq_add ..
  have y_norm : ‖y⁻¹.val‖ ≤ 1 := by
    by_contra! hi
    have : ‖u.val * y⁻¹.val‖ < ‖y⁻¹.val‖ :=
      (norm_mul_le ..).trans_lt (mul_lt_of_lt_one_left (one_pos.trans hi) hx)
    have z := Units.mul_inv y
    rw [hy, add_mul, one_mul] at z
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne'
    rw [z, norm_one, max_eq_left this.le] at e
    exact hi.ne e
  let r : A →L[K] K := {
    toFun a := ct h (a * u.val * y⁻¹.val)
    map_add' := by intros; rw [add_mul, add_mul, map_add]
    map_smul' := by intros; rw [smul_mul_assoc, smul_mul_assoc, map_smul]; rfl
    cont := by fun_prop }
  refine ⟨r, ?_, ?_⟩
  · intro a
    exact (norm_ct h _).trans <| (norm_mul_le ..).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) y_norm).trans <|
      (norm_mul_le ..).trans <| mul_le_of_le_one_right (norm_nonneg _) hx.le
  intro v k d hv c hc i
  rw [← hy] at hv
  refine Dual.substitution _ _ (ct_deriv h) u ?_ ?_ y hy v k d hv c hc i
  · change dc h u = _
    simpa [pw] using dc_lm h 1
  · rw [← lm_zero u, ct]
    exact h.coord_self 0

end Abstract

section Ambient
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]

private theorem hasUnit {F : Subalgebra K A} (x : Aˣ) (m : ∀ i, pw x i ∈ F) :
    ∃ z : (↥F)ˣ, z.val.val = x.val ∧ ∀ i, (pw z i).val = pw x i := by
  let a : F := ⟨x, by simpa [pw] using m 1⟩
  let b : F := ⟨x⁻¹.val, by simpa [pw] using m (-1)⟩
  let z := Units.mkOfMulEqOne a b (Subtype.ext (Units.mul_inv x))
  exact ⟨z, rfl, map_unit_pow F.val.toMonoidHom z x rfl⟩

private def Good (F : Subalgebra K A) (x : Aˣ) (r : A →ₗ[K] K) : Prop :=
  ContinuousOn r F ∧ (∀ a ∈ F, ‖r a‖ ≤ ‖a‖) ∧
    ∀ (u : Aˣ), (∀ i, pw u i ∈ F) →
      ∀ (k d : ℕ), 1 + u.val = (1 + x.val)^k →
        ∀ c : K, ‖1 - c • (u.val * pw x (-(d:ℤ)))‖ < 1 → ∀ i,
          k * r (pw u i * (1 + u.val)) = if i = -1 then (d:K) else 0

private theorem good_exists [IsUltrametricDist A] [NormOneClass A]
    (F : Subalgebra K A) [CompleteSpace F]
    (x : Aˣ) (m : ∀ i, pw x i ∈ F) (hx : ‖x.val‖ < 1)
    (h : Frame p 1 (fun i => (⟨_,m i⟩ : F))) :
    ∃ r, Good F x r := by
  obtain ⟨X, ex, hx'⟩ := hasUnit x m
  rw [show (fun i => (⟨_, m i⟩ : F)) = pw X from funext fun i => Subtype.ext (hx' i).symm] at h
  have : NormOneClass F := ⟨norm_one (α := A)⟩
  obtain ⟨r, nr, hr⟩ := internal h (show ‖X.val.val‖ < 1 by rwa [ex])
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := F.toSubmodule) r.toLinearMap
  have e (a : F) : r a = g a.val := (LinearMap.congr_fun hg a).symm
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [_root_.continuousOn_iff_continuous_domRestrict]
    exact r.continuous.congr e
  · intro a ma
    exact (congrArg norm (e ⟨a, ma⟩)).symm.trans_le (nr _)
  intro u hu k d hd c hc i
  obtain ⟨U, eu, hu'⟩ := hasUnit u hu
  rw [← eu, ← hu' i, ← show (pw U i * (1 + U.val)).val = (pw U i).val * (1 + U.val.val) from rfl,
    ← e]
  refine hr U k d (Subtype.ext ?_) c ?_ i
  · change 1 + U.val.val = (1 + X.val.val)^k
    rwa [eu,ex]
  · change ‖1 - c • (U.val.val * (pw X (-(d:ℤ))).val)‖ < 1
    rwa [eu,hx']

end Ambient

private def moment (p : Nat.Primes) (J : Band) (n : ℕ) : S p J →ₗ[ℚ_[p]] ℚ_[p] :=
  Classical.epsilon (Good (level p J n) (U p J n))

private theorem moment_good (h : Ready p J n) :
    Good (level p J n) (U p J n) (moment p J n) :=
  Classical.epsilon_spec (good_exists (level p J n) (U p J n) (mon_mem n) (by rw [U_eq h]; exact norm_X_lt h)
    (level_frame h))

private theorem moment_mon (h : Ready p J n) (i : ℤ) :
    moment p J n (mon p J n i * (1 + X p J n)) = if i = -1 then 1 else 0 := by
  have t := (moment_good h).2.2 (U p J n) (mon_mem n) 1 1 (pow_one _).symm 1 (by simp [pw]) i
  rw [← U_eq h]
  rw [Nat.cast_one, one_mul] at t
  exact t

private theorem moment_shift (h : Ready p J n) (i : ℤ) :
    moment p J (n+1) (mon p J n i * (1 + X p J n)) = if i = -1 then 1 else 0 := by
  have g := h.mono (Nat.le_succ n)
  have t := (moment_good g).2.2 (U p J n) (fun i => level_step h (mon_mem n i)) p.val p.val
    (by rw [U_eq h, U_eq g, X_step]) 1 (by rw [one_smul,U_eq h]; exact step_error h) i
  apply mul_left_cancel₀ (show (p.val:K) ≠ 0 by exact_mod_cast p.2.ne_zero)
  rw [← U_eq h]
  exact t.trans (by split <;> simp)

private theorem moment_step (h : Ready p J n) {x : S p J} (hx : x ∈ level p J n) :
    moment p J (n+1) x = moment p J n x := by
  have g := h.mono (Nat.le_succ n)
  have cl := level_closed.isClosed_eq ((moment_good g).1.mono (level_step h)) (moment_good h).1
  refine (level_indY h cl ?_ ?_ ?_ x hx).2
  · intro i
    exact ⟨mul_mem (mon_mem n i) (add_mem (one_mem _) (X_mem h)),
      (moment_shift h i).trans (moment_mon h i).symm⟩
  · rintro x y ⟨mx, ex⟩ ⟨my, ey⟩
    exact ⟨add_mem mx my, by rw [map_add,map_add,ex,ey]⟩
  · rintro c x ⟨mx, ex⟩
    exact ⟨Subalgebra.smul_mem _ mx _, by rw [map_smul,map_smul,ex]⟩

private theorem moment_later (h : Ready p J n) {x : S p J} (hx : x ∈ level p J n) (e : n ≤ m) :
    moment p J m x = moment p J n x := by
  induction e with
  | refl => rfl
  | step e ih => exact (moment_step (h.mono e) (level_mono h e hx)).trans ih

private theorem glue {A : Type} [NormedAddCommGroup A] [NormedSpace K A]
    (F : ℕ → Submodule K A) (L : ℕ → A →ₗ[K] K)
    (P : ℕ → Prop) (hp : ∀ᶠ n in atTop, P n)
    (bound : ∀ n, P n → ∀ x ∈ F n, ‖L n x‖ ≤ ‖x‖)
    (stable : ∀ n, P n → ∀ x ∈ F n, ∀ m ≥ n, x ∈ F m ∧ L m x = L n x)
    (dense : ∀ H : Submodule K A, IsClosed (H : Set A) →
      (∀ n, P n → F n ≤ H) → ∀ x, x ∈ H) :
    ∃ r : A →L[K] K, (∀ x, ‖r x‖ ≤ ‖x‖) ∧ ∀ n, P n → ∀ x ∈ F n, r x = L n x := by
  let M : Submodule K (A × K) := {
    carrier := {z | ∀ᶠ n in atTop, z.1 ∈ F n ∧ L n z.1 = z.2}
    zero_mem' := Eventually.of_forall fun n => ⟨zero_mem _, map_zero _⟩
    add_mem' := fun hx hy => by
      filter_upwards [hx,hy] with n hn hn'
      exact ⟨add_mem hn.1 hn'.1, by rw [Prod.fst_add, map_add, hn.2, hn'.2]; rfl⟩
    smul_mem' := fun c _ hx => by
      filter_upwards [hx] with n hn
      exact ⟨(F n).smul_mem c hn.1, by rw [Prod.smul_fst, map_smul, hn.2]; rfl⟩ }
  let f := (LinearMap.fst K A K).comp M.subtype
  let g := (LinearMap.snd K A K).comp M.subtype
  have incl n (h : P n) x (hx : x ∈ F n) : (x,L n x) ∈ M :=
    (eventually_ge_atTop n).mono (stable n h x hx)
  have df : DenseRange f := by
    refine dense (LinearMap.range f).topologicalClosure isClosed_closure ?_
    intro n h x hx
    exact subset_closure (s := Set.range f) ⟨⟨_,incl n h x hx⟩, rfl⟩
  have b (z : M) : ‖g z‖ ≤ 1 * ‖f z‖ := by
    obtain ⟨n,h,m,e⟩ := (hp.and z.property).exists
    rw [one_mul]
    exact (congrArg norm e).symm.trans_le (bound n h _ m)
  refine ⟨g.extendOfNorm f, fun x => ?_, fun n h x hx => ?_⟩
  · simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le df _ b x
  · exact LinearMap.extendOfNorm_eq df ⟨_, b⟩ ⟨_, incl n h x hx⟩

private theorem moment_gal (h : Ready p J n) (i : ℤ)
    (g : Gp p) (k : ℕ) (hg : chiQp p g = k) :
    chiQp p g * moment p J n (gal g (mon p J n i * (1 + X p J n))) =
      moment p J n (mon p J n i * (1 + X p J n)) := by
  let u := Units.map (gal g).toMonoidHom (U p J n)
  have hu : u.val = gal g (X p J n) := by rw [← U_eq h]; rfl
  have he (i : ℤ) : gal g (mon p J n i) = pw u i :=
    map_unit_pow (gal g).toMonoidHom _ _ rfl _
  rw [moment_mon h, hg, map_mul, map_add, map_one, he, ← hu]
  have q := (moment_good h).2.2 u (fun i => by rw [← he]; exact gal_mem h g (mon_mem n i)) k 1
    (by rw [hu, U_eq h, ← gal_X g k hg, map_add, map_one]) (k:K)⁻¹
  refine (q ?_ i).trans (by rw [Nat.cast_one])
  have k1 : ‖(k : K)‖ = 1 := by rw [← hg, chiQp_apply]; exact PadicInt.norm_units _
  have k0 : (k:K) ≠ 0 := norm_ne_zero_iff.mp (by simp [k1])
  rw [norm_sub_rev, ← one_mul ‖_‖, ← k1, ← norm_smul, smul_sub, smul_inv_smul₀ k0, hu, gal_X_eq g k hg]
  rw [Nat.cast_smul_eq_nsmul,nsmul_one,k1]
  exact pow_error h k

public theorem exists_r (p : Nat.Primes) (J : Band) :
    ∃ r : S p J →L[ℚ_[p]] ℚ_[p],
      (∀ x, ‖r x‖ ≤ ‖x‖) ∧
      (∀ {n}, Ready p J n → ∀ i,
        r (mon p J n i * (1 + X p J n)) = if i = -1 then 1 else 0) ∧
      (∀ g x, chiQp p g * r (gal g x) = r x) := by
  obtain ⟨r,nr,hr⟩ := glue (fun n => (level p J n).toSubmodule) (moment p J)
    (Ready p J) (Ready.eventually_ready p J)
    (fun n h => (moment_good h).2.1)
    (fun _ h _ m _ e => ⟨level_mono h e m, moment_later h m e⟩)
    (fun H cl incl => dense_test H cl ((Ready.eventually_ready p J).mono fun n h i => incl n h (mon_mem n i)))
  have m {n} (h : Ready p J n) (i) :
      mon p J n i * (1 + X p J n) ∈ level p J n :=
    mul_mem (mon_mem n i) (add_mem (one_mem _) (X_mem h))
  refine ⟨r,nr, fun h i => (hr _ h _ (m h i)).trans (moment_mon h i), ?_⟩
  intro g
  refine indY (P := fun x : S p J => chiQp p g * r (gal g x) = r x) (isClosed_eq
    ((continuous_const (y := chiQp p g)).mul (r.continuous.comp (continuous_gal_right (J := J) g))) r.continuous) ?_ ?_ ?_
  · filter_upwards [Ready.eventually_ready p J] with n h i
    let z := mon p J n i * (1 + X p J n)
    have ca := (continuous_gal (p := p) (J := J)).comp (f := fun a => (a,z)) (continuous_id.prodMk continuous_const)
    have cl : IsClosed {a | chiQp p a * r (gal a z) = r z} :=
      isClosed_eq ((continuous_chiQp p).mul (r.continuous.comp (show Continuous (fun a => gal a z) from ca))) continuous_const
    change g ∈ {a | chiQp p a * r (gal a z) = r z}
    refine closure_minimal (s := {g : Gp p | ∃ k : ℕ, chiQp p g = k}) ?_ cl (chiNat_dense p g)
    rintro a ⟨k,hk⟩
    change chiQp p a * r (gal a z) = r z
    rw [hr n h _ (gal_mem h a (m h i)), hr n h z (m h i)]
    exact moment_gal h i a k hk
  · intro x y hx hy; rw [map_add,map_add,map_add,mul_add,hx,hy]
  · intro a x hx; rw [map_smul,map_smul,map_smul,mul_smul_comm,hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.ResImpl
