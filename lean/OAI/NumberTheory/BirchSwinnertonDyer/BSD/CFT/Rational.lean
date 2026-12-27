module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Basic

/-! The basic additive character for rational adeles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Filter Topology

/-- Local additive characters. -/
structure Phases (K : Type) [Field K] [NumberField K] [Places K] where
  ψ (v : Place K) : AddChar v.Completion ℂ
  cont : ∀ v, Continuous (ψ v)
  norm : ∀ v x, ‖ψ v x‖ = 1
  small : ∀ w : FPlace K, ∀ x : w.Completion, ‖x‖ ≤ 1 → ψ (.finite w) x = 1

namespace Phases

variable {K : Type} [Field K] [NumberField K] [Places K] (P : Phases K)

lemma tail : ∀ᶠ v in cofinite, ∀ x ∈ O v, P.ψ v x = 1 :=
  Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w x => P.small w x)

lemma fs (x : Ade K) : Function.HasFiniteMulSupport (fun v => P.ψ v (x v)) := by
  change ∀ᶠ v in cofinite, _
  filter_upwards [P.tail,x.2] with v hv hx
  exact hv _ hx

def e : AddChar (Ade K) ℂ where
  toFun x := ∏ᶠ v, P.ψ v (x v)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [RestrictedProduct.add_apply,AddChar.map_add_eq_mul]
    exact finprod_mul_distrib (P.fs _) (P.fs _)

lemma continuous : Continuous P.e := RP.continuous_finprod O_open P.tail P.cont

lemma norm_e (x : Ade K) : ‖P.e x‖ = 1 := by
  have h : (Function.mulSupport (fun v => P.ψ v (x v))).Finite := P.fs x
  change ‖∏ᶠ v, P.ψ v (x v)‖ = 1
  rw [finprod_eq_prod_of_mulSupport_subset (s:=h.toFinset) _ (by simp)]
  simp [norm_prod,P.norm]

def Exact : Prop :=
  ∀ x, (∀ y, P.e (x * diag K y) = 1) ↔ ∃ z, x = diag K z

end Phases

open Complex (I)

def wave (r : ℝ) : ℂ := Complex.exp (r * (2 * Real.pi * I))

lemma wave_add (r s : ℝ) : wave (r+s) = wave r * wave s := by
  simp [wave,add_mul,Complex.exp_add]

lemma norm_wave (r : ℝ) : ‖wave r‖ = 1 := by simp [wave, Complex.norm_exp]

lemma wave_one (r : ℝ) : wave r = 1 ↔ ∃ z : ℤ, r = z := by
  have h : (2 * Real.pi * I) ≠ 0 := by
    have := Real.pi_pos.ne'
    simp [this]
  rw [wave,Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  rw [mul_left_inj' h]
  norm_cast

namespace Rational

lemma integral (x : ℚ) (h : ∀ p : Nat.Primes, ‖(x : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, x = z := by
  refine ⟨x.num, Eq.symm ((Rat.den_eq_one_iff x).mp ?_)⟩
  by_contra ne
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
  have : Fact p.Prime := ⟨hp⟩
  have m : (x : ℚ_[p]) * x.den = x.num := by exact_mod_cast Rat.mul_den_eq_num x
  have a : (p:ℤ) ∣ x.num := by
    rw [← Padic.norm_intCast_lt_one_iff,← m,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h ⟨p,hp⟩)).trans_lt
      (Padic.norm_natCast_lt_one_iff.mpr d)
  have e : p ∣ x.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr a
  have := Nat.dvd_gcd e d
  rw [x.reduced] at this
  exact hp.not_dvd_one this

private lemma small_sub {p : Nat.Primes} {x y : ℚ_[p]} (h : ‖x‖ ≤ 1) (j : ‖y‖ ≤ 1) :
    ‖x-y‖ ≤ 1 := (localSubring _).sub_mem h j

private lemma small_add {p : Nat.Primes} {x y : ℚ_[p]} (h : ‖x‖ ≤ 1) (j : ‖y‖ ≤ 1) :
    ‖x+y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h j)

lemma cross {p q : Nat.Primes} (h : q ≠ p) :
    ‖(p.val : ℚ_[q])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr (q.prop.coprime_iff_not_dvd.mpr fun d =>
    h (Subtype.ext (((Nat.dvd_prime p.prop).mp d).resolve_left q.prop.ne_one)))

lemma decay (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (p.val : ℚ_[p]) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (Padic.norm_natCast_lt_one_iff.mpr dvd_rfl)

def Fits (p : Nat.Primes) (x : ℚ_[p]) (y : ℚ) :=
  ‖x-y‖ ≤ 1 ∧ ∀ q : Nat.Primes, q ≠ p → ‖(y : ℚ_[q])‖ ≤ 1

lemma fits (p : Nat.Primes) (x : ℚ_[p]) : ∃ y, Fits p x y := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ‖x * (p.val : ℚ_[p]) ^ n‖ ≤ 1 :=
    (((decay p).const_mul x).norm.eventually (ge_mem_nhds (by simp))).exists
  let a : ℤ_[p] := ⟨_,hn⟩
  have h : (p.val : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
  obtain ⟨z,hz⟩ := Metric.denseRange_iff.mp PadicInt.denseRange_intCast a _
    (norm_pos_iff.mpr h)
  rw [dist_eq_norm, PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_intCast] at hz
  refine ⟨z / (p.val:ℚ)^n, ?_, fun q hq => ?_⟩
  · push_cast
    rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr h), ← norm_mul,
      sub_mul, div_mul_cancel₀ _ h,one_mul]
    exact hz.le
  · push_cast
    rw [norm_div,norm_pow,cross hq,one_pow,div_one]
    exact Padic.norm_int_le_one _

lemma wave_fits {p : Nat.Primes} {x : ℚ_[p]} {y z} (h : Fits p x y) (j : Fits p x z) :
    wave (-y) = wave (-z) := by
  obtain ⟨a,e⟩ := integral (z-y) (by
    intro q; push_cast
    by_cases b : q = p
    · subst q
      simpa using small_sub h.1 j.1
    · exact small_sub (j.2 q b) (h.2 q b))
  have e' : (z:ℝ) - y = a := by exact_mod_cast e
  rw [show -(y:ℝ) = -z+a by linarith, wave_add,(wave_one _).mpr ⟨a,rfl⟩,mul_one]

def pulse (p : Nat.Primes) : AddChar ℚ_[p] ℂ where
  toFun x := wave (-(fits p x).choose)
  map_zero_eq_one' := by
    rw [wave_fits (fits ..).choose_spec (z:=0) (by simp [Fits])]
    simp [wave]
  map_add_eq_mul' x y := by
    rw [wave_fits (fits ..).choose_spec (z:=(fits p x).choose + (fits p y).choose)]
    · rw [Rat.cast_add, neg_add, wave_add]
    · constructor
      · rw [Rat.cast_add, add_sub_add_comm]
        exact small_add (fits ..).choose_spec.1 (fits ..).choose_spec.1
      · intro q h; rw [Rat.cast_add]
        exact small_add ((fits p x).choose_spec.2 q h) ((fits p y).choose_spec.2 q h)

lemma pulse_eq {p : Nat.Primes} {x : ℚ_[p]} {y} (h : Fits p x y) :
    pulse p x = wave (-y) := wave_fits (fits ..).choose_spec h

lemma pulse_one (p : Nat.Primes) (x : ℚ_[p]) : pulse p x = 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · obtain ⟨y,h⟩ := fits p x
    rw [pulse_eq h, wave_one]
    rintro ⟨z,e⟩
    have : y = -z := by exact_mod_cast neg_eq_iff_eq_neg.mp e
    subst y
    exact (by simpa using small_add h.1 (show ‖((-z:ℚ):ℚ_[p])‖ ≤ 1 by
      simpa using Padic.norm_int_le_one (p:=p.val) z))
  · intro h
    rw [pulse_eq (y:=0) (by simp [Fits,h])]
    simp [wave]

lemma pulse_cont (p : Nat.Primes) : Continuous (pulse p) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  conv_rhs => rw [← sub_add_cancel y x, AddChar.map_add_eq_mul, (pulse_one ..).mpr hy, one_mul]

def arch : AddChar ℝ ℂ := ⟨wave,by simp [wave],wave_add⟩

def standard : Phases ℚ where
  ψ v := match v with
    | .finite w => pulse w
    | .infinite _ => arch
  cont v := by
    cases v with
    | finite w => exact pulse_cont w
    | infinite => exact show Continuous wave by unfold wave; fun_prop
  norm v := by
    cases v with
    | finite w => exact fun x => norm_wave (-(fits w x).choose)
    | infinite => exact norm_wave
  small w x := (pulse_one w x).mpr

abbrev Fin (x : Ade ℚ) (p : Nat.Primes) : ℚ_[p] := x (.finite (ratPlace p))
abbrev Inf (x : Ade ℚ) : ℝ := x (.infinite ratInf)

lemma eval (x : Ade ℚ) :
    standard.e x = (∏ᶠ p, pulse p (Fin x p)) * wave (Inf x) := by
  refine (Place.finprod_split _ (standard.fs x)).trans ?_
  congr 1
  exact finprod_eq_single (fun j : IPlace ℚ => standard.ψ _ (x (.infinite j))) ratInf (fun j h => (h (Subsingleton.elim ..)).elim)

def Integral (x : Ade ℚ) := ∀ p, ‖Fin x p‖ ≤ 1

lemma e_integral {x : Ade ℚ} (h : Integral x) : standard.e x = wave (Inf x) := by
  rw [eval, finprod_eq_one_of_forall_eq_one (fun p => (pulse_one ..).mpr (h p)), one_mul]

private lemma fundamental (x : Ade ℚ) :
    ∃ y, Integral (x - diag ℚ y) ∧ standard.e (diag ℚ y) = 1 := by
  have s : {p | ¬ ‖Fin x p‖ ≤ 1}.Finite := Place.eventually_cofinite_iff.mp x.2
  suffices ∀ (S : Finset Nat.Primes) (a : Ade ℚ),
      (∀ p ∉ S, ‖Fin a p‖ ≤ 1) → ∃ y, Integral (a - diag ℚ y) ∧ standard.e (diag ℚ y) = 1 from
    this s.toFinset x fun p h => by simpa using h
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro a h
    exact ⟨0, by simpa [Integral] using h, by simp⟩
  | @insert p S _ ih =>
    intro a h
    obtain ⟨y,hy⟩ := fits p (Fin a p)
    obtain ⟨z,hz,e⟩ := ih (a - diag ℚ y) fun q hq => by
      by_cases b : q = p
      · subst q; exact hy.1
      · exact small_sub (h q (by simp [b,hq])) (hy.2 q b)
    refine ⟨y+z, ?_, ?_⟩
    · rwa [map_add, ← sub_sub]
    rw [map_add, AddChar.map_add_eq_mul,e,mul_one,eval,
      finprod_eq_single (fun p => pulse p (Fin (diag ℚ y) p)) p (fun q b => (pulse_one ..).mpr (hy.2 q b))]
    have k : Fits p (y : ℚ_[p]) y := ⟨by simp,hy.2⟩
    change pulse p y * wave y = 1
    rw [pulse_eq k, ← wave_add,neg_add_cancel]
    simp [wave]

lemma e_diag (x : ℚ) : standard.e (diag ℚ x) = 1 := by
  obtain ⟨y,h,e⟩ := fundamental (diag ℚ x)
  rw [← map_sub] at h
  obtain ⟨a,b⟩ := integral (x-y) h
  rw [← sub_add_cancel x y, map_add, AddChar.map_add_eq_mul,e,mul_one,e_integral h]
  exact (wave_one (↑(x-y:ℚ))).mpr ⟨a,by exact_mod_cast b⟩

lemma bounded (x : Ade ℚ) :
    ∃ y, Integral (x - diag ℚ y) ∧ Inf (x - diag ℚ y) ∈ Set.Ico 0 1 := by
  obtain ⟨y,h,_⟩ := fundamental x
  let z := Inf (x - diag ℚ y)
  refine ⟨y + ⌊z⌋, ?_⟩
  rw [map_add, ← sub_sub]
  refine ⟨fun p => small_sub (h p) ?_, ?_⟩
  · change ‖((⌊z⌋:ℚ):ℚ_[p])‖ ≤ 1
    rw [Rat.cast_intCast]
    exact Padic.norm_int_le_one _
  · change z - ((⌊z⌋:ℚ):ℝ) ∈ _
    rw [Rat.cast_intCast]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

instance : CompactSpace (AQ ℚ) := by
  let B (v : Place ℚ) := Metric.closedBall (0 : v.Completion) 1
  have K : IsCompact (RP.box B : Set (Ade ℚ)) :=
    RP.isCompact_box O_open (fun _ => isCompact_closedBall _ _)
      (Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w => (O_finite w).ge))
  refine ⟨(K.image open_qa.continuous).of_isClosed_subset isClosed_univ (fun z _ => ?_)⟩
  obtain ⟨x,rfl⟩ := open_qa.surjective z
  obtain ⟨y,hy,l,u⟩ := bounded x
  refine ⟨_, fun v => ?_, show qa (x - diag ℚ y) = qa x by rw [map_sub,qa_zero,sub_zero]⟩
  unfold B; rw [Metric.mem_closedBall,dist_zero_right]
  cases v with
  | finite p => exact hy p
  | infinite w =>
    rw [Subsingleton.elim w ratInf]
    exact (Real.norm_of_nonneg l).trans_le u.le

private lemma all_zero {x : Ade ℚ} (h : Integral x) (l : Inf x ∈ Set.Ico 0 1)
    (a : ∀ y, standard.e (x * diag ℚ y) = 1) : x = 0 := by
  have i : Inf x = 0 := by
    have := a 1
    rw [map_one,mul_one,e_integral h,wave_one] at this
    obtain ⟨z,hz⟩ := this
    obtain ⟨lo,hi⟩ := l
    rw [hz] at lo hi ⊢
    norm_cast at lo hi ⊢
    omega
  have f (p : Nat.Primes) (n : ℕ) : ‖Fin x p‖ ≤ ‖(p.val : ℚ_[p]) ^ n‖ := by
    let y := ((p.val : ℚ)^n)⁻¹
    have e := a y
    have : Inf (x * diag ℚ y) = 0 := show Inf x * y = 0 by rw [i,zero_mul]
    rw [eval,this,show wave 0 = 1 by simp [wave],mul_one,finprod_eq_single _ p] at e
    · rw [pulse_one] at e
      change ‖Fin x p * y‖ ≤ 1 at e
      simp only [y,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast, norm_mul,norm_inv] at e
      have nz : (p.val : ℚ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
      simpa using (mul_inv_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero n nz))).mp e
    · intro q b
      rw [pulse_one]
      change ‖Fin x q * y‖ ≤ 1
      simpa [y,norm_mul,norm_pow,cross b] using h q
  apply Subtype.ext; funext v
  cases v with
  | infinite w =>
    rw [Subsingleton.elim w ratInf]
    exact i
  | finite p =>
    have := ge_of_tendsto' (decay p).norm (f p)
    exact show Fin x p = 0 by simpa using this

lemma exact_standard : standard.Exact := by
  intro x
  constructor
  · intro h
    obtain ⟨y,hy,l⟩ := bounded x
    refine ⟨y, sub_eq_zero.mp (all_zero hy l (fun z => ?_))⟩
    rw [sub_mul,← map_mul,AddChar.map_sub_eq_div,h,e_diag,div_one]
  · rintro ⟨y,rfl⟩ z
    rw [← map_mul,e_diag]

end Rational
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
