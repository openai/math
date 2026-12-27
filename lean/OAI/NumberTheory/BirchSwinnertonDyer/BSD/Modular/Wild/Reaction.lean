module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Transfer

/-!
# The lower-unipotent test

Compare the wild level at q of two systems via their response to the sum
of q lower unipotents, sufficiently divisible away from q. Transfer by
q-expansion principle after congruence. The test survives periodic depletion
even at q (taking period of q-exponent at most one), provided the initial
forms have enough nebentype invariance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild

open Common.Hodge Auto UpperHalfPlane Filter CongruenceSubgroup
open scoped ModularForm MatrixGroups

variable {q : Nat.Primes} {t : ℕ}

/-- Sufficient divisibility, prescribed q-exponent. -/
def test (q : Nat.Primes) (t : ℕ) : Filter ℕ where
  sets := {s | ∃ d : ℕ, d ≠ 0 ∧ d.factorization q ≤ t ∧
    ∀ m : ℕ, m ≠ 0 → m.factorization q = t → d ∣ m → m ∈ s}
  univ_sets := ⟨1, one_ne_zero, by simp, fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨d,n,h,e⟩ le
    exact ⟨d,n,h,fun _ a b c => le (e _ a b c)⟩

  inter_sets := by
    rintro _ _ ⟨d,n,h,e⟩ ⟨d',n',h',e'⟩
    refine ⟨d.lcm d',by simp [n,n'],?_,fun m a b c => ⟨e m a b ((Nat.dvd_lcm_left ..).trans c),
      e' m a b ((Nat.dvd_lcm_right ..).trans c)⟩⟩
    rw [Nat.factorization_lcm n n',Finsupp.sup_apply]
    exact sup_le h h'

instance : (test q t).NeBot := by
  constructor
  rw [Ne, ← empty_mem_iff_bot]
  rintro ⟨d,n,h,e⟩
  exact e (d*q.val^(t-d.factorization q)) (by have := q.prop.pos; positivity)
    (by
      rw [Nat.factorization_mul n (pow_ne_zero _ q.prop.ne_zero)]
      simp [Nat.factorization_pow,q.prop.factorization,Nat.add_sub_of_le h])
    (dvd_mul_right ..)

lemma test_spec (q t) :
    ∀ᶠ m in test q t, m ≠ 0 ∧ m.factorization q = t :=
  ⟨1,one_ne_zero,by simp,fun _ n h _ => ⟨n,h⟩⟩

lemma test_dvd {d : ℕ} (n : d ≠ 0) (h : d.factorization q ≤ t) :
    ∀ᶠ m in test q t, d ∣ m :=
  ⟨d,n,h,fun _ _ _ e => e⟩


private lemma test_high {N : ℕ} (n : N ≠ 0) (h : N.factorization q = t+1) :
    q.val ∣ N ∧ ∀ᶠ m in test q t, ∃ j : ℕ, (j : ZMod q) ≠ 0 ∧ m = j * (N/q) := by
  have hd : q.val ∣ N := by
    by_contra hn
    rw [(Nat.factorization_eq_zero_iff ..).mpr (.inr (.inl hn))] at h
    omega
  have e : (N/q).factorization q = t := by
    simp [Nat.factorization_div hd,q.prop.factorization,h]
  have n' : N/q ≠ 0 := by
    intro z
    apply n
    rw [← Nat.mul_div_cancel' hd,z,mul_zero]
  refine ⟨hd,?_⟩
  filter_upwards [test_spec q t,test_dvd n' e.le] with m spec dvd
  obtain ⟨j,rfl⟩ := dvd
  refine ⟨j,fun z => ?_,mul_comm ..⟩
  have hn := right_ne_zero_of_mul spec.1
  have v := spec.2
  rw [Nat.factorization_mul n' hn,Finsupp.add_apply,e] at v
  have := q.prop.factorization_pos_of_dvd hn ((CharP.cast_eq_zero_iff _ q.val _).mp z)
  omega

lemma test_dvd_mul {N : ℕ} (n : N ≠ 0) (h : N.factorization q ≤ t+1) :
    ∀ᶠ m in test q t, N ∣ q.val * m := by
  rcases lt_or_eq_of_le h with h|h
  · exact (test_dvd n (Nat.le_of_lt_succ h)).mono fun _ h => dvd_mul_of_dvd_right h _
  obtain ⟨hd,e⟩ := test_high n h
  filter_upwards [e] with m hm
  obtain ⟨j,-,rfl⟩ := hm
  rw [mul_left_comm,Nat.mul_div_cancel' hd]
  exact dvd_mul_left ..


def lo (m : ℕ) (i : ZMod q) : SL(2,ℤ) :=
  ⟨!![1,0;i.val * (m:ℤ),1], by simp [Matrix.det_fin_two]⟩

lemma lo_mem (m : ℕ) (i : ZMod q) {L} (h : L ∣ m) : lo m i ∈ Γ(L) := by
  have : (m : ZMod L) = 0 := (CharP.cast_eq_zero_iff ..).mpr h
  simp [Gamma_mem,lo,this]

lemma lo_int (m : ℕ) (i : ZMod q) :
    GQ.int (lo m i) = GQ.lower (i.val * (m:ℚ)) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lo]

def testSum (q : Nat.Primes) (k : ℤ) (m : ℕ) : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
  ∑ i : ZMod q, GQ.slashLinear k (GQ.int (lo m i))

lemma testSum_apply (q k m f) :
    testSum q k m f = ∑ i : ZMod q, f ∣[k] lo m i := by
  simp [testSum, GQ.slash_int]

/-- Response characteristic of wild exponent `max 2 e`. -/
def Response (q : Nat.Primes) (e : ℕ) (k : ℤ) (f : ℍ → ℂ) :=
  ∀ t : ℕ, 2 ≤ t → e ≤ t+1 →
    ∀ᶠ m in test q t, testSum q k m f = (if e ≤ t then (q.val:ℂ) else 0) • f

def Sound (q : Nat.Primes) (e : ℕ) (k : ℤ) (a : ℕ → ℂ) :=
  ∃ f L, L ≠ 0 ∧ IsForm (Gamma L) k f ∧ QSeries 1 f a ∧ Response q e k f


variable {p : Nat.Primes} {a b : ℕ → ℂ} {f g : ℍ → ℂ}
variable {e d N M D : ℕ} {k l : ℤ}

private lemma Sound.compare_lt (hq : p ≠ q) (σ : ℂ →+* Cp p)
    (ha : Sound q e 2 a) (hb : Sound q d 2 b)
    (he : max 2 e < max 2 d)
    (h1 : ‖σ (a 1)‖ = 1)
    {r : ℝ} (hr : r < 1) (hc : ∀ n, ‖σ (a n - b n)‖ ≤ r) : False := by
  obtain ⟨f,K,nk,hf,ha,rf⟩ := ha
  obtain ⟨g,L,nl,hg,hb,rg⟩ := hb
  have : NeZero (K*L) := ⟨mul_ne_zero nk nl⟩
  have hs := (hf.mono (gamma_mono (dvd_mul_right K L))).sub (hg.mono (gamma_mono (dvd_mul_left ..)))
  have hp : p.val ≠ q.val := fun h => hq (Subtype.ext h)
  let s := (K*L).factorization p
  let t := d-1
  have ht : e ≤ t := by unfold t; omega
  have hut : ¬ d ≤ t := by unfold t; omega
  have ht2 : 2 ≤ t := by unfold t; omega
  have dvd : ∀ᶠ m in test q t, p.val^s ∣ m := test_dvd (pow_ne_zero _ p.prop.ne_zero)
    (by simp [Nat.factorization_pow,p.prop.factorization,hp.symm])
  obtain ⟨m,hm,r₁,r₂⟩ := (dvd.and ((rf t ht2 (by omega)).and (rg t ht2 (by unfold t; omega)))).exists

  have ts : QSeries 1 (testSum q 2 m (f-g)) ((q.val:ℂ) • a) := by
    rw [map_sub,r₁,r₂,_root_.ite_eq_left ht,_root_.ite_eq_right hut,zero_smul,sub_zero]
    exact ha.smul _
  rw [testSum_apply] at ts
  have h := hs.sum_transfer σ (ha.sub hb) hc (lo m) (fun i => lo_mem m i hm) ts 1
  have hq' : ‖(q.val : Cp p)‖ = 1 := by
    simpa using (norm_algebraMap (Cp p) (q.val : ℚ_[p])).trans (by
      rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop q.prop).mpr hp),
        norm_one,one_mul])
  rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul,map_natCast,hq',h1,one_mul] at h
  exact hr.not_ge h

lemma Sound.compare (hq : p ≠ q) (σ : ℂ →+* Cp p)
    (ha : Sound q e 2 a) (hb : Sound q d 2 b)
    (h1 : ‖σ (a 1)‖ = 1)
    {r : ℝ} (hr : r < 1) (hc : ∀ n, ‖σ (a n - b n)‖ ≤ r) :
    max 2 e = max 2 d := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact Sound.compare_lt hq σ ha hb h h1 hr hc
  apply Sound.compare_lt hq σ hb ha h _ hr
  · intro n
    rw [← neg_sub,map_neg,norm_neg]
    exact hc n
  · have hu := (hc 1).trans_lt hr
    rw [map_sub,sub_eq_add_neg,← h1] at hu
    have := IsUltrametricDist.norm_eq_of_add_norm_lt_max (hu.trans_le (le_max_left ..))
    rw [h1,norm_neg] at this
    exact this.symm


lemma Sound.raise (ha : Sound q e k a) (hb : IsForm (Gamma M) l g)
    (hm : M ≠ 0) (hm' : M.factorization q ≤ 2)
    (h : QSeries 1 g b) :
    Sound q e (k+l) (fun n => ∑ x ∈ Finset.antidiagonal n, a x.1 * b x.2) := by
  obtain ⟨f,L,n,H,Hq,R⟩ := ha
  refine ⟨f*g,L*M,mul_ne_zero n hm,(H.mono (gamma_mono (dvd_mul_right ..))).mul
    (hb.mono (gamma_mono (dvd_mul_left ..))),Hq.mul h,fun t ht he => ?_⟩
  filter_upwards [R t ht he,test_dvd hm (hm'.trans ht)] with m r d
  rw [testSum_apply,← smul_mul_assoc,← r,testSum_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ModularForm.mul_slash_SL2,hb.invariant _ (lo_mem _ _ d)]


section prepared

variable [NeZero N] [NeZero M]

structure Prepared (q : Nat.Primes) (N M : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  mild : M.factorization q ≤ 1
  form : IsForm (Gamma0 N ⊓ Gamma1 M) k f
  lower (x : ℤ) : f ∣[k] GQ.lower (x * (N:ℚ)) = f
  trace : 2 < N.factorization q → testSum q k (N/q) f = 0


omit [NeZero N] in
lemma Prepared.trivial (hf : IsForm (Gamma0 N) k f)
    (h : 2 < N.factorization q →
      ∑ i : ZMod q, f ∣[k] GQ.lower (i.val * ((N / q : ℕ) : ℚ)) = 0) :
    Prepared q N 1 k f where
  mild := by simp
  form := hf.mono inf_le_left
  lower x := by
    let γ : SL(2,ℤ) := ⟨!![1,0;x*N,1],by simp [Matrix.det_fin_two]⟩
    have e : GQ.int γ = GQ.lower (x * (N:ℚ)) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [γ]
    rw [← e,GQ.slash_int,hf.invariant _ (by simp [Gamma0_mem,γ])]
  trace ht := by
    simpa [testSum,lo_int] using h ht

variable (hf : Prepared q N M k f)
include hf

omit [NeZero M] in
lemma response : Response q (N.factorization q) k f := by
  intro t ht he
  rcases lt_or_eq_of_le he with h|h
  · have u := Nat.le_of_lt_succ h
    filter_upwards [test_dvd (NeZero.ne N) u]
    rintro m ⟨j,rfl⟩
    have hh (i : ZMod q) :
        f ∣[k] GQ.int (lo (N*j) i) = f := by
      rw [lo_int,show (i.val:ℚ)*(N*j:ℕ) = ((i.val*j:ℤ):ℚ)*N by push_cast; ring,
        hf.lower]
    rw [_root_.ite_eq_left u,Nat.cast_smul_eq_nsmul]
    simp [testSum,hh]

  obtain ⟨hd,e⟩ := test_high (NeZero.ne N) h
  filter_upwards [e]
  rintro m ⟨j,hj,rfl⟩
  rw [_root_.ite_eq_right (by omega),zero_smul,← hf.trace (by omega)]
  simp only [testSum,LinearMap.sum_apply,GQ.slashLinear_apply,lo_int]
  let u := (Units.mk0 (j : ZMod q) hj).mulLeft
  refine Fintype.sum_equiv u _ _ fun i => ?_
  have d : (q.val:ℤ) ∣ (j:ℤ) * i.val - (u i).val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [sub_eq_zero]; rfl)
  obtain ⟨x,hx⟩ := d
  have ee : i.val * ((j*(N/q):ℕ):ℚ) = x * N + (u i).val * ((N/q:ℕ):ℚ) := by
    have t := congrArg (Int.cast : ℤ → ℚ) hx
    have v := congrArg (Nat.cast : ℕ → ℚ) (Nat.mul_div_cancel' hd)
    push_cast at t v ⊢
    linear_combination ((N/q:ℕ):ℚ) * t + (x:ℚ) * v
  rw [ee,GQ.lower_add,SlashAction.slash_mul,hf.lower]


variable [NeZero D]

omit [NeZero N] [NeZero M] in
private lemma commute {b : ℤ}
    (d : (D:ℤ)^2 ∣ b) (dm : (D:ℤ)*M ∣ b)
    (dq : (D:ℤ)*q.val ∣ b) (dn : (N:ℤ) ∣ q.val * b) (x : ℤ) :
    f ∣[k] (GQ.upper (x / (D:ℚ)) * GQ.lower b) =
      f ∣[k] (GQ.lower b * GQ.upper (x / (D:ℚ))) := by
  obtain ⟨s,hs⟩ := d
  let y := (D:ℤ) * s
  have dnz : (D:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have e : b = D*y := by rw [hs]; unfold y; ring
  rw [e,mul_dvd_mul_iff_left dnz] at dm dq
  let γ : SL(2,ℤ) := ⟨!![1+x*y+(x*y)^2,-s*x^2;b*y*x,1-x*y],by
    simp [Matrix.det_fin_two,y,hs]
    ring⟩
  have hg : γ ∈ Gamma0 N ⊓ Gamma1 M := by
    rw [Subgroup.mem_inf]
    constructor
    · rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (dn.trans (by rw [mul_comm _ b]; exact mul_dvd_mul_left _ dq)) _
    · have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dm
      simp [Gamma1_mem,γ,hy]

  have rel : GQ.upper (x / (D:ℚ)) * GQ.lower b =
      GQ.int γ * (GQ.lower b * GQ.upper (x / (D:ℚ))) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [GQ.mul_apply,γ,y,hs] <;>
      field_simp [NeZero.ne D] <;> ring
  rw [rel, SlashAction.slash_mul,GQ.slash_int,hf.form.invariant γ hg]

private lemma translate (hD : D.factorization q ≤ 1) (x : ℤ) :
    Response q (N.factorization q) k (f ∣[k] GQ.upper (x / (D:ℚ))) := by
  intro t ht he
  have d := NeZero.ne D
  have hh := hf.mild
  filter_upwards [response hf t ht he,test_dvd_mul (NeZero.ne N) he,
    test_dvd (pow_ne_zero 2 d) (q:=q) (t:=t)
      (by simp [Nat.factorization_pow]; omega),
    test_dvd (mul_ne_zero d (NeZero.ne M)) (q:=q) (t:=t)
      (by simp [Nat.factorization_mul d (NeZero.ne M)]; omega),
    test_dvd (mul_ne_zero d q.prop.ne_zero) (q:=q) (t:=t)
      (by simp [Nat.factorization_mul d q.prop.ne_zero,q.prop.factorization]; omega)] with
    m r n d₂ dm dq
  rw [← GQ.smul_slash, ← r]
  simp only [testSum,LinearMap.sum_apply,GQ.slashLinear_apply,lo_int,SlashAction.sum_slash,
    ← SlashAction.slash_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← show ((i.val * m : ℤ):ℚ) = i.val*(m:ℚ) by simp]
  apply commute hf
  case dn => rw [mul_left_comm]; exact_mod_cast dvd_mul_of_dvd_right n i.val
  all_goals apply dvd_mul_of_dvd_right; norm_cast


omit hf in
private lemma Response.smul (h : Response q e k f) (c : ℂ) : Response q e k (c • f) := by
  intro t ht he
  filter_upwards [h t ht he] with m r
  rw [map_smul,r,smul_comm]

omit hf in
private lemma Response.sum {ι : Type*} [Fintype ι] {F : ι → ℍ → ℂ}
    (h : ∀ i, Response q e k (F i)) :
    Response q e k (∑ i, F i) := by
  intro t ht he
  filter_upwards [eventually_all.mpr (fun i => h i t ht he)] with m r
  rw [map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => r i

lemma Prepared.modify (ha : QSeries 1 f a) (hD : D.factorization q ≤ 1)
    (u : ZMod D → ℂ) :
    Sound q (N.factorization q) k (fun n => u n * a n) := by
  have h₀ : IsForm (Gamma1 (N*M)) k f :=
    hf.form.mono (le_inf
      ((gamma1_mono (dvd_mul_right ..)).trans (Gamma1_in_Gamma0 _))
      (gamma1_mono (dvd_mul_left ..)))
  refine ⟨∑ r, u r • slice 1 r f, N*M*D^2, by simp [NeZero.ne],
    (IsForm.sum (fun r _ => (h₀.slice r).smul (u r))).mono (gamma_le_gamma1 _), ?_,?_⟩
  · convert QSeries.sum (fun r _ => (ha.slice one_ne_zero r).smul (u r)) using 1
    funext n
    simp [Finset.sum_apply]
  · exact Response.sum fun r => (Response.smul (Response.sum
      (fun x => Response.smul (by
        simpa only [GQ.slash_upper, Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,one_mul]
          using translate hf hD x.val) _)) _).smul _

end prepared

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild
