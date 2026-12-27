module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Recurrence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Template


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

variable {P K : Type} [Field K]

open NumberField

lemma rounded (K : Type) [Field K] [NumberField K] :
    ∃ A, 1 ≤ A ∧ ∀ s : K, ∃ z, IsIntegral ℤ z ∧ ∀ σ : K →+* ℂ, ‖σ (s-z)‖ ≤ A := by
  let f := integralBasis K
  have whole i : IsIntegral ℤ (f i) := by
    rw [show f = integralBasis K from rfl, integralBasis_apply]
    exact (RingOfIntegers.basis K i).property
  obtain ⟨b,hb,h⟩ := small_some f
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  refine ⟨max 1 (Fintype.card I*b), le_max_left .., fun s ↦ ?_⟩
  refine ⟨∑ i, (⌊f.repr s i⌋ : K) * f i, IsIntegral.sum _ (fun _ _ ↦
    (isIntegral_intCast (R := ℤ) _).mul (whole _)), fun σ ↦ ?_⟩
  nth_rw 1 [← f.sum_repr s]
  rw [← Finset.sum_sub_distrib, map_sum]
  refine le_trans ?_ (le_max_right ..)
  refine (norm_sum_le_of_le _ (n := fun _ ↦ 1*b) ?_).trans (by simp [I])
  intro i _
  rw [Rat.smul_def, ← sub_mul]
  refine bound_mul ?_ (h i σ)
  rw [map_sub, map_ratCast, map_intCast]
  have t : |Int.fract (f.repr s i)| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  simpa only [Int.fract, map_sub, eq_ratCast, Rat.cast_intCast] using rat_small (x := Int.fract (f.repr s i)) (a := 1) (by exact_mod_cast t) (algebraMap ℚ ℂ)

namespace Diagonal

variable {x t : Ten P K} {c e H A g σ : ℝ} {R B D L n : ℕ}

/-- Parameter choice prior to selecting a block. -/
lemma parameters [NumberField K] (x t : Ten P K) (wx : x.Integral)
    (hc : 1 < c) (he : 0 < e) :
    ∃ (σ H A g : ℝ) (D L : ℕ), 1 < σ ∧ 2 ≤ H ∧ 1 ≤ A ∧ 0 < g ∧ 0 < D ∧ 0 < L ∧
      σ^3 ≤ c ∧ σ^3*(g*H) ≤ e ∧
      Small H t.val ∧
      (∀ n k : ℕ, Tame ((x^n)^k) ((H^n)^k)) ∧
      (∀ s : K, ∃ z, IsIntegral ℤ z ∧ ∀ τ : K →+* ℂ, ‖τ (s-z)‖ ≤ A) ∧
      (Nat.card t.I : ℝ) ≤ σ^D ∧ A*H/2^L ≤ g := by
  obtain ⟨A,hA,round⟩ := rounded K
  obtain ⟨a,ha,ac⟩ := rate_two hc
  obtain ⟨σ,hs,sa⟩ := rate_two ha
  have sa' : σ ≤ a := (le_mul_of_one_le_right (by positivity) hs.le).trans sa.le
  obtain ⟨X,hX,xd,xs⟩ := tensor_bound x
  obtain ⟨T,hT,_,ts⟩ := tensor_bound t
  let H := max 2 (max T (X*X))
  have hH : 2 ≤ H := le_max_left ..
  have TH : T ≤ H := (le_max_left ..).trans (le_max_right ..)
  have XH : X*X ≤ H := (le_max_right ..).trans (le_max_right ..)
  let g := e / H / σ^3
  have H0 : 0 < H := by linarith only [hH]
  have g0 : 0 < g := by unfold g; positivity
  obtain ⟨D,hD,td⟩ := ((eventually_gt_atTop (0:ℕ)).and ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually
    (eventually_ge_atTop (Nat.card t.I : ℝ)))).exists
  obtain ⟨L,hL,margin⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (A*H/g)))).exists
  refine ⟨σ,H,A,g,D,L,hs,hH,hA,g0,hD,hL,?_,?_,ts.mono TH,?_,round,td,
    (div_le_comm₀ (by positivity) g0).mpr margin⟩
  · rw [pow_succ,sq]
    exact le_trans (by gcongr) ac.le
  · unfold g; field_simp; exact le_rfl
  · intro n k y raw
    refine ⟨raw.whole ((wx.pow n).pow k), (raw.small ((xs.pow n).pow k)).mono ?_⟩
    rw [card_pow, card_pow, Nat.cast_pow, Nat.cast_pow, ← mul_pow, ← mul_pow]
    have : (Nat.card x.I : ℝ)*X ≤ H := le_trans (by gcongr) XH
    gcongr

lemma depth (hs : 1 < σ) {j d : ℕ} (hj : 0 < j) (hj' : (2:ℝ)^32 ≤ σ^j)
    (hn : j ≤ n) (hd : d^j ≤ 2^(n*n)) (B : ℕ) (hB : 0 < B) :
    ∃ r R : ℕ, B < (r+1)*R ∧ (d:ℝ)^r ≤ 2^(n*B) ∧
      (2*(2:ℝ)^B)^(4*R+2) ≤ σ^(n*B) := by
  let q := n / j
  have hq : 1 ≤ q := Nat.one_le_div_iff hj |>.mpr hn
  have jq : j*q ≤ n := Nat.mul_div_le _ _
  let R := 2*q
  have hr : 0 < R := by unfold R; omega
  have rj : n ≤ R*j := by
    have h : j ≤ j*q := le_mul_of_one_le_right (Nat.zero_le _) hq
    have : j*q+n%j = n := Nat.div_add_mod n j
    have := Nat.mod_lt n hj
    rw [mul_comm, show j*R = 2*(j*q) by unfold R; ring]
    omega
  refine ⟨B/R, R, (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _), ?_, ?_⟩
  · have hd' : (d:ℝ)^j ≤ 2^(n*n) := by exact_mod_cast hd
    refine le_of_pow_le_pow_left₀ hj.ne' (by positivity) ?_
    rw [← pow_mul, mul_comm _ j, pow_mul]
    grw [hd']
    rw [← pow_mul, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    calc
      _ ≤ n*(R*j)*(B/R) := by gcongr
      _ = n*(R*(B/R))*j := by ring
      _ ≤ _ := by gcongr; exact Nat.mul_div_le _ _
  · have h : 2*(2:ℝ)^B ≤ 2^(2*B) := by
      rw [two_mul B, pow_add]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hB.ne') (by positivity)
    have cost : 4*R+2 ≤ 16*q := by unfold R; omega
    grw [h]
    rw [← pow_mul]
    grw [cost]
    rw [show 2*B*(16*q) = 32*(q*B) by ring, pow_mul]
    grw [hj']
    rw [← pow_mul, ← mul_assoc]
    gcongr
    · exact hs.le
    · norm_num

section

variable (round : ∀ s : K, ∃ z, IsIntegral ℤ z ∧ ∀ τ : K →+* ℂ, ‖τ (s-z)‖ ≤ A)
    (hA : 1 ≤ A) (hH : 2 ≤ H) (margin : A*H/2^L ≤ g)
    (hb : 0 < n*B)
include round hA hH margin hb

variable {z v : Ten P K} {k : ℕ}

lemma round_kill {kill : ℕ → Prop} {q : K} (hq : q ≠ 0)
    (sm : Small ((H/2^L)^(n*B)) (q • (t^k).val))
    (wv : ∀ j, kill j → Whole (q • (v^j).val))
    (wz : z.Integral)
    (s : K) : ∃ c : K,
    Small (g^(n*B)) ((s-c) • (t^k).val) ∧
    ∀ j l : ℕ, kill j → Whole (c • (v^j * z^l).val) := by
  obtain ⟨w,ww,e⟩ := round (s/q)
  have : 0 < H := by linarith only [hH]
  refine ⟨w*q, ?_, fun j l hj i ↦ ?_⟩
  · rw [show s - w*q = (s/q-w)*q by field_simp, mul_smul]
    refine (sm.smul e).mono ?_
    grw [show A ≤ A^(n*B) by exact le_self_pow₀ hA hb.ne']
    rw [← mul_pow, ← mul_div_assoc]
    gcongr
  · change IsIntegral ℤ ((w*q) * ((v^j).val i.1 * (z^l).val i.2))
    rw [mul_assoc, ← mul_assoc q]
    exact ww.mul ((wv j hj _).mul (wz.pow l _))

variable [CharZero K]

lemma roundN (heavy : B ≤ D*k)
    (sm : Small ((2^(D*L*n))⁻¹) t.val)
    {d r : ℕ} (hd : 0 < d) (size : (d:ℝ)^r ≤ 2^(n*B))
    (wv : Whole ((d:K) • v.val)) (wz : z.Integral) (s : K) :
    ∃ c : K,
    Small (g^(n*B)) ((s-c) • (t^k).val) ∧
    ∀ j l : ℕ, j ≤ r → Whole (c • (v^j * z^l).val) := by
  refine round_kill round hA hH margin hb
    (q := (d:K)^r) (kill := (· ≤ r)) (pow_ne_zero _ (by exact_mod_cast hd.ne')) ?_ ?_ wz s
  · have ds (τ : K →+* ℂ) : ‖τ ((d:K)^r)‖ ≤ (d:ℝ)^r := by simp
    refine ((sm.pow k).smul ds).mono ?_
    rw [inv_pow, ← pow_mul, div_pow, div_eq_mul_inv, ← pow_mul]
    have ineq : L*(n*B) ≤ D*L*n*k := by
      grw [heavy]
      exact le_of_eq (by ring)
    grw [size]
    gcongr; norm_num
  · intro j hj
    have w : Whole (((d:K) • v)^j).val := Ten.Integral.pow (x := (d:K) • v) wv j
    rw [val_pow_smul] at w
    rw [← Nat.sub_add_cancel hj, pow_add, mul_smul]
    exact w.smul ((isIntegral_natCast (R := ℤ) _).pow _)

lemma roundT (hk : k ≤ B) (sm : Small (H^n) t.val)
    (wv : Whole (((2:K)^(D*L*n))⁻¹ • v.val)) (wz : z.Integral) (s : K) :
    ∃ c : K,
    Small (g^(n*B)) ((s-c) • (t^k).val) ∧
    ∀ j l : ℕ, B ≤ D*j → Whole (c • (v^j * z^l).val) := by
  have H1 : 1 ≤ H := by linarith only [hH]
  refine round_kill round hA hH margin hb
    (q := ((2:K)^(L*(n*B)))⁻¹) (kill := fun j ↦ B ≤ D*j)
    (inv_ne_zero (pow_ne_zero _ (by norm_num))) ?_ ?_ wz s
  · have ds (τ : K →+* ℂ) :
        ‖τ (((2:K)^(L*(n*B)))⁻¹)‖ ≤ ((2:ℝ)^(L*(n*B)))⁻¹ := by norm_num [map_ofNat]
    refine ((sm.pow k).smul ds).mono ?_
    rw [mul_comm, div_pow, div_eq_mul_inv, ← pow_mul, ← pow_mul]
    gcongr
  · intro j hj
    have w := Ten.Integral.pow (x := ((2:K)^(D*L*n))⁻¹ • v) wv j
    unfold Ten.Integral at w
    rw [val_pow_smul, inv_pow, ← pow_mul] at w
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show L*(n*B) ≤ D*L*n*j by
      grw [hj]; exact le_of_eq (by ring))
    rw [e, pow_add, mul_inv_rev, mul_smul] at w
    have h2 : IsIntegral ℤ (2:K) := by
      rw [← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one
    rw [← smul_inv_smul₀ (show (2:K)^k ≠ 0 from pow_ne_zero _ (by norm_num))
      ((2^(L*(n*B)):K)⁻¹ • (v^j).val)]
    exact Whole.smul w (h2.pow _)

end

lemma finish (hs : 1 < σ) (cnt : σ^3 ≤ c) (err : σ^3*(g*H) ≤ e)
    (hH : 1 ≤ H) (hg : 0 < g) (cost : (2*(2:ℝ)^B)^(4*R+2) ≤ σ^(n*B))
    {k : ℕ} (hk : k ≤ B) :
    let V := σ^(n*B)
    let budget := (2*(2:ℝ)^B)^(4*R+2)*V^2
    budget ≤ c^(n*B) ∧ budget * (g^(n*B)*(H^n)^k) ≤ e^(n*B) := by
  intro V budget
  have bd : budget ≤ (σ^3)^(n*B) := by
    rw [← pow_mul, mul_comm 3, pow_mul]
    change _ ≤ V^3
    rw [show V^3 = V*V^2 by ring]
    exact mul_le_mul_of_nonneg_right cost (sq_nonneg _)
  refine ⟨bd.trans (pow_le_pow_left₀ (by positivity) cnt _), ?_⟩
  grw [bd]
  grw [show (H^n)^k ≤ (H^n)^B by gcongr; exact one_le_pow₀ hH]
  rw [← pow_mul H, ← mul_pow, ← mul_pow]
  gcongr

variable [Finite P] [Nonempty P] [NumberField K]

lemma data {x t : Ten P K} (hx : x.NZ) (wt : t.Integral) (h : Liftable x t)
    {c j : ℕ} (hc : 0 < c) (hj : 0 < j) :
    ∃ n, j ≤ n ∧
      ∃ p z a d m : (t^n).I → K, (t^n).val = p + z ∧ z = a + m ∧ m = d + z ∧
      Whole z ∧ Whole ((2^(c*n):K)⁻¹ • p) ∧ Small ((2^(c*n))⁻¹) m ∧
      (x^n).Supplies ((t^n).toBox.tensor a) ∧
      (x^n).Supplies ((t^n).toBox.tensor d) ∧
      ∃ u : ℕ, 0 < u ∧ u^j ≤ 2^(n*n) ∧ Whole ((u:K) • d) := by
  obtain ⟨n,hn,a,⟨p,wp,s⟩,⟨u,u0,us,wu⟩,spec⟩ := h c hc j hj
  have sup := complete (hx.pow n) spec
  let p' := (2:K)^(c*n) • p
  refine ⟨n,hn,p',(t^n).val - p',a,-a,_,?_,?_,?_,?_,?_,s,sup,?_,u,u0,us,?_⟩
  · abel
  · unfold p'; abel
  · unfold p'; abel
  · have h2 : IsIntegral ℤ (2:K) := by rw [← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one
    exact Whole.sub (wt.pow n) (wp.smul (h2.pow _))
  · unfold p'; rwa [inv_smul_smul₀ (pow_ne_zero _ (by norm_num))]
  · refine sup.trans (Ten.supplies_of_le ?_)
    rw [← neg_one_smul K a]
    exact Ten.smul_le (-1) ((t^n).toBox.tensor a)
  · rw [smul_neg]; exact wu.neg

end Diagonal

open Diagonal

theorem diagonal [Finite P] [Nonempty P] [NumberField K]
    {x t : Ten P K} (hx : x.Integral) (hn : x.NZ) (ht : t.Integral)
    (h : Liftable x t) : x.Supplies t := by
  refine supply_block hn fun c hc e he _ ↦ ?_
  obtain ⟨σ,H,A,g,D,L,hs,hH,hA,hg,hd,hl,cnt,err,sm,tame,round,card,margin⟩ :=
    parameters x t hx hc he
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop (0:ℕ)).and ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually
    (eventually_ge_atTop (2^32)))).exists
  obtain ⟨n,jn,p,z,a,d,m,tz,za,md,wz,wp,ms,spa,spd,u,u0,us,wd⟩ :=
    data hn ht h (Nat.mul_pos hd hl) hj
  obtain ⟨gz,hgz,cz⟩ := Clear.exists ((t^n).toBox.tensor z)
  obtain ⟨gm,hgm,cm⟩ := Clear.exists ((t^n).toBox.tensor m)
  let G := max gz gm
  have hG : 1 ≤ G := hgz.trans (le_max_left ..)
  have cheap : 0 < g^n/G := by positivity
  have hH1 : 1 ≤ H := by linarith only [hH]
  have n0 : 0 < n := hj.trans_le jn
  refine ⟨n,n0,?_⟩
  filter_upwards [eventually_gt_atTop 0, spa.2 2 (by norm_num) _ cheap,
    spd.2 2 (by norm_num) _ cheap] with B hB chA chD k hk
  obtain ⟨r,R,depth',size,cost⟩ := depth hs hj hj' jn us B hB
  rw [div_pow, ← pow_mul] at chA chD
  let S : Rec.Scheme P K := {
    x := x^n
    b := (t^n).toBox
    t := (t^n).val
    p := p
    z := z
    a := a
    d := d
    n := m
    tz := tz
    za := za
    nd := md
    B := B
    r := r
    heavy := fun v ↦ B ≤ D*v
    Bpos := hB
    η := g^(n*B)
    H := H^n
    G := G
    V := σ^(n*B)
    η0 := by positivity
    H1 := one_le_pow₀ hH1
    G1 := hG
    V1 := one_le_pow₀ hs.le
    nz := hn.pow n
    tame := tame n
    clearZ := cz.mono (le_max_left ..)
    clearN := cm.mono (le_max_right ..)
    cheapA := chA
    cheapD := chD
    light v hv := by
      have : D*v ≤ B := (not_le.mp hv).le
      rw [card_pow, Nat.cast_pow]
      grw [card]
      rw [← pow_mul, ← pow_mul, mul_left_comm D]
      exact pow_le_pow_right₀ hs.le (Nat.mul_le_mul_left n this)
    roundN k _ heavy := roundN round hA hH margin (Nat.mul_pos n0 hB)
      heavy ms u0 size wd wz
    roundT k hk := roundT round hA hH margin (Nat.mul_pos n0 hB)
      hk (sm.pow n) wp wz
  }
  obtain ⟨b1,b2⟩ := finish hs cnt err hH1 hg cost hk
  refine Approx.iso ?_ (Ten.Iso.powMul x n k).symm (Ten.Iso.powMul t n k).symm
  exact Approx.mono (S.costT hk depth') b1 b2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
