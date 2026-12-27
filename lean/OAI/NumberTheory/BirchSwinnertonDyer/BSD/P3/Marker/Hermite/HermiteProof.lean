module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite.HermiteVan

/-!
# Estimates for Hermite interpolation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite

open Ori Polynomial P2 P2.Pencil
open scoped PowerSeries
open Real (exp log)

variable (u : Ori) {n : ℕ}

variable (v : AbsoluteValue Number ℝ)

/-- Weighted coefficient sup norm in log coordinates, with formal radius `exp r`. -/
def Bound (r s : ℝ) (f : ℕ → Number) : Prop :=
  ∀ j, v (f j) ≤ exp (s - j*r)

def Cost (r h : ℝ) (b : Number) : Prop :=
  ∀ x y z, v x ≤ exp (z+r) → v y ≤ exp z → v (x - b*y) ≤ exp (z+r+h)

def DivCost (r : ℝ) (δ : Number) : Prop :=
  ∀ s f, Bound v r s f → Bound v r (s-r) (quotient δ f)

variable {v} {r h s : ℝ} {c : Number}

lemma Bound.step' {P : Number[X]} {z : Number} (hp : Bound v r s P.coeff)
    (hc : Cost v r h c) (hz : v z ≤ exp (s+r)) :
    Bound v r (s+r+h) (step c z P).coeff := by
  rintro (_|j)
  · rw [step_zero,Nat.cast_zero,zero_mul,sub_zero]
    exact hc _ _ _ hz (by simpa using hp 0)
  rw [step_succ]
  convert hc _ _ (s-(j+1:ℕ)*r) ?_ (hp (j+1)) using 2
  · ring
  convert hp j using 2
  push_cast
  ring

lemma bound_power (hc : Cost v r h (-c)) (i : ℕ) :
    Bound v r (i*(r+h)) (translate c (X^i)).coeff := by
  induction i with
  | zero =>
    intro j
    cases j <;> simp [translate,coeff_one]
    exact (Real.exp_pos _).le
  | succ i ih =>
    rw [pow_succ',translate,taylor_mul,taylor_X,
      show ((i+1:ℕ):ℝ)*(r+h) = i*(r+h)+r+h by push_cast; ring]
    simpa [translate,step] using ih.step' hc (z:=0) (by rw [map_zero]; positivity)

lemma bound_base (hc : Cost v r h c) (hh : 0 ≤ h)
    {f : ℕ → Number} (hf : Bound v r s f) (d : ℕ) :
    Bound v r (s + d*h) (base c d f).coeff := by
  induction d generalizing f s with
  | zero => intro j; rw [base,coeff_zero,map_zero]; positivity
  | succ d ih =>
    have hs : Bound v r (s-r) (fun j => f (j+1)) := by
      intro j; convert hf (j+1) using 2; push_cast; ring
    rw [base, show s + (d+1:ℕ)*h = s-r+d*h+r+h by push_cast; ring]
    refine (ih hs).step' hc ((hf 0).trans (Real.exp_le_exp.mpr ?_))
    push_cast; linarith [show 0 ≤ d*h by positivity]

lemma bound_adjust (hc : Cost v r h c) (hh : 0 ≤ h)
    {f : ℕ → Number} (hf : Bound v r s f) (d : ℕ)
    {l : List Number} (hl : ∀ b ∈ l, Cost v r h b ∧ DivCost v r (c-b)) :
    Bound v r (s + (l.length+d:ℝ)*h) (adjust c d l f).coeff := by
  induction l generalizing f s with
  | nil => simpa [adjust] using bound_base hc hh hf d
  | cons b l ih =>
    simp only [List.forall_mem_cons] at hl
    rw [adjust,List.length_cons,show s+((l.length+1:ℕ)+d:ℝ)*h =
      s-r+(l.length+d:ℝ)*h+r+h by push_cast; ring]
    exact (ih (hl.1.2 _ _ hf) hl.2).step' hl.1.1 (by rw [map_zero]; positivity)

lemma bound_entry (hc : Cost v r h c) (hneg : Cost v r h (-c)) (hh : 0 ≤ h)
    {l : List Number} (hl : ∀ b ∈ l, Cost v r h b ∧ DivCost v r (c-b))
    {d : ℕ} (hlen : l.length + d ≤ n+1)
    (j i : line.HMon n) :
    v (interp u c d l j i) ≤
      exp ((((u.powIndex n i).val : ℝ) - (u.powIndex n j).val) * r + 2*(n+1)*h) := by
  refine (bound_adjust hc hh (bound_power hneg (u.powIndex n i)) d hl
    (u.powIndex n j)).trans (Real.exp_le_exp.mpr ?_)
  have ha : (l.length+d:ℝ) ≤ n+1 := by exact_mod_cast hlen
  have hb : ((u.powIndex n i).val : ℝ) ≤ n+1 := by exact_mod_cast (u.powIndex n i).isLt.le
  linarith [mul_le_mul_of_nonneg_right (add_le_add ha hb) hh]

variable {a p t : ℝ}

lemma sub_le (x y : Number) : v (x-y) ≤ v x + v y := by
  simpa [sub_eq_add_neg,v.map_neg] using v.add_le x (-y)

lemma Slack.sub_le_exp (ha : Slack v a)
    {x y : Number} (hx : v x ≤ exp s) (hy : v y ≤ exp s) :
    v (x-y) ≤ exp (s+a) := by
  rcases ha.2 with h|h
  · refine (sub_le x y).trans ((add_le_add hx hy).trans ?_)
    rw [Real.exp_add, ←mul_two]
    gcongr
    linarith [Real.add_one_le_exp a]
  · rw [sub_eq_add_neg]
    refine (h _ _).trans ?_
    rw [v.map_neg]
    exact (max_le hx hy).trans (Real.exp_le_exp.mpr (by linarith [ha.1]))

lemma Slack.cost (ha : Slack v a) (hp : 0 ≤ p) (hc : v c ≤ exp (t+p)) :
    Cost v (t-p-a) (2*(a+p)) c := by
  intro x y z hx hy
  rw [show z+(t-p-a)+2*(a+p) = t+p+z+a by ring]
  apply ha.sub_le_exp (hx.trans (Real.exp_le_exp.mpr (by linarith [ha.1])))
  rw [map_mul, Real.exp_add (t+p)]
  exact mul_le_mul hc hy (v.nonneg _) (Real.exp_pos _).le

lemma Slack.divCost (ha : Slack v a) (hc : exp (r+a) ≤ v c) : DivCost v r c := by
  have aux {x : Number} {t : ℝ} (hx : v x ≤ exp (t+a)) : v (x/c) ≤ exp (t-r) := by
    rw [map_div₀, div_le_iff₀ ((Real.exp_pos _).trans_le hc)]
    refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le))
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  intro s f hf j
  induction j with
  | zero =>
    rw [quotient,Nat.cast_zero,zero_mul,sub_zero]
    exact aux ((hf 0).trans (Real.exp_le_exp.mpr (by push_cast; linarith [ha.1])))
  | succ j ih =>
    rw [quotient,sub_right_comm]
    apply aux
    apply ha.sub_le_exp (hf _)
    convert ih using 2
    push_cast
    ring

lemma estimate {l : List Number} {d : ℕ} (hlen : l.length + d ≤ n+1)
    (ha : Slack v a) (hp : 0 ≤ p) (hc : v c ≤ exp (t+p))
    (hl : ∀ b ∈ l, v b ≤ exp (t+p) ∧ exp (t-p) ≤ v (c-b))
    (j i : line.HMon n) :
    v (interp u c d l j i) ≤
      exp ((n+1:ℝ)*100*(a+p) + (((u.powIndex n i).val : ℝ) - (u.powIndex n j).val) * t) := by
  have hh := add_nonneg ha.1 hp
  refine (bound_entry u (ha.cost hp hc) (ha.cost hp (by rwa [v.map_neg]))
    (mul_nonneg (by norm_num) hh) (fun b hb =>
    ⟨ha.cost hp (hl b hb).1,ha.divCost (by rw [sub_add_cancel]; exact (hl b hb).2)⟩)
    hlen j i).trans (Real.exp_le_exp.mpr ?_)
  have hj : ((u.powIndex n j).val : ℝ) ≤ n+1 := by exact_mod_cast (u.powIndex n j).isLt.le
  have hx : (((u.powIndex n j).val : ℝ) - (u.powIndex n i).val) ≤ 96*(n+1) := by
    linarith [show 0 ≤ ((u.powIndex n i).val : ℝ) by positivity]
  linarith [mul_le_mul_of_nonneg_right hx hh]

lemma cost_zero (hc : v c ≤ h) : Cost v 0 h c := by
  intro x y z hx hy
  rw [add_zero] at hx ⊢
  refine (sub_le x _).trans ?_
  rw [map_mul, Real.exp_add]
  calc
    _ ≤ exp z + h * exp z :=
      add_le_add hx (mul_le_mul hc hy (v.nonneg _) ((v.nonneg _).trans hc))
    _ = exp z * (h+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) (Real.exp_pos _).le

/-! ### Non-Archimedean saving -/

lemma na_cast (hv : IsNonarchimedean v) (k : ℕ) : v (k : Number) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (hv _ _).trans (max_le ih (by simp))

lemma na_sum (hv : IsNonarchimedean v) {ι : Type} (I : Finset ι)
    (f : ι → Number) (hs : 0 ≤ s) (hf : ∀ i, v (f i) ≤ s) :
    v (∑ i ∈ I, f i) ≤ s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ _).trans (max_le (hf i) ih)

lemma na_translate (hv : IsNonarchimedean v) (hc : v c ≤ 1)
    {P : Number[X]} (hs : 0 ≤ s) (hp : ∀ i, v (P.coeff i) ≤ s)
    {d : ℕ} (hd : X^d ∣ P) (k : ℕ) :
    v ((translate c P).coeff k) ≤ s * v c ^ (d-k) := by
  have e : P = ∑ i ∈ Finset.range (P.natDegree+1), C (P.coeff i)*X^i := by
    ext i
    simp [finsetSum_coeff,coeff_X_pow]
    intro hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hv0 := v.nonneg c
  rw [e,map_sum,finsetSum_coeff]
  refine na_sum hv _ _ (by positivity) fun i => ?_
  rw [translate,taylor_mul,taylor_C,taylor_X_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases h : i < d
  · rw [X_pow_dvd_iff.mp hd i h,zero_mul,map_zero]; positivity
  rw [map_mul,map_mul,map_pow]
  apply mul_le_mul (hp i) _ (mul_nonneg (by positivity) (v.nonneg _)) hs
  exact (mul_le_of_le_one_right (by positivity) (na_cast hv _)).trans
    (pow_le_pow_of_le_one hv0 hc (by omega))

lemma na_move (hv : IsNonarchimedean v) (hc : v c ≤ 1)
    {P : Number[X]} (hs : 0 ≤ s) (hp : ∀ i, v (P.coeff i) ≤ s)
    (k : ℕ) : v ((translate c P).coeff k) ≤ s := by
  simpa using na_translate hv hc hs hp (d:=0) (by simp) k

lemma high {e : ℕ} {A : Mat n} (hA : Rewrite u c e 0 A) (x : Vec n)
    {k} (hk : e ≤ k) : (translate c (poly u (A.mulVec x))).coeff k = 0 := by
  rw [poly,map_sum,finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [translate,taylor_mul,taylor_C,taylor_X_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases hj : (u.powIndex n j).val < e
  · rw [Nat.choose_eq_zero_of_lt (hj.trans_le hk),Nat.cast_zero,mul_zero,mul_zero]
  have he : (A.mulVec x) j = 0 := by
    have hz i := hA.right j i (by simpa using not_lt.mp hj)
    simp [Matrix.mulVec,dotProduct,hz]
  rw [he,zero_mul]

lemma saving {e : ℕ} {A : Mat n} (hA : Rewrite u c e 0 A)
    (hv : IsNonarchimedean v) (hc : v c ≤ 1) {b : Number} (hb : v b ≤ 1)
    {d : ℕ} {x : Vec n} (hs : 0 ≤ s) (hx : ∀ i, v (x i) ≤ s) (hd : u.Van b d x)
    (j) : v (A.mulVec x j) ≤ s * v (c-b) ^ (d-e) := by
  have hcb : v (c-b) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (hv _ _).trans (max_le hc (by rwa [v.map_neg]))
  have hv0 := v.nonneg (c-b)
  have hp (k) : v ((poly u x).coeff k) ≤ s := by
    by_cases hk : n < k
    · rwa [coeff_poly_high u _ hk,map_zero]
    obtain ⟨i,ei⟩ := (u.powIndex n).surjective ⟨k, by omega⟩
    rw [← show (u.powIndex n i).val = k from congrArg Fin.val ei,coeff_poly]
    exact hx _
  have hp' (k) : v ((translate c (poly u (A.mulVec x))).coeff k) ≤
      s * v (c-b) ^ (d-e) := by
    by_cases hk : k < e
    · have he := hA.jet x
      rw [van_iff,poly_sub,map_sub,X_pow_dvd_iff] at he
      specialize he k hk
      rw [coeff_sub,sub_eq_zero] at he
      rw [translate, ← he]
      rw [van_iff] at hd
      have hz := na_translate hv hcb hs (na_move hv hb hs hp) hd k
      rw [translate,translate,taylor_taylor,sub_add_cancel] at hz
      exact hz.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hv0 hcb (by omega)) hs)
    rw [high u hA x (not_lt.mp hk),map_zero]
    positivity
  have hz := na_move hv (c := -c) (by rwa [v.map_neg]) (by positivity)
    hp' (u.powIndex n j)
  rwa [translate,translate,taylor_taylor,neg_add_cancel,taylor_zero,coeff_poly] at hz

theorem facts_impl : Facts where
  zero u _ _ x := van_zero u x _
  power u _ c _ hk := power u c hk
  coarse u n c d k _ _ b r h hc hb := by
    obtain ⟨l,w⟩ := exists_word k b r
    refine ⟨_,spec u c d k b r h hc hb w,?_⟩
    rw [← w.length] at h
    intro v a p ha hp vc hc hb j i
    have hl : ∀ y ∈ l, v y ≤ exp (0+p) ∧ exp (0-p) ≤ v (c-y) := by
      simp only [zero_add,zero_sub]
      intro y hy
      rcases w.letter y hy with ⟨hk,rfl⟩ | ⟨i,hi,rfl⟩
      · rw [map_zero,sub_zero]
        exact ⟨(Real.exp_pos _).le,hc hk⟩
      exact hb i hi
    simpa using estimate u h ha hp (by rwa [zero_add]) hl j i
  sharp u n c hc d k h := by
    obtain ⟨l,w⟩ := exists_word k (fun _ : Empty => 0) (fun _ => 0)
    refine ⟨_,spec u c d k _ _ (by simpa) (fun _ => hc) (fun i => i.elim) w,?_⟩
    have len : l.length + d ≤ n+1 := by rw [w.length]; simpa
    intro v a ha j i
    have e := Real.exp_log (v.pos hc)
    rw [← add_zero a]
    refine estimate u len ha le_rfl (by rw [add_zero,e]) ?_ j i
    intro y hy
    rcases w.letter y hy with ⟨_,rfl⟩ | ⟨j,_⟩
    · rw [map_zero,add_zero,sub_zero,e,sub_zero]
      exact ⟨v.nonneg _,le_rfl⟩
    exact j.elim
  saving u n c d h := by
    have spec' : Rewrite u c d 0 (interp (n:=n) u c d []) :=
      spec _ _ _ _ _ _ (by simpa) (by simp) (by simp)
        ⟨by simp,by simp,by simp,by simp⟩
    have len : ([] : List Number).length + d ≤ n+1 := by simpa
    refine ⟨_,spec', ?_, ?_, ?_⟩
    · intro v a ha j i
      let t := max (log (v c)) 0
      have vc : v c ≤ exp (t+0) := by
        by_cases hc : c = 0
        · rw [hc,map_zero]; positivity
        exact (Real.exp_log (v.pos hc)).ge.trans (Real.exp_le_exp.mpr (by
          rw [add_zero]; exact le_max_left _ _))
      refine (estimate u len ha le_rfl vc (by simp) j i).trans (Real.exp_le_exp.mpr ?_)
      have hi : (((u.powIndex n i).val : ℝ) - (u.powIndex n j).val) ≤ n+1 :=
        (sub_le_self _ (by positivity)).trans (by exact_mod_cast (u.powIndex n i).isLt.le)
      change _ ≤ (n+1:ℝ)*(100*a+t)
      linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ t from le_max_right _ _)]
    · intro v j i
      convert bound_entry u (cost_zero le_rfl) (cost_zero (by rw [v.map_neg]))
        (v.nonneg c) (by simp) len j i using 2
      ring
    · intro v hv vc s vs d x r hr hx hd
      exact saving u spec' hv vc vs hr hx hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite
