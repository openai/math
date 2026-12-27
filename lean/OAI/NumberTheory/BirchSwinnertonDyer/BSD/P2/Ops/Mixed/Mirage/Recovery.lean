module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Detection


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Filter Function
open scoped Classical
variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}
variable {v : AbsPlace}

variable {x : Sec P} {w : K → ℕ} {Q : Fn K}

open scoped Matrix in
private theorem inv_iterate (hv : ¬v.IsArch) {z}
    (hz : Clean P z) (bz : ball v z) (u : IsUnit (mult z x).det)
    (integral : ∀ i j, v.abs ((mult z x)⁻¹ i j) ≤ 1)
    (d : ℕ) (f : Sec P) (i) :
    v.abs (vector z f i) ≤ norm v (x^d * f) := by
  induction d generalizing f i with
  | zero =>
    simpa [vector] using abs_disk (show Interior v z 0 from ⟨le_rfl,bz,by simp [hv]⟩) i 0 f
  | succ d ih =>
    have e : vector z f = (mult z x)⁻¹ *ᵥ vector z (x*f) := by
      rw [hz.apply_mult,Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ u,Matrix.one_mulVec]
    rw [e,pow_succ,mul_assoc]
    apply AbsPlace.abs_sum_le_of_not_isArch hv (norm_nonneg ..)
    intro j _
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abs.nonneg _) (integral i j)).trans (ih _ j)

private theorem good_prime (g : Guard x Q) :
    ∀ᶠ v in large, ∀ (d : ℕ) (f : Sec P) c, f.Pure c →
      norm v f ≤ norm v (x^d*f) := by
  obtain ⟨a,ha,ne⟩ := g.witness
  filter_upwards [large_finite,large_unit ne,g.mult.integral] with v hv qa inv
  intro d f c pure
  obtain ⟨J,hJ⟩ := (Set.finite_range c).bddAbove
  obtain ⟨_,_,net⟩ := moon g.regular (J+1)

  obtain ⟨Z,size,res,safe⟩ := net v hv a (fun i => ((ha i).unit v).le)
  apply norm_le_finite hv
  apply coeff_finite pure res hv (L := 1) _ (norm_nonneg ..)
  · intro z hz l hl i
    have bz : ball v z := fun j => (res.unit j _ (hz j)).le
    have high := qa.symm.trans_le (safe z hz).2
    have nz := v.abs.pos_iff.mp (zero_lt_one.trans_le high)
    rw [show l = 0 by ext j; simpa using hl j]
    exact inv_iterate hv (g.clean z nz) bz (g.mult.unit z nz) (fun i j => inv i j z bz high) d f i
  · intro i
    rw [size,mul_one]
    exact Nat.lt_succ_of_le (hJ (Set.mem_range_self i))

/-- At almost every finite place, no cost in dividing out powers. -/
theorem gauss (full : ∀ i, (P i).IsFull) (hx : x.Pure w) (ne : x ≠ 0) :
    ∃ E : Finset (Place ℚ), (.infinite ratInf) ∈ E ∧
      ∀ (v : AbsPlace), v.base ∉ E →
        ∀ (d : ℕ) (f : Sec P) c, f.Pure c → norm v f ≤ norm v (x^d*f) := by
  obtain ⟨_,g⟩ := guard_exists full hx ne
  have F := eventually_cofinite.mp (eventually_comap.mp (good_prime g))
  refine ⟨insert (.infinite ratInf) F.toFinset,mem_insert_self ..,fun v hv => ?_⟩
  simp only [mem_insert,not_or,Set.Finite.mem_toFinset,_root_.Set.mem_ofPred_eq,not_not] at hv
  exact hv.2 v rfl


private structure Safe (v : AbsPlace) (x : Sec P) (A : ℝ) (z : Param K) : Prop where
  clean : Clean P z
  inside : Interior v z A
  badge : Badge v (peers P z) A
  live : ∀ p ∈ peers P z, Real.exp (-A) ≤ v.abs (ptEval p x)

private structure Cloud (x : Sec P) (A δ ρ : ℝ) (J : ℕ) (T : Finset (Param K)) : Prop where
  low : ∀ z ∈ T, ∀ i, small (z i)
  arch (v : AbsPlace) : v.IsArch → ∀ F : Fn K, Regular F → ∀ b : ℝ,
    (∀ z ∈ T, Safe v x A z → ∀ w, (∀ i, v.abs (w i - z i) ≤ δ) → v.abs (F w) ≤ b) →
    ∀ w, (∀ i, v.abs (w i) < ρ) → v.abs (F w) ≤ b
  finite (v : AbsPlace) : ¬v.IsArch →
    ∃ Z, (∀ i, (Z i).card = J) ∧ Residue v Z ∧
      ∀ z, (∀ i, z i ∈ Z i) → z ∈ T ∧ Safe v x A z

private theorem build_cloud (g : Guard x Q) {ρ : ℝ} (pos : 0 < ρ) (hi : ρ < 1) :
    ∃ A, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∀ J, ∃ T, Cloud x A δ ρ J T := by
  obtain ⟨R,lo,lt⟩ := exists_between hi
  obtain ⟨S,move,inS⟩ := exists_between lt
  obtain ⟨c,hc,through⟩ := through_bad g.regular g.witness pos.le lo lt.le
  obtain ⟨y,hy,ny⟩ := g.witness
  obtain ⟨b,hb,val⟩ := scalar_lower ny
  let r := min (c/2) b
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨A,ba,protect⟩ := g.protect hr (max 1 (-Real.log (1-S)))
  obtain ⟨hA,room⟩ := max_le_iff.mp ba

  have nn := zero_le_one.trans hA
  have safe (v : AbsPlace) (z) (i : Interior v z A)
      (low : ∀ j, small (z j)) (high : r ≤ v.abs (Q z)) : Safe v x A z := by
    obtain ⟨badge,live⟩ := protect v z i.unit low high
    exact ⟨g.clean z (v.abs.pos_iff.mp (hr.trans_le high)),i,badge,live⟩
  refine ⟨_,hA,fun δ hδ J => ?_⟩
  obtain ⟨U,lU,sun⟩ := sun g.regular move inS.le hc hδ
  obtain ⟨V,lV,moon⟩ := moon g.regular J
  refine ⟨U ∪ V,fun z hz => (mem_union.mp hz).elim (lU z) (lV z),?_,?_⟩
  · intro v hv F hF B local_bound w hw
    refine through v hv F hF B ?_ w (fun i => (hw i).le)
    intro t tin test
    obtain ⟨z,hz,zin,high,near⟩ := sun v hv t tin test
    refine local_bound z (mem_union_left _ hz)
      (safe v z ?_ (lU z hz) ((min_le_left ..).trans high)) t near
    refine ⟨nn,fun i => (zin i).trans inS.le,fun i _ => ?_⟩
    have e : Real.exp (-A) ≤ 1-S :=
      (Real.exp_le_exp.mpr (neg_le.mp room)).trans_eq (Real.exp_log (sub_pos.mpr inS))
    linarith only [zin i,e]
  intro v hv
  obtain ⟨Z,size,res,high⟩ := moon v hv y (fun i => ((hy i).unit v).le)
  refine ⟨Z,size,res,fun z hz => ?_⟩
  obtain ⟨mem,h⟩ := high z hz
  exact ⟨mem_union_right _ mem,safe v z ⟨nn,fun i => (res.unit i _ (hz i)).le,by simp [hv]⟩
    (lV z mem) ((min_le_right ..).trans ((val v).trans h))⟩


private def points (P : K → Pencil) (T : Finset (Param K)) : Finset (Pt P) :=
  T.biUnion (peers P)

private theorem Cloud.price {A δ ρ : ℝ} {J T}
    (cloud : Cloud x A δ ρ J T)
    (hA : 1 ≤ A)
    {a b t : ℝ} (ha : 0 ≤ a)
    {D L : ℕ}
    (ht : 0 ≤ t) (hρ : Real.exp (-t) < ρ)
    (hδ : δ ≤ Real.exp (-(6*A+a))/2)
    (big : D < J*L)
    {cost : ℝ}
    (arch_cost : sheets P + 5*A + Fintype.card K + (Fintype.card K)*(D*t) ≤ cost)
    (finite_cost : sheets P + 5*A + (Fintype.card K)*L*(6*A+a) ≤ cost)
    {f : Sec P} {c} (hf : f.Pure c) (deg : ∀ i, c i ≤ D)
    (test : ∀ p ∈ points P T, Real.exp (-A) ≤ v.abs (ptEval p x) →
      gauge v p a f ≤ Real.exp b)
    (m) :
    v.abs (f.coeff m) ≤ Real.exp (b+cost) := by
  have prices z (hz : z ∈ T) (s : Safe v x A z) :=
    disk_bound s.clean.1 s.clean.2 s.inside hA s.badge ha (fun p hp =>
      test p (mem_biUnion.mpr ⟨z,hz,hp⟩) (s.live p hp))
  by_cases hv : v.IsArch
  · let e := b + (sheets P + 5*A) + Fintype.card K
    apply (coeff_arch hf deg hv (b := e) ht hρ _ m).trans
    · exact Real.exp_le_exp.mpr (by unfold e; linarith only [arch_cost])
    intro w hw g
    exact cloud.arch v hv _ (regular_vector f g) _ (fun z hz s _ near =>
      entry_near (fun i => (near i).trans hδ) (prices z hz s g)) w hw
  obtain ⟨Z,size,res,safe⟩ := cloud.finite v hv
  refine coeff_finite hf res hv (L := L)
    (fun i => by rw [size]; exact (deg i).trans_lt big) (Real.exp_nonneg _) ?_ m
  intro z hz j hj g
  obtain ⟨h,s⟩ := safe z hz
  apply (prices z h s g j).trans
  have lt : ∑ i, (j i : ℝ) ≤ (Fintype.card K) * (L:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (hj i).le)
  apply Real.exp_le_exp.mpr
  linarith only [finite_cost,mul_le_mul_of_nonneg_right lt (show 0 ≤ 6*A+a by linarith)]


/-- Uniform finite probes for recovering coefficient bounds. The
discount parameter `a` can be chosen *after* the protection constant
`B`. The hypothesis need only hold at branches with protected center
value of the multiplier. -/
theorem recover (full : ∀ i, (P i).IsFull) (hx : x.Pure w) (ne : x ≠ 0)
    (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 ≤ a →
      ∃ G : Finset (Pt P), (∀ p ∈ G, ∀ i, p i ∈ Low (P i)) ∧
        ∀ᶠ n : ℕ in atTop, ∀ (v : AbsPlace) (f : Sec P) c, f.Pure c →
          (∀ i, c i ≤ D*n) → ∀ b : ℝ,
          (∀ p ∈ G, Real.exp (-B) ≤ v.abs (ptEval p x) → gauge v p a f ≤ Real.exp b) →
          ∀ m, v.abs (f.coeff m) ≤ Real.exp (b+n*ε) := by
  let t := ε/2/((Fintype.card K)*D+1)
  have ht : 0 < t := by positivity
  have small : (Fintype.card K)*D*t ≤ ε/2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨ρ,hρ,hi⟩ := exists_between (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  obtain ⟨_,g⟩ := guard_exists full hx ne
  obtain ⟨A,hA,get⟩ := build_cloud g ((Real.exp_pos _).trans hρ) hi
  have nn := zero_le_one.trans hA
  refine ⟨_,nn,fun a ha => ?_⟩
  let overhead := sheets P + 5*A + Fintype.card K
  obtain ⟨J,ready⟩ := side D (show 0 ≤ (Fintype.card K)*(6*A+a) by positivity) (half_pos he) overhead
  obtain ⟨T,cloud⟩ := get (Real.exp (-(6*A+a))/2) (by positivity) J
  refine ⟨points P T,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp hp
    exact peer_low (cloud.low z hz) h

  filter_upwards [ready] with n claim
  obtain ⟨L,big,price⟩ := claim
  intro v f c hf deg b test
  unfold overhead at price
  refine cloud.price hA ha ht.le hρ le_rfl big ?_ ?_ hf deg test
  · rw [Nat.cast_mul]
    have nn' : 0 ≤ (Fintype.card K)*(6*A+a)*L := by positivity
    linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n),nn',price]
  · linarith only [price,Nat.cast_nonneg (α := ℝ) (Fintype.card K),
      show 0 ≤ n*ε by positivity]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
