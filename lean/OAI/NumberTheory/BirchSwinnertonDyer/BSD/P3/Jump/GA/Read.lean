module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Recovery

/-!
# Reading a polydisc test in coefficients
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
open BSD.Common.Hodge

variable {p : Nat.Primes}

variable {ι J : Type} (N : Numbering ι J)

lemma pow_le (j : J) (i : ι) : N.pow j i ≤ N.n i :=
  Nat.lt_succ_iff.mp (N.idx j i).isLt

lemma pow_inj : Function.Injective N.pow :=
  fun _ _ h => N.idx.injective (funext fun i => Fin.ext (congrFun h i))

lemma oriented_le (rev : ι → Bool) (j i) :
    N.oriented rev j i ≤ N.n i := by
  unfold Numbering.oriented; split
  · exact Nat.sub_le ..
  · exact pow_le N j i

lemma oriented_inj (rev : ι → Bool) : Function.Injective (N.oriented rev) := by
  intro j k h
  refine pow_inj N (funext fun i => ?_)
  have := congrFun h i
  unfold Numbering.oriented at this
  split at this
  · have hj := pow_le N j i
    have hk := pow_le N k i
    omega
  exact this

variable [Fintype ι] [Fintype J]

section binomial
variable {K : Type} [CommRing K]

lemma sum_all (f : ι → ℕ → K) :
    ∑ j, ∏ i, f i (N.pow j i) = ∏ i, ∑ l : Fin (N.n i+1), f i l := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv N.idx _ _ fun _ => rfl

lemma binom {l n : ℕ} (hl : l ≤ n) (x y c : K) :
    ∑ j : Fin (n+1), (x^j.val * y^(n-j.val)) * Numbering.coeff j l c =
      (x+c*y)^l * y^(n-l) := by
  rw [add_pow, Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun j => (x^j * y^(n-j))*Numbering.coeff j l c)]
  rw [← Finset.sum_subset (Finset.range_mono (show l+1 ≤ n+1 by omega))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Numbering.coeff, show n-j = (l-j)+(n-l) by omega, pow_add, mul_pow]
    ring
  · intro j _ hj
    rw [Finset.mem_range] at hj
    rw [Numbering.coeff, Nat.choose_eq_zero_of_lt (by omega)]
    simp

open Polynomial in
private lemma cancel {l n : ℕ} (hl : l ≤ n) (k : ℕ) (c : K) :
    ∑ j : Fin (n+1), Numbering.coeff k j (-c) * Numbering.coeff j l c =
      if k = l then 1 else 0 := by
  have h := binom hl (X + C (-c)) 1 (C c)
  simp only [one_pow, mul_one] at h
  rw [show (X + C (-c) + C c) = X by simp] at h
  have hc := congrArg (fun P => P.coeff k) h
  rw [finsetSum_coeff, coeff_X_pow] at hc
  refine Eq.trans ?_ hc
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Numbering.coeff j l (C c) = C (Numbering.coeff j l c) by
    simp [Numbering.coeff]]
  rw [coeff_mul_C, coeff_X_add_C_pow, Numbering.coeff]
  ring

theorem read_expand [DecidableEq J] (rev : ι → Bool) (c : ι → K) :
    N.read rev c * N.expand rev c = 1 := by
  rw [mul_eq_one_comm]
  ext k l
  simp only [Matrix.mul_apply, Numbering.expand, Numbering.read, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  rw [sum_all N (fun i j =>
    Numbering.coeff (N.oriented rev k i) j (-c i) *
      Numbering.coeff j (N.oriented rev l i) (c i))]
  simp_rw [cancel (oriented_le N rev l _)]
  rw [Matrix.one_apply]
  split
  next e => simp [e]
  next ne =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ((oriented_inj N rev).ne ne)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (_root_.ite_eq_right hi)

end binomial

open Disc

section disc
variable {d : Disc p} {c : Cp p}

/-- Homogeneous binary monomial in the reading coordinate. -/
@[expose] def slot (d : Disc p) (n : ℕ) (c z : Cp p) (k : ℕ) :=
  num d.rev c z ^ k * den d.rev z ^ (n-k)

private lemma mem (hc : d.Near c) (z : Cp p) :
    z ∈ d.region ↔ V (-d.e) (den d.rev z) ∧ V (d.r-d.e) (num d.rev c z) := by
  change (_ ∧ V _ (num d.rev d.c z)) ↔ _
  have eq : num d.rev d.c z - num d.rev c z = (c-d.c)*den d.rev z := by
    unfold num den; split <;> ring
  refine and_congr_right fun h => ?_
  have hnear : V d.r (c-d.c) := le_of_lt hc
  have h' : V (d.r-d.e) (num d.rev d.c z - num d.rev c z) := by
    rw [eq, sub_eq_add_neg]
    exact hnear.mul h
  exact ⟨fun hx => by simpa using hx.sub h', fun hx => by simpa using h'.add hx⟩

lemma slot_bound (hc : d.Near c) {n k : ℕ} (hk : k ≤ n) {z} (hz : z ∈ d.region) :
    V (k*d.r - n*d.e) (slot d n c z k) := by
  obtain ⟨h1,h2⟩ := (mem hc z).mp hz
  exact ((h2.pow k).mul (h1.pow (n-k))).mono (by rw [Nat.cast_sub hk]; linarith)

private lemma near_boundary (hc : d.Near c) {ε : ℝ} (hε : 0 < ε)
    (B : Finset (WithTop ℝ)) :
    ∃ z ∈ d.region, ∃ (x : Cp p) (s u : ℝ),
      num d.rev c z = x * den d.rev z ∧ valp p x = ↑s ∧
      s ≤ d.r + ε ∧ valp p x ∉ B ∧
      valp p (den d.rev z) = ↑(-u) ∧ d.e-ε ≤ u := by
  cases h : d.rev
  · obtain ⟨x,s,h1,h2,hx,hB⟩ := dense p (show d.r < d.r+ε by linarith) B
    refine ⟨x+c, ?_, x,s,0, by simp [num,den],hx,h2.le,hB, by simp [den],
      by rw [d.forward h]; linarith⟩
    simp [mem hc, h, den,num,d.forward h,V,hx,h1.le]
  obtain ⟨x,s,u,hx,hs,hB,hsum,hu,hue,hdepth⟩ :
      ∃ (x : Cp p) (s u : ℝ),
        valp p x = ↑s ∧ s ≤ d.r+ε ∧ valp p x ∉ B ∧
        valp p (x+c) = ↑u ∧ d.e-ε ≤ u ∧ u ≤ d.e ∧ d.r-d.e ≤ s-u := by
    unfold Near at hc
    rcases (d.backward h).2 with ⟨hv,hlt⟩|⟨hz,he⟩
    · obtain ⟨x,s,h1,h2,hx,hB⟩ := dense p (show d.r < d.r+ε by linarith) B
      refine ⟨x,s,d.e,hx,h2.le,hB,?_,by linarith,le_rfl,by linarith⟩
      have hc' : valp p c = ↑d.e :=
        (close_eq (hv.trans_lt ((WithTop.coe_lt_coe.mpr hlt).trans hc))).trans hv
      refine (close_eq ?_).trans hc'
      rw [hc', add_sub_cancel_right, hx]
      exact WithTop.coe_lt_coe.mpr (hlt.trans h1)
    · obtain ⟨x,s,h1,h2,hx,hB⟩ := dense p (show d.r-ε < d.r by linarith) B
      refine ⟨x,s,s,hx,by linarith,hB,?_,by linarith,by linarith,by linarith⟩
      refine (close_eq ?_).trans hx
      rw [hx,add_sub_cancel_left]
      have : V d.r c := by
        simpa using V.add (show V d.r (c-d.c) from hc.le) hz
      exact (WithTop.coe_lt_coe.mpr h2).trans_le this
  let z := (x+c)⁻¹
  have hz : valp p z = ↑(-u) := by unfold z; rw [AddValuation.map_inv,hsum]; rfl
  have hn : num true c z = x*den true z := by
    change 1-c*z = x*z
    rw [sub_eq_iff_eq_add, ← add_mul, mul_inv_cancel₀]
    exact (valp_lt_top p).mp (hsum.trans_lt (WithTop.coe_lt_top _))
  refine ⟨z, ?_, x,s,u,hn,hx,hs,hB,hz,hu⟩
  rw [mem hc, h, hn]
  have hz' : V (-u) (den true z) := hz.ge
  exact ⟨hz'.mono (by linarith), ((show V s x from hx.ge).mul hz').mono (by linarith)⟩

lemma slot_read (hc : d.Near c) {n : ℕ} {α : Type}
    (S : Finset α) (k : α → ℕ) (hk : ∀ i ∈ S, k i ≤ n)
    (f : α → Cp p) {m : ℝ}
    (h : ∀ z ∈ d.region, V m (∑ i ∈ S, f i * slot d n c z (k i)))
    (j : ℕ) :
    V (m - (j*d.r - n*d.e)) (∑ i ∈ S with k i = j, f i) := by
  classical
  let P := series S k f
  rw [← coeff_series]
  change V _ (P.coeff j)
  obtain ⟨r,hr⟩ := factors P _ rfl
  by_contra he
  have he : valp p (P.coeff j) < ↑(m - (j*d.r - n*d.e)) := not_le.mp he
  obtain ⟨w,hw⟩ := WithTop.ne_top_iff_exists.mp (he.trans (WithTop.coe_lt_top _)).ne
  let ε := (m - (j*d.r - n*d.e) - w) / ((j:ℝ)+n+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr (WithTop.coe_lt_coe.mp (hw.trans_lt he))) (by positivity)
  obtain ⟨z,hz,x,s,u,hn,hx,hs,hB,hd,hu⟩ :=
    near_boundary hc hε (Finset.univ.image fun i => valp p (r i))
  have hprod : V m (den d.rev z ^ n * P.eval x) := by
    convert h z hz using 1
    rw [eval_series, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [slot, hn, mul_pow, mul_assoc _ (_^_) _, ← pow_add, Nat.add_sub_of_le (hk i hi)]
    ring
  have hv := hprod.cancel (b := n * -u) (by
    rw [AddValuation.map_pow,hd, ← WithTop.coe_nsmul, nsmul_eq_mul])
  have hd' : ∀ i ∈ Finset.univ, 0 ≤ (0 : ℝ) ∧ valp p (x-r i) ≤ ↑(s+0) := by
    intro i hi
    rw [add_zero]
    exact ⟨le_rfl, (sub_le_left (fun e => hB (Finset.mem_image.mpr ⟨i,hi,e.symm⟩))).trans hx.le⟩
  have hle := WithTop.coe_le_coe.mp ((coeff_from_eval hr (show V s x from hx.ge)
    hv (fun _ => 0) hd' j).trans hw.ge)
  simp only [Finset.sum_const_zero] at hle
  have eq : ε*(j+n+1) = m - (j*d.r - n*d.e) - w := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

end disc

variable (g : Gauss p ι) (c : ι → Cp p)

omit [Fintype ι] [Fintype J] in
private lemma expand_one (z : ι → Cp p) (k i) :
    ∑ j : Fin (N.n i + 1),
      slot (g.disc i) (N.n i) (c i) (z i) j *
      Numbering.coeff j (N.oriented g.rev k i) (c i) = z i ^ N.pow k i := by
  unfold slot
  rw [binom (oriented_le N g.rev k i)]
  unfold Numbering.oriented Gauss.rev
  cases (g.disc i).rev
  · simp [num,den]
  · simp [num,den,Nat.sub_sub_self (pow_le N k i)]

lemma expand (x : J → Cp p) (z : ι → Cp p) :
    ∑ k, x k * ∏ i, z i ^ N.pow k i =
      ∑ j, (N.read g.rev c).mulVec x j *
        ∏ i, slot (g.disc i) (N.n i) (c i) (z i) (N.pow j i) := by
  simp only [Matrix.mulVec, dotProduct, Numbering.read, Matrix.of_apply, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← expand_one N g c z k]
  rw [← sum_all N (fun i j =>
    slot (g.disc i) (N.n i) (c i) (z i) j * Numbering.coeff j (N.oriented g.rev k i) (c i)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.prod_mul_distrib]; ring

theorem feasible_iff {a : ι → Marker.Ori} {k} (hN : N.Exact a k)
    (hc : ∀ i, (g.disc i).Near (c i)) (x : J → Cp p) :
    g.Feasible a k N c x ↔
      ∀ z ∈ polydisc g.disc, V (k*g.b) (∑ j, x j * ∏ i, z i ^ N.pow j i) := by
  classical
  let cost j i := N.pow j i * (g.disc i).r - N.n i * (g.disc i).e
  unfold Numbering.Exact at hN
  have eq (j) : k*g.price a - g.weight N j = k*g.b - ∑ i, cost j i := by
    simp_rw [Gauss.price, Gauss.weight, cost, hN, Finset.sum_sub_distrib,
      mul_add, Finset.mul_sum, ← mul_assoc]
    ring
  simp_rw [expand N g c, Gauss.Feasible, eq]
  constructor
  · intro h z hz
    refine V.sum fun j _ => (V.mul (h j) (V.prod (w := cost j) ?_)).mono (by linarith)
    exact fun i _ => slot_bound (hc i) (pow_le N j i) (hz i)
  intro h j
  refine tensor (fun _ => 0) (fun z i => z i ∈ (g.disc i).region)
    (fun z i => slot (g.disc i) (N.n i) (c i) (z i)) ?_
    Finset.univ N.pow ((N.read g.rev c).mulVec x) (pow_inj N)
    j (Finset.mem_univ _) (cost j) ?_ (k*g.b) h
  · intro B _ z hz y hy i hi
    rw [hy i hi]; exact ⟨hz i hi,rfl⟩
  · intro i B _ _ _ _ _ S _ f m H
    exact slot_read (hc i) S _ (fun _ _ => pow_le N _ _) f (by simpa using H) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
