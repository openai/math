module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.DepthTime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Vane.Delta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Vane.Gates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial BSD.Bound BSD.Depth

namespace BSD.P3.Vol.Bit.Vane

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [CostCat 𝒞]
    [Linear ℝ 𝒞] [CostLinear ℝ 𝒞]
    {I : Type*} {X : I → PropCat 𝒞}
    {u : I → ℝ} {l : I → Label} {ε : ℝ} {B : ∀ i, Bit (X i)}

def FastCable (T : Desk) {A : PropCat 𝒞} (F : Bit A) (a b d : ℕ) :=
  ∀ last p x, Test T.m a p → x ∈ Set.Icc 0 (span T.m b) →
    Fast T a b last d (cable F a b last p x)

lemma merge {T : Desk} {A : PropCat 𝒞} {F : Bit A} {a c b d : ℕ}
    (h₁ : T.l.a = 0) (h₂ : T.l.b = 0) (hal : Alloc T.Φ T.v A.toShape)
    (ha : a ≤ c) (hb : c < b)
    (hl : FastCable T F a c d) (hr : FastCable T F c b d) :
    FastCable T F a b (d+3) := by
  intro last p x hp hx
  rw [cable_split F ha hb _ hp.1]
  apply Fast.add
  · apply Fast.mono (d := d+1) _ (Nat.le_succ _)
    apply Fast.add
    · cases last
      · exact (hl false _ _ hp (nest _ hb.le hx)).left hb.le
      · exact Fast.zero
    · exact (hr last _ _ (hp.mono ha) hx).right ha
  · apply Fast.sum (by simp)
    intro j
    exact Fast.mul h₁ h₂ hal (hl false _ _ hp (node_mem ..))
      (hr last _ _ (test_card ..) hx) ha hb.le

lemma traverse {T : Desk} {A : PropCat 𝒞} {F : Bit A} {a b D N : ℕ}
    (h₁ : T.l.a = 0) (h₂ : T.l.b = 0) (hal : Alloc T.Φ T.v A.toShape)
    (hleaf : ∀ j < N, FastCable T F j (j+1) 0)
    (hn : b ≤ N) (ha : a < b) (hd : b ≤ a + 2^D) :
    FastCable T F a b (D*3) := by
  induction D generalizing a b with
  | zero =>
    have : b = a+1 := by simpa using le_antisymm hd ha
    subst b
    exact hleaf a hn
  | succ D ih =>
    rw [pow_succ] at hd
    rw [Nat.succ_mul]
    by_cases h : b ≤ a + 2^D
    · exact fun _ _ _ hp hx => (ih hn ha h _ _ _ hp hx).mono (by omega)
    exact merge h₁ h₂ hal (by omega) (lt_of_not_ge h)
      (ih (by omega) (Nat.lt_add_of_pos_right (by positivity)) le_rfl)
      (ih hn (by omega) (by omega))

def desk (P Φ : Growth) (δ v : ℝ) (l : Label) (m : ℕ) : Desk :=
  ⟨P,Φ,δ,v,m,l⟩

variable {N m : I → ℕ}

lemma step (h : Propagation u l ε B)
    {j : I → ℕ} (hj : Moderate u fun i => j i)
    (hm : Moderate u fun i => m i)
    (last : I → Bool) (p : I → ℝ[X]) (x : I → ℝ)
    (hp : ∀ i, Test (m i) (j i) (p i))
    (hx : ∀ i, x i ∈ Set.Icc 0 (span (m i) (j i+1))) :
    PWt u l (fun i => -((Real.log 2 - ε)*j i))
      (fun i => (cable (B i) (j i) (j i+1) (last i) (p i) (x i)).asHom.mat) := by
  simp only [cable_step]
  have hc : Poly u (fun i => ell (level (m i))) := by
    unfold level mark
    growth_bound
  apply ((h.bit_at j hj).smul
    (a := fun i => (p i).eval (x i + mesh (j i+1)) - (p i).eval (x i))
    (e := fun i => ell (level (m i)) + -(Real.log 2 * (j i+1 : ℕ))) ?_).of_le_add hc
  · intro i
    push_cast
    linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  · intro i
    rw [Real.norm_eq_abs, Real.exp_add, exp_ell, ← mesh_exp]
    exact ((hp i).delta (hx i)).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self (level (m i))]) (mesh_pos _).le)

structure Query (N m : I → ℕ) where
  i : I
  j : ℕ
  hj : j < N i
  last : Bool
  p : ℝ[X]
  x : ℝ
  hp : Test (m i) j p
  hx : x ∈ Set.Icc 0 (span (m i) (j+1))

lemma leaf (h : Propagation u l ε B)
    (hN : Moderate u fun i => N i)
    (hm : Moderate u fun i => m i) (Φ : Growth) :
    ∃ P : Growth, ∀ i j, j < N i →
      FastCable (desk P Φ (Real.log 2 - ε) (u i) (l i) (m i)) (B i) j (j+1) 0 := by
  have hj : Moderate (fun q : Query N m => u q.i) (fun q => q.j) :=
    (hN.comp Query.i).of_le' fun q => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast q.hj.le
  obtain ⟨P,hP⟩ := weight_iff.mp (step (h.reindex Query.i) hj (hm.comp Query.i)
    Query.last Query.p Query.x Query.hp Query.hx).entries.weight
  refine ⟨P, ?_⟩
  intro i j hj last p t hp ht D _ x y r h' hh hb
  specialize hP ⟨⟨i,j,hj,last,p,t,hp,ht⟩,x,y⟩ h' hh
  rw [abs_of_nonneg (Entry.param_nonneg ..)] at hP
  refine ⟨_, le_rfl, {j}, ⟨Finset.singleton_nonempty _, by simp, by simp⟩, ?_⟩
  rw [gain, sub_self, zero_div, sub_zero, fee, Finset.sum_singleton]
  by_contra! hr
  refine hb.not_ge ((ocost_mono _ (le_trans ?_ hr)).trans hP)
  conv_rhs => rw [sub_eq_add_neg (budget ..), ← add_assoc, add_comm, ← add_assoc]
  apply add_le_add le_rfl
  unfold budget
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (margin_nn ..))
  apply P.mono
  exact add_le_add (add_le_add (add_le_add le_rfl
    (ell_le_iff.mpr ((le_max_left ..).trans (le_abs_self _))))
    (ell_le_iff.mpr ((le_max_right ..).trans (le_abs_self _))))
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (margin_nn ..)))

def cap (δ H : ℝ) := (δ⁻¹*H+1)*H

lemma fee_bound {δ H : ℝ} (hd : 0 < δ) (hh : 0 ≤ H) (s : Finset ℕ) :
    fee δ s H ≤ cap δ H := by
  let n := ⌈δ⁻¹*H⌉₊
  let t := Finset.range n
  calc
    _ ≤ ∑ j ∈ s, if j ∈ t then H else 0 := Finset.sum_le_sum fun j _ => by
      split
      · exact sub_le_self _ (by positivity)
      · rename_i hj
        have h : n ≤ j := le_of_not_gt (mt Finset.mem_range.mpr hj)
        exact sub_nonpos.mpr ((inv_mul_le_iff₀ hd).mp ((Nat.le_ceil _).trans
          (Nat.cast_le.mpr h)))
    _ = ∑ _ ∈ s ∩ t, H := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hh
      have h := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := t))
      rw [Finset.card_range] at h
      exact (Nat.cast_le.mpr h).trans (Nat.ceil_lt_add_one (by positivity)).le

lemma sparse_fee {δ H : ℝ} (hd : 0 < δ) (hh : 0 ≤ H)
    {a b : ℕ} {last : Bool} {s : Finset ℕ} (hs : Sparse a b last s) :
    fee δ s H ≤ -(δ*(if last then b-1 else a : ℕ)) + (H + cap δ H) := by
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ s, (if last then b-1 else a) ≤ j := by
    split
    · exact ⟨_, hs.stop (by assumption), le_rfl⟩
    · obtain ⟨j,hj⟩ := hs.ne
      exact ⟨j,hj,(Finset.mem_Ico.mp (hs.sub hj)).1⟩
  have he : fee δ s H = H - δ*j + fee δ (s.erase j) H :=
    (s.add_sum_erase _ hj).symm
  linarith only [he, fee_bound hd hh (s.erase j),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj') hd.le]

/-- Total fee (modulo the digit saving), net of the excursion, is
polynomially bounded. -/
lemma absorb (hK : Moderate u (fun i => (l i).K))
    (hm : Moderate u fun i => m i)
    {D : I → ℕ} (hD : Poly u fun i => D i)
    (P Φ : Growth) {δ : ℝ} (hd : 0 < δ) :
    ∃ Q : Growth, ∀ i (x y h M : ℝ), 0 ≤ h →
      max |x| |y| ≤ M → ∀ a b last s, Sparse a b last s →
      gain (l i) x y M + fee δ s (budget (desk P Φ δ (u i) (l i) (m i)) M h (D i)) ≤
        -(δ*(if last then b-1 else a : ℕ)) + (l i).phi x y +
          Q (|u i| + ell x + ell y + h) := by
  let cost i h M := budget (desk P Φ δ (u i) (l i) (m i)) M h (D i)
  have h : Poly (fun p : I × ℝ × ℝ × ℝ × ℝ =>
      |u p.1| + ell p.2.1 + ell p.2.2.1 + |p.2.2.2.1| + ell p.2.2.2.2)
      (fun p =>
        let H := cost p.1 p.2.2.2.1 (max |p.2.1| |p.2.2.1| + p.2.2.2.2 * (l p.1).K)
        H + cap δ H) := by
    dsimp only [cost, budget, margin, allocAt, width, desk, cap]
    growth_bound
  obtain ⟨T,hT⟩ := h
  obtain ⟨Q,hQ⟩ := Growth.ell_absorb_scaled 0 T zero_lt_one
  refine ⟨Q, fun i x y h M hh hM a b last s hs => ?_⟩
  let t := (M-max |x| |y|)/(l i).K
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hM) (l i).pos.le
  specialize hT (i,x,y,h,t)
  dsimp at hT
  rw [show max |x| |y| + t * (l i).K = M by
        unfold t; rw [div_mul_cancel₀ _ (l i).pos.ne', add_sub_cancel],
      abs_of_nonneg hh,
      abs_of_nonneg (show 0 ≤ |u i| + ell x + ell y + h + ell t by positivity)] at hT
  specialize hQ le_rfl ((le_abs_self _).trans hT)
  simp only [Growth.zero_apply, one_mul, zero_add, abs_of_nonneg ht] at hQ
  have hc : 0 ≤ cost i h M :=
    add_nonneg ((desk ..).P.nonneg _) (mul_nonneg (Nat.cast_nonneg _) (margin_nn ..))
  unfold gain
  change _ + fee δ s (cost i h M) ≤ _
  unfold t at hQ
  linarith only [hQ,sparse_fee hd hc hs]

/-- Consecutive products minus plain restriction, or consecutive
products ending with just the correction at the last step. -/
lemma cable_wt (h : Propagation u l ε B)
    {a b : I → ℕ} (hab : ∀ i, a i < b i)
    (hb : Moderate u fun i => b i)
    (hm : Moderate u fun i => m i)
    (last : I → Bool) (p : I → ℝ[X]) (x : I → ℝ)
    (hp : ∀ i, Test (m i) (a i) (p i))
    (hx : ∀ i, x i ∈ Set.Icc 0 (span (m i) (b i))) :
    PWt u l (fun i => -((Real.log 2 - ε)*(if last i then b i - 1 else a i : ℕ)))
      (fun i => (cable (B i) (a i) (b i) (last i) (p i) (x i)).asHom.mat) := by
  obtain ⟨D,hD,hd⟩ := height_exists hb
  obtain ⟨Φ,hΦ⟩ := alloc h.source
  obtain ⟨P,hP⟩ := leaf h hb hm Φ
  obtain ⟨Q,hQ⟩ := absorb h.regular.K hm (D := fun i => D i * 3)
    (by push_cast; growth_bound) P Φ (sub_pos.mpr h.lt)
  refine ⟨h.source,h.source,h.regular,weight_iff.mpr ⟨Q, ?_⟩⟩
  rintro ⟨i,j,k⟩ t ht
  rw [abs_of_nonneg (Entry.param_nonneg ..)]
  refine not_bad.mp fun hb => ?_
  obtain ⟨M,hM,s,hs,hb⟩ := traverse (T := desk P Φ _ _ (l i) _) (h.a i) (h.b i) (hΦ i)
    (hP i) le_rfl (hab i) (D := D i) ((hd i).le.trans (Nat.le_add_left ..))
    (last i) _ _ (hp i) (hx i) _ le_rfl j k _ _ ht hb
  exact hb.not_ge (hQ i _ _ _ _ (zero_le_one.trans ht) hM _ _ _ _ hs)

end BSD.P3.Vol.Bit.Vane

end OAI.NumberTheory.BirchSwinnertonDyer
