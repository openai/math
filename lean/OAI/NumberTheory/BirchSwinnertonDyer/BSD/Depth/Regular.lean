module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.Depth

variable {I J : Type*} {u v : I → ℝ} {l m : I → Label}

namespace Regular

lemma const (u : I → ℝ) (l : Label) : Regular u (fun _ => l) :=
  ⟨.const .., .const .., .const ..⟩

lemma reindex (h : Regular u l) (r : J → I) :
    Regular (fun j => u (r j)) (fun j => l (r j)) :=
  ⟨h.a.comp r, h.b.comp r, h.logK.comp r⟩

lemma mono (h : Regular u l) (hv : Poly v u) : Regular v l :=
  ⟨h.a.mono hv, h.b.mono hv, h.logK.mono hv⟩

lemma K (h : Regular u l) : Moderate u (fun i => (l i).K) :=
  h.logK.exp.congr fun i => Real.exp_log (l i).pos

lemma invK (h : Regular u l) : Moderate u (fun i => (l i).K⁻¹) :=
  h.logK.neg.exp.congr fun i => by rw [Real.exp_neg, Real.exp_log (l i).pos]

private lemma poly_log_max {f g : I → ℝ} (hf : Poly u (fun i => Real.log (f i)))
    (hg : Poly u (fun i => Real.log (g i))) :
    Poly u (fun i => Real.log (max (f i) (g i))) :=
  (hf.abs.max hg.abs).of_le' fun i => by
    rcases max_choice (f i) (g i) with h|h
    · rw [h]; exact le_max_left ..
    · rw [h]; exact le_max_right ..

lemma sup (h : Regular u l) (k : Regular u m) :
    Regular u (fun i => l i ⊔ m i) :=
  ⟨h.a.min k.a, h.b.max k.b, poly_log_max h.logK k.logK⟩

lemma mul (h : Regular u l) (k : Regular u m) :
    Regular u (fun i => l i * m i) := by
  refine ⟨h.a.add k.a, h.b.add k.b, ?_⟩
  simp only [Label.mul_K]
  refine poly_log_max h.logK ((h.a.neg.add k.logK).congr fun i => ?_)
  rw [Real.log_mul (Real.exp_pos _).ne' (m i).pos.ne', Real.log_exp]

lemma s (h : Regular u l) {y} (hy : Moderate u y) :
    Moderate u (fun i => (l i).s (y i)) :=
  (h.a.neg.exp.mul hy).max (h.b.neg.exp.mul hy)

lemma phi (h : Regular u l) {x y} (hx : Moderate u x) (hy : Moderate u y) :
    Moderate u (fun i => (l i).phi (x i) (y i)) :=
  (((hx.sub (h.s hy)).max (.const _ 0)).mul h.invK).neg

private lemma sum_abs_bound {n : ℕ} {f : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k, |f k| ≤ B) (s : Finset (Fin n)) :
    |∑ k ∈ s, f k| ≤ n * B := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ (fun k _ => h k)).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact_mod_cast (show s.card ≤ n from by simpa using s.card_le_univ)

private lemma poly_sum {n : I → ℕ} (hn : Poly u (fun i => n i))
    {f : ∀ i, Fin (n i) → ℝ}
    (h : Poly (fun p : Σ i, Fin (n i) => u p.1) (fun p => f p.1 p.2)) :
    Poly u (fun i => ∑ k, f i k) := by
  obtain ⟨P,hP⟩ := h
  exact (hn.mul ((Poly.refl _).abs.growth P)).of_le'
    (fun i => sum_abs_bound (P.nonneg _) (fun k => hP ⟨i,k⟩) _)

lemma chain {n : I → ℕ} (hn : Poly u (fun i => n i))
    {l : ∀ i, Fin (n i) → Label}
    (h : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)) :
    Regular u (fun i => Label.chain (l i)) := by
  constructor
  · simp only [Label.chain_a]; exact poly_sum hn h.a
  · simp only [Label.chain_b]; exact poly_sum hn h.b
  · obtain ⟨P,hP⟩ := h.a
    obtain ⟨Q,hQ⟩ := h.logK
    have t := (Poly.refl u).abs
    apply ((hn.mul (t.growth P)).add (t.growth Q)).of_le'
    intro i
    simp only [Label.chain]
    split
    · next hne =>
      obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup' hne
        (fun k => Real.exp (-(∑ j ∈ Finset.univ.filter (· < k), (l i j).a)) * (l i k).K)
      rw [hk, Real.log_mul (Real.exp_pos _).ne' (l i k).pos.ne', Real.log_exp]
      refine (abs_add_le ..).trans (add_le_add ?_ (hQ ⟨i,k⟩))
      rw [abs_neg]
      exact sum_abs_bound (P.nonneg _) (fun j => hP ⟨i,j⟩) _
    · rw [Real.log_one, abs_zero]; positivity

end Regular

namespace Label

private def pref {n : ℕ} (t : Fin n → ℝ) (v : Fin (n+1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < v.val), t k

private lemma pref_first {n : ℕ} (t : Fin n → ℝ) : pref t fstV = 0 := by simp [pref]

private lemma pref_last {n : ℕ} (t : Fin n → ℝ) : pref t lastV = ∑ k, t k := by simp [pref]

private lemma pref_step {n : ℕ} (t : Fin n → ℝ) (v : Fin n) :
    pref t (tgt v) = pref t (src v) + t v := by
  have he : (Finset.univ.filter (fun k : Fin n => k.val < (tgt v).val)) =
      insert v (Finset.univ.filter (fun k : Fin n => k.val < (src v).val)) := by
    ext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  unfold pref
  rw [he, Finset.sum_insert (by simp), add_comm]

private lemma telescoping {n : ℕ} (f : Fin (n+1) → ℝ) :
    ∑ k, (f (src k) - f (tgt k)) = f fstV - f lastV := by
  rw [Finset.sum_sub_distrib]
  linarith [sum_src f, sum_tgt f]

lemma phi_iff {l : Label} {x y p : ℝ} :
    -l.phi x y ≤ p ↔ x - l.s y ≤ p * l.K ∧ 0 ≤ p := by
  rw [phi, neg_neg, div_le_iff₀ l.pos, max_le_iff,
    mul_nonneg_iff_of_pos_right l.pos]

lemma delay_le {l : Label} {t : ℝ} (h : t ∈ Set.Icc l.a l.b) (x : ℝ) :
    Real.exp (-t) * x ≤ l.s x := by
  rcases le_total 0 x with hx|hx
  · rw [s_of_nonneg _ hx]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h.1)) hx
  · rw [s_of_nonpos _ hx]
    exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (neg_le_neg h.2)) hx

lemma delay_choice (l : Label) (x : ℝ) :
    ∃ t ∈ Set.Icc l.a l.b, l.s x = Real.exp (-t) * x := by
  rcases le_total 0 x with hx|hx
  · exact ⟨_, ⟨le_rfl, l.ab⟩, s_of_nonneg _ hx⟩
  · exact ⟨_, ⟨l.ab, le_rfl⟩, s_of_nonpos _ hx⟩

/-- Propagation along an arbitrary finite chain, including the empty one. -/
lemma ChainBound.phi {n : ℕ} {l : Fin n → Label} {m}
    (h : ChainBound l m) (x : Fin (n+1) → ℝ) :
    ∑ k, (l k).phi (x (src k)) (x (tgt k)) ≤ m.phi (x fstV) (x lastV) := by
  choose t ht he using (fun k => (l k).delay_choice (x (tgt k)))
  have hmem : ∑ k, t k ∈ Set.Icc m.a m.b :=
    ⟨h.lo.trans (Finset.sum_le_sum fun k _ => (ht k).1),
     (Finset.sum_le_sum fun k _ => (ht k).2).trans h.hi⟩
  let p k := -(l k).phi (x (src k)) (x (tgt k))
  have hp k : 0 ≤ p k := neg_nonneg.mpr (phi_nonpos ..)
  let f v := Real.exp (-pref t v) * x v
  have step (k : Fin n) : f (src k) - f (tgt k) ≤ p k * m.K := by
    have hK : Real.exp (-pref t (src k)) * (l k).K ≤ m.K := by
      refine le_trans ?_ (h.budget k)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (l k).pos.le
      exact Finset.sum_le_sum (fun j _ => (ht j).1)
    calc
      _ = Real.exp (-pref t (src k)) * (x (src k) - (l k).s (x (tgt k))) := by
        unfold f; rw [pref_step, neg_add, Real.exp_add, he]; ring
      _ ≤ Real.exp (-pref t (src k)) * (p k * (l k).K) :=
        mul_le_mul_of_nonneg_left (phi_iff.mp le_rfl).1 (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hK (hp k)
  rw [← neg_le_neg_iff, phi_iff, ← Finset.sum_neg_distrib]
  refine ⟨?_, Finset.sum_nonneg (fun k _ => hp k)⟩
  calc
    _ ≤ f fstV - f lastV := by
      unfold f
      rw [pref_first, pref_last, neg_zero, Real.exp_zero, one_mul]
      exact sub_le_sub_left (delay_le hmem _) _
    _ ≤ _ := by
      rw [← telescoping, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => step k

end Label

namespace Label

private def tax (l : Label) (p : ℝ) : ℝ :=
  1 + (|l.a| + |l.b|) + ell (p * l.K)

private def ep (x : ℝ) : ℝ := ell (max x 0)

private lemma ep_le (x : ℝ) : ep x ≤ ell x :=
  ell_le_iff.mpr (by rw [abs_of_nonneg (le_max_right ..)]; exact max_le (le_abs_self _) (abs_nonneg _))

private lemma ep_le_of {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) : ep x ≤ ell y :=
  ell_le_iff.mpr (by rw [abs_of_nonneg (le_max_right ..), abs_of_nonneg hy]; exact max_le h hy)

private lemma step {l : Label} {x y p : ℝ} (h : -l.phi x y ≤ p) :
    ep x ≤ ep y + tax l p ∧ ep (-y) ≤ ep (-x) + tax l p := by
  obtain ⟨t,ht,e⟩ := l.delay_choice y
  have ht' : |t| ≤ |l.a| + |l.b| := by
    rw [abs_le]; constructor
    · exact le_trans (by linarith [neg_le_abs l.a, abs_nonneg l.b]) ht.1
    · exact ht.2.trans (by linarith [le_abs_self l.b, abs_nonneg l.a])
  obtain ⟨he,hp⟩ := phi_iff.mp h
  rw [e] at he
  have himp : 0 ≤ p*l.K := mul_nonneg hp l.pos.le
  constructor
  · calc
      _ ≤ ell (Real.exp (-t) * max y 0 + p*l.K) := by
        apply ep_le_of (by positivity)
        linarith [mul_le_mul_of_nonneg_left (le_max_left y 0) (Real.exp_pos (-t)).le]
      _ ≤ _ := by
        refine (ell_add ..).trans ?_
        have h := ell_exp (-t)
        rw [abs_neg] at h
        unfold tax ep
        linarith [ell_mul (Real.exp (-t)) (max y 0)]
  · calc
      _ ≤ ell (Real.exp t * (max (-x) 0 + p*l.K)) := by
        apply ep_le_of (by positivity)
        rw [← div_le_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
        linarith [le_max_left (-x) 0]
      _ ≤ _ := by
        refine (ell_mul ..).trans ?_
        unfold tax ep
        linarith [ell_add (max (-x) 0) (p*l.K), ell_exp t]

private lemma bound {n} (x : Fin (n+1) → ℝ) (l : Fin n → Label)
    {p b : ℝ} (h : ∀ k, -(l k).phi (x (src k)) (x (tgt k)) ≤ p)
    (hb : 0 ≤ b) (ht : ∀ k, tax (l k) p ≤ b)
    (i : Fin (n+1)) :
    ell (x i) ≤ ell (x fstV) + ell (x lastV) + n*b := by
  have hi₀ : 0 ≤ i.val * b := by positivity
  have hi₁ : i.val * b ≤ n * b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt) hb
  rcases le_total 0 (x i) with hx|hx
  · have hm : Monotone (fun j => ep (x j) + j.val * b) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro k
      change ep (x (src k)) + k.val * b ≤ ep (x (tgt k)) + ((k.val+1:ℕ):ℝ)*b
      push_cast
      linarith [(step (h k)).1, ht k]
    have hi := hm (show i ≤ lastV from Nat.le_of_lt_succ i.isLt)
    change ep (x i) + i.val * b ≤ ep (x lastV) + n*b at hi
    have he : ep (x i) = ell (x i) := by rw [ep, max_eq_left hx]
    linarith [ep_le (x lastV), ell_nonneg (x fstV)]
  · have hm : Monotone (fun j => -ep (-x j) + j.val * b) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro k
      change -ep (-x (src k)) + k.val * b ≤ -ep (-x (tgt k)) + ((k.val+1:ℕ):ℝ)*b
      push_cast
      linarith [(step (h k)).2, ht k]
    have hi := hm (show fstV ≤ i from Nat.zero_le _)
    change -ep (-x fstV) + ((0:ℕ):ℝ)*b ≤ -ep (-x i) + i.val * b at hi
    push_cast at hi
    have he : ep (-x i) = ell (x i) := by rw [ep, max_eq_left (neg_nonneg.mpr hx), ell_neg]
    have hstart := ep_le (-x fstV)
    rw [ell_neg] at hstart
    linarith [ell_nonneg (x lastV)]

/-- Excursion bound. If the endpoint depths are moderate, and propagation
costs at most a moderate amount at every individual step, all intermediate
depths are moderate. -/
lemma excursion {n : I → ℕ} (hn : Poly u (fun i => n i))
    {l : ∀ i, Fin (n i) → Label}
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    {x : ∀ i, Fin (n i+1) → ℝ}
    (h₀ : Moderate u (fun i => x i fstV)) (h₁ : Moderate u (fun i => x i lastV))
    {p} (hp : Moderate u p)
    (h : ∀ i k, -(l i k).phi (x i (src k)) (x i (tgt k)) ≤ p i) :
    Moderate (fun r : Σ i, Fin (n i+1) => u r.1) (fun r => x r.1 r.2) := by
  have ht : Poly (fun q : Σ i, Fin (n i) => u q.1) (fun q => tax (l q.1 q.2) (p q.1)) :=
    ((Poly.const _ 1).add (hl.a.abs.add hl.b.abs)).add ((hp.comp Sigma.fst).mul hl.K).ell
  obtain ⟨B,hB⟩ := ht
  exact (((h₀.ell.add h₁.ell).add
    (hn.mul ((Poly.refl _).abs.growth B))).comp Sigma.fst).of_le' fun ⟨i,k⟩ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact bound (x i) (l i) (h i) (B.nonneg _) (fun k => (le_abs_self _).trans (hB ⟨i,k⟩)) k

end Label

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
