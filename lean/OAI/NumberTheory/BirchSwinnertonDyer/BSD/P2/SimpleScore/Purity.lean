module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Rect

/-!
# Posterior purification

A near-maximal purity series is enough to compare the per-leg volumes
with the mixture volume, scaled bandwise by the posterior weights: to
test them on an arbitrary cut of the graded lattice, just refine the
series in two per band. The resulting uniform discrepancy bound
controls dsq *on the whole graded lattice*, via the two-step layer
cake for inner.

Main lemma: `Rect.purify`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open scoped Classical

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
variable {v : L → ℝ}

section Discrepancy
variable {f g : SimpleScore L} {M s : ℝ}

private lemma lovasz_le_of_le_cst
    (hv : v ⊥ = 0) (h : ∀ x, v x ≤ s)
    (hf : 0 ≤ f) (hf' : f ≤ const M) (hm : 0 ≤ M) :
    f.lovasz v ≤ M * s := by
  have h' : f.law v (fun x => max x 0) ≤ (s • FiniteLaw.atom M) (fun x => max x 0) := by
    apply FiniteLaw.tail_compare'
    · intro a
      rw [law_constant,hv,sub_zero]
      exact mul_le_mul_of_nonneg_right (h _) (le_max_right ..)
    · intro a
      rw [law_tail,hv,sub_zero,FiniteLaw.smul_apply,FiniteLaw.atom_apply]
      split
      · rw [mul_one]; exact h _
      · next hn => rw [f.level_bot_of_le_const hf' (not_le.mp hn),hv,mul_zero]
    · exact fun _ _ e => max_le_max e le_rfl
  rw [← law_id,f.law_on v (fun x hx => (max_eq_left (jump_nonneg hf hx)).symm),mul_comm]
  simpa [hm] using h'

private lemma inner_le_of_le_cst
    (hv : v ⊥ = 0) (h : ∀ x, v x ≤ s)
    (hf : 0 ≤ f) (hf' : f ≤ const M) (hg : 0 ≤ g) (hg' : g ≤ const M)
    (hm : 0 ≤ M) : f.inner g v ≤ M^2*s := by
  rw [inner_deg,pow_two,mul_assoc]
  exact lovasz_le_of_le_cst (deg_bot ..)
    (fun _ => lovasz_le_of_le_cst (by simp [hv]) (fun _ => h _) hg hg' hm) hf hf' hm

lemma dsq_le_discrepancy
    (hv : v ⊥ = 0) (h : ∀ x, |v x| ≤ s)
    (hf : 0 ≤ f) (hf' : f ≤ const M) (hg : 0 ≤ g) (hg' : g ≤ const M)
    (hm : 0 ≤ M) : f.dsq g v ≤ 4*M^2*s := by
  have hi := inner_le_of_le_cst (v := fun x => -v x) (by simp [hv])
    (fun x => neg_le.mp (abs_le.mp (h x)).1) hf hf' hg hg' hm
  rw [SimpleScore.inner,pair_neg_fn,FiniteLaw.neg_apply] at hi
  have hh := fun x => (abs_le.mp (h x)).2
  rw [dsq_expand,← inner_self,← inner_self]
  change -f.inner g v ≤ _ at hi
  linarith only [hi,inner_le_of_le_cst hv hh hf hf' hf hf' hm,
    inner_le_of_le_cst hv hh hg hg' hg hg' hm]

end Discrepancy

variable {ι I : Type*} [Fintype ι] [Fintype I]

@[expose] section
variable (v) (d : I → L → ℝ)

structure IsMix : Prop where
  vol : IsVol v
  component (i) : IsVol (d i)
  sum (x) : ∑ i, d i x = v x
  unit : v ⊤ = 1

def Band.share (B : Band L) (p : L → ℝ) := B.diff p / B.diff v

def Band.purity (B : Band L) := ∑ i, B.share v (d i) * B.diff (d i)

def Series.purity (s : Series L ι) := ∑ k, (s.band k).purity v d

def Band.lower (B : Band L) (x : B.lat) : Band L := ⟨B.lo,x,x.lo_le⟩

def Band.upper (B : Band L) (x : B.lat) : Band L := ⟨x,B.hi,x.le_hi⟩

def Series.split (s : Series L ι) (x : s.lat) : Series L (ι ⊕ ι) where
  band := Sum.elim (fun k => (s.band k).lower (x k)) (fun k => (s.band k).upper (x k))
  tel b := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← s.tel]
    exact Finset.sum_congr rfl fun _ _ => by simp [Band.diff,Band.lower,Band.upper]

end

lemma Series.purity_map (s : Series L ι) (j : BoundedLatticeHom L K)
    {v' : K → ℝ} {d : I → L → ℝ} {d' : I → K → ℝ}
    (hv : ∀ x, v' (j x) = v x)
    (hd : ∀ i x, d' i (j x) = d i x) :
    (s.map j).purity v' d' = s.purity v d := by
  simp [Series.purity,Band.purity,Band.share,Band.diff,hv,hd]

namespace IsMix

variable {d : I → L → ℝ} (h : IsMix v d)
include h

lemma mass_nonneg (B : Band L) : 0 ≤ B.diff v := sub_nonneg.mpr (h.vol.mono B.le)

lemma diff_nonneg (B : Band L) (i) : 0 ≤ B.diff (d i) :=
  sub_nonneg.mpr ((h.component i).mono B.le)

lemma sum_diff (B : Band L) : ∑ i, B.diff (d i) = B.diff v := by
  simp [Band.diff,Finset.sum_sub_distrib,h.sum]

lemma total (s : Series L ι) : ∑ k, (s.band k).diff v = 1 := by
  rw [s.tel,h.unit,h.vol.bot,sub_zero]

lemma share_nonneg (B : Band L) (i) : 0 ≤ B.share v (d i) :=
  div_nonneg (h.diff_nonneg _ _) (h.mass_nonneg _)

lemma sum_share_le (B : Band L) : ∑ i, B.share v (d i) ≤ 1 := by
  rw [show (∑ i, B.share v (d i)) = B.diff v / B.diff v from
    by rw [← h.sum_diff]; simp only [Band.share,← Finset.sum_div,h.sum_diff]]
  by_cases h' : B.diff v = 0 <;> simp [h']

lemma diff_eq (B : Band L) (i) : B.diff (d i) = B.share v (d i) * B.diff v := by
  by_cases h' : B.diff v = 0
  · rw [h',mul_zero]
    refine le_antisymm ?_ (h.diff_nonneg _ _)
    rw [← h',← h.sum_diff]
    exact Finset.single_le_sum (fun j _ => h.diff_nonneg B j) (Finset.mem_univ i)
  · exact (div_mul_cancel₀ _ h').symm

lemma band_purity_nonneg (B : Band L) : 0 ≤ B.purity v d :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (h.share_nonneg _ _) (h.diff_nonneg _ _)

lemma purity_nonneg (s : Series L ι) : 0 ≤ s.purity v d :=
  Finset.sum_nonneg fun _ _ => h.band_purity_nonneg _

lemma purity_le [Nonempty I] (s : Series L ι) {r}
    (hr : ∀ p : ι → I, ∑ k, (s.band k).diff (d (p k)) ≤ r) : s.purity v d ≤ r := by
  have aux (B : Band L) : ∃ i, B.purity v d ≤ B.diff (d i) := by
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => B.diff (d j)) Finset.univ_nonempty
    refine ⟨i, le_trans (b := (∑ j, B.share v (d j)) * B.diff (d i)) ?_ ?_⟩
    · rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun _ hj => mul_le_mul_of_nonneg_left (hi _ hj) (h.share_nonneg _ _)
    · exact mul_le_of_le_one_left (h.diff_nonneg _ _) (h.sum_share_le _)
  choose p hp using fun k => aux (s.band k)
  exact (Finset.sum_le_sum fun k _ => hp k).trans (hr p)

private lemma support (B : Band L) (i) (a : ℝ) :
    2*a*B.diff (d i) - a^2*B.diff v ≤ B.share v (d i) * B.diff (d i) := by
  rw [h.diff_eq]
  linarith only [mul_nonneg (_root_.sq_nonneg (a - B.share v (d i))) (h.mass_nonneg B)]

private lemma gain (B : Band L) (i) (x : B.lat) (t : ℝ) :
    2*t*(B.share v (d i)*B.grFn v x - B.grFn (d i) x) - t^2*B.diff v ≤
      (B.lower x).purity v d + (B.upper x).purity v d - B.purity v d := by
  let A := B.lower x
  let C := B.upper x
  let q (j) := A.share v (d j)*A.diff (d j) + C.share v (d j)*C.diff (d j) -
    B.share v (d j)*B.diff (d j)
  have add (w : L → ℝ) : C.diff w = B.diff w - A.diff w := by
    simp only [A,C,Band.lower,Band.upper,Band.diff]; ring
  have key (j) (r : ℝ) :
      2*r*(B.share v (d j)*A.diff v - A.diff (d j)) - r^2*B.diff v ≤ q j := by
    have h₁ := h.support A j (B.share v (d j) - r)
    have h₂ := h.support C j (B.share v (d j))
    have h₃ := mul_nonneg (_root_.sq_nonneg r) (h.mass_nonneg C)
    dsimp only [q]
    rw [add,h.diff_eq B j]
    rw [add,add,h.diff_eq B j] at h₂
    rw [add] at h₃
    linarith only [h₁,h₂,h₃]
  simp only [Band.purity, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply (key i t).trans
  exact Finset.single_le_sum (fun j _ => show 0 ≤ q j from by simpa using key j 0)
    (Finset.mem_univ i)

end IsMix

@[expose] def Series.predict (s : Series L ι) (v d : L → ℝ) (x : s.lat) :=
  ∑ k, (s.band k).share v d * (s.band k).grFn v (x k)

namespace IsMix
variable {d : I → L → ℝ} (h : IsMix v d) (s : Series L ι)
    {ε : ℝ} (he : 0 ≤ ε)
    (hp : ∀ x, (s.split x).purity v d ≤ s.purity v d + ε^2)
include h he hp

lemma discrepancy (i) (x : s.lat) :
    |s.predict v (d i) x - s.grFn (d i) x| ≤ ε := by
  let t := s.predict v (d i) x - s.grFn (d i) x
  have hh : 2*t*t - t^2*1 ≤ (s.split x).purity v d - s.purity v d := by
    conv_lhs => lhs; rhs; unfold t
    rw [← h.total s]
    simp only [Series.predict,Series.grFn,piFn,Series.purity,Series.split,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => h.gain _ _ _ _
  change |t| ≤ ε
  nlinarith only [he,hp x,hh,sq_abs t]

lemma weighted_dsq [IsModularLattice L] (i) {f g : SimpleScore L} {M : ℝ}
    (hm : 0 ≤ M) (hf : 0 ≤ f) (hf' : f ≤ const M) (hg : 0 ≤ g) (hg' : g ≤ const M) :
    ∑ k, (s.band k).share v (d i) *
          ((s.band k).gr f).dsq ((s.band k).gr g) ((s.band k).grFn v) ≤
      f.dsq g (d i) + 4*M^2*ε := by
  calc
    _ = (s.gr f).dsq (s.gr g) (s.predict v (d i)) := by
      rw [show s.predict v (d i) = piFn (fun k x =>
        (s.band k).share v (d i)*(s.band k).grFn v x) by rfl]
      simp [dsq,pair_piFn,pair_mul_fn]
    _ ≤ (s.gr f).dsq (s.gr g) (s.grFn (d i)) + 4*M^2*ε := by
      have ht := dsq_le_discrepancy (f := s.gr f) (g := s.gr g)
        (v := fun x => s.predict v (d i) x - s.grFn (d i) x)
        (by simp [Series.predict]) (h.discrepancy s he hp i)
        (by simpa using s.gr_mono hf) (by simpa using s.gr_mono hf')
        (by simpa using s.gr_mono hg) (by simpa using s.gr_mono hg') hm
      rw [dsq,pair_sub_fn,FiniteLaw.sub_apply] at ht
      exact sub_le_iff_le_add'.mp ht
    _ ≤ _ := add_le_add (s.dsq_gr f g (h.component i)) le_rfl

end IsMix

namespace IsMix
variable {d : I → L → ℝ} (h : IsMix v d)
include h

private lemma cost (B : Band L) (e : I → ℝ) (he : ∀ i, 0 ≤ e i)
    (δ : ℝ) (hδ : ∀ i j, i ≠ j → δ * B.diff v ≤ 2*(e i + e j)) :
    δ * (B.diff v - B.purity v d) ≤ 4 * ∑ i, B.share v (d i) * e i := by
  let m := B.diff v
  let p i := B.share v (d i)
  let a i := B.diff (d i)
  let E := ∑ i, p i * e i
  have ha : ∑ i, a i = m := h.sum_diff _
  have hp : ∑ i, p i ≤ 1 := h.sum_share_le _
  have pair (i j) : δ * (a j - if i = j then a i else 0) ≤
      2*(p j * e i + p j * e j) := by
    rw [← mul_add]
    split
    · subst j
      rw [sub_self,mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (h.share_nonneg _ _) (add_nonneg (he _) (he _)))
    · next hn =>
      rw [sub_zero,show a j = p j * B.diff v from h.diff_eq _ _]
      linarith only [mul_le_mul_of_nonneg_left (hδ i j hn) (show 0 ≤ p j from h.share_nonneg _ _)]
  have row (i) : δ * (a i - p i * a i) ≤ 2 * (p i * e i + p i * E) := by
    have hi := Finset.sum_le_sum (s := Finset.univ) fun j _ => pair i j
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,ha, ← Finset.mul_sum,Finset.sum_add_distrib,
        ← Finset.sum_mul,Finset.sum_ite_eq,_root_.ite_eq_left (Finset.mem_univ _)] at hi
    have hh : δ * (m - a i) ≤ 2 * (e i + E) :=
      hi.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (he _) hp) le_rfl)
        (by norm_num))
    have hm : p i * m = a i := (h.diff_eq _ _).symm
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ p i from h.share_nonneg _ _),
      congrArg (δ * ·) hm]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,ha,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_mul (f := p)] at hh
  apply hh.trans
  change 2*(E + _ * E) ≤ 4*E
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => mul_nonneg (h.share_nonneg _ _) (he _)
  linarith only [mul_le_of_le_one_left hE hp]

end IsMix

namespace Rect
variable {A : Type*} [Lattice A] [BoundedOrder A] [IsModularLattice L]
variable {b : A → ℝ} {c : K → ℝ} {d : I → L → ℝ}

/-- Posterior purification: near maximization of purity, small purity, and
a common predictor imply a collision pair. -/
lemma purify (r : Rect b c v) (s : Series A ι) {M ε E : ℝ}
    (G : I → SimpleScore K) (S : SimpleScore L)
    (h : IsMix v d) (hc : IsVol c) (hc1 : c ⊤ = 1)
    (he : 0 ≤ ε)
    (hp : (s.map r.left).purity v d ≤ 1/2)
    (href : ∀ x, ((s.map r.left).split x).purity v d ≤ (s.map r.left).purity v d + ε^2)
    (hm : 0 ≤ M) (G₀ : ∀ i, 0 ≤ G i) (G₁ : ∀ i, G i ≤ const M)
    (S₀ : 0 ≤ S) (S₁ : S ≤ const M)
    (herr : ∑ i, S.dsq ((G i).pushL r.right) (d i) ≤ E) :
    ∃ i j, i ≠ j ∧ (G i).dsq (G j) c ≤ 8 * E + 32 * Fintype.card I * M^2 * ε := by
  let R := 8 * E + 32 * Fintype.card I * M^2 * ε
  by_contra! hn
  obtain ⟨δ,hR,hδ⟩ : ∃ δ, R < δ ∧ ∀ i j, i ≠ j → δ ≤ (G i).dsq (G j) c := by
    let t := insert (R+1) ((Finset.univ.filter fun z : I × I => z.1 ≠ z.2).image
      fun z => (G z.1).dsq (G z.2) c)
    refine ⟨t.min' (Finset.insert_nonempty ..), ?_, fun i j hij => t.min'_le _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),by simpa using hij,rfl⟩))⟩
    rcases Finset.mem_insert.mp (t.min'_mem _) with h'|h'
    · rw [h']; exact lt_add_one _
    obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp h'
    rw [← hz']
    exact hn _ _ (Finset.mem_filter.mp hz).2
  have E₀ : 0 ≤ E :=
    (Finset.sum_nonneg fun i _ => dsq_nonneg _ _ (h.component i)).trans herr
  have δ₀ : 0 ≤ δ := le_trans (show 0 ≤ R by unfold R; positivity) hR.le
  let F i := (G i).pushL r.right
  let cost (B : Band L) i := (B.gr S).dsq (B.gr (F i)) (B.grFn v)
  let t := s.map r.left
  have pair (A₀ : Band A) (i j) (hij : i ≠ j) :
      δ * (A₀.map r.left).diff v ≤
        2 * (cost (A₀.map r.left) i + cost (A₀.map r.left) j) := by
    let B := A₀.map r.left
    have hmass : B.diff v = A₀.diff b := by simp [Band.diff,B,r.left_volume,hc1]
    apply (mul_le_mul_of_nonneg_right (hδ i j hij) (h.mass_nonneg B)).trans
    rw [hmass,mul_comm,dsq,← FiniteLaw.smul_apply,
      ← r.pair_gr_right A₀ hc h.vol (G i) (G j)]
    have hh := dsq_triangle (B.gr (F i)) (B.gr S) (B.gr (F j)) (h.vol.grFn B)
    rw [dsq_comm _ (B.gr S)] at hh
    exact hh
  have lo := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    h.cost (t.band k) (cost _) (fun _ => dsq_nonneg _ _ (h.vol.grFn _)) δ
      (pair (s.band k))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,h.total,← Finset.mul_sum,Finset.sum_comm] at lo
  have high (i) :
      ∑ k, (t.band k).share v (d i) * cost (t.band k) i ≤
        S.dsq (F i) (d i) + 4*M^2*ε :=
    h.weighted_dsq t he href i hm S₀ S₁
      (by simpa [F] using pushL_mono r.right (G₀ i)) (by simpa [F] using pushL_mono r.right (G₁ i))
  have ht := lo.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => high i) (by norm_num))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  change δ * (1 - (s.map r.left).purity v d) ≤ _ at ht
  change ∑ i, S.dsq (F i) (d i) ≤ E at herr
  unfold R at hR
  linarith only [ht,herr,hR,mul_le_mul_of_nonneg_left hp δ₀]

end Rect

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
