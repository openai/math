module

public import OAI.NumberTheory.Langlands.BZ.Triple
public import OAI.NumberTheory.Langlands.Blocks.Volume
public import OAI.NumberTheory.Langlands.ParabolicLemmas
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.BZ.ProductDual

/-!
# Elementary slot matrices and normalization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.LayerPay

open MGL

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]
variable {a b c k n : ℕ} (s : Blocks n ι)

/-- Difference from 1 in an entry. -/
def error (g : MGL n R) (x y : Fin n) : R :=
  g.val x y - (1 : Matrix _ _ R) x y

@[simp] lemma error_one (x y : Fin n) : error (1 : MGL n R) x y = 0 :=
  sub_self _

lemma error_block (d : ∀ i, MGL (s.size i) R) (i : ι) (x y : Fin (s.size i)) :
    error (s.block d) (s.coord i x) (s.coord i y) = error (d i) x y := by
  simp [error,s.block_apply,Matrix.one_apply]

lemma supported_block (d : ∀ i, MGL (s.size i) R) {i}
    (off : ∀ j, j ≠ i → d j = 1)
    {x y} (e : error (s.block d) x y ≠ 0) :
    ∃ u v, x = s.coord i u ∧ y = s.coord i v ∧ error (d i) u v ≠ 0 := by
  obtain ⟨j,x,rfl⟩ := s.exists_coord x
  obtain ⟨k,y,rfl⟩ := s.exists_coord y
  obtain rfl : j = k := by
    by_contra h
    apply e
    rw [error,s.block_apply_of_ne _ h,Matrix.one_apply_ne (s.coord_ne_of_ne h x y),sub_zero]
  rw [error_block] at e
  obtain rfl : j = i := by
    by_contra h
    rw [off _ h] at e
    exact e (error_one ..)
  exact ⟨_,_,rfl,rfl,e⟩

def pad (h : a+c=n) (g : MGL a R) : MGL n R :=
  block₂ a c h (g,1)

lemma supported_pad (h : a+c=n) {g : MGL a R} {x y} (e : error (pad h g) x y ≠ 0) :
    ∃ u v, x = catL h u ∧ y = catL h v ∧ error g u v ≠ 0 := by
  obtain ⟨u,v,rfl,rfl,t⟩ := supported_block (Blocks.bin a c h) (pairEquiv a c h (g,1))
    (i := false) (by rintro (_|_) h; exact (h rfl).elim; rfl) e
  exact ⟨_,_,coord_left h u,coord_left h v,t⟩

lemma error_pad (h : a+c=n) (g : MGL a R) (x y : Fin a) :
    error (pad h g) (catL h x) (catL h y) = error g x y := by
  rw [← coord_left,← coord_left]
  exact error_block _ (pairEquiv a c h (g,1)) false x y



lemma error_ext {g g' : MGL n R} (he : ∀ x y, error g x y = error g' x y) :
    g = g' :=
  Units.ext (Matrix.ext fun x y => sub_left_inj.mp (he x y))

lemma pad_zero (g : MGL n R) : pad (Nat.add_zero n) g = g := by
  apply error_ext
  intro x y
  have t (u) : catL (Nat.add_zero n) u = u := Fin.ext rfl
  simpa only [t] using error_pad (Nat.add_zero n) g x y

lemma pad_more (h : a+b=k) (l : k+c=n) (g : MGL a R) :
    pad l (pad h g) = pad (show a+(b+c)=n by omega) g := by
  unfold pad
  rw [block₂_assoc h l rfl (show a+(b+c)=n by omega)]
  rw [show block₂ b c rfl (1,1) = (1 : MGL _ R) from map_one _]

lemma middle (i : ι) (h : s.offset i + s.size i=k) (l : k+c=n) (u : Fin (s.size i)) :
    catL l (catR h u) = s.coord i u :=
  Fin.ext (by simp [s.val_coord])

lemma lower_iff (g : MGL n R) :
    g ∈ s.lowerUnipotent R ↔
      ∀ x y, error g x y ≠ 0 → s.idx y < s.idx x := by
  rw [s.mem_lowerUnipotent_iff_transpose,s.mem_unipotent]
  have e (x y) : error g x y =
      (transpose g).val y x - (1 : Matrix _ _ R) y x := by
    simp [error,Matrix.one_apply,eq_comm]
  refine ⟨fun hg x y ne => lt_of_not_ge fun le =>
    ne (by rw [e,hg le,sub_self]), ?_⟩
  intro he y x le
  by_contra ne
  exact (he _ _ (by rw [e]; exact sub_ne_zero.mpr ne)).not_ge le

lemma lower_middle (i : ι) (h : s.offset i + s.size i=k) (l : k+c=n)
    {g : MGL k R} (hg : g ∈ (Blocks.bin _ _ h).lowerUnipotent R) :
    pad l g ∈ s.lowerUnipotent R := by
  rw [lower_iff]
  intro x y e
  obtain ⟨x,y,rfl,rfl,t⟩ := supported_pad l e
  let p := Blocks.bin _ _ h
  have lt : p.idx y < p.idx x := (lower_iff _ _).mp hg x y t
  obtain ⟨a,x,rfl⟩ := p.exists_coord x
  obtain ⟨b,y,rfl⟩ := p.exists_coord y
  rw [p.idx_coord,p.idx_coord] at lt
  cases b <;> cases a <;> try contradiction
  change Fin (s.size i) at x
  change Fin (s.offset i) at y
  dsimp only [p]
  rw [coord_left,coord_right,middle,s.idx_coord]
  let z := catL l (catL h y)
  have hz : z < s.coord i ⟨0, Nat.zero_lt_of_lt x.isLt⟩ := by
    rw [Fin.lt_def,s.val_coord]
    simp [z]
  have le := s.monotone_idx hz.le
  rw [s.idx_coord] at le
  apply lt_of_le_of_ne le
  intro eq
  obtain ⟨u,hu⟩ := (s.idx_eq_iff ..).mp eq
  have ev := congrArg Fin.val hu
  simp [z,s.val_coord] at ev
  omega

lemma block_middle (i : ι) (h : s.offset i + s.size i=k) (l : k+c=n)
    (d : MGL (s.size i) R) :
    pad l (block₂ _ _ h (1,d)) = s.block (Pi.mulSingle i d) := by
  let g := block₂ _ _ h (1,d)
  have exactAt (x y) :
      error (pad l g) (s.coord i x) (s.coord i y) =
      error (s.block (Pi.mulSingle i d)) (s.coord i x) (s.coord i y) := by
    rw [error_block,Pi.mulSingle_eq_same,← middle s i h l,← middle s i h l,error_pad,
      ← coord_right,← coord_right]
    exact error_block (Blocks.bin _ _ h) (pairEquiv _ _ h (1,d)) true _ _
  apply error_ext
  intro x y
  by_cases hn : error (s.block (Pi.mulSingle i d)) x y ≠ 0
  · obtain ⟨_,_,rfl,rfl,_⟩ := supported_block s _ (i := i) (by simp +contextual) hn
    exact exactAt ..
  by_cases hn' : error (pad l g) x y ≠ 0
  · obtain ⟨x,y,rfl,rfl,t⟩ := supported_pad l hn'
    obtain ⟨_,_,rfl,rfl,_⟩ := supported_block (Blocks.bin _ _ h)
      (pairEquiv _ _ h (1,d)) (i := true) (by rintro (_|_); simp; simp) t
    rw [coord_right,coord_right,middle,middle]
    exact exactAt ..
  exact (not_ne_iff.mp hn').trans (not_ne_iff.mp hn).symm

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

private lemma delta_single (i : ι) (c : ℕ) (h : s.offset i + s.size i + c=n)
    (d : MGL (s.size i) K) :
    s.delta (Pi.mulSingle i d) = detNorm d ^ c / detNorm d ^ s.offset i := by
  rw [Blocks.delta_apply]
  simp only [Finset.prod_div_distrib]
  congr 1
  · rw [Finset.prod_eq_single i]
    · have hc : c = ∑ j with i < j, s.size j := by
        apply Nat.add_left_cancel (n := s.offset i + s.size i)
        rw [h,s.offset_add_size,Finset.sum_filter, ← Finset.sum_add_distrib]
        refine s.total.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
        by_cases q : i < j
        · simp [q,q.not_ge]
        · simp [q, not_lt.mp q]
      rw [Pi.mulSingle_eq_same,hc,Finset.prod_pow_eq_pow_sum]
    · intro j _ ne
      simp [ne]
    · simp
  · simp only [Finset.prod_filter]
    rw [Finset.prod_comm,Finset.prod_eq_single i]
    · rw [← Finset.prod_filter,Pi.mulSingle_eq_same,Finset.prod_pow_eq_pow_sum,
        Finset.sum_filter]
      rfl
    · intro j _ ne
      simp [ne]
    · simp

def fee (a c : ℕ) (d : MGL b K) : ℂ :=
  (Real.sqrt (detNorm d ^ c / detNorm d ^ a) : ℂ)⁻¹

lemma price (i : ι) (h : s.offset i + s.size i + c=n) (d : MGL (s.size i) K) :
    (Real.sqrt (s.delta (Pi.mulSingle i d)) : ℂ)⁻¹ = fee (s.offset i) c d := by
  rw [delta_single _ _ c h]; rfl

lemma fee_last (a) (d : MGL b K) :
    fee a 0 d = (deltaHalf (d, (1:MGL a K)) : ℂ) := by
  rw [fee,deltaHalf_eq_sqrt]
  simp

omit [LocalFld K] in
private lemma det_pad (h : a+c=n) (g : MGL a K) :
    det (pad h g) = det g := by
  simp [pad,det_block₂]

lemma fee_prior (h : a+b=k) (l : k+c=n) (t : ℕ) (d : MGL b K) :
    fee a (c+t) d =
      (deltaHalf ((1:MGL t K),pad l (block₂ _ _ h (1,d))) : ℂ) * fee a c d := by
  have e : detNorm (pad l (block₂ _ _ h (1,d))) = detNorm d := by
    exact congrArg uvol (show det _ = det d by simp [det_pad,det_block₂])
  rw [fee,deltaHalf_eq_sqrt,e,map_one,one_pow,one_div,Real.sqrt_inv,pow_add,mul_comm _ (_^t),
    mul_div_assoc,Real.sqrt_mul (pow_nonneg (detNorm_pos d).le _),fee]
  push_cast
  rw [mul_inv]

lemma free_prior (h : a+b=k) (l : k+c=n) (t : ℕ)
    {g : MGL k K} (hg : g ∈ (Blocks.bin _ _ h).lowerUnipotent K) :
    deltaHalf ((1:MGL t K),pad l g) = 1 := by
  have detg : det g = 1 := by
    simpa using (Blocks.bin _ _ h).det_of_mem_unipotent
      ((Blocks.mem_lowerUnipotent_iff_transpose _).mp hg)
  simp [deltaHalf_apply,det_pad,detg]

end OAI.NumberTheory.Langlands.BZ.LayerPay
