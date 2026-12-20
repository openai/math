module

public import OAI.NumberTheory.BSD.C04.Cells.Defs
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.RankCircuits.Cash

namespace OAI.NumberTheory.BSD.C02.Hub

open ShaFiniteness HeckeWeil.AR

variable {C : ℝ} {s : Scale} {K : NF}

public structure Capacity (H : Hub C s K) (X : Coord s) : Prop where
  bound (w B) {c : Tint} (hc : c.F ≤ K) : len (H.cell X w B c) ≤ X.mass K B c
  mono (w) {B B' : Box} {c c' : Tint} (hc : c.F ≤ K) (hc' : c'.F ≤ K)
      (hb : B ≤ B') (h : c.colors hc ⊆ c'.colors hc') :
      H.cell X w B c ≤ H.cell X w B' c'
  rad {w w' : ℝ} (p) (B) {c : Tint} (hc : c.F ≤ K) (hw : w' ≤ w) :
      (H.rad X w w' p).map (H.cell X w B c) = H.cell X w' B c
  cover {w : ℝ} (hw : 0 < w) {ι : Type} [Fintype ι] (B : ι → Box) (g : ι → K.Gal)
      (ha : Pairwise fun i j => g i = g j → (B i).Apart (B j))
      (hm : w * K.deg < ∑ i, (B i).m) :
      (⨆ i, H.cell X w (B i) ⟨K, g i⟩) = ⊤

namespace Capacity

variable {H : Hub C s K} {X : Coord s} (D : H.Capacity X)
variable {ι : Type} [Fintype ι] {F : NF} {w : ℝ}

lemma deg_one (F : NF) : 1 ≤ (F.deg : ℝ) := by exact_mod_cast F.deg_pos

lemma len_top (H : Hub C s K) (X : Coord s) (w : ℝ) :
    len (⊤ : (H.T X w).Cut) = X.vol K * max w 0 := by
  rw [Stage.Obj.len_top, H.vol, Coord.tape_rate]
  rfl

lemma fresh (B : ι → Box) {r : ℝ} (hr : 0 < r) :
    ∃ T : Box, T.m = r ∧ ∀ i, (B i).Apart T := by
  obtain ⟨x, hx⟩ := Finite.bddAbove_range (fun i => (B i).band.hi)
  let I : Band := ⟨x, x + 1/2, by cash only, by cash only⟩
  exact ⟨⟨I, r / I.ell, div_pos hr I.ell_pos⟩, div_mul_cancel₀ _ I.ell_pos.ne',
    fun i => Or.inl (hx (Set.mem_range_self i))⟩

include D

lemma finer (w : ℝ) (B : Box) {c : Tint} (hc : c.F ≤ F) (hF : F ≤ K)
    {g : F.Gal} (hg : g ∈ c.colors hc) :
    H.cell X w B ⟨F, g⟩ ≤ H.cell X w B c := by
  refine D.mono w hF (hc.trans hF) le_rfl (fun x hx => ?_)
  simp only [Tint.mem_colors] at hg hx ⊢
  rw [← NF.res_trans hc hF, hx, hg]

lemma cover_tints (B : ι → Box) (g : ι → F.Gal) (hF : F ≤ K)
    (ha : Pairwise fun i j => g i = g j → (B i).Apart (B j))
    (hm : w * F.deg < ∑ i, (B i).m) :
    (⨆ i, H.cell X w (B i) ⟨F, g i⟩) = ⊤ := by
  rcases le_or_gt w 0 with hw | hw
  · apply eq_of_len le_top
    rw [len_top, max_eq_right hw, mul_zero]
    exact len_nonneg _
  let α := (i : ι) × (Tint.mk F (g i)).colors hF
  apply top_unique
  rw [← D.cover hw (fun a : α => B a.1) (fun a => a.2)]
  · exact iSup_le fun a => le_iSup_of_le a.1 (D.finer w _ hF le_rfl a.2.2)
  · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h (hxy : x = y)
    subst y
    simp only [Tint.mem_colors] at hx hy
    exact ha (by rintro rfl; exact h rfl) (hx.symm.trans hy)
  · rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, Tint.card_colors, ← Finset.mul_sum]
    cash only [hm, deg_one F, deg_one K]

lemma lower (B : ι → Box) (g : ι → F.Gal) (hF : F ≤ K)
    (ha : Pairwise fun i j => g i = g j → (B i).Apart (B j))
    (hm : ∑ i, (B i).m ≤ w * F.deg) :
    X.vol K / F.deg * ∑ i, (B i).m ≤
      len (⨆ i, H.cell X w (B i) ⟨F, g i⟩) := by
  have hv : 0 ≤ X.vol K := mul_nonneg X.mult_nonneg (Nat.cast_nonneg _)
  let a := X.vol K / F.deg
  have ha0 : 0 ≤ a := div_nonneg hv (Nat.cast_nonneg _)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨T, eT, hT⟩ := fresh B (r := w * F.deg - (∑ i, (B i).m) + ε / (a+1))
    (by cash only [hm, hε, ha0])
  let U := H.cell X w T ⟨F, 1⟩
  let V := ⨆ i, H.cell X w (B i) ⟨F, g i⟩
  have cover : U ⊔ V = ⊤ := by
    rw [← D.cover_tints (fun i => Option.elim i T B)
      (fun i => Option.elim i 1 g) hF, iSup_option]
    · rfl
    · rintro (_|i) (_|j) h e
      · exact (h rfl).elim
      · exact (hT j).symm
      · exact hT i
      · exact ha (by rintro rfl; exact h rfl) e
    · rw [Fintype.sum_option]
      change w * _ < T.m + ∑ i, (B i).m
      rw [eT]; cash only [hε, ha0]
  have hvol : X.vol K * max w 0 ≤ a * T.m + len V := calc
    _ = len (U ⊔ V) := by rw [cover, len_top]
    _ ≤ len U + len V := by rw [← len_val]; exact le_add_of_nonneg_left (len_nonneg _)
    _ ≤ _ := add_le_add (D.bound _ _ hF) le_rfl
  rw [eT] at hvol
  change a * ∑ i, (B i).m < len V + ε
  have e : a * (w * F.deg) = X.vol K * w := by cash only [deg_one F] unfold [a]
  cash only [hε, ha0, hv, hvol, e]

public lemma len_cell {B : Box} {c : Tint} (hc : c.F ≤ K) (hw : B.m ≤ w) :
    len (H.cell X w B c) = X.mass K B c := by
  refine (D.bound _ _ hc).antisymm ?_
  simpa [Coord.mass] using D.lower (w := w) (fun _ : Unit => B) (fun _ => c.g) hc
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (by simp; cash only [hw, B.m_pos, deg_one c.F])

public lemma cell_indep (B : ι → Box) (g : ι → F.Gal) (hF : F ≤ K)
    (ha : Pairwise fun i j => g i = g j → (B i).Apart (B j))
    (hw : ∑ i, (B i).m ≤ w * F.deg) :
    iSupIndep (fun i => H.cell X w (B i) ⟨F, g i⟩) := by
  refine iSupIndep_of_sum_le_len_iSup (le_trans ?_ (D.lower B g hF ha hw))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => D.bound _ _ hF

public lemma color_indep {B : Box} (hF : F ≤ K) (hw : B.m ≤ w) :
    iSupIndep (fun g => H.cell X w B ⟨F, g⟩) := by
  refine D.cell_indep (fun _ => B) id hF (fun i j h e => (h e).elim) ?_
  simp only [Finset.sum_const, Finset.card_univ, NF.card_gal, nsmul_eq_mul]
  cash only [hw]

/-- If boxes/tints are nested in a cell, apart, with matching total
normalized mass, then the join of their cells is that cell. -/
lemma partition (w : ℝ) (T : Box) {c : Tint} (hc : c.F ≤ F)
    (B : ι → Box) (g : ι → F.Gal) (hF : F ≤ K)
    (ha : Pairwise fun i j => g i = g j → (B i).Apart (B j))
    (hs : ∀ i, B i ≤ T ∧ g i ∈ c.colors hc)
    (hm : ∑ i, (B i).m = (F.deg : ℝ) / c.F.deg * T.m) :
    H.cell X w T c = ⨆ i, H.cell X w (B i) ⟨F, g i⟩ := by
  obtain ⟨W, hw, hW⟩ : ∃ W : ℝ, w ≤ W ∧ ∑ i, (B i).m ≤ W * F.deg :=
    ⟨max w ((∑ i, (B i).m) / F.deg), le_max_left ..,
      (div_le_iff₀ (by exact_mod_cast F.deg_pos)).mp (le_max_right ..)⟩
  have at_W : (⨆ i, H.cell X W (B i) ⟨F, g i⟩) = H.cell X W T c := by
    apply eq_of_len
    · refine iSup_le fun i =>
        (D.mono _ (c := ⟨F, g i⟩) hF hF (hs i).1 (Finset.Subset.refl _)).trans ?_
      exact D.finer W T hc hF (hs i).2
    · refine (D.bound _ _ (hc.trans hF)).trans (le_trans ?_ (D.lower B g hF ha hW))
      rw [hm, Coord.mass]
      cash only [deg_one F]
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← D.rad p T (hc.trans hF) hw, ← at_W, (H.rad X W w p).gc.l_iSup]
  exact iSup_congr fun i => D.rad p _ hF hw

public lemma cell_split (w B) {c : Tint} (hc : c.F ≤ F) (hF : F ≤ K) :
    H.cell X w B c = ⨆ g ∈ c.colors hc, H.cell X w B ⟨F, g⟩ := by
  rw [iSup_subtype']
  refine D.partition w B hc (fun _ : c.colors hc => B) Subtype.val hF
    (fun i j h e => (h (Subtype.ext e)).elim)
    (fun i => ⟨le_rfl, i.2⟩) ?_
  simp [Tint.card_colors]

public lemma cell_parts (w) {B : Box} {c : Tint}
    (hc : c.F ≤ K) {t} (ht : Band.Parts t B.band.lo B.band.hi) :
    H.cell X w B c = ⨆ I ∈ t, H.cell X w ⟨I, B.h, B.pos⟩ c := by
  rw [iSup_subtype']
  refine D.partition w B le_rfl (fun i : t => ⟨i, B.h, B.pos⟩) (fun _ => c.g) hc
    (fun i j h _ => ht.apart i.2 j.2 (fun e => h (Subtype.ext e)))
    (fun i => ⟨⟨ht.sub i.2, le_rfl⟩, by simp⟩) ?_
  simp only [Box.m, ← Finset.mul_sum]
  rw [div_self (by exact_mod_cast c.F.deg_pos.ne'), one_mul,
    ← Finset.attach_eq_univ, Finset.sum_attach t Band.ell, ht.sum_ell]
  rfl

public lemma cell_le_box (w B) {c : Tint} (hc : c.F ≤ K) :
    H.cell X w B c ≤ H.box X w B := by
  rw [D.cell_split w B hc le_rfl]
  exact iSup₂_le fun i _ => le_iSup (fun g => H.cell X w B ⟨K, g⟩) i

public lemma box_split (w B) (hF : F ≤ K) :
    H.box X w B = ⨆ g : F.Gal, H.cell X w B ⟨F, g⟩ := by
  refine le_antisymm ?_ (iSup_le fun _ => D.cell_le_box _ _ hF)
  unfold box
  exact iSup_le fun g => le_iSup_of_le (NF.res hF g)
    (D.finer w B hF le_rfl (by simp))

public lemma box_mono (w) {B B' : Box} (hb : B ≤ B') :
    H.box X w B ≤ H.box X w B' := by
  unfold box
  exact iSup_mono fun _ => D.mono _ le_rfl le_rfl hb (Finset.Subset.refl _)

public lemma rad_box {w w' : ℝ} (p) (B) (hw : w' ≤ w) :
    (H.rad X w w' p).map (H.box X w B) = H.box X w' B := by
  rw [box, (H.rad X w w' p).gc.l_iSup, box]
  exact iSup_congr fun _ => D.rad _ _ le_rfl hw

omit D in
public lemma sum_mass (X : Coord s) (K F : NF) (B : Box) :
    ∑ g : F.Gal, X.mass K B ⟨F, g⟩ = X.vol K * B.m := by
  simp only [Coord.mass, Finset.sum_const, Finset.card_univ, NF.card_gal, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast F.deg_pos.ne')]

public lemma len_box {B : Box} (hw : B.m ≤ w) :
    len (H.box X w B) = X.vol K * B.m := by
  rw [box, (D.color_indep le_rfl hw).len_iSup, ← sum_mass X K K B]
  exact Finset.sum_congr rfl (fun _ _ => D.len_cell le_rfl hw)

public lemma box_indep (B : ι → Box)
    (ha : Pairwise fun i j => (B i).Apart (B j))
    (hw : ∑ i, (B i).m ≤ w) :
    iSupIndep (fun i => H.box X w (B i)) := by
  refine ((iSupIndep_sigma_iff (fun z : Σ _ : ι, K.Gal =>
    H.cell X w (B z.1) ⟨K, z.2⟩)).mp (D.cell_indep _ _ le_rfl ?_ ?_)).1
  · rintro ⟨i, x⟩ ⟨j, y⟩ h (e : x = y)
    subst y
    exact ha (by rintro rfl; exact h rfl)
  · simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, NF.card_gal,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)

end Capacity

end OAI.NumberTheory.BSD.C02.Hub
