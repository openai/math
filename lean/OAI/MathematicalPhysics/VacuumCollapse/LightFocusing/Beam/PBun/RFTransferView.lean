module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferBundle
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMask

/-!
# Physical-space gluing and reconstruction

* `F.glueView m n`: the action of `F.glue m n` in physical space.
* `F.read n f`: reconstruction from arbitrary field, a coherent section.
* `glueView_joined`: glue is just a mask times reconstruction.
* `PBun.Coh.read_pcut`: perfect reconstruction from packed data.
* `PBun.glueView_glueView`: composition with middle masks both `pcut`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

variable {I J : Type} [Fintype I] [Fintype J] {i j : Disk Y} {x : V 3} {r s : ℝ}

variable (F : PBun Y I) {G : PBun Y J} {m n : PM Y} {f g : V 3 → Arr I} {k : ℕ∞}

def glueView (m n : PM Y) (f : V 3 → Arr I) (x : V 3) : Arr I :=
  ∑ i, m i x • F.readAt n f i x

def read (n : PM Y) (f : V 3 → Arr I) : V 3 → Arr I :=
  F.glueView (pad Y 0.9 1) n f

private lemma read_pad (Y : Mfd 3) [Pack Y] : PMask 1 (pad Y 0.9 1) :=
  pmask_pad Y (by norm_num) le_rfl

/-! ## Regularity -/

lemma readAt_per (hn : PMask s n) (hp : TPer f) (i) :
    TPer (F.readAt n f i) := by
  intro x k
  apply Finset.sum_congr rfl
  intro j _
  rw [move_grid, hp, hn.per j, F.cmat_per i j]

lemma readAt_cd (hn : PMask s n) (hc : ContDiff ℝ k f) (i) :
    ContDiff ℝ k (F.readAt n f i) :=
  ContDiff.sum fun j _ =>
    let hm := (move_cd i j).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
    (((hn.cd j).of_le (by simp)).comp hm).smul
      (cd_cmulVec ((F.cmat_cd i j).of_le (by simp)) (hc.comp hm))

lemma glueView_per (hm : PMask r m) (hn : PMask s n) (hp : TPer f) :
    TPer (F.glueView m n f) := by
  intro x k
  apply Finset.sum_congr rfl
  intro i _
  rw [hm.per i, F.readAt_per hn hp i]

lemma glueView_cd (hm : PMask r m) (hn : PMask s n) (hc : ContDiff ℝ k f) :
    ContDiff ℝ k (F.glueView m n f) :=
  ContDiff.sum fun i _ => ((hm.cd i).of_le (by simp)).smul (F.readAt_cd hn hc i)

lemma glueView_cont (hm : PMask r m) (hn : PMask s n) (hc : Continuous f) :
    Continuous (F.glueView m n f) :=
  (F.glueView_cd (k := 0) hm hn (contDiff_zero.mpr hc)).continuous

lemma read_per (hn : PMask s n) (hp : TPer f) : TPer (F.read n f) :=
  F.glueView_per (read_pad Y) hn hp

lemma read_cd (hn : PMask s n) (hc : ContDiff ℝ k f) :
    ContDiff ℝ k (F.read n f) :=
  F.glueView_cd (read_pad Y) hn hc

/-! ## Pointwise identities -/

lemma glueView_at (hm : PMask 1 m) (n : PM Y) (f : V 3 → Arr I) (hx : x ∈ orbit i 1) :
    F.glueView m n f x = m i x • F.readAt n f i x :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun _ _ hne =>
    smul_eq_zero_of_left (hm.eq_zero (fun h => hne (orbit_unique h hx))) _

lemma read_eq (n : PM Y) (f : V 3 → Arr I) (hx : x ∈ orbit i 0.9) :
    F.read n f x = F.readAt n f i x := by
  rw [PBun.read, F.glueView_at (read_pad Y) n f (orbit_mono (by norm_num) hx),
    pad_eq (by norm_num) le_rfl hx, one_smul]

lemma glueView_joined (hm : PMask 0.9 m) (n : PM Y) (f : V 3 → Arr I) :
    F.glueView m n f = joined m • F.read n f := by
  funext x
  change _ = joined m x • F.read n f x
  rw [joined, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : m i x = 0
  · simp [h]
  rw [F.read_eq n f (hm.mem h)]

lemma readAt_move (hn : PMask 0.9 n) (f : V 3 → Arr I) (h : Overlap i j 0.9 x) :
    F.cmat i j x *ᵥ F.readAt n f j (move i j x) = F.readAt n f i x := by
  rw [readAt, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  by_cases hk : Overlap i k 0.9 x
  · rw [F.cmat_chain h hk, h.comp hk (by norm_num)]
  · have e := hn.eq_zero (fun hk' => hk ⟨h.1, hk'⟩)
    have e' := hn.eq_zero (fun hk' => hk (h.trans ⟨h.2, hk'⟩ (by norm_num)))
    rw [e, e', zero_smul, zero_smul]

lemma read_coh (hn : PMask 0.9 n) (f : V 3 → Arr I) :
    F.Coh 0.9 (F.read n f) := by
  intro i j x h
  rw [F.read_eq n f h.1, F.read_eq n f h.2, F.readAt_move hn f h]

lemma readAt_congr (he : ∀ j y, n j y ≠ 0 → f y = g y) :
    F.readAt n f = F.readAt n g := by
  funext i x
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : n j (move i j x) = 0
  · simp [h]
  rw [he j _ h]

lemma glueView_congr (m : PM Y) (he : ∀ j y, n j y ≠ 0 → f y = g y) :
    F.glueView m n f = F.glueView m n g := by
  funext x
  rw [glueView, glueView, F.readAt_congr he]

/-! ## Reconstruction -/

variable {F}

lemma Coh.readAt_smul (hf : F.Coh r f) (hn : PMask r n) (a : V 3 → ℝ)
    (hx : x ∈ orbit i r) :
    F.readAt n (a • f) i x =
    (∑ j, n j (move i j x) * a (move i j x)) • f x := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : n j (move i j x) = 0
  · simp [h]
  change _ • (_ *ᵥ (a _ • f _)) = _
  rw [Matrix.mulVec_smul, mul_smul, hf ⟨hx, hn.mem h⟩]

lemma Coh.readAt_pcut (hf : F.Coh r f) (hlo : 0.5 ≤ r) (hhi : r ≤ 1)
    (hx : x ∈ orbit i r) :
    F.readAt (pcut Y) (joined (pcut Y) • f) i x = f x := by
  have hm := (pmask_pcut Y).mono hlo
  have he : ∑ j, pcut Y j (move i j x) * joined (pcut Y) (move i j x) = 1 := by
    refine (Finset.sum_congr rfl ?_).trans (pcut_square (orbit_mono hhi hx))
    intro j _
    by_cases h : pcut Y j (move i j x) = 0
    · simp [h]
    rw [hm.joined_eq hhi (orbit_mono hhi (hm.mem h)), sq]
  rw [hf.readAt_smul hm _ hx, he, one_smul]

lemma Coh.read_pcut (hf : F.Coh r f) (hlo : 0.5 ≤ r) (hhi : r ≤ 0.9)
    (hx : x ∈ orbit i r) :
    F.read (pcut Y) (joined (pcut Y) • f) x = f x := by
  rw [F.read_eq _ _ (orbit_mono hhi hx)]
  exact hf.readAt_pcut hlo (hhi.trans (by norm_num)) hx

lemma Coh.glueView_pcut (hf : F.Coh r f) (hlo : 0.5 ≤ r) (hhi : r ≤ 1)
    (hm : PMask r m) :
    F.glueView m (pcut Y) (joined (pcut Y) • f) = joined m • f := by
  funext x
  change _ = joined m x • f x
  rw [joined, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : m i x = 0
  · simp [h]
  rw [hf.readAt_pcut hlo hhi (hm.mem h)]

variable (F)

lemma glueView_glueView (hm : PMask 0.9 m) (hn : PMask 0.9 n) (f : V 3 → Arr I) :
    F.glueView m (pcut Y) (F.glueView (pcut Y) n f) = F.glueView m n f := by
  rw [F.glueView_joined ((pmask_pcut Y).mono (by norm_num)) n f,
    (F.read_coh hn f).glueView_pcut (by norm_num) (by norm_num) hm,
    F.glueView_joined hm n f]

lemma glueView_pad_coh (hn : PMask 0.9 n) (f : V 3 → Arr I)
    (hrs : r < s) (hs : s ≤ 1) (hr : r ≤ 0.9) :
    F.Coh r (F.glueView (pad Y r s) n f) := by
  apply ((F.read_coh hn f).mono hr).congr
  intro i x hx
  rw [F.read_eq _ _ (orbit_mono hr hx),
    F.glueView_at ((pmask_pad Y hrs hs).mono hs) _ _ (orbit_mono (hrs.le.trans hs) hx),
    pad_eq hrs hs hx, one_smul]

/-! ## With weights -/

variable {a : V 3 → Matrix J I ℂ}

lemma readAt_aligned (ha : Aligned r F G a) (hn : PMask r n)
    (f : V 3 → Arr I) (hx : x ∈ orbit i r) :
    G.readAt n (fun y => a y *ᵥ f y) i x = a x *ᵥ F.readAt n f i x := by
  rw [readAt, readAt, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_smul]
  by_cases h : n j (move i j x) = 0
  · simp [h]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ha ⟨hx, hn.mem h⟩]

lemma glueView_aligned (ha : Aligned r F G a) (hm : PMask r m) (hn : PMask r n)
    (f : V 3 → Arr I) (x) :
    G.glueView m n (fun y => a y *ᵥ f y) x = a x *ᵥ F.glueView m n f x := by
  rw [glueView, glueView, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_smul]
  by_cases h : m i x = 0
  · simp [h]
  rw [F.readAt_aligned ha hn f (hm.mem h)]

lemma readAt_smul (n : PM Y) (b : V 3 → ℝ) (f : V 3 → Arr I) :
    F.readAt n (b • f) = F.readAt (fun i x => n i x * b x) f := by
  funext i x
  apply Finset.sum_congr rfl
  intro j _
  change _ • (_ *ᵥ (b _ • f _)) = _
  rw [Matrix.mulVec_smul, mul_smul]

lemma glueView_localized (hm : PMask 0.9 m) (hn : PMask 0.9 n)
    {a b : V 3 → ℝ}
    (h : ∀ i j x, m i x ≠ 0 → n j (move i j x) ≠ 0 →
      a x ≠ 0 → b (move i j x) ≠ 0 → i = j) (f : V 3 → Arr I) :
    a • F.glueView m n (b • f) = (a * joined m * joined n * b) • f := by
  classical
  funext x
  change a x • F.glueView m n (b • f) x = (a x * joined m x * joined n x * b x) • f x
  rw [mul_smul, mul_smul, mul_smul]
  by_cases ha : a x = 0
  · simp [ha]
  congr 1
  rw [joined, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : m i x = 0
  · simp [hi]
  congr 1
  rw [hn.joined_eq (by norm_num) (orbit_mono (by norm_num) (hm.mem hi)),
    readAt_smul, readAt, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [move_self, F.cmat_self (hm.mem hi), Matrix.one_mulVec, mul_smul]
  · intro j _ hne
    apply smul_eq_zero_of_left
    by_contra! e
    obtain ⟨hj, hb⟩ := mul_ne_zero_iff.mp e
    exact hne (h i j x hi hj ha hb).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun
