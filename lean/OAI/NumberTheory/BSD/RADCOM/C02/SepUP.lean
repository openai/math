module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.StackOps
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMap

/-!
# Separation passes to rank ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil.AR Sheet

open Filter UP
open scoped Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {C : ι → Sheet} [∀ i, (C i).Length]

theorem tendsto_distSq {n : ℕ} (δ : ℝ) {x y : ∀ i, Fin n → (C i).Cut}
    (hx : ∀ j, FitsCut U (fun i => x i j)) (hy : ∀ j, FitsCut U (fun i => y i j)) :
    Tendsto (fun i => distSq δ (x i) (y i)) U
      (𝓝 (distSq δ (fun j => cut U (fun i => x i j)) (fun j => cut U (fun i => y i j)))) := by
  unfold distSq
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => ?_)
  rw [← cut_inf (hx _) (hx _), ← cut_inf (hy _) (hy _),
    ← cut_inf (hx _) (hy _), ← cut_inf (hy _) (hx _)]
  exact (((cut_len (hx _).inf_right).add (cut_len (hy _).inf_right)).sub
    (cut_len (hx _).inf_right)).sub (cut_len (hy _).inf_right)

variable {A : ∀ i, (C i).Ob} {k D : ℕ}

omit [Small.{1} ι] [UPTheory] in
theorem fits_row (ha : Fits U A) (D : ℕ) : FitsStack U (fun i => row (A i) D) :=
  fitsStack_stack _ (fun _ => ha)

theorem up_row (ha : Fits U A) (D : ℕ) :
    upStack (fits_row ha D) = row (ob U A) D :=
  upStack_stack _ (fun _ => ha)

theorem ob_row (ha : Fits U A) (D : ℕ) :
    ob U (fun i => (row (A i) D).total) = (row (ob U A) D).total :=
  congrArg Stack.total (up_row ha D)

omit [Small.{1} ι] [UPTheory] in
theorem fits_rows (ha : Fits U A) (k D : ℕ) :
    FitsStack U (fun i => rows (A i) k D) :=
  fits_row (fits_row ha D).total k

theorem up_rows (ha : Fits U A) (k D : ℕ) :
    upStack (fits_rows ha k D) = rows (ob U A) k D := by
  unfold rows
  rw [up_row (fits_row ha D).total, ob_row ha]

theorem up_rowRepeat (ha : Fits U A) (k D : ℕ) {x : ∀ i, (C i).Cut} (hx : FitsCut U x) :
    cut U (fun i => rowRepeat (A i) k D (x i)) =
    rowRepeat (ob U A) k D (cut U x) := by
  unfold rowRepeat
  rw [cut_upStack_box (fits_rows ha k D) (fun _ => hx), up_rows ha]

variable [∀ i, (C i).Linear ℚ] [(UP U C).Linear ℚ]

theorem up_rowMix (ha : Fits U A) (g : Mixer k D) :
    arr U (fun i => rowMix (A i) g) = rowMix (ob U A) g := by
  unfold rowMix
  have h := fits_rows ha k D
  rw [arr_upStack_mat h h (fun _ _ => .of_forall fun _ => Stack.mat_on ..), up_rows ha]
  refine congrArg _ (funext fun i => funext fun j => ?_)
  rw [arr_upStack_mat (fits_row ha D) (fits_row ha D), up_row ha]
  · simp [Arr.qsmul_rat, arr_sca_rat ha]
  · simp [Arr.qsmul_rat, row]

variable {r : Request} {x : ∀ i, r.ix → (C i).Cut}

theorem tendsto_catDispl (ha : Fits U A) (hx : ∀ j, FitsCut U (fun i => x i j)) (g : Mixer k r.D) :
    Tendsto (fun i => catDispl r (A i) (x i) k g) U
      (𝓝 (catDispl r (ob U A) (fun j => cut U fun i => x i j) k g)) := by
  have h := fits_rows ha k r.D
  have ha' : FitsArr U (fun i => rowMix (A i) g) := h.mat h
  have hx' (j) : FitsCut U (fun i => rowRepeat (A i) k r.D (x i j)) := h.box
  simp only [catDispl, ← up_rowRepeat ha _ _ (hx _), ← up_rowMix ha,
    ← cut_map ha' (hx' _)]
  exact ((tendsto_distSq _ hx' (fun _ => ha'.map)).div_const _).sqrt

theorem up_catMeets (h : ∀ᶠ i in (U : Filter _), CatMeets r (A i) (x i)) :
    CatMeets r (ob U A) (fun j => cut U (fun i => x i j)) := by
  have ha : Fits U A := ⟨1, h.mono fun i hi => hi.one.le⟩
  have hr := (fits_row ha r.D).total
  have hon j := h.mono fun i hi => hi.onRow j
  have hx j := hr.cut (hon j)
  exact {
    one := tendsto_nhds_unique_of_eventuallyEq (ob_rk ha) tendsto_const_nhds
      (h.mono fun _ hi => hi.one)
    onRow := by intro j; rw [← ob_row ha]; exact cut_le hr (hon j)
    anti := fun _ _ hj => cut_mono (hx _) (h.mono fun _ hi => hi.anti hj)
    upper := fun j => le_of_tendsto (tendsto_catDispl ha hx _) (h.mono fun _ hi => hi.upper j)
    lower := ge_of_tendsto (tendsto_catDispl ha hx _) (h.mono fun _ hi => hi.lower) }

omit [UPTheory] in
theorem upTransfer_proof : UPTransfer where
  up U C _ _ c h b := by
    let := fun i => (c i).some
    obtain ⟨_⟩ := b
    unfold Has at h
    rw [eventually_iff_exists_mem] at h
    obtain ⟨s, h, hs⟩ := h
    choose! A x hx using hs
    exact ⟨_, _, up_catMeets (eventually_iff_exists_mem.mpr ⟨s,h,hx⟩)⟩

end OAI.NumberTheory.BSD.RADCOM.Sep
