module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Strip

/-!
# Splitting on subbands

`Splits B U` asserts stability and splitting of a cut on all subbands
of B. It follows from `Stitched`, or by `Good.splits` from unfettered
splitting and stability with regularity at a single width.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Ob Arr Cut Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {D : Drum W} {A B : Box} {U V : Thread W}

section Splits
variable {ι : Type} [Fintype ι] {F : ι → Box}

theorem Splits.self (x : D.Splits B U) : D.Stable B (U B) := by
  simpa only [Box.withBand_band] using x.stable le_rfl

attribute [wt_fwd] Splits.self

theorem Splits.sub (x : D.Splits B U) (l : A.band ≤ B.band) (e : A.h = B.h) :
    D.Stable A (U A) := by
  have h := x.stable l
  rwa [show B.withBand A.band = A from Box.ext rfl e.symm] at h

omit [Fintype ι] in
theorem Splits.part (x : D.Splits B U) (s : B.Split F) (i) : D.Stable (F i) (U (F i)) :=
  x.sub (s.le i).1 (s.thick i)

variable [W.Here] [BackAPI] [DrumAPI]

theorem Good.comap_up_split (h : D.Good) (s : B.Split F) {w}
    (Y : ι → W.G.Back.Cut) (i) (l : Y i ≤ D.full (F i) w) :
    (D.up (F i) B w).comap
      (Finset.univ.sup (fun j => (D.up (F j) B w).map (Y j))) = Y i := by
  rwₒ [← (h.mono_up (s.le i) w).map_inj, map_comap, inf_comm]
  exact (h.direct_up s w).sup_inf (fun _ => map_le_im ..) _

theorem Splits.comap_up (x : D.Splits B U) (h : D.Good) (l : A.band ≤ B.band)
    (e : A.h = B.h) (w) :
    (D.up A B w).comap (U B w) = U A w := by
  obtain ⟨_, _, _, s, i, rfl⟩ := Box.exists_split_mem l e
  rw [← x.split s]
  exact h.comap_up_split s _ i ((x.part s i).regular w).le

/-- A criterion handy when the data are supplied across all boxes. -/
theorem Good.splits (h : D.Good)
    (p : ∀ A {u w}, u ≤ w → (D.del D.p A w u).map (U A w) = U A u)
    (q : ∀ A {u w}, u ≤ w → (D.del D.q A w u).map (U A w) = U A u)
    (split : ∀ {κ : Type} [Fintype κ] {F : κ → Box} (_ : B.Split F) (w),
      Finset.univ.sup (fun i => (D.up (F i) B w).map (U (F i) w)) = U B w)
    {w} (x : W.Regular (D.S B w) (U B w)) :
    D.Splits B U where
  split s := split s
  stable l := by
    refine ⟨h.pinned_of_q (w := w) (fun _ _ k => q _ k) ?_, p _⟩
    rename_i I
    obtain ⟨_, _, G, s, i, e⟩ := Box.exists_split_mem (A := B.withBand I) l rfl
    have y := h.regular_comap_up x (G i)
    have yi : U (G i) w ≤ D.full (G i) w := by
      rw [← q (G i) (le_refl w)]
      wt
    rw [← e]
    rwa [← split s, h.comap_up_split s _ i yi] at y

theorem Good.len_split (h : D.Good) (s : B.Split F) {w}
    (Y : ι → W.G.Back.Cut) (l : ∀ i, Y i ≤ D.full (F i) w) :
    len (Finset.univ.sup (fun i => (D.up (F i) B w).map (Y i))) = ∑ i, len (Y i) := by
  rw [(h.direct_up s w).len_sup (fun _ => map_le_im ..)]
  exact Finset.sum_congr rfl (fun i _ => (h.mono_up (s.le i) w).len_map (by wt))

theorem Splits.len_sum (x : D.Splits B U) (h : D.Good) (s : B.Split F) (w) :
    len (U B w) = ∑ i, len (U (F i) w) := by
  rw [← x.split s]
  exact h.len_split s _ (fun i => ((x.part s i).regular w).le)

theorem Stitched.splits {a} (x : D.Stitched U a) (h : D.Good) (B) :
    D.Splits B U where
  stable _ := x.stable _
  split s w := by
    refine eq_of_len_eq (Finset.sup_le (fun i _ => x.up (s.le i) w)) ?_
    rw [h.len_split s _ (fun i => ((x.stable _).regular _).le)]
    simp only [x.len, h.rank_S, ← Finset.sum_mul, ← Finset.mul_sum, s.sum_mass]

theorem Splits.inf (x : D.Splits B U) (h : D.Good) (y : D.Splits B V) :
    D.Splits B (U ⊓ V) where
  stable l := (x.stable l).inf h (y.stable l)
  split s w := by
    simp only [Pi.inf_apply]
    rw [← x.split s, ← y.split s, (h.direct_up s w).sup_inf_sup
      (fun _ => map_le_im ..) (fun _ => map_le_im ..)]
    exact Finset.sup_congr rfl (fun i _ => (h.mono_up (s.le i) w).map_inf ..)

omit [W.Here] [DrumAPI] in
theorem Splits.sup (x : D.Splits B U) (y : D.Splits B V) : D.Splits B (U ⊔ V) where
  stable l := (x.stable l).sup (y.stable l)
  split s w := by
    simp only [Pi.sup_apply, Arr.map_sup]
    rw [← x.split s, ← y.split s, ← Finset.sup_sup]
    rfl

end Splits

section Cost

variable [BackAPI] {ι : Type*} {S : W.C.Ob}

theorem regular_fsup (s : W.Bundle S)
    {F : Finset ι} {X : ι → W.G.Back.Cut} (x : ∀ i ∈ F, W.Regular S (X i)) :
    W.Regular S (F.sup X) :=
  Finset.sup_induction s.regular_bot (fun _ a _ b => a.sup b) x

theorem cost_fsup_indep (s : W.Bundle S)
    {F : Finset ι} {X : ι → W.G.Back.Cut} (x : ∀ i ∈ F, W.Regular S (X i))
    (ind : F.SupIndep X) :
    W.cost S (F.sup X) ≤ ∑ i ∈ F, W.cost S (X i) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert i F hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have l : F ⊆ insert i F := Finset.subset_insert _ _
    have m : i ∈ insert i F := Finset.mem_insert_self ..
    have r := (x i m).submod (regular_fsup s (fun j hj => x j (l hj)))
    rw [(ind l m hi).eq_bot, W.cost_bot, zero_add] at r
    exact r.trans (add_le_add le_rfl (ih (fun j hj => x j (l hj)) (ind.subset l)))

end Cost

variable [W.Here] [BackAPI] [DrumAPI]

theorem Splits.cost_le_sum {ι : Type} [Fintype ι] {F : ι → Box}
    (x : D.Splits B U) (h : D.Good) (s : B.Split F) (w) :
    D.cost B (U B) w ≤ ∑ i, D.cost (F i) (U (F i)) w := by
  unfold cost
  rw [← x.split s]
  refine (cost_fsup_indep (h.bundle_S ..)
    (fun i _ => h.regular_map_up ((x.part s i).regular _) _)
    ((h.direct_up s w).indep_sub (fun _ => map_le_im ..))).trans ?_
  exact Finset.sum_le_sum (fun i _ => h.cost_map_up ((x.part s i).regular _) (s.le i))

theorem Splits.rate_sum [BackLocal] {ι : Type} [Fintype ι] {F : ι → Box}
    (x : D.Splits B U) (h : D.Good) (s : B.Split F) :
    D.rate B (U B) = ∑ i, D.rate (F i) (U (F i)) := by
  apply slope_eq (a := D.cost B (U B) 0)
    (b := ∑ i, D.cost (F i) (U (F i)) 0)
  intro t
  rw [Finset.mul_sum, ← Finset.sum_add_distrib,
    ← (sub_zero t)]
  -- restore exactly one subtraction per factor
  rw [← x.self.cost_affine h t 0]
  refine (x.cost_le_sum h s t).trans (Finset.sum_le_sum (fun i _ => ?_))
  exact ((x.part s i).cost_affine h t 0).le

section Low

open Filter Topology

/-- Stable cuts at every slot with cost tending to zero at low frequency. -/
structure Calm (D : Drum W) (U : Thread W) : Prop where
  stable (B : Box) : D.Stable B (U B)
  low : D.Low U

attribute [wt_fwd] Calm.stable

omit [DrumAPI] [BackAPI] in
theorem Coherent.calm {a} (x : D.Coherent U a) : D.Calm U :=
  ⟨x.stable,x.low⟩

omit [DrumAPI] in
theorem Good.calm_bot (h : D.Good) : D.Calm ⊥ where
  stable := h.stable_bot
  low B := by
    simp [cost]

omit [DrumAPI] in
theorem Good.exists_bound (h : D.Good) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Box) w,
      D.cost B (D.full B) w ≤ D.ρ * B.vol * (w + K * B.allowance) := by
  obtain ⟨k,b⟩ := h.rf.bound
  refine ⟨max k 0, le_max_right .., fun B w => ?_⟩
  rw [cost, full_apply, (h.bundle_S ..).cost_full]
  refine le_trans (b B w) ?_
  change D.ρ * _ * _ ≤ _
  have := h.pos
  have := B.allowance_nonneg
  gcongr
  exact le_max_left ..

theorem Good.calm_full (h : D.Good) : D.Calm D.full where
  stable := h.stable_full
  low B := by
    obtain ⟨K, _, b⟩ := h.exists_bound
    apply squeeze_zero (fun t => (h.stable_full _).cost_nonneg h (by simp)) (fun t => b _ _)
    simpa only [Box.vol_translate, Box.allowance_translate, mul_zero, zero_mul] using
      (((Real.tendsto_exp_atBot.const_mul B.vol).const_mul D.ρ).mul_const
        (B.mass + K * B.allowance))

theorem Calm.inf (x : D.Calm U) (h : D.Good) (y : D.Calm V) : D.Calm (U ⊓ V) where
  stable B := (x.stable B).inf h (y.stable B)
  low B := by
    refine squeeze_zero (fun t =>
      ((x.stable _).inf h (y.stable _)).cost_nonneg h (by simp)) (fun t => ?_)
      (zero_add (0:ℝ) ▸ (x.low B).add (y.low B))
    exact (le_add_of_nonneg_right ((x.stable _).sup (y.stable _) |>.cost_nonneg h
      (by simp))).trans (((x.stable _).regular _).submod ((y.stable _).regular _))

theorem Calm.sup (x : D.Calm U) (h : D.Good) (y : D.Calm V) : D.Calm (U ⊔ V) where
  stable B := (x.stable B).sup (y.stable B)
  low B := by
    refine squeeze_zero (fun t =>
      ((x.stable _).sup (y.stable _)).cost_nonneg h (by simp)) (fun t => ?_)
      (zero_add (0:ℝ) ▸ (x.low B).add (y.low B))
    exact (le_add_of_nonneg_left ((x.stable _).inf h (y.stable _) |>.cost_nonneg h
      (by simp))).trans (((x.stable _).regular _).submod ((y.stable _).regular _))

theorem Calm.of_le (h : D.Good) (x : ∀ B, D.Stable B (U B))
    {f : Box → ℝ} (b : ∀ B, D.cost B (U B) B.mass ≤ f B)
    (l : ∀ B : Box, Tendsto (fun t => f (B.translate t)) atBot (𝓝 0)) :
    D.Calm U where
  stable := x
  low B := by
    apply squeeze_zero (fun t => (x _).cost_nonneg h (by simp)) (fun t => ?_) (l B)
    simpa only [Box.mass_translate] using b (B.translate t)

omit [DrumAPI] in
theorem Good.len_full (h : D.Good) (B w) : len (D.full B w) = D.ρ * B.mass := by
  rw [full_apply, ← Ob.rk, rk_H, h.rank_S]

theorem tendsto_rate [BackLocal] (x : ∀ B, D.Stable B (U B)) (h : D.Good) (B : Box) :
    Tendsto (fun t => D.rate (B.translate t) (U (B.translate t))) atBot (𝓝 0) := by
  have b (A : Box) : D.rate A (U A) ≤ A.nuHi * (D.ρ * A.mass) := by
    rw [← h.len_full A 0]
    exact ((x A).rate_le_nuHi h 0).trans
      (mul_le_mul_of_nonneg_left (len_mono ((x A).le_full 0)) (by positivity))
  apply squeeze_zero (fun _ => (x _).rate_nonneg h) (fun t => b (B.translate t))
  simpa only [Box.mass_translate, Box.band_translate, Band.nuHi_translate,
    mul_zero, zero_mul] using
    (Real.tendsto_exp_atBot.const_mul B.nuHi).mul_const (D.ρ * B.mass)

theorem Calm.tendsto [BackLocal] (x : D.Calm U) (h : D.Good) (B : Box) (w) :
    Tendsto (fun t => D.cost (B.translate t) (U (B.translate t)) w) atBot (𝓝 0) := by
  simp only [fun t => (x.stable (B.translate t)).cost_affine h w B.mass]
  simpa using (x.low B).add ((tendsto_rate x.stable h B).const_mul (w-B.mass))

end Low

section Stitch

omit [DrumAPI] in
theorem Good.coherent_bot (h : D.Good) : D.Coherent ⊥ 0 where
  stable := h.stable_bot
  up _ _ := by simp
  len _ _ := by simp
  low := h.calm_bot.low
  crossing := by
    filter_upwards with p
    intro d A B hab w
    rw [Pi.bot_apply, Pi.bot_apply, h.bar_bot p hab.nonneg, Arr.map_bot]
    exact bot_le

theorem Good.coherent_full (h : D.Good) : D.Coherent D.full 1 where
  stable := h.stable_full
  up _ _ := by wt
  len _ _ := by rw [h.len_full, h.rank_S, mul_one]
  low := h.calm_full.low
  crossing := by
    filter_upwards with p
    intro d A B hab w
    simp only [full_apply, h.bar_full p hab.nonneg]
    wt

omit [DrumAPI] in
theorem Good.tight_full (h : D.Good) : D.Tight D.full := by
  intro A B hab w
  rwₒ [full_apply, full_apply, ← h.tgt_up A B w, ← h.src_up A B w, comap_full]

omit [BackAPI] in
theorem Good.tight_bot (h : D.Good) : D.Tight ⊥ := by
  intro A B hab w
  exact (h.mono_up hab w).ker

omit [DrumAPI] [W.Here] [BackAPI] in
/-- Arbitrary unit-mass box to read fractions. -/
@[expose] def sample : Box :=
  ⟨⟨0, 0.5, by norm_num, by norm_num⟩, 2, by norm_num⟩

omit [DrumAPI] [W.Here] [BackAPI] in
@[simp] theorem mass_sample : sample.mass = 1 := by
  norm_num [Box.mass, sample, Band.ell]

omit [DrumAPI] [BackAPI] in
theorem Stitched.len_sample {a} (x : D.Stitched U a) (h : D.Good) (w) :
    OAI.NumberTheory.HeckeWeil.AR.len (U sample w) = D.ρ * a := by rw [x.len, h.rank_S, mass_sample, mul_one]

omit [DrumAPI] [BackAPI] in
theorem Stitched.mono {a b} (x : D.Stitched U a) (h : D.Good) (y : D.Stitched V b) (l : U ≤ V) :
    a ≤ b := by
  rw [← mul_le_mul_iff_right₀ h.pos, ← x.len_sample h 0, ← y.len_sample h 0]
  exact len_mono (l _ _)

omit [DrumAPI] [BackAPI] in
theorem Stitched.unique {a b} (x : D.Stitched U a) (h : D.Good) (y : D.Stitched U b) :
    a = b :=
  le_antisymm (x.mono h y le_rfl) (y.mono h x le_rfl)

omit [DrumAPI] [BackAPI] in
theorem Stitched.nonneg {a} (x : D.Stitched U a) (h : D.Good) : 0 ≤ a :=
  nonneg_of_mul_nonneg_right ((x.len_sample h 0) ▸ len_nonneg _) h.pos

omit [DrumAPI] in
theorem Stitched.le_one {a} (x : D.Stitched U a) (h : D.Good) : a ≤ 1 := by
  rw [← mul_le_mul_iff_right₀ h.pos, ← x.len_sample h 0, ← mass_sample, ← h.len_full sample 0]
  exact len_mono ((x.stable _).le_full _)

end Stitch
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
