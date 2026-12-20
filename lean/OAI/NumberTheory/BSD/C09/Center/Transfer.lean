module

public import OAI.NumberTheory.BSD.C09.Center.Inputs
public import OAI.NumberTheory.BSD.C09.Center.Cap
public import OAI.NumberTheory.BSD.C09.Vol.ModelOps
public import OAI.NumberTheory.BSD.C09.Center.Increment
public import OAI.NumberTheory.BSD.C09.Wave.Trim
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Center

open HeckeWeil.AR
open Numerics
open Filter Topology

variable {A : AC} [A.Tensor]
variable {G : PhaseGroup} {T : Kernel A G} {N : Numerics}
variable {ι : Type} [Fintype ι]

section Reversal

/-- Probe-edge family, reversed and realized as profiles. -/
@[expose] def oprof (G : PhaseGroup) (p : ι → WaveSum) (i : ι) : Profile G :=
  (star (p i)).profile G

omit [Fintype ι]

theorem regular_oprof (h : Model T N) (p : ι → WaveSum) (i : ι) :
    T.cost.Regular (oprof G p i) := h.regular _

theorem mass_oprof (h : Model T N) (p : ι → WaveSum) (i : ι) :
    (oprof G p i).mass = baseFee p i := by
  rw [oprof, WaveSum.mass_profile _ h.standard, WaveSum.mass_star]
  rfl

variable (G)

theorem oprof_add (p q : ι → WaveSum) :
    oprof G (p + q) = oprof G p + oprof G q := by
  ext1
  simp only [oprof, Pi.add_apply, star_add, WaveSum.profile_add]

theorem oprof_support (p : ι → WaveSum) (i) (z : Z G) :
    oprof G p i z ≠ 0 ↔ -z.t ∈ (p i).support := by
  rw [oprof, WaveSum.profile_ne_zero, WaveSum.mem_support_star]

theorem oprof_sup (p : ι → WaveSum) {u v : ι → WaveSum}
    (hd : ∀ i, Disjoint (u i).support (v i).support) (i) :
    oprof G (p + u) i ⊔ oprof G (p + v) i = oprof G (p + v + u) i := by
  ext z
  simp only [oprof_add, Pi.add_apply, Profile.sup_apply, Profile.add_apply]
  by_cases hu : oprof G u i z = 0
  · cash only [hu, (oprof G v i).nonneg z]
  have hv : oprof G v i z = 0 := by
    by_contra hv
    exact Set.disjoint_left.mp (hd i)
      ((oprof_support ..).mp hu) ((oprof_support ..).mp hv)
  cash only [hv, (oprof G u i).nonneg z]

end Reversal

/-- Opposite cut to the probe, in the base tensor arena. -/
@[expose] def opp (a : Arena T ι) (B : WGraph ι) (p : ι → WaveSum) : a.X.Cut :=
  a.opp (B.profile G) (oprof G p)

section Order

variable [ArenaAPI] [T.Sound] (a : Arena T ι) (B : WGraph ι)

theorem opp_add_le (p u : ι → WaveSum) : opp a B (p + u) ≤ opp a B p := by
  refine inf_le_inf le_rfl ?_
  rw [oprof_add]
  exact iInf_mono fun i => a.cyl_mono i (T.K_anti _ le_self_add)

theorem opp_add_le_slots (p u : ι → WaveSum) :
    opp a B (p + u) ≤ a.slots (oprof G p) :=
  (opp_add_le a B p u).trans inf_le_right

/-- Simultaneous imposition, for disjoint additions. -/
theorem opp_inf (p : ι → WaveSum) {u v : ι → WaveSum}
    (hd : ∀ i, Disjoint (u i).support (v i).support) :
    opp a B (p + u) ⊓ opp a B (p + v) = opp a B (p + v + u) := by
  simp only [opp, Arena.opp, Arena.slots, Arena.K]
  rw [inf_inf_inf_comm, inf_idem, ← iInf_inf_eq]
  simp_rw [← a.cyl_inf, ← T.K_sup, oprof_sup G p hd]

end Order

section Fit

/-- Actual widths of the arena agree with the chosen effective widths
on the base, accounting also for the incident family `p`. -/
@[expose] def Fits (a : Arena T ι) (B : WGraph ι) (k : ι → ℝ)
    (p : ι → WaveSum) : Prop :=
  a.w = B.width (k + baseFee p)

theorem exists_fits (T : Kernel A G) (B : WGraph ι) (k : ι → ℝ)
    (p : ι → WaveSum) : ∃ a : Arena T ι, Fits a B k p :=
  ⟨.std T _, rfl⟩

variable {a : Arena T ι} {B : WGraph ι} {k : ι → ℝ} {p : ι → WaveSum}

theorem Fits.eff (hw : Fits a B k p) : B.eff a.w = k + baseFee p := by
  rw [hw, B.eff_width]

theorem Fits.add (hw : Fits a B k p) (q : ι → WaveSum) :
    Fits a B (k - baseFee q) (p + q) := by
  rw [Fits, hw, baseFee_add]
  congr 1
  abel

variable [A.Ambient] [T.Sound] (h : Model T N)
include h

theorem Fits.len_eq [VolumeAPI] (hw : Fits a B k p) :
    len (opp a B p) = N.vol B k := by
  rw [opp, h.len_opp a B (regular_oprof h p), hw.eff]
  simp only [Pi.add_apply, mass_oprof h p, add_sub_cancel_right]

theorem Fits.call_eq [VolumeAPI] (hw : Fits a B k p) (t : ℝ) :
    a.X.D.callOn (opp a B p) (-(t + probeFee p)) =
      N.vol (B.aug p) (Sum.elim k fun _ => t) := by
  unfold opp oprof
  rw [h.call_opp a B (fun i => star (p i)), hw.eff]
  simp only [Pi.add_apply, baseFee, probeFee, star_star, WaveSum.mass_star,
    WaveSum.comass_star, add_sub_cancel_right]

theorem Fits.callLoss_eq [VolumeAPI] (hw : Fits a B k p) (t : ℝ) :
    a.X.D.callLoss (opp a B p) (t + probeFee p) = N.rawLoss B k p t := by
  rw [Degree.callLoss, hw.len_eq h, hw.call_eq h, rawLoss]

variable [SilkAPI] (s : Silks T) {c : ι → Profile G} {k' : ι → ℝ}

theorem Fits.len_inf (hw : Fits a B k p)
    (hc : ∀ i, T.cost.Regular (c i)) (hw' : ∀ i, k i - (c i).mass = k' i) :
    len (opp a B p ⊓ a.slots' s c) = N.vol B k' := by
  change len (a.oppSilk _ _ _ _) = _
  rw [h.len_oppSilk a s B (regular_oprof h p) hc, hw.eff]
  simp only [Pi.add_apply, mass_oprof h p, add_sub_cancel_right, hw']

theorem Fits.call_inf (hw : Fits a B k p)
    (hc : ∀ i, T.cost.Regular (c i)) (hw' : ∀ i, k i - (c i).mass = k' i) (t : ℝ) :
    a.X.D.callOn (opp a B p ⊓ a.slots' s c) (-(t + probeFee p)) =
      N.vol (B.aug p) (Sum.elim k' fun _ => t) := by
  change a.X.D.callOn (a.oppSilk s (B.profile G)
    (fun i => (star (p i)).profile G) c) _ = _
  rw [h.call_oppSilk a s B (fun i => star (p i)) hc, hw.eff]
  simp only [Pi.add_apply, baseFee, probeFee, star_star, WaveSum.mass_star,
    WaveSum.comass_star, add_sub_cancel_right, hw']

theorem Fits.callLoss_inf (hw : Fits a B k p)
    (hc : ∀ i, T.cost.Regular (c i)) (hw' : ∀ i, k i - (c i).mass = k' i) (t : ℝ) :
    a.X.D.callLoss (opp a B p ⊓ a.slots' s c) (t + probeFee p) =
      N.rawLoss B k' p t := by
  rw [Degree.callLoss, hw.len_inf h s hc hw', hw.call_inf h s hc hw', rawLoss]

end Fit

section Clear

variable {R : AC} {X : R.Bundle}

theorem callLoss_nonneg (hn : X.Neutral) {w : ℝ} (hw : 0 ≤ w) (U : X.Cut) :
    0 ≤ X.D.callLoss U w :=
  X.D.callLoss_nonneg hw (fun _ h => (hn.slopesLE.price_le h).trans_eq (zero_mul _)) U

theorem callLoss_nonpos {V : X.Cut} (h : X.Clear V) (w : ℝ) :
    X.D.callLoss V w ≤ 0 := by
  obtain ⟨hg, hz⟩ := X.deg_eq_zero.mp h.2
  exact (X.D.callLoss_le hg w).trans (neg_nonpos.mpr hz.ge)

theorem callLoss_inf_le {w : ℝ} (hw : 0 ≤ w) (U : X.Cut) {V : X.Cut} (h : X.Clear V) :
    X.D.callLoss (U ⊓ V) w ≤ X.D.callLoss U w := by
  obtain ⟨hg, hz⟩ := X.deg_eq_zero.mp h.2
  exact X.D.callLoss_inf_le (callLoss_nonneg h.1 hw) U hg hz.ge

end Clear

theorem exists_regular_mass (h : Model T N) {s : ℝ} (hs : 0 ≤ s) :
    ∃ F : Profile G, T.cost.Regular F ∧ F.mass = s := by
  obtain ⟨p, hp, -⟩ := WaveSum.exists_small_mass 1 zero_lt_one
  have hm : 0 < p.mass := WaveSum.mass_pos (by rintro rfl; simp at hp)
  refine ⟨_, h.regular ((s / p.mass) • p), ?_⟩
  rw [WaveSum.mass_profile _ h.standard,
    WaveSum.mass_smul_of_nonneg (div_nonneg hs hm.le), div_mul_cancel₀ _ hm.ne']

variable [A.Ambient] [T.Sound] [VolumeAPI] (h : Model T N)
include h

/-- Raw losses are monotone in base widths. Saturate desired reductions
by clear slots; meeting a clear cut cannot increase call loss. -/
theorem rawLoss_mono [SilkAPI] (s : Silks T) (B : WGraph ι) (p : ι → WaveSum)
    {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun k => N.rawLoss B k p t) := by
  intro k' k hle
  obtain ⟨a, hw⟩ := exists_fits T B k p
  choose c hc hm using fun i => exists_regular_mass h (sub_nonneg.mpr (hle i))
  have hw' (i) : k i - (c i).mass = k' i := by rw [hm, sub_sub_cancel]
  dsimp only
  rw [← hw.callLoss_inf h s hc hw', ← hw.callLoss_eq h]
  exact callLoss_inf_le (add_nonneg ht (probeFee_nonneg p)) _ (a.clear_slots' s c)

section Secant

variable [N.Basic]

theorem Fits.call_step {a : Arena T ι} {B : WGraph ι} {k : ι → ℝ} {p : ι → WaveSum}
    (hw : Fits a B k p) (u : ι → WaveSum) {t : ℝ} (hu : probeFee u ≤ t) (t' : ℝ) :
    (t' - t) * N.vol B (k - baseFee u) -
        N.loss B (k - baseFee u) (p + u) (t' - probeFee u) ≤
      a.X.D.callOn (opp a B (p + u)) (-(t' + probeFee p)) -
        a.X.D.callOn (opp a B (p + u)) (-(t + probeFee p)) := by
  have hpar (s : ℝ) : s + probeFee p = s - probeFee u + probeFee (p + u) := by
    rw [probeFee_add]
    abel
  rw [hpar t', hpar t, (hw.add u).call_eq h, (hw.add u).call_eq h]
  cash only [N.vol_aug_le B (k - baseFee u) (p + u) (sub_nonneg.mpr hu)] unfold [loss]

theorem loss_step [ArenaAPI] (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum)
    {u v : ι → WaveSum} (hd : ∀ i, Disjoint (u i).support (v i).support)
    {t t' : ℝ} (hu : probeFee u ≤ t) (hv : probeFee v ≤ t) (ht : t ≤ t') :
    N.loss B k p t' - N.loss B k p t ≤
      N.loss B (k - baseFee u) (p + u) (t' - probeFee u)
      + N.loss B (k - baseFee v) (p + v) (t' - probeFee v)
      + (t' - t) * ((N.vol B k - N.vol B (k - baseFee u)) -
          (N.vol B (k - baseFee v) - N.vol B (k - baseFee v - baseFee u))) := by
  obtain ⟨a, hw⟩ := exists_fits T B k p
  have hc := a.X.D.callOn_secant_pair
    (opp_add_le a B p u) (opp_add_le a B p v)
    (add_le_add ht (le_refl (probeFee p)))
  rw [opp_inf a B p hd, ((hw.add v).add u).len_eq h, hw.call_eq h, hw.call_eq h] at hc
  rw [loss, loss]
  cash only [hc, hw.call_step h u hu t', hw.call_step h v hv t']

end Secant

section Strip

open Real

/-- Effective widths for comparison under stripping. -/
@[expose] def strip (k : ι → ℝ) (x : ℝ) (p : ι → WaveSum) : ι ⊕ Unit → ℝ :=
  Sum.elim (k - baseFee p) (fun _ => x - probeFee p)

/-- Charge controlling raw loss uniformly, hence opposite degree. -/
@[expose] def debt (N : Numerics) (k : ι → ℝ) (p : ι → WaveSum) : ℝ :=
  (exp 1 * envelope k) * (∑ i, N.discrepancy (p i) 0)^2 + probeFee p * envelope k

theorem Fits.price_bound [N.Basic] [N.Compare] {a : Arena T ι}
    {B : WGraph ι} {k : ι → ℝ} {p : ι → WaveSum} (hw : Fits a B k p) :
    -debt N k p ≤ a.X.price (opp a B p) := by
  refine (a.X.coe_le_deg.mp (a.X.closed_D.coe_le_extd_iff.mpr ?_)).2
  intro v _
  rw [neg_add_le_iff_le_add, ← sub_le_iff_le_add]
  change a.X.D.callLoss (opp a B p) v ≤ _
  rw [← sub_add_cancel v (probeFee p), hw.callLoss_eq h, rawLoss_eq]
  exact add_le_add (N.loss_le ..)
    (mul_le_mul_of_nonneg_left (N.vol_le_envelope ..) (probeFee_nonneg p))

theorem Fits.vol_strip_le [N.Basic] [ArenaAPI] {a : Arena T ι}
    {B : WGraph ι} {k : ι → ℝ} {r : ι → WaveSum} (hw : Fits a B k r)
    (x : ℝ) (p : ι → WaveSum) :
    N.vol (B.aug (p + r)) (strip k x p) ≤
      a.X.D.callOn (opp a B r ⊓ a.slots (oprof G p)) (-x) + debt N k r := by
  rw [add_comm p]
  calc
    _ ≤ a.X.D.callOn (opp a B (r + p)) (-x) +
        probeFee r * N.vol B (k - baseFee p) := by
      have hc := (hw.add p).call_eq h (x - probeFee p - probeFee r)
      rw [probeFee_add, show _ + (probeFee r + probeFee p) = x by abel] at hc
      rw [hc, ← sub_le_iff_le_add']
      simpa only [strip, sub_sub_cancel] using N.vol_aug_secant_le B (k - baseFee p) (r + p)
        (sub_le_self (x - probeFee p) (probeFee_nonneg r))
    _ ≤ _ := by
      refine add_le_add (a.X.D.callOn_mono (le_inf (opp_add_le ..) ?_) _) ?_
      · rw [add_comm r]; exact opp_add_le_slots ..
      · have hm := N.vol_mono B (sub_le_self k (baseFee_nonneg p))
        exact (mul_le_mul_of_nonneg_left (hm.trans (N.vol_le_envelope B k))
          (probeFee_nonneg r)).trans (le_add_of_nonneg_left (by
            have := envelope_pos k
            positivity))

theorem strip_le [N.Basic] [N.Compare] [ArenaAPI] {p q : ι → WaveSum}
    (hq : ∀ i, (oprof G q i).Inside (oprof G p i))
    (k : ι → ℝ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ (B : WGraph ι) (r : ι → WaveSum),
      N.vol (B.aug (p + r)) (strip k x p) ≤
        N.vol (B.aug q) (strip k x q) + ε + C * debt N k r := by
  have he := div_pos hε (envelope_pos k)
  obtain ⟨C, hC, hh⟩ := T.uniform_opp x (regular_oprof h p) (regular_oprof h q) hq _ he
  refine ⟨C + 1, fun B r => ?_⟩
  obtain ⟨a, hw⟩ := exists_fits T B k r
  specialize hh a _ _ (h.regular_graph B) (regular_oprof h r)
  have hrev (i) : star (oprof G q i) = (q i).profile G := by
    rw [oprof, WaveSum.profile_star, star_star]
  have hmass (i) : (oprof G q i).comass = (q i).mass := by
    rw [oprof, WaveSum.comass_profile _ h.standard, WaveSum.comass_star]
  have heff (i) : (B.profile G).eff a.w i - (oprof G q i).mass - (oprof G r i).mass =
      (k - baseFee q) i := by
    rw [mass_oprof h, mass_oprof h, B.eff_profile h.standard, hw.eff,
      Pi.add_apply, Pi.sub_apply]
    abel
  simp only [hrev, heff, hmass] at hh
  rw [← Edges.profile_aug, ← h.vol] at hh
  rw [← opp, hw.len_eq h] at hh
  rw [add_mul, one_mul, ← add_assoc]
  refine (hw.vol_strip_le h x p).trans (add_le_add (hh.trans ?_) le_rfl)
  rw [sub_eq_add_neg, ← mul_neg]
  exact add_le_add (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (N.vol_le_envelope B k) he.le).trans_eq
      (div_mul_cancel₀ ε (envelope_pos k).ne')))
    (mul_le_mul_of_nonneg_left (neg_le.mp (hw.price_bound h)) hC)

end Strip

section Trim

variable (p : ι → WaveSum)

@[expose] def trim (n : ℕ) : ι → WaveSum := fun i => (p i).trim n

section
omit h [VolumeAPI] [Fintype ι]

theorem inside_trim (G : PhaseGroup) (n : ℕ) (i : ι) :
    (oprof G (trim p n) i).Inside (oprof G p i) := by
  rw [oprof, oprof, trim, ← WaveSum.trim_star]
  exact WaveSum.inside_trim ..

theorem baseFee_trim :
    Tendsto (fun n => baseFee (trim p n)) atTop (𝓝 (baseFee p)) :=
  tendsto_pi_nhds.mpr fun i => WaveSum.tendsto_trim_comass (p i)
end

theorem vol_strip_trim (B : WGraph ι) (k : ι → ℝ) (x : ℝ) :
    Tendsto (fun n => N.vol (B.aug (trim p n)) (strip k x (trim p n))) atTop
      (𝓝 (N.vol (B.aug p) (strip k x p))) := by
  simp only [h.vol]
  refine T.volume_tendsto (fun _ => h.regular_graph _) (h.regular_graph _) ?_ ?_ ?_
  · rintro (i|_) (j|_) <;>
      simp only [Edges.profile_apply, Edges.aug_ll, Edges.aug_rr, Edges.aug_lr,
        Edges.aug_rl, trim, ← WaveSum.trim_star]
    · exact monotone_const
    · exact WaveSum.monotone_trim_profile _ _
    · exact WaveSum.monotone_trim_profile _ _
    · exact monotone_const
  · rintro (i|_) (j|_) z <;>
      simp only [Edges.profile_apply, Edges.aug_ll, Edges.aug_rr, Edges.aug_lr,
        Edges.aug_rl, trim, ← WaveSum.trim_star]
    · exact tendsto_const_nhds
    · exact WaveSum.tendsto_trim_apply ..
    · exact WaveSum.tendsto_trim_apply ..
    · exact tendsto_const_nhds
  · apply tendsto_pi_nhds.mpr
    rintro (i|_)
    · exact tendsto_const_nhds.sub (tendsto_pi_nhds.mp (baseFee_trim p) i)
    · exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => (p i).tendsto_trim_mass)

end Trim

omit h [VolumeAPI] in
theorem exists_strip (X : WGraph (ι ⊕ Unit)) (w : ι ⊕ Unit → ℝ) :
    ∃ B : WGraph ι, ∃ p k x, X = B.aug p ∧ w = strip k x p := by
  let p := fun i => X (.inl i) (.inr ())
  refine ⟨_, p, w ∘ Sum.inl + baseFee p, w (.inr ()) + probeFee p,
    X.aug_self.symm, ?_⟩
  rw [strip, add_sub_cancel_right, add_sub_cancel_right]
  funext i; cases i <;> rfl

/-- Preservation of upper stability on adding a star. This strips the
incident additions at one vertex. -/
theorem quiet_aug [N.Basic] [N.Compare] [ArenaAPI] {α : Type}
    {l : Filter α} {R : α → WGraph ι} {r : α → ι → WaveSum}
    (hR : N.Quiet l (fun n => (R n).aug 0))
    (hd : ∀ i, Tendsto (fun n => N.discrepancy (r n i) 0) l (𝓝 0))
    (hf : Tendsto (fun n => probeFee (r n)) l (𝓝 0)) :
    N.Quiet l (fun n => (R n).aug (r n)) := by
  intro X w s
  obtain ⟨B,p,k,x,rfl,rfl⟩ := exists_strip X w
  intro hs
  obtain ⟨s',hs',hss⟩ := exists_between hs
  obtain ⟨m,hm⟩ := ((vol_strip_trim h p B k x).eventually_lt_const hs').exists
  obtain ⟨C,hC⟩ := strip_le h (inside_trim p G m) k x (half_pos (sub_pos.mpr hss))
  have ht : Tendsto (fun n => C * debt N k (r n)) l (𝓝 0) := by
    have hs₁ := tendsto_finsetSum Finset.univ (fun i _ => hd i)
    have hs₂ := (hs₁.pow 2).const_mul (Real.exp 1 * envelope k)
    simpa [debt] using (hs₂.add (hf.mul_const (envelope k))).const_mul C
  filter_upwards [hR _ _ _ hm, ht.eventually_lt_const (half_pos (sub_pos.mpr hss))]
    with n hn hn'
  rw [← Edges.aug_add, add_zero] at hn
  rw [← Edges.aug_add]
  exact (hC _ _).trans_lt (by cash only [hn, hn'])

end OAI.NumberTheory.BSD.C09.Center
