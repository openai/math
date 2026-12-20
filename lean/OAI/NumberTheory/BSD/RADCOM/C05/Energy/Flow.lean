module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.LimitDefs
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailUI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Ops
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology

/-!
# Scalar energy flow and tightness

* Growth bounds control stage energies; slope convergence gives calls,
  puts and the tail formula for escaped energy.
* Bound the two-sided score tail after adding degrees or applying charges.
  In particular, tightness (uniform score second moment tail control)
  persists, and escapes under charges with bounded scores do not change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {ι : Type*} {l : Filter ι} {u : Ultrafilter ι}
variable {L : ι → Type*} [∀ i, RankLat (L i)]
variable {M : Type*} [RankLat M]
variable {J : Type*} [Fintype J]

lemma ENet.base
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [One V] [LE V]
    {d : ∀ i, Deg (L i) V} (h : ENet l d) : ∀ᶠ i in l, (d i).EBase :=
  h.elim fun _ hc => hc.mono fun _ hi => hi.toEBase

variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}

lemma ENet.fin (h : ENet l d) : ∀ᶠ i in l, (d i).EFin :=
  h.elim fun _ hc => hc.mono fun _ hi => hi.eFin

lemma eNet_iff : ENet l d ↔ ∃ b, ∀ᶠ i in l, (d i).EFin ∧ (d i).s ≤ b := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c^2/2,h.mono fun _ hi => ⟨hi.eFin,hi.s_le⟩⟩
  · rintro ⟨b,h⟩
    exact ⟨√(2*b),h.mono fun _ hi =>
      hi.1.bound.mono (Real.sqrt_le_sqrt (by gcongr; exact hi.2))⟩

lemma ENet.tendsto_s (h : ENet u d) :
    Tendsto (fun i => (d i).s) u (𝓝 (limUnder u (fun i => (d i).s))) := by
  obtain ⟨b,hb⟩ := eNet_iff.mp h
  obtain ⟨t,-,ht⟩ := (isCompact_Icc (a := 0) (b := b)).ultrafilter_le_nhds
    (u.map (fun i => (d i).s)) (le_principal_iff.mpr
      (hb.mono fun _ hi => ⟨hi.1.toEBase.s_nonneg,hi.2⟩))
  have ht : Tendsto (fun i => (d i).s) u (𝓝 t) := ht
  rwa [ht.limUnder_eq]

lemma ETight.ui2 (h : ETight l d) : SLaw.UI2 (fun i => (d i).slope) l := h

lemma ETight.net (h : ETight l d) (ev : ∀ᶠ i in l, (d i).EFin) : ENet l d := by
  obtain ⟨c,hc⟩ := h.ui2.ms
  rw [eNet_iff]
  refine ⟨c/2,?_⟩
  filter_upwards [ev,hc] with i hi hc
  rw [hi.slope_ms] at hc
  exact ⟨hi,by linarith⟩

lemma ETight.total (h : ETight l d) (ev : ∀ᶠ i in l, (d i).EFin) :
    ∃ c, ∀ᶠ i in l, total (L i) ≤ c := by
  obtain ⟨c,hc⟩ := h.ui2.mass
  exact ⟨c,(ev.and hc).mono fun _ h => h.1.slope_mass ▸ h.2⟩

namespace Flow

theorem of_H (net : ENet l d) (hD : D.EFin)
    (hm : Tendsto (fun i => total (L i)) l (𝓝 (total M)))
    (ht : Tendsto (fun i => (d i).deg ⊤) l (𝓝 (D.deg ⊤)))
    (hc : ∀ t, Tendsto (fun i => (d i).H t) l (𝓝 (D.H t))) : Flow l d D := by
  refine ⟨net,hD,SLaw.tendsto_of_call ?_ ?_ (fun t => ?_)⟩
  · rw [hD.slope_mass]
    exact hm.congr' (net.fin.mono fun _ hi => hi.slope_mass.symm)
  · rw [hD.slope_moment]
    exact ht.congr' (net.fin.mono fun _ hi => hi.slope_moment.symm)
  · rw [hD.slope_call]
    exact (hc _).congr' (net.fin.mono fun _ hi => (hi.slope_call _).symm)

section
variable (h : Flow l d D)
include h

theorem tendsto_H {ts : ι → ℝ} {t} (ht : Tendsto ts l (𝓝 t)) :
    Tendsto (fun i => (d i).H (ts i)) l (𝓝 (D.H t)) := by
  rw [← h.fin.slope_call]
  exact (h.tendsto_slope.slCall₂ ht).congr' (h.net.fin.mono fun _ hi => hi.slope_call _)

theorem tendsto_put {ts : ι → ℝ} {t} (ht : Tendsto ts l (𝓝 t)) :
    Tendsto (fun i => (d i).put (ts i)) l (𝓝 (D.put t)) := by
  rw [← h.fin.slope_put]
  exact (h.tendsto_slope.slPut₂ ht).congr' (h.net.fin.mono fun _ hi => hi.slope_put _)

theorem tendsto_total : Tendsto (fun i => total (L i)) l (𝓝 (total M)) := by
  rw [← h.fin.slope_mass]
  exact h.tendsto_slope.slMass.congr' (h.net.fin.mono fun _ hi => hi.slope_mass)

theorem tendsto_top : Tendsto (fun i => (d i).deg ⊤) l (𝓝 (D.deg ⊤)) := by
  rw [← h.fin.slope_moment]
  exact h.tendsto_slope.slMoment.congr' (h.net.fin.mono fun _ hi => hi.slope_moment)

theorem tight_iff_s : ETight l d ↔ Tendsto (fun i => (d i).s) l (𝓝 D.s) := by
  rw [ETight, SLaw.UI2.iff_tendsto h.tendsto_slope (h.net.fin.mono fun _ hi => hi.slope_square),
    h.fin.slope_ms]
  refine ⟨fun ht => ?_, fun ht => (ht.const_mul _).congr' (h.net.fin.mono fun _ hi =>
    hi.slope_ms.symm)⟩
  have ht' := ht.div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num)] at ht'
  refine ht'.congr' ?_
  filter_upwards [h.net.fin] with i hi
  rw [hi.slope_ms, mul_div_cancel_left₀ _ (by norm_num)]

theorem tendsto_s (ht : ETight l d) : Tendsto (fun i => (d i).s) l (𝓝 D.s) := h.tight_iff_s.mp ht
end

variable (h : Flow u d D)
include h

theorem tendsto_s_escape : Tendsto (fun i => (d i).s) u (𝓝 (D.s + escape u d D)) := by
  simpa [escape] using h.net.tendsto_s

theorem tight_iff_escape : ETight u d ↔ escape u d D = 0 := by
  rw [h.tight_iff_s, escape, sub_eq_zero]
  exact ⟨fun ht => ht.limUnder_eq, fun ht => ht ▸ h.net.tendsto_s⟩

theorem tendsto_tail {r} (hr : 0 ≤ r) :
    Tendsto (fun i => (d i).slope.tailReal r) u (𝓝 (D.slope.tailReal r + escape u d D)) := by
  have hs := h.fin.slope_square.head_add_tailReal hr
  rw [h.fin.slope_ms] at hs
  have ht := h.tendsto_s_escape.sub (h.tendsto_slope.slHead r)
  rw [show D.s + escape u d D - D.slope.head r = D.slope.tailReal r + escape u d D by linarith] at ht
  refine ht.congr' ?_
  filter_upwards [h.net.fin] with i hi
  have he := hi.slope_square.head_add_tailReal hr
  rw [hi.slope_ms] at he
  linarith

theorem escape_nonneg : 0 ≤ escape u d D := by
  have ht : Tendsto (fun r => D.slope.tailReal r + escape u d D) atTop (𝓝 (escape u d D)) := by
    simpa using h.fin.slope_square.tendsto_tailReal.add_const (escape u d D)
  exact ge_of_tendsto ht ((eventually_ge_atTop 0).mono fun r hr =>
    ge_of_tendsto (h.tendsto_tail hr) (Eventually.of_forall fun _ => SLaw.tailReal_nonneg _ _))

/-- Escapes are monotone in score tails, also allowing shift of strike. -/
theorem escape_mono {d' : ∀ i, Deg (L i) ℝ} {D' : Deg M ℝ}
    (h' : Flow u d' D') (b : ℝ)
    (he : ∀ᶠ i in u, ∀ r, (d i).slope.tailReal (r+b) ≤ (d' i).slope.tailReal r) :
    escape u d D ≤ escape u d' D' := by
  have ht := h'.fin.slope_square.tendsto_tailReal.add_const (escape u d' D')
  rw [zero_add] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-b)] with r hr hr'
  exact (le_add_of_nonneg_left (D.slope.tailReal_nonneg _)).trans
    (le_of_tendsto_of_tendsto (h.tendsto_tail (show 0 ≤ r+b by linarith)) (h'.tendsto_tail hr)
      (he.mono fun _ hi => hi r))

end Flow

theorem ETight.of_tail {d' : ∀ i, Deg (L i) ℝ}
    (h : ETight l d)
    (hd : ∀ᶠ i in l, (d i).EFin) (hd' : ∀ᶠ i in l, (d' i).EFin)
    (b : ℝ) (he : ∀ᶠ i in l, ∀ r, (d' i).slope.tailReal (r+b) ≤ (d i).slope.tailReal r) :
    ETight l d' := by
  obtain ⟨c,hc⟩ := h.total hd
  refine SLaw.UI2.mk ⟨c,(hd'.and hc).mono fun _ hi => (hi.1.slope_mass).trans_le hi.2⟩
    (hd'.mono fun _ hi => hi.slope_square) fun _ hε => ?_
  obtain ⟨r,hr,ht⟩ := ((eventually_ge_atTop (-b)).and (h.ui2.tails_eventually hε)).exists
  exact ⟨r+b, by linarith, (he.and ht).mono fun _ hi => (hi.1 r).trans hi.2⟩

section add

lemma EFin.H_add {D' : Deg M ℝ} (h : D.EFin) (h' : D'.EFin) (s t : ℝ) :
    (D+D').H (s+t) ≤ D.H s + D'.H t := by
  rw [(h.add h').feasible.H_le_iff]
  rintro x ⟨hx,hx'⟩
  refine le_trans ?_ (add_le_add (h.score_le_H s hx) (h'.score_le_H t hx'))
  simp only [score, deg_add]
  exact le_of_eq (by ring)

lemma EFin.put_add {D' : Deg M ℝ} (h : D.EFin) (h' : D'.EFin) (s t : ℝ) :
    (D+D').put (s+t) ≤ D.put s + D'.put t := by
  simp only [put, score, deg_add]
  linarith [h.H_add h' s t]

theorem ETight.add {d' : ∀ i, Deg (L i) ℝ}
    (h : ETight l d) (h' : ETight l d')
    (hd : ∀ᶠ i in l, (d i).EFin) (hd' : ∀ᶠ i in l, (d' i).EFin) :
    ETight l (fun i => d i + d' i) := by
  refine ((h.ui2.add h'.ui2).dilate (x := fun _ => 2)
    (Eventually.of_forall fun _ => le_rfl)).of_dom ?_
  filter_upwards [hd,hd'] with i h h'
  constructor
  · intro t
    rw [show t = 2*(t/2) by ring, SLaw.call_dilate _ (by norm_num)]
    refine le_trans ?_ (le_mul_of_one_le_left (SLaw.call_nonneg _ _) (by norm_num))
    rw [two_mul, SLaw.call_add, (h.add h').slope_call, h.slope_call, h'.slope_call]
    exact h.H_add h' _ _
  · intro t
    rw [show t = 2*(t/2) by ring, SLaw.put_dilate _ (by norm_num)]
    refine le_trans ?_ (le_mul_of_one_le_left (SLaw.put_nonneg _ _) (by norm_num))
    rw [two_mul, SLaw.put_add, (h.add h').slope_put, h.slope_put, h'.slope_put]
    exact h.put_add h' _ _

end add

private theorem tailReal_mono_fee_add {a b : SLaw} {c : ℝ}
    (hb : b.Square) (h : ∀ t, a.fee (t+c) ≤ b.fee t) (r) :
    a.tailReal (r+c) ≤ b.tailReal r := by
  rw [SLaw.tailReal_def, SLaw.tailReal_def,
    ← (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (measurableEmbedding_addRight _),
    show (fun x => x+c) ⁻¹' Ioi (r+c) = Ioi r by ext; simp]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => a.fee_nonneg _)
    (hb.int_fee r) (Eventually.of_forall h)

section charges

theorem EFin.tailReal_le {D' : Deg M ℝ} (h : D.EFin) (h' : D'.EFin)
    (reg : ∀ x, D.Reg x → D'.Reg x)
    {b : ℝ} (he : ∀ x y : M, x ≤ y →
      |(D.deg y - D.deg x) - (D'.deg y - D'.deg x)| ≤ b * (len y - len x)) (r) :
    D.slope.tailReal (r+b) ≤ D'.slope.tailReal r := by
  refine tailReal_mono_fee_add h'.slope_square (fun t => ?_) r
  rw [SLaw.fee, SLaw.fee, h.slope_call, h.slope_put, h'.slope_call, h'.slope_put]
  apply add_le_add
  · rw [h.feasible.H_le_iff]
    intro x hx
    refine le_trans ?_ (h'.score_le_H _ (reg x hx))
    have hh := (abs_le.mp (he _ x bot_le)).2
    rw [len_bot, h.deg_bot, h'.deg_bot] at hh
    unfold score
    linarith
  · rw [put, put, sub_le_iff_le_add, h.feasible.H_le_iff]
    intro x hx
    have h₁ := (abs_le.mp (he x _ le_top)).1
    have h₂ := h'.score_le_H (-t) (reg x hx)
    unfold score at h₂ ⊢
    linarith

lemma charges_lip {f : J → F M} {B : J → ℝ}
    (hf : ∀ j, InCap (-(B j)) (B j) (f j))
    (a : J → ℝ) {b : ℝ} (hb : ∑ j, |a j| * B j ≤ b) {x y : M} (h : x ≤ y) :
    |((D.charges f a).deg y - (D.charges f a).deg x) - (D.deg y - D.deg x)| ≤
      b * (len y - len x) := by
  rw [deg_charges, deg_charges, add_sub_add_comm, add_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (len_mono h)))
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, smul_eq_mul, abs_mul, mul_assoc, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have lo := pair_mono_diff (hf j).1 (indic_mono h)
  have hi := pair_mono_diff (hf j).2 (indic_mono h)
  simp only [pair_anchor_left, len_indic] at lo hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem EFin.tailReal_charges (h : D.EFin)
    {f : J → F M} {B : J → ℝ} (hf : ∀ j, InCap (-(B j)) (B j) (f j))
    {a : J → ℝ} (ha : 0 ≤ a) {b : ℝ} (hb : ∑ j, |a j| * B j ≤ b) :
    (∀ r, (D.charges f a).slope.tailReal (r+b) ≤ D.slope.tailReal r) ∧
      (∀ r, D.slope.tailReal (r+b) ≤ (D.charges f a).slope.tailReal r) := by
  have h' := (h.bound.charges_real f ha).eFin
  refine ⟨h'.tailReal_le h (fun _ => id) (fun _ _ => charges_lip hf a hb),
    h.tailReal_le h' (fun _ => id) fun x y h => ?_⟩
  rw [abs_sub_comm]
  exact charges_lip hf a hb h

end charges

variable {f : ∀ i, J → F (L i)} {a : ι → J → ℝ}

theorem tailReal_charges
    (hd : ∀ᶠ i in l, (d i).EFin)
    (hf : ∀ j, RankCone.Uniform l (fun i => f i j))
    (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hb : l.IsBoundedUnder (· ≤ ·) a) :
    ∃ b, ∀ᶠ i in l,
      (∀ r, ((d i).charges (f i) (a i)).slope.tailReal (r+b) ≤ (d i).slope.tailReal r) ∧
      (∀ r, (d i).slope.tailReal (r+b) ≤ ((d i).charges (f i) (a i)).slope.tailReal r) := by
  obtain ⟨A,hA⟩ := hb
  have he (j) : ∃ B ≥ 0, ∀ᶠ i in l, InCap (-B) B (f i j) := by
    obtain ⟨s,t,h⟩ := hf j
    exact ⟨max (-s) (max t 0), le_max_of_le_right (le_max_right _ _),
      h.mono fun _ hi => hi.mono (neg_le.mp (le_max_left _ _))
        (le_max_of_le_right (le_max_left _ _))⟩
  choose B hB h using he
  refine ⟨∑ j, A j * B j,?_⟩
  filter_upwards [hd, eventually_all.mpr h, ha, (show ∀ᶠ i in l, a i ≤ A from hA)] with i hd h ha hA
  refine hd.tailReal_charges h ha (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_of_nonneg (ha j)]
  exact mul_le_mul_of_nonneg_right (hA j) (hB j)

theorem tight_charges_iff
    (hd : ∀ᶠ i in l, (d i).EFin)
    (hf : ∀ j, RankCone.Uniform l (fun i => f i j))
    (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hb : l.IsBoundedUnder (· ≤ ·) a) :
    ETight l (fun i => (d i).charges (f i) (a i)) ↔ ETight l d := by
  obtain ⟨b,hb⟩ := tailReal_charges hd hf ha hb
  have hd' : ∀ᶠ i in l, ((d i).charges (f i) (a i)).EFin :=
    (hd.and ha).mono fun _ hi => (hi.1.bound.charges_real _ hi.2).eFin
  exact ⟨fun h => h.of_tail hd' hd b (hb.mono fun _ => And.right),
    fun h => h.of_tail hd hd' b (hb.mono fun _ => And.left)⟩

theorem ETight.charges (h : ETight l d)
    (hd : ∀ᶠ i in l, (d i).EFin)
    (hf : ∀ j, RankCone.Uniform l (fun i => f i j))
    (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hb : l.IsBoundedUnder (· ≤ ·) a) :
    ETight l (fun i => (d i).charges (f i) (a i)) :=
  (tight_charges_iff hd hf ha hb).mpr h

theorem Flow.escape_charges {D' : Deg M ℝ} (h : Flow u d D)
    (h' : Flow u (fun i => (d i).charges (f i) (a i)) D')
    (hf : ∀ j, RankCone.Uniform u (fun i => f i j))
    (ha : ∀ᶠ i in u, 0 ≤ a i)
    (hb : IsBoundedUnder (· ≤ ·) u a) :
    escape u (fun i => (d i).charges (f i) (a i)) D' = escape u d D := by
  obtain ⟨b,hb⟩ := tailReal_charges h.net.fin hf ha hb
  exact (h'.escape_mono h b (hb.mono fun _ => And.left)).antisymm
    (h.escape_mono h' b (hb.mono fun _ => And.right))

end OAI.NumberTheory.BSD.RADCOM.Deg
