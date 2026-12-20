module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw

/-!
# Compatibility, upper bounds, closure for packs
-/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}

section
omit [D.Here]

public theorem src_deg_bdd (P : Pack F L) :
    ∃ c, ∀ᶠ i in U, ∀ x, V.Reg (P.src i) x → V.deg (P.src i) x ≤ c := by
  refine ⟨(D.slope P.tgt).call 0 + 1, ?_⟩
  filter_upwards [(P.b.slope.slCall 0).eventually (gt_mem_nhds (lt_add_one _))]
    with i hi x hx
  rw [hx.bundle.slope_call] at hi
  have h := hx.bundle.good.score_le_H 0 hx
  rw [Deg.score, D_deg, zero_mul, sub_zero] at h
  exact h.trans (le_of_lt hi)

variable {xs : ι → W.G.Cut} {x : D.G.Cut}

public theorem exists_quote_of_bound
    (clear : ∀ᶠ i in U, W.Clear (P.n i) (xs i))
    (reg : ∀ᶠ i in U, V.Reg (P.src i) (F.g.cut (xs i)))
    (cut : P.g.Cut (fun i => F.g.cut (xs i)) x)
    {B : ℝ} (hb : ∀ᶠ i in U, B ≤ V.deg (P.src i) (F.g.cut (xs i))) :
    ∃ t, P.Quote xs x t := by
  obtain ⟨c, hc⟩ := P.src_deg_bdd
  have h : ∀ᶠ i in U, V.deg (P.src i) (F.g.cut (xs i)) ∈ Set.Icc B c := by
    filter_upwards [hb, hc, reg] with i hb hc hr using ⟨hb, hc _ hr⟩
  obtain ⟨t, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds
    (U.map fun i => V.deg (P.src i) (F.g.cut (xs i))) (le_principal_iff.mpr h)
  exact ⟨t, clear, reg, cut, ht⟩

public theorem Price.of_le
    (clear : ∀ᶠ i in U, W.Clear (P.n i) (xs i))
    (reg : ∀ᶠ i in U, V.Reg (P.src i) (F.g.cut (xs i)))
    (cut : P.g.Cut (fun i => F.g.cut (xs i)) x)
    {ts : ι → ℝ} {t} (lim : Tendsto ts U (𝓝 t))
    (hb : ∀ᶠ i in U, ts i ≤ V.deg (P.src i) (F.g.cut (xs i))) :
    P.Price x t := by
  obtain ⟨u, hu⟩ := exists_quote_of_bound clear reg cut (B := t - 1) (by
    filter_upwards [lim.eventually (lt_mem_nhds (sub_one_lt _)), hb]
      with i h k using le_trans (le_of_lt h) k)
  exact hu.price.mono (le_of_tendsto_of_tendsto lim hu.lim hb)

end

omit [D.Here] in
private theorem closed_price_aux (P : Pack F L) {x : D.G.Cut} {t}
    (h : ∃ᶠ p in 𝓝 (x,t), P.Price p.1 p.2) {xs} (hx : P.g.Cut xs x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ys : ι → W.G.Cut, ∀ᶠ i in U,
      W.Clear (P.n i) (ys i) ∧ V.Reg (P.src i) (F.g.cut (ys i)) ∧
      t - ε ≤ V.deg (P.src i) (F.g.cut (ys i)) ∧
      dist (F.g.cut (ys i)) (xs i) < ε := by
  have ev : ∀ᶠ p in 𝓝 (x,t), dist p.1 x < ε ∧ t - ε < p.2 :=
    ((continuous_fst.tendsto (x,t)).eventually (Metric.ball_mem_nhds _ hε)).and
      ((continuous_snd.tendsto (x,t)).eventually (lt_mem_nhds (sub_lt_self _ hε)))
  obtain ⟨p, hp, hpx, hpt⟩ := (h.and_eventually ev).exists
  obtain ⟨ys,u,hq,hu⟩ := hp.exists_quote
  refine ⟨ys, ?_⟩
  filter_upwards [hq.clear, hq.reg, hq.lim.eventually (lt_mem_nhds (hpt.trans_le hu)),
    (hq.cut.dist hx).eventually (gt_mem_nhds hpx)] with i ha hb hc hd
  exact ⟨ha,hb,le_of_lt hc,hd⟩

private theorem closed_price_pf [FreeUl U] (P : Pack F L) :
    IsClosed {p : D.G.Cut × ℝ | P.Price p.1 p.2} := by
  rw [isClosed_iff_frequently]
  rintro ⟨x,t⟩ h
  change ∃ᶠ p in 𝓝 (x,t), P.Price p.1 p.2 at h
  have hx : D.Reg P.tgt x := (isClosed_iff_frequently.mp (Coh.Metric.closed P.bundle)
    (x,t) (h.mono fun _ hp => hp.lower)).1
  obtain ⟨xs,hxs⟩ := P.b.cut_surj hx.toHost
  let ε (n : ℕ) := 1 / ((n:ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ys hys using fun n => closed_price_aux P h hxs (ε n) (by unfold ε; positivity)
  obtain ⟨d,hd,h⟩ := FreeUl.diagonal hys
  let z := fun i => ys (d i) i
  have hreg : ∀ᶠ i in U, V.Reg (P.src i) (F.g.cut (z i)) := h.mono fun _ hi => hi.2.1
  have hz := P.b.cut_self (hreg.mono fun _ hi => hi.toHost)
  have hd0 := le_of_tendsto_of_tendsto (hz.dist hxs) (hε.comp hd)
    (h.mono fun _ hi => hi.2.2.2.le)
  rw [dist_le_zero.mp hd0] at hz
  exact Price.of_le (xs := z) (h.mono fun _ hi => hi.1) hreg hz
    (by simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds (x := t) |>.sub (hε.comp hd))
    (h.mono fun _ hi => hi.2.2.1)

section
omit [D.Here]

omit [UPTheory] [Small.{1} ι] in
private theorem ae_of_fit {n b} (h : Fit F U n b) :
    ∀ᶠ i in U, W.Neutral (n i) ∧ V.η.ob (b i) = F.g.ob (W.η.ob (n i)) := by
  induction h with
  | of_ae h => exact h
  | zero =>
    exact Eventually.of_forall fun _ => ⟨W.neutral_zero, by simp [Map.ob_zero]⟩
  | one =>
    exact Eventually.of_forall fun _ => ⟨W.neutral_one, by simp [Map.ob_one]⟩
  | mul _ _ a b =>
    filter_upwards [a,b] with i ai bi
    refine ⟨ai.1.mul bi.1, ?_⟩
    simp only [Pi.mul_apply, Map.ob_mul, Map.dom_all, ai.2, bi.2]
  | plus _ _ a b =>
    filter_upwards [a,b] with i ai bi
    refine ⟨ai.1.plus bi.1, ?_⟩
    simp only [Map.ob_plusT, ai.2, bi.2]
  | line v t =>
    exact Eventually.of_forall fun _ => ⟨W.neutral_one, by simp [(v.isLine t).eta, Map.ob_one]⟩

private theorem quote_bot (P : Pack F L) : P.Quote (fun _ => ⊥) ⊥ 0 where
  clear := (ae_of_fit P.fit).mono fun _ h => h.1.clear_bot
  reg := P.b.bundle_src.mono fun _ h => F.g.cut_bot.symm ▸ h.reg_bot
  cut := by
    simp only [Map.cut_bot]
    exact .bot _
  lim := tendsto_const_nhds.congr' (by
    filter_upwards [P.b.bundle_src] with i h
    rw [F.g.cut_bot]
    exact h.deg_bot.symm)

private theorem quote_full (P : Pack F L) :
    P.Quote (fun i => (W.η.ob (P.n i)).full) P.base.full (D.d P.tgt) where
  clear := (ae_of_fit P.fit).mono fun _ h => h.1.clear_full
  reg := by
    filter_upwards [ae_of_fit P.fit, P.b.bundle_src] with i h k
    rw [F.g.cut_fullT, ← h.2]
    exact k.reg_full
  cut := by
    rw [show P.base = P.g.tgt from P.b.eta_tgt]
    apply Map.UPLink.Cut.congr (.full _)
    filter_upwards [ae_of_fit P.fit, P.b.eta_src] with i h k
    rw [F.g.cut_fullT, ← h.2, k]
  lim := P.b.d.congr' (by
    filter_upwards [ae_of_fit P.fit] with i h
    rw [F.g.cut_fullT, ← h.2]
    exact (V.deg_full _).symm)
end

section
variable [Shifted L]

private theorem line_zero_pf : line F L 0 = 1 := by
  refine ext (Ultra.BLink.ext ?_ ?_ rfl) rfl
  · exact funext fun _ => (V.place none).zero
  · exact (D.place none).zero

private theorem line_add_pf (s t) : line F L (s+t) = line F L s * line F L t := by
  refine ext (Ultra.BLink.ext ?_ ?_ (one_mul _).symm) (one_mul _).symm
  · exact funext fun _ => (V.place none).add _ _
  · exact (D.place none).add _ _
end

public theorem laws [FreeUl U] : Laws F L where
  ae P := ae_of_fit P.fit
  base_zero := D.η.ob_zero
  base_one := D.η.ob_one
  base_plus P Q := D.η.ob_plusT _ _
  base_mul P Q := D.η.ob_mul (D.η.dom_all _) (D.η.dom_all _)
  base_line t := ((D.place none).isLine t).eta
  base_shift P t := by
    change D.η.ob ((D.place none).line t * P.tgt) = _
    rw [D.η.ob_mul (D.η.dom_all _) (D.η.dom_all _), ((D.place none).isLine t).eta, one_mul]
  line_zero := line_zero_pf
  line_add := line_add_pf
  shift_zero P := by simp only [shift, line_zero_pf, one_mul]
  shift_add P s t := by simp only [shift, line_add_pf, mul_assoc]
  price_bot P := (quote_bot P).price
  price_full P := (quote_full P).price
  wit_bot P := (quote_bot P).price.wit P.bundle.deg_bot.le
  wit_full P := (quote_full P).price.wit (D.deg_full _).le
  closed_price := closed_price_pf
end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
