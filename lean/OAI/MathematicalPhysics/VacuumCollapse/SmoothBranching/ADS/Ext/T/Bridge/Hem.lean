module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Private
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TBridgeBlend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Ceramics

Transfer through the solver with representatives in raw coordinates.

* Checking nominal Hessian caps using the weighted estimate, and
  the two higher derivatives by transfer.
* Paying for the Hölder cutoff (BoxTheory) in installments: the
  early station has cheap width; as width costs increase through
  the two campaigns, we can continue to use the full fixed real
  Hölder exponent because the high frequencies have tiny amplitude.
  We price the differences to the previous level and charge to the
  energy of each new level.
* `Glaze`: for any realization of final sources satisfying Matches,
  we can already use the real solver and identify its symbol.
* Completing the rings campaign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix KArith
section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Hessian control for nominal transport -/

namespace Porcelain
open Ax

variable {x : V 4}

lemma near (hx : x ∈ sourceAnn) : belt ∈ 𝓝 x :=
  continuous_srad.continuousAt (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) hx.1)
    (lt_of_le_of_lt hx.2 (by norm_num)))

lemma bounded (hx : x ∈ sourceAnn) :
    ∃ t, shiftT t x ∈ sourceAnn ∧ ‖shiftT t x‖ ≤ 5 := by
  refine ⟨-x 0, hx, ?_⟩
  simp [shiftT, norm_tx]
  exact (norm_le_rad _).trans (hx.2.trans (by norm_num))

lemma translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V 4 → E} (st : ∀ x ∈ belt, StationaryAt g x)
    (hx : x ∈ sourceAnn) (t : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k g x = iteratedFDeriv ℝ k g (shiftT t x) := by
  rw [shiftT_eq_add_smul, ← iteratedFDeriv_comp_add_right]
  have eq : g =ᶠ[𝓝 x] fun y => g (y + t • dt) := by
    filter_upwards [near hx] with y hy
    rw [← shiftT_eq_add_smul, st y hy t]
  exact (eq.iteratedFDeriv ℝ k).self_of_nhds

lemma slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → V 4 → E} {z : ℝ × V 4}
    (h : ContDiffAt ℝ ∞ (Function.uncurry g) z) :
    ContDiffAt ℝ ∞ (fun u : ℝ × V 4 => fderiv ℝ (g u.1) u.2) z :=
  ContDiffAt.fderiv (f := fun u => g u.1)
    (h.comp (f := fun u : (ℝ × V 4) × V 4 => (u.1.1, u.2)) (z, z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)

lemma bl [Kerr.BLTheory] :
    ∃ C, ∀ a, |a| ≤ 0.5 → ∀ x ∈ sourceAnn,
      ‖iteratedFDeriv ℝ 2 (Kerr.bl a) x‖ ≤ C := by
  have c : IsCompact (Set.Icc (-0.5 : ℝ) 0.5 ×ˢ (Metric.closedBall 0 5 ∩ sourceAnn)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
      (isClosed_Icc.preimage continuous_srad))
  obtain ⟨C, b⟩ := c.exists_bound_of_continuousOn
    (f := fun u => fderiv ℝ (fderiv ℝ (Kerr.bl u.1)) u.2) <| by
      rintro ⟨a, y⟩ ⟨ha, -, hy⟩
      have h := Kerr.contDiffAt_bl ((abs_le.mpr ha).trans_lt (by norm_num))
        (lt_of_lt_of_le ((Kerr.rplus_le a).trans_lt (by norm_num)) hy.1)
      exact (slice (g := fun a => fderiv ℝ (Kerr.bl a)) (slice (h.of_le le_top))).continuousAt.continuousWithinAt
  refine ⟨C, fun a ha x hx => ?_⟩
  obtain ⟨t, h, f⟩ := bounded hx
  rw [translate (fun y _ => (Kerr.toric_bl a y).time) hx t,
    ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  exact b (a, shiftT t x) ⟨abs_le.mp ha, by simpa using f, h⟩

abbrev Small (h a Λ : ℝ) (S : FieldM) (H : FieldV) :=
  Allowed 0.01 (h ^ (0.38 : ℝ)) h a Λ S H

variable [Respond] {h a Λ : ℝ} {S : FieldM} {H : FieldV}

lemma safe (ok : RawOK h) (s : Small h a Λ S H) : Safe h a Λ S H :=
  s.mono (Real.rpow_le_rpow_of_exponent_ge ok.pos ok.lt_one.le (by norm_num))

lemma bound (ok : RawOK h) (s : Small h a Λ S H) (hx : x ∈ sourceAnn)
    {q : ℝ} (l : h ^ q ≤ Real.sqrt (radius h x)) :
    ‖iteratedFDeriv ℝ 2 (cr h a Λ S H) x‖ ≤
      16 * h ^ (0.379-q) + ‖iteratedFDeriv ℝ 2 (Kerr.bl a) x‖ := by
  let z := cr h a 0 0 0
  have r := safe ok s
  have z0 : Safe h a 0 0 0 :=
    { (Allowed.zero.mono r.nonneg) with spin := r.spin }
  have y := ok.lip r z0 (d := h ^ (0.38 : ℝ)) (by simpa using s.cosmo)
    (by simpa using s.boundS) (by simpa using s.boundH)
  rw [← Real.rpow_add ok.pos, show (-0.001+0.38 : ℝ) = 0.379 by norm_num] at y
  have xb := mem_of_mem_nhds (near hx)
  have eq : z =ᶠ[𝓝 x] Kerr.bl a := Filter.mem_of_superset (near hx) (fun _ h => ok.zero a r.spin h)
  rw [← (eq.iteratedFDeriv ℝ 2).self_of_nhds]
  have d0 := (Cal.niceM_real.mp ((ok.sol z0).metric x xb).nice).contDiffAt
  have d := (Cal.niceM_real.mp ((ok.sol r).metric x xb).nice).contDiffAt
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
  rw [← iteratedFDeriv_sub_apply (d.of_le (by decide)) (d0.of_le (by decide))]
  have c : ((Fintype.card (Fin 4) : ℝ)^2) = 16 := by norm_num
  rw [← c]
  apply norm_iteratedFDeriv_le_of_pds ((d.sub d0).of_le (by decide))
  rintro (_|⟨i, _ | ⟨j, _ | _⟩⟩) hlen
  · cases hlen
  · cases hlen
  · rw [Real.rpow_sub ok.pos]
    refine (le_div_iff₀' (Real.rpow_pos_of_pos ok.pos q)).mpr ?_
    exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (((y.der j).der i).bound _ xb)
  · simp at hlen

open _root_.Filter in
lemma cap [Kerr.BLTheory] :
    ∀ᶠ h in 𝓝[>] 0, RawOK h →
      ∀ a Λ S H θ, Small h a Λ S H →
      (∀ x ∈ sourceAnn, ∀ k ∈ Set.Icc 3 4,
        ‖iteratedFDeriv ℝ k (cr h a Λ S H) x‖ ≤ θ⁻¹) →
      NomCap h a θ (cr h a Λ S H) := by
  have t : Tendsto (fun h => |Real.log h| ^ (0.1 : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.1)).comp <|
      tendsto_atTop_mono (f := fun h => -Real.log h) (fun h => neg_le_abs _) <|
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have u : ∀ᶠ h in 𝓝[>] (0:ℝ), h ^ (0.2:ℝ) ≤ 0.5 :=
    (continuousAt_id.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 0.2))).continuousWithinAt.eventually
      (ge_mem_nhds (by norm_num))
  obtain ⟨C, hb⟩ := bl
  filter_upwards [t.eventually (eventually_ge_atTop (16 + C)), u,
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-0.029 : ℝ)<0)).eventually
      (eventually_ge_atTop (16 + |C|))] with h ho hh hg ok a Λ S H θ s high
  have ha := s.spin.trans ((Real.rpow_le_rpow_of_exponent_ge ok.pos ok.lt_one.le
    (by norm_num)).trans hh)
  refine ⟨⟨_, _, _, safe ok s, rfl⟩, ?_, ?_, high⟩
  · intro y hy
    have l : h ^ (0.45 : ℝ) ≤ Real.sqrt (radius h y) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq, ← Real.rpow_add ok.pos, show (0.45+0.45:ℝ)=0.9 by norm_num]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
    have w : 1 ≤ h ^ (0.379-0.45 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      ok.pos ok.lt_one.le (by norm_num)
    refine (bound ok s hy l).trans ?_
    rw [show (-0.1:ℝ) = -0.029+(0.379-0.45) by norm_num, Real.rpow_add ok.pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (zero_le_one.trans w))
    rw [add_mul]
    exact add_le_add le_rfl ((hb a ha y hy).trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg C) w)))
  · intro y hy ho'
    have l : h ^ (0.35 : ℝ) ≤ Real.sqrt (radius h y) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ ho')
      rw [sq, ← Real.rpow_add ok.pos, show (0.35+0.35:ℝ)=1/2+0.2 by norm_num,
        Real.rpow_add ok.pos, ← Real.sqrt_eq_rpow, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hh.trans (by norm_num)) (Real.sqrt_nonneg _)
    refine (bound ok s hy l).trans ((add_le_add ?_ (hb a ha y hy)).trans ho)
    exact mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one ok.pos.le ok.lt_one.le (by norm_num))

end Porcelain

variable [Request] [Design] [Block]

lemma step_d [UIdx] (p : ℝ) : stepR p = d ^ p := by rw [stepR_eq, Block.zoom_eps]

/-- Real Hölder affordability (for *any* choice of representatives). -/
def Float (p : ℝ) (S : KFieldM) (H : KFieldV) : Prop :=
  ∀ {Sr : Hy FieldM} {Hr : Hy FieldV}, MatchesM S Sr → MatchesV H Hr →
    ∀ {q}, q < p → Ev (Allowed 0.01 (d ^ q) h 0 0 Sr Hr)

/-- A pot through the stationary solver. -/
structure China (w : ℝ) (S : KFieldM) (H : KFieldV) : Prop where
  floor : hVal ≤ w
  forces : KSourceM w S
  gauge : KSourceV w H
  price_s : Price (-w) S
  price_h : Price (-w) H
  float : Float (0.39 * hVal) S H

variable {w w' p : ℝ} {S S' : KFieldM} {H H' : KFieldV}
variable {Sr : Hy FieldM} {Hr : Hy FieldV}

theorem floated [BoxTheory] (f : hVal ≤ w) (m : KSourceM w S)
    (n : KSourceV w H) (y : KY hZ (p + 0.01*w) S)
    (z : KY1 hZ (p + 0.01*w) H) : Float p S H := by
  intro _ _ ms mh q b
  have p0 : 0 < hZ := mon_pos _
  have p1 : hZ ≤ 1 := by
    rw [← mon_zero]
    exact (le_abs_self _).trans ((Price.mon _).high hVal_pos).abs_lt_mon.le
  have p2 := (ExactPrice.mon _).low.mono f
  obtain ⟨C, hc, hy⟩ := (ms.buy (α := 0.01) m.hol hZ_reads p0 p1 p2
    (by norm_num) (by norm_num)).y y
  obtain ⟨D, hd, hz⟩ := (mh.buy (α := 0.01) n.hol hZ_reads p0 p1 p2
    (by norm_num) (by norm_num)).y1 z
  rw [add_sub_cancel_right] at hc hd
  filter_upwards [ms.source, mh.source, hy, hz, thin_lt hc b, thin_lt hd b]
    with _ s h y z l k
  rw [← step_d]
  have a := (abs_zero (α := ℝ)).le.trans (stepR_pos q).le
  exact ⟨s, h, a, a, y.mono ((le_abs_self _).trans l.le), z.mono ((le_abs_self _).trans k.le)⟩

namespace China

theorem widen (c : China w S H) (l : w ≤ w') : China w' S H :=
  ⟨c.floor.trans l, Deck.widen_m c.forces l, Deck.widen_v c.gauge l,
    c.price_s.mono (neg_le_neg l), c.price_h.mono (neg_le_neg l), c.float⟩

theorem advance [BoxTheory] [ArcTheory] [AxK.Theory] (c : China w S H)
    (s : KSourceM w S') (v : KSourceV w H')
    (m : Price (3*w) (S' - S)) (n : Price (3*w) (H' - H)) :
    China w S' H' where
  floor := c.floor
  forces := s
  gauge := v
  price_s := by
    simpa using (m.mono (by karith [hVal_pos, c.floor])).add c.price_s
  price_h := by
    simpa using (n.mono (by karith [hVal_pos, c.floor])).add c.price_h
  float := by
    have g := v.sub c.gauge
    have gap : Float (0.39*hVal) (S'-S) (H'-H) :=
      floated c.floor (s.sub c.forces) g
        ((price_y m).mono (by karith [hVal_pos, c.floor]))
        (((price_y n).toKY1 (beam c.floor).size (fun _ _ => g.hol _)).mono
          (by karith [hVal_pos, c.floor]))
    intro _ _ ms mh q l
    obtain ⟨_, x⟩ := BoxTheory.makeM c.forces
    obtain ⟨_, y⟩ := BoxTheory.makeV c.gauge
    obtain ⟨u, a, b⟩ := exists_between l
    have h := Price.mon u
    have k := ((mon_reads u).add (mon_reads u)).ev_lt (mon_reads q)
      ((le_abs_self _).trans_lt (((h.add h).high a).abs_lt_mon))
    filter_upwards [gap (ms.sub x) (mh.sub y) b, c.float x y b, k] with i ha hb k
    simpa using (ha.add hb).mono k.le

end China

open _root_.Filter in
lemma ev_h {P : ℝ → Prop} (a : ∀ᶠ x in 𝓝[>] 0, P x) : Ev (P h) := by
  obtain ⟨b, hb, hx⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp a
  have i : hZ < K.real b :=
    (le_abs_self _).trans_lt (((Price.mon _).high hVal_pos).abs_lt
      (ExactPrice.real hb.ne').low |>.trans_eq (abs_of_nonneg
        ((Reads.real b).nonneg (.of_forall hb.le))))
  exact (hZ_reads.ev_lt (.real b) i).mono (fun e => hx ⟨h_pos, e⟩)

variable {Λ : K} {Λr : Hy ℝ}

/-- Realization hypotheses. -/
structure Glaze (w : ℝ) (Λ : K) (S : KFieldM) (H : KFieldV)
    (Λr : Hy ℝ) (Sr : Hy FieldM) (Hr : Hy FieldV) : Prop extends China w S H where
  matches_s : MatchesM S Sr
  matches_h : MatchesV H Hr
  reads : Reads Λ Λr
  tiny : Price (0.9 * hVal) Λ

namespace Glaze

lemma small (g : Glaze w Λ S H Λr Sr Hr) :
    Ev (Porcelain.Small h holeSpin Λr Sr Hr) := by
  have b : hVal*0.38 < 0.39*hVal := by karith [hVal_pos]
  have c : hVal*0.38 < 0.9*hVal := by karith [hVal_pos]
  filter_upwards [g.float g.matches_s g.matches_h b,
    thin_lt (g.reads.price_iff.mp g.tiny) c, thin_lt (Atlas.spin_reads.price_iff.mp spin_price) c]
    with _ a i j
  rw [step_d] at i j
  unfold Porcelain.Small h
  rw [← Real.rpow_mul d_pos.le]
  exact { a with spin := j.le, cosmo := i.le }

lemma rate_s [TransferTheory] (g : Glaze w Λ S H Λr Sr Hr) :
    RateZ Sr (Set.univ : Set (KV 4)) (-w) w := by
  intro x _
  exact ((g.matches_s.models.mono (Set.subset_univ _)).rate_of_hol
    (g.matches_s.tame.mono (Set.subset_univ _)) (g.forces.hol x)
    (fun _ _ => g.price_s _)) mem_disc_self

lemma rate_h [TransferTheory] (g : Glaze w Λ S H Λr Sr Hr) :
    RateZ Hr (Set.univ : Set (KV 4)) (-w) w := by
  intro x _
  exact ((g.matches_h.models.mono (Set.subset_univ _)).rate_of_hol
    (g.matches_h.tame.mono (Set.subset_univ _)) (g.gauge.hol x)
    (fun _ _ => g.price_h _)) mem_disc_self

variable [Respond] [KRespond] [Threshold] [SealTheory]

lemma bench (g : Glaze w Λ S H Λr Sr Hr) :
    OnBench hZ h holeSpin Λr Sr Hr := by
  have f := ev_h SealTheory.eventually_fine
  exact ⟨hZ_reads, mon_pos _, (f.and g.small).mono
    (fun a => Porcelain.safe (SealTheory.rawOK a.1) a.2), f⟩

lemma models (g : Glaze w Λ S H Λr Sr Hr) :
    ModelsOn (kcr hZ Atlas.spin Λ S H) (cr h holeSpin Λr Sr Hr) kBelt :=
  SealTheory.models g.bench Atlas.spin_reads g.reads g.matches_s.models g.matches_s.tame
    g.matches_h.models g.matches_h.tame

lemma rate [TransferTheory] (g : Glaze w Λ S H Λr Sr Hr) :
    RateZ (cr h holeSpin Λr Sr Hr) kBelt 0 w := by
  intro x hx
  have f := g.floor
  exact SealTheory.rate g.bench hx (hVal_pos.le.trans f)
    (.inl ((ExactPrice.mon _).low.mono (by karith [f, hVal_pos])))
    ((g.rate_s.mono (Set.subset_univ _)).weaken (by karith [f, hVal_pos]) le_rfl)
    (g.rate_h.mono (Set.subset_univ _)) mem_disc_self

lemma sol (g : Glaze w Λ S H Λr Sr Hr) :
    Ev (RawSol holeSpin Λr Sr Hr (cr h holeSpin Λr Sr Hr)) :=
  (g.bench.fine.and g.bench.safe).mono (fun a => (SealTheory.rawOK a.1).sol a.2)

theorem nominal [TransferTheory] [AxK.Theory] [Kerr.BLTheory] {e : ℝ}
    (g : Glaze w Λ S H Λr Sr Hr) (r : 4*w < e) :
    Ev (NomCap h holeSpin (d ^ e) (cr h holeSpin Λr Sr Hr)) := by
  have b (k : ℕ) (hk : (k : ℝ) ≤ 4) :
      Ev (∀ x ∈ sourceAnn, ‖x‖ ≤ 5 →
        ‖iteratedFDeriv ℝ k (cr h holeSpin Λr Sr Hr) x‖ ≤ (d ^ e)⁻¹) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun bd => ?_
    have m : Moderate ‖x‖ := (Moderate.const 5).of_bound (.of_le (.of_forall (norm_nonneg _)) bd)
    obtain ⟨z, rz⟩ : ∃ z : KV 4, Reads z x := m.exists_norm_value
    have zb := kBelt_sourceAnn rz hx
    refine (thin_lt (g.rate zb rz k).2 (q := -e) ?_).mono ?_
    · have l := mul_le_mul_of_nonneg_right hk (hVal_pos.le.trans g.floor)
      karith [l, r]
    · intro _ a
      rw [← step_d, ← stepR_neg]
      exact (le_abs_self _).trans a.le
  filter_upwards [ev_h Porcelain.cap, g.bench.fine, g.small, g.sol,
    b 3 (by norm_num), b 4 (by norm_num)] with _ c f s a t v
  refine c (SealTheory.rawOK f) _ _ _ _ _ s (fun x hx k hk => ?_)
  obtain ⟨u, h, l⟩ := Porcelain.bounded hx
  rw [Porcelain.translate (fun y hy => (a.toric _ hy).time) hx u]
  rcases hk with ⟨hk₁, hk₂⟩
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · exact t _ h l
  · exact v _ h l

end Glaze

/-! ## Completion of the rings campaign -/

theorem stocked [Forecast] [Respond] [KRespond] [Threshold] [SealTheory]
    [AxK.Theory] [BoxTheory] [TransferTheory] [Kerr.BLTheory]
    {ι : Type} (k : Deck ι)
    (c : China k.b.fee (k.total k.start) (k.gauge k.start)) :
    k.Stocked := by
  obtain ⟨_, a⟩ := BoxTheory.makeM c.forces
  obtain ⟨_, b⟩ := BoxTheory.makeV c.gauge
  have g : Glaze _ _ _ _ _ _ _ := ⟨c, a, b, Reads.zero, .zero⟩
  intro r l
  have e : 4*k.b.fee < 10^20*r := by price [l.1, hVal_pos, c.floor]
  exact ⟨_, g.nominal e, g.models, g.rate.weaken le_rfl (by karith [e, hVal_pos, c.floor])⟩

variable [KRespond]

lemma seed_china [BoxTheory] {D : Hy (Set (V 4))}
    (g : Gem D (3*hVal) S 0) :
    China (3*hVal) S 0 :=
  have e : hVal ≤ 3*hVal := by price []
  ⟨e, g.light.sourceS, .zero, g.size_s.mono (by price []), .zero,
    floated e g.light.sourceS .zero (g.ky.mono (by price [])) .zero⟩

variable [Forecast] [Ridge] [Loop] [DiskBase] [BareDisk]

lemma second_china [Gold] [Tuned] [Hidden] [BoxTheory] [ArcTheory] [AxK.Theory]
    [Forecast.Ready] :
    China (s 473) Hidden.Sd1 Hidden.H := by
  have b : 3*(s 473 : ℝ) ≤ diskBill := by
    rw [diskBill, budget_charge]
    bridge_budget []
  refine ((seed_china Hidden.gem0).widen (by price [])).advance
    Hidden.gem1.light.sourceS Hidden.gem1.light.sourceH (Hidden.jump_s.mono b) ?_
  rw [sub_zero]
  exact Hidden.jump_h.mono b

namespace Rings

variable [Gold] [Tuned] [Radii.Spec] [RawFamily] [Bell] [Forecast.Ready]
  [Yard] [RawVac.Theory] [AxK.Theory] [Cal.ZoomTheory] [Round.Lock] [Ridge.Valid]
  [ArcTheory] [BoxTheory]

omit [ArcTheory] in
lemma china_start : China deck.b.fee (deck.total deck.start) (deck.gauge deck.start) := by
  rw [gauge]
  exact (seed_china gem0).widen (by rw [fee]; price [])

lemma china {X} (x : deck.Valid w X) :
    China w (deck.total X) (deck.gauge X) := by
  refine (china_start.widen x.width.1).advance
    (qualified.total_src x) (qualified.gauge_src x) ((jump x).mono ?_) ?_
  · have h : diskBill = 1.722*deck.E := budget_charge ..
    karith [h, deck.b.E_pos, qualified.width_tiny x.width]
  · rw [gauge, gauge]
    change Price _ (_ - 0)
    rw [sub_zero]
    exact x.gauge_price.mono (by karith [deck.b.E_pos, qualified.width_tiny x.width])

variable [Respond] [Threshold] [SealTheory] [TransferTheory]
  [GenericAPI.SizeTheory] [IntegrationTheory] [Canals.Theory] [Kerr.BLTheory]
  [Oracle] [Deck.Engine]

/-- Success of the private campaign. -/
@[instance_reducible] def pack : Ledger :=
  have s := stocked deck china_start
  have h := Deck.Engine.run qualified (qualified.routes navigable s)
  ⟨_, _, h.choose_spec.choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Rings.pack

end Rings

end

/-!
## Hard realizations

A specific raw representative of the private hot oscillation
`spark` in computational coordinates. Stationary quantities
can be realized from real elliptic solutions, so only the hard
term needs this noncanonical choice. We preserve:

* time periodicity
* discrete axial symmetry
* tensor symmetry
* all-orders matching at zoom.

These include symmetries we are going to need over and over through
the iteration, so the real realization (not just the symbol)
will have to carry them.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Symmetry latch. -/
structure Rotor (m : ℝ) (g : FieldM) : Prop where
  time (x) : g (Ax.shiftT (2*Real.pi) x) = g x
  turn (k : ℤ) (x) :
    let z := 2*Real.pi*k/m
    g (Ax.rot z x) = Ax.rotM z * g x * (Ax.rotM z)ᵀ
  symm (x) : (g x).IsSymm

namespace Shutter
open ADS.Extensions
open Ax

/-- Rotation pull. -/
def roll (z : ℝ) (g : FieldM) : FieldM :=
  fun x => (rotM z)ᵀ * g (rot z x) * rotM z

def polish (g : FieldM) : FieldM :=
  fun x => (2:ℝ)⁻¹ • (g x + (g x)ᵀ)

def close (n : ℕ) (g : FieldM) : FieldM :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, roll (i * (2*Real.pi/n)) (polish g)

lemma zero (g : FieldM) : roll 0 g = g := by
  funext x; simp [roll]

lemma fuse (a b : ℝ) (g : FieldM) : roll a (roll b g) = roll (b+a) g := by
  funext x
  simp only [roll, rotM_add, rot_add, Matrix.transpose_mul, mul_assoc]

lemma unwind (g : FieldM) : roll (2*Real.pi) g = g := by
  have v : rotM (2*Real.pi) = rotM 0 := by simp only [rotM, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  funext x
  rw [roll, ← rotM_mulVec, v, rotM_zero, Matrix.one_mulVec, Matrix.transpose_one, one_mul, mul_one]

section
variable {n : ℕ} {g : FieldM}

lemma turn_once (p : 0 < n) :
    roll (2*Real.pi/n) (close n g) = close n g := by
  let z := 2*Real.pi/n
  let f := fun i : ℕ => roll (i*z) (polish g)
  have a (i) : roll z (f i) = f (i+1) := by
    unfold f
    rw [fuse, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have e := Finset.sum_range_sub f n
  have c : n*z = 2*Real.pi := mul_div_cancel₀ _ (by positivity)
  have b : f n = f 0 := by unfold f; rw [c, unwind, Nat.cast_zero, zero_mul, zero]
  rw [Finset.sum_sub_distrib, b, sub_self, sub_eq_zero] at e
  calc roll z (close n g)
    _ = (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, roll z (f i) := by
      funext x
      rw [roll, close, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, Finset.sum_apply,
        Finset.mul_sum, Finset.sum_mul, Pi.smul_apply, Finset.sum_apply]
      rfl
    _ = close n g := by simp only [a, e]; rfl

lemma rotor (p : 0 < n) (hg : ∀ x, g (shiftT (2*Real.pi) x) = g x) :
    Rotor n (close n g) where
  time x := by
    simp only [close, Pi.smul_apply, Finset.sum_apply, roll, polish, rot_shiftT, hg]
  turn k x := by
    have per : Function.Periodic (fun z => roll z (close n g)) (2*Real.pi/n) :=
      fun y => by beta_reduce; rw [add_comm, ← fuse, turn_once p]
    intro z
    have h : roll z (close n g) = close n g := by
      rw [show z = k * (2*Real.pi/n) by unfold z; rw [mul_comm (2*Real.pi), mul_div_assoc]]
      simpa only [zero_add, zero] using per.int_mul k 0
    have q := congrFun h x
    have b : rotM z * (rotM z)ᵀ = 1 := by rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
    rw [← q, roll, ← mul_assoc, ← mul_assoc, b, one_mul, mul_assoc, b, mul_one]
  symm x := by
    rw [Matrix.IsSymm, close, Pi.smul_apply, Finset.sum_apply, Matrix.transpose_smul, Matrix.transpose_sum]
    have h (y) : (polish g y)ᵀ = polish g y := by
      simp only [polish, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    simp only [roll, Matrix.transpose_mul, Matrix.transpose_transpose, h, mul_assoc]

lemma blade_cd (hg : ContDiff ℝ ∞ g) (z : ℝ) :
    ContDiff ℝ ∞ (roll z (polish g)) :=
  (contDiff_const.matrix_mul (((hg.add hg.matrix_transpose).const_smul _).comp
    (contDiff_rot_const z))).matrix_mul contDiff_const

abbrev blade (n : ℕ) (g : FieldM) (i : ℕ) :=
  roll (i * (2*Real.pi/n)) (polish g)

lemma close_sum :
    close n g = (n:ℝ)⁻¹ • (fun x => ∑ i ∈ Finset.range n, blade n g i x) := by
  funext x; rw [close, Pi.smul_apply, Finset.sum_apply]; rfl

lemma cd (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (close n g) := by
  rw [close_sum]
  exact (ContDiff.sum (f := blade n g) (s := Finset.range n) fun _ _ => blade_cd hg _).const_smul ((n:ℝ)⁻¹)

lemma avg_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : 0 < n) (f : ℕ → E) :
    ∃ i < n, ‖(n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, f j‖ ≤ ‖f i‖ := by
  obtain ⟨i, m, b⟩ := (Finset.range n).exists_max_image (fun i => ‖f i‖) ⟨0, Finset.mem_range.mpr p⟩
  refine ⟨i, Finset.mem_range.mp m, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum b).trans ?_)
  simp

lemma close_value (p : 0 < n) (x) (y : Mat 4 4) :
    ∃ i < n, ‖close n g x - y‖ ≤ ‖blade n g i x - y‖ := by
  have h := avg_bound p (fun i => blade n g i x - y)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)] at h
  rw [close_sum]
  exact h

lemma close_iter (p : 0 < n) (hg : ContDiff ℝ ∞ g) (x) (k) :
    ∃ i < n, ‖iteratedFDeriv ℝ k (close n g) x‖ ≤ ‖iteratedFDeriv ℝ k (blade n g i) x‖ := by
  have h : ∀ i ∈ Finset.range n, ContDiff ℝ (k:ℕ∞ω) (blade n g i) :=
    fun _ _ => (blade_cd hg _).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [close_sum, iteratedFDeriv_const_smul_apply (ContDiff.sum h).contDiffAt,
    iteratedFDeriv_sum h, Finset.sum_apply]
  exact avg_bound p _

end

/-! ### Effect at zoom -/

variable [Zoom] [AxK.Theory] {s : KFieldM} {g : Hy FieldM}

omit [AxK.Theory] in
lemma polished (d : ∀ x, DrawsAt s g x) (hs : ∀ x, (s x).IsSymm) (x) :
    DrawsAt s (polish g) x := by
  have eq : (fun x => (2:K)⁻¹ • (s x + (s x)ᵀ)) = s := by
    funext x
    rw [hs x, ← two_smul K, inv_smul_smul₀ (by norm_num)]
  rw [← eq]
  have t : Reads ((2:K)⁻¹) ((2:ℝ)⁻¹) := (.inv (.ofNat 2) (by norm_num))
  exact (DrawsAt.const t).smul ((d x).add (d x).transpose)

variable {m : K}

lemma rolled (d : ∀ x, DrawsAt s g x) (run : Ward.Runs m s)
    {z : K} {zr : Hy ℝ} (r : Reads z zr) (i : IntK (m*z/(2*K.pi))) (x) :
    DrawsAt s (roll zr g) x := by
  let A := AxK.rotM z
  have a : Aᵀ * A = 1 := by
    rw [show A = AxK.rotM z from rfl, AxK.transpose_rotM,
      ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero]
  have eq : (fun y => Aᵀ * s (AxK.rot z y) * A) = s := by
    funext y
    rw [run.axial i]
    change Aᵀ * (A * _ * Aᵀ) * A = _
    rw [← mul_assoc, ← mul_assoc, a, one_mul, mul_assoc, a, mul_one]
  have b : DrawsAt (fun _ => A) (fun _ => rotM zr) x :=
    .const (AxK.model_rotM (Set.mem_univ _) r)
  have c : DrawsAt (AxK.rot z) (rot zr) x := by
    simpa only [show A = AxK.rotM z from rfl, AxK.rotM_mulVec, rotM_mulVec] using b.mulVec .id
  rw [← eq]
  exact (b.transpose.matrix_mul ((d _).comp c)).matrix_mul b

theorem shut (n : Hy ℕ) (r : Reads m (fun [_] => (n:ℝ))) (p : 0 < m)
    (run : Ward.Runs m s) (hs : ∀ x, (s x).IsSymm)
    (d : ∀ x, DrawsAt s g x) (hg : Ev (ContDiff ℝ ∞ g))
    (time : Ev (∀ x, g (shiftT (2*Real.pi) x) = g x)) :
    (∀ x, DrawsAt s (close n g) x) ∧
    Ev (ContDiff ℝ ∞ (close n g) ∧ Rotor n (close n g)) := by
  have pos : Ev (0 < n) := (r.ev_pos p).mono (fun h => by exact_mod_cast h)
  have smooth := hg.mono (fun h => cd (n := n) h)
  have b (i : Hy ℕ) (hi : Ev (i < n)) (x) : DrawsAt s (blade n g i) x := by
    have h : Moderate (fun [_] => (i:ℝ)) := r.moderate.of_bound
      (.of_le (.of_forall (Nat.cast_nonneg _)) (hi.mono (fun h => Nat.cast_le.mpr h.le)))
    obtain ⟨k, c⟩ := h.exists_value
    have t := ((Reads.ofNat (A := K) 2).mul Reads.pi_const)
    apply rolled (polished d hs) run (c.mul (t.div r p.ne'))
    rw [show m*(k*(2*K.pi/m))/(2*K.pi) = k by rw [mul_left_comm, mul_div_cancel₀ _ p.ne', mul_div_cancel_right₀ _
      (mul_ne_zero (by norm_num) K.pi_pos.ne')]]
    exact ⟨(fun [_] => i), c.congr (.of_forall (by intro; rw [Int.cast_natCast]))⟩
  refine ⟨fun _ => ⟨Set.univ, .univ, ?_, ?_⟩,
    smooth.and ((pos.and time).mono (fun h => rotor h.1 h.2))⟩
  · intro x _ xr hx
    obtain ⟨i, k⟩ := ev_exists.mp (pos.mono (fun h => close_value (g := g) h xr (rep (s x))))
    exact reads_iff_flat_norm.mpr ((reads_iff_flat_norm.mp
      ((b i (k.mono (fun h => h.1)) x).reads hx)).of_bound
        (.of_le (.of_forall (norm_nonneg _)) (k.mono (fun h => h.2))))
  · intro x _ xr hx l
    obtain ⟨i, k⟩ := ev_exists.mp ((pos.and hg).mono (fun h => close_iter h.1 h.2 xr l))
    obtain ⟨U, c, _, t⟩ := b i (k.mono (fun h => h.1)) x
    exact ⟨smooth.mono (fun h => h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      (t (c.choose_spec mem_disc_self) hx l).2.of_bound (.of_le (.of_forall (norm_nonneg _)) (k.mono (fun h => h.2)))⟩

theorem exposure [FilterTheory] [KBridgeTheory] {w : ℝ}
    (n : Hy ℕ) (r : Reads m (fun [_] => (n:ℝ))) (p : 0 < m)
    (run : Ward.Runs m s) (hs : ∀ x, (s x).IsSymm) (u : UniformZ w s) :
    ∃ g : Hy FieldM, (∀ x, DrawsAt s g x) ∧ Ev (ContDiff ℝ ∞ g ∧ Rotor n g) := by
  obtain ⟨g, model, tame, cd⟩ := LiftsOn.exists_smooth u.lifts
    (fun x _ => ⟨Set.subset_univ _, u.hol x⟩)
  have all : ClosedPeriodDisk (n := 3) Set.univ := by intro; intros; exact Set.mem_univ _
  refine ⟨_, shut n r p run hs (g := periodizeDisk g)
    (fun _ => ⟨_, .univ, model.periodizeDisk all ?_, tame.periodizeDisk all⟩)
    (.of_forall (cd.1.periodizeDisk)) (.of_forall ?_)⟩
  · intro t x _ j h
    have b : IntK (2*K.pi*j/(2*K.pi)) :=
      (mul_div_cancel_left₀ j (mul_ne_zero (by norm_num : (2:K) ≠ 0) K.pi_pos.ne')).symm ▸ h
    simpa [AxK.shiftT] using run.time b (ktx t x)
  · intro _ x
    rw [Ax.shiftT, periodizeDisk_period]
    simp

end Shutter

namespace Rotor

lemma wrap {m g} (h : Rotor m g) (i : ℤ) (x) :
    g (Ax.shiftT (i*(2*Real.pi)) x) = g x := by
  have p : Function.Periodic (fun t => g (Ax.shiftT t x)) (2*Real.pi) :=
    fun t => by beta_reduce; rw [add_comm, Ax.shiftT_add, h.time]
  simpa using p.int_mul i 0

theorem runs [Zoom] [AxK.Theory] {m : K} {mr : Hy ℝ} {s : KFieldM} {g : Hy FieldM}
    (h : Ev (Rotor mr g)) (r : Reads m mr) (n : m ≠ 0) (model : ModelsOn s g Set.univ) :
    Ward.Runs m s := by
  have circle := ((Reads.ofNat (A := K) 2).mul Reads.pi_const)
  have a : (2*K.pi) ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  apply Ward.Runs.mk
  · rintro t ⟨i, k⟩ x
    have b := k.mul circle
    rw [div_mul_cancel₀ _ a] at b
    have c := AxK.model_shiftT (Set.mem_univ (t, x)) (b.pair (.rep x))
    exact (model (Set.mem_univ _) (.rep x)).uniq
      ((model (Set.mem_univ _) c).congr (h.mono (fun h => h.wrap i _))) |>.symm
  · rintro z ⟨i, k⟩ x
    have b := (circle.mul k).div r n
    rw [mul_div_cancel₀ _ a, mul_div_cancel_left₀ _ n] at b
    have c := AxK.model_rot (Set.mem_univ (z, x)) (b.pair (.rep x))
    have u := AxK.model_rotM (Set.mem_univ z) b
    symm
    exact ((u.mul (model (Set.mem_univ x) (.rep x))).mul
      (show Reads (AxK.rotM z)ᵀ (fun [_] => (Ax.rotM (2*Real.pi*i/mr))ᵀ) from fun i j => u j i)).uniq
      ((model (Set.mem_univ _) c).congr (h.mono (fun h => h.turn i _)))

lemma add {m g f} (a : Rotor m g) (b : Rotor m f) : Rotor m (g + f) where
  symm x := (a.symm x).add (b.symm x)
  time x := by rw [Pi.add_apply, a.time, b.time]; rfl
  turn k x := by dsimp; rw [a.turn, b.turn, mul_add, add_mul]

lemma stationary {g} (a : SymM g) (m) : Rotor m g :=
  ⟨fun x => (a.toric x).time _, fun _ x => (a.toric x).axial _, a.symm⟩

end Rotor

end

/-!
## The venue curtain

Blending a computational venue metric to inertial data, with the
corresponding blended Kerr reference. The blending happens at
distance of order one: this gives good regularity even in the last
stages. See `Outlook`.
-/

open ZoomCalc Ell J.Anchor Glide Stage

namespace Hem
open scoped ZoomCalc.ZRead

open Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- A fixed cutoff: one through a 0.46-wide belt, zero past 0.49. -/
def fabric (x : V 4) : ℝ :=
  Real.smoothTransition (100 * ((0.49:ℝ)^2 - (Ax.srad x-3)^2))

def fabricZ [Zoom] (x : KV 4) : K :=
  K.smoothTransition (100 * ((0.49:K)^2 - (AxK.srad x-3)^2))

lemma up (x : V 4) (h : |Ax.srad x-3| ≤ 0.46) : fabric x = 1 := by
  have h : (Ax.srad x-3)^2 ≤ (0.46:ℝ)^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  exact Real.smoothTransition.one_of_one_le (by karith [h])

lemma down (x : V 4) (h : 0.49 ≤ |Ax.srad x-3|) : fabric x = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr (sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num)]))))

lemma upZ [Zoom] (x : KV 4) (h : |AxK.srad x-3| ≤ 0.46) : fabricZ x = 1 := by
  have h : (AxK.srad x-3)^2 ≤ (0.46:K)^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  exact K.smoothTransition.one_of_one_le (by karith [h])

lemma downZ [Zoom] (x : KV 4) (h : 0.49 ≤ |AxK.srad x-3|) : fabricZ x = 0 :=
  K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr (sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num)]))))

variable {x : V 4}

lemma outer (h : x ∉ sourceAnn) : 0.49 < |Ax.srad x - 3| :=
  lt_of_not_ge fun k =>
    h (let ⟨a, b⟩ := abs_le.mp k; ⟨by karith [a], by karith [b]⟩)

lemma seam (h : 0.49 < |Ax.srad x - 3|) : ∀ᶠ y in 𝓝 x, fabric y = 0 :=
  ((Ax.continuous_srad.sub continuous_const).abs.continuousAt.eventually (le_mem_nhds h)).mono
    fun y => down y

lemma fabric_cd : ContDiff ℝ ∞ fabric := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ sourceAnn
  · have r := Ax.contDiffAt_srad (k := ∞) (lt_of_lt_of_le (by norm_num) h.1)
    exact Real.smoothTransition.contDiff.contDiffAt.comp _ (contDiffAt_const.mul
      (contDiffAt_const.sub ((r.sub contDiffAt_const).pow 2)))
  · exact contDiffAt_const.congr_of_eventuallyEq (seam (outer h))

lemma decimal [Zoom] (n b e) :
    Reads (OfScientific.ofScientific n b e : K) (OfScientific.ofScientific n b e) := by
  have h : K.real (OfScientific.ofScientific n b e) = (OfScientific.ofScientific n b e : K) := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]; rfl
  rw [← h]
  exact Reads.real _

lemma fabricated [Zoom] [AxK.Theory] : ModelsOn fabricZ fabric Set.univ := by
  intro x _ xr r
  have h := AxK.model_srad (Set.mem_univ x) r
  unfold fabricZ fabric
  zread
  · exact decimal ..
  · exact h

section Bounds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → V 4 → E}

lemma slice {z : ℝ × V 4} (h : ContDiffAt ℝ ∞ (Function.uncurry g) z) (n : ℕ) :
    ContinuousAt (fun u : ℝ × V 4 => ‖iteratedFDeriv ℝ n (g u.1) u.2‖) z := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact h.continuousAt.norm
  | succ n ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    exact ih (g := fun a => fderiv ℝ (g a)) (Porcelain.slice h)

lemma uniform
    (cd : ∀ a, |a| ≤ 0.5 → ∀ x, ContDiffAt ℝ ∞ (Function.uncurry g) (a, x))
    (st : ∀ a, |a| ≤ 0.5 → ∀ x, Ax.StationaryAt (g a) x)
    (t : E) (zero : ∀ a, |a| ≤ 0.5 → ∀ x, x ∉ sourceAnn → g a =ᶠ[𝓝 x] fun _ => t)
    (n : ℕ) :
    ∃ C, ∀ a, |a| ≤ 0.5 → ∀ x, ‖iteratedFDeriv ℝ n (g a) x‖ ≤ C := by
  have k : IsCompact (Set.Icc (-0.5:ℝ) 0.5 ×ˢ Metric.closedBall (0 : V 4) 5) :=
    isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨C, b⟩ := k.exists_bound_of_continuousOn
    (f := fun u => ‖iteratedFDeriv ℝ n (g u.1) u.2‖)
    (fun z hz => (slice (cd z.1 (abs_le.mpr hz.1) z.2) n).continuousWithinAt)
  refine ⟨max C ‖t‖, fun a ha x => ?_⟩
  by_cases h : x ∈ sourceAnn
  · obtain ⟨s, _, e⟩ := Porcelain.bounded h
    rw [Porcelain.translate (fun x _ => st a ha x) h s]
    apply le_max_of_le_left
    simpa only [norm_norm] using
      b (a, Ax.shiftT s x) ⟨abs_le.mp ha, by simpa using e⟩
  · rw [((zero a ha x h).iteratedFDeriv ℝ n).self_of_nhds]
    exact le_max_of_le_right (by cases n <;> simp [iteratedFDeriv_succ_const])

end Bounds

lemma station (t : ℝ) (x) : fabric (Ax.shiftT t x) = fabric x :=
  by unfold fabric; rw [Ax.srad_shiftT]

lemma fabric_rate [Zoom] : RateZ fabric (Set.univ : Set (KV 4)) 0 0 := by
  intro _ _ x _ n
  obtain ⟨C, b⟩ := uniform (g := fun _ => fabric)
    (fun _ _ _ => (fabric_cd.comp contDiff_snd).contDiffAt) (fun _ _ x t => station t x)
    0 (fun _ _ _ h => seam (outer h)) n
  refine ⟨.of_forall (fabric_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  simpa only [mul_zero, sub_zero, stepR_zero] using
    ((Budget.Bound.of_le (b := thin) (.of_forall (norm_nonneg _))
      (.of_forall (b 0 (by norm_num) x))).trans (.const C))

lemma fabric_hol [Zoom] [AxK.Theory] [TransferTheory] (x) :
    Hol fabricZ (disc 0 x) :=
  (fabricated.mono (Set.subset_univ _)).hol_of_rate (fabric_rate.mono (Set.subset_univ _))

open Ax in
lemma inertial : SymM (fun _ => eta 4) where
  symm _ := Matrix.isSymm_diagonal _
  rev _ := by
    have e : revM * eta 4 = eta 4 * revM := by
      simp [eta, revM, Matrix.diagonal_mul_diagonal, mul_comm]
    unfold ReversibleAt
    rw [e, mul_assoc, revM_mul_self, mul_one]
  toric _ :=
    ⟨fun _ => rfl, fun z => by
      have e : rotM z * eta 4 = eta 4 * rotM z := by
        ext i j
        rw [eta, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
        fin_cases i <;> fin_cases j <;> first | rfl | simp [rotM]
      rw [e, mul_assoc, transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero, mul_one]⟩

lemma erm [Zoom] : Reads (keta 4) (eta 4) := by
  intro i j
  by_cases a : i = j
  · by_cases b : j = 0
    · simpa [keta, eta, a, b] using (Reads.one (A := K)).neg
    · simpa [keta, eta, a, b] using (Reads.one (A := K))
  · simpa [keta, eta, a] using (Reads.zero (A := K))

def pad (f : FieldM) : FieldM :=
  fun x => fabric x • f x

def padZ [Zoom] (f : KFieldM) : KFieldM :=
  fun x => fabricZ x • f x

/-- Hem the field to Minkowski. -/
def stitch (f : FieldM) : FieldM :=
  (fun _ => eta 4) + pad (f - fun _ => eta 4)

def stitchZ [Zoom] (f : KFieldM) : KFieldM :=
  (fun _ => keta 4) + padZ (f - fun _ => keta 4)

open Ax

lemma center (f : FieldM) (h : |srad x - 3| ≤ 0.46) :
    stitch f x = f x := by
  rw [stitch, Pi.add_apply, pad, up x h, one_smul, Pi.sub_apply, add_sub_cancel]

lemma inert (f : FieldM) (h : 0.49 ≤ |srad x - 3|) :
    stitch f x = eta 4 := by
  rw [stitch, Pi.add_apply, pad, down x h, zero_smul, add_zero]

structure Ready (f : FieldM) : Prop where
  cd : ∀ x ∈ sourceAnn, ContDiffAt ℝ ∞ f x
  symm : ∀ x ∈ sourceAnn, (f x).IsSymm
  toric : ∀ x ∈ sourceAnn, ToricAt f x
  rev : ∀ x ∈ sourceAnn, ReversibleAt f x

namespace Ready

variable {f : FieldM}

lemma sub (a : Ready f) {g} (b : Ready g) : Ready (f-g) where
  cd x h := (a.cd x h).sub (b.cd x h)
  symm x h := (a.symm x h).sub (b.symm x h)
  toric x h :=
    ⟨fun t => by rw [Pi.sub_apply, (a.toric x h).time, (b.toric x h).time];rfl,
    fun z => by rw [Pi.sub_apply, Pi.sub_apply, (a.toric x h).axial, (b.toric x h).axial, mul_sub, sub_mul]⟩
  rev x h := by
    rw [ReversibleAt, Pi.sub_apply, Pi.sub_apply, a.rev x h, b.rev x h, mul_sub, sub_mul]

lemma flat : Ready (fun _ => eta 4) :=
  ⟨fun _ _ => contDiffAt_const, fun x _ => inertial.symm x, fun x _ => inertial.toric x,
    fun x _ => inertial.rev x⟩

lemma padding (a : Ready f) : ContDiff ℝ ∞ (pad f) ∧ SymM (pad f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_, ?_, ?_⟩
  · by_cases h : x ∈ sourceAnn
    · exact fabric_cd.contDiffAt.smul (a.cd x h)
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        ((seam (outer h)).mono (fun y e => by rw [pad, e, zero_smul]))
  · intro x
    by_cases h : x ∈ sourceAnn
    · exact (a.symm x h).smul _
    · rw [pad, down x (outer h).le, zero_smul]
      exact Matrix.isSymm_zero
  · intro x; constructor
    · intro t
      rw [pad, pad, station]
      by_cases h : x ∈ sourceAnn
      · rw [(a.toric x h).time]
      · rw [down x (outer h).le, zero_smul, zero_smul]
    · intro z
      have e : fabric (rot z x) = fabric x := by unfold fabric;rw [srad_rot]
      rw [pad, pad, e, mul_smul_comm, smul_mul_assoc]
      by_cases h : x ∈ sourceAnn
      · rw [(a.toric x h).axial]
      · rw [down x (outer h).le, zero_smul, zero_smul]
  · intro x
    have e : fabric (Ax.rev x) = fabric x := by unfold fabric;rw [srad_rev]
    rw [ReversibleAt, pad, pad, e, mul_smul_comm, smul_mul_assoc]
    by_cases h : x ∈ sourceAnn
    · rw [a.rev x h]
    · rw [down x (outer h).le, zero_smul, zero_smul]

lemma stitched (a : Ready f) : ContDiff ℝ ∞ (stitch f) ∧ SymM (stitch f) :=
  let ⟨c, s⟩ := (a.sub flat).padding
  ⟨contDiff_const.add c, inertial.add s⟩

end Ready

lemma rotor_pad {m f} (h : Rotor m f) : Rotor m (pad f) where
  symm x := (h.symm x).smul _
  time x := by rw [pad, pad, station, h.time]
  turn k x := by
    intro z
    have e : fabric (rot z x) = fabric x := by unfold fabric;rw [srad_rot]
    rw [pad, pad, e, mul_smul_comm, smul_mul_assoc, h.turn]

lemma reference [Kerr.BLTheory] (a : ℝ) (ha : |a| ≤ 0.5) : Ready (Kerr.bl a) where
  symm x _ := Kerr.symm_bl a x
  toric x _ := Kerr.toric_bl a x
  rev x _ := Kerr.rev_bl a x
  cd x h :=
    let c := Kerr.contDiffAt_bl (ha.trans_lt (by norm_num))
      (lt_of_lt_of_le ((Kerr.rplus_le _).trans_lt (by norm_num)) h.1)
    (c.of_le le_top).comp (f := fun y => (a, y)) x (contDiffAt_const.prodMk contDiffAt_id)

lemma Ready.screw [Screw.Theory] {f} (g : Ready f) (s : Screw ℝ) :
    Ready (s.pull f) := by
  have m {x} (h : x ∈ sourceAnn) : s.map x ∈ sourceAnn := by
    change srad (s.map x) ∈ Set.Icc 2.5 4.1
    rw [Screw.Theory.real.radius]
    exact h
  refine ⟨fun x h => ?_, fun x h => s.pull_symm (g.symm _ (m h)), fun x h => ?_,
    fun x h => Screw.Theory.real.pull_rev s (g.rev _ (m h))⟩
  · have c := (Screw.Theory.smooth (k := ∞) s).contDiffAt (x := x)
    have j : ContDiffAt ℝ ∞ s.jet x := by
      rw [← funext (Screw.Theory.jacmat_eq s)]
      exact c.jacmat (by simp)
    exact (j.matrix_transpose.matrix_mul ((g.cd _ (m h)).comp _ c)).matrix_mul j
  · refine ⟨fun t => Screw.Theory.real.pull_shift s ?_,
      fun z => Screw.Theory.real.pull_rot s ((g.toric _ (m h)).axial _)⟩
    have a : shiftT (s.a*t) (s.map x) ∈ sourceAnn := m h
    rw [(g.toric _ a).axial, (g.toric _ (m h)).time]

lemma raw {a Λ S H g} (h : RawSol a Λ S H g) : Ready g :=
  have m := fun x y => mem_of_mem_nhds (Porcelain.near (x := x) y)
  ⟨fun x y => (Cal.niceM_real.mp (h.metric x (m x y)).nice).contDiffAt,
    fun x y => by
      have e : ∀ᶠ z in 𝓝 x, (g z).IsSymm := (h.metric x (m x y)).eventually_isSymm
      exact e.self_of_nhds,
    fun x y => h.toric x (m x y), fun x y => h.rev x (m x y)⟩

theorem reference_bound [Kerr.BLTheory] (n : ℕ) :
    ∃ C, ∀ a, |a| ≤ 0.5 → ∀ x, ‖iteratedFDeriv ℝ n (stitch (Kerr.bl a)) x‖ ≤ C := by
  have z (a x) (h : 0.49 < |srad x-3|) :
      Function.uncurry (fun a => stitch (Kerr.bl a)) =ᶠ[𝓝 (a, x)] fun _ => eta 4 := by
    filter_upwards [continuousAt_snd.eventually (seam h)] with y e
    rw [Function.uncurry_apply_pair, stitch, Pi.add_apply, pad, e, zero_smul, add_zero]
  refine uniform (fun a ha x => ?_)
    (fun a ha x => ((reference a ha).stitched.2.toric x).time) (eta 4) ?_ n
  · by_cases h : x ∈ sourceAnn
    · have c := Kerr.contDiffAt_bl (ha.trans_lt (by norm_num))
        (lt_of_lt_of_le ((Kerr.rplus_le _).trans_lt (by norm_num)) h.1)
      exact contDiffAt_const.add ((fabric_cd.comp contDiff_snd).contDiffAt.smul
        ((c.of_le le_top).sub contDiffAt_const))
    · exact contDiffAt_const.congr_of_eventuallyEq (z a x (outer h))
  · exact fun a _ x h => (seam (outer h)).mono (fun _ e => by
      rw [stitch, Pi.add_apply, pad, e, zero_smul, add_zero])

variable [Zoom]

lemma centerZ (f : KFieldM) {x} (h : |AxK.srad x - 3| ≤ 0.46) :
    stitchZ f x = f x := by
  rw [stitchZ, Pi.add_apply, padZ, upZ x h, one_smul, Pi.sub_apply, add_sub_cancel]

lemma off {x} (h : x ∉ kBelt) : fabricZ x = 0 :=
  downZ _ (le_of_not_gt (fun l =>
    let ⟨a, b⟩ := abs_lt.mp l
    h (.inl ⟨by karith [a], by karith [b]⟩)))

lemma draws_pad [AxK.Theory] {f : KFieldM} {r : Hy FieldM}
    (d : ∀ x ∈ kBelt, DrawsAt f r x) (x) : DrawsAt (padZ f) (pad r) x := by
  by_cases h : x ∈ kBelt
  · exact (fabricated.drawsAt fabric_rate.tame .univ).smul (d x h)
  · refine (DrawsAt.zero.congr ?_).congr_raw (fun {y} a => ?_)
    · exact ⟨0, fun z hz => by change padZ f z = 0; rw [padZ, off (kBelt_disc_compl h hz), zero_smul]⟩
    · exact (ev_not.mpr (fun b => h (kBelt_sourceAnn a b))).mono
        (fun o => by rw [pad, down _ (outer o).le, zero_smul])

lemma draws_stitch [AxK.Theory] {f : KFieldM} {r : Hy FieldM}
    (d : ∀ x ∈ kBelt, DrawsAt f r x) (x) : DrawsAt (stitchZ f) (stitch r) x :=
  (.add (.const erm) (draws_pad (fun z h => (d z h).sub (.const erm)) x))

lemma pull_in [Screw.Theory] {x} (h : x ∈ kBelt) (s : Screw K) : s.map x ∈ kBelt := by
  simpa only [kBelt, Set.mem_ofPred_eq, Screw.Theory.zoom.radius] using h

lemma draws_screw [Screw.Theory] {f : KFieldM} {r : Hy FieldM}
    (d : ∀ x ∈ kBelt, DrawsAt f r x) {s : Screw K} {sr : Hy (Screw ℝ)}
    (l : Reads s sr) (x) (hx : x ∈ kBelt) :
    DrawsAt (s.pull f) (sr.pull r) x :=
  have m := (Screw.Theory.models_map l).drawsAt (Screw.Theory.tame_map l) (a := x) .univ
  have j := (Screw.Theory.models_jet l).drawsAt (Screw.Theory.tame_jet l) (a := x) .univ
  (j.transpose.matrix_mul ((d _ (pull_in hx s)).comp m)).matrix_mul j

end Hem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
