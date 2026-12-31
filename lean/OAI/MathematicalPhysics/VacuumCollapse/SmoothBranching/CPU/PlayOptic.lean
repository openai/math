module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header.StabGenericHeaderZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Story
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Red write coordinates along the horizon

The weighted graph bound obtained from red zoom geometry can be put
in terms of the clean write phase coordinates (`V`, `Y`), uniformly
for tickets of the annual calendar. We need this in a jet formulation:
a null ray on a horizon near the write focus, with suitably small `Y`,
has small `V` and projective direction very close to `dV`.

The argument:

* `Rig.ticket_tame`: uniform YY-cost of station gap and slot chart
  jets in the relevant tubes. Includes a weighted graph value
  estimate in slot coordinates, with the *full* power a.
* `BoundTo.value`: on the horizon near a write mark, `|V| ≲ ‖Y‖^a`.
  Compare via the chart and use that pure angular V jets vanish.
* `BoundTo.slope`: at such an x, if also `‖Y‖^a ≲ D²`, the projective
  direction error btw. dV and horizon conormal is `≲ D`. For v
  tangent to the horizon, x + Dv has gap ≲ D². Compare V values
  via radial projection and use second-order Taylor to get dV(v).
* `BoundTo.locate`: moreover ‖x−mark‖ is bounded by a multiple
  of ‖(U₂,U₃,U₄)‖.
* `NearHorizon`: located beams, with `weak` (o(1)) and `strong`
  (under a smallness condition on Y) versions of these estimates.

All this near geometry takes place in a YY-infinitesimal halo.
Compare Hb2, Ck (especially the argument needed for PLAY).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayOptic

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Ultra.Grow Ultra.UPar

open Filter Set Ultra Geometry Stab Cal
open scoped Topology Matrix.Norms.Elementwise

/-! ## Aligned coordinate box, and its tame constants -/

structure Rig where
  h : Sheet
  g : Bichar.Met
  rates : Frame.Rates
  X : V 4 → V 3
  inv : V 4 → V 3

namespace Rig
open SmoothBranching.Extensions Ultra.Extensions

def chart (R : Rig) (t : ℝ) (x : V 3) : V 4 :=
  tx t (R.X (tx t x))

variable {θ : Turf}

def ofShow (s : Show θ) : Rig where
  h := s.site.shell.sheet
  g := s.site.i
  rates := s.rates
  X z := (s.ref.s (z 0)).X (sp z)
  inv z := (s.ref.s (z 0)).inv (sp z)

lemma chart_show (s : Show θ) (t : ℝ) (x : V 3) :
    (ofShow s).chart t x = tx t ((s.ref.s t).X x) := by
  rw [chart, ofShow]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Cost (k : ℕ) (f : V 4 → E) (z : V 4) (C : ℝ) : Prop :=
  ContDiffAt ℝ k f z ∧ jnorm k f z ≤ C

def TubeCost (k : ℕ) (f : V 4 → E) (lo C : ℝ) : Prop :=
  ∀ z, rad (sp z) ∈ Icc lo 1 → Cost k f z C

structure Tame (R : Rig) (a : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  valid : R.h.Valid R.g
  band : IBand R.h
  rates : ‖R.rates‖ ≤ C
  gap : TubeCost 2 R.h.gap 0.01 C
  forward : TubeCost a R.X 0 C
  backward : TubeCost 1 R.inv 0 C
  left (t : ℝ) (x : V 3) : R.inv (R.chart t x) = x
  right (z : V 4) : R.chart (z 0) (R.inv z) = z
  bound (t : ℝ) (x : V 3) (hx : ‖x‖ ≤ C⁻¹) (hz : R.h.gap (R.chart t x) = 0) :
    |x 0| ≤ C * ‖sp x‖ ^ a

private lemma weighted {a : ℕ} {h : Sheet} {r : Frame.Rates} {s : ℝ → Frame.Slot a}
    {c δ : ℝ} (b : h.FaceBound r s c δ) (v : r.Valid a)
    (t : ℝ) (x : V 3) (hx : ‖x‖ ≤ δ) (hx' : ‖x‖ < 1)
    (hz : h.gap (tx t ((s t).X x)) = 0) :
    |x 0| ≤ c * ‖sp x‖ ^ a := by
  have tend : Tendsto (fun y : ℝ => c * y ^ a) (𝓝[>] ‖sp x‖) (𝓝 (c * ‖sp x‖ ^ a)) :=
    tendsto_const_nhds.mul ((tendsto_id.pow a).mono_left nhdsWithin_le_nhds)
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ((norm_sp_le x).trans_lt hx'))] with y hy hy'
  change ‖sp x‖ < y at hy
  have yp := (norm_nonneg _).trans_lt hy
  let u := a * Real.log y / r.κ
  have ue : u * r.κ = a * Real.log y := div_mul_cancel₀ _ v.κ_pos.ne'
  have box (i : Fin 2) : Real.exp (-u * r.b i) ≤ y⁻¹ := by
    have va := (v.α_mul_a i).trans (sub_le_self _ (mul_nonneg (by norm_num) (Frame.common_pos _).le))
    rw [← v.κ_mul_α, ← mul_assoc, neg_mul, ue, ← Real.exp_log yp, Real.log_exp,
      ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (-(↑a * Real.log y)), ← mul_neg, ← mul_assoc]
    exact mul_le_of_le_one_left (neg_nonneg.mpr (Real.log_nonpos yp.le (le_of_lt hy'))) va
  have fits : ‖sp (r.dil (-u) * x)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change ‖Real.exp (-u * r.b i) * sp x i‖ ≤ 1
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (box i) ((norm_le_pi_norm _ _).trans hy.le)
      (norm_nonneg _) (inv_nonneg.mpr yp.le)).trans (inv_mul_cancel₀ yp.ne').le
  obtain ⟨p,q⟩ := b t x u hx fits
  simpa only [ue, Real.exp_nat_mul, Real.exp_log yp] using abs_le.mpr ⟨q hz.ge, p hz.le⟩

private lemma cost_shift {f : V 4 → E} {p z : V 4} (e : Function.Periodic f p)
    {k : ℕ} {C : ℝ} (h : Cost k f (z+p) C) : Cost k f z C := by
  have eq : (fun x => f (x+p)) = f := funext e
  rw [← eq]
  refine ⟨h.1.comp z (contDiffAt_id.add contDiffAt_const),
    jnorm_le_iff.mpr fun i hi => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact jnorm_le_iff.mp h.2 i hi

private lemma below {x C : Hy ℝ} {x₀ : ℝ} (hx : Near (𝓝 x₀) x) (hc : Near atTop C) :
    Ev (x ≤ C) := by
  filter_upwards [hx.ev_lt (.const _) (lt_add_one _), hc.ev (eventually_ge_atTop (x₀+1))]
    with _ h g using h.le.trans g

private lemma tube_cost {k : ℕ} {lo P : ℝ} {f : Hy (V 4 → E)} {f₀ : V 4 → E}
    (tends : TendsCOn k uf (@f) f₀ {z | rad (sp z) ∈ Icc lo 1})
    (hp : 0 < P) (per : Ev (Function.Periodic f (tx P 0)))
    {C : Hy ℝ} (hc : Near atTop C) : Ev (TubeCost k f lo C) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  let n : Hy ℤ := (existsUnique_add_zsmul_mem_Ico hp (z 0) 0).choose
  let y : Hy (V 4) := z + n • tx P 0
  have ye : Ev (sp y = sp z) :=
    .of_forall (by simp [y, sp_add, ← Int.cast_smul_eq_zsmul ℝ, sp_smul])
  obtain ⟨t, -, nt⟩ := (isCompact_Icc (a := 0) (b := 0+P)).exists_near (x := y 0)
    (.of_forall (Ico_subset_Icc_self
      (existsUnique_add_zsmul_mem_Ico hp (z 0) 0).choose_spec.1))
  have ys : Ev (rad (sp y) ∈ Icc lo 1) := by
    filter_upwards [ye, hz] with _ e h using e.symm ▸ h
  obtain ⟨x, -, nx⟩ := (isCompact_rad_le 1).exists_near (x := sp y)
    (ys.mono fun h => h.2)
  have ny : Near (𝓝 (tx t x)) y := by
    simpa using (nt.prodMk nx).map_nhds (continuous_fst.tx continuous_snd).continuousAt
  have hx : rad (sp (tx t x)) ∈ Icc lo 1 := by
    rw [sp_tx]
    exact nx.closed (isClosed_Icc.preimage continuous_rad) ys
  have j : NearJet k f f₀ y (tx t x) :=
    ⟨ny,(tends _ hx).tendsJet ny.tendsto⟩
  filter_upwards [per,j.cd,below j.jnorm hc] with _ e d b using
    cost_shift (e.zsmul n) ⟨d,b⟩

private lemma gap_periodic {h : Sheet} {P : ℝ} (e : h.shift P = h) :
    Function.Periodic h.gap (tx P 0) := by
  intro z
  simp only [Sheet.gap, RadGraph.gap, RadGraph.base, sp_add, sp_tx, add_zero, Pi.add_apply,
    tx_zero]
  change _ - (h.shift P).radGraph.r (z 0, angle (sp z)) = _
  rw [e]

private lemma gap_tends {h : Hy Sheet} {h₀ : Sheet} {z : V 4}
    (ht : TendsCOn 2 uf (fun _ => h.state) h₀.state {v | rad v.2 = 1})
    (hz : 0.01 ≤ rad (sp z)) :
    TendsCAt 2 uf (fun _ => h.gap) h₀.gap z := by
  have ne := rad_pos_iff.mp ((by norm_num : (0 : ℝ) < 0.01).trans_le hz)
  have base : ContDiffAt ℝ 2 RadGraph.base z :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.prodMk
      ((contDiffAt_angle ne).comp _ contDiff_sp.contDiffAt)
  exact ((contDiffAt_rad ne).comp _ contDiff_sp.contDiffAt).tendsCAt.sub
    (base.tendsCAt.andThen (ht _ (rad_angle _))).fst

variable {s : Show θ} {P : ℝ}

private lemma x_periodic (p : Function.Periodic s.ref.s P) :
    Function.Periodic (ofShow s).X (tx P 0) := by
  intro z
  simp [ofShow, sp_add, p _]

private lemma inv_periodic (p : Function.Periodic s.ref.s P) :
    Function.Periodic (ofShow s).inv (tx P 0) := by
  intro z
  simp [ofShow, sp_add, p _]

open scoped _root_.ContDiff

private lemma slots_tend {σ : Hy (Show θ)} {k : ℕ∞ω} {z : V 4}
    (ht : TendsCOn k uf (fun _ => σ.ref.s) s.ref.s univ) :
    TendsCAt k uf (fun _ y => (σ.ref.s (y 0), sp y)) (fun y => (s.ref.s (y 0), sp y)) z :=
  ((tendsCAt_id.apply 0).andThen (ht _ trivial)).prodMk contDiff_sp.contDiffAt.tendsCAt

private lemma x_tends {σ : Hy (Show θ)} {k : ℕ∞ω} {z : V 4}
    (ht : TendsCOn k uf (fun _ => σ.ref.s) s.ref.s univ) :
    TendsCAt k uf (fun _ => (ofShow σ).X) (ofShow s).X z :=
  (slots_tend ht).andThen (Frame.Slot.cd_X contDiffAt_fst contDiffAt_snd).tendsCAt

private lemma inv_tends {σ : Hy (Show θ)} {k : ℕ∞ω} {z : V 4}
    (ht : TendsCOn k uf (fun _ => σ.ref.s) s.ref.s univ) (h : s.Framed) :
    TendsCAt k uf (fun _ => (ofShow σ).inv) (ofShow s).inv z :=
  (slots_tend ht).andThen
    (Frame.Slot.cd_inv contDiffAt_fst contDiffAt_snd (h.aligned.good _).ok).tendsCAt

variable [SiteCore] [HeaderFace]

private lemma build {φ : Farm} {s : Show φ.θ} {r c δ C : ℝ}
    (hd : Header φ r s.site.shell) (h : s.Framed)
    (b : s.site.shell.sheet.FaceBound s.rates s.ref.s c δ)
    (cp : 1 < C) (ec : c ≤ C) (ed : C⁻¹ ≤ δ)
    (er : ‖s.rates‖ ≤ C)
    (gap : TubeCost 2 s.site.shell.sheet.gap 0.01 C)
    (forward : TubeCost φ.θ.a (ofShow s).X 0 C)
    (backward : TubeCost 1 (ofShow s).inv 0 C) :
    (ofShow s).Tame φ.θ.a C where
  pos := zero_lt_one.trans cp
  valid := hd.setting.valid
  band := hd.front.band
  rates := er
  gap := gap
  forward := forward
  backward := backward
  left t x := by
    rw [chart_show]
    simp [ofShow,(h.aligned.good t).ok.inv_X]
  right z := by
    rw [chart_show]
    simp [ofShow,(h.aligned.good (z 0)).ok.X_inv]
  bound t x hx hz := by
    rw [chart_show] at hz
    exact (weighted b h.aligned.valid t x (hx.trans ed)
      (hx.trans_lt (inv_lt_one_of_one_lt₀ cp)) hz).trans
      (mul_le_mul_of_nonneg_right ec (pow_nonneg (norm_nonneg _) _))

variable [HeaderStrong] [Sheet.ZoomGentleAPI]

private lemma uniform {φ : Farm} {s : Show φ.θ} {σ : Hy (Show φ.θ)} {r : ℝ}
    (hd : Header φ r s.site.shell) (h : s.Framed) (hs : Ev σ.Framed)
    (strong : StrongShell φ uf (fun _ => σ.site.shell) s.site.shell)
    (red : TendsCOn (φ.θ.a + 20 : ℕ) uf (fun _ => σ.site.i) s.site.i univ)
    (rates : Near (𝓝 s.rates) σ.rates)
    (slots : TendsCOn φ.θ.a uf (fun _ => σ.ref.s) s.ref.s univ)
    {C : Hy ℝ} (hc : Near atTop C) :
    Ev ((ofShow σ).Tame φ.θ.a C) := by
  have a := h.aligned.valid.large
  obtain ⟨c, -, δ, d, b⟩ := (hd.zoomLimit h hs strong (fun t => red _ trivial) rates
    (fun t ht => (slots t ht).of_le (by exact_mod_cast (show 5 ≤ _ by omega)))).bound
  have hd' := hd.strong' strong
  have gap : Ev (TubeCost 2 σ.site.shell.sheet.gap 0.01 C) := by
    have g : 2 ≤ φ.θ.G := by upar at hd.farm.turf.tower
    refine tube_cost (fun z hz => gap_tends
      (fun x hx => ((hd.faceConvergence' strong).sheet x hx).of_le (by exact_mod_cast g)) hz.1)
      hd.P_pos ?_ hc
    filter_upwards [hd',strong.same_P] with _ hd' e using
      e ▸ gap_periodic hd'.setting.periodic.sheet
  have per : Ev (Function.Periodic σ.ref.s s.site.shell.P) := by
    filter_upwards [hs,strong.same_P] with _ h e using
      (h.period.symm.trans e) ▸ h.aligned.periodic
  have forward : Ev (TubeCost φ.θ.a (ofShow σ).X 0 C) :=
    tube_cost (fun _ _ => x_tends slots) hd.P_pos (per.mono x_periodic) hc
  have backward : Ev (TubeCost 1 (ofShow σ).inv 0 C) :=
    tube_cost (fun _ _ => (inv_tends slots h).of_le
      (by exact_mod_cast (show 1 ≤ φ.θ.a by omega))) hd.P_pos (per.mono inv_periodic) hc
  filter_upwards [hd',hs,b,hc.ev (eventually_gt_atTop 1),hc.ev (eventually_ge_atTop c),
    hc.ev (eventually_ge_atTop δ⁻¹),below rates.norm hc,gap,forward,backward]
    with _ hd' h b cp ec ed er g f v using
      build hd' h b cp ec ((inv_le_comm₀ (zero_lt_one.trans cp) d).mpr ed) er g f v

variable [SiteData] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]

/-- Adapter from the station transmissions: eventually uniformly tame. -/
private lemma transmitted
    {e : Env} {s : Console e.θ} {a : Req} {L : Filter (Console e.θ × Req)}
    (t : Transmission e s a L) :
    ∃ C : ℝ, ∀ᶠ x in L, (ofShow x.1.toShow).Tame e.θ.a C := by
  have cg := t.cg
  suffices ∀ᶠ p in L ×ˢ (atTop : Filter ℝ), (ofShow p.1.1.toShow).Tame e.θ.a p.2 by
    rcases eventually_prod_iff.mp this with ⟨_,hl,_,hr,v⟩
    obtain ⟨C,hC⟩ := hr.exists
    exact ⟨C,hl.mono fun x hx => v hx hC⟩
  refine eventually_iff_near.mpr fun p hp => ?_
  let σ : Hy (Show e.θ) := p.1.1.toShow
  have hn : Near L p.1 := hp.map tendsto_fst
  have story := t.base.duet.story
  have hs : Ev (Story e true σ) := (hn.ev t.live).mono fun h => h.duet.story
  have hd := story.posture.header
  have strong := t.strong.reindex hn.tendsto
  refine uniform (σ := σ) hd story.framed (hs.mono Story.framed)
    strong ?_ ?_ ?_ (hp.map tendsto_snd)
  · have a : e.θ.a + 20 ≤ e.θ.display := by unfold Turf.display Turf.xt; upar at hd.farm.turf.tower
    have tb := Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) t.g .i
    exact fun z hz => ((tb z hz).reindex hn.tendsto).of_le
      (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr a))
  · rw [story.rates]
    exact Near.congr (hd.faceConvergence' strong).rates
      (hs.mono fun h => h.rates.symm)
  · have a : e.θ.a ≤ e.θ.S * 9 / 10 := by upar at hd.farm.turf.tower
    exact fun x hx => ((t.slots x hx).reindex hn.tendsto).fst.of_le (by exact_mod_cast a)

open Param

variable [Bench] [Scope] [Venue] [Display]
  [CoreSeed] [Fork] [CoreSeedOK] [Device] [Program] [Stock] [Channel] [ChannelOK]
  [TransmissionChannel]

lemma ticket_tame
    {q : Hy Req} (h : IsTiny q) :
    ∃ C : Hy ℝ, Std YY C ∧ Ev ((ofShow (view (factory q) turf).toShow).Tame turf.a C) := by
  let p (e : Env) (C : ℝ) (x : Station × Req) :=
    (ofShow (view x.1 e.θ).toShow).Tame e.θ.a C
  have he : Ev (∃ C, ∀ᶠ x in current, p labEnv C x) :=
    TransmissionChannel.now.mono fun t => transmitted t
  obtain ⟨C,st,g⟩ :=
    (std_labEnv.map₂ ChannelOK.current_std (fun e L C => ∀ᶠ x in L, p e C x)).ev_exists.mp he
  exact ⟨C,st,(ChannelOK.current_near h).ev (std_labEnv.map₂ st p) g⟩

end Rig

open Param PlayHinge
open scoped FastInstances FastInstances.Normed
local notation "ly" => Budget.level YY

/-! ## Some halo calculus -/

section
variable {E : Type} [NormedAddCommGroup E] {x y : Hy E}

lemma halo_zero : Halo 0 x ↔ ‖x‖ ≺[ly] 1 := by simp [Halo]

lemma halo_eq (e : Ev (x = y)) : Halo x y := by
  unfold Halo
  have b : ‖y-x‖ ≲[ly] 0 := .of_ev_eq (e.mono fun e => by simp [e])
  ugrow [b]

lemma little {z : Hy ℝ} (s : z ≺[ly] 1) (c : ℝ) (p : 0 < c) : Ev (z < c) := by
  filter_upwards [s.strict.lt_mul p] with _ h
  exact (le_abs_self _).trans_lt (by simpa using h)

variable {n : ℕ} {x y : Hy (V (n+1))}

lemma halo_tx {t s : Hy ℝ} (h : Halo s t) {u v : Hy (V n)} (g : Halo u v) :
    Halo (tx s u) (tx t v) := by
  simp only [Halo, ← tx_sub, norm_tx]
  rcases (ly).total ‖t-s‖ ‖v-u‖ with e|e
  · exact fun bad => g (bad.trans (.max e .rfl))
  exact fun bad => h (bad.trans (.max .rfl e))

lemma halo_t (h : Halo x y) : Halo (x 0) (y 0) :=
  fun bad => h (bad.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_pi_norm (y-x) 0))))

lemma halo_sp (h : Halo x y) : Halo (sp x) (sp y) :=
  fun bad => h (bad.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sp_le (y-x)))))

lemma halo_rad {x y : Hy (V n)} (h : Halo x y) : rad y - rad x ≺[ly] 1 :=
  fun bad => h ((bad.trans (.of_abs_le (.of_forall
    (((abs_rad_sub_rad_le _ _).trans (rad_le _)).trans (le_abs_self _))))).trans
    (.mul_left (.const _) .rfl))
end

private lemma pow_a : (ly).PowClosed turf.a := by
  have s : Std YY turf.a := by upar
  exact fun _ h => (ly).bound_one.mpr ((Budget.level_powers _).pow_ok s ((ly).bound_one.mp h))

private lemma aJ : Ev (turf.a ≤ J) := by upar
private lemma a1 : Ev (1 ≤ turf.a) := by upar
private lemma a2 : Ev (2 ≤ turf.a) := by upar

/-! ## Alignment of the rig with a write -/

structure BoundTo (l : Hy Hinge) (r : Hy RedFuse) (R : Hy Rig) : Prop where
  tame : ∃ C : Hy ℝ, Std YY C ∧ Ev (R.Tame turf.a C)
  writes : Hinge.Writes l r
  center : Ev (R.chart (l.mark 0) 0 = l.mark)
  pure (t : Hy ℝ) : Ev (jnorm turf.a (fun y => r.V (R.chart t (tx 0 y))) 0 = 0)
  zero (t : Hy ℝ) : Ev (r.Y (R.chart t (tx 0 0)) = 0)
  rate (t : Hy ℝ) : Ev (∀ y i, fderiv ℝ (fun z => r.Y (R.chart t (tx 0 z))) 0 y i =
                         Real.exp ((l.mark 0 - t) * R.rates.b i) * y i)

namespace BoundTo

variable {l : Hy Hinge} {r : Hy RedFuse} {R : Hy Rig} {t : Hy ℝ} {x : Hy (V 4)}
  (b : BoundTo l r R)

include b

lemma valid : Ev (R.h.Valid R.g) :=
  let ⟨_,_,h⟩ := b.tame
  h.mono Rig.Tame.valid

lemma rates : ‖R.rates‖ ≲[ly] 1 :=
  let ⟨_,s,h⟩ := b.tame
  .trans (.of_le (.of_forall (norm_nonneg _)) (h.mono Rig.Tame.rates)) s.level_bound

section
variable (hx : Halo l.mark x) (z : Ev (R.h.gap x = 0))
include hx z

omit b hx z in
private lemma margin {r u v : ℝ} (a : 0.0995 < r) (c : r < 0.104) (h : u-r = 0)
    (p : v-u < 0.01) (q : u-v < 0.01) : v ∈ Icc 0.01 1 := by
  constructor <;> linarith

lemma inside {y : Hy (V 4)} (hy : Halo l.mark y) : Ev (rad (sp y) ∈ Icc 0.01 1) := by
  obtain ⟨_,_,h⟩ := b.tame
  have e := halo_sp (hx.symm.trans hy)
  filter_upwards [h,z,little (halo_rad e) 0.01 (by norm_num),
    little (halo_rad e.symm) 0.01 (by norm_num)] with _ h z h₁ h₂
  change rad (sp x) - R.h.r (x 0) (angle (sp x)) = 0 at z
  obtain ⟨a,c⟩ := h.band (x 0) (angle (sp x))
  exact margin a c z h₁ h₂

lemma mild_gap : Mild 2 l.mark R.h.gap := by
  obtain ⟨_,s,h⟩ := b.tame
  intro y hy
  apply JetAt.of_bound s.level_bound
  filter_upwards [h,b.inside hx z hy] with _ h i using h.gap _ i

lemma mild_inv : Mild 1 l.mark R.inv := by
  obtain ⟨_,s,h⟩ := b.tame
  intro y hy
  apply JetAt.of_bound s.level_bound
  filter_upwards [h,b.inside hx z hy] with _ h i using h.backward _ ⟨rad_nonneg _,i.2⟩

lemma slot : Halo 0 (R.inv x) := by
  obtain ⟨_,_,h⟩ := b.tame
  refine .trans (halo_eq ?_) ((b.mild_inv hx z).halo hx)
  filter_upwards [h,b.center] with _ h e
  rw [← e, h.left]

lemma weighted : (R.inv x) 0 ≲[ly] ‖sp (R.inv x)‖ ^ turf.a := by
  obtain ⟨C,s,h⟩ := b.tame
  have small := halo_zero.mp (b.slot hx z)
  have le : C * ‖R.inv x‖ ≺[ly] 1 := by ugrow [small,s.level_bound]
  refine .trans (.of_abs_le ?_) (.mul_left s.level_bound .rfl)
  filter_upwards [h,z,little le 1 (by norm_num)] with _ h z le
  have ok : ‖R.inv x‖ ≤ C⁻¹ := by simpa using (le_inv_mul_iff₀ h.pos).mpr le.le
  exact (h.bound (x 0) _ ok (by rw [h.right,z])).trans (le_abs_self _)

end

lemma mild_X : Mild turf.a (tx (l.mark 0) 0) R.X := by
  obtain ⟨_,s,h⟩ := b.tame
  intro y hy
  apply JetAt.of_bound s.level_bound
  filter_upwards [h,little (halo_rad (halo_sp hy)) 1 (by norm_num)] with _ h r using
    h.forward y ⟨rad_nonneg _,le_of_lt (by simpa using r)⟩

lemma chart {u : Hy (V 3)} (ht : Halo (l.mark 0) t) (hu : Halo 0 u) :
    Halo l.mark (R.chart t u) :=
  (halo_eq (b.center.mono Eq.symm)).trans
    (halo_tx ht ((b.mild_X.of_le a1).halo (halo_tx ht hu)))

omit b in
private lemma comp_tx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Hy (V (n+1) → E)} {u : Hy (V 2)}
    {v : Hy (V 2 → V n)}
    (j : JetAt ly turf.a 1 v u) (h : JetAt ly turf.a 1 f (tx t (v u))) :
    JetAt ly turf.a 1 (fun y => f (tx t (v y))) u := by
  refine JetAt.comp_centered (f := fun y => tx t (v y)) h (.pi ?_) pow_a
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · change JetAt _ _ _ (fun _ => t - t) _
    simp only [sub_self]
    exact JetAt.const (.const _)
  exact (j.sub (JetAt.const j.val)).apply k

lemma angular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : Halo (l.mark 0) t)
    {f : Hy (V 4 → E)} (h : Mild J l.mark f) :
    Mild turf.a 0 (fun y => f (R.chart t (tx 0 y))) := by
  intro y hy
  have hu : Halo 0 (tx 0 y) := by rw [← tx_zero_zero]; exact halo_tx .refl hy
  have j : JetAt ly turf.a 1 (tx 0) y :=
    JetAt.pi fun i => Fin.cases (JetAt.const (.const _))
      (fun k => (JetAt.id (halo_zero.mp hy).bound).apply k) i
  exact comp_tx (comp_tx j (b.mild_X (halo_tx ht hu)))
    ((h.of_le aJ) (b.chart ht hu))

lemma flatV (ht : Halo (l.mark 0) t) {y : Hy (V 2)} (hy : Halo 0 y) :
    ‖r.V (R.chart t (tx 0 y))‖ ≲[ly] ‖y‖ ^ turf.a := by
  simpa using ((b.angular ht (Writes.mildV b.writes)).flat (b.pure t) hy
    (.of_forall (Nat.zero_le _))).val

lemma chart_lip (ht : Halo (l.mark 0) t) {u : Hy (V 3)} (hu : Halo 0 u) :
    ‖R.chart t u - R.chart t (tx 0 (sp u))‖ ≲[ly] |u 0| := by
  have hv : Halo 0 (tx 0 (sp u)) := by
    simpa using halo_tx (Halo.refl (x := fun [UIdx] => (0:ℝ))) (halo_sp hu)
  have dist (w : V 3) : ‖w - tx 0 (sp w)‖ = |w 0| := by
    conv_lhs => arg 1; lhs; rw [← show tx (w 0) (sp w) = w from by simp]
    rw [← tx_sub]
    simp [norm_tx]
  simpa [Rig.chart, ← tx_sub, norm_tx, dist] using
    ((b.mild_X.of_le a1).lip (halo_tx ht hv) (halo_tx ht hu))

omit b in
private lemma diagonal (rate : Frame.Rates) (p : ℝ) (hp : |p| * ‖rate‖ ≤ 1)
    (y z : V 2) (eq : ∀ i, z i = Real.exp (p * rate.b i) * y i) :
    ‖y‖ ≤ Real.exp 1 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have rb : |rate.b i| ≤ ‖rate‖ :=
    (norm_le_pi_norm rate.b i).trans ((le_max_left _ ‖rate.2.2‖).trans (le_max_right ‖rate.1‖ _))
  have a : -(p * rate.b i) ≤ 1 := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left rb (abs_nonneg _)).trans hp
  calc
    ‖y i‖ = Real.exp (-(p * rate.b i)) * ‖z i‖ := by
      rw [eq,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
        ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr a) (norm_le_pi_norm _ _)
      (norm_nonneg _) (Real.exp_pos _).le

def scan (R : Rig) (r : RedFuse) (t : ℝ) (y : V 2) :=
  r.Y (R.chart t (tx 0 y))

lemma angle (ht : Halo (l.mark 0) t) {y : Hy (V 2)} (hy : Halo 0 y) :
    ‖y‖ ≲[ly] ‖scan R r t y‖ := by
  have small : |l.mark 0 - t| * ‖R.rates‖ ≺[ly] 1 := by
    simpa only [Real.norm_eq_abs] using
      (show ‖l.mark 0 - t‖ * ‖R.rates‖ ≺[ly] 1 by ugrow [ht.symm.small,b.rates])
  have lo : ‖y‖ ≲[ly] ‖fderiv ℝ (scan R r t) 0 y‖ := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.mul_left (.const (Real.exp 1)) .rfl)
    filter_upwards [b.rate t,little small 1 (by norm_num)] with _ e h using
      diagonal _ _ h.le _ _ (e y)
  have m : Mild 2 0 (scan R r t) := (b.angular ht (Writes.mildY b.writes)).of_le a2
  have z : ‖scan R r t 0‖ ≲[ly] 0 :=
    .of_ev_eq ((b.zero t).mono fun e => by rw [scan,e,norm_zero])
  have s := m.square .refl hy
  simp only [sub_zero,sq] at s
  vgrow! [s,lo,z,halo_zero.mp hy]

omit b in
lemma square_of_pow {z : Hy ℝ} (s : z ≺[ly] 1) (p : Ev (0 ≤ z)) :
    z ^ turf.a ≲[ly] z*z := by
  refine .of_le (p.mono fun p => pow_nonneg p _) ?_
  filter_upwards [p,little s 1 (by norm_num),a2] with _ p u a
  rw [← sq]
  exact pow_le_pow_of_le_one p u.le a

lemma value (hx : Halo l.mark x) (z : Ev (R.h.gap x = 0)) :
    ‖r.V x‖ ≲[ly] ‖r.Y x‖ ^ turf.a := by
  let t : Hy ℝ := x 0
  let u : Hy (V 3) := R.inv x
  let y : Hy (V 2) := sp u
  have hu : Halo 0 u := b.slot hx z
  have hy : Halo 0 y := by simpa using halo_sp hu
  have ht : Halo (l.mark 0) t := halo_t hx
  have hp := b.chart ht (show Halo 0 (tx 0 y) from by
    rw [← tx_zero_zero]; exact halo_tx .refl hy)
  have d : ‖x - R.chart t (tx 0 y)‖ ≲[ly] ‖y‖ ^ turf.a := by
    refine .trans (.of_ev_eq ?_) ((b.chart_lip ht hu).trans (b.weighted hx z).abs)
    obtain ⟨_,_,h⟩ := b.tame
    filter_upwards [h] with _ h
    simp [y,t,u,h.right]
  have lo : ‖y‖ ≲[ly] ‖r.Y x‖ := by
    have err : ‖r.Y x - scan R r t y‖ ≲[ly] ‖y‖ * ‖y‖ :=
      ((Writes.mildY b.writes).one.lip hp hx).trans
        (d.trans (square_of_pow (halo_zero.mp hy) (.of_forall (norm_nonneg _))))
    vgrow! [err,b.angle ht hy,halo_zero.mp hy]
  refine .trans ?_ (lo.pow_of_closed pow_a)
  vgrow [((Writes.mildV b.writes).one.lip hp hx).trans d,b.flatV ht hy]

/-! ### Recovering slopes on the horizon -/

section
variable {D : Hy ℝ}
  (hx : Halo l.mark x) (z : Ev (R.h.gap x = 0))
  (pos : Ev (0 < D)) (small : D ≺[ly] 1) (valueY : ‖r.Y x‖ ^ turf.a ≲[ly] D*D)
include hx pos small valueY

lemma neighbor {q : Hy (V 4)} (dist : ‖q-x‖ ≲[ly] D)
    (zq : Ev (R.h.gap q = 0)) : ‖r.V q‖ ≲[ly] D*D := by
  have hq := hx.trans (fun bad => small (bad.trans dist))
  have diff := ((Writes.mildY b.writes).one.lip hx hq).trans dist
  refine (b.value hq zq).trans ?_
  rcases (ly).total D ‖r.Y x‖ with e|e
  · exact (Budget.Bound.pow_of_closed (by vgrow! [diff,e]) pow_a).trans valueY
  · exact (Budget.Bound.pow_of_closed (by vgrow! [diff,e]) pow_a).trans
      (square_of_pow small (pos.mono le_of_lt))

lemma neighbor' {y : Hy (V 4)} (d : ‖y-x‖ ≲[ly] D) (g : ‖R.h.gap y‖ ≲[ly] D*D) :
    ‖r.V y‖ ≲[ly] D*D := by
  let q : Hy (V 4) := R.h.radGraph.proj y
  have dq : ‖y-q‖ ≲[ly] D*D := by
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) g
    exact .of_forall (by intro; simpa [dist_eq_norm] using R.h.radGraph.dist_proj_le y)
  have dist : ‖q-x‖ ≲[ly] D := by
    have : ‖(y-x) - (y-q)‖ ≲[ly] D := by vgrow [dq,d,small]
    simpa only [sub_sub_sub_cancel_left] using this
  have hy := hx.trans (fun bad => small (bad.trans d))
  have hq := hx.trans (fun bad => small (bad.trans dist))
  have near := b.neighbor hx pos small valueY dist
    (b.valid.mono fun h => h.radGraph_reg.gap_proj trivial)
  vgrow [near,((Writes.mildV b.writes).one.lip hq hy).trans dq]

omit b pos small valueY in
private lemma step {f : Hy (V 4 → ℝ)} {v : Hy (V 4)}
    (m : Mild 2 l.mark f) (hy : Halo l.mark (x + D • v)) (lim : ‖v‖ ≲[ly] 1) :
    f (x + D • v) - f x - D * fderiv ℝ f x v ≲[ly] D*D := by
  have e := m.square hx hy
  simp only [add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,sq] at e
  ugrow [e,lim]

include z

lemma tangent {v : Hy (V 4)} (lim : ‖v‖ ≲[ly] 1) (tan : Ev (fderiv ℝ R.h.gap x v = 0)) :
    fderiv ℝ r.V x v ≲[ly] D := by
  have d : ‖x + D • v - x‖ ≲[ly] D := by simp only [add_sub_cancel_left,norm_smul]; ugrow [lim]
  have hy := hx.trans (fun bad => small (bad.trans d))
  have g := step hx (b.mild_gap hx z) hy lim
  have vg := b.neighbor' hx pos small valueY d (by ugrow [g,z,tan])
  have vx := (b.value hx z).trans valueY
  ugrow [step hx (Writes.mildV b.writes).low hy lim,vg,vx,pos]

omit b hx z pos small valueY in
lemma vec_bound {n : ℕ} [NeZero n] {u : Hy (V n)} {c : Hy ℝ} {B : Budget}
    (h : ∀ i : Hy (Fin n), u i ≲[B] c) : ‖u‖ ≲[B] c := by
  have e : Ev (∃ i, ‖u‖ ≤ |u i|) :=
    .of_forall (by
      intro
      obtain ⟨i, -, g⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
        Finset.univ_nonempty
      exact ⟨i,(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => g j (Finset.mem_univ _)⟩)
  obtain ⟨i,e⟩ := ev_exists.mp e
  exact .trans (.of_le (.of_forall (norm_nonneg _)) e) (h i).abs

omit pos small valueY in
lemma ray : Ev (fderiv ℝ R.h.gap x (tx 0 (SmoothBranching.angle (sp x))) = 1) := by
  have mg := (b.mild_gap hx z).of_le (j := 1) (.of_forall (by intro; decide))
  filter_upwards [b.inside hx z hx,mg.diff hx] with _ i d
  exact RadGraph.fderiv_gap_ray
    (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) i.1)) d

omit pos small valueY in
lemma spatial : ‖dp R.h.gap x‖ ≲[ly] ‖sp (dp R.h.gap x)‖ := by
  refine (dp_jet (k := 0) (((b.mild_gap hx z).of_le
    (.of_forall (by intro; decide))) hx)).val.trans ?_
  refine .trans (.of_le (.of_forall zero_le_one) ?_) (.mul_left (.const (3:ℝ)) .rfl)
  filter_upwards [b.ray hx z] with _ e
  rw [← e, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
  simp only [tx_zero, zero_mul, zero_add, tx_succ, smul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ ‖sp (dp R.h.gap x)‖ ?_).trans ?_
  · intro i _
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (((norm_le_pi_norm ..).trans (norm_le_rad _)).trans (rad_angle _).le)).trans ?_
    exact norm_le_pi_norm (sp (dp R.h.gap x)) i
  · simp

lemma normal :
    ∃ c : Hy ℝ, ‖redpole r x - c • dp R.h.gap x‖ ≲[ly] D := by
  let n : Hy (V 4) := tx 0 (SmoothBranching.angle (sp x))
  have bn : ‖n‖ ≲[ly] 1 := .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro
    simp only [n,norm_tx,norm_zero]
    exact max_le zero_le_one ((norm_le_rad _).trans (rad_angle _).le)))
  have g := b.mild_gap hx z
  have ray : Ev (fderiv ℝ R.h.gap x n = 1) := b.ray hx z
  refine ⟨fderiv ℝ r.V x n,vec_bound fun i => ?_⟩
  let e : Hy (V 4) := Pi.single i 1
  have en : ‖e‖ ≲[ly] 1 := .of_ev_eq (.of_forall (by intro; unfold e; rw [Pi.norm_single,norm_one]))
  have tan : Ev (fderiv ℝ R.h.gap x (e - fderiv ℝ R.h.gap x e • n) = 0) := by
    filter_upwards [ray] with _ h
    rw [map_sub,map_smul,h,smul_eq_mul,mul_one,sub_self]
  have de : ‖fderiv ℝ R.h.gap x e‖ ≲[ly] 1 := by
    refine .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall ((fderiv ℝ R.h.gap x).le_opNorm e))) ?_
    exact .mul_left (g.d1 hx).val en
  refine .trans (.of_ev_eq ?_) (b.tangent hx z pos small valueY (by vgrow [en,bn,de]) tan)
  exact .of_forall (by
    intro
    rw [Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl)

omit b hx z pos small valueY in
lemma axis_close {u v : Hy (V 4)} {B : Budget} {d : Hy ℝ}
    (lo : 1 ≲[B] ‖u‖) (e : ‖u-v‖ ≲[B] d) :
    axisErr u v ≲[B] d := by
  have p : axisErr u v * ‖u‖ ≲[B] d := by
    refine .trans (.of_le (.of_forall (mul_nonneg (axisErr_nonneg ..) (norm_nonneg _)))
      ?_) (.mul_left (.const 2) e)
    exact .of_forall ((mul_le_mul_of_nonneg_right (axisErr_le_dirErr ..) (norm_nonneg _)).trans
      (dirErr_le ..))
  ugrow [p,lo]

lemma slope : axisErr (redpole r x) (dp R.h.gap x) ≲[ly] D := by
  obtain ⟨c,e⟩ := b.normal hx z pos small valueY
  have lo := (Writes.redpole_unit b.writes hx).2
  have nz : Ev (c ≠ 0) := by
    refine ev_not.mpr fun hz => small (lo.trans (.trans (.of_ev_eq ?_) e))
    exact hz.mono fun h => by rw [h,zero_smul,sub_zero]
  refine .trans (.of_ev_eq ?_) (axis_close lo e)
  exact nz.mono fun nz => by
    rw [axisErr_comm,← Clef.axis_smul nz,axisErr_comm]
end

lemma y_dist (hx : Halo l.mark x) : ‖r.Y x‖ ≲[ly] ‖x-l.mark‖ := by
  refine .trans (.of_ev_eq ?_) ((Writes.mildY b.writes).one.lip .refl hx)
  exact b.writes.Y_zero.mono fun e => by rw [e, sub_zero]

lemma y_small (hx : Halo l.mark x) : ‖r.Y x‖ ≺[ly] 1 :=
  fun bad => hx (bad.trans (b.y_dist hx))

lemma locate (hx : Halo l.mark x) (z : Ev (R.h.gap x = 0)) :
    ‖x-l.mark‖ ≲[ly] ‖sp (l.U x)‖ := by
  have eq : Ev (‖switch l r x‖ = max ‖r.V x‖ ‖sp (l.U x)‖) := by
    apply Ev.of_forall
    intro
    rw [← norm_tx]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [switch]
    · simp [switch]; rfl
  have lo := ((Writes.rootedSwitch b.writes).size hx).trans (.of_ev_eq eq)
  have sq := (b.value hx z).trans
    (square_of_pow (b.y_small hx) (.of_forall (norm_nonneg _)))
  rcases (ly).total ‖r.V x‖ ‖sp (l.U x)‖ with e|e
  · exact lo.trans (.max e .rfl)
  · have lo' := (lo.trans (.max .rfl e)).trans sq
    ugrow [lo',b.y_dist hx,b.y_small hx]

end BoundTo

/-- A beam on the lifted horizon. -/
def Lift (R : Rig) (γ : Beam) : Prop :=
  ∃ v, γ.x = R.h.pt γ.time v ∧ γ.k = R.h.cov R.g γ.time v

lemma Lift.zero {R : Rig} {γ : Beam} (h : Lift R γ) (v : R.h.Valid R.g) :
    R.h.gap γ.x = 0 := by
  obtain ⟨_,x,_⟩ := h
  rw [x,v.gap_pt]

lemma Lift.axis {R : Rig} {γ : Beam} (h : Lift R γ) (v : R.h.Valid R.g) (k : V 4) :
    axisErr γ.k k = axisErr (dp R.h.gap γ.x) k := by
  obtain ⟨u,x,p⟩ := h
  rw [← Clef.axis_smul (v.facing_ne γ.time u) (dp R.h.gap γ.x)]
  rw [x,p]
  congr 1
  funext i
  simpa using! v.conormal γ.time u (Pi.single i 1)

lemma axis_bound {B : Budget} {k q r : Hy (V 4)} {d : Hy ℝ}
    (h : axisErr k q ≲[B] d) (g : axisErr q r ≲[B] d) :
    axisErr k r ≲[B] d :=
  .trans (.of_le (.of_forall (axisErr_nonneg ..)) (.of_forall (axisErr_triangle ..))) (h.add g)

structure NearHorizon (l : Hy Hinge) (r : Hy RedFuse) (R : Hy Rig) (β γ : Hy Beam) : Prop
    extends BoundTo l r R where
  spot : Halo l.mark β.x
  lift : Ev (Lift R γ)
  small : β.gap γ ≺[ly] 1

namespace NearHorizon

variable {l : Hy Hinge} {r : Hy RedFuse} {R : Hy Rig} {β γ : Hy Beam}
  (h : NearHorizon l r R β γ)

include h

lemma z : Ev (R.h.gap γ.x = 0) := by
  filter_upwards [h.lift,h.valid] with _ g v using g.zero v

omit h in
lemma diff : ‖β.x-γ.x‖ ≲[ly] β.gap γ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (Beam.pos_le_gap ..))

lemma exact_spot : Halo l.mark γ.x :=
  h.spot.trans (Halo.symm (fun bad => h.small (bad.trans diff)))

lemma locate {B : Budget} (le : ly ≤ B) {d : Hy ℝ}
    (gap : β.gap γ ≲[B] d) (labels : ‖sp (l.U β.x)‖ ≲[B] d) :
    ‖β.x-l.mark‖ ≲[B] d := by
  have dx := (diff.mono le).trans gap
  have u := (((Writes.mildU h.writes).one.lip h.exact_spot h.spot).mono le).trans dx
  have s : ‖sp (l.U β.x) - sp (l.U γ.x)‖ ≲[B] d :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le (l.U β.x - l.U γ.x)))) u
  have xl := ((h.toBoundTo.locate h.exact_spot h.z).mono le).trans
    (show ‖sp (l.U γ.x)‖ ≲[B] d by vgrow! [s,labels])
  have : ‖(β.x-γ.x) + (γ.x-l.mark)‖ ≲[B] d := by vgrow [dx,xl]
  simpa only [sub_add_sub_cancel] using this

variable {D : Hy ℝ}

lemma axisγ
    (pos : Ev (0 < D)) (s : D ≺[ly] 1)
    (y : ‖r.Y γ.x‖ ^ turf.a ≲[ly] D*D) :
    axisErr γ.k (redpole r γ.x) ≲[ly] D := by
  refine .trans (.of_ev_eq ?_) (h.slope h.exact_spot h.z pos s y)
  filter_upwards [h.valid,h.lift] with _ v g
  rw [g.axis v,axisErr_comm]

lemma axisβ {B : Budget} (le : ly ≤ B) {p : Hy (V 4)} (hp : Halo l.mark p)
    (pos : Ev (0 < D)) (s : D ≺[ly] 1)
    (y : ‖r.Y γ.x‖ ^ turf.a ≲[ly] D*D)
    {d : Hy ℝ} (bd : D ≲[B] d) (gap : β.gap γ ≲[B] d) (dist : ‖γ.x-p‖ ≲[B] d) :
    axisErr β.k (redpole r p) ≲[B] d := by
  have f : axisErr β.k γ.k ≲[B] d :=
    .trans (.of_le (.of_forall (axisErr_nonneg ..))
      (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))) gap
  refine axis_bound f (axis_bound (((h.axisγ pos s y).mono le).trans bd) ?_)
  exact BoundTo.axis_close ((Writes.redpole_unit h.writes h.exact_spot).2.mono le)
    ((((Writes.mildV h.writes).low.dp_lip hp h.exact_spot).mono le).trans dist)

omit h in
lemma spatial_transfer {k p : Hy (V 4)} (spatial : ‖p‖ ≲[ly] ‖sp p‖) (a : Clef.Axis k p) :
    ‖k‖ ≲[ly] ‖sp k‖ := by
  obtain ⟨u,s⟩ := Clef.strike k p
  let v : Hy (V 4) := Clef.weight u k p • p
  have e : Ev (‖v-k‖ = ‖k‖ * axisErr k p) :=
    s.mono fun s => by rw [← s]; exact Clef.weight_residual ..
  have f : ‖v‖ ≲[ly] ‖sp v‖ := by simp only [v, sp_smul, norm_smul]; exact .mul .rfl spatial
  have b : ‖sp v - sp k‖ ≲[ly] ‖v-k‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le (v-k)))
  vgrow! [e,f,b,a.small]

lemma space : ‖β.k‖ ≲[ly] ‖sp β.k‖ := by
  refine spatial_transfer (h.spatial h.exact_spot h.z) fun bad =>
    h.small (bad.trans (.of_le (.of_forall (axisErr_nonneg ..)) ?_))
  filter_upwards [h.lift,h.valid] with _ g v
  rw [axisErr_comm, ← g.axis v, axisErr_comm]
  exact le_add_of_nonneg_left (norm_nonneg _)

lemma weak [Scale] (ok : Scale.Ok) : Clef.Axis β.k (redpole r l.mark) := by
  let d : Hy ℝ := hh + β.gap γ + ‖γ.x-l.mark‖
  have hs : hh ≺[ly] 1 := fun bad => ok.strict (bad.mono level_le_sub)
  have s : d ≺[ly] 1 := by unfold d; ugrow [hs,h.small,h.exact_spot.small]
  have p : Ev (0 < d) := by
    filter_upwards [ok.pos] with _ p
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg p (Beam.gap_nonneg ..)) (norm_nonneg _)
  have g : Ev (0 ≤ β.gap γ) := .of_forall (Beam.gap_nonneg ..)
  have gap : β.gap γ ≲[ly] d := by unfold d; ugrow [ok.pos,g]
  have dist : ‖γ.x-l.mark‖ ≲[ly] d := by unfold d; ugrow [ok.pos,g]
  have y := (h.y_dist h.exact_spot).trans dist
  have sq := (BoundTo.square_of_pow (h.y_small h.exact_spot) (.of_forall (norm_nonneg _))).trans
    (y.mul y)
  exact fun bad => s (bad.trans (h.axisβ le_rfl .refl p s sq .rfl gap dist))

variable [Scale]

omit h in
lemma priceY (ok : Scale.Ok) {x : Hy ℝ} (pos : Ev (0 ≤ x))
    (cost : x ≲[sub] hh ^ (0.69 * δ)) :
    x ^ turf.a ≲[ly] hh ^ (0.05:ℝ) * hh ^ (0.05:ℝ) := by
  refine .of_le (pos.mono fun p => pow_nonneg p _) ?_
  have price := ok.bound_iff.mp cost (0.01*δ) (by upar) (by upar)
  have margin : Ev (0.05 + 0.05 ≤ (0.69*δ - 0.01*δ) * (turf.a : ℝ)) := by upar
  filter_upwards [ok.pos,ok.lt_one,pos,price,margin] with _ p lt xp g m
  refine (pow_le_pow_left₀ xp ((le_abs_self _).trans g) _).trans ?_
  rw [← Real.rpow_mul_natCast p.le, ← Real.rpow_add p]
  exact Real.rpow_le_rpow_of_exponent_ge p lt.le m

lemma strong (ok : Scale.Ok)
    (g : β.gap γ ≲[sub] hh ^ (0.15:ℝ))
    (y : ‖r.Y β.x‖ ≲[sub] hh ^ (0.69 * δ)) :
    ‖r.V β.x‖ ≲[sub] hh ^ (0.10:ℝ) ∧ axisErr β.k (redpole r β.x) ≲[sub] hh ^ (0.05:ℝ) := by
  have d := (diff.mono level_le_sub).trans g
  have yc : ‖r.Y γ.x‖ ≲[sub] hh ^ (0.69 * δ) := by
    have b := d.trans (ok.rpow_le (b := 0.69 * δ) (by upar))
    have e := (((Writes.mildY h.writes).one.lip h.exact_spot h.spot).mono level_le_sub).trans b
    vgrow! [y,e]
  have sq := priceY ok (.of_forall (norm_nonneg _)) yc
  constructor
  · have a := ((h.value h.exact_spot h.z).trans sq).mono level_le_sub
    have b := d.trans (ok.rpow_le (b := 0.10) (.of_forall (by norm_num)))
    have e := (((Writes.mildV h.writes).one.lip h.exact_spot h.spot).mono level_le_sub).trans b
    have p : Ev (hh ^ (0.05:ℝ) * hh ^ (0.05:ℝ) = hh ^ (0.10:ℝ)) :=
      ok.pos.mono fun p => by rw [← Real.rpow_add p]; norm_num
    vgrow! [a,e,p]
  · have rel := ok.rpow_le (a := 0.15) (b := 0.05) (.of_forall (by norm_num))
    refine h.axisβ level_le_sub h.spot (ok.rpow_pos _) ?_ sq .rfl (g.trans rel) ?_
    · exact fun bad => ok.strict_rpow (.const _) (.of_forall (by norm_num))
        (bad.mono level_le_sub)
    · simpa only [norm_sub_rev] using d.trans rel

end NearHorizon

/-! ## Posed beams and write marks -/

open Code Ribbons Geo

variable [Device] [Built] [Bench] [Stock] [Annual] [Colors] [Ribbons]
  [Drum] [Badges]

/-- Estimates at a write. -/
class PoseOK : Prop where
  weak [Scale] {g : Hy Gate} {i : Hy ℤ} {β : Hy Beam} :
    StampOn .write g i → Mic 0 (mark g i) β.x → Horizon β →
    Clef.Axis β.k (redpole (red g i) (mark g i))
  space [Scale] {g : Hy Gate} {i : Hy ℤ} {β : Hy Beam} :
    StampOn .write g i → Mic 0 (mark g i) β.x → Seen β → ‖β.k‖ ≲[ly] ‖sp β.k‖
  strong [Scale] {g : Hy Gate} {i : Hy ℤ} {β : Hy Beam} :
    StampOn .write g i → Mic 0 (mark g i) β.x → Seen β →
    ‖(red g i).Y β.x‖ ≲[sub] hh ^ (0.69 * δ) →
    ‖(red g i).V β.x‖ ≲[sub] hh ^ (0.10 : ℝ) ∧
      axisErr β.k (redpole (red g i) β.x) ≲[sub] hh ^ (0.05 : ℝ)
  locate [Scale] {g : Hy Gate} {i : Hy ℤ} {β : Hy Beam} {d : Hy ℝ} :
    StampOn .write g i → Mic 0 (mark g i) β.x → Seen β →
    hh ^ (0.15 : ℝ) ≲[sub] d → ‖sp ((hinge g i).U β.x)‖ ≲[sub] d →
    ‖β.x-mark g i‖ ≲[sub] d

open EAlg

omit [Built] [Bench] [Stock] [Annual] [Colors] [Ribbons] [Badges] in
lemma air_temp [Scale] [DeviceOK] [DrumOK] [CbLow] (x : Hy (V 4)) (hx : InCh x) :
    Clef.Temp (Clef.air x) := by
  have h := ValidN.zero.atZ hx
  have w : Warm WJ.GoodA (Reduced.psym (Z 0 x)) :=
    h.firm.good.image (.const _) (.of_forall fun _ hy =>
      ⟨hy.goodA,(Reduced.psym_cd (n := 0) contDiffAt_id hy).continuousAt⟩)
  exact w.congr (h.lc_eq.mono fun e => congrArg Prod.fst e.symm)

variable [DeviceOK] [StampOK]

section
attribute [local instance] Clef.kit

theorem eventKitOK [BuiltOK] [PermitAPI] [GatePermitAPI]
    [DrumOK] [CbLow] [Program] [RibbonsOK] [PoseOK] :
    EventKitOK :=
  Clef.kit_sound (tuned air_temp (fun _ _ _ => PoseOK.weak))
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.PlayOptic.eventKitOK

variable [Scope] [Venue] [Display]

def cart : Hy (ℤ → Rig) := fun i =>
  Rig.ofShow (view (ticket (cal.label i)) turf).toShow

section
variable [PoseAPI] (ready : ∀ [Scale] {g : Hy Gate} {i : Hy ℤ},
  StampOn .write g i → BoundTo (hinge g i) (red g i) (cart i))
  [Scale] {g : Hy Gate} {i : Hy ℤ} {β : Hy Beam}
  (t : StampOn .write g i) (hx : Mic 0 (mark g i) β.x)
include t hx

omit [Bench] [Stock] [Annual] [Colors] [Drum] [Badges] [Scope] [Venue] [Display] [PoseAPI] in
private lemma alive : Alive β.time := aliveYear_iff_alive.mp
  (t.alive.congr_cycle ((t.here hx.time).mono Eq.symm))

include ready

omit [Drum] [Badges] [DeviceOK] [PoseAPI] in
private lemma near (gap : β.gap (posed β) ≺[ly] 1) :
    NearHorizon (hinge g i) (red g i) (cart i) β (posed β) where
  toBoundTo := ready t
  spot := hx.tiny
  lift := by
    have e : Ev (cal.cycle β.time = i) := t.here hx.time
    filter_upwards [e] with _ e
    rw [posed, e]
    exact ⟨_, rfl, rfl⟩
  small := gap

private lemma near_seen (h : Seen β) :
    NearHorizon (hinge g i) (red g i) (cart i) β (posed β) ∧
      β.gap (posed β) ≲[sub] hh ^ (0.15 : ℝ) := by
  have gap := PoseAPI.proximity (alive t hx) h
  refine ⟨near ready t hx fun bad => ?_, gap⟩
  exact t.ok.strict_rpow (.const _) (.of_forall (by norm_num)) ((bad.mono level_le_sub).trans gap)
end

lemma poseOK_of [PoseAPI]
    (ready : ∀ [Scale] {g : Hy Gate} {i : Hy ℤ},
      StampOn .write g i → BoundTo (hinge g i) (red g i) (cart i)) :
    PoseOK where
  weak t hx h := (near ready t hx ((PoseAPI.criterion (alive t hx)).mp h).2).weak t.ok
  space t hx h := (near_seen ready t hx h).1.space
  strong t hx h :=
    let p := near_seen ready t hx h
    p.1.strong t.ok p.2
  locate t hx h e :=
    let p := near_seen ready t hx h
    p.1.locate level_le_sub (p.2.trans e)

variable [SiteCore] [HeaderFace] [HeaderStrong] [Sheet.ZoomGentleAPI]
  [SiteData] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]
  [CoreSeed] [Fork] [CoreSeedOK] [Program] [Channel] [ChannelOK] [TransmissionChannel]
  [AnnualOK] [ColorsTrace] [RibbonsOK] [PoseAPI]

theorem poseOK : PoseOK := by
  apply poseOK_of
  intro _ g i t
  have tiny := t.alive.plate.live.tiny
  have aligned : Ev ((red g i).Aligned turf.a (cart i).rates
      (Colors.chart turf (ticket (cal.label i))) (mark g i)) := by
    filter_upwards [RibbonsOK.clean_mark, PlayHinge.writes t, ColorsTrace.aligned tiny] with _ e w a
    rw [e]
    exact a g w i
  exact {
    tame := Rig.ticket_tame tiny
    writes := PlayHinge.writing t
    center := aligned.mono fun a => a.center
    pure t := aligned.mono fun a => a.pure t
    zero t := aligned.mono fun a => a.Y_zero t
    rate t := aligned.mono fun a => a.Y_rate t }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.PlayOptic.poseOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayOptic
