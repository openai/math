module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Lambda
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

/-!
# Focusing on the optical frame

As ε → 0⁺, radial mass in a tile in the frame
`r, y = (r − u) / ε` is asymptotic to ε^m times a constant
times band mass.
-/

def botRad (b : Band d) : ℝ := -edge b.toFoot (-Axis.radial)
def topRad (b : Band d) : ℝ := edge b.toFoot Axis.radial

lemma botRad_pos (b : Band d) : 0 < botRad b := neg_pos.mpr (edge_pos b)

lemma band_rad {b : Band d} {x} (hx : x ∈ b.pts) :
    botRad b ≤ x.1 ∧ x.1 ≤ topRad b :=
  ⟨neg_le.mp (by simpa using le_edge hx (-Axis.radial)), le_edge hx Axis.radial⟩

/-- Polytope in frame coordinates. -/
structure Tile (d : Type) [Fintype d] extends Band d where
  cell : Frame d → Cell d
  tent_cell (e x) : tent (cell e) x ↔ e.coord x ∈ pts

def tileMass (e : Frame d) (b : Tile d) : ℝ :=
  Market.rmass (region 0 (b.cell e))

variable {e : Frame d} {b : Tile d} {x : Plane d} {a ε : ℝ}

lemma Tile.mem (hx : x ∈ region a (b.cell e)) : e.coord x ∈ b.pts :=
  (b.tent_cell e x).mp (tent_region hx)

lemma Tile.rad (hx : x ∈ region a (b.cell e)) :
    botRad b.toBand ≤ x.1 ∧ x.1 ≤ topRad b.toBand := by simpa using band_rad (mem hx)

lemma tile_floor (ha : a < botRad b.toBand) :
    region a (b.cell e) = region 0 (b.cell e) :=
  Set.Subset.antisymm (fun _ hx => ⟨(botRad_pos _).trans_le (Tile.rad hx).1,hx.2⟩)
    (fun _ hx => ⟨ha.trans_le (Tile.rad hx).1,hx.2⟩)

lemma region_tile_ae :
    region 0 (b.cell e) =ᵐ[volume] (e.coord ⁻¹' b.pts) := by
  filter_upwards [ae_ball_iff (b.cell e).countable_toSet |>.mpr
    (fun C _ => C.u.ae_ne C.b)] with x hx
  apply propext
  refine ⟨Tile.mem,fun h => ⟨?_, fun C hc =>
    lt_of_le_of_ne ((b.tent_cell e x).mpr h C hc) (hx C hc)⟩⟩
  simpa using b.pos (e.coord x) h

def bend (ε : ℝ) (x : Plane d) : Plane d :=
  (x.1, (fun _ => x.1) + (-ε) • x.2)

omit [Fintype d] in
@[simp] theorem bend_fst : (bend ε x).1 = x.1 := rfl

omit [Fintype d] in
@[fun_prop] theorem continuous_bend :
    Continuous (fun x : ℝ × Plane d => bend x.1 x.2) := by unfold bend; fun_prop

def lens (ε : ℝ) : Frame d :=
  if he : 0 < ε then
    { coord := {
        toFun x := (x.1, fun i => (x.1 - x.2 i) / ε)
        invFun := bend ε
        left_inv x := by ext <;> simp [bend, mul_div_cancel₀ _ he.ne']
        right_inv x := by ext <;> simp [bend, he.ne']
        map_add' x y := by ext <;> simp; ring
        map_smul' c x := by ext <;> simp; ring }
      fst := fun _ => rfl }
  else ⟨LinearEquiv.refl ℝ _,fun _ => rfl⟩

omit [Fintype d] in section

lemma lens_val (he : 0 < ε) (x : Plane d) (j : d) :
    ((lens ε).coord x).2 j = (x.1 - x.2 j) / ε := by rw [lens,_root_.dite_eq_left he]; rfl

lemma lens_bend (he : 0 < ε) (x : Plane d) :
    (lens ε).coord (bend ε x) = x := by ext <;> simp [lens_val he,bend,he.ne']

end

theorem bend_map (he : 0 < ε) :
    (volume : Measure (Plane d)).map (bend ε) =
      ENNReal.ofReal ((ε^Fintype.card d)⁻¹) • volume := by
  let c := Real.toNNReal ((ε^Fintype.card d)⁻¹)
  calc
    _ = volume.prod (c • volume) := by
      refine (MeasurePreserving.skew_product
        (g := fun r : ℝ => fun x : d → ℝ => (fun _ => r) + (-ε) • x)
        (MeasurePreserving.id volume)
        (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun r => ?_)).map_eq
      rw [show (fun x : d → ℝ => (fun _ => r) + (-ε) • x) =
        ((fun _ => r) + ·) ∘ (fun x => (-ε) • x) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_addHaar_smul _ (neg_ne_zero.mpr he.ne'),
        Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
      simp [abs_of_pos he]
      rfl
    _ = _ := by
      apply Measure.prod_eq
      intro s t _ _
      rw [Measure.smul_apply, Measure.volume_eq_prod, Measure.prod_prod,
        Measure.smul_apply, smul_eq_mul,mul_left_comm]
      rfl

def beam (b : Tile d) (ε : ℝ) : ℝ :=
  ∫ x in b.pts, density (bend ε x) * x.1

theorem beam_eq (he : 0 < ε) :
    beam b ε = tileMass (lens ε) b / ε ^ Fintype.card d := by
  have hs : MeasurableSet ((lens ε).coord ⁻¹' b.pts) :=
    b.meas.preimage (lens ε).coord.toContinuousLinearEquiv.continuous.measurable
  let f := ((lens ε).coord ⁻¹' b.pts).indicator (fun x => density x * x.1)
  calc
    _ = ∫ x, f x ∂volume.map (bend ε) := by
      rw [integral_map (by fun_prop)
        ((Measurable.indicator (by fun_prop) hs).aestronglyMeasurable),
        beam, ← integral_indicator b.meas]
      simp [Set.indicator,lens_bend he]
    _ = _ := by
      rw [bend_map he,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul,tileMass,Market.rmass,setIntegral_lam (measurable_region ..),
        setIntegral_congr_set region_tile_ae, ← integral_indicator hs, div_eq_inv_mul]

theorem beam_tendsto : Tendsto (beam b) (𝓝[>] 0) (𝓝 (beam b 0)) := by
  let m := Fintype.card d + 2
  have bp := botRad_pos b.toBand
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => (botRad b.toBand^m)⁻¹ * topRad b.toBand)
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (integrableOn_const b.compact.measure_lt_top.ne) ?_
  · filter_upwards with e
    filter_upwards [ae_restrict_mem b.meas] with x hx
    have h : botRad b.toBand ≤ radius (bend e x) :=
      (band_rad hx).1.trans ((le_abs_self _).trans (fst_le_radius (bend e x)))
    have xp := b.pos x hx
    rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg _) xp.le), density_radius]
    exact mul_le_mul (inv_anti₀ (pow_pos bp m) (by gcongr))
      (band_rad hx).2 xp.le (by positivity)
  · filter_upwards [ae_restrict_mem b.meas] with x hx
    have rp : 0 < radius (bend 0 x) :=
      (b.pos x hx).trans_le ((le_abs_self _).trans (fst_le_radius (bend 0 x)))
    simp only [density_radius]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)

def optical (d : Type) [Fintype d] : ℝ := density ((1,fun _ => 1) : Plane d)

theorem optical_pos : 0 < optical d := by
  simp only [optical,density]
  positivity

theorem density_bend_zero (hx : 0 < x.1) :
    density (bend 0 x) * x.1 =
      optical d * x.1 ^ (-((Fintype.card d : ℤ) + 1)) := by
  rw [show bend 0 x = x.1 • ((1,fun _ => 1) : Plane d) by ext <;> simp [bend],
    optical,density_radius,density_radius,radius_smul hx.le,mul_pow,
    mul_inv,zpow_neg,← Int.natCast_succ,zpow_natCast]
  rw [pow_succ x.1,mul_inv]
  simp only [Nat.succ_eq_add_one]
  linear_combination (radius ((1,fun _ => 1) : Plane d) ^ (Fintype.card d + 2))⁻¹ *
    (x.1 ^ (Fintype.card d + 1))⁻¹ * inv_mul_cancel₀ hx.ne'

theorem beam_zero : beam b 0 = optical d * b.mass := by
  rw [beam,Band.mass, ← integral_const_mul]
  exact setIntegral_congr_fun b.meas fun x hx => density_bend_zero (b.pos x hx)

/-- Focusing limit. -/
theorem tileMass_limit (b : Tile d) :
    Tendsto (fun ε => tileMass (lens ε) b / ε ^ Fintype.card d)
      (𝓝[>] 0) (𝓝 (optical d * b.mass)) := by
  rw [← beam_zero]
  exact beam_tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ he => beam_eq he)

/-! ## Smaller tiles -/

def mini (e : Frame d) (b : Tile d) (L : ℝ) : Cell d :=
  (b.cell e).image fun C => ⟨C.u,C.b/L⟩

variable {L : ℝ}

theorem mem_mini (hl : 0 < L) :
    x ∈ region a (mini e b L) ↔ L • x ∈ region (a*L) (b.cell e) := by
  simp [mini,mem_region,mul_comm L, lt_div_iff₀ hl, hl]

theorem mini_mass (hl : 0 < L) (ha : a < botRad b.toBand / L) :
    Market.rmass (region a (mini e b L)) = tileMass e b := by
  rw [tileMass, ← tile_floor ((lt_div_iff₀ hl).mp ha)]
  exact rmass_scale hl (measurable_region ..) (measurable_region ..)
    (fun _ => (mem_mini hl).symm)

theorem mini_rad (hl : 0 < L) (hx : x ∈ region a (mini e b L)) :
    x.1 ≤ topRad b.toBand / L :=
  (le_div_iff₀' hl).mpr (Tile.rad ((mem_mini hl).mp hx)).2

/-! ## Enlarging test targets -/

lemma mass_mono {c c' : Band d} (h : c ≤ c') : c.mass ≤ c'.mass :=
  setIntegral_mono_set c'.integ ((ae_restrict_mem c'.meas).mono (fun _ hx =>
    zpow_nonneg (c'.pos _ hx).le _)) (Eventually.of_forall (fun _ hx => h hx))

def swell (w : Window d) (c : Band d) (r : ℝ) : Band d :=
  if hr : r < botRad c then {
    pts := w.outer c.toFoot r
    convex := w.outer_convex ..
    compact := w.outer_compact ..
    pos := by
      intro x hx
      have := hx w.radial.flip
      simp at this
      unfold botRad at hr
      linarith
  } else c

variable {c : Band d} {w w' : Window d} {r r' : ℝ}

lemma pts_swell (hr : r < botRad c) :
    (swell w c r).pts = w.outer c.toFoot r := by simp [swell,hr]

lemma swell_ge (hp : 0 ≤ r) : c ≤ swell w c r := by
  intro x hx
  unfold swell
  split
  · exact fun i => le_add_of_le_of_nonneg (le_edge hx i.val) hp
  · exact hx

lemma swell_mono (hr : r < botRad c) (hw : w ≤ w') (hle : r' ≤ r) :
    swell w' c r' ≤ swell w c r := by
  change (swell ..).pts ⊆ (swell ..).pts
  rw [pts_swell hr, pts_swell (hle.trans_lt hr)]
  exact Window.outer_mono hw hle

lemma swell_lim (c : Band d) :
    Tendsto (fun p : Window d × ℝ => (swell p.1 c p.2).mass)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 c.mass) := by
  obtain ⟨f,hf,e⟩ := c.compact.isClosed.isGδ.eq_iInter_nat
  have one (n) : ∃ w r, 0 < r ∧ r < botRad c ∧ (swell w c r).pts ⊆ f n := by
    obtain ⟨w,r,hp,hw⟩ := Window.capture (hf n) (s := c.toFoot) (t := c.toFoot) (by
      rw [Set.inter_self,e]; exact Set.iInter_subset f n)
    obtain ⟨s,hsp,hs⟩ := exists_between (lt_min hp (botRad_pos c))
    obtain ⟨hsr,hsb⟩ := lt_min_iff.mp hs
    refine ⟨w,s,hsp,hsb,?_⟩
    rw [Set.inter_self] at hw
    rw [pts_swell hsb]
    exact (Window.outer_mono le_rfl hsr.le).trans hw
  choose w r hp hr hw using one
  let W (n) := (Finset.Iic n).sup w
  let R (n) := (Finset.Iic n).inf' Finset.nonempty_Iic r
  let g n := swell (W n) c (R n)
  have rp (n) : 0 < R n := (Finset.lt_inf'_iff _).mpr fun i _ => hp i
  have rs (n) : R n ≤ r n := Finset.inf'_le _ (by simp)
  have small (n) := (rs n).trans_lt (hr n)
  have big (n) : c ≤ g n := swell_ge (rp n).le
  have e' : c.pts = ⋂ n, (g n).pts := by
    refine Set.Subset.antisymm (Set.subset_iInter fun n => big n) ?_
    rw [e]
    refine Set.iInter_mono (fun n => Set.Subset.trans ?_ (hw n))
    exact swell_mono (hr n) (Finset.le_sup (f := w) (by simp)) (rs n)
  have gm : Antitone g := by
    intro i j h
    have hs := Finset.Iic_subset_Iic.mpr h
    exact swell_mono (small i) (Finset.sup_mono hs) (Finset.inf'_mono r hs _)
  have h := Band.mass_iInter e' gm
  apply tendsto_order.2
  constructor
  · intro s hs
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
    exact hs.trans_le (mass_mono (swell_ge (le_of_lt hp)))
  intro s hs
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hs)).exists
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (W n)),
    tendsto_snd.eventually (Ioo_mem_nhdsGT (rp n))] with p hw hr
  exact lt_of_le_of_lt (mass_mono (swell_mono (small n) hw hr.2.le)) hn

def carried (J q : ℕ) (c : Band d) : Band d where
  pts := (· - (q : ℝ) • drift J) ⁻¹' c.pts
  convex := by
    simp only [sub_eq_add_neg]
    exact c.convex.translate_preimage_left _
  compact := (Homeomorph.subRight _).isCompact_preimage.mpr c.compact
  pos x hx := by simpa using c.pos (x-_) hx

lemma carried_mass (J q : ℕ) (c : Band d) : (carried J q c).mass = c.mass := by
  have : Measure.IsAddHaarMeasure (volume : Measure (PacketSpace d)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure (volume.prod volume : Measure (PacketSpace d)))
  have := (measurePreserving_sub_right volume ((q : ℝ) • (drift J : PacketSpace d))).setIntegral_preimage_emb
    (MeasurableEquiv.subRight _).measurableEmbedding Band.weight c.pts
  simpa [Band.mass,carried,Band.weight] using this

/-- Tile to buy for test target. -/
def payZone (J q : ℕ) (w : Window d) (c : Band d) (hr : r < botRad c) : Tile d where
  toBand := carried J q (swell w c r)
  cell e := target w e J q r c.toFoot
  tent_cell e x := by rw [tent_target]; simp [carried,pts_swell hr]

/-- Raw tile for input. -/
def rawZone (w : Window d) (c : Band d) : Tile d where
  toBand := swell w c 0
  cell e := target w e 0 0 0 c.toFoot
  tent_cell e x := by rw [tent_target,pts_swell (botRad_pos c)]; simp

variable {P : Shifts d}

/-- Choice of test enlargement, simultaneously choosing objective
slope as 1+r. -/
structure Plan (p : Test P) (J q : ℕ) (r : ℝ) where
  pos : 0 < r
  small : r < 1
  w : Window d
  test : Fin p.m → Tile d
  eq (j e) : target w e J q r (p.dst j).toFoot = (test j).cell e
  net : ∑ j, (test j).mass < (1-r) * ∑ i, (p.src i).mass

theorem make_plan (p : Test P) (J q : ℕ) :
    ∃ r, 0 < r ∧ ∀ u, ∃ pl : Plan p J q r, u ≤ pl.w := by
  let L : Filter (Window d × ℝ) := atTop ×ˢ 𝓝[>] 0
  have h : Tendsto Prod.snd L (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun x => (1-x.2) * ∑ i, (p.src i).mass)
      L (𝓝 (∑ i, (p.src i).mass)) := by
    simpa using (h.const_sub 1).mul_const (∑ i, (p.src i).mass)
  have hn := (tendsto_finsetSum Finset.univ
    (fun j _ => swell_lim (p.dst j))).eventually_lt ht p.net
  have hs : ∀ᶠ x in L, ∀ j, x.2 < botRad (p.dst j) :=
    eventually_all.mpr (fun _ => h.eventually (gt_mem_nhds (botRad_pos _)))
  obtain ⟨⟨w,r⟩,hn,hs,hp,h1⟩ := (hn.and (hs.and
    (tendsto_snd.eventually (Ioo_mem_nhdsGT zero_lt_one)))).exists
  refine ⟨r,hp,fun u => ⟨⟨hp,h1,w ⊔ u,fun j => payZone J q (w ⊔ u) _ (hs j),
    fun _ _ => rfl,?_⟩,le_sup_right⟩⟩
  simp only [payZone,carried_mass]
  exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ =>
    mass_mono (swell_mono (hs j) le_sup_left le_rfl)) hn

theorem Plan.focus {p : Test P} {J q : ℕ} (pl : Plan p J q r)
    {I : Type*} [Fintype I] {b : I → Tile d}
    (hm : ∑ i, (p.src i).mass ≤ ∑ i, (b i).mass) :
    ∀ᶠ ε in 𝓝[>] 0, ∑ j, tileMass (lens ε) (pl.test j) <
      (1-r) * ∑ i, tileMass (lens ε) (b i) := by
  have h := (tendsto_finsetSum Finset.univ (fun j _ => tileMass_limit (pl.test j))).eventually_lt
    ((tendsto_finsetSum Finset.univ (fun i _ => tileMass_limit (b i))).const_mul (1-r))
    (by
      rw [← Finset.mul_sum,← Finset.mul_sum,mul_left_comm (1-r)]
      exact mul_lt_mul_of_pos_left (pl.net.trans_le
        (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr pl.small.le))) optical_pos)
  filter_upwards [h,self_mem_nhdsWithin] with ε h he
  change 0 < ε at he
  simp only [← Finset.sum_div,mul_div_assoc'] at h
  exact (div_lt_div_iff_of_pos_right (by positivity)).mp h

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
