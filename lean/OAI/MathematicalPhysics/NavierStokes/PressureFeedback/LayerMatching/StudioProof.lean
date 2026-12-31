module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PathStudio
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Slot
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Panel
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VerificationOfFullPathDepthClocks
import OAI.Analysis.AsymptoticField.Thicken
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LayerMatching
open Analysis.AsymptoticField PressureFeedback LaunchLabels Cadence WindingPlacement

section Warranty
open LaunchDepth WaveMatch SupplementaryPaths Set Real Topology Filter
open scoped FastCol Matrix

section
variable [Scale] [a : Params] [Separated a] {c : LaunchDepth.Track} {W ε : ℝ}

lemma cost_bound (t : Timed c W ε) : cost c ≤ exp (a.B 280) := by
  refine max_le ?_ ?_
  · have pos := (exp_pos _).trans_le t.mesh_min
    exact (pow_le_pow_left₀ pos.le t.mesh _).trans (by tfast)
  · exact (inv_anti₀ (exp_pos _) t.wide.le).trans (by tfast)

variable [LaunchLabels.Address] {R : ℕ → ℝ} {G : Placement}
  {S : ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3}
open PressureFeedback.LaunchLabels.Address (disk)

/-- Gate placement horizontal column bound from the launch jet. -/
lemma column (t : Timed c W ε) (r : Route c R G S) (one : 1 < cost c)
    (op : IsOpen disk) {i} (hi : i ≤ c.m)
    {x} (hx : x ∈ disk) (v : AsymptoticVector3)
      (vz : v 2 = 0) (hv : ‖v‖ ≤ R i / tariff) :
    ‖jacobianWithin univ (G i) x *ᵥ v‖ ≤ (cost c)⁻¹ ^ 8 := by
  let s := c.start i
  have hs : s ∈ (Track.shortBand c) i :=
    subset_thicken (exp_pos _) ⟨le_rfl, (t.laws.start_lt hi).le⟩
  have e : S i s =ᶠ[𝓝 x] G i :=
    (r.before hi collar_self).eventuallyEq_of_mem
      (op.mem_nhds hx)
  have q := (r.shortPane hi).at' hs
  have j := q.jet hx
  have pos := zero_lt_one.trans one
  let b := Geo.rod (cost c ^ 8)
  have bn : ‖b‖ = cost c ^ 8 := Geo.norm_rod (by positivity)
  have bw : ‖b‖ / tariff ≤ spaceW := by
    rw [bn]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ pos.le (cost_bound t) _)
      (exp_pos _).le).trans (by tfast)
  have m : (0, b • v) ∈ widePanel (R i) := by
    refine ⟨by simpa using (exp_pos _).le,
      (norm_hor_le _).trans ?_, ?_⟩
    · rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_
      rw [mul_div_assoc', mul_comm ‖b‖, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left bw (zero_le_one.trans q.depth)
    · simp only [Pi.smul_apply, vz, smul_zero, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (exp_pos _).le
  have h : ‖jacobianWithin univ (S i s) x *ᵥ (b • v)‖ ≤ 1 :=
    (congrArg norm (MovingDomain.frame_mulVec j.reg _)).trans_le (j.cd m).norm
  rw [Matrix.mulVec_smul, norm_smul, bn, jacobianWithin_congr e] at h
  rw [inv_pow, ← one_div]
  exact (le_div_iff₀' (by positivity)).mpr h

lemma tested (t : Timed c W ε) (r : Route c R G S)
    (co : Concord c) (op : IsOpen disk)
    (Ω : Set AsymptoticVector3) (sub : Ω ⊆ disk)
    (read : ∀ i, i ≤ c.m → addr ≤ R i → ∃ z, Reading c R G Ω i z) :
    Tested c R G Ω where
  toConcord := co
  fee := (pow_le_pow_left₀ (zero_le_one.trans co.cost_gt.le) (cost_bound t) _).trans (by tfast)
  column hi _ hx := LayerMatching.column t r co.cost_gt op hi (sub hx)
  pairs {i} hi ha := by
    obtain ⟨z, hz⟩ := read (i+1) hi ha
    refine ⟨z, hz.zones, fun _ => hz.works, fun b x h => ⟨hz.strip b h, (hz.post b h).symm, ?_⟩⟩
    have hx : x ∈ Ω := by
      rw [← hz.zones]
      cases b
      · exact .inl h
      · exact .inr h
    rw [via, hz.post b h]
    exact (r.step hi (sub hx)).symm

end

public theorem warranty :
    WStep (AddressOK GridOK Ready₁ Ready₂ Readout₁ Readout₂ WaveMatch.Both)
      (: SupplementaryPaths.Warranty) := by
  filter_upwards [eventually_isSeparated]
  intros
  have o := AddressOK.region.isOpen
  exact {
    one := LayerMatching.tested GridOK.timed₁ Ready₁.route Both.one o _ .rfl
      (fun _ i h => ⟨_, Readout₁.reading i h⟩)
    two := LayerMatching.tested GridOK.timed₂ Ready₂.route Both.two o _ inter_subset_left
      (fun _ i _ => ⟨_, Readout₂.reading i⟩)
  }

end Warranty

namespace Studio
open Analysis.AsymptoticField.MovingDomain hiding disk
open Set LaunchDepth Filter Real
open PressureFeedback.LaunchLabels.Address (disk)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section Costs
variable [a : Params] [Separated a] {d p : ℝ}

omit [Scale] [Separated a] in
lemma dominates (y : Pays d p) (pays : a.B 303 ≤ p) : exp p ≤ d := by
  have pos : 0 ≤ p := (a.B_pos _).le.trans pays
  exact (exp_le_exp.mpr (le_mul_of_one_le_left pos (by norm_num))).trans y.le

lemma costs {z} (f : Price z) : z.Costs := by
  have pa := exp_le_exp.mp (f.lower.trans f.upper)
  have pos : 0 < z.p := (a.B_pos _).trans_le pa
  have size := dominates f.pays pa
  have hd := f.upper.trans size
  have ah : SupplementaryPaths.addr ≤ z.H := le_trans (by tfast) f.lower
  have one : 1 ≤ z.d := (one_le_exp_iff.mpr pos.le).trans size
  refine ⟨ah.trans hd, ah, f.g.symm ▸ a.B_pos _, pos, hd.trans (le_self_pow₀ one (by decide)),
    f.upper, ?_, f.inset⟩

  rw [le_div_iff₀ (exp_pos _), ← exp_nat_mul, ← exp_add]
  refine le_trans (exp_le_exp.mpr ?_) f.pays.le
  have : a.B 294 ≤ z.p := le_trans (by tfast) pa
  norm_num
  linarith only [this, pos]
end Costs

/-- Margin for growing cores by the studio box. -/
structure Margin (Ω box : Set AsymptoticVector3) : Prop where
  op : OpenRep Ω
  zero : 0 ∈ box
  plus {x y} : x ∈ box → y ∈ box → x+y ∈ box
  padded : ∃ T, MovingDomain.Inset T box ∧ ∀ x ∈ Ω, ∀ y ∈ T, x+y ∈ Ω

lemma Margin.stable {Ω box} (m : Studio.Margin Ω box)
    {x y} (hx : x ∈ Ω) (hy : y ∈ box) : x+y ∈ Ω := by
  obtain ⟨_, i, f⟩ := m.padded
  exact f x hx y (i.sub hy)

open scoped Pointwise in
lemma Margin.core {s : Studio} (m : Studio.Margin s.Ω s.box)
    {K} (i : MovingDomain.Inset s.Ω K) : s.Core (s.grow K) where
  inset := by
    obtain ⟨T, left, right⟩ := m.padded
    refine ((i.prod left).image (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)).mono ?_ ?_
    · rintro _ ⟨x, h, rfl⟩
      exact right x.1 h.1 x.2 h.2
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  stable := by
    rintro _ y ⟨x, hx, z, hz, rfl⟩ hy
    exact ⟨x, hx, z+y, m.plus hz hy, (add_assoc ..).symm⟩

lemma inset_window {h v H V} (a : h < H) (b : v < V) :
    MovingDomain.Inset (window H V) (window h v) := by
  obtain ⟨J, k, j, s⟩ := exists_kSet_between_balls (0 : AsymptoticVector2) a
  obtain ⟨K, l, m, t⟩ := exists_kSet_between_balls (0 : 𝓡) b
  refine ⟨pair3 '' (J ×ˢ K), (k.prod l).image ?_, ?_, ?_⟩
  · exact NearlyInternalOn.id.clm pair3.toContinuousLinearMap
  · rintro x ⟨y, z⟩
    exact ⟨pair3.symm x, ⟨j (by simpa using y), m (by simpa using z)⟩, pair3.apply_symm_apply _⟩
  · rintro _ ⟨p, ⟨y, z⟩, rfl⟩
    exact ⟨le_of_lt (by simpa using s y), le_of_lt (by simpa using t z)⟩

lemma margin {Ω : Set AsymptoticVector3} (op : OpenRep Ω)
    {h v H V} (ph : 0 < h) (pv : 0 < v) (hw : h < H) (vw : v < V)
    (ok : ∀ x ∈ Ω, ∀ y ∈ window H V, x+y ∈ Ω) :
    Studio.Margin Ω (window h v) where
  op := op
  zero := window_zero ph.le pv.le
  plus := window_add
  padded := ⟨_, inset_window hw vw, ok⟩

/-! ## On a band -/

variable [a : Params]

/-- Include k, the gear for which we have the original pane on U. -/
inductive Piece (c : LaunchDepth.Track) (i : ℕ) : ℕ → Set 𝓡 → Prop
  | short : i ≤ c.m → Piece c i i (Track.shortBand c i)
  | pair : i < c.m → Piece c i (i+1) (Track.pairBand c i)

lemma Band.piece {s : Studio} {i U} (w : s.Band i U) : ∃ k, Piece s.c i k U := by
  rcases w with (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨_, .short h⟩
  · exact ⟨_, .pair h⟩

namespace Piece
variable {c : LaunchDepth.Track} {i k : ℕ} {U : Set 𝓡} (u : Piece c i k U) {W ε : ℝ}
include u

lemma le : i ≤ c.m := by
  cases u with
  | short h => exact h
  | pair h => exact h.le

lemma interval :
    U = thicken collar (Icc (c.start i) (c.gate k)) := by cases u <;> rfl

lemma op : OpenRep U := u.interval ▸ openRep_thicken_Icc (exp_pos _) _ _

lemma ord : U.OrdConnected := u.interval ▸ ordConnected_thicken ordConnected_Icc

lemma start (t : Timed c W ε) : c.start i ∈ U := by
  have h := t.laws.start_lt u.le
  rw [u.interval]
  refine subset_thicken (exp_pos _) ⟨le_rfl, h.le.trans ?_⟩
  cases u with
  | short => exact le_rfl
  | pair hi => exact (t.laws.gate_lt (Nat.lt_succ_self _) hi).le

lemma early (r : (Track.Routing c) W ε) (s : Seasons c) :
    U ⊆ Ioo 0.28 0.31 := by
  have hk : k ≤ c.m := by cases u <;> assumption
  have e : U = (Track.path c) i ∩ (Track.toGate c) k := by
    cases u with
    | short h => exact r.short h
    | pair h => exact r.pair h
  exact fun _ x => ⟨s.margin u.le (e.subset x).1,
    s.before (r.to_mono hk le_rfl (e.subset x).2)⟩

lemma pane [Address] {R G F} (f : Route c R G F) :
    Pane (fun _ => R k) U (F i) (Track.play c i).cmd := by
  cases u with
  | short h => exact f.shortPane h
  | pair h => exact f.pairPane h

lemma gear [Separated a] {R} (g : Gearing c R) (t : Timed c W ε) :
    R k ≤ R i ∧ R i ≤ R k * exp (a.S 250) := by
  rw [mul_comm]
  cases u with
  | short => exact ⟨le_rfl, le_buckle_mul (g.one_le _)⟩
  | pair h => exact ⟨g.anti (Nat.le_succ _), g.priceStep t h⟩

lemma stable [Separated a] {x y : 𝓡} (hx : x ∈ U) (hy : ‖y‖ ≤ exp (-a.S 209.5)) :
    x+y ∈ U := by
  rw [u.interval] at hx ⊢
  apply mem_thicken_of_close hx
  rw [add_sub_cancel_left]
  exact hy.trans_lt (by tfast)

end Piece

omit a in
lemma span {x y : 𝓡} (hx : x ∈ Ioo 0.28 0.31) (hy : y ∈ Ioo 0.28 0.31) :
    ‖x-y‖ ≤ 1 := by
  have s : Ioo (0.28 : 𝓡) 0.31 ⊆ uIcc 0 1 :=
    Ioo_subset_Icc_self.trans ((Icc_subset_Icc (by norm_num) (by norm_num)).trans Icc_subset_uIcc)
  simpa using col_span (uIcc_subset_uIcc (s hy) (s hx))

/-! ## Consolidating jets (ordinary and focus) -/

abbrev bill := exp (a.S 220)

/-- The common, smaller panel through which both the deformation
and paired estimates will hold. -/
structure Priced (Ω : Set AsymptoticVector3) (d j : ℝ)
    (F : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) : Prop where
  lower : d^2 ≤ j
  upper : j ≤ ordinary d
  self {x} : x ∈ Ω → JetBound (panel pairW j⁻¹) (Function.uncurry F) (t, x) 1
  bar {x} : x ∈ Ω → JetBound (panel pairW j⁻¹)
    (fun y => Geo.bar d (MovingDomain.frame (Function.uncurry F) y)) (t, x) bill
  pair {x y} : x ∈ Ω → y ∈ Ω →
    JetBound (panel pairW j⁻¹) (fun z => F z.1 (x+z.2) - F z.1 (y+z.2)) (t, 0) ‖F t x - F t y‖

variable [Separated a]

section
variable {Ω : Set AsymptoticVector3} {d r j : ℝ}
  {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {t : 𝓡}

omit [Scale] in
/-- Horizontal interval guaranteed for the bar price even if the
given purity panel is at r, one gate shallower than d. -/
lemma barHoriz (hr : 0 ≤ r) (b : d ≤ r * exp (a.S 250)) :
    d/bill ≤ r * spaceW := by
  rw [div_le_iff₀ (exp_pos _), mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left (by tfast) hr)

lemma ordinaryPriced [Address] (sub : Ω ⊆ Address.disk) (q : Clarity r F t)
    (l : r ≤ d) (b : d ≤ r * exp (a.S 250)) :
    Priced Ω d (ordinary d) F t := by
  have hr := zero_lt_one.trans_le q.depth
  have inv := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le l 2)
  have vert : (ordinary d)⁻¹ ≤ (r^2)⁻¹ * pairW := by
    rw [ordinary, mul_inv]
    exact mul_le_mul inv (by tfast) (by positivity) (by positivity)
  have w : panel pairW (ordinary d)⁻¹ ⊆ widePanel r :=
    panel_mono ((show pairW ≤ spaceW by tfast).trans
      (le_mul_of_one_le_left (exp_pos _).le q.depth))
      (vert.trans (mul_le_mul_of_nonneg_left (by tfast) (by positivity)))
  have v : (d^2)⁻¹/bill ≤ (r^2)⁻¹ * spaceW := by
    rw [div_eq_mul_inv]
    exact mul_le_mul inv (by tfast) (inv_nonneg.mpr (exp_pos _).le) (by positivity)
  exact {
    lower := le_mul_of_one_le_right (sq_nonneg _) (by tfast)
    upper := le_rfl
    self := fun hx => (q.jet (sub hx)).mono_set w
    bar := fun hx => by
      rw [← mul_one bill]
      exact (panel_bar (q.jet (sub hx)) (hr.trans_le l) (exp_pos _)
        (barHoriz hr.le b) v).mono_set w
    pair := fun hx hy => (q.pair (sub hx) (sub hy)).mono_set (panel_mono le_rfl vert)
  }

lemma focusPriced [Address] [BufferedCylinder.Day] [Act] (q : Focus r j F t)
    (hr : 1 ≤ r) (l : r ≤ d) (b : d ≤ r * exp (a.S 250))
    (lo : d^2 ≤ j) (hi : j ≤ d^2 * bill) :
    Priced (Address.disk ∩ active) d j F t := by
  have dpos := zero_lt_one.trans_le (hr.trans l)
  have h : d/bill ≤ r :=
    (barHoriz (zero_le_one.trans hr) b).trans
      (mul_le_of_le_one_right (zero_le_one.trans hr) (by tfast))
  have v : (d^2)⁻¹/bill ≤ j⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ ((sq_pos_of_pos dpos).trans_le lo) hi
  have w : panel pairW j⁻¹ ⊆ panel r j⁻¹ := panel_mono (le_trans (by tfast) hr) le_rfl
  exact {
    lower := lo
    upper := hi.trans (mul_le_mul_of_nonneg_left (by tfast) (by positivity))
    self := fun hx => (q.jet hx).mono_set w
    bar := fun hx => by
      rw [← mul_one bill]
      exact (panel_bar (q.jet hx) dpos (exp_pos _) h v).mono_set w
    pair := q.pair
  }
end

/-! ## Verification -/

variable [Address]

omit [Separated a] [Address] a in
lemma cap_window (E : Estate) {h j} (hp : 0 < h) (jp : 0 < j)
    (hh : ∀ k, k ≠ 2 → ‖E.dx k‖ = h) (vv : ‖E.dx 2‖ = j) :
    E.xdirs = window h⁻¹ j⁻¹ := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ d^2 = j := ⟨_, sqrt_pos.mpr jp, sq_sqrt jp.le⟩
  have size i : ‖E.dx i‖ = SupplementaryPaths.tariffRate d h i := by
    unfold SupplementaryPaths.tariffRate
    split
    · subst i; exact vv
    exact hh i ‹_›
  exact Subset.antisymm (fun _ => SupplementaryPaths.cap_widths hd hp (fun i => (size i).ge))
    (fun _ => SupplementaryPaths.widths_cap hd hp (fun i => (size i).le))

/-- Price certificate on either kind of band, given the
ordinary clarity assertion. -/
def Enhanced (s : Studio) : Prop :=
  ∀ {i k U}, Piece s.c i k U → ∀ {t}, t ∈ U →
    s.R k ≤ s.R i → s.R i ≤ s.R k * exp (a.S 250) →
    Clarity (s.R k) (s.S i) t →
    Priced s.Ω (s.R i) (s.j i) (s.S i) t

lemma enhanced (s : Studio) (sub : s.Ω ⊆ Address.disk)
    (j : ∀ i, s.j i = ordinary (s.R i)) : Enhanced s := by
  intro _ _ _ _ _ _ lo hi q
  rw [j]
  exact ordinaryPriced sub q lo hi

/-- Verification from the pure positioning and jet tests. -/
lemma verify [BufferedCylinder.Hall] [AddressOK] [HarmCol] {W ε} (s : Studio)
    (r : (Track.Routing s.c) W ε) (cal : Seasons s.c) (time : Timed s.c W ε)
    (gear : Gearing s.c s.R)
    (sub : s.Ω ⊆ Address.disk) (m : Studio.Margin s.Ω s.box)
    (wide : ∀ i, exp (a.B 303) ≤ s.R i → window cushion ((s.R i)^2)⁻¹ ⊆ s.box)
    (route : Route s.c s.R s.G s.S)
    (priced : Enhanced s) :
    s.Verified where
  op := m.op
  stable := m.stable
  subset_grow _ x hx := ⟨x, hx, 0, m.zero, add_zero x⟩
  grow := m.core
  costs := costs
  blue {K h p i U} core low high band y := by
    let E := s.make K h p i U
    obtain ⟨k, u⟩ := band.piece
    have start := u.start time
    have early := u.early r cal
    obtain ⟨lo, hi⟩ := u.gear gear time
    have f := u.pane route
    have fine {t} (tU : t ∈ U) := priced u tU lo hi (f.at' tU)
    have init := fine start
    have pays := exp_le_exp.mp (low.trans high)
    have big := (low.trans high).trans (dominates y pays)
    have depth := (exp_pos _).trans_le big
    have hp := (exp_pos _).trans_le low
    have jp := (sq_pos_of_pos depth).trans_le init.lower
    have hh (k) : k ≠ 2 → ‖E.dx k‖ = h := by
      fin_cases k
      · exact fun _ => Geo.norm_rod hp
      · exact fun _ => Geo.norm_rod hp
      · exact fun n => False.elim (n rfl)
    have vv : ‖E.dx 2‖ = s.j i := Geo.norm_rod jp
    have cap := cap_window E hp jp hh vv
    have horiz : h⁻¹ ≤ cushion := (inv_anti₀ (exp_pos _) low).trans (by tfast)
    have box : E.xdirs ⊆ s.box :=
      cap.subset.trans ((window_mono horiz
        (inv_anti₀ (sq_pos_of_pos depth) init.lower)).trans (wide i big))
    have narrows : E.dirs ⊆ panel pairW (s.j i)⁻¹ := by
      rintro v ⟨(x : ‖v.1‖ ≤ exp (-a.S 209.5)), y⟩
      exact ⟨x.trans (show _ ≤ timeW by tfast),
        window_mono (horiz.trans (by tfast)) le_rfl (cap.subset y)⟩
    have frame : E.Jet (E.bar E.S) bill :=
      fun _ x => ((fine x.1).bar x.2).mono_set narrows

    have pay : a.B 302 ≤ p := le_trans (by tfast) pays
    have ok : E.OK := {
      open_U := u.op
      ord := u.ord
      start := start
      span := fun _ x => span (early x) (early start)
      stable_U := u.stable
      open_Ω := m.op
      stable_Ω := fun x v => m.stable x (box v.le)
      stable_K := fun x v => core.stable x (box v.le)
      inset := core.inset
      size := fun _ x => (AddressOK.bound (sub x)).trans (show _ ≤ exp (a.B 299) by tfast)
      bt := (a.S_pos _).le
      dx := fun z => by fin_cases z <;> exact cpowN_pos _
      g := a.B_pos _
      time_cost := show a.S 209.5 ≤ a.B 299 by tfast
      room := (show 100 * a.B 299 ≤ a.B 302 by tfast).trans pay
      depth := y
      horiz := fun z e => (hh z e).le.trans high
      vert := vv.le.trans (init.upper.trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr pay) (sq_nonneg _)))
      move := (f.move (u.op.prod AddressOK.region)).mono (u.op.prod m.op) (prod_mono .rfl sub)
      incident := fun _ x => f.incident _ x.1 _ (sub x.2)
      nocurl := fun _ x => f.nocurl AddressOK.region _ ⟨x.1, sub x.2⟩
      bar := fun _ x => (frame _ x).norm.trans (show _ ≤ exp (a.B 299) by tfast)
      jet := fun _ x => ((fine x.1).self x.2).mono_set narrows
      pair := fun t x y => ((fine t).pair x y).mono_set narrows
    }
    have startGate : Set.EqOn (s.S i (s.c.start i)) (s.G i) s.Ω :=
      (route.before band.le collar_self).mono sub

    exact ⟨ok, early, fun _ x => AddressOK.bound (sub x),
      fun _ x => (ok.jet _ x).norm, rfl, rfl, frame, pay, rfl, startGate, rfl, hh, vv,
      init.lower, init.upper, cap⟩

/-! ## The actual studios -/

open BufferedCylinder

variable [Hall] [AddressOK]

abbrev extra := exp (-a.B 302.5)

lemma diskPlus {x y} (hx : x ∈ Address.disk) (hy : y ∈ window extra extra) :
    x+y ∈ Address.disk := by
  apply AddressOK.margin hx
  rw [add_sub_cancel_left, norm_asymptoticVector3]
  exact (max_le hy.1 hy.2).trans (by tfast)

lemma diskMargin {v} (pv : 0 < v) (w : v < extra) :
    Studio.Margin Address.disk (window cushion v) :=
  margin AddressOK.region (exp_pos _) pv (by tfast) w (fun _ x _ y => Studio.diskPlus x y)

variable [Day] [Encore] [Act] [GridOK]

omit [AddressOK] [Address] in
lemma t2wide (i) (_ : exp (a.B 303) ≤ R₂ i) :
    window cushion ((R₂ i)^2)⁻¹ ⊆ box₂ := by
  have b := deep₂ i
  exact window_mono le_rfl
    ((inv_anti₀ (sq_pos_of_pos (exp_pos _)) (pow_le_pow_left₀ (exp_pos _).le b 2)).trans (by tfast))

lemma activeMargin [ArcOK] : Studio.Margin (Address.disk ∩ active) box₂ := by
  have op : OpenRep (Address.disk ∩ active) :=
    AddressOK.region.inter ArcOK.active_open
  refine margin op (H := extra) (V := extra / exp delta)
    (exp_pos _) (by tfast) (by tfast) (by tfast) ?_
  rintro x ⟨d, z⟩ y ⟨h, v⟩
  have k : ‖(x+y) 2 - x 2‖ < ‖kappa‖⁻¹ := by
    rw [Pi.add_apply, add_sub_cancel_left, GridOK.norm_kappa]
    exact v.trans_lt (by tfast)
  exact ⟨diskPlus d ⟨h, v.trans (by tfast)⟩,
    ArcOK.active_local k z⟩

variable [LaunchDepth.Cabinet]

omit [AddressOK] in
lemma focusEnhanced [Sharp] : Enhanced focus := by
  intro i k U u t ht lo hi q
  refine focusPriced ?_ q.depth lo hi
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_sqrt.mpr (one_le_sqrt.mpr turns₂)))
    (mul_le_mul_of_nonneg_left
      ((sqrt_le_sqrt (sqrt_le_sqrt GridOK.timed₂.mesh)).trans (by tfast))
      (sq_nonneg _))
  cases u with
  | short h => exact Sharp.short h ht
  | pair h => exact Sharp.pair h ht

lemma issued [Routes] [Calendar] [Depth₁] [Ready₁] [Ready₂] [ArcOK] [Sharp] [HarmCol] :
    Issued where
  one := verify one Routes.routes₁ Calendar.one GridOK.timed₁ Depth₁.gear .rfl
    (diskMargin (exp_pos _) (by tfast))
    (by
      intro i h
      exact window_mono le_rfl
        ((inv_anti₀ (sq_pos_of_pos (exp_pos _))
          (pow_le_pow_left₀ (exp_pos _).le h 2)).trans (by tfast)))
    Ready₁.route (enhanced one .rfl (fun _ => rfl))
  two := verify two Routes.routes₂ Calendar.two GridOK.timed₂ gear₂ .rfl
    (diskMargin (by tfast) (by tfast)) t2wide
    Ready₂.route (enhanced two .rfl (fun _ => rfl))
  focus := verify focus Routes.routes₂ Calendar.two GridOK.timed₂ gear₂
    inter_subset_left activeMargin t2wide Ready₂.route focusEnhanced

end Studio

public theorem issueStudios [HarmCol] :
    WStep (AddressOK GridOK Routes Calendar Depth₁ Ready₁ Ready₂ ArcOK Sharp)
      (: Studio.Issued) := by
  filter_upwards [eventually_isSeparated]
  intros
  exact Studio.issued

end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
