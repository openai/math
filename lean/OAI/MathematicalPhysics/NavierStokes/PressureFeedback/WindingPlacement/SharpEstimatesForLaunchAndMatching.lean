module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Tracks

/-!
# The sharp estimates for launch and matching

Reading distances and phases at each gate for matching,
and producing a periodic leaf for two exact vertical shifts.

Last: in-room pricing through spot perches.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

variable {p q x y : AsymptoticVector3} {t : 𝓡}

/-! ## Interpolating leaf -/

namespace Stitch

abbrev ball := {t : 𝓡 | ‖t‖ < 1}
abbrev unit := {t : 𝓡 | ‖t‖ ≤ 1}

/-- Such a curve can be used as displacement at a single point,
parametrized by small longitude increment (if `P t 2 = t`). -/
structure Streak (P : 𝓡 → AsymptoticVector3) : Prop where
  zero : P 0 = 0
  reg : RegularOn P ball
  jet {t : 𝓡} : t ∈ ball → JetBound unit P t 1

theorem op : IsOpen ball := isOpen_lt continuous_norm continuous_const

theorem thick : JetThick ball unit := by
  rw [show ball = Metric.ball 0 1 from Set.ext fun _ => mem_ball_zero_iff.symm]
  exact .ball _ _

variable {P Q : 𝓡 → AsymptoticVector3}

theorem Streak.small (h : Streak P) (ht : t ∈ ball) : ‖P t‖ ≤ ‖t‖ := by
  have g := h.reg.lip_of_cjet op (x := 0) (y := t) (fun _ hs => by
      rw [zero_add, sub_zero]
      change ‖_‖ < _
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le hs)).trans_lt ht)
    one_pos (fun _ hz => (h.jet hz).mono_set (fun _ => mem_closedBall_zero_iff.mp))
  rwa [h.zero, sub_zero, sub_zero, div_self one_ne_zero, mul_one] at g

theorem slope (hp : Streak P) (hq : Streak Q) {δ : 𝓡}
    (b : ∀ t ∈ ball, ‖Q t - P t‖ ≤ ‖δ‖) :
    Streak (fun t => δ⁻¹ • (Q t - P t)) where
  zero := by rw [hp.zero, hq.zero, sub_zero, smul_zero]
  reg := (RegularOn.const _).smul (hq.reg.sub hp.reg)
  jet ht := by
    have j := (hq.reg.sub hp.reg).interp op Subset.rfl thick.step
      (fun _ h => (hq.jet h).sub (hp.jet h)) b _ ht
    exact ((JetBound.const _).smul j).mono (by rw [norm_inv]; exact inv_mul_le_one)

/-- Stitch together two prescriptions by affine interpolation
in one coordinate of the physical point `ring z`. -/
theorem stitch (hp : Streak P) (hq : Streak Q)
    (ax : ∀ t ∈ ball, P t 2 = t) (ay : ∀ t ∈ ball, Q t 2 = t)
    (gap : ∀ t ∈ ball, ‖Q t - P t‖ ≤ ‖ring y - ring x‖) :
    ∃ L : Leaf, L.Periodic ∧ ∀ t ∈ ball, L.disp t x = P t ∧ L.disp t y = Q t := by
  obtain ⟨i, h⟩ := (IsGreatest.pi_norm (ring y - ring x)).1
  let c (z) := ring z i - ring x i
  have cs (z) : ‖c z‖ ≤ 1 :=
    (norm_le_pi_norm (ring z - ring x) i).trans (um_sub (ring_jet z).norm (ring_jet x).norm)
  have cl (z w) : ‖c z - c w‖ ≤ ‖z - w‖ := by
    unfold c
    rw [sub_sub_sub_cancel_right]
    exact (norm_le_pi_norm (ring z - ring w) i).trans (ring_lip ..)
  have cr : Regular c := (ring_regular.apply _).sub (RegularOn.const _)
  have b : ∀ t ∈ ball, ‖Q t - P t‖ ≤ ‖c y‖ := fun t ht => (gap t ht).trans h.ge
  let R (t) := (c y)⁻¹ • (Q t - P t)
  have s : Streak R := slope hp hq b
  have r (t) (ht : t ∈ ball) : R t 2 = 0 := by
    unfold R
    rw [Pi.smul_apply, Pi.sub_apply, ax _ ht, ay _ ht, sub_self, smul_zero]
  let L : Leaf := {
    disp t z := P t + c z • R t
    reg := (hp.reg.comp RegularOn.id.fst (fun _ h => h)).add
      ((cr.after RegularOn.id.snd).smul (s.reg.comp RegularOn.id.fst (fun _ h => h)))
    axial _ ht _ := by rw [Pi.add_apply, Pi.smul_apply, r _ ht, smul_zero, add_zero, ax _ ht]
    small _ ht _ := um_add (hp.small ht) (um_smul_left (cs _) (s.small ht))
    lip _ ht _ _ := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, mul_comm]
      exact mul_le_mul (s.small ht) (cl ..) (norm_nonneg _) (norm_nonneg _)
    jet _ ht z := (hp.jet ht).add_same
      ((JetBound.const_of (cs z)).smul_one_left (s.jet ht))
  }
  refine ⟨L, fun t _ n hn z => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · change P t + c _ • _ = P t + c _ • _
    unfold c
    rw [ring_repeats n hn]
  · change P t + c _ • _ = _
    unfold c
    rw [sub_self, zero_smul, add_zero]
  · change P t + c _ • R _ = _
    by_cases e : c y = 0
    · have g := b t ht
      rw [e, norm_zero, norm_le_zero_iff, sub_eq_zero] at g
      rw [e, zero_smul, add_zero, g]
    unfold R
    rw [smul_inv_smul₀ e, add_sub_cancel]

end Stitch

/-! ## Two prescribed streaks -/

variable {d : ℝ} {Ω : Set AsymptoticVector3}
  {u : AsymptoticVector3 → AsymptoticVector3} {r f k a : 𝓡} {θ : 𝓡 → 𝓡}

namespace Stitch

def lift (k : 𝓡) : 𝓡 →L[𝓡] AsymptoticVector3 := (ContinuousLinearMap.id _ _).smulRight (mk3 0 k⁻¹)

theorem lift_eq (k t) : lift k t = mk3 0 (t / k) := by
  change t • mk3 _ _ = _
  rw [← mk3_smul, smul_zero, div_eq_mul_inv]

/-- Address displacement for an exact vertical shift by t/k in labels. -/
def slip (u : AsymptoticVector3 → AsymptoticVector3) (k : 𝓡)
    (p : AsymptoticVector3) (t) := u (p + lift k t) - u p

variable (s : Stamp Ω d r u f k a θ)
include s

theorem lift_bound (ht : t ∈ unit) : ‖lift k t‖ ≤ vertical d := by
  rw [lift_eq, norm_mk3, norm_zero, max_eq_right (norm_nonneg _),
    norm_div, s.gear, div_eq_mul_inv]
  exact mul_le_of_le_one_left s.vp.le ht

theorem lift_window : MapsTo (lift k) unit (window d (vertical d)) :=
  fun _ ht => ⟨by rw [lift_eq, hor_mk3, norm_zero]; exact s.pos.le,
    (norm_le_pi_norm ..).trans (lift_bound s ht)⟩

theorem lift_small (ht : t ∈ ball) : d ^ 2 * ‖lift k t 2‖ < 1 := by
  rw [lift_eq, mk3_two, norm_div, s.gear, mul_div_cancel₀ _ (pow_pos s.pos _).ne']; exact ht

variable [Params] (m : Margin Ω d) (v : vertical d ≤ buffer)
include m v

theorem up (hp : p ∈ Ω) (ht : t ∈ ball) : p + lift k t ∈ Ω :=
  m hp ((lift_bound s (show ‖t‖ ≤ 1 from le_of_lt ht)).trans v) (lift_small s ht)

theorem slip_ax (hp : p ∈ Ω) (t) (ht : t ∈ ball) : slip u k p t 2 = t := by
  rw [slip, Pi.sub_apply, s.diff₂ (up s m v hp ht) hp, Pi.add_apply, add_sub_cancel_left,
    lift_eq, mk3_two, mul_div_cancel₀ _ s.k_ne]

theorem slip_streak (hp : p ∈ Ω) : Streak (slip u k p) where
  zero := by rw [slip, map_zero, add_zero, sub_self]
  reg := (s.reg.comp ((RegularOn.const _).add (RegularOn.id.clm _))
    (fun _ ht => up s m v hp ht)).sub (RegularOn.const _)
  jet {t} ht := by
    have h := up s m v hp ht
    have j := ((PositiveOrderJetBound.id_box t zero_le_one).clm _
      (lift_window s)).const_add p
    have ofst : CJetOffset unit (slip u k p) t 1 :=
      ((s.jet h).comp (f := fun t => p + lift k t) j).sub_const _
    apply ofst.cjet
    rw [norm_asymptoticVector3, slip_ax s m v hp _ ht]
    refine max_le ?_ (show ‖t‖ ≤ 1 from le_of_lt ht)
    rw [slip, map_sub]
    exact um_sub (hor_bound_of_rim (s.image h)) (hor_bound_of_rim (s.image hp))

theorem leaf (hp : p ∈ Ω) (hq : q ∈ Ω) (c : AsymptoticVector3) :
    ∃ L : Leaf, L.Periodic ∧ ∀ x ∈ ({p, q} : Set AsymptoticVector3), ∀ t : 𝓡, ‖t‖ < vertical d →
      L.fly (k * t) (u x - c) = u (shift t x) - c := by
  obtain ⟨L, hL, F⟩ := stitch (slip_streak s m v hp) (slip_streak s m v hq)
    (slip_ax s m v hp) (slip_ax s m v hq) (fun t ht => s.contact m hq hp
      ((lift_bound s (show ‖t‖ ≤ 1 from le_of_lt ht)).trans v) (lift_small s ht))
  refine ⟨recenter L c, fun τ hτ n hn z => ?_, fun x hx t ht => ?_⟩
  · change L.disp τ (z + _ + c) = L.disp τ (z + c)
    rw [add_right_comm]; exact hL τ hτ n hn _
  have h : ‖k * t‖ < 1 := by
    rw [norm_mul, s.gear]
    exact (mul_lt_mul_of_pos_left ht (pow_pos s.pos _)).trans_eq
      (mul_inv_cancel₀ (pow_pos s.pos _).ne')
  have e : L.disp (k * t) (u x) = slip u k x (k * t) := by
    rcases hx with rfl | hx
    · exact (F _ h).1
    · rw [mem_singleton_iff.mp hx]; exact (F _ h).2
  change _ + L.disp _ (_ + c) = _
  rw [sub_add_cancel, e, slip, lift_eq, mul_div_cancel_left₀ _ s.k_ne,
    sub_add_eq_add_sub, add_sub_cancel]; rfl

end Stitch

/-! ## Address test for matching -/

variable [w : Params]

omit w in
theorem mid_strip : smallStrip ⊆ strip (5 / 8) := strip_mono (by norm_num)

open WaveMatch (widths box)

/-- Two stamps (can even take one on the empty set) give the
address geometry used in the long launch comparison. -/
theorem works (A : WaveMatch.Address)
    (op : ∀ b, OpenRep (A.zone b))
    (dis : Disjoint (A.zone false) (A.zone true))
    (thick : ∀ b, ∀ p ∈ A.zone b, box d addrRate p ⊆ A.zone b)
    (small : ∀ b, MapsTo (A.q b) (A.zone b) smallStrip)
    (s : ∀ b, Stamp (A.zone b) d r (A.q b) f A.k a θ)
    {K} (cover : MovingDomain.Inset (A.zone false ∪ A.zone true) K) :
    A.Works K d addrRate (d ^ 2) where
  hd := (s false).depth
  hh := Real.one_le_exp (w.B_pos _).le
  openRep := op
  cover := cover
  disjoint := dis
  boxes b _ := thick b _
  inner b _ hp := strip_mono (by norm_num) (small b hp)
  reg b := (s b).reg
  inj b := (s b).inj
  jet b _ hp := ((s b).hor_jet hp).mono_set (window_mono
    ((inv_le_one_of_one_le₀ (Real.one_le_exp (w.B_pos _).le)).trans (s b).depth) le_rfl)
  gearing := (s false).gear
  axial b := (s b).diff₂
  flat b p q hp hq e := by
    rw [(s b).horizontal_dirDerivWithin hp (v := q - p) (by rw [Pi.sub_apply, e, sub_self]),
      (s b).diff hq hp e.symm, e, map_sub hor]
  scale b _ hp v h := by
    rw [(s b).horizontal_dirDerivWithin hp h, norm_inj2, norm_smul, (s b).width, O2.norm_act2,
      norm_asymptoticVector3 v, h, norm_zero, max_eq_left (norm_nonneg _)]
  leaf b := by
    obtain ⟨L, hL, j⟩ := (s b).leaf
    refine ⟨L, hL, fun _ hp _ ht hq => ?_⟩
    rw [norm_sub_rev]
    refine (j hq hp ?_ ht).trans ?_
    · rw [shift_z, add_sub_cancel_left, mul_div_cancel₀ _ (s b).k_ne]
    rw [shift, add_sub_cancel_left, norm_mk3, norm_zero, max_eq_right (norm_nonneg _),
      norm_div, (s b).gear, mul_comm d, mul_comm, ← div_eq_mul_inv, div_div]

variable [Address] [Day] [Hall] [Act] [Encore] [LaunchDepth.Cabinet] [s : Built]
open scoped Built
include s

theorem vertical_le (h : addrRate ≤ d) : vertical d ≤ buffer :=
  (inv_anti₀ (Real.exp_pos _) (h.trans (le_self_pow₀
    ((show 1 ≤ addrRate by tfast).trans h) (by decide)))).trans (by tfast)

theorem box_disk (h : addrRate ≤ d) (hp : p ∈ disk) : box d addrRate p ⊆ disk := by
  intro x hx
  apply AddressOK.margin hp
  rw [norm_asymptoticVector3]
  exact max_le (hx.1.trans (by tfast)) (hx.2.trans (vertical_le h))

theorem readout₁ : Readout₁ where
  reading {j} _ h := by
    have zones : (address₁ j).zone false ∪ (address₁ j).zone true = disk := union_empty disk
    have small : ∀ b, MapsTo ((address₁ j).q b) ((address₁ j).zone b) smallStrip
      | false => image₁ j
      | true => mapsTo_empty _ _
    refine ⟨zones, ?_, fun b _ hp => mid_strip (small b hp), fun cov => ?_⟩
    · intro b p hp
      cases b
      · rfl
      · exact hp.elim
    · refine works (address₁ j) ?_ (disjoint_empty disk) ?_ small (r := t1.base j) (f := f0)
        (a := a₁ j) (θ := fun _ => 0) ?_ (by rwa [zones])
      · rintro (_ | _)
        · exact AddressOK.region
        · exact .empty
      · rintro (_ | _) p hp
        · exact box_disk h hp
        · exact hp.elim
      · rintro (_ | _)
        · exact stamp₁ j
        · exact (stamp₁ j).restrict isOpen_empty (empty_subset _)

/-! ## Second track -/

theorem cost₂ (j) : addrRate ≤ R₂ j := le_trans (by tfast) (deep₂ j)

theorem large₂ (j) : 1 < R₂ j := lt_of_lt_of_le (by tfast) (deep₂ j)

theorem lane_bound (j) : vertical (R₂ j) < ‖kappa‖⁻¹ := by
  rw [GridOK.norm_kappa]
  exact inv_strictAnti₀ (Real.exp_pos _) (lt_of_lt_of_le (by tfast)
    (pow_le_pow_left₀ (Real.exp_pos _).le (deep₂ j) 2))

theorem open₂ (b) : OpenRep (disk ∩ lanes b) :=
  AddressOK.region.inter (Fans.arcOK.lanes_open b)

theorem box₂ (j b) (hp : p ∈ disk ∩ lanes b) :
    box (R₂ j) addrRate p ⊆ disk ∩ lanes b :=
  fun _ hx => ⟨box_disk (cost₂ j) hp.1 hx,
    Fans.arcOK.lanes_local _ (hx.2.trans_lt (lane_bound j)) hp.2⟩

theorem recentered (j b) :
    Stamp (disk ∩ lanes b) (R₂ j) (t2.base j) (fun p => U₂ j p - desk b)
      f0 (k₂ j) (a₂ j) theta :=
  ((stamp₂ j).restrict (open₂ b).isOpen inter_subset_left).minus _ _
    (by rw [desk_2, sub_zero]) (fun _ hp => small_rim (rooms₂ j b hp))

variable {j : ℕ} {z : 𝓡}

theorem post₂ (j b) (hp : p ∈ disk ∩ lanes b) :
    WaveMatch.post t2 j b (U₂ j p - desk b) = gate₂ j p := by
  rw [WaveMatch.post, gate₂, ring_room (rooms₂ j b hp)]

theorem reading₂ (j) : Reading t2 R₂ gate₂ (disk ∩ active) j (address₂ j) := by
  have zones : (address₂ j).zone false ∪ (address₂ j).zone true = disk ∩ active :=
    (inter_union_distrib_left ..).symm
  exact ⟨zones, fun b => post₂ j b, fun b _ hp => mid_strip (rooms₂ j b hp),
    fun cov => works _ open₂ (Fans.arcOK.disjoint.mono inter_subset_right inter_subset_right)
      (fun b _ => box₂ j b) (fun b _ => rooms₂ j b) (recentered j) (by rwa [zones])⟩

omit w [Hall] [Encore] [LaunchDepth.Cabinet] s in
theorem witness_lane (hp : p ∈ active) : ∃ b, p ∈ lanes b :=
  hp.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

theorem receptive (j) (hp : p ∈ active) : Receptive j (p 2) := by
  obtain ⟨b, h⟩ := witness_lane hp
  intro x hx he
  have hx' : x ∈ disk ∩ lanes b := ⟨hx, Fans.arcOK.lanes_local _ (he.trans (lane_bound j)) h⟩
  exact ⟨_, _, mid_strip (rooms₂ j b hx'), post₂ j b hx'⟩

open IsUltrametricDist

theorem near_slab (hx : x ∈ disk) (hp : p ∈ disk)
    (hxz : ‖x 2 - z‖ < vertical (R₂ j)) (hpz : ‖p 2 - z‖ < vertical (R₂ j)) :
    ‖gate₂ j x - gate₂ j p‖ < 1 := by
  have s := stamp₂ j
  have near : (R₂ j) ^ 2 * ‖x 2 - p 2‖ < 1 := by
    rw [norm_sub_rev] at hpz
    have h := (norm_add_le_max ..).trans_lt (max_lt hxz hpz)
    rw [sub_add_sub_cancel] at h
    exact (mul_lt_mul_of_pos_left h (pow_pos s.pos _)).trans_eq
      (mul_inv_cancel₀ (pow_pos s.pos _).ne')
  have n := s.diam hx hp (by rw [norm_mul, s.gear]; exact near.le)
  have far : (R₂ j)⁻¹ * ‖x - p‖ < 1 :=
    (mul_le_of_le_one_right (inv_nonneg.mpr s.pos.le) n).trans_lt
      (inv_lt_one_of_one_lt₀ (large₂ j))
  exact (s.pose_dist x p).trans_lt ((ring_lip ..).trans_lt
    ((s.lip hx hp near (le_max_left ..) (le_max_right ..)).trans_lt (max_lt far near)))

omit w [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [Address] s in
theorem mid_near (hx : x ∈ smallStrip) (h : ‖y - x‖ < 1) : y ∈ strip (5 / 8) := by
  exact strip_near hx h (by norm_num) (by
    rw [show (5 / 8 : 𝓡) - 0.4 = 9 / 40 by norm_num]
    simp)

theorem clearance (nr : ¬ Receptive j z)
    (hp : p ∈ disk) (hpz : ‖p 2 - z‖ < vertical (R₂ j)) (hq : q ∈ disk ∩ active) :
    1 ≤ ‖gate₂ j p - gate₂ j q‖ := by
  by_contra! n
  obtain ⟨b, hb⟩ := witness_lane hq.2
  have r := rooms₂ j b ⟨hq.1, hb⟩
  apply nr
  intro x hx hxz
  have h := (norm_add_le_max ..).trans_lt (max_lt (near_slab hx hp hxz hpz) n)
  rw [sub_add_sub_cancel, gate₂, gate₂, ← smul_sub, norm_smul, (stamp₂ j).unit,
    one_mul, ring_room r] at h
  obtain ⟨y, hy, e⟩ := room_fill b (small_rim r) h
  exact ⟨b, y, mid_near r hy, by rw [WaveMatch.post, e, gate₂]⟩

theorem readout₂ : Readout₂ where
  reading _ := reading₂ _
  receptive _ := receptive _
  clear {i z} hi nr p hp hpz q hq := by
    have c := clearance nr hp hpz hq
    have u := (mount₂.shelf (i + 1)).unit hp
    have v := (mount₂.shelf (i + 1)).unit hq.1
    constructor
    · intro t ht
      rw [ready₂.route.pair hi ht hp, ready₂.route.pair hi ht hq.1]
      exact gap_after (mount₂.path.pair_good hi) mount₂.space u v c t
    · intro t ht
      rw [ready₂.route.short hi ht hp, ready₂.route.short hi ht hq.1]
      exact gap_after (mount₂.clock.laws.short hi) mount₂.space u v c t
  pair_leaf {j} _ _ hp _ hq b :=
    Stitch.leaf (stamp₂ j) disk_margin (vertical_le (cost₂ j)) hp hq (desk b)

end

/-!
## Sharp estimates

For T2, the short and pair bands admit sharper bounds in each
active lane. Include the paired estimate, even for a pair in
distinct lanes. This time, estimate not by composing the whole
play with the initial position, but re-derived through the
prefix up to the current pulse.
-/

open Filter
open scoped Topology

/-! ## Locating the pulse -/

variable {l : Hyper (List Ang)}

section
variable [Play.Laws] {W ε : ℝ}

theorem locate {c : LaunchDepth.Track} (h : c.Setup W ε) (a : 𝓡)
    {r U H l k} (u : c.D.Can r U c.L.tick H l k) (t : 𝓡) :
    ∃ (P : Play) (b : Hyper (List Ang)), P.Good W ε c.width 1 univ ∧ b.length ≤ H ∧
      ∀ᶠ s in 𝓝 t, (c.delay a (c.D.replay r 0 U)).f s = P.f s ∘ c.D.anchor r 0 b := by
  have runs := u.performs.runs_fits
  let τ (s) := -a / c.β + c.β⁻¹ * s
  let i := U.runs.idx (τ t)
  have hi := U.runs.idx_lt (τ t)
  have hm : i < U.length := u.performs.runs_n ▸ hi
  have dep := (u.depth hm).le
  have g := h.frame.deck.edge u.norm 0 (u.fits.mono dep)
  have g' := g.retime (-(U.runs.t i) / U.runs.dur i) runs.pos u.performs.le (runs.le i hi)
  have g'' := g'.retime (-a / c.β) (norm_pos_iff.mpr h.pos_β.ne') h.norm_β le_rfl
  rw [← mul_assoc] at g''
  refine ⟨_, (U.get i).atom.anc, g'', ?_, ?_⟩
  · rwa [Deck.anc_length]
  have cts : ContinuousAt τ t :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have inside := subset_thicken runs.pos (U.runs.row_idx (τ t))
  filter_upwards [cts.eventually (isOpen_thicken.eventually_mem inside)] with s hs
  exact ((h.frame.replay.replays u).same 0 hm hs).f

end

/-! ## Prefix as two shelves -/

variable {p q : AsymptoticVector3}

open scoped Built
variable [w : Params] [Address] [Day] [Act] [Hall] [Encore] [LaunchDepth.Cabinet]

/-- At an anchor of the replay, sitting deeper in each room.
Room-by-room we'll place this via an ordinary fold in recentered
coordinates. -/
def perches (j : ℕ) (l) := Encore.deck.anchor (t2.base j) 0 l ∘ gate₂ j
def perchD (j : ℕ) (n) := R₂ j * ratio Encore.deck.s n
def perchR (j : ℕ) (n) := t2.base j * Encore.deck.s.size n
def perchU (j : ℕ) (l) (b) := Encore.deck.s.fold l ∘ (fun p => U₂ j p - desk b)
def perchZ (j : ℕ) (l) (b) (p) := shift (Encore.deck.s.off l) (perchU j l b p)

variable [s : Built] {b c : Bool}
include s

theorem lane_margin {d : ℝ} {j} (h : R₂ j ≤ d) : Margin (disk ∩ lanes b) d := by
  intro p δ hp hδ hz
  refine ⟨disk_margin hp.1 hδ hz, Fans.arcOK.lanes_local _ ?_ hp.2⟩
  apply lt_trans _ (lane_bound j)
  rw [Pi.add_apply, add_sub_cancel_left, vertical,
    ← one_div, lt_div_iff₀' (pow_pos (stamp₂ j).pos 2)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (stamp₂ j).pos.le h _) (norm_nonneg _)) hz

theorem encoreSingle : Encore.deck.s.Law :=
  let ⟨_, tw⟩ := EncoreOK.deck.twin
  tw.law

section
variable (j : ℕ) (hl : Encore.deck.s.fits l.length)
include hl

theorem perch_image (hp : p ∈ disk ∩ lanes b) : perchZ j l b p ∈ smallStrip :=
  shift_mem_strip _ (fold_image encoreSingle hl (rooms₂ j b hp))

theorem perch_eq (hp : p ∈ disk ∩ lanes b) :
    perches j l p = perchR j l.length • room b (perchZ j l b p) := by
  have r := rooms₂ j b hp
  rw [perches, Function.comp_apply, gate₂, ring_room r,
    EncoreOK.deck.anchor_room (stamp₂ j).r_ne 0 hl b (small_strip r),
    neg_zero, zero_add, shift_zero]
  rfl

theorem perch_gap (ne : b ≠ c) (hp : p ∈ disk ∩ lanes b) (hq : q ∈ disk ∩ lanes c) :
    1 ≤ ‖perches j l p - perches j l q‖ := by
  rw [perch_eq j hl hp, perch_eq j hl hq, ← smul_sub, norm_smul, perchR, norm_mul,
    (stamp₂ j).unit, Encore.deck.s.norm_size hl, one_mul, one_mul]
  exact le_of_not_gt fun g => ne (room_separate (small_strip (perch_image j hl hq))
    (small_strip (perch_image j hl hp)) g)

theorem perch_ge : R₂ j ≤ perchD j l.length :=
  le_mul_of_one_le_right (stamp₂ j).pos.le (ratio_ge hl)

theorem perch_shelf (b) :
    Shelf (disk ∩ lanes b) (perchD j l.length) (perches j l) := by
  have g := (recentered j b).fold (fun _ => rooms₂ j b) encoreSingle hl
  let c := -(mk3 (0 : AsymptoticVector2) (Encore.deck.s.off l) + desk b)
  have e (p) : perchU j l b p - c = perchZ j l b p + desk b := by
    rw [perchZ, shift, add_assoc]
    exact sub_neg_eq_add ..
  have m : MapsTo (fun p => perchU j l b p - c) (disk ∩ lanes b) rim :=
    fun p hp => by beta_reduce; rw [e]; exact desk_rim (small_strip (perch_image j hl hp)) _
  have g' := g.minus c _ (mul_div_cancel₀ _ g.k_ne) m
  refine (g'.shelf (lane_margin (perch_ge j hl))).congr (fun p hp => ?_)
  change perches j l p = perchR _ _ • ring (perchU j l b p - c)
  rw [perch_eq j hl hp, e, desk_ring (small_strip (perch_image j hl hp))]

end

theorem focus (j) (hl : Encore.deck.s.fits l.length) {P : Play}
    (h : P.Good encoreW 1 t2.width 1 univ) {D K : ℝ}
    (hd : D ≤ R₂ j) (hk : (perchD j l.length) ^ 2 ≤ K)
    {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {t}
    (e : ∀ᶠ s in 𝓝 t, EqOn (F s) (follow P (perches j l) s) disk) :
    Focus D K F t := by
  have s := perch_shelf j hl
  have hi := perch_ge j hl
  have ht : timeW ≤ t2.width := le_trans (by tfast) mount₂.time
  have hv : K⁻¹ ≤ vertical (perchD j l.length) :=
    inv_anti₀ (pow_pos (s false).pos 2) hk
  have nh {p} (hp : p ∈ disk) : disk ∈ 𝓝 p := mount₂.op.isOpen.mem_nhds hp
  constructor
  · intro p hp
    obtain ⟨b, hb⟩ := witness_lane hp.2
    exact (((s b).follow_jet h t ⟨hp.1, hb⟩).mono_set
      (glass_mono ht (by rw [mul_one]; exact hd.trans hi) (by rwa [mul_one]))).congr
        (germ_eq e (nh hp.1))
  · intro p q hp hq
    obtain ⟨b, hb⟩ := witness_lane hp.2
    obtain ⟨c, hc⟩ := witness_lane hq.2
    have bh : pairW ≤ buffer := by tfast
    rw [e.self_of_nhds hp.1, e.self_of_nhds hq.1]
    have k := (s b).follow_pair h t (s c) ⟨hp.1, hb⟩ ⟨hq.1, hc⟩
      (if h : b = c then Or.inl (by rw [h]) else
        Or.inr (perch_gap j hl h ⟨hp.1, hb⟩ ⟨hq.1, hc⟩))
      (by rw [mul_one]; exact bh.trans (buffer_lt.le.trans (s b).depth))
      (by rw [mul_one]) bh (vertical_le ((cost₂ j).trans hi))
    rw [one_pow, mul_one, mul_one, mul_one] at k
    exact (k.mono_set (glass_mono ht le_rfl hv)).congr (germ_pair e (nh hp.1) (nh hq.1))

/-! ## At the depth price -/

private abbrev S := Encore.deck.s
private abbrev L := Act.loom

private theorem loom : L.Laws := mount₂.clock.laws.loom

private theorem fits_span : S.fits L.span := by
  rw [← Excursion.Loom.steps_one]
  exact mount₂.clock.laws.fits_steps _

private theorem len_span : ‖S.len L.span‖ = L.turns :=
  mount₂.clock.setup.frame.len_span

private theorem fits_look : S.fits L.look :=
  fits_span.mono (le_trans (by transfer i; omega) loom.look_le)

private theorem len_look : ‖S.len L.look‖ ≤ Real.sqrt (Real.sqrt L.turns) := by
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  rw [← len_span, sq ‖_‖, ← norm_mul, ← S.len_add fits_look fits_look,
    sq, ← norm_mul, ← S.len_add (fits_look.add fits_look) (fits_look.add fits_look)]
  exact S.norm_len_mono fits_span (le_trans (by transfer i; omega) loom.look_le)

variable {i : ℕ}

private theorem rate_short (i) :
    R₂ i ^ 2 * ‖S.len L.look‖ ≤ reach₂ i :=
  mul_le_mul_of_nonneg_left len_look (sq_nonneg _)

private theorem rate_join (hi : i < t2.m) :
    R₂ (i + 1) ^ 2 * ‖S.len (L.span + L.look)‖ ≤ reach₂ i := by
  rw [S.len_add fits_span fits_look, norm_mul, len_span, ← mul_assoc]
  have h := rate_short i
  have nn : 0 ≤ t2.L.turns := zero_le_one.trans turns₂
  rw [gear₂.step hi, mul_pow, Real.sq_sqrt nn] at h
  exact h

variable [Play.Laws] {t : 𝓡}

private theorem replay_focus (j) {D : ℝ} {a U H l k}
    (can : t2.D.Can (t2.base j) U L.tick H l k)
    (e : ∀ᶠ s in 𝓝 t, EqOn (S₂ i s)
      ((t2.delay a (t2.D.replay (t2.base j) 0 U)).f s ∘ gate₂ j) disk)
    (hd : D ≤ R₂ j)
    (rate : R₂ j ^ 2 * ‖S.len H‖ ≤ reach₂ i) :
    Focus D (reach₂ i) (S₂ i) t := by
  obtain ⟨P, b, h, hb, en⟩ := locate mount₂.clock.setup a can t
  apply focus j (can.fits.mono hb) h hd
  · rw [perchD, mul_pow, ratio, Real.sq_sqrt (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (S.norm_len_mono can.fits hb) (sq_nonneg _)).trans rate
  · filter_upwards [e, en] with _ eq f
    rw [f, Function.comp_assoc] at eq; exact eq

private theorem short_focus (hi : i ≤ t2.m) (ht : t ∈ (Track.shortBand t2) i)
    {D : ℝ} (hd : D ≤ R₂ i) :
    Focus D (reach₂ i) (S₂ i) t :=
  replay_focus i (a := t2.start i)
    ⟨mount₂.clock.laws.base_norm i, fits_look, loom.upper_short hi, (loom.short hi).2.2,
      (loom.short hi).2.1⟩
    (eventually_of_mem ((Track.open_shortBand t2 i).isOpen.mem_nhds ht)
      (fun _ => ready₂.route.short hi)) hd (rate_short i)

theorem sharp : Sharp where
  short hi ht := short_focus hi ht le_rfl
  pair {i t} hi ht := by
    rcases (mount₂.path.pair_union hi).subset ht with h | h
    · apply short_focus hi.le h
      rw [gear₂.step hi]
      exact le_mul_of_one_le_right (stamp₂ _).pos.le (Real.one_le_sqrt.mpr loom.turns_lt.le)
    · exact replay_focus (i + 1) (a := t2.gate i)
        ⟨mount₂.clock.laws.base_norm _, fits_span.add fits_look, loom.upper_join hi,
          (loom.join hi).2.2, (loom.join hi).2.1⟩
        (eventually_of_mem ((Track.open_joinBand t2 i).isOpen.mem_nhds h)
          (fun _ => ready₂.route.join le_rfl hi)) le_rfl (rate_join hi)

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
