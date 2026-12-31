module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Spine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Whole -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDirect

-- internal

/-!
# Support, periodicity and template-preparation properties of the clipping

This file proves `clipPatch` and `trim_cost`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Packet Cyl ER Filter Topology

@[expose] public section

variable [Epoch]

/-- Aligned, near-axis part of the level-95 wedge. -/
def trimPatch : ℋ (Set (X 4)) :=
  {x | x ∈ (drum 95).wedge ∧ ‖(drum 95).rel x‖ ≤ rimDelta ^ (0.1 * α)}

/-- Properties complementary to `NomClip`. In particular the nominal clip
coincides with its regular variant on a clearance gap. Also estimates on that
variant itself (not restricted to the gap). -/
structure ClipPatch : Prop where
  per : Ev (Periodic gClip Δ)
  per_reg : Ev (Periodic gClipReg Δ)
  per_flare : Ev (Periodic flare Δ)
  reg : (View.of K trimPatch).Band (root+500) (1.6*p) 0 (gClipReg ∘ chart)
  low {x : ℋ (X 4)} : Ev (x ∈ trimPatch) →
    UCAt (root+500 : ℕ) still.rem x →
    K.g.Sym (root+500 : ℕ) (gClipReg ∘ chart - still.rem) x 1 (K.val ^ (-0.45*a))
  uncut : Ev (∀ x : X 4, K.val ^ (-0.399*p) ≤ Splice.size (chartInv x) →
    gClip =ᶠ[𝓝 x] gU)
  clear : Ev (∀ y ∈ trimPatch,
    0.0005 * rimWidth * (drum 95).ρ y ≤ |(drum 95).v y| ∨
    (drum 95).ρ y ≤ K.val ^ (-1.1*p) →
    gClip =ᶠ[𝓝 (chart y)] gClipReg)
  off_flare : Ev (∀ a ∈ Set.Icc (0.1 : ℝ) 100, ∀ x : X 4, x ∉ wedge a → flare =ᶠ[𝓝 x] 0)
  band_flare : (View.all K _).Band (root+500) (2*p) 0.0001 flare
  low_flare : (View.all K _).Low (root/5) (-500*theta) flare
  cp_flare : CP (fun _ => K.val ^ (0.00001 : ℝ)) flare

end

-- begin internal

namespace Hem
open scoped Dominance Epoch EvRW Price

open scoped Accelerate FastAdditive

/-! ## Periodicity of the pulse sums and clip -/

section
variable [Epoch] [Cur]

theorem L_echo (h : FrozenLink Set.univ Δ hearth.fr hearth.fr)
    (hg : Periodic hearth.g Δ) {u v : CLight}
    (hu : ∀ x, u (x + X.cons Δ 0) = v x) (x : X 4) :
    hearth.L u (x + X.cons Δ 0) = hearth.L v x := by
  have g : Match Set.univ Δ hearth.g hearth.g := Match.of_eq (funext hg)
  have z : FrozenLink Set.univ Δ 0 0 := ⟨.zero, .zero, .zero⟩
  have m : Match Set.univ Δ u v := Match.of_eq (funext hu)
  have proj (f : ℂ → ℝ) :
      hearth.fr.linF hearth.g (fun y i => f (u y i)) (x + X.cons Δ 0) =
      hearth.fr.linF hearth.g (fun y i => f (v y i)) x :=
    congrFun (h.varF g z (m.map fun w i => f (w i))).shift_eq x
  funext i
  unfold Stage.L duet
  rw [proj Complex.re, proj Complex.im]

theorem fold_echo {E : Type} [NormedAddCommGroup E] {u v : BID → E}
    (h : ∀ i : BID, i.2 ∈ origins → u (i.shift 1) = v i) : fold u = fold v := by
  let e : BID ≃ BID :=
    { toFun := fun i => i.shift 1, invFun := fun i => i.shift (-1)
      left_inv := by intro i; simp [BID.shift]
      right_inv := by intro i; simp [BID.shift] }
  unfold fold
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  change (if i.2 ∈ origins then u (i.shift 1) else 0) = _
  split
  · exact h i ‹_›
  · rfl

theorem pulses_echo
    (beam : ∀ i : BID, i.2 ∈ origins → ∀ j x,
      hearth.beam (birth (i.shift j)).center (letter (i.shift j)) (x + X.cons (mark j) 0) =
      hearth.beam (birth i).center (letter i) x)
    (echo : ∀ i : BID, i.2 ∈ origins → ∀ j, birth (i.shift j) = (birth i).shift (mark j))
    (law : FrozenLink Set.univ Δ hearth.fr hearth.fr)
    (hg : Periodic hearth.g Δ) :
    Periodic (Coal.burst Coal.still 0) Δ ∧ Periodic (Coal.flare Coal.still 0) Δ := by
  let v : X 4 := X.cons Δ 0
  have b (i : BID) (hi : i.2 ∈ origins) (x : X 4) :
      hearth.beam (birth (i.shift 1)).center (letter (i.shift 1)) (x + v) =
      hearth.beam (birth i).center (letter i) x := by
    simpa [mark] using beam i hi 1 x
  have r (i : BID) (hi : i.2 ∈ origins) (x : X 4) :
      (birth (i.shift 1)).ramp ((x + v) 0) = (birth i).ramp (x 0) := by
    rw [echo i hi]
    simp [v, Birth.ramp, Birth.shift, mark]
  have f (i : BID) (hi : i.2 ∈ origins) (x : X 4) :
      hearth.fire (birth (i.shift 1)) (letter (i.shift 1)) 0 (x + v) =
      hearth.fire (birth i) (letter i) 0 x := by
    unfold Stage.fire
    rw [b i hi, r i hi]
    rfl
  constructor
  · intro x
    exact fold_echo fun i hi => congrArg realPair (f i hi x)
  · intro x
    unfold Coal.flare
    refine fold_echo fun i hi => congrArg realPair ?_
    change hearth.flash (birth _) (letter _) 0 (x + v) = hearth.flash (birth _) (letter _) 0 x
    unfold Stage.flash
    rw [r i hi, L_echo law hg (f i hi), L_echo law hg (b i hi)]

theorem splice_echo (inv : Periodic (chartInv - id) Δ) (rem : Periodic (uRemOn tuned) Δ)
    (pg : Periodic hearth.g Δ) (pu : Periodic gU Δ) (pb : Periodic (Coal.burst Coal.still 0) Δ) :
    Periodic gClip Δ ∧ Periodic gClipReg Δ := by
  have i (x : X 4) : chartInv (x + X.cons Δ 0) = chartInv x + X.cons Δ 0 := by
    refine eq_add_of_sub_eq' ((sub_eq_sub_iff_sub_eq_sub.mp (inv x)).trans (add_sub_cancel_left ..))
  have chip (x : X 4) : Splice.chip (x + X.cons Δ 0) = Splice.chip x := by
    unfold Splice.chip Splice.cutoff Wedge.Drum.ρ Wedge.Drum.v Wedge.Drum.θ Wedge.Drum.rel
    rw [i, X.tail_add, X.tail_cons, add_zero]
  constructor
  · change Periodic (splice hearth.g gU (Coal.burst Coal.still 0)) Δ
    intro x
    unfold splice
    rw [chip, pg, pb, pu]
  · intro x
    simp only [gClipReg, splice, Function.comp_apply, Pi.zero_apply]
    rw [chip, pg, i, rem]

end

epoch_bundle BF where
  choir := isChorale
  good := station_good
  period := station_period
  buf := Resolver.buffer
  basis := Resolver.Basis.usually
  echo := hearth_echo
  fw := slowForward

attribute [local instance] BF.choir BF.buf BF.basis

-- Uniform context for the rest of the proof (explicit ladder for price).

set_option linter.unusedSectionVars false
variable [Epoch] [Ladder] [BF]

open Resolver

theorem inn : InnerBook (roll RI) tuned := tapes.inner Mode.low.bounds

theorem basket : Coal.Basket 0 RI Coal.still :=
  Basis.coal.nominal Mode.low.bounds

theorem supply : Coal.Supply 0 RI Coal.still :=
  Basis.coal.supply .zero basket

theorem periods : Ev (Periodic gClip Δ ∧ Periodic gClipReg Δ ∧ Periodic flare Δ) := by
  evt [BF.good, BF.period, BF.echo, Basis.roster_.echo, supply.base, tapes.part.per_gPart,
    tapes.part.periodic, stories.raw.maps.periodic_inv, stories.raw.u.periodic]
    with good hp beam echo base pg pd inv pu
  have law : FrozenLink Set.univ Δ hearth.fr hearth.fr := by
    rw [← hp]
    simpa using! good.bg.setup.inner.periodic.base (D := Set.univ) 1
  obtain ⟨pb, pf⟩ := pulses_echo beam echo law pg
  obtain ⟨p, pr⟩ := splice_echo inv pd.rem pg pu pb
  rw [base.1] at pf
  exact ⟨p, pr, pf⟩

/-! ## CP estimates of the flares from the nominal plot -/

theorem cp : CP (slotWeight 0 (100*p)) flare := by
  have h : CP (slotWeight 0 (100*p)) (Coal.flare Coal.still 0) := by
    have j := supply.charges [] (by simp)
    unfold slotWeight
    simpa using! j
  obtain ⟨g, e, a⟩ := h
  exact ⟨g, (supply.base.and e).mono (fun z => z.1.1.symm.trans z.2), a⟩

theorem cp' : CP (fun _ => K.val ^ (0.00001 : ℝ)) flare := by
  have h := cp.grow (show 100*p ≤ 0.00001 by price only)
  unfold slotWeight at h
  simpa using! h

theorem bandFlare : (View.all K _).Band (root+500) (2*p) 0.0001 flare :=
  (cp.band_all le_rfl).mono le_rfl le_rfl (by price only)

theorem lowFlare : (View.all K _).Low (root/5) (-500*theta) flare :=
  ((cp.deep_all le_rfl).mono le_rfl le_rfl (by price only)).low

/-! ## The regular comparison field

In aligned coordinates this is just the mince (cutoff-splice down to the
axis) of the trimmed remainder. Thus one of the "ice" fields of the
canvas argument. The pricing there very nearly gives the desired band;
to recover unit strength up to order highN we compare with the stationary
solution. The reference in this comparison is the stationary remainder
near the outer edge; deep inside we use its regular witness (and if
the derivatives exist, the difference is tiny even on axis).
-/

open Wedge Splice Gauge

variable {x : ℋ (X 4)}

abbrev gauze : ℋ TenF := mince (uRemOn tuned) (uPartOn tuned)

theorem aligned : Ev (gClipReg ∘ chart = gauze) := by
  evt [chart_left] with h
  funext x
  change cut (chartInv (chart x)) • (uPartOn tuned (chartInv (chart x)) + 0)
    + (1-cut (chartInv (chart x))) • uRemOn tuned (chartInv (chart x)) = _
  rw [h]
  simp only [gauze, mince, add_zero, sub_smul, smul_sub, one_smul]
  abel

theorem ice : Ice .low 1 gauze (uPartOn tuned) :=
  icing_of (fun x => Ports.of_split ((inn.tiny.rem.order Mode.low.good
    (.all (show nTail-1 ≤ nTail by price only))) x))

def Tracks (x : ℋ (X 4)) (f : ℋ TenF) : Prop :=
  K.g.Sym highN f x 1 1 ∧
  (UCAt highN still.rem x → K.g.Sym highN (f - still.rem) x 1 (pay (-0.45*a)))

theorem Tracks.near {f g : ℋ TenF} (hf : Tracks x f)
    (h : K.g.Sym highN (g-f) x 1 (pay (-0.45*a))) : Tracks x g := by
  constructor
  · simpa using (h.mono (by dominance only)).add hf.1
  · intro hs
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using! h.add (hf.2 hs)

theorem Tracks.delta {f g : ℋ TenF} (hf : Tracks x f)
    (h : K.g.Sym highN (g-f) x (fun _ => RI) (H.val ^ (-0.60 : ℝ))) : Tracks x g :=
  hf.near (Rich.unit_cost h (by dominance only) (by unfold highN; dominance only))

theorem reserve : (highN : ℝ) ≤ nTail - 100 := by
  simpa only [highN, Nat.cast_add, Nat.cast_ofNat] using nTail_gt

theorem reference (hx : Wet x) (hd : Deep x) : Tracks x stillPart := by
  have st := BF.fw.tiny.rem
  have reg : K.g.Sym highN stillPart x 1 1 :=
    ((st x).regular hd.zoned).lower le_top
  refine ⟨reg, fun hu => ?_⟩
  by_cases hb : Ev (x ∈ ocean.under)
  · refine Sym.zero.via_thick (u := ocean.under) (fun n hn =>
      ((reg.uc n hn).and (hu n hn)).mono fun h => h.1.sub h.2)
      ((hb.and ocean_good.under_dense).mono fun h => h.2 h.1) ?_
    exact st.agrees.mono fun h =>
      .of_forall fun _ hy => (sub_eq_zero.mpr (h hy).symm).symm
  have hp : Polar x := by
    evt [hx, hd.zoned, Ev.not_iff.mpr hb, ocean_good.cover, ocean_good.under_axis]
      with hw hz hn cov ax
    have h : x ∈ ocean.under ∪ ocean.active := cov ▸ ⟨hw, hz⟩
    refine ⟨Or.resolve_left h hn, fun eq => hn ?_⟩
    have ex : ocean.axis (x 0) = x := by
      rw [Drum.axis, ← eq]
      exact Fin.cons_self_tail _
    exact ex ▸ ax _
  have tail : K.g.Sym highN (still.rem - stillPart) x (fun _ => 1 / ocean.ρ x)
      (1 * ocean.ρ x ^ nTail) :=
    ((st x).tail_aligned ocean_good hp).lower le_top
  have flip := tail.neg
  simp only [Pi.sub_apply, neg_sub] at flip
  refine Rich.unit_cost flip (by dominance only [hp.bd, hp.pos]) ?_
  dominance only [hd.radius.1, hp.pos, reserve]

theorem tracks (hx : Wet x) : Tracks x gauze := by
  by_cases hd : Deep x
  · have part : Tracks x (uPartOn tuned) :=
      (reference hx hd).delta (((inn.close.rem x).regular hd.zoned).lower le_top)
    refine part.near (Rich.unit_cost ((ice.inner hx hd).lower le_top) ?_ ?_)
    · dominance only [wheel_pos x, wheel_hi x]
    · simp only [Pi.one_apply, one_mul]
      unfold highN
      dominance only [wheel_pos x]
  have punct := hx.and ((fresh_or_deep x).resolve_right hd).punct
  have ord : (highN : ℝ) ≤ nTail := by price only [reserve]
  have st : Tracks x still.rem := by
    refine ⟨(BF.fw.tiny.rem x).sym_punct_low ocean_good punct ord, fun _ => ?_⟩
    simp only [sub_self]
    exact Sym.zero
  refine st.delta (((inn.close.rem x).sym_punct_low Mode.low.good punct ord).congr ?_)
  exact (mince_far (by dominance only [hd])).mono fun h => h.sub .rfl

theorem wet (hx : Ev (x ∈ trimPatch)) : Wet x :=
  On.wet (hx.mono fun h => h.1)

theorem reg : (View.of K trimPatch).Band highN (1.6*p) 0 (gClipReg ∘ chart) := by
  intro m x hx
  have hw := wet hx
  evrw [aligned]
  rw [zero_add, max_eq_left (by price only : 0 ≤ 1.6*p)]
  change K.g.Sym _ _ _ _ (1 * pay _)
  by_cases hm : m ≤ highN
  · rw [Nat.sub_eq_zero_of_le hm]
    exact ((tracks hw).1.lower (by exact_mod_cast hm)).mono (by dominance only)
  refine ((ice.rich hw).band_sharp le_rfl m).mono ?_
  have hz : 1 ≤ m - highN := by omega
  simp only [Pi.one_apply, one_mul]
  exact ((K.pow_mag _).bd.mono (by price only [hz])).dom

theorem low (hx : Ev (x ∈ trimPatch)) (hs : UCAt highN still.rem x) :
    K.g.Sym highN (gClipReg ∘ chart - still.rem) x 1 (pay (-0.45*a)) := by
  evrw [aligned]
  exact (tracks (wet hx)).2 hs

/-! ## The clearance gap

A lit birth in its lane stays out of the angular gap; its season also
keeps it off the tiniest radii. Thus no lit births, hence no pulse
even as a germ; combine with outer clearance in the splice overlap.
-/

theorem uncut : Ev (∀ x : X 4, K.val ^ (-0.399*p) ≤ size (chartInv x) →
    gClip =ᶠ[𝓝 x] gU) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  have far : ¬ K.Bd (-0.4*p) (size (chartInv x)) := by dominance only [hx]
  evt [inv_tendsto (chartInv x), chart_right, cut_far far] with c h z
  rw [h] at c
  have hc : chip =ᶠ[𝓝 x] fun _ => 0 := z.comp_tendsto c
  filter_upwards [hc] with y hy
  rw [gClip, splice, hy, zero_smul, sub_zero, one_smul, zero_add]

abbrev gap [Cur] (x : X 4) :=
  0.0005 * rimWidth * ocean.ρ x ≤ |ocean.v x|
abbrev Clear (x : ℋ (X 4)) :=
  Ev (gap x) ∨ Tiny x

theorem nogap (h : ¬ Ev (gap x)) : K.g.Dom (size x) (ocean.ρ x) := by
  unfold gap at h
  simp only [size_eq]
  dominance only [h, rimWidth_mag.1, rho_nonneg x]

theorem clear (h : Ev (gap x ∨ ocean.ρ x ≤ K.val ^ (-1.1*p))) : Clear x := by
  apply or_iff_not_imp_left.mpr
  intro hn
  dominance only [(Ev.or_iff.mp h).resolve_left hn, nogap hn, rho_nonneg x]

theorem bursts (hc : Clear x) : Ev (Coal.burst Coal.still 0 =ᶠ[𝓝 (chart x)] 0) := by
  refine (torch_empty (m := .low) basket .zero (fun i hi => ?_)).slice
  refine Ev.not_iff.mp ?_ (hc.resolve_right hi.not_tiny)
  evt [hi.lane.gap] with h
  change |ocean.v x| < 0.00001 * rimWidth * ocean.ρ x at h
  unfold gap
  price only [h]

theorem outer (hx : Ev (x ∈ trimPatch)) (hc : Clear x) (hf : Fresh x) :
    Ev (gU =ᶠ[𝓝 (chart x)] uRemOn tuned ∘ chartInv) := by
  evt [tapes.clear, hx, hf.punct, hc.resolve_right hf.not_tiny, inv_tendsto x, chart_right]
    with h hx hp hg c r
  have e := h _ ⟨hx.1, hp⟩ (hx.2.trans
    (Real.rpow_le_rpow_of_exponent_ge rimDelta_pos rimDelta_lt_one.le (by price only))) hg
  filter_upwards [e.comp_tendsto c] with y hy
  simpa only [Function.comp_apply, r y] using! hy

theorem cleared (hx : Ev (x ∈ trimPatch)) (hc : Clear x) :
    Ev (gClip =ᶠ[𝓝 (chart x)] gClipReg) := by
  change Ev (splice hearth.g gU (Coal.burst Coal.still 0) =ᶠ[𝓝 (chart x)] gClipReg)
  by_cases hf : Fresh x
  · evt [bursts hc, outer hx hc hf] with b u
    filter_upwards [b, u] with y hy e
    rw [gClipReg, splice, splice, hy, e]
  · evt [bursts hc, cut_frost (frost_of_not hf), inv_tendsto x] with b h c
    filter_upwards [b, h.comp_tendsto c] with y hy e
    change chip y = 1 at e
    rw [gClipReg, splice, splice, hy, e, sub_self, zero_smul, zero_smul]

theorem clip : ClipPatch where
  per := periods.mono fun h => h.1
  per_reg := periods.mono fun h => h.2.1
  per_flare := periods.mono fun h => h.2.2
  reg := reg
  low := low
  uncut := uncut
  clear := Ev.forall_imp.mpr fun _ hx => Ev.imp_iff.mpr fun h => cleared hx (clear h)
  off_flare := cp.off_wedge
  band_flare := bandFlare
  low_flare := lowFlare
  cp_flare := cp'

/-! ## Quadratic clearance cost

Both fields have the same regular witness in the depth accounting.
Use a zero-stroke fabric at plot center for the clip, our ice for the
regular variant. Both tails already pay many powers of wheel depth!
-/

theorem wheel_cost (hx : Wet x) {s : ℋ Strokes} {Q : ℋ Bobbin}
    (f : Fabric .low 0 s Q) :
    K.g.Dom (gClip (chart x) - gauze x) (wheel x ^ 2) := by
  evrw [← f.base_value (.inl hx)]
  by_cases hf : Far x
  · exact (((f.observed (.inl hx)).1.value target_bench).sub (tracks hx).1.val).trans
      (by dominance only [hf.wheel_lo])
  have clip := ((f.whole (.inl hx)).tail_at (.inl hx) hf).value target_bench
  have reg := (ice.wheel_tail hx hf).val
  have pos := wheel_pos x
  have hi := wheel_hi x
  refine ((clip.trans (show K.g.Dom (tail x) (wheel x ^ 2) from by dominance only [pos, hi])).sub
    (reg.trans ?_)).congr ?_
  · simp only [Pi.one_apply, one_mul]
    dominance only [pos, hi, nTail_gt]
  · evt [Strokes.regular_zero s, chart_left] with e h
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, e]
    change _ - uPartOn tuned (chartInv (chart x)) - _ = _
    rw [h, sub_sub_sub_cancel_right]

theorem cost (hx : Ev (x ∈ trimPatch)) :
    K.g.Dom ((gClip - gClipReg) (chart x)) (ocean.ρ x ^ 2) := by
  by_cases hc : Clear x
  · exact Dom.zero.congr ((cleared hx hc).mono fun h => (sub_eq_zero.mpr h.eq_of_nhds).symm)
  obtain ⟨gap, tiny⟩ := not_or.mp hc
  have radius : K.g.Dom (wheel x) (size x) := by
    unfold wheel
    dominance only [nontiny_lo tiny, size_nonneg x]
  obtain ⟨_, f⟩ := still_play
  change K.g.Dom (_ - (gClipReg ∘ chart) x) _
  evrw [aligned]
  exact (wheel_cost (wet hx) f).trans ((radius.trans (nogap gap)).pow 2)

end Hem

-- end internal

public theorem clipPatch : Usually ClipPatch := /-impl-/ by
  refine (ladder.and Hem.BF.usually).mono ?_
  rintro _ ⟨_, _⟩
  exact Hem.clip

/-- Quadratic bound for the difference, even off the clearance gap. -/
public theorem trim_cost : Usually (∀ y : ℋ (X 4), Ev (y ∈ trimPatch) →
    K.g.Dom ((gClip - gClipReg) (chart y)) ((drum 95).ρ y ^ 2)) := /-impl-/ by
  refine (ladder.and Hem.BF.usually).mono ?_
  rintro _ ⟨_, _⟩
  exact fun _ => Hem.cost

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
