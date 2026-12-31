module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Dark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Noon

/-!
# Charging the outer expansion and making the splice

* Fresh shell estimates from the ribbon ledger.
* Rebasing acceleration around plot center (negligible uncut residual).
  See `Fabric.stamp`, `core_balance`, `outer_balance`.
* Estimates on the **whole** field spliced from the outer and pulse constructions,
  and its cool variant. See `Fabric.whole`, `cool`, `observed`.
  `Fabric.clip_in`: on Deep, error estimate on whole minus (regular plus pulses).

To compute the acceleration of the splice, see `Balance`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

noncomputable section

open scoped Dominance EvRW
open ER Wedge Packet Filter Topology Function
open scoped Accelerate
set_option synthInstance.maxSize 512

variable [Epoch]

-- We work in uniform context (`Ladder`, `Buffer`, `Basis`) for convenience;
-- not minimizing hypotheses for internal steps.

set_option linter.unusedSectionVars false

variable [Ladder] [Buffer] [Basis]
variable {m : Mode} {s : ℋ Strokes} {Q : ℋ Bobbin} {γ : ℋ ℝ}
variable {x : ℋ Event}

/-! ## Shape and charge -/

public lemma tail_one (x : ℋ Event) : K.g.Dom (tail x) 1 := by
  dominance only [wheel_pos x, wheel_hi x]

public lemma Deep.tail_small (hd : Deep x) : ¬ K.Lo 0 (Resolver.tail x) := by
  dominance only [wheel_pos x, hd.wheel_bd]

lemma Polar.density_tail (hp : Polar x) : K.g.Dom (ocean.ρ x ^ density) (tail x) := by
  dominance only [hp.rho_wheel, hp.pos, wheel_pos x, wheel_hi x, density_lo]

namespace Figure

variable {a b : ℋ Film}

public lemma split (h : Figure γ a b x) (hx : Wet x ∨ Tiny x) (hf : ¬ Far x) :
    Like a b (chart x) ∨ Mid x ∧ ¬ Tiny x := by
  by_cases ht : Tiny x
  · exact .inl (h.tiny ht)
  rcases (hx.resolve_right ht).region hf ht with e | e
  · exact .inr ⟨e, ht⟩
  · exact .inl (h.lower e)

public lemma tail_at (h : Figure γ a b x) (hx : Wet x ∨ Tiny x) (hf : ¬ Far x) :
    Seen (bench γ x) (a-b) (tail x) := by
  rcases h.split hx hf with e | ⟨p, _⟩
  · exact Seen.zero.congr target_bench e.sub_zero
  · exact h.cold p

lemma observed (h : Figure γ a b x) (hx : Wet x ∨ Tiny x)
    (hb : Zoned x → Seen (bench γ x) b 1) :
    Seen (bench γ x) a 1 := by
  by_cases hf : Far x
  · exact h.warm hf
  simpa using ((h.tail_at hx hf).mono (tail_one x)).add (hb (zone_of_near hf))

lemma safe (h : Figure γ a b x) (hx : Wet x ∨ Tiny x) (hd : Deep x)
    (hb : SafeValue (b 0 (chart x))) : SafeValue (a 0 (chart x)) := by
  refine hb.shift ?_
  have p : K.g.Dom (a 0 (chart x) - b 0 (chart x)) (tail x) :=
    (h.tail_at hx hd.not_far).value target_bench
  apply cv_zero_iff.mpr
  dominance only [p, hd.tail_small]

end Figure

namespace Fabric
variable (h : Fabric m γ s Q)
include h

public lemma slow (hx : Zoned x) :
    Seen (flat .simple (pricePC γ (x 0)) (chart x) m.cap) s.regular 1 :=
  (h.rig.regular hx).zoom (Zoom.cost le_top (cost_price γ _) (fun _ => .refl))

public lemma observe {a : ℋ Film} (hx : Wet x ∨ Tiny x)
    (hf : Figure γ a s.regular x) :
    Seen (bench γ x) a 1 :=
  hf.observed hx fun z => (h.slow z).zoom (Zoom.enlarge fun _ => m.cap_wheel x)

/-! ## The host on Fresh -/

public lemma host_bay (hx : Bay x) :
    Seen (flat .simple (pricePC γ (x 0)) (chart x) m.cap) s.host 1 :=
  ((h.bond _).warm hx).zoom (Zoom.cost le_top (cost_price γ _) (fun _ => .refl))

public lemma host_mid (p : Mid x) :
    Seen ((box .simple (pricePC γ (x 0)) x (m.slow.cap x)).through s.chartP)
      (s.host - s.regular) (tail x) :=
  (((h.bond _).cold p).mono p.1.density_tail).zoom
    (Zoom.cost le_top (cost_price γ _) (fun _ => .refl))

public lemma host_chill (hx : Wet x) (hf : Fresh x) :
    Chill m γ s.host s.regular x where
  warm k := (h.host_bay ⟨hx, k⟩).zoom (Zoom.enlarge fun _ => m.cap_wheel x)
  lower := (h.bond _).lower
  tiny ht := (hf.not_tiny ht).elim
  cold p := (h.host_mid p).zoom (h.box_bench p.1 hf.not_tiny)
  tipped p _ := (h.host_mid p).zoom (h.box_seat p.1 hf.not_tiny)

/-! ## Uncut center -/

lemma outer_zero :
    Ev (∀ y, chartInv y ∈ ocean.wedge → s.outer Q 0 y = gU y) := by
  have a : Ev (s.waves Q 0 = uWavesOn tuned) := h.played.waves
  evt [host_value s, a, tapes.total] with e a k
  intro y hy
  change s.host 0 y + s.waves Q 0 y = gUOn tuned y
  rw [e y hy, a, k]
  rfl

lemma outer_base (hx : Wet x) :
    Ev ((s.outer Q 0) (chart x) = gU (chart x)) := by
  evt [hx, h.outer_zero, chart_left] with hx e l
  exact e _ (by rwa [l x])

public lemma outer_germ (hx : On x) (ht : ¬ Tiny x) :
    Ev (s.outer Q 0 =ᶠ[𝓝 (chart x)] gU) := by
  evt [h.outer_zero, hx.strict (punct_tiny ht), inv_tendsto x] with e w t
  filter_upwards [t.eventually w] with y hy using e y hy

public lemma lower_base (hx : Ev (x ∈ ocean.under)) :
    Ev (gU (chart x) = (s.regular 0) (chart x)) := by
  have hw : Wet x := by
    evt [hx, ocean_good.under_wedge] with hx e
    exact e hx
  evt [h.outer_base hw, (h.away (h.below_zone hx)).value,
    Strokes.host_zero s, Strokes.regular_zero s, (tapes.inner m.bounds).host.agrees,
    hx, chart_left] with e o t b a hx l
  rw [← e, o, t, b]
  exact a (show chartInv (chart x) ∈ ocean.under by rwa [l x])

/-! ## Ribbon waves -/

lemma center_point (x : ℋ Event) :
    Ev ((h.center h.rotor.p).chart x = chart x) :=
  h.center_chart.mono fun e => congrFun e x

lemma paid (hf : Fresh x) :
    h.rotor.Paid (Winding.pc γ) ((h.center h.rotor.p).chart x) := by
  evrw [h.center_point x]
  exact (h.fresh hf).1

lemma wave (hf : Fresh x) :
    h.rotor.WaveAt h.center (Winding.pc γ) (s.waves Q) x :=
  h.ledger.waves (h.paid hf)

end Fabric

public lemma far_rel (hx : Far x) : K.Lo 0 ‖(drum 100).rel x‖ := by
  change K.Lo 0 ‖ocean.rel x‖
  dominance only [far_iff.mp hx]

lemma gain_one : K.g.Dom Reel.gain 1 := by
  unfold Reel.gain
  dominance only

lemma speed_wheel (x : ℋ Event) : K.g.Dom Reel.speed (wheelCost x) := by
  unfold Reel.speed
  dominance only [wheel_hi x, wheel_pos x]

lemma speed_plot (γ t : ℋ ℝ) (j : Fin 2) :
    K.g.Dom ((Reel.speed • Winding.pc γ t) j) (pricePC γ t j) := by
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold Reel.speed Winding.pc pricePC rate
  dominance only

lemma wave_charge (hp : Polar x) (hf : Fresh x) (γ : ℋ ℝ) (j : Fin 2) :
    K.g.Dom (Reel.bill (Winding.pc γ (x 0)) (ocean.ρ x) j) (pricePC γ (x 0) j) := by
  simp only [Reel.bill, Pi.smul_apply, smul_eq_mul]
  unfold Reel.speed Winding.pc pricePC rate
  dominance only [hp.size, hp.pos, hf]

lemma gain_density (hp : Polar x) :
    K.g.Dom (Reel.gain * ocean.ρ x ^ density) (tail x) := by
  simpa using gain_one.mul hp.density_tail

lemma Tipped.ledger (hx : Tipped x) :
    Ev (ocean.ρ x ≤ H.val ^ (-(1000/α))) := by
  unfold Tipped Fourth.Drop.Tip.L' at hx
  dominance only [hx, rho_nonneg x]

namespace Fabric
open scoped Price
variable (h : Fabric m γ s Q)
include h

lemma wave_warm (hx : Far x) : Seen (bench γ x) (s.waves Q) 1 := by
  have w := (h.wave hx.fresh).macro_lab (far_rel hx)
  evrw [h.center_point x] at w
  have a : Seen (flat .simple (Reel.speed • Winding.pc γ (x 0)) (chart x) Reel.speed)
      (s.waves Q) Reel.gain := w
  exact (a.zoom (Zoom.cost le_rfl (speed_plot γ _) (fun _ => speed_wheel x))).mono gain_one

lemma wave_cold (hp : Polar x) (hf : Fresh x) :
    Seen (bench γ x) (s.waves Q) (tail x) := by
  have a : Seen ((box .simple (Reel.bill (Winding.pc γ (x 0)) (ocean.ρ x))
      x (fun _ => Reel.speed)).through s.chartP)
      (s.waves Q) (Reel.gain * ocean.ρ x ^ density) := (h.wave hf).tail hp
  refine (a.mono (gain_density hp)).zoom (Zoom.trans (Zoom.plot (wave_charge hp hf γ))
    (h.deck_bench (hp.deck hf.not_tiny) (speed_wheel x) (fun _ => ?_)))
  change K.g.Dom Reel.speed (wheelCost x * _)
  unfold Reel.speed
  dominance only [hp.wheel_rho hf.lo, wheel_pos x, hp.offset]

lemma wave_tipped (hp : Polar x) (hf : Fresh x) (ht : Tipped x) :
    Seen (seat γ x m.cap) (s.waves Q) (tail x) := by
  have a : Seen ((box .simple (Reel.bill (Winding.pc γ (x 0)) (ocean.ρ x))
      x (X.cons m.cap (fun _ => Reel.speed))).through s.chartP)
      (s.waves Q) (Reel.gain * ocean.ρ x ^ density) := (h.wave hf).deep hp ht.ledger
  apply h.deck_fixed (hp.deck hf.not_tiny) (ceiling_fare (fare_cap m))
  refine (a.mono (gain_density hp)).zoom (Zoom.cost le_rfl (wave_charge hp hf γ) ?_)
  intro i
  cases i using Fin.cases with
  | zero => exact .refl
  | succ _ =>
    change K.g.Dom Reel.speed (H.val ^ 6)
    unfold Reel.speed
    dominance only

lemma outer_tail :
    Ev (s.outer Q - s.regular = (s.host - s.regular) + s.waves Q) :=
  Ev.all (add_sub_right_comm ..)

lemma outer_chill (hx : Wet x) (hf : Fresh x) :
    Chill m γ (s.outer Q) s.regular x where
  warm k := ((h.host_chill hx hf).warm k).add (h.wave_warm k)
  lower := h.outer_lower
  tiny ht := (hf.not_tiny ht).elim
  cold p := (((h.host_chill hx hf).cold p).add (h.wave_cold p.1 hf)).of_eq h.outer_tail
  tipped p t :=
    (((h.host_chill hx hf).tipped p t).add (h.wave_tipped p.1 hf t)).of_eq h.outer_tail

/-! ## Fresh ledger charge -/

lemma noise (hf : Fresh x) :
    SplitPlotAt K.g m.slow ⊤ nTail (fun _ => Reel.gain) (Winding.pc γ)
      (s.noise Q) 0 0 x :=
  h.ledger.noise (h.paid hf)

/-- The noise estimate even has one extra ρ power: we discard that luxury. -/
public lemma noise_stamp :
    Stamp m .simple (Winding.pc γ (x 0)) Reel.gain (s.noise Q) 0 x where
  regular _ := Seen.zero
  warm hx := (h.noise hx.2.fresh).sym_far m.good hx.1 (far_iff.mp hx.2)
  cold hp hf := ((h.noise hf).tail hp.1).mono (.mul .refl (by
    change K.g.Dom (ocean.ρ x ^ nTail) _
    dominance only [hp.1.pos, hp.1.bd]))
  lower hb hf := by
    evt [hb, (h.noise hf).agrees] with hb a
    filter_upwards [a (interior_subset hb), continuousAt_snd
      (mem_interior_iff_mem_nhds.mp hb)] with z e hz using e hz

public lemma raw_stamp :
    Stamp m ⊤ (Winding.cost γ (x 0)) wool s.raw s.cert x :=
  (h.bond _).stamp

public lemma bill_stamp :
    Stamp m .simple (Winding.pc γ (x 0)) wool (s.bill Q) s.cert x := by
  have e : K.g.Dom Reel.gain wool := by unfold Reel.gain; dominance only
  simpa only [add_zero] using!
    (h.raw_stamp.mono .refl le_top (cost_pc γ _)).add
      (h.noise_stamp.mono e le_rfl (fun _ => .refl))

public lemma stamp :
    Stamp m .simple (pricePC γ (x 0)) wool (s.skin Q) s.core x :=
  (h.bill_stamp.mono .refl le_rfl (pc_price γ _)).rebase h

/-! ## Center of ledger is negligible

For the `core` balance we only need the regular witness at deep points.
For the outer balance we can use the full uncut residual.
-/

lemma center_bill :
    Ev (s.bill Q 0 = (uDraftOn tuned).acc + uNoiseOn tuned ∘ chart) := by
  have t : Ev (h.rotor.noise 0 = _) := h.played.noise
  evt [Strokes.raw_zero s, t] with e t
  change s.raw 0 + h.rotor.noise 0 ∘ s.chartP 0 = _
  rw [e, t, s.chart_zero]

lemma residual (b : ℝ) :
    Mode.low.spool.Force (fun _ => pay b) (s.bill Q 0) := by
  evrw [h.center_bill]
  exact tapes.residual b

lemma split_raw :
    Splits K.g Mode.low.slow kAcc (nTail-1) 1 (s.raw 0) (s.cert 0) := by
  evrw [Strokes.raw_zero s, Strokes.cert_zero s]
  exact tapes.reg

lemma center_under (hx : Ev (x ∈ ocean.under)) :
    Ev (s.bill Q 0 x = s.cert 0 x) := by
  have p : h.rotor.Paid (Winding.pc γ) ((h.center h.rotor.p).chart x) := by
    evrw [h.center_point x]
    exact fun l y a => (Ev.not_iff.mp (h.below_zone hx) (h.zone_iff.mpr ⟨l, y, a⟩)).elim
  have a : Ev (s.noise Q 0 x = 0) := by
    evt [(h.ledger.noise p).agrees, hx] with e hx
    exact (e hx).self_of_nhds hx
  evt [a, hx, h.split_raw.agrees] with a hx r
  change s.raw 0 x + s.noise Q 0 x = _
  rw [a, add_zero]
  exact r hx

/-- Compare `cert` at center to a small regular witness for the residual.
They agree below, hence by flatness through tiny error deep. -/
lemma cert_negl (hd : Deep x) (b : ℝ) :
    K.g.Sym ⊤ (s.cert 0) x (fun _ => Mode.low.cap) (pay b) := by
  let c := min b 0
  obtain ⟨B, k⟩ := h.residual c
  have e : Ev (Set.EqOn (s.cert 0 - B) 0 ocean.under) := by
    simp only [Set.EqOn, Ev.forall_iff, Ev.imp_iff]
    intro y hy
    evt [hy, h.center_under hy, k.agrees] with hy a u
    exact sub_eq_zero.mpr (a.symm.trans (u hy))
  have v : K.g.Dom (pay c) 1 := by dominance only [show c ≤ 0 from min_le_right ..]
  have a := Mode.low.flat (w := 1)
    (fun y hy => ((h.split_raw y).regular hy).sub (((k y).regular hy).mono v)) e hd c
  simp only [Pi.one_apply, one_mul] at a
  simpa using (a.add ((k x).regular hd.zoned)).mono
    (by dominance only [show c ≤ b from min_le_left ..])

lemma bill_negl (hx : Wet x) (hf : Fresh x) (b : ℝ) :
    K.g.Sym ⊤ (s.bill Q 0) x (fun _ => wheelCost x) (pay b) := by
  obtain ⟨_, k⟩ := h.residual b
  have lo : Ev (x ∈ ocean.active) → K.g.Dom (wheel x) (ocean.ρ x) :=
    fun ha => Polar.wheel_rho (ha.and hf.punct) hf.lo
  have pos : 0 ≤ nTail-1 := by price only [nTail_gt]
  refine ((k x).sym_punct Mode.low.good hx (wheel_pos x)
    (by dominance only [wheel_hi x]) lo pos).cost (fun _ => ?_)
  change K.g.Dom (Mode.low.cap / wheel x) _
  dominance only [Mode.low.cap_glint]

/-! ## Balances -/

public lemma core_balance (hd : Deep x) (b : ℝ) :
    Seen (bench γ x)
      (fun q => (s.law q).base.F (s.regular q) - restore s.core q) (pay b) := by
  have a : Like (pull s.cert s.backP) (fun q => (s.law q).base.F (s.regular q)) (chart x) :=
    (h.rig.arch x).undo _
  have e := (h.cert_negl hd b).cost (fun _ => Mode.low.cap_wheel x)
  exact (h.rebase_error hd.zoned.full e).congr target_bench (a.symm.sub .refl)

lemma back (x : ℋ Event) : Ev ((h.center h.rotor.p).back (chart x) = x) := by
  evt [h.center_back, chart_left] with e l
  show (h.center 0).back (chart x) = x
  exact (congrFun e _).trans (l x)

lemma equation (hx : On x) (hf : Fresh x) (b : ℝ) :
    Seen (flat .simple (Winding.pc γ (x 0)) (chart x) 1)
      (fun q => (s.law q).F (s.outer Q q)
        - (s.law q).F (s.host q) - h.rotor.noise q) (pay b) := by
  obtain ⟨p, j⟩ := h.fresh hf
  refine h.ledger.equation_high p ?_ ?_ j b
  · evrw [h.back x]
    exact hx
  · evrw [h.back x]
    change ¬ K.Negl (Splice.size x)
    dominance only [hf]

lemma back_bill (x : ℋ Event) : Like (pull (s.bill Q) s.backP)
    (fun q => (s.law q).F (s.host q) + h.rotor.noise q) (chart x) :=
  (h.rig.arch x).undo (fun q => (s.law q).F (s.host q) + h.rotor.noise q)

/-- On Fresh the ledger law charges `bill`.
Subtracting the base costs negligibly, giving the `skin` charge. -/
public lemma outer_balance (hx : On x) (hf : Fresh x) (b : ℝ) :
    Seen (bench γ x)
      (fun q => (s.law q).F (s.outer Q q) - restore (s.skin Q) q) (pay b) := by
  have c : K.g.Dom (1 : ℋ ℝ) (wheelCost x) := m.cap_big.trans (m.cap_wheel x)
  have a := h.rebase_error hx.wet.full (h.bill_negl hx.wet hf b)
  have e := a.congr target_bench ((h.back_bill x).symm.sub Like.refl)
  refine (Seen.add ((h.equation hx hf b).zoom ?_) e).of_eq ?_
  · exact Zoom.cost le_rfl (pc_price γ _) (fun _ => c)
  · evt []
    funext q
    simp [Strokes.skin, sub_sub]

end Fabric

/-! ## Splicing -/

open Splice

public lemma Far.not_deep (h : Far x) : ¬ Deep x := fun k => k.not_far h

lemma Tiny.not_fresh (h : Tiny x) : ¬ Fresh x := fun k => k.not_tiny h

lemma chip_one (hf : ¬ Fresh x) :
    Ev (chip =ᶠ[𝓝 (chart x)] 1) := by
  evt [cut_frost (frost_of_not hf), inv_tendsto x] with e t
  exact e.comp_tendsto t

lemma chip_zero (hd : ¬ Deep x) :
    Ev (chip =ᶠ[𝓝 (chart x)] 0) := by
  evt [cut_far (x := x) (by dominance only [hd]), inv_tendsto x] with e t
  exact e.comp_tendsto t

lemma chip_bench (hp : Polar x) (hf : Fresh x) :
    Seen (bench γ x) (fun _ => chip) 1 :=
  Seen.of_slice (hp.wet.full.lab_sym (fair_wheel x) (hp.cut hf))

lemma chip_seat (hp : Polar x) :
    Seen (seat γ x m.cap) (fun _ => chip) 1 := by
  have e : K.g.Sym ⊤ (fun y => chip (chart (ocean.boxMap x y)))
      (ocean.boxPt x) (ceiling m.cap) 1 := by
    refine ((cut_box hp).cost (fun i => m.cap_big.trans
      (ceiling_fare (fare_cap m) i).1)).congr ?_
    evt [chart_left] with l
    exact Eventually.of_forall fun y => congrArg cut (l _)
  exact e.liftRight.mask (by intro _ _; trivial)

/-! ## Blending -/

@[expose] public def blend [Cur] (f g : Film) : Film :=
  fun q y => chip y • f q y + (1-chip y) • g q y

variable {f g b : ℋ Film} {w : ℋ ℝ}

lemma blend_inner (hf : ¬ Fresh x) :
    Like (blend f g) f (chart x) := by
  evt [chip_one hf] with e
  filter_upwards [e.comp_tendsto continuousAt_snd] with z hz
  change chip z.2 = 1 at hz
  simp [uncurry, blend, hz]

lemma blend_outer (hd : ¬ Deep x) :
    Like (blend f g) g (chart x) := by
  evt [chip_zero hd] with e
  filter_upwards [e.comp_tendsto continuousAt_snd] with z hz
  change chip z.2 = 0 at hz
  simp [uncurry, blend, hz]

lemma blend_like (h : Deep x → Like f b (chart x))
    (k : Fresh x → Like g b (chart x)) :
    Like (blend f g) b (chart x) := by
  have o := fresh_or_deep x
  by_cases hd : ¬ Deep x
  · exact (blend_outer hd).trans (k (o.resolve_right hd))
  push Not at hd
  by_cases hf : ¬ Fresh x
  · exact (blend_inner hf).trans (h hd)
  push Not at hf
  -- Overlap.
  evt [h hd, k hf] with e t
  filter_upwards [e, t] with z e t
  simp only [uncurry] at e t
  simp [uncurry, blend, e, t, ← add_smul]

lemma blend_seen {G : Glass} (hx : G.Targets (chart x))
    (hs : Overlap x → Seen G (fun _ => chip) 1)
    (h : Deep x → Seen G (f - b) w) (k : Fresh x → Seen G (g - b) w) :
    Seen G (blend f g - b) w := by
  by_cases hd : ¬ Deep x
  · exact (k ((fresh_or_deep x).resolve_right hd)).congr hx ((blend_outer hd).sub .refl)
  push Not at hd
  by_cases hf : ¬ Fresh x
  · exact (h hd).congr hx ((blend_inner hf).sub .refl)
  push Not at hf
  have e := (hs ⟨hd, hf⟩).smul ((h hd).sub (k hf))
  simp only [one_mul] at e
  refine (e.add (k hf)).of_eq ?_
  evt []
  funext q y
  change (chip y • f q y + (1-chip y) • g q y) - b q y =
    chip y • ((f q y - b q y) - (g q y - b q y)) + (g q y - b q y)
  simp only [sub_sub_sub_cancel_right, sub_smul, smul_sub, one_smul, ← add_sub_assoc,
    sub_add_eq_add_sub]

lemma Figure.blend (h : Deep x → Figure γ f b x)
    (k : Fresh x → Figure γ g b x) :
    Figure γ (blend f g) b x where
  warm z := ((k z.fresh).warm z).congr target_bench (blend_outer z.not_deep)
  cold z := blend_seen target_bench (fun u => chip_bench z.1 u.2)
    (fun d => (h d).cold z) (fun d => (k d).cold z)
  lower z := blend_like (fun d => (h d).lower z) (fun d => (k d).lower z)
  tiny z := blend_like (fun d => (h d).tiny z) (fun d => (k d).tiny z)

lemma Chill.blend (h : Deep x → Chill m γ f b x)
    (k : Fresh x → Chill m γ g b x) :
    Chill m γ (blend f g) b x where
  toFigure := Figure.blend (fun d => (h d).toFigure) (fun d => (k d).toFigure)
  tipped z t := blend_seen target_seat (fun _ => chip_seat z.1)
    (fun d => (h d).tipped z t) (fun d => (k d).tipped z t)

lemma Figure.inner (h : Figure γ f 0 x) (hd : Deep x) :
    Figure γ (b + f) b x where
  warm z := (hd.not_far z).elim
  cold z := by simpa using h.cold z
  lower z := by simpa using Like.refl (f := b) |>.add (h.lower z)
  tiny z := by simpa using Like.refl (f := b) |>.add (h.tiny z)

lemma Chill.inner (h : Chill m γ f 0 x) (hd : Deep x) :
    Chill m γ (b + f) b x where
  toFigure := h.toFigure.inner hd
  tipped z t := by simpa using h.tipped z t

/-! ## Clipped estimates -/

namespace Fabric
variable (h : Fabric m γ s Q)
include h

public lemma whole (hx : Wet x ∨ Tiny x) :
    Figure γ (s.clip Q) s.regular x :=
  Figure.blend (fun d => (h.spark_shape d).inner d)
    (fun f => (h.outer_chill (hx.resolve_right f.not_tiny) f).toFigure)

public lemma cool (hx : Wet x ∨ Tiny x) :
    Chill m γ (s.clipCool Q) s.regular x :=
  Chill.blend (fun d => (h.spark_chill d).inner d)
    (fun f => h.outer_chill (hx.resolve_right f.not_tiny) f)

public lemma clip_out (hd : ¬ Deep x) :
    Like (s.clip Q) (s.outer Q) (chart x) :=
  blend_outer hd

public lemma cool_out (hd : ¬ Deep x) :
    Like (s.clipCool Q) (s.outer Q) (chart x) :=
  blend_outer hd

/-- Macro off the tapes: agrees with the host. -/
public lemma off_patch (hx : Bay x) (ha : Ev (chart x ∉ album.zone (uTubeOn tuned))) :
    Like (s.clip Q) s.host (chart x) :=
  (h.clip_out hx.2.not_deep).trans (h.away ha)

public lemma zone_patch (hx : Ev (x ∈ readPatch)) : Ev (x ∉ album.zone (uTubeOn tuned)) := by
  evt [hx, h.support.patch, h.zone] with hx p e
  rw [← e]
  exact Set.disjoint_right.mp p hx

public lemma observed (hx : Wet x ∨ Tiny x) :
    Seen (bench γ x) (s.clip Q) 1 ∧ SafeValue (s.clip Q 0 (chart x)) := by
  refine ⟨h.observe hx (h.whole hx), ?_⟩
  by_cases hd : Deep x
  · exact (h.whole hx).safe hx hd (hd.zoned.safe s)
  have hw : Wet x := hx.resolve_right (fun t => hd t.deep)
  refine (uncut_safe (chart x)).congr ?_
  evt [(h.clip_out hd).value, h.outer_base hw] with e t
  exact e.trans t

public lemma clip_in (hx : Wet x) (hd : Deep x) :
    Seen (bench γ x) (s.clip Q - (s.regular + s.spark)) (err x (-1200)) := by
  change Seen _ (blend (s.regular + s.spark) (s.outer Q) - _) _
  by_cases hp : Polar x
  · exact blend_seen target_bench (fun u => chip_bench hp u.2)
      (by intro; simp only [sub_self]; exact Seen.zero) (fun hf => h.overlap hp ⟨hd, hf⟩)
  refine Seen.zero.congr target_bench ((blend_like (fun _ => .refl) ?_).sub_zero)
  intro hf
  have hb := (hx.region hd.not_far hf.not_tiny).resolve_left (fun w => hp w.1)
  exact (h.outer_lower hb).trans (((h.spark_shape hd).inner hd).lower hb).symm

/-! ## Clipped center -/

public lemma cool_zero : Ev (s.clipCool Q 0 = s.clip Q 0) := by
  have a := h.supply.base
  have b := (Basis.coal.supply h.weight h.supply.cool).base
  have e : Ev (s.cool 0 = s.spark 0) := by
    evt [a, b]
    exact b.2.trans a.2.symm
  evt [e]
  exact congrArg (splice (s.regular 0) (s.outer Q 0)) e

lemma base_on : Ev (∀ y, s.outer Q 0 y = gU y ∨ chip y = 1 → s.clip Q 0 y = gClip y) := by
  evt [Strokes.regular_zero s, h.supply.base] with e b
  change s.regular 0 = hearth.g at e
  intro y t
  change splice (s.regular 0) (s.outer Q 0) (Coal.burst s.coal 0) y = gClip y
  rw [e, b.2]
  rcases t with t | t <;> simp [gClip, splice, t]

public lemma base_value (hx : Wet x ∨ Tiny x) :
    Ev (s.clip Q 0 (chart x) = gClip (chart x)) := by
  rcases hx with hw | ht
  · evt [h.base_on, h.outer_base hw] with e r
    exact e _ (.inl r)
  · evt [h.base_on, chip_one ht.not_fresh] with e r
    exact e _ (.inr r.eq_of_nhds)

public lemma base (hx : On x) :
    Ev (s.clip Q 0 =ᶠ[𝓝 (chart x)] gClip) := by
  by_cases ht : Tiny x
  · evt [h.base_on, chip_one ht.not_fresh] with e r
    filter_upwards [r] with y hy using e _ (.inr hy)
  evt [h.base_on, h.outer_germ hx ht] with e r
  filter_upwards [r] with y hy using e _ (.inl hy)

end Fabric

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
