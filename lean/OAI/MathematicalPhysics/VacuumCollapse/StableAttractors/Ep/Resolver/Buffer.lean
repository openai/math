module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss

/-!
# The splice buffer

Geometry and bounds used to glue the inner pulses to the outer
solution. All estimates here work in aligned coordinates
(except `Rich` is flexible in its evaluation point).

* Basic regions, cutoff estimates.
* Icing lemma: from local tests (`Ports`) build an ice residual
  (after cutting with `mince`).
* Depth accounting: wheel price, paying for derivatives from tails
  (`Rich`). Applied to ice, get through-high-order tolerance
  comparing the field to its regular witness deep inside, and stability
  under a cut with a possibly different witness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Price Tactic.Generic
open scoped Accelerate
set_option synthInstance.maxSize 512
open Wedge Filter Topology

variable [Epoch]

/-! ## Premises -/

theorem Mode.bounds [Ladder] (m : Mode) : Ev (RI ≤ m.cap ∧ m.cap ≤ RSolver) := by
  have : Ev (RI ≤ RSolver) := by unfold RSolver; dominance only
  cases m
  · exact Ev.and (Ev.all le_rfl) this
  · exact Ev.and this (Ev.all le_rfl)

class Buffer : Prop where
  rims : Rims
  roll_ok (m : Mode) : m.spool.Ok

omit [Epoch] in
theorem buffer : Usually Buffer := by
  generic e =>
    have : Ladder := demand% ladder
    exact ⟨demand% rims, fun m => (demand% reels).roll_ok m.bounds⟩

@[expose] section

/-- Plain split geometry. Doesn't vary with mode: same underlying
drum as for both slow rates. -/
abbrev ocean : ℋ Slow := Spool.plain.slow
abbrev Mode.slow (m : Mode) : ℋ Slow := m.spool.slow

end

variable [Buffer]

theorem Mode.good (m : Mode) : GoodSlow K.g m.slow :=
  (Buffer.roll_ok m).good Buffer.rims

theorem ocean_good : GoodSlow K.g ocean :=
  Spool.plain_ok.good Buffer.rims

theorem ocean_sound : Ev ocean.toDrum.Sound := ocean_good.sound

private theorem ocean_weights : Weights rates := by
  obtain ⟨_, h⟩ := ocean_sound.exists
  exact h.weights

/-! ## Size geometry

Use splice size rather than `ρ` so that the regions and cutoff
work also on the part with small `ρ` and much larger `|v|`. The
anisotropic tail estimates themselves are used where `ρ` matches
splice size.
-/

open Splice

variable {x : ℋ (X 4)}

theorem rho_nonneg (x : ℋ (X 4)) : Ev (0 ≤ ocean.ρ x) :=
  ocean_sound.mono fun h => h.ρ_nonneg _

omit [Buffer] in
theorem size_nonneg (x : ℋ (X 4)) : Ev (0 ≤ size x) :=
  Ev.all <| le_max_of_le_right (abs_nonneg _)

omit [Buffer] in
theorem size_eq [Cur] (x : X 4) : size x = max (ocean.ρ x) |ocean.v x| := rfl

theorem rho_size (x : ℋ (X 4)) : K.g.Dom (ocean.ρ x) (size x) := by
  simp only [size_eq]
  dominance only [rho_nonneg x]

theorem active_size (hx : Ev (x ∈ ocean.active)) : K.g.Dom (size x) (ocean.ρ x) := by
  simp only [size_eq]
  dominance only [rho_nonneg x, ocean_good.v_dom hx]

theorem far_iff : K.Lo 0 (size x) ↔ K.g.Dom (1 : ℋ ℝ) ‖ocean.rel x‖ := by
  have h : K.g.Dom (1 : ℋ ℝ) (ocean.ρ x) ↔ K.g.Dom (1 : ℋ ℝ) ‖ocean.θ x‖ :=
    ocean_weights.one_dom_rho
  simp only [size_eq, Drum.norm_rel]
  by_cases hv : K.Lo 0 (ocean.v x)
  · constructor <;> intro <;> dominance only [hv, rho_nonneg x]
  · constructor <;> intro ht
    · have := h.mp (by dominance only [hv, rho_nonneg x, ht])
      dominance only [this]
    · have := h.mpr (by dominance only [hv, ht])
      dominance only [this, rho_nonneg x]

theorem zone_of_near (hx : ¬ K.Lo 0 (size x)) : Ev (x ∈ ocean.zone) :=
  (ocean_good.in_zone (mt far_iff.mpr hx)).mono fun h => interior_subset h

omit [Buffer] in
theorem punct_of_pos (hx : Ev (0 < size x)) : Ev (x ∈ ocean.punct) := by
  evt [hx] with hx
  intro e
  have : ocean.axis (x 0) = x := by
    rw [Drum.axis, ← e]
    exact Fin.cons_self_tail _
  rw [← this, size_eq] at hx
  simp at hx

theorem bottom_of_near (hx : ¬ K.Lo 0 (size x)) (hw : Ev (x ∈ ocean.wedge))
    (hn : ¬ Ev (x ∈ ocean.active)) : Ev (x ∈ interior ocean.under) := by
  have hz := ocean_good.in_zone (mt far_iff.mpr hx)
  evt [hz, hw, Ev.not_iff.mpr hn, ocean_good.cover, ocean_sound] with z w n he D
  have hm : x ∈ ocean.under ∪ ocean.active := he ▸ ⟨w, interior_subset z⟩
  have hu := Or.resolve_right hm n
  have ht := hu.2.lt_of_ne (by
    intro ha
    apply n
    exact ⟨hu.1, le_of_eq ha.symm, ha ▸ D.lo_le_hi _⟩)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [mem_interior_iff_mem_nhds.mp z,
    (Drum.v_reg _).continuous.continuousAt.eventually_lt
      (D.lo_reg.continuous.comp (Drum.θ_reg _).continuous).continuousAt ht]
    with y hy he using ⟨hy, he.le⟩

/-! ## The cutoff -/

theorem size_cont : Ev (Continuous size) :=
  ocean_sound.mono fun D => D.ρ_reg.continuous.max (Drum.v_reg _).continuous.abs

@[expose] def cut : ℋ (X 4 → ℝ) := cutoff (pay (0.4*p))

omit [Epoch] [Buffer] in
private theorem bell_small (r : ℝ) (hr : |r| ≤ 1) : bell r = 1 :=
  Real.smoothTransition.one_of_one_le (by price)

omit [Epoch] [Buffer] in
private theorem bell_big (r : ℝ) (hr : 2 ≤ |r|) : bell r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by price)

theorem cut_near (hx : ¬ K.Lo (-0.4*p) (size x)) :
    Ev (cut =ᶠ[𝓝 x] fun _ => 1) := by
  have hs : Ev (pay (0.4*p) * size x < 1) := by
    unfold pay; dominance only [hx, size_nonneg x]
  evt [hs, size_cont, ocean_sound] with h hc D
  filter_upwards [((continuous_const.mul hc).continuousAt.eventually_lt
    continuousAt_const h)] with y hy
  change bell (_ * ocean.ρ y) * bell (_ * ocean.v y) = 1
  change pay (0.4*p) * size y < 1 at hy
  have hp : 0 < pay (0.4*p) := Real.rpow_pos_of_pos K.pos _
  rw [size_eq] at hy
  rw [bell_small, bell_small, one_mul] <;> price only [hy, hp, D.ρ_nonneg y]

theorem cut_far (hx : ¬ K.Bd (-0.4*p) (size x)) :
    Ev (cut =ᶠ[𝓝 x] fun _ => 0) := by
  have hs : Ev (2 < pay (0.4*p) * size x) := by
    unfold pay; dominance only [hx, size_nonneg x]
  evt [hs, size_cont] with h hc
  filter_upwards [continuousAt_const.eventually_lt
    (continuous_const.mul hc).continuousAt h] with y hy
  change bell (_ * ocean.ρ y) * bell (_ * ocean.v y) = 0
  change 2 < pay (0.4*p) * size y at hy
  have hp : 0 < pay (0.4*p) := Real.rpow_pos_of_pos K.pos _
  rw [size_eq] at hy
  rcases le_total (ocean.ρ y) |ocean.v y| with he | he
  · exact mul_eq_zero_of_right _ (bell_big _ (by price only [hp, hy, he]))
  exact mul_eq_zero_of_left (bell_big _ (by price only [hp, hy, he])) _

omit [Epoch] [Buffer] in
private theorem ring_bell {f : ℋ (X 4 → ℝ)}
    (h : K.g.Sym ⊤ f x 1 1) : K.g.Sym ⊤ (fun y => bell (f y)) x 1 1 := by
  unfold bell
  simp only [sq]
  exact ((Gauge.Drift.const _).sub (((h.mul h).mono (by dominance only)).drift)).smoothTransition

private theorem box_rel (hx : Ev (x ∈ ocean.active ∩ ocean.punct)) (i : Fin 3) :
    K.g.Sym ⊤ (fun y => ocean.rel (ocean.boxMap x y) i)
      (ocean.boxPt x) 1 (ocean.ρ x ^ wt rates i) := by
  have h := ocean_good.box hx
  have hr : K.g.Dom ((ocean.boxPt x) i.succ) 1 := by
    exact h.mono_left <| Ev.all <| norm_le_pi_norm (X.tail (ocean.boxPt x)) i
  have hu := sym_com rates (ocean.offset x) Cyl.focus i hr
  refine (hu.mono ?_).cost ?_
  · refine Gauge.Dom.refl.congr_right ?_
    evt [ocean_good.offset hx] with he
    congr 1
  · intro j
    exact Gauge.Dom.const _

private theorem rho_box (hx : Ev (x ∈ ocean.active ∩ ocean.punct)) :
    K.g.Sym ⊤ (fun y => ocean.ρ (ocean.boxMap x y)) (ocean.boxPt x) 1 (ocean.ρ x) := by
  let f : ℋ (X 4 → X 2) := fun y => ocean.θ (ocean.boxMap x y)
  have h : Ev (ocean.boxMap x (ocean.boxPt x) = x) :=
    Ev.all <| Drum.boxMap_boxPt _ _
  have hp := ocean_good.rho_pos hx
  have he : Ev (rho rates (f (ocean.boxPt x)) = ocean.ρ x) :=
    h.mono fun h => congrArg ocean.ρ h
  have hn : Ev (f (ocean.boxPt x) ≠ 0) := by
    evt [he, hp] with he hp
    exact ocean_weights.rho_pos.mp (he ▸ hp)
  have hu := ocean_weights.sym_rho K.g 1 hn
  simp only [Real.rpow_one] at hu
  refine (hu.comp (f := f) ?_).mono (.of_le ?_)
  · refine Gauge.Fits.of_coord fun i => ⟨_, (box_rel hx i.succ).drift, ?_⟩
    refine Gauge.Dom.refl.congr ?_
    evt [he, hp] with he hp
    rw [he, ← Real.rpow_add hp]
    simp [wt, X.cons]
  · evt [he] with he
    simp [he]

omit [Epoch] [Buffer] in
theorem box_nhds (D : Drum) (x : X 4) :
    Tendsto (D.boxMap x) (𝓝 (D.boxPt x)) (𝓝 x) := by
  have hr : ContinuousAt (D.boxMap x) (D.boxPt x) := (com_reg _ _ _ _).continuousAt
  rwa [ContinuousAt, Drum.boxMap_boxPt] at hr

theorem cut_box (hx : Ev (x ∈ ocean.active ∩ ocean.punct)) :
    K.g.Sym ⊤ (fun y => cut (ocean.boxMap x y)) (ocean.boxPt x) 1 1 := by
  by_cases h : K.Bd (-0.4*p) (size x)
  · have hr := rho_box hx
    have hv := box_rel hx 0
    have hu : wt rates 0 = 1 := rfl
    simp only [hu, Real.rpow_one] at hv
    have hb : K.g.Dom (pay (0.4*p) * ocean.ρ x) 1 := by
      unfold pay; dominance only [h, rho_size x]
    have hc : K.g.Sym ⊤ (fun _ => pay (0.4*p)) (ocean.boxPt x) 1 (pay (0.4*p)) :=
      .const .refl
    exact ((ring_bell ((hc.mul hr).mono hb)).mul
      (ring_bell ((hc.mul hv).mono hb))).mono (by dominance only)
  · refine Gauge.Sym.zero.congr ?_
    evt [cut_far h] with hz
    exact hz.comp_tendsto (box_nhds _ _)

theorem cut_sym (hx : Ev (x ∈ ocean.active ∩ ocean.punct)) :
    K.g.Sym ⊤ cut x (fun _ => 1 / ocean.ρ x) 1 := by
  refine ocean_good.of_box hx ((cut_box hx).cost ?_)
  intro i
  refine Gauge.Dom.refl.congr_right ?_
  evt [Spool.cap_plain Buffer.rims hx] with h
  rw [h]

/-! ## Test regions -/

open ER

@[expose] section

/-- Zone of regular estimates. -/
abbrev Zoned (x : ℋ (X 4)) := Ev (x ∈ ocean.zone)
abbrev Wet (x : ℋ (X 4)) := Ev (x ∈ ocean.wedge)
abbrev Below (x : ℋ (X 4)) := Ev (x ∈ interior ocean.under)
abbrev Polar (x : ℋ (X 4)) := Ev (x ∈ ocean.active ∩ ocean.punct)
abbrev Far (x : ℋ (X 4)) := K.Lo 0 (size x)
abbrev Fresh (x : ℋ (X 4)) := K.Lo (-0.45*p) (size x)

abbrev Bay (x : ℋ (X 4)) := Wet x ∧ Far x
abbrev Mid (x : ℋ (X 4)) := Polar x ∧ ¬ Far x

end

theorem Polar.wet (hp : Polar x) : Wet x := by
  evt [hp, ocean_good.active_wedge] with hp hw
  exact hw hp.1

omit [Buffer] in
theorem Polar.zoned (hp : Polar x) : Zoned x :=
  Ev.mono hp fun hp => hp.1.1

-- We use a common typical-epoch context from here on.

set_option linter.unusedSectionVars false
variable [Ladder]

lemma Below.wet (h : Below x) : Wet x := by
  evt [h, ocean_good.under_wedge] with h e
  exact e (interior_subset h)

lemma Below.zoned (h : Below x) : Zoned x :=
  Ev.mono h fun h => (interior_subset h).1

lemma Polar.active (h : Polar x) : Ev (x ∈ ocean.active) := Ev.mono h fun h => h.1

lemma Fresh.punct (h : Fresh x) : Ev (x ∈ ocean.punct) :=
  punct_of_pos (by dominance only [h, size_nonneg x])

theorem Far.fresh (hx : Far x) : Fresh x := by dominance only [hx]

theorem frost_of_not (hx : ¬ Fresh x) : Ev (frost x) := by
  unfold frost pay; dominance only [hx, size_nonneg x]

theorem near_of_frost (hx : Ev (frost x)) : ¬ K.Lo (-0.4*p) (size x) := by
  unfold frost pay at hx; dominance only [hx, size_nonneg x]

theorem cut_frost (hx : Ev (frost x)) : Ev (cut =ᶠ[𝓝 x] fun _ => 1) :=
  cut_near (near_of_frost hx)

/-- Fill in the boundary of the lower region. -/
theorem under_closure {f B : ℋ TenF}
    (hf : ∀ x : ℋ (X 4), Wet x → Ev (ContinuousAt f x))
    (hB : ∀ x : ℋ (X 4), Zoned x → Ev (ContinuousAt B x))
    (h : ∀ x : ℋ (X 4), Below x → Ev (f x = B x)) :
    Ev (∀ x ∈ ocean.under, f x = B x) := by
  have hue : Ev (∀ x ∈ interior ocean.under, f x = B x) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr (h _)
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have hw : Wet x := by
    evt [hx, ocean_good.under_wedge] with hx hw
    exact hw hx
  evt [ocean_good.under_dense, hx, hf _ hw, hB _ (hx.mono fun hx => hx.1), hue] with
      hd hx hf hB hue
  have hs := mem_closure_image (hf.sub hB) (hd hx)
  have hz : (fun y => f y - B y) '' interior ocean.under ⊆ ({0} : Set _) :=
    Set.image_subset_iff.mpr fun y hy => sub_eq_zero.mpr (hue y hy)
  exact sub_eq_zero.mp (closure_minimal hz isClosed_singleton hs)

/-! ## Ports and ice -/

/-- Recording-level voucher at a point. Four tests for field `f`
and regular witness `B`; use budget `w` at this point only.
The field itself need only be controlled on the fresh part: the
passage to `Ice` will cut to the witness deep inside.

Compare `SplitAt`; in fact this follows even from `SplitAt` at this
one point (with any low derivative cutoff). -/
structure Ports (m : Mode) (w : ℋ ℝ) (f B : ℋ TenF) (x : ℋ (X 4)) : Prop where
  regular : Zoned x → K.g.Sym ⊤ B x (fun _ => m.cap) w
  warm : Bay x → K.g.Sym ⊤ f x (fun _ => m.cap) w
  cold : Mid x → Fresh x →
    K.g.Sym ⊤ ((f - B) ∘ ocean.boxMap x) (ocean.boxPt x)
      (m.slow.cap x) (w * ocean.ρ x ^ (nTail-1))
  lower : Below x → Fresh x → Ev (f x = B x)

variable {m : Mode} {f B : ℋ TenF}

namespace Ports

variable {w v : ℋ ℝ} {g C : ℋ TenF}

theorem of_split {j : ℕ∞} {v : ℋ (ℝ → ℝ)}
    (h : SplitAt K.g m.slow j (nTail-1) v f B x) :
    Ports m (v (x 0)) f B x where
  regular hz := h.regular hz
  warm p := h.sym_far m.good p.1 (far_iff.mp p.2)
  cold p _ := h.tail p.1
  lower b _ := by
    evt [b, h.agrees] with b e
    exact e (interior_subset b)

theorem mono (h : Ports m w f B x) (e : K.g.Dom w v) : Ports m v f B x :=
  ⟨fun p => (h.regular p).mono e,
    fun p => (h.warm p).mono e,
    fun p d => (h.cold p d).mono (e.mul .refl),
    h.lower⟩

theorem add (h : Ports m w f B x) (k : Ports m w g C x) :
    Ports m w (f+g) (B+C) x where
  regular p := (h.regular p).add (k.regular p)
  warm p := (h.warm p).add (k.warm p)
  cold p d := by
    simp only [add_sub_add_comm]
    exact (h.cold p d).add (k.cold p d)
  lower p d := by
    evt [h.lower p d, k.lower p d] with a b
    exact congrArg₂ (· + ·) a b

theorem congr (h : Ports m w f B x)
    (hw : Wet x → Fresh x → Ev (g =ᶠ[𝓝 x] f))
    (hz : Zoned x → Ev (C =ᶠ[𝓝 x] B)) : Ports m w g C x where
  regular p := (h.regular p).congr (hz p)
  warm p := (h.warm p).congr (hw p.1 p.2.fresh)
  cold p d := by
    refine (h.cold p d).congr ?_
    evt [hw p.1.wet d, hz p.1.zoned] with e k
    exact (e.sub k).comp_tendsto (box_nhds _ _)
  lower p d := by
    evt [hw p.wet d, h.lower p d, hz p.zoned] with a b c
    exact a.self_of_nhds.trans (b.trans c.self_of_nhds.symm)

end Ports

/-- Recover the tail estimate also on `Polar` which is far. -/
private theorem tail_far {w : ℋ ℝ} (h : Ports m w f B x) (hp : Polar x) (he : Far x) :
    K.g.Sym ⊤ ((f - B) ∘ ocean.boxMap x) (ocean.boxPt x)
      (m.slow.cap x) (w * ocean.ρ x ^ (nTail-1)) := by
  have hf := (h.warm ⟨hp.wet, he⟩).sub (h.regular hp.zoned)
  refine ((m.good.to_box hp (hf.cost fun i => ?_)).cost
    (fun i => m.good.cap_lo hp i)).mono ?_
  · change K.g.Dom m.slow.R (m.slow.R * m.slow.cost x i)
    dominance only [m.good.cost_lo hp i]
  · have hlo := ocean_good.rho_large hp.active (far_iff.mp he)
    dominance only [rho_nonneg x, ocean_good.rho_le hp.zoned, hlo]

private theorem ice {w : ℋ (ℝ → ℝ)}
    (h : ∀ x : ℋ (X 4), Ports m (w (x 0)) f B x)
    (anchor : ∀ x : ℋ (X 4), Ev (frost x) → Ev (f =ᶠ[𝓝 x] B)) :
    Ice m w f B := by
  -- Agreement on the interior; close up after we've proved regularity
  have below : Ev (∀ x ∈ interior ocean.under, f x = B x) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    by_cases t : Fresh x
    · exact (h x).lower hx t
    exact (anchor x (frost_of_not t)).mono fun e => e.self_of_nhds

  have tail (x : ℋ (X 4)) (hp : Polar x) :
      K.g.Sym ⊤ ((f - B) ∘ ocean.boxMap x) (ocean.boxPt x)
        (m.slow.cap x) (w (x 0) * ocean.ρ x ^ (nTail-1)) := by
    by_cases t : Fresh x
    · by_cases e : Far x
      · exact tail_far (h x) hp e
      exact (h x).cold ⟨hp, e⟩ t
    refine Gauge.Sym.zero.congr ?_
    evt [anchor x (frost_of_not t)] with hf
    filter_upwards [hf.comp_tendsto (box_nhds _ _)] with y hy using sub_eq_zero.mpr hy
  have ordinary (x : ℋ (X 4)) (hp : Ev (x ∈ ocean.ordinaryPart)) :
      K.g.Sym ⊤ f x (fun _ => m.cap) (w (x 0)) := by
    have hw : Wet x := hp.mono fun h => h.1
    by_cases e : Far x
    · exact (h x).warm ⟨hw, e⟩
    refine ((h x).regular (zone_of_near e)).congr ?_
    have b := bottom_of_near e hw (Ev.not_iff.mp (hp.mono fun h => h.2))
    evt [b, below]
    filter_upwards [isOpen_interior.mem_nhds b] using below
  have uc (x : ℋ (X 4)) (hw : Wet x) : UCAt ⊤ f x := by
    by_cases ha : Ev (x ∈ ocean.active)
    · have hr := ((h x).regular (ha.mono fun h => h.1)).uc
      by_cases t : Fresh x
      · have hp := ha.and t.punct
        simpa using (m.good.of_box hp (tail x hp)).uc.add hr
      exact hr.congr (anchor x (frost_of_not t))
    exact (ordinary x (hw.and (Ev.not_iff.mpr ha))).uc

  have closure := under_closure
    (fun x hw => (uc x hw).continuous)
    (fun x hz => ((h x).regular hz).uc.continuous)
    (fun x hb => Ev.imp_iff.mp (Ev.forall_iff.mp below x) hb)
  refine ⟨fun x => ?_, Ev.forall_iff.mpr (fun x => Ev.imp_iff.mpr (anchor x))⟩
  exact {
    uc := uc x
    smooth := fun hp => uc x (hp.mono fun h => h.1)
    ordinary := ordinary x
    regular := (h x).regular
    tail := tail x
    agrees := closure.mono fun e => e x
  }

/-! ## Cutting the forcing -/

/-- Cut to the regular witness at small size. -/
@[expose] def mince [Cur] (f B : TenF) : TenF :=
  fun x => B x + (1-cut x) • (f x - B x)

theorem mince_near (hx : ¬ K.Lo (-0.4*p) (size x)) :
    Ev (mince f B =ᶠ[𝓝 x] B) := by
  evt [cut_near hx] with he
  filter_upwards [he] with y hy
  simp [mince, hy]

theorem mince_far (hx : ¬ K.Bd (-0.4*p) (size x)) :
    Ev (mince f B =ᶠ[𝓝 x] f) := by
  evt [cut_far hx] with he
  filter_upwards [he] with y hy
  simp [mince, hy]

theorem Mode.cap_big (m : Mode) : K.g.Dom (1 : ℋ ℝ) m.cap := by
  change K.g.Dom (1 : ℋ ℝ) m.slow.R
  dominance only [m.good.one_le]

theorem Mode.cut_box (m : Mode) (hp : Polar x) :
    K.g.Sym ⊤ (fun y => cut (ocean.boxMap x y)) (ocean.boxPt x) (m.slow.cap x) 1 :=
  (Resolver.cut_box hp).cost fun _ => m.cap_big.trans (m.good.cap_lo hp _)

theorem Ports.mince {w : ℋ ℝ} (h : Ports m w f B x) : Ports m w (mince f B) B x where
  regular := h.regular
  warm p := (h.warm p).congr <| mince_far (by dominance only [p.2])
  cold p d := by
    refine (((Gauge.Sym.const (a := 1) .refl).sub (m.cut_box p.1) |>.smul (h.cold p d)).mono
      (by dominance only)).congr ?_
    exact Ev.all <| Eventually.of_forall fun _ => add_sub_cancel_left ..
  lower p d := (h.lower p d).mono (fun e => by simp [Resolver.mince, e])

/-- Port tests everywhere give ice after cutting. -/
theorem icing_of {u : ℋ (ℝ → ℝ)} (h : ∀ x : ℋ (X 4), Ports m (u (x 0)) f B x) :
    Ice m u (mince f B) B :=
  ice (fun x => (h x).mince) (fun _ t => mince_near (near_of_frost t))

/-! ## Deep shell accounting -/

lemma nTail_eq : nTail = (root : ℝ) + α * srcDepth / 1000 := rfl

lemma nTail_gt : root + 500 ≤ nTail - 100 := by
  price only [nTail_eq]

@[expose] section

/-- Convenient depth for Eulerian high-derivative estimates. -/
def wheel [Cur] (x : X 4) : ℝ :=
  max (pay (-1.2*p)) (min (size x) 1)

abbrev highN := root+500

@[price_unfold] def glitter : ℝ := a * Epoch.big 47_040_000
@[price_unfold] def glint : ℋ ℝ := pay glitter

@[price_unfold] def wheelCost [Cur] (x : X 4) : ℝ := glint / wheel x

/-- At depths of interest for the splice. -/
abbrev Deep (x : ℋ (X 4)) := K.Bd (-0.39*p) (size x)
end

theorem wheel_pos (x : ℋ (X 4)) : Ev (0 < wheel x) :=
  Ev.all <| lt_max_of_lt_left <| Real.rpow_pos_of_pos K.pos _

theorem wheel_lo (x : ℋ (X 4)) : K.Lo (-1.2*p) (wheel x) := by
  unfold wheel
  dominance only [size_nonneg x]

theorem wheel_hi (x : ℋ (X 4)) : K.Bd 0 (wheel x) := by
  unfold wheel
  dominance only [size_nonneg x]

theorem Deep.wheel_bd (hd : Deep x) : K.Bd (-0.39*p) (wheel x) := by
  unfold wheel
  dominance only [size_nonneg x, hd]

theorem Deep.not_far (hd : Deep x) : ¬ Far x := by dominance only [hd]
theorem Deep.zoned (hd : Deep x) : Zoned x := zone_of_near hd.not_far

theorem Far.wheel_lo (hx : Far x) : K.Lo 0 (wheel x) := by
  unfold wheel; dominance only [hx, size_nonneg x]

theorem Polar.rho_wheel (hp : Polar x) : K.g.Dom (ocean.ρ x) (wheel x) := by
  unfold wheel
  dominance only [size_nonneg x, rho_nonneg x, rho_size x, ocean_good.rho_le hp.zoned]

theorem Polar.wheel_rho (hp : Polar x) (hd : K.Lo (-1.2*p) (size x)) :
    K.g.Dom (wheel x) (ocean.ρ x) := by
  unfold wheel
  dominance only [size_nonneg x, hd, active_size (Ev.mono hp fun h => h.1)]

theorem Fresh.lo (hx : Fresh x) : K.Lo (-1.2*p) (size x) := by dominance only [hx]

theorem Deep.tail (hd : Deep x) :
    K.g.Dom (wheel x ^ (nTail - 100))
      (pay (-10000*theta) * wheel x ^ highN) := by
  have hA : (highN : ℝ) ≤ nTail - 100 := by
    simpa only [highN, Nat.cast_add, Nat.cast_ofNat] using nTail_gt
  have hB : (nTail - 100 - highN) * (-0.39*p) ≤ -10000*theta := by
    rw [nTail_eq]; unfold highN; price only
  dominance -lex only [hA, hB, wheel_pos x, hd.wheel_bd]

theorem Mode.cap_glint (m : Mode) : K.g.Dom m.cap glint := by
  have ho := Ev.mono m.bounds fun h => h.2
  unfold RSolver at ho
  have hb : Ev (1 ≤ m.cap) := m.good.one_le
  dominance only [ho, hb]

theorem Mode.cap_wheel (m : Mode) (x : ℋ (X 4)) : K.g.Dom m.cap (wheelCost x) := by
  dominance only [wheel_hi x, wheel_pos x, m.cap_glint]

/-- Both components fit the deep radius. -/
theorem Deep.radius (hd : Deep x) :
    K.g.Dom (ocean.ρ x) (pay (-0.39*p)) ∧ K.g.Dom (ocean.v x) (pay (-0.39*p)) := by
  have hr := rho_nonneg x
  have de : K.Bd (-0.39*p) (max (ocean.ρ x) |ocean.v x|) := hd
  constructor <;> dominance only [hr, de]

variable {w : ℋ (ℝ → ℝ)}

/-- Different regular witnesses are negligibly different on splice depths. -/
theorem Mode.flat {m : Mode}
    (hr : ∀ y : ℋ (X 4), Zoned y →
      K.g.Sym ⊤ f y (fun _ => m.cap) (w (y 0)))
    (hz : Ev (Set.EqOn f 0 ocean.under))
    (hd : Deep x) (b : ℝ) :
    K.g.Sym ⊤ f x (fun _ => m.cap) (w (x 0) * pay b) := by
  let d : ℋ ℝ := pay (-0.39*p)
  obtain ⟨n, hn⟩ := exists_nat_gt (-b / (0.38 * p))
  have h := m.good.flat hr hz hd.zoned d hd.radius.1 hd.radius.2 n
  refine h.mono (.mul .refl ?_)
  change K.g.Dom ((m.cap*d)^n) _
  have hb : K.Bd (-0.38*p) (m.cap*d) := by
    unfold d
    dominance only [m.cap_glint]
  rw [div_lt_iff₀ (by price : 0 < 0.38 * p)] at hn
  dominance only [hn, hb]

theorem Ice.witness {C : ℋ TenF} (hi : Ice m w f B)
    (hc : Splits K.g m.slow kAcc (nTail-1) w f C)
    (hd : Deep x) (b : ℝ) :
    K.g.Sym ⊤ (C-B) x (fun _ => m.cap) (w (x 0) * pay b) := by
  refine m.flat (fun y hy => ((hc y).regular hy).sub ((hi.split y).regular hy)) ?_ hd b
  evt [hi.split.agrees, hc.agrees] with hf hg
  exact fun y hy => sub_eq_zero.mpr ((hg hy).symm.trans (hf hy))

theorem negligible_unit (x : ℋ (X 4)) :
    ∃ b : ℝ, K.g.Dom (pay b) (wheel x ^ highN) := by
  exact ⟨-1.2*p * highN, by dominance only [wheel_pos x, wheel_lo x]⟩

theorem Ice.wheel_tail (h : Ice m w f B) (hw : Wet x) (he : ¬ Far x) :
    K.g.Sym ⊤ (f-B) x (fun _ => wheelCost x)
      (w (x 0) * wheel x ^ (nTail - 100)) := by
  by_cases p : Polar x ∧ Fresh x
  · refine (((h.split x).tail_aligned m.good p.1).cost fun _ => ?_).mono (.mul .refl ?_)
    · change K.g.Dom (m.cap / ocean.ρ x) _
      dominance only [m.cap_glint, p.1.wheel_rho p.2.lo, wheel_pos x]
    change K.g.Dom (ocean.ρ x ^ (nTail-1)) _
    dominance only [rho_nonneg x, p.1.rho_wheel, wheel_pos x, wheel_hi x, nTail_gt]
  have eq : Ev (f =ᶠ[𝓝 x] B) := by
    by_cases t : Fresh x
    · have hb := bottom_of_near he hw (fun a => p ⟨a.and t.punct, t⟩)
      evt [hb, h.split.agrees] with hb g
      filter_upwards [mem_interior_iff_mem_nhds.mp hb] with y hy using g hy
    evt [h.germ, frost_of_not t] with g e
    exact g _ e
  refine Gauge.Sym.zero.congr ?_
  evt [eq]
  filter_upwards [eq] with y hy using sub_eq_zero.mpr hy

/-- Through high accuracy the regular witness suffices deep inside. -/
theorem Ice.inner (h : Ice m w f B) (hw : Wet x) (hd : Deep x) :
    K.g.Sym ⊤ (f-B) x (fun _ => wheelCost x)
      (w (x 0) * (pay (-10000*theta) * wheel x ^ highN)) :=
  (h.wheel_tail hw hd.not_far).mono (.mul .refl hd.tail)

theorem Polar.cut (hp : Polar x) (hx : Fresh x) :
    K.g.Sym ⊤ cut x (fun _ => wheelCost x) 1 := by
  refine (cut_sym hp).cost fun _ => ?_
  dominance only [hp.wheel_rho hx.lo, wheel_pos x]

/-- Error from cutting a forcing, with a (possibly different)
regular witness chosen in the Prescale comparison. -/
theorem Ice.mince_error {C : ℋ TenF} (hi : Ice m w f B)
    (hc : Splits K.g m.slow kAcc (nTail-1) w f C) (hw : Wet x) :
    K.g.Sym ⊤ (mince f C - f) x (fun _ => wheelCost x)
      (w (x 0) * (pay (-10000*theta) * wheel x ^ highN)) := by
  by_cases hd : Deep x
  · have i := icing_of (fun y => Ports.of_split (hc y))
    obtain ⟨b, hb⟩ := negligible_unit x
    have p : K.g.Sym ⊤ (C-B) x (fun _ => wheelCost x)
        (w (x 0) * (pay (-10000*theta) * wheel x ^ highN)) :=
      ((hi.witness hc hd (-10000*theta+b)).cost
        (fun _ => m.cap_wheel x)).mono (.mul .refl (by dominance only [hb]))
    simpa only [Pi.sub_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] using!
      ((i.inner hw hd).add p).sub (hi.inner hw hd)
  refine Gauge.Sym.zero.congr ?_
  evt [mince_far (f := f) (B := C) (x := x) (by dominance only [hd])] with he
  filter_upwards [he] with y hy using sub_eq_zero.mpr hy

/-! ## Shell price to ordinary band

At some points one simply has a strong estimate on the field. More
generally one can subtract a slowly varying field.
-/

/-- High and low criterion at a point.
`x` aligned shell location; `y` evaluation point. -/
@[expose] def Rich (x : ℋ (X 4)) (n : ℕ) (w : ℋ ℝ) (f : ℋ TenF) (y : ℋ (X 4)) : Prop :=
  ∃ g : ℋ TenF, K.g.Sym ⊤ g y (fun _ => glint) w ∧
    K.g.Sym ⊤ (f - g) y (fun _ => wheelCost x) (w * wheel x ^ n)

namespace Rich

variable {n : ℕ} {w : ℋ ℝ} {y : ℋ (X 4)}

theorem congr {g : ℋ TenF} (h : Rich x n w f y) (e : Ev (g =ᶠ[𝓝 y] f)) :
    Rich x n w g y := by
  obtain ⟨u, p, q⟩ := h
  exact ⟨u, p, q.congr (e.mono fun h => h.sub EventuallyEq.rfl)⟩

theorem mono {v : ℋ ℝ} (h : Rich x n w f y) (e : K.g.Dom w v) : Rich x n v f y := by
  obtain ⟨u, p, q⟩ := h
  exact ⟨u, p.mono e, q.mono (e.mul .refl)⟩

theorem regular (h : K.g.Sym ⊤ f y (fun _ => glint) w) : Rich x n w f y :=
  ⟨_, h, by simp only [sub_self]; exact Gauge.Sym.zero⟩

theorem tail (h : K.g.Sym ⊤ f y (fun _ => wheelCost x) (w * wheel x ^ n)) :
    Rich x n w f y :=
  ⟨0, Gauge.Sym.zero, by simpa only [sub_zero]⟩

/-- Fee for recovering the low estimates. -/
@[expose, price_unfold] def charge : ℝ := a * Epoch.big 47_050_000

theorem fee_ok (hn : n ≤ highN) : K.g.Dom (glint ^ n) (pay charge) := by
  have h : glitter * (n : ℝ) ≤ charge := by
    have hs : glitter * highN ≤ charge := by unfold highN; price only
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn)
      (show 0 ≤ glitter by price only)) hs
  dominance only [h]

theorem unit_cost {r t : ℋ ℝ}
    (h : K.g.Sym n f y (fun _ => r) t) (hr : K.g.Dom (1 : ℋ ℝ) r)
    (hl : K.g.Dom (t * r ^ n) w) :
    K.g.Sym n f y (fun _ => 1) w :=
  (h.cash_out hr).mono hl

private theorem bill {r t : ℋ ℝ}
    (h : K.g.Sym ⊤ f y (fun _ => r) t) (hr : K.g.Dom (1 : ℋ ℝ) r)
    (hl : K.g.Dom (t * r ^ n) w) (hs : K.g.Dom r (pay (1.4*p))) (m : ℕ) :
    K.g.Sym m f y (fun _ => 1) (w * pay (1.4*p) ^ (m-n)) := by
  refine unit_cost (h.lower le_top) hr ?_
  have hz : m ≤ n + (m-n) := by omega
  dominance only [hr, hl, hs, hz]

theorem band_sharp (h : Rich x n w f y) (hn : n ≤ highN) (m : ℕ) :
    K.g.Sym m f y (fun _ => 1) (w * pay (charge + (m-n : ℕ) * (1.4*p))) := by
  obtain ⟨u, hg, hf⟩ := h
  have ha : K.g.Sym m u y (fun _ => 1) (w * pay charge * pay (1.4*p) ^ (m-n)) :=
    bill hg (by dominance only) (.mul .refl (fee_ok hn)) (by dominance only) _
  have hb : K.g.Sym m (f-u) y (fun _ => 1) (w * pay charge * pay (1.4*p) ^ (m-n)) := by
    refine bill hf ?_ ?_ ?_ m
    · dominance only [wheel_hi x, wheel_pos x]
    · dominance only [wheel_pos x, fee_ok hn]
    · dominance only [wheel_lo x]
  have hd := hb.add ha
  simp only [Pi.sub_apply, sub_add_cancel] at hd
  exact hd.mono (by dominance only)

theorem band (h : Rich x n w f y) (hn : n ≤ highN) (m : ℕ) :
    K.g.Sym m f y (fun _ => 1) (w * pay (charge + (m-n : ℕ) * (2*p))) :=
  (h.band_sharp hn m).mono (by dominance only)

end Rich

theorem Ice.rich (h : Ice m w f B) (hw : Wet x) :
    Rich x highN (w (x 0)) f x := by
  have hc := h.split x
  by_cases he : Far x
  · exact Rich.regular ((hc.sym_far m.good hw (far_iff.mp he)).cost fun _ => m.cap_glint)
  refine ⟨B, (hc.regular (zone_of_near he)).cost fun _ => m.cap_glint, ?_⟩
  exact (h.wheel_tail hw he).mono (.mul .refl (by
    unfold highN
    dominance only [wheel_pos x, wheel_hi x, nTail_gt]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
