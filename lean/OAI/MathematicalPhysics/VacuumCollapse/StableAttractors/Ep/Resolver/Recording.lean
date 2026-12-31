module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Canvas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Noon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Whole
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Balance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Spine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

/-!
# Reading clipped plots

Conclusion of the `Canvas` argument, also giving the nominal clipping theorem.

* Estimates through recording (squarefree variation) of the plot fields and their
  acceleration. In particular, the sale: laws hold with an ice term, satisfying
  the same slow split signature as bulk forcing, besides the pulse term.
  In the nominal case the ice term vanishes.
* Other recorded field estimates, including shape and nominal closeness to uncut.
* Comparison to a reference along a new pair of directions. First variation ice
  actually achieves desired forcing with remainder strictly cheaper in powers.

Thus the single-pass construction on stroke inputs works. For preparing such
inputs and using all this, see `Engage`.
-/

/-!
# Universal estimates

The first step is used for all outputs; in particular this gives the full
mixed law response (`Canvas.cross`): use `Fabric.rebate`, which doesn't need
the comparison argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic
open ER Wedge Packet Filter Topology Function
open scoped Accelerate
set_option synthInstance.maxSize 512

section
open scoped Dominance EvRW

variable [Epoch]

-- We work in uniform context (`Ladder`, `Buffer`, `Basis`) for convenience;
-- not minimizing hypotheses for internal steps.

set_option linter.unusedSectionVars false

variable [Ladder] [Buffer] [Basis]
variable {m : Mode} {s : ℋ Strokes} {Q : ℋ Bobbin} {pc : ℋ Pay} {γ : ℋ ℝ}
variable {x : ℋ Event}

open Coal (record)
open Gauge

section
open scoped Price

variable {f g b : ℋ Film} {w : ℋ ℝ} {v : List (Fin 2)} {y : ℋ Event}

/-! ## Germs -/

abbrev Echo (F G : ℋ TenF) (x : ℋ Event) :=
  Ev (F =ᶠ[𝓝 x] G)

namespace Echo

variable {F G F' G' : ℋ TenF}

lemma refl : Echo F F x := Ev.all EventuallyEq.rfl

lemma of_eq (h : Ev (F = G)) : Echo F G x :=
  h.mono fun e => Eventually.of_forall (congrFun e)

lemma symm (h : Echo F G x) : Echo G F x :=
  h.mono fun e => e.symm

lemma trans (h : Echo F G x) (k : Echo G G' x) : Echo F G' x := by
  evt [h, k]
  exact h.trans k

lemma sub (h : Echo F G x) (k : Echo F' G' x) : Echo (F-F') (G-G') x := by
  evt [h, k]
  exact h.sub k

lemma compose {A : ℋ (Event → Event)} (h : Echo F G y)
    (a : Ev (Tendsto A (𝓝 x) (𝓝 y))) :
    Echo (F ∘ A) (G ∘ A) x := by
  evt [h, a]
  exact h.comp_tendsto a

lemma value (h : Echo F G x) : Ev (F x = G x) :=
  h.mono fun e => e.eq_of_nhds

lemma net (h : Echo F (G + G') x) : Echo (F-F') (G-F'+G') x :=
  (h.sub refl).trans (.of_eq (Ev.all (add_sub_right_comm ..)))

lemma zero (h : Echo F G x) : Echo (F-G) 0 x :=
  (h.sub refl).trans (.of_eq (Ev.all (sub_self _)))

lemma shell (h : Echo F G (chart x)) :
    Echo (F ∘ chart ∘ ocean.boxMap x) (G ∘ chart ∘ ocean.boxMap x) (ocean.boxPt x) :=
  h.compose ((chart_tendsto x).mono fun t => t.comp (box_nhds ..))

end Echo

lemma add_event {x : Event} :
    Tendsto (fun y => ((0 : X 2), y)) (𝓝 x) (𝓝 (0, x)) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

lemma Like.recording (h : Like f g x) (v : List (Fin 2)) :
    Echo (record v f) (record v g) x := by
  evt [h]
  filter_upwards [add_event.eventually h.eventuallyEq_nhds] with y e
  exact pds_congr _ (e.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds))

lemma Joint.around {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Pic E)} (h : Joint f x) (n : ℕ) :
    Ev (∀ᶠ y in 𝓝 x, CAt n (uncurry f) (0, y)) := by
  evt [h n le_top] with h
  exact add_event.eventually (h.eventually (by simp))

lemma Joint.arcs (h : Joint f x) (n : ℕ) :
    Ev (∀ᶠ y in 𝓝 x, CAt n (fun q => f q y) 0) := by
  evt [h.around n] with h
  filter_upwards [h] with y hy
  exact hy.comp (f := fun q => (q, y)) 0 (contDiffAt_id.prodMk contDiffAt_const)

lemma Joint.record_add (h : Joint f x) (k : Joint g x) (v : List (Fin 2)) :
    Echo (record v (f + g)) (record v f + record v g) x := by
  evt [h.arcs v.length, k.arcs v.length] with h k
  filter_upwards [h, k] with y a b using pds_add v a b

lemma Joint.record_sub (h : Joint f x) (k : Joint g x) (v : List (Fin 2)) :
    Echo (record v (f - g)) (record v f - record v g) x := by
  evt [h.arcs v.length, k.arcs v.length] with h k
  filter_upwards [h, k] with y a b using pds_sub v a b

/-! ## Recording estimates -/

abbrev charge (pc : ℋ (X 2)) (v : List (Fin 2)) : ℋ ℝ :=
  (v.map pc).prod

variable {M : PM} {c : ℋ (X 2)} {C : ℋ Event} {A : ℋ (Event → Event)}

lemma Seen.recording (h : Seen (port M c x C) f w) (hv : v ∈ M) :
    K.g.Sym ⊤ (record v f) x C (w * charge c v) := by
  refine (h.sym.slice_left v hv).congr ?_
  evt [h.joint.around v.length] with e
  filter_upwards [e] with y k using pds_left v k

lemma Seen.recording_sub (h : Seen (port M c x C) (f - g) w)
    (k : Joint g x) (hv : v ∈ M) :
    K.g.Sym ⊤ (record v f - record v g) x C (w * charge c v) := by
  have t : Joint f x := by
    simpa using (show Joint (f - g + g) x from h.joint.add k)
  exact (h.recording hv).congr (t.record_sub k v).symm

lemma Seen.record_fixed (h : Seen ⟨M, c, C, x, fun _ => A⟩ f w) (hv : v ∈ M) :
    K.g.Sym ⊤ (record v f ∘ A) x C (w * charge c v) :=
  Seen.recording (f := pull f (fun _ => A)) h hv

lemma Seen.record_fixed_sub
    (h : Seen ⟨M, c, C, x, fun _ => A⟩ (f - g) w)
    (t : (Glass.mk M c C x (fun _ => A)).Targets y)
    (a : Joint f y) (b : Joint g y) (hv : v ∈ M) :
    K.g.Sym ⊤ ((record v f - record v g) ∘ A) x C (w * charge c v) := by
  refine (h.record_fixed hv).congr ((a.record_sub b v).symm.compose ?_)
  evt [t]
  exact t.comp add_event

lemma Stamp.voucher (h : Stamp m M c w f g x) (hv : v ∈ M) :
    Ports m (w * charge c v) (record v f) (record v g) x where
  regular z := (h.regular z).recording hv
  warm z := (h.warm z).recording hv
  cold p d := ((h.cold p d).record_fixed_sub target_box
    (h.joint p.1.wet d) (h.regular p.1.zoned).joint hv).mono (by dominance only)
  lower z d := ((h.lower z d).recording v).value

lemma Reads.length (h : Reads γ v) : v.length ≤ 2 := by
  simpa using (List.Nodup.length_le_card h.once)

lemma Reads.one (γ : ℋ ℝ) (i : Fin 2) : Reads γ [i] :=
  ⟨show [i].Nodup by simp, .inl rfl⟩

lemma Reads.nil : Reads 0 [] := ⟨Mask.nil _, .inr (Ev.all rfl)⟩

lemma charge_const (w : ℋ ℝ) (v : List (Fin 2)) :
    Ev (charge (fun _ => w) v = w ^ v.length) := by
  evt []
  simp [charge]

lemma charge_one (c : ℋ (X 2)) (i : Fin 2) :
    Ev (charge c [i] = c i) := by
  evt []
  simp [charge]

lemma Reads.price (h : Reads γ v) (t : ℋ ℝ) :
    K.g.Dom (charge (pricePC γ t) v) (rate γ (300*p) t) := by
  unfold pricePC
  evrw [charge_const (rate γ (100*p) t) v]
  unfold rate
  rcases h.wage with e | e
  · simp only [e, pow_one]
    dominance only
  · evrw [wage_zero e t]
    dominance only [h.length]

lemma rate_zero (b : ℝ) (t : ℋ ℝ) : Ev (rate 0 b t = pay b) := by
  evt []
  simp [rate, envelope]

lemma Reads.price_zero (h : Reads 0 v) (t : ℋ ℝ) :
    K.g.Dom (charge (pricePC 0 t) v) (pay (300*p)) := by
  evrw [← rate_zero (300*p) t]
  exact h.price t

/-! ## First-order recording

Rebasing uses a moving chart, but records of first order
are unchanged since we subtract at zero. -/

lemma rebase_pd {f : Film} {y : Event} {A : X 2 → Event}
    (h : DifferentiableAt ℝ (uncurry f) (0, y))
    (a : DifferentiableAt ℝ A 0) (e : A 0 = y) (j : Fin 2) :
    pd j (fun q => f q (A q) - f 0 (A q)) 0 = record [j] f y := by
  subst y
  let l := fderiv ℝ (uncurry f) (0, A 0)
  let r := axis (X 2) j
  have u : HasFDerivAt (uncurry f) l _ := h.hasFDerivAt
  have p := (u.comp (0 : X 2) ((hasFDerivAt_id _).prodMk a.hasFDerivAt)).sub
    (u.comp (0 : X 2) ((hasFDerivAt_const (0 : X 2) _).prodMk a.hasFDerivAt))
  refine (pd_of j p).trans (Eq.trans ?_ (pd_inl j h))
  change l (r, _) - l (0, _) = l (r, 0)
  rw [← map_sub]
  simp [Prod.mk_sub_mk]

lemma Rigged.record_rebase (h : Rigged m pc s) (hf : Joint f x) (j : Fin 2) :
    Echo (record [j] (s.rebase f)) (record [j] f) x := by
  evt [hf.around 1, (h.move_joint x).around 1, Strokes.move_zero s] with a b e
  filter_upwards [a, b] with y u v
  exact rebase_pd u.diff1
    (v.diff1.comp (f := fun q => (q, y)) 0
      (differentiableAt_id.prodMk (differentiableAt_const _)))
    (congrFun e y) j

/-! ## Sale of the rebased law responses

For ice we use skin blended with core, at record level.
On Deep, this pays the core record up to high-order error by
the ice tail estimate; off Deep it's precisely the skin record.
Thus the balance estimates computed with those charges combine to give
the result after recording.
-/

/-- Error to tolerate after recording. -/
abbrev Pass (γ : ℋ ℝ) (x : ℋ Event) (F : ℋ TenF) :=
  K.g.Sym ⊤ F (chart x) (fun _ => wheelCost x)
    (rate γ (-500*theta) (x 0) * wheel x ^ highN)

lemma Seen.record_error
    (h : Seen (port M c x C) (f - g - b) w)
    (kg : Joint g x) (kb : Joint b x) (hv : v ∈ M) :
    K.g.Sym ⊤ (record v f - record v g - record v b) x C (w * charge c v) := by
  simp only [sub_sub] at h ⊢
  exact (h.recording_sub (kg.add kb) hv).congr
    (Echo.refl.sub (kg.record_add kb v).symm)

namespace Fabric
variable (h : Fabric m γ s Q) {r : ℋ TenF}
include h

lemma voucher (hv : Reads γ v) :
    Ports m (rate γ 0.0001 (x 0)) (record v (s.skin Q)) (record v s.core) x := by
  refine (h.stamp.voucher hv.once).mono ((Dom.mul .refl (hv.price _)).trans ?_)
  unfold rate
  dominance only

lemma icing (hv : Reads γ v) :
    Ice m (rate γ 0.0001) (s.rebates Q v) (record v s.core) :=
  icing_of fun _ => h.voucher hv

lemma paid_error (hv : Reads γ v)
    (a : Seen (bench γ x) (s.answer Q r - s.flare - restore f) (err x (-800)))
    (k : Joint (restore f) (chart x)) :
    Pass γ x (s.acc Q r v - s.pulse v - record v f ∘ chartInv) := by
  refine (a.record_error (h.supply.both _).2 k hv.once).mono
    ((Dom.mul .refl (hv.price _)).trans ?_)
  have d : K.g.Dom (pay (-800*theta) * rate γ (300*p) (x 0)) (rate γ (-500*theta) (x 0)) := by
    unfold rate
    dominance only
  exact (d.mul Dom.refl).congr (Ev.all (mul_right_comm _ _ _))

end Fabric

lemma lab_error (hx : Full x) {F G : ℋ TenF}
    (h : K.g.Sym ⊤ (F - G) x (fun _ => wheelCost x) (w * err x (-10000)))
    (hw : K.g.Dom (w * pay (-10000*theta)) (rate γ (-500*theta) (x 0))) :
    Pass γ x (F ∘ chartInv - G ∘ chartInv) :=
  hx.lab_sym (fair_wheel x)
    (h.mono ((hw.mul .refl).congr (Ev.all (mul_assoc _ _ _))))

namespace Fabric
variable (h : Fabric m γ s Q) {r : ℋ TenF}
include h

/-- Law acceleration upon reading is paid for by pulse acceleration
plus ice, up to high-order error. With harmless gap in the metric. -/
lemma sale (hv : Reads γ v) (hx : On x) (hg : Harmless r x) :
    Pass γ x (s.acc Q r v - s.pulse v - s.rebates Q v ∘ chartInv) := by
  have a := hx.wet.full
  by_cases d : Deep x
  · have k := (h.stamp.regular d.zoned).zoom (a.zoom_inv m.fair)
    have e := h.paid_error hv (h.inner_response hx d hg) k.unthrough.joint
    have q := lab_error (γ := γ) a ((h.icing hv).inner hx.wet d)
      (by unfold rate; dominance only)
    exact (e.sub q).congr (Ev.all (Eventually.of_forall fun _ =>
      (sub_sub_sub_cancel_right ..).symm))
  · have k := (h.stamp.wheel_seen hx.wet ((fresh_or_deep x).resolve_right d)).zoom
      (a.zoom_inv (fair_wheel x))
    refine (h.paid_error hv (h.outer_response hx d hg) k.unthrough.joint).congr ?_
    exact Echo.refl.sub (Echo.compose (mince_far (by dominance only [d])) (inv_tendsto _))

end Fabric

lemma rebate_of {F R B : ℋ TenF} {u : ℝ}
    (h : Ice m (rate γ u) R B)
    (k : ∀ y : ℋ Event, Cleat y → Pass γ y (F - R ∘ chartInv)) :
    Rebate m γ u F :=
  ⟨R, B, h, wedge_band (fun y z => Rich.tail (k y z)) le_rfl (by unfold highN; price only)⟩

lemma Fabric.rebate (h : Fabric m γ s Q) {r : ℋ TenF}
    (hv : Reads γ v) (hg : Gap r) :
    Rebate m γ 0.0001 (s.acc Q r v - s.pulse v) :=
  rebate_of (h.icing hv) fun _ hx => h.sale hv hx.on (hg.harmless hx)

/-! ## Price through reads

Field prices for any record word of interest. -/

abbrev roomN := root - 120

lemma room_high : roomN ≤ highN := by unfold roomN highN; omega

lemma room_gap (j : ℕ) (hj : j ≤ root+500) : ((j-roomN : ℕ) : ℝ) ≤ 620 := by
  exact_mod_cast show j - roomN ≤ 620 by unfold roomN; omega

lemma room_price :
    300*p + Rich.charge + (root-roomN : ℕ)*(2*p) ≤ (0.0001 : ℝ) := by
  price only [room_gap root (by omega)]

lemma room_tail (x : ℋ Event) : K.g.Dom (tail x) (wheel x ^ roomN) := by
  have n : (roomN : ℝ) ≤ slope := by unfold roomN; price only
  dominance only [n, wheel_pos x, wheel_hi x]

namespace Fabric
variable (h : Fabric m γ s Q)
include h

/-- High richness after recording any field satisfying the shape estimates;
used for both splice and cool splice. -/
lemma ticket (hv : Reads γ v) (hx : Wet x) (k : Figure γ f s.regular x) :
    Rich x roomN (charge (pricePC γ (x 0)) v) (record v f) (chart x) := by
  by_cases d : Far x
  · refine Rich.tail (((k.warm d).recording hv.once).mono ?_)
    exact (Dom.mul .refl (show K.g.Dom (1 : ℋ ℝ) (wheel x ^ roomN)
      by dominance only [wheel_pos x, d.wheel_lo])).congr (Ev.all (mul_comm _ _))
  have b := h.slow (zone_of_near d)
  refine ⟨record v s.regular, ?_, ?_⟩
  · simpa using (b.recording hv.once).cost (fun _ => m.cap_glint)
  · exact ((k.tail_at (.inl hx) d).recording_sub b.joint hv.once).mono
      ((Dom.mul .refl (room_tail x)).congr (Ev.all (mul_comm _ _)))

lemma band (hv : Reads γ v) :
    (Fourth.I.wed 50 γ).Band root (2*p) 0.0001 (s.h Q v) :=
  wedge_band (fun _ z => (h.ticket hv z.on.wet (h.whole (.inl z.on.wet))).mono
    (hv.price _)) room_high room_price

lemma weft : Weft γ s Q m where
  basket := h.basket
  smooth y z := by
    evrw [← chart_right.mono (fun k => k y)]
    exact (h.observed (.inl (on_50 z).wet)).1.joint
  base := gap_of fun _ z => by
    evt [h.base z.on] with e
    filter_upwards [e] with _ e using sub_eq_zero.mpr e.symm
  inner := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro y z
    change Below (chartInv y) at z
    evrw [← chart_right.mono (fun k => k y)]
    exact (h.whole (.inl z.wet)).lower z
  band i := h.band (Reads.one γ i)

/-! # Shape at low mode
For EDrop: for the first variation see `Fabric.cutout`; for nominal,
`shade_base`.

## Cool splice

Our estimate with slow time cost on deep shells uses the cool splice
which removes a direct packet displacement. On record fields, the
CP displacement characterization is global, not just on the wedge.
So for the first variation we define the actual `spare` by removing
that displacement, then compare to the cool record as germs.
-/

lemma cool_seen (hx : Wet x ∨ Tiny x) :
    Seen (bench γ x) (s.clipCool Q) 1 :=
  h.observe hx (h.cool hx).toFigure

lemma detach :
    CPDisp (envelope γ) (s.h Q [0] - s.spare Q) := by
  simp only [Strokes.spare, sub_sub_cancel]
  exact h.supply.change 0

lemma spare_eq (hx : Wet x ∨ Tiny x) :
    Echo (s.spare Q) (record [0] (s.clipCool Q)) (chart x) := by
  let v := [(0 : Fin 2)]
  have e := (h.observed hx).1.joint.record_sub (h.cool_seen hx).joint v
  have a : Joint s.spark (chart x) := (h.supply.both _).1
  have b : Joint s.cool (chart x) := ((Basis.coal.supply h.weight h.supply.cool).both _).1
  evt [e, a.arcs v.length, b.arcs v.length] with e a b
  filter_upwards [e, a, b] with y e a b
  apply sub_eq_of_eq_add'
  refine sub_eq_iff_eq_add.mp (e.symm.trans ?_)
  let A := Splice.chip y • ContinuousLinearMap.id ℝ (Ten ℝ)
  let F := fun q => s.spark q y
  let G := fun q => s.cool q y
  have u : (fun q => (s.clip Q - s.clipCool Q) q y) = (fun q => A ((F-G) q)) := by
    funext q
    change blend (s.regular + s.spark) (s.outer Q) q y -
        blend (s.regular + s.cool) (s.outer Q) q y =
      Splice.chip y • (s.spark q y - s.cool q y)
    simp [blend, ← smul_sub]
  unfold Coal.record
  rw [u, pds_clm A v (show CAt _ (F-G) 0 from a.sub b)]
  exact congrArg A (pds_sub v a b)

lemma uncut_ticket (hv : Reads γ v) :
    Ev (∀ x ∈ ocean.under, record v (s.clipCool Q) (chart x) = record v s.regular (chart x)) := by
  refine under_closure (f := record v (s.clipCool Q) ∘ chart)
    (B := record v s.regular ∘ chart) ?_ ?_ ?_
  · intro y z
    exact ((z.full.aligned_sym (fair_wheel y)
      ((h.cool_seen (.inl z)).recording hv.once)).uc 0 le_top).mono fun e => e.continuousAt
  · intro y z
    exact ((z.full.aligned_sym m.fair
      ((h.slow z).recording hv.once)).uc 0 le_top).mono fun e => e.continuousAt
  · intro y z
    exact (((h.cool (.inl z.wet)).lower z).recording v).value

end Fabric

/-! ## Cool shade -/

open Fourth.Drop

lemma soft_cap : K.g.Dom Mode.low.cap (pay Region.interior.soft) := by
  change K.g.Dom RI (pay (a * Epoch.tiny 70000000 / 10000 / 10000))
  unfold RI
  dominance only

lemma tip_cap (j : Fin 4) : K.g.Dom (ceiling Mode.low.cap j) (Tip.cap j) := by
  cases j using Fin.cases with
  | zero => exact soft_cap
  | succ _ =>
    change K.g.Dom (H.val^6) (H.val^Tip.B)
    unfold Tip.B
    dominance only

lemma tip_tail (hp : Polar x) (ht : ¬ Tiny x) :
    K.g.Dom (tail x) (ocean.ρ x ^ (root - (100 : ℝ))) := by
  dominance only [hp.wheel_rho (nontiny_lo ht), hp.pos, wheel_pos x, hp.bd]

namespace Fabric
variable (h : Fabric .low 0 s Q)
include h

lemma tipped_ticket (hv : Reads 0 v) (hx : Wet x) (d : ¬ Far x) (t : Tipped x) :
    K.g.Sym ⊤ ((record v (s.clipCool Q) - record v s.regular) ∘ chart ∘ ocean.boxMap x)
      (ocean.boxPt x) Tip.cap
      (charge (pricePC 0 (x 0)) v * ocean.ρ x ^ (root - (100 : ℝ))) := by
  have k := h.cool (.inl hx)
  rcases k.split (.inl hx) d with e | ⟨p, nt⟩
  · exact Sym.zero.congr (e.recording v).zero.shell
  · have a := (k.tipped p t).record_fixed_sub (A := chart ∘ ocean.boxMap x)
      (target_seat (γ := 0) (x := x) (T := Mode.low.cap))
      (h.cool_seen (.inl hx)).joint (h.slow p.1.zoned).joint hv.once
    exact (a.cost tip_cap).mono ((Dom.mul .refl (tip_tail p.1 nt)).congr (Ev.all (mul_comm _ _)))

lemma shade (hv : Reads 0 v) {F : ℋ TenF} {u : ℝ}
    (budget : ∀ t : ℋ ℝ, K.g.Dom (charge (pricePC 0 t) v) (pay u))
    (e : ∀ y : ℋ Event, On y → Echo F (record v (s.clipCool Q)) (chart y))
    (p : ∀ y : ℋ Event, Wet y ∨ Tiny y → Ev (F (chart y) = record v (s.clipCool Q) (chart y))) :
    Shade u F (record v s.regular) where
  regular y z := by
    change Zoned y at z
    refine ((z.full.aligned_sym Mode.low.fair ((h.slow z).recording hv.once)).cost
      (fun _ => soft_cap)).mono ?_
    simpa only [one_mul] using! budget (y 0)
  under := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro y z
    have k : Wet y := by
      evt [z, ocean_good.under_wedge] with z a
      exact a z
    evt [z, p y (.inl k), h.uncut_ticket hv] with z p r
    exact p.trans (r _ z)
  inner := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro y d
    have z : Tiny y := by dominance only [d, size_nonneg y]
    evt [p y (.inr z), (((h.cool (.inr z)).tiny z).recording v).value] with p r
    exact p.trans r
  deep y z r t := by
    have a : On y := z.mono fun z => z.2
    have k : Tipped y := t.mono fun t => t.2
    have d := shade_case a (z.mono fun z => z.1) r k
    refine ((h.tipped_ticket hv a.wet d k).mono ((budget _).mul .refl)).congr ?_
    exact ((e y a).sub (Echo.refl (F := record v s.regular))).shell

lemma shade_base : Shade 0 gClip (gPartOn tuned) := by
  evrw [← Strokes.regular_zero s]
  apply h.shade Reads.nil
  · intro
    change K.g.Dom (1 : ℋ ℝ) (pay 0)
    dominance only
  · intro y z
    evt [h.base z, h.cool_zero] with e t
    show gClip =ᶠ[𝓝 (chart y)] s.clipCool Q 0
    exact t.symm ▸ e.symm
  · intro y z
    evt [h.base_value z, h.cool_zero] with e t
    exact e.symm.trans (congrFun t.symm _)

end Fabric

lemma low_budget (t : ℋ ℝ) :
    K.g.Dom (charge (pricePC 0 t) [0]) (pay 0.0001) :=
  ((Reads.one ..).price_zero t).trans (by dominance only)

namespace Fabric
variable (h : Fabric .low 0 s Q)
include h

lemma shade_spare : Shade 0.0001 (s.spare Q) (record [0] s.regular) :=
  h.shade (Reads.one ..) low_budget (fun _ z => h.spare_eq (.inl z.wet))
    (fun _ z => (h.spare_eq z).value)

lemma spare_band : spliceV.Band root (2*p) 0.0001 (s.spare Q) := by
  have hv := Reads.one 0 0
  refine splice_band ?_ room_high room_price
  intro y z
  exact ((h.ticket hv z.wet (h.cool (.inl z.wet)).toFigure).congr
    (h.spare_eq (.inl z.wet))).mono (hv.price_zero _)

end Fabric

/-! ## Light and optical profile -/

lemma macro_iff : EuMacro tuned (chart x) ↔ On x ∧ Far x := by
  change (On (chartInv (chart x)) ∧ K.Lo 0 ‖ocean.rel (chartInv (chart x))‖) ↔ _
  evrw [chart_left.mono (fun e => e x)]
  exact and_congr_right fun _ => ⟨fun e => far_iff.mpr (by dominance only [e]), far_rel⟩

lemma soft_nonneg : 0 ≤ Region.interior.soft := by
  change 0 ≤ a * Epoch.tiny 70000000 / 10000 / 10000
  price only

open Fourth.Opt

lemma profile_coverage (k : Profile.sees (chart x)) : Wet x ∧ ¬ Deep x := by
  unfold Profile.sees at k
  evrw [chart_left.mono (fun e => e x)] at k
  rcases k with k | k
  · exact ⟨(profile_bulk k).1.wet, (profile_bulk k).2.not_deep⟩
  · exact ⟨(profile_front k).1.wet, (profile_front k).2.2.2.1⟩

namespace Fabric
variable (h : Fabric .low 0 s Q)
include h

lemma light :
    (spliceV.restrict Light).Band 0 Region.interior.soft 0.0001 (s.h Q [0]) := by
  apply (View.band_zero_iff soft_nonneg).mpr
  intro y
  evrw [← chart_right.mono (fun e => e y)]
  rintro ⟨_, k, a⟩
  obtain ⟨t, d⟩ := macro_iff.mp k
  have u := (h.host_bay ⟨t.wet, d⟩).congr target_flat (h.off_patch ⟨t.wet, d⟩ a)
  exact ((u.recording (Reads.one 0 0).once).cost (fun _ => soft_cap)).mono
    (.mul .refl (low_budget _))

lemma host_front (hx : Profile.front x) :
    Seen ((box .simple (pricePC 0 (x 0)) x (Profile.cost x)).through (fun _ => chart))
      s.host 1 := by
  obtain ⟨t, z, a, _⟩ := profile_front hx
  have u := ((h.slow (zone_of_near z)).zoom (t.wet.full.zoom_aligned Mode.low.fair)).zoom
    ((box_profile hx).through _)
  rcases t.wet.region z a.not_tiny with p | b
  · have v := ((h.host_mid p).mono (tail_one x)).zoom (h.box_fixed p.1 a.not_tiny)
    have k : Zoom (box .simple (pricePC 0 (x 0)) x (Mode.low.slow.cap x))
        (box .simple (pricePC 0 (x 0)) x (Profile.cost x)) :=
      Zoom.enlarge (profile_box p.1)
    simpa only [Pi.sub_apply, sub_add_cancel] using (v.zoom (k.through _)).add u
  · exact u.congr (target_box.through (chart_aims _)) ((h.bond _).lower b)

/-- On profile tests, the spare tail is exactly the wave variation. -/
lemma trace_eq (hx : Profile.sees y) :
    Echo (s.spare Q - record [0] s.host) (record [0] (s.waves Q)) y := by
  evrw [← chart_right.mono (fun e => e y)] at hx
  evrw [← chart_right.mono (fun e => e y)]
  obtain ⟨t, d⟩ := profile_coverage hx
  have j := h.host_chill t ((fresh_or_deep _).resolve_right d)
  have u := (h.observe (.inl t) j.toFigure).joint
  refine ((h.spare_eq (.inl t)).sub Echo.refl).trans
    (((h.cool_seen (.inl t)).joint.record_sub u _).symm.trans ?_)
  have a := h.cool_out d
  exact ((a.sub Like.refl).trans (Like.of_eq (Ev.all (add_sub_cancel_left ..)))).recording _

lemma trace_wave (l : ℋ Kit.Lens) (hl : Ev l.Ok) :
    ∃ a, Profile.Trace (pay 0.0001) (record [0] s.host) (s.spare Q) l a := by
  obtain ⟨a, q⟩ := (Basis.traces h.played.full h.support.sound).variation l 0
  refine ⟨a, ?_⟩
  intro x z y t
  have v : h.rotor.On l x y := by
    refine ⟨hl, z, ?_⟩
    evt [hl, h.played.tubes] with hl e
    unfold y Ribbon.Album.place
    have e : h.rotor.tubes h.rotor.p l = uTubeOn tuned l := e l hl
    rw [e]
  change Readout.At _ _ _ _ _ ((s.spare Q - record [0] s.host) y) _
  evrw [(h.trace_eq t).value]
  refine q v profile_cap ?_
  change K.g.Dom (H.val ^ 4 * Winding.escrow 0 l (y 0) 0) _
  simp only [Winding.escrow, envelope, zero_mul, Real.exp_zero]
  dominance only

lemma profile : Fourth.Opt.Profile (pay 0.0001) (record [0] s.host) (s.spare Q) where
  host_bulk y t := by
    obtain ⟨a, d⟩ := profile_bulk t
    refine ((a.wet.full.aligned_sym Mode.low.fair
      ((h.host_bay ⟨a.wet, d⟩).recording (Reads.one 0 0).once)).cost (fun _ => profile_cap)).mono ?_
    simpa only [one_mul] using! low_budget (y 0)
  host_front y t := by
    refine ((h.host_front t).record_fixed (A := chart ∘ ocean.boxMap y)
      (Reads.one 0 0).once).mono ?_
    simpa only [one_mul] using! low_budget (y 0)
  off y t := by
    refine Ev.imp_iff.mpr (fun e => ?_)
    evt [((h.trace_eq t).trans ((h.waves_zero e).recording [0])).value] with a
    exact sub_eq_zero.mp (a.trans (pds_zero _))
  trace := h.trace_wave

lemma cutout : Cutout (s.h Q [0]) :=
  ⟨h.light, _, _, _, h.detach, h.shade_spare, h.spare_band, h.profile⟩

end Fabric

/-! # Nominal estimates

## Low comparison with uncut metric

On Deep, the clipped field and the uncut (by flatness below) are close
to the regular witness through many derivatives. Off Deep they coincide.
-/

abbrev lowN := root/6
abbrev steps := root/10

lemma pre_room : (lowN : ℕ∞) + steps ≤ kHost := by
  exact_mod_cast (by unfold lowN steps kHost; omega : lowN + steps ≤ kHost)

/-- At low order, flatness at splice depths easily buys back unit cost. -/
lemma flat_price :
    K.g.Dom ((glint * pay (-0.39*p)) ^ steps * glint ^ lowN) (pay (-300*theta)) := by
  unfold steps lowN
  dominance only

lemma clipped_price (hd : Deep x) :
    K.g.Dom (tail x * wheelCost x ^ lowN) (pay (-300*theta)) := by
  unfold lowN
  dominance only [wheel_pos x, hd.wheel_bd]

lemma Full.back_sym {k : ℕ∞} {F : ℋ TenF} (hx : Full x)
    (h : K.g.Sym k (F ∘ chart) x (fun _ => glint) w) :
    K.g.Sym k F (chart x) (fun _ => glint) w := by
  refine (hx.lab_sym fair_glint h).congr ?_
  evt [chart_right] with e
  exact Eventually.of_forall fun y => congrArg F (e y).symm

namespace Fabric
variable (h : Fabric .low 0 s Q)
include h

lemma uncut_low_flat (z : Zoned x) :
    K.g.Sym ((lowN : ℕ∞)+steps) ((gU - s.regular 0) ∘ chart) x (fun _ => glint) 1 :=
  z.full.aligned_sym fair_glint
    ((((stories.raw.u.low _).lower pre_room).cost (fun _ => by dominance only)).sub
      (((h.slow z).slice.lower le_top).cost (fun _ => Mode.low.cap_glint)))

lemma uncut_low (hd : Deep x) :
    K.g.Sym lowN (gU - s.regular 0) (chart x) (fun _ => 1) (pay (-300*theta)) := by
  apply Rich.unit_cost (hd.zoned.full.back_sym ?_) (by dominance only) flat_price
  have e : Ev (Set.EqOn ((gU - s.regular 0) ∘ chart) 0 ocean.under) := by
    simp only [Set.EqOn, Ev.forall_iff, Ev.imp_iff]
    exact fun _ z => (h.lower_base z).mono fun t => sub_eq_zero.mpr t
  simpa only [Pi.one_apply, one_mul] using ocean_good.flat_bd
    (k := lowN) (j := steps) (w := 1) (R := glint) (by dominance only)
    (fun _ z => h.uncut_low_flat z) e hd.zoned _ hd.radius.1 hd.radius.2

lemma low (hx : On x) :
    K.g.Sym lowN (gClip - gU) (chart x) (fun _ => 1) (pay (-300*theta)) := by
  suffices K.g.Sym lowN (s.clip Q 0 - gU) (chart x) (fun _ => 1) (pay (-300*theta)) from
    this.congr ((Echo.symm (h.base hx)).sub Echo.refl)
  by_cases hd : Deep x
  · have a := (h.whole (.inl hx.wet)).tail_at (.inl hx.wet) hd.not_far
    have d := Rich.unit_cost (a.slice.lower le_top)
      (Mode.low.cap_big.trans (Mode.low.cap_wheel x)) (clipped_price hd)
    refine (d.sub (h.uncut_low hd)).congr ?_
    exact Ev.all (Eventually.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)
  · refine Sym.zero.congr ?_
    evt [(h.clip_out hd).slice, h.outer_germ hx (fun t => hd t.deep)] with e k
    filter_upwards [e.trans k] with _ u using sub_eq_zero.mpr u

end Fabric

/-! ## Conclusion for nominal

Sale on the empty word. Clipped field at plot center agrees with
the nominal splice as germs here **and** on sensor patch, so law
output agrees too. Ice term vanishes since rebased values are zero.
-/

lemma law_germ {E : Type} [TopologicalSpace E] [Zero E]
    {F G : ℋ (E → TenF)}
    (p : ∀ y : ℋ Event, Ev (chart y ∈ readPatch) → Ev (uncurry F =ᶠ[𝓝 (0, chart y)] uncurry G))
    (e : Ev (uncurry F =ᶠ[𝓝 (0, x)] uncurry G)) :
    Ev (uncurry (fun q => (station.law .inner).F (F q)) =ᶠ[𝓝 (0, x)]
      uncurry (fun q => (station.law .inner).F (G q))) := by
  have a : Ev (∀ y ∈ readPatch, uncurry F =ᶠ[𝓝 (0, y)] uncurry G) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr (by
      evrw [← chart_right.mono (fun e => e y)]
      exact p _)
  evt [Basis.patch.patched, a, e] with h a e
  exact h.F_congr (fun _ => (station.law .inner).base.a) a e

lemma law_echo {F G : ℋ TenF}
    (p : ∀ y : ℋ Event, Ev (chart y ∈ readPatch) → Echo F G (chart y))
    (e : Echo F G x) :
    Echo ((station.law .inner).F F) ((station.law .inner).F G) x := by
  apply Like.slice (f := fun _ => _) (g := fun _ => _)
  exact law_germ (F := fun _ => F) (G := fun _ => G)
    (fun y a => (p y a).mono fun t => t.comp_tendsto continuousAt_snd)
    (e.mono fun t => t.comp_tendsto continuousAt_snd)

lemma rebates_base [Cur] (s : Strokes) (Q : Bobbin) : s.rebates Q [] = 0 := by
  change mince (s.skin Q 0) (s.core 0) = 0
  funext y
  simp [mince, Strokes.skin, Strokes.core, Strokes.rebase]

namespace Fabric
variable (h : Fabric .low 0 s Q)
include h

lemma nominal_error (hx : On x) :
    Rich x highN (pay (-500*theta)) ((station.law .inner).F gClip - flare) (chart x) := by
  have z := h.sale Reads.nil hx (harmless_zero x)
  unfold Pass at z
  evrw [rate_zero (-500*theta) (x 0), Ev.all (rebates_base s Q)] at z
  have a : Echo ((station.law .inner).F (s.clip Q 0)) ((station.law .inner).F gClip) (chart x) :=
    law_echo (fun _ k => h.base (port_on k)) (h.base hx)
  apply Rich.tail
  refine z.congr ?_
  evt [a, h.supply.base] with a e
  change _ =ᶠ[𝓝 _] (s.law 0).F (s.clip Q 0 + 0) - Coal.flare s.coal 0 - 0
  rw [s.law_zero, add_zero, e.1, sub_zero]
  exact a.symm.sub EventuallyEq.rfl

lemma better (hx : On x) :
    Rich x roomN (pay 0) gClip (chart x) :=
  ((h.ticket Reads.nil hx.wet (h.whole (.inl hx.wet))).congr (Echo.symm (h.base hx))).mono
    (show K.g.Dom (1 : ℋ ℝ) _ by dominance only)

lemma nominal : NomClip gClip flare where
  shade := h.shade_base
  band := splice_band (fun _ => h.better) room_high (by price only [room_gap _ le_rfl])
  better := splice_band (fun _ => h.better) room_high (by unfold roomN; price only)
  low y z := by
    have q := h.low (x := chartInv y) z
    evrw [chart_right.mono (fun e => e y)] at q
    exact q.mono (show K.g.Dom _ (1 * pay (-300*theta)) by dominance only)
  error := splice_band (fun _ => h.nominal_error) le_rfl (by unfold highN; price only)

end Fabric

end

/-! # First variation: reference comparison -/

variable {σ : ℋ Wage} {F B : ℋ TenF}

/-! ## Comparison strokes

Keep the slow draft direction and scale its messages by one frozen
coefficient, forming axis 0. Put the remainder on axis 1.
The second response is small *near the observation*: only there
do we need a Bond at the smaller price.
-/

def twin [Cur] (s : Strokes) (c : ℝ) : Strokes :=
  ![((s 0).1, 0, c • letter, 0),
    (0, (s 0).2.1, (s 0).sent - c • letter, (s 0).extra)]

lemma first [Cur] (s : Strokes) (c t : ℝ) :
    s.atQ (Pi.single 0 t) = (twin s c).atQ (fun _ => t) := by
  rw [s.at_single]
  change t • _ = t • _ + t • _
  rw [← smul_add]
  congr 1
  exact Prod.ext (add_zero _).symm (Prod.ext (zero_add _).symm
    (Prod.ext (add_sub_cancel ..).symm (zero_add _).symm))

def wages (γ : ℋ ℝ) : ℋ Pay :=
  fun t => ![Winding.cost γ t 0, rate γ (-0.2*a) t]

lemma wages_small (γ t : ℋ ℝ) :
    K.g.Dom (rate γ (-0.008) t) (pay (-0.006) * rate γ (-0.2*a) t) := by
  unfold rate
  dominance only

namespace Fabric
variable (h : Fabric m γ s Q)
include h

lemma twin_rig (c : ℋ ℝ) : Rigged m (wages γ) (twin s c) := by
  have k := h.sew 0
  intro i
  fin_cases i
  · exact ⟨k.rig.step, k.rig.near, k.rig.tiny, k.rig.msg, fun _ => Sym.zero, fun _ => Dom.zero⟩
  · have a := Rig.zero (m := m) (wage_rate h.weight (-0.2*Ep.a))
    exact ⟨a.step, a.near, a.tiny, a.msg, fun x => (k.small x).mono (wages_small γ _),
      fun i => (k.scale i).trans (wages_small γ _)⟩

lemma twin_bond (k : Sends γ (s 0) σ) (τ : ℋ ℝ) :
    Bond m (wages γ) (twin s (σ τ)) τ where
  rig := h.twin_rig _
  put {i} hi a {t} ht e j := by
    have hτ := (wage h.weight).near (Close.symm' ht)
    fin_cases j
    · exact slow_letter hi a (((k.size τ).trans hτ).trans (by
        change K.g.Dom _ (Winding.cost γ t 0)
        unfold Winding.cost Winding.slack
        dominance only))
    · have hb := (wage h.weight).season e
      have d := k.diff (slot_stamp hi e ht)
      have r : K.g.Dom (σ (birth i).slot - σ τ) (rate γ (-0.2 * Ep.a) t) := by
        unfold rate
        dominance only [hτ, hb, d]
      have m : K.g.Dom (Stitch.margin * envelope γ (birth i).slot) (rate γ (-0.2*Ep.a) t) := by
        unfold rate Stitch.margin
        dominance only [hb]
      simpa only [sub_smul, sub_add_sub_cancel] using!
        ((k.put hi).widen m).plus (slow_letter hi a r)

end Fabric

/-! ## Reading the diagonal -/

lemma draw {f : Film} {y : Event} (k : CAt 1 (fun q => f q y) 0)
    (A : ℝ →L[ℝ] X 2) :
    deriv (fun t => f (A t) y) 0 = fderiv ℝ (fun q => f q y) 0 (A 1) :=
  (k.diff1.hasFDerivAt.comp_hasDerivAt_of_eq 0
    A.hasFDerivAt.hasDerivAt (map_zero A).symm).deriv

lemma at0 {f : Film} {y : Event} (k : CAt 1 (fun q => f q y) 0) :
    deriv (fun t => f (Pi.single 0 t) y) 0 = record [0] f y :=
  draw k (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0)

/-- Axis 0 of `f` is the diagonal of `g`; axis 0 of `g` is a reference `a`.
Then the `[0]` record of `f` is the reference variation plus
the `[1]` record of `g`. -/
lemma Joint.diagonal {f g : ℋ Film} {a : ℋ (ℝ → TenF)} (h : Joint f x) (k : Joint g x)
    (e : Ev (∀ t : ℝ, f (Pi.single 0 t) = g (fun _ => t)))
    (ha : Ev (uncurry (fun t => g (Pi.single 0 t)) =ᶠ[𝓝 (0, x)] uncurry a)) :
    Echo (record [0] f) ((fun y => deriv (fun t => a t y) 0) + record [1] g) x := by
  evt [h.arcs 1, k.arcs 1, e, ha] with h k e ha
  have t : Tendsto (fun y => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h, k, t.eventually ha.eventuallyEq_nhds] with y h k b
  have axis_eq : (fun t => g (Pi.single 0 t) y) =ᶠ[𝓝 0] (fun t => a t y) :=
    b.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)
  rw [Pi.add_apply, ← axis_eq.deriv_eq, at0 k, ← at0 h]
  simp only [e]
  let A : ℝ →L[ℝ] X 2 := ContinuousLinearMap.pi fun _ => .id ℝ ℝ
  have u : A 1 = axis (X 2) 0 + axis (X 2) 1 := by
    change (fun _ => 1) = (Pi.single 0 1 : X 2) + Pi.single 1 1
    ext j; fin_cases j <;> simp
  change deriv (fun t => g (A t) y) 0 = _
  rw [draw k, u, map_add]
  rfl

/-! ## The reference axis

Compare axis 0 of the twin with a one-dimensional reference variation
extracted from the slow draft. In the draft, we can just replace
the message by the scaled one without affecting the varying chart
or regular witness. Host recall (Air) then applies, including throughout
the sensor patch. This gives equality of
the laws as plot germs and so equality of the variations as ordinary germs.
-/

section
variable [Cur]

abbrev scaled (s : Strokes) (c : ℝ) := (s 0).dx.scaled tuned c

abbrev run (s : Strokes) (c t : ℝ) := uDraftOn tuned + t • scaled s c

abbrev accel (s : Strokes) (c : ℝ) := (uDraftOn tuned).dacc (scaled s c)
abbrev witness (s : Strokes) (c : ℝ) :=
  (uDraftOn tuned).daccPart (uPartOn tuned) (scaled s c) (s 0).dB

lemma twin_law (s : Strokes) (c t : ℝ) :
    (twin s c).law (Pi.single 0 t) = station.law .inner := by
  rw [Strokes.law, Strokes.at_single]
  exact law_zero (smul_zero _)

lemma twin_chart (s : Strokes) (c t : ℝ) :
    (twin s c).chartP (Pi.single 0 t) = (run s c t).trim.chart := by
  rw [Draft.chart_trim, Strokes.chartP, Strokes.at_single]
  rfl

lemma twin_cert (s : Strokes) (c t : ℝ) :
    (twin s c).cert (Pi.single 0 t) = (run s c t).trim.accPart
      ((run s c t).trimPart (uPartOn tuned + t • (s 0).dB)) := by
  change ((twin s c).law (Pi.single 0 t)).base.F _ ∘ _ = _
  rw [Draft.accPart, Draft.back_trim, Draft.chart_trim, twin_law, Strokes.at_single,
    Stroke.labB, Stroke.regular]
  have e : (t • twin s c 0).bump = 0 := smul_zero _
  rw [e, add_zero]
  rfl

end

namespace Fabric
variable (h : Fabric m γ s Q)
include h

lemma twin_recall (c : ℋ ℝ) (hf : Fresh x) :
    Ev (uncurry (fun t : ℝ => (twin s c).host (Pi.single 0 t)) =ᶠ[𝓝 (0, chart x)]
      uncurry (fun t => (run s c t).trim.lab)) :=
  (h.twin_rig c).recall (c := c) (Ev.all ⟨rfl, rfl, rfl⟩) hf

lemma raw_axis (c : ℋ ℝ) (hf : Fresh x) :
    Ev (uncurry (fun t : ℝ => (twin s c).raw (Pi.single 0 t)) =ᶠ[𝓝 (0, x)]
      uncurry (fun t => (run s c t).trim.acc)) := by
  have e := law_germ (F := fun t : ℝ => (twin s c).host (Pi.single 0 t))
    (G := fun t => (run s c t).trim.lab)
    (fun _ k => h.twin_recall c (port_bay k).2.fresh) (h.twin_recall c hf)
  evt [e, ((h.twin_rig c).arch x).aims] with e a
  have t : Tendsto (fun z => (z.1, (twin s c).chartP (Pi.single 0 z.1) z.2))
      (𝓝 (0, x)) (𝓝 (0, chart x)) :=
    continuousAt_fst.prodMk_nhds (a.comp (single_nhds x) :)
  filter_upwards [t.eventually e] with z k
  simp only [uncurry, Strokes.raw, Draft.acc, comp_apply, twin_law, ← twin_chart]
  exact k

variable (k : Sends γ (s 0) σ)
include k

/-! First variations. For each test `x`, use the twin splitting with
coefficient `c` given by freezing the scalar at **this** time. -/

lemma raw_echo (hx : Wet x) (hf : Fresh x) :
    Echo (record [0] s.raw)
      (accel s (σ (x 0)) + record [1] (twin s (σ (x 0))).raw) x := by
  refine (h.raw_stamp.joint hx hf).diagonal
    ((h.twin_bond k (x 0)).stamp.joint hx hf) ?_ (h.raw_axis _ hf)
  exact Ev.all fun _ =>
    congrArg (fun r : Stroke => r.law.F r.host ∘ r.draft.chart) (first ..)

lemma cert_echo (hx : Zoned x) :
    Echo (record [0] s.cert)
      (witness s (σ (x 0)) + record [1] (twin s (σ (x 0))).cert) x := by
  have a := ((h.twin_bond k (x 0)).stamp.regular hx).joint
  refine (h.raw_stamp.regular hx).joint.diagonal
    (a := fun t => (run s (σ (x 0)) t).trim.accPart
      ((run s (σ (x 0)) t).trimPart (uPartOn tuned + t • (s 0).dB))) a ?_ ?_
  · exact Ev.all fun _ => congrArg (fun r : Stroke => (r.cert : TenF)) (first ..)
  · exact Ev.all (Eventually.of_forall fun _ => congrFun (twin_cert ..) _)

lemma host_echo (hx : Bay x) :
    Echo (record [0] s.host)
      ((uDraftOn tuned).dlab (scaled s (σ (x 0))) + record [1] (twin s (σ (x 0))).host)
      (chart x) := by
  refine (h.host_bay hx).joint.diagonal
    ((h.twin_bond k (x 0)).warm hx).joint ?_ (h.twin_recall _ hx.2.fresh)
  exact Ev.all fun _ => congrArg Stroke.host (first ..)

end Fabric

/-! ## Reference estimate

Prescale asks for the reference response at a point, with coefficient
frozen at that time. We can thus use this choice for our twin comparison at
the same point. The gains hold on all the pricing ports and for sensor reads.
-/

abbrev Choice (m : Mode) (γ : ℋ ℝ) (σ : ℋ Wage) (s : ℋ Strokes) (F B : ℋ TenF) :=
  PrescaleOutput m.spool tuned (envelope γ) σ F (s 0).dx (s 0).dB B

lemma record_top_one (i : Fin 2) : [i] ∈ (⊤ : PM) := by trivial

lemma wages_price (γ t : ℋ ℝ) :
    K.g.Dom (charge (wages γ t) [1]) (rate γ (-0.2*a) t) := by
  evrw [charge_one (wages γ t) 1]
  exact .refl

namespace Fabric
variable (h : Fabric m γ s Q)
variable (k : Sends γ (s 0) σ) (b : Choice m γ σ s F B)
include h k

lemma patch_diff (hx : Ev (chart x ∈ readPatch)) :
    K.g.Dom (s.h Q [0] (chart x) - (uDraftOn tuned).dlab (scaled s (σ (x 0))) (chart x))
      (rate γ (-0.2*a) (x 0)) := by
  have z := port_bay hx
  have a := ((h.twin_bond k (x 0)).warm z).recording (record_top_one 1)
  simp only [one_mul] at a
  refine (a.val.trans (wages_price γ _)).congr ?_
  have e := (h.off_patch z (h.zone_patch hx)).recording [0]
  evt [(e.trans (h.host_echo k z)).value] with e
  change s.h Q [0] (chart x) = _ + _ at e
  rw [e, add_sub_cancel_left]

include b

lemma detects : Detects γ σ (s.h Q [0]) := by
  intro y a x
  evrw [← chart_right.mono (fun e => e x)]
  intro z
  obtain ⟨u, v⟩ := b.reads a (macro_iff.mpr ⟨port_on z, (port_bay z).2⟩)
  refine ⟨u, (Dom.add ((h.patch_diff k z).trans ?_) (v.trans ?_)).congr
    (Ev.all (sub_add_sub_cancel ..))⟩
  · change K.g.Dom (rate γ _ (x 0)) (rate γ _ (x 0))
    unfold rate
    dominance only
  · change K.g.Dom (H.val ^ (-0.015 : ℝ) * envelope γ (x 0)) (rate γ _ (x 0))
    unfold rate
    dominance only

/-- On the pricing ports, first variations of raw and cert achieve
the desired ice data through the improved ice price. -/
lemma ports :
    Ports m (rate γ (-0.03*a) (x 0)) (record [0] s.raw - F)
      (record [0] s.cert - B) x := by
  have ref : Ports m (rate γ (-0.03*a) (x 0)) (accel s (σ (x 0)) - F)
      (witness s (σ (x 0)) - B) x :=
    (Ports.of_split (m := m) (b.residual x)).mono (by unfold rate; dominance only)
  have d := (h.twin_bond k (x 0)).stamp.voucher (record_top_one 1)
  have u : K.g.Dom (wool * charge (wages γ (x 0)) [1]) (rate γ (-0.03*a) (x 0)) :=
    (Dom.mul .refl (wages_price γ (x 0))).trans (by unfold rate; dominance only)
  exact (ref.add (d.mono u)).congr
    (fun z t => (h.raw_echo k z t).net)
    (fun z => (h.cert_echo k z).net)

end Fabric

/-! ## Rebating -/

lemma record_nilfilm (v : List (Fin 2)) : record v 0 = 0 :=
  funext fun _ => pds_zero _

lemma noise_price (γ t : ℋ ℝ) :
    K.g.Dom (Reel.gain * charge (Winding.pc γ t) [0]) (rate γ (-0.03*a) t) := by
  evrw [charge_one (Winding.pc γ t) 0]
  unfold Winding.pc Reel.gain rate
  dominance only

namespace Fabric
variable (h : Fabric m γ s Q)
include h

lemma skin_echo (hx : Wet x) (hf : Fresh x) :
    Echo (record [0] (s.skin Q)) (record [0] s.raw + record [0] (s.noise Q)) x :=
  (h.rig.record_rebase (h.bill_stamp.joint hx hf) 0).trans
    ((h.raw_stamp.joint hx hf).record_add (h.noise_stamp.joint hx hf) _)

variable (k : Sends γ (s 0) σ) (b : Choice m γ σ s F B)
include k b

/-- Now add noise (very cheap!) and rebase (doesn't affect first variations).
This gives the same small difference for skin and core. -/
lemma invoice (x : ℋ Event) :
    Ports m (rate γ (-0.03*a) (x 0))
      (record [0] (s.skin Q) - F) (record [0] s.core - B) x := by
  have n := (h.noise_stamp (x := x)).voucher (Reads.one γ 0).once
  simp only [record_nilfilm] at n
  have p := (h.ports k b).add (n.mono (noise_price γ (x 0)))
  simp only [add_zero] at p
  exact p.congr
    (fun z d => (h.skin_echo z d).net)
    (fun z => (h.rig.record_rebase ((h.raw_stamp.regular z).joint) 0).sub Echo.refl)

end Fabric

lemma mince_sub [Cur] (w x y z : TenF) :
    mince (w-y) (x-z) = mince w x - mince y z := by
  funext j
  simp only [mince, smul_sub, Pi.sub_apply]
  abel

lemma Selected.clip_error (h : Selected m γ (s 0) σ F)
    (b : Choice m γ σ s F B) (hx : Wet x) :
    Pass γ x (mince F B ∘ chartInv - F ∘ chartInv) := by
  obtain ⟨C, i⟩ := h.cold
  have k : Ice m (fun t => H.val ^ (0.001 : ℝ) * envelope γ t) F C :=
    ⟨i.split.mono (fun _ => by unfold rate; dominance only), i.germ⟩
  exact lab_error hx.full (k.mince_error b.splits hx)
    (by unfold rate; dominance only)

/-- Thus the sale can be adjusted. We want to pay the law acceleration
with pulses, desired ice `F`, plus a strictly cheaper ice. Indeed, after
blending both the offer and the demand, their difference is cheap
(`icing_of` from `invoice`); and blending `F` doesn't affect the charge
through error. -/
lemma Fabric.tangent (h : Fabric m γ s Q) {g : ℋ TenF}
    (hg : Gap g) (hf : Selected m γ (s 0) σ F) :
    Rebate m γ (-0.03*a) (s.acc Q g [0] - s.pulse [0] - F ∘ chartInv) ∧
    Detects γ σ (s.h Q [0]) := by
  obtain ⟨B, b⟩ := hf.chosen
  refine ⟨?_, h.detects hf.sends b⟩
  have i := icing_of (u := rate γ (-0.03*a)) (h.invoice hf.sends b)
  simp only [mince_sub] at i
  refine rebate_of i ?_
  intro y z
  have d := h.sale (Reads.one γ 0) z.on (hg.harmless z)
  refine (d.add (hf.clip_error b z.on.wet)).congr (Echo.of_eq ?_)
  evt []
  funext y
  simp only [Pi.sub_apply, comp_apply, Strokes.rebates]
  abel

end

/-! # Results -/

public theorem construction : Usually (NomClip gClip flare ∧ Canvas) := by
  generic e =>
    have : Ladder := demand% ladder
    have : Buffer := demand% buffer
    have : Basis := demand% Basis.usually
    have hv : Reads 0 [0, 1] := ⟨(by decide : [(0 : Fin 2), 1].Nodup), Or.inr (Ev.all rfl)⟩
    constructor
    · obtain ⟨_, h⟩ := still_play
      exact h.nominal
    exact {
      playable := playable
      weft := Fabric.weft
      cross := fun h g => ⟨h.band hv, h.rebate hv g⟩
      tangent := fun h g f => h.tangent g f
      shape := Fabric.cutout
    }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
