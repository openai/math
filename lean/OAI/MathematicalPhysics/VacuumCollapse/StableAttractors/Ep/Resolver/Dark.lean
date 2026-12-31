module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Air
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI

/-!
# Deep pulse estimates and overlap

As at the slow host level, the work is at lit births; we observe
through comoving windows there before moving to the wheel and to
the seat at tuned alignment.

See `playable` and `Fabric.basket`: satisfy both the ribbon and
the burst hypotheses with our stroke inputs. Thus control the deep
solution (`Fabric.spark_*`) including the acceleration charge
(`spark_balance`). And we get the crucial matching:
`Fabric.overlap`, comparing this solution and the outer one at
the overlap depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance EvRW Price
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

open Harness Gauge

/-! ## Playing the ribbons; coals

'Playing' means choosing the ribbon (wave and noise) fields.
In particular, our
slow host bounds give suitable inputs. Each birth's coal also meets
the hypotheses of burst theory.
-/

variable {l : ℋ Kit.Lens} {t : ℋ ℝ}

private lemma ribbon (h : Ev l.Ok) :
    Born (bID l) ∧ Ev (slowID (bID l) = false) := by
  rw [Born, ← Ev.and_iff]
  evt [h, Basis.shelf_.bij] with h bij
  exact bij.mapsTo h

private lemma ribbon_center (h : Ev l.Ok) : Ev ((birth (bID l)).center = l.t) := by
  evt [h, Basis.shelf_.ribbon] with h rib
  exact (rib l h).1

private lemma funded (h : ∀ j, Sew m γ (s j)) (hl : Ev l.Ok) (t : ℋ ℝ) :
    Stitch.Funded (ticket l) (Winding.escrow γ l t)
      (s.coal (bID l)).msg := by
  choose σ hσ using fun j => (h j).sends
  let r : ℋ ℝ := (birth (bID l)).slot
  refine ⟨fun j => σ j r, fun j => (s j).sent (bID l) - σ j r • letter (bID l), ?_, ?_⟩
  · evt [hl, Basis.shelf_.ribbon] with hl rib
    intro q
    simp only [s.msg_affine, ← (rib l hl).2.2, add_sub_cancel]
  intro j
  have d : K.g.Dom (envelope γ r) (Winding.escrow γ l t j) := by
    unfold Winding.escrow r envelope
    dominance only
  refine ⟨((hσ j).size r).trans d,
    (((hσ j).put (ribbon hl).1).widen (.mul .refl d)).change_put ?_ (Ev.all rfl)⟩
  evt [hl, Basis.shelf_.ribbon] with hl rib
  exact (rib l hl).2.1

lemma playable (w : Weight γ) (h : ∀ j, Sew m γ (s j)) :
    Winding.Playable s.shuttle m.cap γ := by
  have b := bond_of w h
  have r := (b 0).rig
  have one : K.g.Dom (1 : ℋ ℝ) Winding.slack := by unfold Winding.slack; dominance only
  refine ⟨m.bounds, w, Ev.and (Strokes.center_zero s) (Strokes.regular_zero s), ?_, ?_, ?_, ?_⟩
  · intro t
    exact (r.healthy.pose t).mask le_top
  · intro x hx
    change Bay x at hx
    have a := ((b (x 0)).warm hx).zoom (r.zoom_in hx.1.full)
    exact (a.sym.mono one).mask le_top
  · intro x hx
    have d : K.g.Dom (ocean.ρ x ^ density) (Winding.slack * ocean.ρ x ^ density) := by
      dominance only [one]
    exact (((b (x 0)).cold hx).sym.mono d).mask le_top
  · intro l hl
    exact Basis.align.scene r.healthy (Ev.all fun _ => ⟨rfl, rfl, rfl, rfl⟩) (funded h hl _)

lemma still_play : ∃ Q, Fabric .low 0 0 Q := by
  have h : ∀ _ : Fin 2, Sew .low 0 0 := fun _ => .zero weight_zero
  obtain ⟨Q, k⟩ := Basis.wind.play (playable (s := 0) weight_zero h)
  exact ⟨Q, weight_zero, h, k⟩

private lemma charge_price (γ t : ℋ ℝ) (j : Fin 2) :
    K.g.Dom (Coal.charge γ t) (pricePC γ t j) := by
  unfold pricePC rate Coal.charge envelope
  dominance only

private lemma sum_mono {I : Type} {c : ℋ (I → ℝ)}
    (γ t : ℋ ℝ) (i : Fin 2 ⊕ I) :
    K.g.Dom (Sum.elim (Winding.cost γ t) c i)
      (Sum.elim (fun _ => Coal.charge γ t) c i) := by
  cases i
  · simp only [Sum.elim_inl]
    unfold Winding.cost Winding.slack Coal.charge envelope
    dominance only
  · exact .refl

private lemma lit_up {u : ℋ StagePlot} (h : Lit u 0 t m.cap (Winding.cost γ t)) :
    Lit u 0 t m.cap (fun _ => Coal.charge γ t) :=
  ⟨h.rate, h.anchor, h.aligned, h.slots.cost (sum_mono _ _), h.amp.cost (sum_mono _ _),
    fun hx => (h.g hx).cost (sum_mono _ _), fun hx => (h.fr hx).cost (sum_mono _ _)⟩

namespace Fabric

variable (h : Fabric m γ s Q) {i : ℋ BID}
include h

private lemma funded_all (hi : Born i) {v : ℋ (X 2)}
    (d : ∀ j, K.g.Dom (envelope γ (birth i).slot) (v j)) :
    Affixed (birth i).parcel (s.coal i).msg 0 v freight := by
  have letterOK := Basis.shelf_.put hi
  refine affix s letterOK ?_
  intro j
  obtain ⟨σ, k⟩ := (h.sew j).sends
  have f := letterOK.scale_real ((k.size _).trans (d j))
  have small : K.g.Dom (Stitch.margin * envelope γ (birth i).slot) (v j * freight) := by
    unfold Stitch.margin freight
    dominance only [d j]
  simpa only [sub_add_cancel] using ((k.put hi).widen small).plus f

private lemma off (hi : Born i) (hs : Ev (x 0 ∈ (birth i).season)) (hn : ¬ Hall x i) :
    Like (s.beam i) 0 (chart x) := by
  refine beam_off (h.rig.virtual hi hs).present.lit (h.funded_all hi ?_) hn
  exact fun j => ((wage h.weight).season hs).trans (by
    unfold Winding.cost Winding.slack
    dominance only)

lemma basket : Coal.Basket γ m.cap s.coal := by
  intro i hi
  constructor
  · evt [Strokes.stage_zero s] with z
    exact ⟨z _, s.msg_null i⟩
  · intro t ht
    have e : window (birth i) t := by
      simp only [Set.mem_union, Ev.or_iff] at ht
      rcases ht with ht | ht
      · exact season_window hi ht
      · unfold window
        dominance only [((Basis.roster_.timed hi).flight ht).1]
    exact lit_up (h.rig.healthy.virtual _ |>.time e).present.lit
  · apply h.funded_all hi
    intro j
    unfold Coal.charge envelope
    dominance only
  · refine ⟨fun j => (s j).extra i, ?_, fun j => (h.sew j).extra hi⟩
    evt []
    intro q
    rw [Fin.sum_univ_two]
    rfl

lemma supply : Coal.Supply γ m.cap s.coal :=
  Basis.coal.supply h.weight h.basket

end Fabric

variable {i : ℋ BID}

/-! ## Lamp folds -/

section
variable {S : ℋ (BID → Coal)} (b : Coal.Basket γ m.cap S) (w : Weight γ)
include b w

private def light [Cur] (S : BID → Coal) (i : BID) : Film :=
  fun q => realPair ∘ (S i).fire i q

private def lightOp [Cur] (S : BID → Coal) (i : BID) : Film :=
  fun q => realPair ∘ (S i).flash i q

private lemma torch_burning (hi : Born i) : Coal.Burning γ m.cap i (S i) :=
  Basis.coal.burn w hi (b _ hi)

private lemma torch (x : ℋ Event) :
    Like (Coal.burst S) (∑ i ∈ lamps x, light S i) (chart x) := by
  apply lamps_fold
  · intro i hi
    evt [(torch_burning b w hi).season] with t
    intro q y n
    exact t q y fun e => n ((congrArg realPair e).trans pair_zero)
  · intro i hi hn
    apply Like.pair_off
    evt [hn, (torch_burning b w hi).off] with hn o
    exact (o _ hn).1

lemma torch_empty (hx : ∀ i : ℋ BID, ¬ LitHere x i) : Like (Coal.burst S) 0 (chart x) := by
  refine (torch b w x).trans (.of_eq ?_)
  evt [lamps_empty hx] with e
  simp [e]

private lemma torch_op (x : ℋ Event) :
    Like (Coal.flare S) (∑ i ∈ lamps x, lightOp S i) (chart x) := by
  apply lamps_fold
  · intro i hi
    evt [(torch_burning b w hi).slot, (Basis.roster_.timed hi).time] with t e
    intro q y n
    have hy := t q y fun e => n ((congrArg realPair e).trans pair_zero)
    exact e.2.2 ⟨by price only [hy], by price only [hy]⟩
  · intro i hi hn
    apply Like.pair_off
    evt [hn, (torch_burning b w hi).off] with hn o
    exact (o _ hn).2

private lemma torch_deep (hi : LitHere x i) (hd : Deep x) :
    Coal.Deep γ m.cap i (S i) ((birth i).uncom x) :=
  (torch_burning b w hi.born).deep _ hi.season hi.lane.space (by
    change K.Bd _ ((birth i).d (x 0))
    dominance only [hd, hi.radial, rho_size x])

end

/-! ## Deep transfer -/

@[expose] def ceiling (T : ℋ ℝ) : ℋ Event :=
  X.cons T fun _ => H.val ^ 6

private def pew (γ : ℋ ℝ) (s : ℋ Strokes) (x : ℋ Event) (i : ℋ BID) (T : ℋ ℝ) :=
  (deck .simple (pricePC γ (x 0)) x (birth i).center (ceiling T)).through s.chartP

variable {T : ℋ ℝ}

private lemma fare_fast (m : Mode) : fare m.cap fastT := by
  unfold fare fastT
  exact ⟨by dominance only [m.cap_solver], by dominance only⟩

lemma ceiling_fare (ht : fare m.cap T) (j : Fin 4) :
    fare m.cap (ceiling T j) := by
  cases j using Fin.cases with
  | zero => exact ht
  | succ _ => exact fare_H m

private lemma LitHere.wheel (hi : LitHere x i) (hp : Polar x) :
    K.g.Dom (Resolver.wheel x) ((birth i).d (x 0)) :=
  (hp.wheel_rho (nontiny_lo hi.not_tiny)).trans hi.radius

namespace Fabric

variable (h : Fabric m γ s Q)
include h

private lemma pew_bench (hi : LitHere x i) (hd : Deep x)
    (ht : K.g.Dom T fastT) :
    Zoom (pew γ s x i T) (bench γ x) := by
  refine h.deck_bench (hi.fair hd.zoned.full) ?_ ?_
  · exact ht.trans (by
      unfold fastT
      dominance only [wheel_pos x, hd.wheel_bd])
  · intro j
    change K.g.Dom (H.val ^ 6) (wheelCost x * (birth i).d (x 0))
    dominance only [wheel_pos x, hi.wheel (hi.polar hd.not_far)]

private lemma pew_seat (hi : LitHere x i) (hp : Polar x) (ht : fare m.cap T) :
    Zoom (pew γ s x i T) (seat γ x T) :=
  (h.deck_fixed (hi.fair hp.wet.full) (ceiling_fare ht)).trans
    ((hi.shift hp).through _)

private lemma pew_cap (hi : LitHere x i) (hd : Deep x) (ht : fare m.cap T)
    {f : ℋ (X 2 → CLight)} {A : ℋ ℝ}
    (e : Coal.cap γ T i (s.coal i) f ((birth i).uncom x) A) :
    Seen (pew γ s x i T) (fun q => realPair ∘ f q) A := by
  have b : Seen
      ((deck ⊤ (fun _ => Coal.charge γ (x 0)) x (birth i).center (ceiling T)).through
        (pose (s.coal i).stage))
      f A := e
  apply Seen.pair
  apply h.rig.virtual_deck hi hd.zoned.full (cost_price γ _) (ceiling_fare ht)
  exact b.zoom (Zoom.cost le_top (charge_price γ _) (fun _ => .refl))

end Fabric

private lemma drop_depth {d : ℋ ℝ} (p : Ev (0 < d)) (h : K.g.Dom d (wheel x)) :
    K.g.Dom (d ^ density) (wheel x ^ (slope + 1)) := by
  have e : 0 ≤ slope + 1 ∧ slope + 1 ≤ density := by constructor <;> price only [density_lo]
  dominance -lex only [wheel_pos x, wheel_hi x, h, p, e.1, e.2]

private lemma depth_purse {d : ℋ ℝ} (hd : Deep x) (p : Ev (0 < d)) (h : K.g.Dom d (wheel x)) :
    K.g.Dom (d ^ density * Coal.purse) (tail x) := by
  -- One power of depth pays the purse.
  refine ((drop_depth p h).mul .refl).trans ?_
  unfold Coal.purse
  dominance only [wheel_pos x, hd.wheel_bd]

private lemma depth_err {d : ℋ ℝ} (p0 : Ev (0 < d)) (h : K.g.Dom d (wheel x)) :
    K.g.Dom (d ^ density) (err x 1) := by
  have e : slope + 1 = highN - (519 : ℝ) := by unfold highN; price only
  have v := drop_depth p0 h
  simp only [e] at v
  exact v.trans (by dominance only [wheel_pos x, wheel_lo x])

private lemma LitHere.depth_le (hi : LitHere x i) (hd : Deep x) :
    K.g.Dom ((birth i).d (x 0)) (Resolver.wheel x) :=
  hi.radial.trans (hi.polar hd.not_far).rho_wheel

namespace Fabric
variable (h : Fabric m γ s Q)
include h

private lemma spark_sum (hx : Fresh x) :
    Like s.spark (∑ i ∈ lamps x, s.beam i) (chart x) := by
  refine (torch h.basket h.weight x).trans (.sum ?_)
  intro i hi
  change LitHere x i at hi
  evt [(torch_burning h.basket h.weight hi.born).late, hi.late hx] with l t
  filter_upwards [(track_time x).eventually (eventually_gt_nhds t.1)] with z hz using
    congrArg realPair (l _ z.2 hz)

lemma no_flare (hd : ¬ Deep x) : Like s.flare 0 (chart x) := by
  have hx := (fresh_or_deep x).resolve_right hd
  refine (torch_op h.basket h.weight x).trans (.sum_zero ?_)
  intro i hi
  change LitHere x i at hi
  apply Like.pair_off
  evt [(torch_burning h.basket h.weight hi.born).slot, hi.late hx] with l t
  filter_upwards [(track_time x).eventually (eventually_gt_nhds t.1)] with z hz
  by_contra n
  exact hz.not_ge (l _ z.2 n).2

private lemma pew_fire (hi : LitHere x i) (hd : Deep x) :
    Seen (pew γ s x i fastT) (light s.coal i) (tail x) :=
  (h.pew_cap hi hd (fare_fast m)
    (torch_deep h.basket h.weight hi hd).fire).mono (depth_purse hd hi.pos (hi.depth_le hd))

private lemma pew_cool (hi : LitHere x i) (hd : Deep x) :
    Seen (pew γ s x i m.cap) (light (fun j => (s.coal j).cool) i) (tail x) :=
  (h.pew_cap hi hd (fare_cap m)
    ((torch_deep h.supply.cool h.weight hi hd).cool (Ev.all rfl))).mono
      (depth_purse hd hi.pos (hi.depth_le hd))

private lemma deep_torch (hd : Deep x) {S : ℋ (BID → Coal)} (b : Coal.Basket γ m.cap S)
    (ht : K.g.Dom T fastT)
    (a : ∀ i : ℋ BID, LitHere x i → Seen (pew γ s x i T) (light S i) (tail x)) :
    Figure γ (Coal.burst S) 0 x where
  warm hx := False.elim (hd.not_far hx)
  lower hx := torch_empty b h.weight (fun _ l => l.not_below hx)
  tiny hx := torch_empty b h.weight (fun _ l => l.not_tiny hx)
  cold _ := by
    simp only [sub_zero]
    refine Seen.congr (.sum (lamps_card x) ?_) target_bench (torch b h.weight x)
    intro i hi
    exact (a i hi).zoom (h.pew_bench hi hd ht)

lemma spark_shape (hd : Deep x) : Figure γ s.spark 0 x :=
  h.deep_torch hd h.basket .refl fun _ hi => h.pew_fire hi hd

lemma spark_chill (hd : Deep x) : Chill m γ s.cool 0 x where
  toFigure := h.deep_torch hd h.supply.cool (fare_fast m).1 fun _ hi => h.pew_cool hi hd
  tipped hp _ := by
    simp only [sub_zero]
    refine Seen.congr (.sum (lamps_card x) ?_) target_seat (torch h.supply.cool h.weight x)
    intro i hi
    exact (h.pew_cool hi hd).zoom (h.pew_seat hi hp.1 (fare_cap m))

private lemma light_err (hi : LitHere x i) (hd : Deep x) :
    Seen (bench γ x) (s.lin (light s.coal i) - lightOp s.coal i) (err x (-2000)) := by
  refine Seen.congr ?_ target_bench
    ((h.rig.operator hi ((s.coal i).fire i)).sub Like.refl)
  have a := (h.pew_cap hi hd (fare_fast m) (torch_deep h.basket h.weight hi hd).error).mono
    (((depth_err hi.pos (hi.depth_le hd)).mul .refl).trans
      (show K.g.Dom _ (err x (-2000)) by dominance only))
  refine (a.zoom (h.pew_bench hi hd .refl)).of_eq ?_
  evt []
  funext q y
  exact (map_sub pairReal (((s.coal i).stage q).L ((s.coal i).fire i q) y)
    ((s.coal i).flash i q y)).symm

/-- Linearized acceleration at regular field charges only the flashes,
to high accuracy; on lit births we have exact identification with
the stage linear operator, so can use the coal estimate there. -/
lemma spark_balance (hd : Deep x) :
    Seen (bench γ x) (s.lin s.spark - s.flare) (err x (-2000)) := by
  have j (i : ℋ BID) (hi : LitHere x i) : Joint (light s.coal i) (chart x) :=
    Joint.pair ((torch_burning h.basket h.weight hi.born).fire _)
  refine Seen.congr ?_ target_bench
    ((((torch h.basket h.weight x).lin s).trans (lin_sum j s)).sub (torch_op h.basket h.weight x))
  simp only [← Finset.sum_sub_distrib]
  exact Seen.sum (lamps_card x) fun _ hi => h.light_err hi hd

end Fabric

/-! ## The ribbon deck -/

variable {j : ℋ Kit.Lens} {y z : ℋ Event}

namespace Fabric

variable (h : Fabric m γ s Q)

abbrev rotor (_h : Fabric m γ s Q) : Reel 2 :=
  Winding.reel s.shuttle m.cap γ Q

abbrev center (_h : Fabric m γ s Q) : ℋ (X 2 → Loom) :=
  Winding.central s.shuttle

include h

lemma center_chart : Ev ((h.center 0).chart = chart) :=
  Ev.all (Strokes.chart_zero s)

lemma center_back : Ev ((h.center 0).back = chartInv) :=
  Ev.all (Strokes.back_zero s)

lemma support : h.rotor.Support h.center := h.played.support

lemma ledger : h.rotor.Ledger h.center (Winding.pc γ) := h.played.ledger

lemma fresh (hx : Fresh x) :
    h.rotor.Paid (Winding.pc γ) (chart x) ∧ h.rotor.Joined h.center (chart x) := by
  apply h.played.fresh
  have e : Ev (chartInv (chart x) = x) := chart_left.mono fun h => h _
  evrw [e]
  exact hx

lemma zone :
    Ev (album.zone (h.rotor.tubes h.rotor.p) = album.zone (uTubeOn tuned)) := by
  evt [h.played.tubes] with t
  unfold Ribbon.Album.zone
  refine Set.iUnion_congr fun l => Set.iUnion_congr fun hl => ?_
  have e : album.place (h.rotor.tubes h.rotor.p) l = album.place (uTubeOn tuned) l := by
    have e : (h.rotor.tubes h.rotor.p) l = _ := t l hl
    unfold Ribbon.Album.place
    rw [e]
  unfold Ribbon.Album.foot
  rw [e]

lemma zone_iff :
    Ev (chart x ∈ album.zone (uTubeOn tuned)) ↔
      ∃ (l : ℋ Kit.Lens) (y : ℋ Event), h.rotor.On l y (chart x) := by
  evrw [← h.zone]
  exact h.rotor.cover_iff

private lemma unique (a : h.rotor.On l y x) (b : h.rotor.On j z x) : Ev (l = j) := by
  evt [h.support.sound, a.ok, b.ok, a.box, a.place, b.box, b.place] with c lo jo yb yp zb zp
  exact c.spaced.apart lo jo (z := x) ⟨y, yb, yp⟩ ⟨z, zb, zp⟩

lemma below_zone (hx : Ev (x ∈ ocean.under)) : Ev (chart x ∉ album.zone (uTubeOn tuned)) := by
  evt [hx, h.support.under, h.zone, h.center_chart] with hx u z c
  have a := u x hx
  change (h.center 0).chart x ∉ album.zone (h.rotor.tubes h.rotor.p) at a
  rwa [c, z] at a

lemma waves_zero (hx : Ev (x ∉ album.zone (uTubeOn tuned))) : Like (s.waves Q) 0 x := by
  change Like h.rotor.waves 0 x
  evt [hx, h.zone, h.support.sound] with hx z c
  rw [← z] at hx
  exact c.absent hx (fun q l =>
    (h.rotor.tubes q l).wave (album l).s (h.rotor.Q l q) 0)

lemma away (hx : Ev (chart x ∉ album.zone (uTubeOn tuned))) :
    Like (s.outer Q) s.host (chart x) :=
  (Like.refl (f := s.host) |>.add (h.waves_zero hx)).trans (.of_eq (Ev.all (add_zero _)))

end Fabric

/-! ## Overlap

Besides the slow estimates, we need a matching property. Through
the splice each ribbon beam in the lamp sum

* isn't needed (zero germ), if we're off its tape,
* approximates the tape waves (when on tape).

This is the Recomposer principle. In the second case we check
the converse too: even if we don't have that birth in our lamp
sum, the tape coverage implies the relevant birth depth **is**
in the matching window and is late; so that birth if not lit is
contributing zero.
-/

open Splice

abbrev Overlap (x : ℋ Event) := Deep x ∧ Fresh x

private lemma Overlap.depth (hx : Overlap x) : Ev (wheel x = size x) := by
  have a : Ev (size x < 1) := by dominance only [hx.1]
  have b : Ev (pay (-1.2*p) < size x) := by dominance only [hx.2, size_nonneg x]
  evt [a, b]
  rw [wheel, min_eq_left a.le, max_eq_right b.le]

/-- Depth of this ribbon is in the overlap regime.
Established from either kind of incidence: lit or on tape. -/
structure Loop (x : ℋ Event) (l : ℋ Kit.Lens) : Prop where
  band : Overlap x
  ok : Ev l.Ok
  lower : K.g.Dom (size x) (Wharf.depth l (x 0))
  upper : K.g.Dom (Wharf.depth l (x 0)) (size x)

private lemma ribbon_depth (hl : Ev l.Ok) (t : ℋ ℝ) :
    Ev ((birth (bID l)).d t = Wharf.depth l t) := by
  evt [ribbon_center hl] with e
  rw [Birth.d, e]
  rfl

private lemma lit_loop (hx : Overlap x) (hl : Ev l.Ok) (hi : LitHere x (bID l)) : Loop x l := by
  refine ⟨hx, hl, ?_, ?_⟩
  · evrw [← ribbon_depth hl (x 0)]
    exact hi.size
  · evrw [← ribbon_depth hl (x 0)]
    exact hi.radial.trans (rho_size x)

namespace Loop

variable (hl : Loop x l)
include hl

private lemma pos : Ev (0 < Wharf.depth l (x 0)) :=
  Ev.all (Real.exp_pos _)

private lemma lo : K.Lo (-0.45*p) (Wharf.depth l (x 0)) := by
  dominance only [hl.lower, hl.band.2]

private lemma bd : K.Bd (-0.39*p) (Wharf.depth l (x 0)) := by
  dominance only [hl.upper, hl.band.1]

private lemma late : Ev (After (bID l) (x 0)) := by
  have e := ribbon_depth hl.ok (x 0)
  exact (late_depth (ribbon hl.ok).1
    (by dominance only [hl.lo, e]) (by dominance only [hl.bd, e])).mono fun h => h.1

private lemma interval :
    Ev (Wharf.depth l (x 0) ∈ Set.Icc (K.val ^ (-0.50 * p)) (K.val ^ (-0.30 * p))) := by
  exact Ev.and
    (show Ev (K.val ^ (-0.50 * p) ≤ Wharf.depth l (x 0)) by
      dominance only [hl.lo, hl.pos])
    (show Ev (Wharf.depth l (x 0) ≤ _) by dominance only [hl.bd])

private lemma error :
    K.g.Dom (Wharf.depth l (x 0) ^ density * K.val ^ (-1500*theta)) (err x (-1200)) := by
  have e := depth_err hl.pos (x := x) (by evrw [hl.band.depth]; exact hl.upper)
  exact (e.mul .refl).trans (by dominance only)

private lemma cost :
    K.g.Dom (H.val ^ Epoch.big 47_000_000 / Wharf.depth l (x 0)) (wheelCost x) := by
  dominance only [hl.lower, wheel_pos x, hl.band.depth, hl.pos]

end Loop

private lemma pricePC_wheel (γ : ℋ ℝ) (x : ℋ Event) (j : Fin 2) :
    K.g.Dom (wheelCost x * Winding.pc γ (x 0) j) (pricePC γ (x 0) j) := by
  unfold Winding.pc pricePC rate
  dominance only [(fair_wheel x).2]

private lemma imprint_eq (s : ℋ Strokes) (hl : Ev l.Ok) :
    Ev (Reel.imprint l (s.coal (bID l)).stage (s.coal (bID l)).msg = s.beam (bID l)) := by
  evt [ribbon_center hl] with e
  funext q y
  simp only [Reel.imprint, Strokes.beam, Stroke.beam, e]
  rfl

namespace Fabric

variable (h : Fabric m γ s Q)
include h

private lemma tape_loop (hx : Overlap x) (a : h.rotor.On l y (chart x)) : Loop x l := by
  have k := Basis.matched.settled h.played.full.toReady.toValid h.played.rest a
  have e : Ev (chartInv (chart x) = x) := chart_left.mono fun e => e _
  evrw [e] at k
  exact ⟨hx, a.ok, (k hx.1.not_far).1, (k hx.1.not_far).2⟩

private lemma composed (hl : Loop x l) :
    h.rotor.Composed l (s.coal (bID l)).stage (s.coal (bID l)).msg (chart x) :=
  Basis.matched.match_ h.played.full h.played.rest hl.ok (h.played.reprise l hl.ok)
    (chart x) hl.interval

private lemma on_tape (hx : Overlap x) (a : h.rotor.On l y (chart x)) :
    Seen (bench γ x) (s.waves Q - s.beam (bID l)) (err x (-1200)) := by
  have hl := h.tape_loop hx a
  refine Seen.congr ?_ target_bench (.sub .refl (Like.of_eq (imprint_eq s hl.ok)).symm)
  refine (((h.composed hl).matches_ y a).cost ?_).mono hl.error
  rintro (j|j)
  · exact (hl.cost.mul ((h.fresh hx.2).1 a j)).trans (pricePC_wheel γ x j)
  · exact hl.cost

private lemma tape_unlit (hl : Loop x l)
    (hn : ¬ Ev (bID l ∈ ribbons x)) :
    Like (s.beam (bID l)) 0 (chart x) := by
  obtain ⟨hb, hr⟩ := ribbon hl.ok
  have a := hl.late
  refine h.off hb (a.mono fun h => h.season) fun g => hn (ribbon_mem.mpr ?_)
  exact ⟨lamps_mem.mpr ⟨hb, a, g⟩, hr⟩

private lemma vanished (hx : Overlap x) (hi : Ev (i ∈ ribbons x))
    (hn : ∀ (l : ℋ Kit.Lens) (y : ℋ Event), h.rotor.On l y (chart x) → ¬ Ev (bID l = i)) :
    Like (s.beam i) 0 (chart x) := by
  obtain ⟨hi, r⟩ := ribbon_mem.mp hi
  have t : Ev (∃ l : Kit.Lens, l.Ok ∧ bID l = i) := by
    evt [hi.born, r, Basis.shelf_.bij] with b r bij
    exact bij.surjOn ⟨b, r⟩
  simp only [Ev.exists_iff, Ev.and_iff] at t
  obtain ⟨l, o, e⟩ := t
  evrw [← e] at hi
  evrw [← e]
  refine (Like.of_eq (imprint_eq s o)).symm.trans ((h.composed (lit_loop hx o hi)).absent ?_)
  rintro ⟨y, a⟩
  exact hn l y a e

private lemma overlap_waves (hx : Overlap x) :
    Seen (bench γ x) (s.waves Q - ∑ i ∈ ribbons x, s.beam i) (err x (-1200)) := by
  by_cases t : Ev (chart x ∈ album.zone (uTubeOn tuned))
  · obtain ⟨l, y, a⟩ := h.zone_iff.mp t
    refine (h.on_tape hx a).congr target_bench (.sub .refl
      (.sum_eq_single ?_ (h.tape_unlit (h.tape_loop hx a))))
    intro i hi hn
    refine h.vanished hx hi ?_
    intro j z b e
    apply hn
    evt [e, h.unique a b] with e u
    rw [u, e]
  · refine (Seen.zero.sub Seen.zero).congr target_bench
      (.sub (h.waves_zero (Ev.not_iff.mpr t)) (.sum_zero fun i hi => h.vanished hx hi ?_))
    exact fun l y a => (t (h.zone_iff.mpr ⟨l, y, a⟩)).elim

private lemma spark_fractions (hf : Fresh x) :
    Like s.spark ((∑ i ∈ slowLamps x, s.beam i) + ∑ i ∈ ribbons x, s.beam i) (chart x) := by
  refine (h.spark_sum hf).trans (.of_eq ?_)
  evt []
  symm
  simpa [slowLamps, ribbons] using
    Finset.sum_filter_add_sum_filter_not (lamps x) (fun i => slowID i = true) s.beam

private lemma nook_bench (hp : Polar x) (ht : ¬ Tiny x) :
    Zoom (nook m s ⊤ (Winding.cost γ) x) (bench γ x) :=
  Zoom.trans (Zoom.cost le_top (cost_price γ _) (fun _ => .refl)) (h.box_bench hp ht)

lemma outer_lower (hb : Below x) : Like (s.outer Q) s.regular (chart x) :=
  (h.away (h.below_zone (by evt [hb]; exact interior_subset hb))).trans ((h.bond _).lower hb)

private lemma dust (hp : Polar x) (hx : Overlap x) :
    Seen (bench γ x) s.dust (err x (-1200)) := by
  refine ((h.rig.dust hp).zoom (h.nook_bench hp hx.2.not_tiny)).mono ?_
  have d : K.g.Dom (ocean.ρ x ^ nTail) (wheel x ^ (nTail - 100)) := by
    dominance only [hp.pos, hp.rho_wheel, wheel_pos x, wheel_hi x, nTail_gt]
  exact (d.trans hx.1.tail).trans (by dominance only)

/-- Difference at overlap, in the active shell case.
Below, both sides agree with regular as germs; see also `Whole`.
This is a direct consequence of the three finite sum formulas
(expansion, ribbon overlap, and spark fractions). -/
lemma overlap (hp : Polar x) (hx : Overlap x) :
    Seen (bench γ x) (s.outer Q - (s.regular + s.spark)) (err x (-1200)) := by
  change Seen _ (s.host + s.waves Q - _) _
  refine ((h.dust hp hx).add (h.overlap_waves hx)).congr target_bench ?_
  refine ((((h.bond _).expand hx.2 hp.wet).add .refl).sub
    (.add .refl (h.spark_fractions hx.2))).trans (.of_eq ?_)
  evt []
  abel

end Fabric

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
