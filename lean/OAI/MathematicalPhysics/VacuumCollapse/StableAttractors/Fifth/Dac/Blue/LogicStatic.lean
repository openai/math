module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicChecks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Static checks for the logic blocks

Following `Blueprint`, issue a `Checked` certificate for each compound
block. This file covers:

* `Fold.Valid.checked`: product of n signals with flexible timing
* `Thin.checked`: many identical bases followed by a Fold
* `Smooth.checked`: a triple of axial stages (each using a thin signal),
  conjugation, relay restoration
* `Smooth.guard`: on plugging feedback into such a smoother, a guard
  via transversality of the three stages
* Fork and join stars
* `UnitPlan.build`: the assembled unit, with root feedback

This sets useful depths and ensures sufficient times for all restorations.
The synchronization is part of the blueprint; it will be used during the
semantic checks.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped Price
open Ep (K)

section
variable [Epoch]

lemma four_hot [Ladder] : 4 * U ∈ hot := by unfold hot; price only

lemma half_chi [Ladder] : Ep.χ / 2 ∈ Set.Icc 0 Ep.χ := by price only

lemma suitable_chirp : Suitable chirp :=
  .inr ⟨0, Scale.Bd.zero, Ev.all rfl⟩

lemma valid_drive [Ladder] (a : ℂ) : Feed.Valid (.pump U a) :=
  .pump (.all u_hot) (.const _)

lemma valid_high [Ladder] {x : ℝ} (h : x ∈ Set.Icc 0 Ep.χ) (a : ℂ) :
    Feed.Valid (.pump (high x) a) :=
  .pump (clock.mono fun c => c.high_hot h) (.const _)

lemma high_prices [Cur] (x : ℝ) : U + U + high x = 4*U + fee x := by
  unfold high
  ring

lemma n_pos : 0 < N := pow_pos (Epoch.num_pos _) _

lemma no_extra [Ladder] : 0 ∈ Set.Icc (0 : ℝ) (4 * Ep.ε) := by price only

/-! ## Multiplication blocks -/

lemma Clock.flexible_of_interval [Ladder] [Cur] (c : Clock)
    {n : ℕ} (hn : 0 < n) {t : ℤ} (ht : t ∈ Set.Icc (n * D) (N * D)) : t ∈ flexible :=
  ⟨le_trans (sub_le_self _ (mul_nonneg (by decide) c.positive.le))
    (le_trans (le_mul_of_one_le_left c.D_pos.le (by omega)) ht.1), ht.2⟩

namespace Fold

def inputs (f : Fold) (n : ℕ) : Multiset Socket :=
  ∑ i ∈ Finset.range n, {(f.src i).socket}

structure Valid (f : ℋ Fold) (n : ℕ) : Prop where
  pos : 0 < n
  src : ∀ i < n, End.Valid (f.src i)
  dst : End.Valid f.dst
  ticks : Ev (f.ticks ∈ Set.Icc (n * D) (N * D))

@[price_unfold] def depth : ℕ := N * (3 * Relay.depth)

lemma check_combine [Ladder] (f : ℋ Fold) :
    Checked (R (L f.region)) ({f.left} + {f.right}) {f.highOut} Relay.depth f.combine.plan :=
  single_checked straight_ok rfl (.all (add_zero _))
    ⟨.signal (.all (signal_slot u_hot)), .signal (.all (signal_slot u_hot)), valid_high half_chi _,
      .all (signal_slot four_hot), suitable_chirp, .all half_chi.2, .all (high_prices _)⟩

lemma fresh (f : Fold) : FreshWires (L f.region) ({f.left} + {f.right}) := by
  have h := fresh_sum (r := L f.region) (Finset.univ : Finset Bool) U
  rw [Fintype.sum_bool, add_comm] at h
  exact h

namespace Valid

variable [Ladder] {f : ℋ Fold} {n : ℕ}

lemma le (h : Valid f n) : n ≤ N := by
  refine Ev.const_iff.mp ?_
  evt [clock, h.ticks] with c ht
  exact_mod_cast (le_of_mul_le_mul_right (ht.1.trans ht.2) c.D_pos)

lemma direct (h : Valid f 1) : Route.Valid f.direct where
  src := h.src 0 h.pos
  dst := h.dst
  ticks := by
    evt [clock, h.ticks] with c ht
    exact c.flexible_of_interval (by decide : 0 < 1) ht
  extra := Ev.all no_extra

lemma sub (h : Valid f (n+1)) (hn : 0 < n) : Valid (f.sub n) n where
  pos := hn
  src i hi := h.src i (by omega)
  dst := ⟨Ev.all (signal_slot u_hot), framed_const (frame_model 0)⟩
  ticks := by
    have := h.le
    evt [clock] with c
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right (by omega) c.D_pos.le⟩

lemma last (h : Valid f (n+1)) (hn : 0 < n) : Route.Valid (f.last n) where
  src := h.src n (by omega)
  dst := ⟨Ev.all (signal_slot u_hot), framed_const (frame_model 1)⟩
  ticks := by
    evt [clock, (h.sub hn).ticks] with c ht
    exact c.flexible_of_interval hn ht
  extra := Ev.all no_extra

lemma restore (h : Valid f (n+1)) : Route.Valid (f.restore n) where
  src := ⟨Ev.all (signal_slot four_hot), framed_const frame_unit⟩
  dst := h.dst
  ticks := by
    evt [clock, h.ticks] with c ht
    obtain ⟨h1, h2⟩ := ht
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1
    have hd := c.positive
    have hm := mul_nonneg (Int.natCast_nonneg n) c.D_pos.le
    change f.ticks - (n*D + δ) ∈ Set.Icc (D - 4*δ) (N*D)
    constructor <;> omega
  extra := Ev.all no_extra

private lemma check (h : Valid f n) :
    Checked f.region (f.inputs n) {f.dst.socket} (n * (3 * Relay.depth)) (f.plan n) := by
  have hn := h.pos
  induction n, hn using Nat.le_induction generalizing f with
  | base =>
    simp only [plan, ite_true]
    refine (h.direct.checked.mono (by omega)).input ?_
    evt []; simp [inputs, Fold.direct]
  | succ n hn ih =>
    simp only [plan, ite_eq_right (Nat.ne_of_gt hn)]
    have pa := Checked.pair (r := L (L f.region)) (ih (h.sub hn)) (h.last hn).checked
    have pb := Checked.seq pa (check_combine f) (Ev.all f.fresh)
    have pd := Checked.seq pb h.restore.checked (Ev.all (fresh_slot () _))
    refine (pd.mono (by rw [Nat.succ_mul n]; omega)).input ?_
    evt []; simp [inputs, Fold.last, Fold.sub, Finset.sum_range_succ]

lemma checked (h : Valid f n) :
    Checked f.region (f.inputs n) {f.dst.socket} depth (f.plan n) :=
  h.check.mono (Nat.mul_le_mul_right _ h.le)

end Valid
end Fold

/-! ## Thin signals -/

lemma thinPhase_bd {d b : ℋ ℝ} {x : ℝ}
    (hd : Ev (d ≤ x)) (hb : Fixed b) :
    K.Bd x (thinPhase d b) := by
  have hK : K.Bd x (K.val ^ d) :=
    Scale.Bd.of_le (by
      evt [hd]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
      exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le hd)
  have h : K.Bd x (beat d b) := by
    simpa only [beat, div_eq_mul_inv, zero_add, add_zero] using!
      ((((K.const_bd (2 * Real.pi * Real.sqrt 2)).mul hb.bd).mul hK).mul
        (K.const_bd (Real.sqrt (N : ℝ))⁻¹))
  refine h.mono_left ?_
  evt []
  rw [Quad4.norm_eq]
  simp only [thinPhase, abs_zero, norm_zero]
  refine max_le (norm_nonneg _) (max_le (norm_nonneg _) ?_)
  simp only [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i j
  split
  · fin_cases i <;> simp
  · simp

namespace Thin

@[price_unfold] def depth := Relay.depth + Fold.depth

lemma checked [Ladder] (t : ℋ Thin)
    (hd : Ev (t.d ≤ Ep.m)) (hb : Fixed t.b) (ho : Ev (Signal t.dst)) :
    Checked t.region 0 {t.dst} depth t.plan := by
  have hz : 0 ∈ Set.Icc 0 Ep.χ := by price only
  have bases (i : ℕ) :
      Checked ((L t.region).child i) 0 {t.port i} Relay.depth (t.base i).plan :=
    single_checked straight_ok rfl (by evt []; simp [Feed.inputs])
      ⟨valid_drive _, valid_drive _, valid_high hz _, .all (signal_slot four_hot),
        .inl (thinPhase_bd hd hb), .all hz.2, .all (high_prices _)⟩
  have fold : Fold.Valid t.fold N :=
    ⟨n_pos, fun _ _ => ⟨.all (signal_slot four_hot), framed_const frame_unit⟩,
      ⟨ho, framed_const frame_unit⟩, .all ⟨le_rfl, le_rfl⟩⟩
  have ha := Checked.par (r := L t.region) (Finset.range N)
    (fun i => (t.base i).plan) (fun _ => 0) (fun i => {t.port i})
    ⟨0, Finset.mem_range.mpr n_pos⟩
    (fun i _ => bases i)
  refine (ha.seq fold.checked (Ev.all (fresh_sum ..))).input ?_
  evt []; simp

end Thin

/-! ## Smoothing -/

namespace Stage

@[price_unfold] def depth := Thin.depth + Relay.depth

lemma checked [Ladder] (t : ℋ Stage) (hd : Ev (t.d ∈ Set.Icc 0 Ep.m))
    (src : Ev (Signal t.src)) (dst : Ev (Signal t.dst))
    (hp : Ev (t.dst.price = t.src.price + 2*U)) :
    Checked t.region {t.src} {t.dst} depth t.plan := by
  have idx := (Fixed.finite t.index).map Fin.val
  have side : Ev (Signal t.side) := .all (signal_slot u_hot)
  have range : Ev (t.d ∈ Set.Icc 0 Ep.χ) :=
    hd.mono fun h => ⟨h.1, h.2.trans (by price only)⟩
  have a := Thin.checked t.thin (hd.mono fun h => h.2) (idx.map Axle.b) side
  have b : Checked (R t.region) ({t.side} + {t.src}) {t.dst} Relay.depth t.filter.plan := by
    refine single_checked Axle.tx_ok rfl (by evt []; simp [Feed.inputs])
      ⟨.signal side, .pump ?_ (idx.map Axle.amp), .signal src, dst,
        .inl Scale.Bd.zero, range.mono (fun h => h.2), ?_⟩
    · evt [clock, range] with c h
      exact c.fee_hot h
    · evt [hp]
      change U + (U + fee t.d) + t.src.price = _
      rw [hp]
      ring
  exact (a.feed b (.all (fresh_slot () _))).input (.all (zero_add _))

end Stage

namespace Smooth

@[price_unfold] def depth :=
  Stage.depth + Stage.depth + Stage.depth + Relay.depth + Relay.depth

lemma checked [Ladder] (s : ℋ Smooth) (hd : Ev (s.d ∈ Set.Icc 0 Ep.m))
    (src : Ev (Signal s.src)) (hp : Ev (s.src.price = 4*U))
    (dst : End.Valid s.dst) (extra : Ev (s.extra ∈ Set.Icc 0 (4*Ep.ε))) :
    Checked s.region {s.src} {s.dst.socket} depth s.plan := by
  have one : Ev (Signal s.one) := .all (signal_slot (by unfold hot; price only))
  have two : Ev (Signal s.two) := .all (signal_slot (by unfold hot; price only))
  have three : Ev (Signal s.three) := .all (signal_slot (by unfold hot; price only))
  have four : Ev (Signal s.four) := .all (signal_slot (by unfold hot; price only))
  have a := Stage.checked s.first hd src one (by
    evt [hp]
    change 6*U = s.src.price + _
    rw [hp]; ring)
  have b := Stage.checked s.second hd one two (.all (by intro; change 8*U = 6*U + _; ring))
  have c := Stage.checked s.third hd two three (.all (by intro; change 10*U = 8*U + _; ring))
  have f : Checked (R (L s.region)) {s.three} {s.four} Relay.depth s.flip.plan := by
    refine single_checked straight_ok rfl (by evt []; simp [Feed.inputs])
      ⟨valid_drive _, .pump (clock.mono fun c => c.fee_hot half_chi) (.const _), .signal three,
        four, suitable_chirp, .all half_chi.2, ?_⟩
    evt []
    change U + (U + _) + 10*U = 12*U + _
    ring
  have r : Route.Valid s.restore := by
    refine ⟨⟨four, framed_const frame_flip⟩, dst, ?_, extra⟩
    evt [clock] with c
    have hd := c.positive
    have hn : D ≤ N*D := le_mul_of_one_le_left c.D_pos.le (by have := n_pos; omega)
    change D - 4*δ ∈ flexible
    exact ⟨le_rfl, by omega⟩
  have ab := a.seq (r := L (L (L s.region))) b (.all (fresh_slot () _ true))
  have abc := ab.seq c (.all (fresh_slot () _ true))
  have beforeRestore := abc.seq f (.all (fresh_slot () _))
  exact beforeRestore.seq r.checked (.all (fresh_slot () _))

end Smooth

/-! ## Guard

Follow the smoother's negative inputs through three successive
filter rows. These are the only rows on this path (singleton gates).
Their transmissions and geometry give `Axle.triple`, and the first two
intermediate signal sockets are marked thick. -/

private structure Pass (s : ℋ Socket) (t : ℋ Turn) : Prop where
  gap : TurnGap t
  dst : Ev (t.dst = s)
  step : Ev (t.step = Axle.branch ∧ t.gate.tx t.b = Axle.tx)

omit [Epoch] in
private lemma Pass.triple {p q r : ℋ Turn} {i j k : ℋ Socket}
    (hp : Pass i p) (hq : Pass j q) (hr : Pass k r)
    (ht : Ev (i.thick ∧ j.thick ∧ k.thick = false)) :
    TripleGood p q r := by
  refine ⟨?_, hp.gap, hq.gap, hr.gap, ?_⟩
  · evt [hp.dst, hq.dst, hr.dst, ht] with a b c ht
    rwa [a, b, c]
  · refine (Ep.K.const_mag Axle.triple_det).lo.congr ?_
    evt [hp.step, hq.step, hr.step] with a b c
    rw [Turn.triple, a.1, b.1, c.1, a.2, b.2]
    rfl

private lemma gate_mem_after [Cur] (p : Plan) (j : Job) :
    j.gate ∈ (p + j.plan).layout := by
  rw [Plan.layout_add, Job.layout_plan]
  exact Multiset.mem_add.mpr (.inr j.gate_mem)

private lemma Stage.ahead (s : ℋ Stage) {p : ℋ Socket} {l : ℋ Layout}
    {P : (ℋ Turn) → Prop} (h : Ev (p = s.src)) (hl : Ev (s.plan.layout ⊆ l))
    (cont : ∀ t : ℋ Turn, Pass s.dst t → P t) : Ahead l p P := by
  have ha : Relay.leaf 2 ∈ Relay.shape.ins := by decide
  refine ⟨s.filter.gate, Relay.leaf 2, ?_, ?_⟩
  · evt [h, hl]
    exact ⟨hl (gate_mem_after s.thin.plan s.filter), ha, h.symm⟩
  · intro b hb
    have hb' : Ev (b ∈ Relay.shape.outs) := by
      evt [hb]
      rw [Job.links] at hb
      exact hb
    refine cont _ ⟨singleton_pair _ _ (Ev.all ha) hb', Ev.all rfl, ?_⟩
    evt [hb']
    rw [Relay.shape_outs, Finset.mem_singleton] at hb'
    rw [hb']
    exact ⟨rfl, rfl⟩

lemma Smooth.guard (s : ℋ Smooth) {p : ℋ Socket} (h : Ev (p = s.src)) :
    Guard s.plan.layout p := by
  refine .after (Stage.ahead s.first h ?_ fun x hx =>
    Stage.ahead s.second hx.dst ?_ fun y hy =>
      Stage.ahead s.third hy.dst ?_ fun z hz =>
        hx.triple hy hz (Ev.all ⟨rfl, rfl, rfl⟩))
  all_goals
    evt []
    intro g hg
    simp only [plan, Plan.layout_add, Multiset.mem_add]
    simp [hg]

end

lemma modulate_suitable [Epoch] (P : Collision 3)
    {v : ℋ (X 3)} (hv : K.Bd Ep.m v) : Suitable (modulate P v) :=
  .inr ⟨_, (K.const_bd _).mv₀ hv, Ev.all rfl⟩

private lemma copies_clear (s : Far.StarGate 3) (hs : s.share ≠ none) :
    Far.Clear K s.recipe s.ins s.outs (s.copies Relay.model [] 1) :=
  Far.StarGate.clear_copies Relay.generic_model [] (Ev.all one_pos)
    (K.const_mag one_ne_zero).lo (K.const_bd _) (Ev.all hs)

/-! ## Fork -/

namespace Fork

lemma read_mem : [] ∈ keys := Finset.mem_insert_self ..

lemma clone_mem (i : Tooth) {j : ℕ} (hj : j < grating.power i) :
    clone i j ∈ keys :=
  Finset.mem_insert_of_mem <| Finset.mem_image.mpr
    ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, rfl⟩

lemma clone_ne (i : Tooth) (j : ℕ) : clone i j ≠ [] := by simp [clone]

lemma sum_keys {M : Type*} [AddCommMonoid M] (f : Addr → M) :
    ∑ k ∈ keys, f k =
      (∑ i, ∑ j ∈ Finset.range (grating.power i), f (clone i j)) + f [] := by
  rw [add_comm, keys, Finset.sum_insert, Finset.sum_image, Finset.sum_sigma]
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only [clone, List.cons.injEq, Fin.val_inj] at h
    obtain ⟨rfl, rfl, _⟩ := h
    rfl
  · simp [clone]

lemma clear : Far.Clear K shape.recipe shape.ins shape.outs label :=
  copies_clear shape (by intro h; cases h)

lemma ok {k} (hk : k ∈ keys) : (P k).Ok :=
  Ev.const_iff.mp clear.collisions_ok k hk

lemma frame_hub : Frame hub := frame_spot (ok read_mem) _

lemma frame_frame {k} (hk : k ∈ keys) : Frame (frame k) :=
  (frame_spot (ok hk) _).inv.mm frame_hub

lemma frame_read : frame [] = unit :=
  Mat.inv_mm_self frame_hub.det

lemma tracks {k} (hk : k ∈ keys) :
    (spotFrame (P k) 0).mm (frame k) = hub := by
  rw [frame, ← Mat.mm_assoc, Mat.mm_inv (frame_spot (ok hk) 0).det, Mat.one_mm]

variable [Epoch]

section
variable [Cur] (r : Addr) (x : Socket) (o : Addr → Socket)

lemma inputs : (job r x o).inputs = {x} := by
  change ∑ a ∈ shape.ins, (feed x a).inputs = _
  rw [Finset.sum_eq_single_of_mem [] (shape.leaf_mem read_mem 0)]
  · rfl
  · intro a _ ha
    rw [feed, ite_eq_right ha]
    split <;> rfl

lemma outputs : (job r x o).outputs = ∑ k ∈ keys, {o k} := by
  have hp : (job r x o).shape.outs = keys.image shape.out := rfl
  rw [Job.outputs, hp, Finset.sum_image (shape.out_inj (by intro h; cases h)).injOn]
  rfl

end

lemma tone_read [Cur] : tone [] = ![τ, 0, 0] := rfl
lemma tone_ne [Cur] {k : Addr} (h : k ≠ []) : tone k = 0 := ite_eq_right h

lemma tone_bd [Ladder] (k : Addr) : K.Bd Ep.m (tone k) := by
  refine (τ_mag.bd.mono (by price only)).mono_left ?_
  evt []
  unfold tone
  split
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; fin_cases i <;> simp
  simp

end Fork

/-! ## Join -/

lemma tooth_exists : (Finset.univ : Finset Tooth).Nonempty :=
  ⟨⟨0, grating.n_pos⟩, Finset.mem_univ _⟩

namespace Join

lemma tooth_key (i : Tooth) : tooth (key i) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma key_injective : Function.Injective key :=
  Function.LeftInverse.injective tooth_key

lemma keys : shape.keys = Finset.univ.image key := rfl

lemma key_mem (i : Tooth) : key i ∈ shape.keys :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma clear : Far.Clear K shape.recipe shape.ins shape.outs label :=
  copies_clear shape (by intro h; cases h)

lemma ok {k} (hk : k ∈ shape.keys) : (P k).Ok :=
  Ev.const_iff.mp clear.collisions_ok k hk

lemma frame_frame (i : Tooth) : Frame (frame i) :=
  frame_spot (ok (key_mem i)) _

lemma out (k : Addr) : shape.out k = [] := rfl

lemma outs : shape.outs = {[]} :=
  Finset.image_const (tooth_exists.image key) []

variable [Epoch]

section
variable [Cur] (r : Addr) (x : Tooth → Socket) (o : Socket)

lemma inputs : (job r x o).inputs = ∑ i, {x i} := by
  let f (i : Tooth) := shape.leaf (key i) 0
  have hf : Function.Injective f := fun _ _ e => key_injective (List.cons.inj e).2
  rw [Job.inputs]
  symm
  refine Finset.sum_of_injOn f hf.injOn (fun i _ => shape.leaf_mem (key_mem i) 0) ?_ ?_
  · intro a ha h
    obtain ⟨k, hk, j, rfl⟩ := shape.mem_ins.mp ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    fin_cases j
    · exact False.elim (h ⟨i, hi, rfl⟩)
    · rfl
    · rfl
  · intro i _
    change _ = {x (tooth (key i))}
    rw [tooth_key]

lemma outputs : (job r x o).outputs = {o} := by
  have hp : (job r x o).shape.outs = {[]} := outs
  rw [Job.outputs, hp, Finset.sum_singleton]
  rfl

end

lemma tone_bd (i : Tooth) : K.Bd Ep.m (tone i) := by
  simpa only [neg_neg, add_zero] using! σ_mag.inv.bd.smul (K.const_bd (grating.freq i))

end Join

/-! ## The DAC unit -/

/-- Enough room in the nominal latency for all grating powers.
This is the one extra epoch condition needed here beyond the ladder. -/
class FitsGrating [Epoch] : Prop where
  power (i : Tooth) : grating.power i < N

theorem fitsGrating : Usually FitsGrating :=
  (Early.const 17000000 (Finset.univ.sup grating.power)).lt_num.mono fun h =>
    ⟨fun i => ((Finset.le_sup (f := grating.power) (Finset.mem_univ i)).trans_lt h).trans_le
      (Nat.le_self_pow (by decide) _)⟩

namespace UnitPlan

variable [Epoch]

lemma signal_cut [Ladder] (r : Addr) : Signal (cut r) := ⟨rfl, rfl, four_hot⟩

lemma signal_output [Ladder] (i : Addr) : Signal (output i) :=
  ⟨rfl, rfl, by simp only [output, hot]; price only⟩

variable [Ladder] (u : ℋ UnitPlan)

lemma fork_checked :
    Checked (R (L u.top)) {u.center} (∑ k ∈ Fork.keys, {u.copy k}) Relay.depth u.fork.plan :=
  (Job.checked u.fork Fork.clear straight_ok rfl (.all ⟨rfl, rfl, rfl⟩) (fun k _ =>
    ⟨.signal (.all (signal_slot u_hot)), valid_drive (Fork.amp k), valid_high half_chi 1,
      .all (signal_slot four_hot), modulate_suitable (Fork.P k) (Fork.tone_bd k),
      .all half_chi.2, .all (high_prices _)⟩)).ports
    (.all (Fork.inputs ..)) (.all (Fork.outputs ..))

lemma join_checked :
    Checked (R u.loopArea) (∑ i, {u.product i}) {cut u.region} Relay.depth u.join.plan :=
  (Job.checked u.join Join.clear straight_ok rfl (.all ⟨rfl, rfl, rfl⟩) (fun k _ =>
    ⟨.signal (.all (signal_slot u_hot)), valid_drive (Join.amp k), valid_high half_chi 1,
      .all (signal_cut _), modulate_suitable (Join.P k) (Join.tone_bd (Join.tooth k)),
      .all half_chi.2, .all (high_prices _)⟩)).ports
    (.all (Join.inputs ..)) (.all (Join.outputs ..))

variable [FitsGrating]

lemma fold_valid (i : Tooth) : Fold.Valid (u.fold i) (grating.power i) where
  pos := lt_of_lt_of_le (by decide) (grating.power_ge i)
  src j hj := ⟨Ev.all (signal_slot four_hot),
    framed_const (Fork.frame_frame (Fork.clone_mem i hj))⟩
  dst := ⟨Ev.all (signal_slot u_hot), framed_const (Join.frame_frame i)⟩
  ticks := by
    evt [clock] with c
    have h : (grating.power i : ℤ) + 1 ≤ N := by exact_mod_cast FitsGrating.power i
    have h' := mul_le_mul_of_nonneg_right h c.D_pos.le
    rw [add_mul, one_mul] at h'
    have := c.large
    have := c.positive
    change N*D - 2*δ ∈ Set.Icc (grating.power i * D) (N * D)
    constructor <;> omega

lemma loop_check :
    Checked u.loopArea (∑ i, (u.fold i).inputs (grating.power i)) {cut u.region}
      (Fold.depth + Relay.depth) u.loop :=
  (Checked.par (r := L u.loopArea) Finset.univ
    (fun i => (u.fold i).plan (grating.power i))
    (fun i => (u.fold i).inputs (grating.power i))
    (fun i => {u.product i}) tooth_exists
    (fun i _ => (fold_valid u i).checked)).seq
    (join_checked u) (.all (fresh_sum ..))

lemma checked :
    Checked u.top {cut u.region} ({cut u.region} + {output u.port}) depth u.plan := by
  have pre := Smooth.checked u.pre
    (.all (show Ep.m ∈ Set.Icc 0 Ep.m from by price only))
    (.all (signal_cut _)) (.all rfl)
    ⟨.all (signal_slot u_hot), framed_const Fork.frame_hub⟩ (.all no_extra)
  have post := Smooth.checked u.post
    (.all (show M ∈ Set.Icc 0 Ep.m from by price only))
    (.all (signal_slot four_hot)) (.all rfl)
    ⟨.all (signal_output _), framed_const frame_unit⟩ (.all ⟨no_extra.2, le_rfl⟩)
  have front := pre.seq (r := L u.top) (fork_checked u) (.all (fresh_slot () _))
  have back := Checked.pair (r := R u.top) (loop_check u) post
  refine (front.seq (back.input ?_) (.all (fresh_sum ..))).mono (by price only)
  evt []
  exact (Fork.sum_keys (fun k => {u.copy k})).symm

/-- Plugging the loop. Its opening three axial filters (the pre-smoother)
supply the required guard for this feedback. -/
lemma build :
    Build .dac u.region 0 {output u.port} depth u.plan.layout := by
  refine Build.plug (w := {cut u.region})
    ((checked u).build.ports_congr (Ev.all (add_zero _).symm) (Ev.all rfl)) ?_ ?_
  · evt []
    refine ⟨Multiset.nodup_singleton _, fun s hs => ?_⟩
    rw [Multiset.mem_singleton.mp hs]
    exact ⟨Addr.slot_mem _ _, rfl, .inr rfl⟩
  · intro s hs
    refine (Smooth.guard u.pre (hs.mono Multiset.mem_singleton.mp)).mono ?_
    evt []
    intro g hg
    simp [plan, Plan.layout_add, hg]

lemma only_cut : Ev (
    cut u.region ∈ u.plan.layout.gives ∧
    ∀ s ∈ u.plan.layout.gives, s.cut → s.zone ≠ .bank → s = cut u.region) := by
  have h := checked u
  have gates : Ev (∀ g ∈ u.plan.layout, g.Discipline) :=
    Ev.forall_iff.mpr fun g => Ev.imp_iff.mpr fun hg => (h.build.gate g hg).discipline
  evt [gates, h.build.wiring, h.cuts] with gates w hc
  refine ⟨w.output (by simp), ?_⟩
  intro s hs hcut hz
  obtain ⟨g, hg, hs⟩ := Layout.mem_gives.mp hs
  have e : s.zone = g.zone := by
    obtain ⟨i, hi, rfl⟩ := Gate.mem_give.mp hs
    exact ((gates g hg).output i hi).zone
  have hm := hc g hg (e ▸ hz) s hs hcut
  simp only [Multiset.singleton_add, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with h | rfl
  · exact h
  cases hcut

end UnitPlan

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
