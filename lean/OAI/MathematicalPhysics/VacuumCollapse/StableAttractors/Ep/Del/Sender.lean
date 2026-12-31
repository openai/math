module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenSpread
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSpace
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.StitchProof
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Express.FifthLineCorrection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# P sender: wave assembly

Song and continuation summation, using a common aim within a pitch class;
stitching and tiling. Gives the sender's displacement wave with the rough
guarantees for feedback (payload, vanishing, sync and plot), solving
with given single-packet mail. See `shipment`.

Companion to the sharp mail comparison (`Fifth.Line.Stem`).
The two combine in `Fifth.Delivery.Theorem`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del

set_option autoImplicit false

noncomputable section
open scoped Accelerate FastAdditive

open scoped EvRW Price
open Fifth ER Packet

variable [Epoch]

/-! ## Superposition for continuations

We can combine a subpower number of songs in a common aim (`song_sum`),
with corresponding sums of continuations and mail (`Long.combine`).
Crucially, matching the data at print (`val`, `vel`) only uses linearity
of playing the song on symbols; no additivity of the short wave needed.
-/

section Combine
variable {ι : Type} {S : ℋ (Finset ι)} {a : ℋ Aim} {c : Tint}

abbrev Few (S : ℋ (Finset ι)) := K.Bd 0 (S.card : ℋ ℝ)

theorem song_sum (hc : Few S) {p : ℋ (ι → Song)}
    (hp : ∀ j : ℋ ι, Ev (j ∈ S) → Song.Valid (p j) a c) :
    Song.Valid (∑ j ∈ S, p j) a c := by
  have mem {n : ℋ Note} (h : Ev (n ∈ ∑ j ∈ S, p j)) :
      ∃ j : ℋ ι, Ev (j ∈ S) ∧ Ev (n ∈ p j) :=
    Ev.exists_and.mp (h.mono Multiset.mem_sum.mp)
  constructor
  · simp only [Multiset.card_sum, Nat.cast_sum]
    exact (Scale.Bd.hsum hc (fun j hj => (hp j hj).card)).mono (zero_add _).le
  · intro n hn
    obtain ⟨j, hj, hn⟩ := mem hn
    exact (hp j hj).band n hn
  · intro n hn
    obtain ⟨j, hj, hn⟩ := mem hn
    exact (hp j hj).bound n hn

omit [Epoch] in
theorem play_sum (S : Finset ι) (p : ι → Song) (b : PS.Z3 → Matrix IdS (Fin 2) ℂ)
    (x : X 3) :
    Aim.re2 ((∑ j ∈ S, p j).play b x) = ∑ j ∈ S, Aim.re2 ((p j).play b x) := by
  let f : Song →+ (IdS → ℝ) := {
    toFun s := Aim.re2 (s.play b x)
    map_zero' := by funext; simp [Song.play, Aim.re2]
    map_add' _ _ := by funext; simp [Song.play, Aim.re2, mul_add]
  }
  exact map_sum f p S

omit [Epoch] in
theorem pull_sum (φ : VecF) (S : Finset ι) (u : ι → TenF) :
    pullTen φ (∑ j ∈ S, u j) = ∑ j ∈ S, pullTen φ (u j) :=
  map_sum (⟨⟨pullTen φ, pullTen_zero φ⟩, pullTen_add φ⟩ : TenF →+ TenF) u S

theorem light_sum (hc : Few S) {u : ℋ (ι → TenF)} {r : ℝ} {d : View K (X 4)}
    (h : ∀ j : ℋ ι, Ev (j ∈ S) → Light d r (u j)) :
    Light d r (∑ j ∈ S, u j) := by
  simp only [Finset.sum_fn (α := X 4)]
  exact ⟨(View.Band.hsum hc fun j hj => (h j hj).band).grow (add_zero _).le,
    (View.Band.hsum hc fun j hj => (h j hj).sup).grow (add_zero _).le⟩

omit [Epoch] in
theorem negl_sum (hc : Few S) {u : ℋ (ι → TenF)} {x : ℋ (X 4)}
    (h : ∀ j : ℋ ι, Ev (j ∈ S) → K.Negl (u j x)) :
    K.Negl ((∑ j ∈ S, u j) x) := by
  simp only [Finset.sum_apply]
  exact Scale.Negl.hsum hc.modt h

theorem slow_pull [Port] {u : ℋ TenF} {r : ℝ} {i : ℋ ℤ}
    (h : Light (after c i) r u)
    {x : ℋ (X 3)} (hx : K.Bd (-0.8*l) x) :
    Ev (DifferentiableAt ℝ (pullTen (fromPrint c.sender i) u) (X.cons 0 x)) := by
  have : Ladder := inferInstance
  have h' := View.Band.bare_sym (d := after c i) h.band (by price only) _
    (print_world (Scale.Bd.cons .zero hx) (Ev.all rfl))
  exact (sym_pull (wanders_from _ _ _) (h'.kcost (by price only))).uc.diff le_top

theorem Long.combine [Port] (hc : Few S)
    {p : ℋ (ι → Song)} {v : ℋ Low} (hv : Low.Good v)
    {i : ℋ ℤ} {u mail : ℋ (ι → TenF)} {r : ℝ}
    (h : ∀ j : ℋ ι, Ev (j ∈ S) → Long r a c (p j) v i (u j) (mail j)) :
    Long r a c (∑ j ∈ S, p j) v i (∑ j ∈ S, u j) (∑ j ∈ S, mail j) where
  light := light_sum hc fun j hj => (h j hj).light
  by_epoch := fun x hx hf => negl_sum hc fun j hj => (h j hj).by_epoch x hx hf
  near x hx ht hn := by
    by_contra hf
    exact hn (negl_sum hc fun j hj => of_not_not fun hn => hf ((h j hj).near x hx ht hn))
  val x hx := by
    simp only [pull_sum, Finset.sum_apply, play_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Scale.Negl.hsum hc.modt fun j hj => (h j hj).val x hx
  vel x hx := by
    have hd : Ev (∀ j ∈ S, DifferentiableAt ℝ (pullTen (fromPrint c.sender i) (u j))
        (X.cons 0 x)) :=
      Ev.forall_imp.mpr fun j hj => slow_pull (h j hj).light hx
    have he : Ev (pd 0 (pullTen (fromPrint c.sender i) (∑ j ∈ S, u j)) (X.cons 0 x) =
        ∑ j ∈ S, pd 0 (pullTen (fromPrint c.sender i) (u j)) (X.cons 0 x)) := by
      evt [hd]
      rw [pull_sum, Finset.sum_fn, pd_sum _ hd]
    evrw [he]
    simp only [play_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Scale.Negl.hsum hc.modt fun j hj => (h j hj).vel x hx
  mail_past x hx ht := negl_sum hc fun j hj => (h j hj).mail_past x hx ht
  eqn x hx := by
    have he := lin_hsum hv hx.1 (s := S) (f := u)
      (Ev.forall_imp.mpr fun j hj => (h j hj).light.band.uc x hx 2 le_top)
    unfold lin at he
    evrw [he]
    simp only [Finset.sum_apply, ← Finset.sum_add_distrib]
    exact Scale.Negl.hsum hc.modt fun j hj => (h j hj).eqn x hx

variable {d : View K (X 4)}

theorem agrees_sum {τ : RefTime} (hc : Few S) {u v : ℋ (ι → TenF)}
    (h : ∀ j : ℋ ι, Ev (j ∈ S) → τ.Agrees d (u j) (v j)) :
    τ.Agrees d (∑ j ∈ S, u j) (∑ j ∈ S, v j) := by
  intro x hx ht
  simp only [Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Scale.Negl.hsum hc.modt fun j hj => h j hj x hx ht

omit [Epoch] in
theorem plot_sum (hc : Few S) {u : ℋ (ι → ℝ → TenF)}
    (h : ∀ j : ℋ ι, Ev (j ∈ S) → d.Plot .arc (u j)) :
    d.Plot .arc (fun t => ∑ j ∈ S, u j t) := by
  intro x hx
  simp only [Finset.sum_apply]
  exact Scale.Plot.hsum hc fun j hj => h j hj x hx

end Combine

namespace Assembly
open Express Line

/-! ## Sender design

* Static album. One sheet per ply and pitch band. Each origin in the
  band contributes a song (`lyre`).
* Continuations (`thread`) and mail (`dues`). Summed per sheet,
  at the *launch* epoch. Recall the packet construction uses births,
  indexed by *early* launch epoch and origin. Thus `idAt` converts.
* Wave `current`. Stitch to print solution, add across sheets, tile.
* Low prescription and command matrix.
-/

abbrev Entry := Ply × Reel

namespace Entry

variable (e : Entry)

abbrev tint : Tint := e.1.tint

variable [Cur]

abbrev target : Aim := aim e.2 e.1

def keys : Finset ℕ := origins.filter (reel · = e.2)

end Entry

section
variable [Cur]

/-- Recover birth from launch epoch and origin. -/
def idAt (m : Ply) : ℤ × ℕ ≃ BID where
  toFun k := (m.pre k.1, k.2)
  invFun i := (m.emit i.1, i.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem emit_idAt (m : Ply) (j : ℤ) (n : ℕ) : m.emit (idAt m (j, n)).1 = j := m.emit_pre _

theorem idAt_shift (m : Ply) (j : ℤ) (n : ℕ) (l : ℤ) :
    (idAt m (j, n)).shift l = idAt m (j+l, n) := by
  apply (idAt m).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Prod.ext ((emit_add ..).trans (congrArg (· + l) (emit_idAt ..))) rfl

/-- Individual song (static). -/
def lyre (m : Ply) (n : ℕ) : Song :=
  sound (0, n) m (Express.template n m)

def thread (m : Ply) (v : Low) (i : BID) : TenF :=
  continueWave i m (Express.template i.2 m) v

def dues (m : Ply) (v : Low) (i : BID) : TenF :=
  arrive i (mail i m (Express.template i.2 m) v)

/-- Combine for a single aim. -/
def songs (e : Entry) : Song := ∑ n ∈ e.keys, lyre e.1 n

def sheet (e : Entry) : Album := e.target.album (songs e)

def album : Album := ∑ e, sheet e

def threads (e : Entry) (v : Low) (i : ℤ) : TenF :=
  ∑ n ∈ e.keys, thread e.1 v (idAt e.1 (i, n))

def wave (e : Entry) (v : Low) (i : ℤ) : TenF :=
  shot e.target e.tint (songs e) v i (threads e v i)

def current (v : Low) : TenF := tile fun i => ∑ e, wave e v i

def bills (e : Entry) (v : Low) (i : ℤ) : TenF :=
  ∑ n ∈ e.keys, dues e.1 v (idAt e.1 (i, n))

/-- Tiled bill (equal to total bill). -/
def postage (v : Low) : TenF := tile fun i => ∑ e, bills e v i

def sender : PModule := ⟨album, fun h d => current (lowLF h, d), act⟩

end

theorem key_mem {e : Entry} {n : ℋ ℕ} (h : Ev (n ∈ e.keys)) :
    Ev (n ∈ origins) := h.mono fun h => (Finset.mem_filter.mp h).1

theorem key_target {e : Entry} {n : ℋ ℕ} (h : Ev (n ∈ e.keys)) :
    Ev (target n e.1 = e.target) := by
  evt [h]
  rw [target, (Finset.mem_filter.mp h).2]

/-! ## Validity and flight -/

theorem few [Schedule] (e : Entry) : Few e.keys := by
  refine Schedule.list.card.mono_left ?_
  evt []
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast Finset.card_filter_le _ _

theorem aim_ok [Schedule] (e : Entry) : Aim.Valid e.target e.tint :=
  Schedule.valid ..

theorem songs_ok [Kit] [Ladder] (e : Entry) : Song.Valid (songs e) e.target e.tint := by
  refine song_sum (few e) fun n hn => ?_
  evrw [← key_target hn]
  have hi : Born (0, n) := key_mem hn
  exact sound_valid hi e.1 (template_zero hi e.1)

theorem album_ok [Kit] [Ladder] : Album.Valid album ∧ Ev (∀ s ∈ album, s.tint ≠ .Q) := by
  have ht (m : Ply) : m.tint ≠ .Q := by cases m <;> intro h <;> cases h
  refine ScreenKit.spread aim_ok songs_ok ?_ (· ≠ .Q) (fun e => ht e.1)
  intro e d h i j
  have ne : timing e.2 e.1 i ≠ timing d.2 d.1 j :=
    timing_ne fun he => h (congrArg (fun x => (x.2.1, x.1)) he)
  refine ⟨(K.const_mag (sub_ne_zero.mpr ne)).lo, Ev.all (fun ha he => ?_)⟩
  obtain ⟨hr, hm⟩ := loom_unique ha he
  exact h (Prod.ext hm hr)

theorem sound_lyre [Kit] {i : ℋ BID} (hi : Born i) (m : Ply) :
    Ev (sound i m (Express.template i.2 m) = lyre m i.2) := by
  simpa only [BID.shift, zero_add, Prod.mk.eta, lyre] using
    sound_shift (i := (0, i.2)) hi i.1 m (Express.template i.2 m)

variable {v : ℋ Low}

theorem reaches [Kit] [Port] [SwellBounds] (hv : Low.Good v) (e : Entry) (i : ℋ ℤ) :
    Long 1e5 e.target e.tint (songs e) v i (threads e v i) (bills e v i) := by
  refine Long.combine (few e) hv ?_
  intro n hn
  have hi : Born (idAt e.1 (i, n)) := key_mem hn
  have h := long hi e.1 (template_msg hi e.1) hv
  evrw [sound_lyre hi e.1] at h
  evrw [← key_target hn]
  simpa only [emit_idAt] using! h

theorem flies [Kit] [Port] [SwellBounds] [Stitch] (hv : Low.Good v) (e : Entry) (i : ℋ ℤ) :
    Flight 1e5 (sheet e) v i (wave e v i) (bills e v i) :=
  Stitch.flight (aim_ok e) (songs_ok e) hv le_rfl (reaches hv e i)

/-! ## The tiled bill and assembled wave

Tiling has a cutoff to keep the sum finite. For the mail, the cutoff also
retains *all* contributing terms. This lets us regroup by birth.
-/

/-- For this ply, any nonzero bill is captured at its emission index,
with tile weight one. -/
def Captured [Cur] (v : Low) (x : X 4) (m : Ply) : Prop :=
  ∀ i : BID, i.2 ∈ origins → dues m v i x ≠ 0 →
    m.emit i.1 ∈ tiles (x 0) ∧ tileWeight (x 0 - mark (m.emit i.1)) = 1

theorem captured [Kit] [Ladder] : Ev (∀ x m, Captured v x m) := by
  refine Ev.forall_iff.mpr fun x => Ev.forall_finite.mpr fun m => ?_
  refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => Ev.imp_iff.mpr fun hn => ?_
  have ht : Ev (x 0 ∈ seg (birth i)) := by
    evt [arrive_mail_supp, hn, Express.length hi] with hs hn hl
    have ht := hs _ _ _ _ _ hn
    unfold seg Birth.slot; unfold window Birth.slot at ht
    price only [hl, ht]
  have h := seg_width hi m ht
  exact (mem_tiles_of_dom h).and ((le_tileRadius h).mono fun ht => tileWeight_one ht)

section
variable [Cur] {v : Low} {x : X 4}

def tiled (m : Ply) (v : Low) : TenF :=
  tile fun j => ∑ n ∈ origins, dues m v (idAt m (j, n))

/-- For each ply, tiling is ordinary summation over births. -/
theorem total_m {m : Ply} (h : Captured v x m) :
    HasSum (fun i : BID => if i.2 ∈ origins then dues m v i x else 0) (tiled m v x) := by
  have H (j n) (hn : n ∈ origins) (ne : dues m v (idAt m (j, n)) x ≠ 0) :
      j ∈ tiles (x 0) ∧ tileWeight (x 0 - mark j) = 1 := by
    simpa only [emit_idAt] using h _ hn ne
  apply (idAt m).hasSum_iff.mp
  let f (k : ℤ × ℕ) := if k.2 ∈ origins then dues m v (idAt m k) x else 0
  have e : tiled m v x = ∑ k ∈ tiles (x 0) ×ˢ origins, f k := by
    simp only [tiled, tile, Finset.sum_apply, Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n hn => ?_
    simp only [f, ite_eq_left hn]
    by_cases hz : dues m v (idAt m (j, n)) x = 0
    · rw [hz, smul_zero]
    · rw [(H j n hn hz).2, one_smul]
  rw [e]
  refine hasSum_sum_of_ne_finset_zero ?_
  rintro ⟨j, n⟩ hk
  change f (j, n) = 0
  exact ite_eq_right_iff.mpr fun hn => by_contra fun ne =>
    hk (Finset.mem_product.mpr ⟨(H j n hn ne).1, hn⟩)

theorem combine_bills (v : Low) (j : ℤ) :
    ∑ e, bills e v j = ∑ m, ∑ n ∈ origins, dues m v (idAt m (j, n)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun m _ =>
    Finset.sum_fiberwise origins reel (fun n => dues m v (idAt m (j, n)))

theorem collected (h : ∀ m, Captured v x m) :
    chorus (actual v) x = postage v x := by
  have t : postage v x = ∑ m, tiled m v x := by
    simp only [postage, tile, combine_bills, tiled]
    simp only [Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  rw [t]
  refine HasSum.tsum_eq ((hasSum_sum fun m _ => total_m (h m)).congr_fun ?_)
  intro i
  change (if i.2 ∈ origins then arrive i (actual v i) x else 0) = _
  simp only [dues, arrive, actual, Finset.sum_apply, pair_eq, map_sum]
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero]

end

section
variable [Kit] [Port] [SwellBounds] [Stitch]

/-- Assembled equation: stitch, add and tile. The mail is exactly
the packet chorus. -/
theorem shipment (hv : Low.Good v) :
    Shipment 1e5 album v (current v) (chorus (actual v)) := by
  have e : Ev (chorus (actual v) = postage v) :=
    captured.mono fun h => funext fun x => collected (h x)
  evrw [e]
  exact Stitch.tile hv fun i => Stitch.sum hv fun e => flies hv e i

/-! ## Localization

Use axial clearance. A contribution would require being near axis:
for either the short wave (`Stitch.detect`) or one of the continuations
(`wave_location`).
-/

variable [SensorSpace]

theorem cleared (hv : Low.Good v) {x y : ℋ (X 4)}
    (hy : strongView.has y ∨ busView.has y ∨ Ev (y ∈ readPatch))
    (hx : (workV 30).has x) (hxy : K.Bd (-1) (x-y)) :
    K.Negl (current v x) := by
  apply negl_tile
  intro i
  simp only [Finset.sum_apply]
  apply Scale.Negl.fsum
  intro e
  by_contra hn
  have far := Stitch.clear e.tint i (SensorSpace.away hy e.tint.sender i) hxy
  rcases Stitch.detect (aim_ok e) (songs_ok e) hv (reaches hv e i) hx hn
    with hf | ⟨-, hl⟩
  · exact far hf.tail
  · refine hl (negl_sum (few e) ?_)
    intro n hn
    by_contra hn'
    have hi : Born (idAt e.1 (i, n)) := key_mem hn
    apply far
    simpa only [emit_idAt] using (wave_location hi e.1 (template_msg hi e.1) hv hn').2

theorem bus (hv : Low.Good v) :
    (waveLocus busView).Null (current v) :=
  Stitch.vanish (waveLocus busView) (shipment hv).light.band.cap (fun _ hy => hy.1)
    (fun _ hy _ => cleared hv (.inr (.inl hy.2)))

/-! ## Regularity -/

theorem regular : Regular Low.range payloadRange current where
  good hv := by
    have : Ladder := inferInstance
    exact Stitch.payload (by price only) (shipment hv).light
      (fun hy => cleared hv (hy.imp_right Or.inr))
  agrees _ hv hv' hs := by
    refine tile_agrees fun i => agrees_sum₀ fun e =>
      Stitch.sync (aim_ok e) (songs_ok e) hv hv' hs (agrees_sum (few e) ?_)
    intro n hn
    have hi : Born (idAt e.1 (i, n)) := key_mem hn
    simpa only [emit_idAt, idAt_shift] using! Express.sync hi e.1 (template_msg hi e.1) hv hv' hs
  plot hv hp := by
    refine tile_plot fun i => plot_sum₀ fun e =>
      Stitch.plot (aim_ok e) (songs_ok e) hv hp (plot_sum (few e) ?_)
    intro n hn
    have hi : Born (idAt e.1 (i, n)) := key_mem hn
    exact fun x _ => Express.plot hi e.1 (template_msg hi e.1) hv hp x

end

/-! ## Low prescription -/

theorem widen [Ladder] {h : ℋ TenF} (hh : waveArgs.good h) :
    (workV 20).Band 0 1 (-10) h := by
  change (workV 20).Band .. at hh
  exact (hh.widen (by price only)).grow (by price only)

/-- Lower the metric input by the LF prescription; pair with given drive. -/
theorem lower [Ladder] [LFKit] :
    Regular (waveArgs.prod (LowDrive.range b)) Low.range (fun p => (lowLF p.1, p.2)) where
  good hx :=
    ⟨((LFKit.lowLF_rough (widen hx.1) le_rfl).grow (by price only)).restrict View.of_sub_all,
     fun _ hj _ => (hx.2 _ hj _).mono le_rfl (by price only)⟩
  agrees _ hx hy hs :=
    ⟨fun x _ => LFKit.lowLF_agrees (widen hx.1) (widen hy.1) hs.1 x trivial,
     hs.2⟩
  plot hb hp :=
    ⟨fun x _ => LFKit.lowLF_plot (fun t ht => widen (hb t ht).1) hp.1 x trivial,
     hp.2⟩

end Assembly

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del
