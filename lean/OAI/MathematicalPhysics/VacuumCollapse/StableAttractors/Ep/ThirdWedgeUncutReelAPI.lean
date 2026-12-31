module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutCoast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutReelSymbols -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitMaps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

-- internal

/-!
# Assembler theorem (proof)

Here: ledger bounds from the local tape estimates of ReelSymbols.
Change plot fees and coordinates. In canonical comoving boxes,
even with a change of pose (fixed at plot base), use the moves
of Reeling. Also bridge the equation estimate to the station setting
(here we require local host agreement). Include treatment off tapes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic

-- begin internal

namespace Reeling
open scoped Dominance EvRW

open scoped Accelerate
open Ribbon Wedge Reel Studio
open Set Filter Topology Function
open ER

variable [Epoch] [Ladder] [Coast] {n : ℕ}

local notation "mass" => Source.m rates

/-! ## Changing fees -/

namespace Site
variable (s : Site n)

theorem warm_rate {c : ℋ (X n)} {x : ℋ (X 4)} {f : ℋ (X n → TenF)}
    (h : Jet s.p f x (s.toll c) s.rush s.amp) (w : ¬ s.cold) :
    Jet s.p f x (speed • c) fast gain := by
  have k : G.Dom (speed / s.d) speed := by dominance only [s.warm w]
  exact (h.cost (Cheaper.refl.mul k) (fun _ => k)).size s.amp_gain

/-- Through low orders we can spend depth to keep costs throughout at speed. -/
theorem low_rate {c : ℋ (X n)} {x : ℋ (X 4)} {f : ℋ (X n → TenF)}
    (h : Jet s.p f x (s.toll c) s.rush s.amp) :
    G.Sym kRem (uncurry f) (s.p, x) (Sum.elim (speed • c) fast) gain Mask.simple.left := by
  refine (h.lower le_top).trade s.d⁻¹ ?_ ?_
  · rintro (i|i)
    · change G.Dom (speed / s.d * c i) (s.d⁻¹ * (speed * c i))
      dominance only
    · change G.Dom (speed / s.d) (s.d⁻¹ * speed)
      dominance only
  · intro j hj
    have l : j ≤ kRem := Nat.cast_le.mp hj
    unfold amp
    dominance only [s.d_pos, s.d_bd, l, rem_depth]

/-! ## In comoving charts

Here we can do better: open all the way to tape without
paying the extra inverse depth in spacetime derivatives
(still pay on plot fees, using guest movement).
-/

abbrev tail_lab (L : ℋ (X n → Loom)) : ℋ (X n → X 4 → X 4) :=
  fun q => (L q).chart ∘ s.S.boxMap s.x

abbrev box_pt : ℋ (X 4) := s.S.boxPt s.x

private theorem tail_from {L : ℋ (X n → Loom)} {f : ℋ (X n → TenF)} {c a} {r : ℋ ℝ}
    (m : s.active) (j : Jet s.p (fun q => f q ∘ s.boat L q) s.u c a r) :
    Jet s.p (fun q => f q ∘ s.tail_lab L q) s.box_pt c a r := by
  refine (j.pull (s.rebox m a).2.lift).congr ?_
  evt []; refine Eventually.of_forall fun _ => ?_
  simp [uncurry, tail_lab, boat, car, uncar]

namespace Post
variable {s} (h : s.Post) {c : ℋ (X n)} {L : ℋ (X n → Loom)}
include h

/-- Wave addition on a canonical box (fast or soft-clock walk into the tape). -/
theorem wave_tail {a} (g : s.Guest L c) (m : s.active)
    (walk : Move s.p (s.openBox L) s.u s.y (s.toll c) a s.dash) :
    Jet s.p (fun q => s.r.waves q ∘ s.tail_lab L q) s.box_pt (bill c s.ρ) a
      (gain * s.ρ ^ mass) := by
  have k := (s.wave_clip h.full true 0).cost (g.cover.trans (.more s.toll_lo)) .refl
  have j : Jet s.p (fun q => s.r.waves q ∘ s.boat L q) s.u
      (s.toll c) a (s.amp * s.rc ^ 0) :=
    (k.pull walk).congr (g.boat.germ h.waves)
  refine s.tail_from m ((j.cost ((s.bill_cover c).trans (.mul .refl ?_)) .refl).size ?_)
  · dominance only [s.shell_pair m, s.d_pos, s.ρ_pos m]
  · unfold amp
    dominance only [s.shell_pair m, s.d_pos, s.ρ_pos m]

/-- Noise in same box, with slow anisotropic fees;
sell depth decay to restore plot fees. -/
theorem noise_tail (g : s.Guest L c) (m : s.active) :
    Jet s.p (fun q => s.r.noise q ∘ s.tail_lab L q) s.box_pt c (s.S.cap s.x)
      (gain * s.ρ ^ nTail) := by
  have big : G.Dom (1 : ℋ ℝ) (s.d⁻¹ ^ 2) := by dominance only [s.high_d]
  have k := (s.noise_clip h.full true 0).cost (g.cover.trans (.more big)) .refl
  have j : Jet s.p (fun q => s.r.noise q ∘ s.boat L q) s.u
      ((s.d⁻¹ ^ 2) • c) s.two (s.echo * s.rc ^ 0) :=
    (k.pull g.open_slow).congr (g.boat.germ h.noise)
  refine s.tail_from m ((j.cost .refl (s.cap_iff m).1).trade_plot h.full.count big ?_)
  unfold echo
  dominance only [s.shell_pair m, s.d_pos, s.ρ_pos m, tail_less, s.d_bd]

theorem noise_warm (g : s.Guest L c) (w : ¬ s.cold) :
    Jet s.p (fun q => s.r.noise q ∘ (L q).chart) s.x c s.iso gain := by
  suffices j : Jet s.p s.r.noise s.e s.pc s.iso gain from
    (j.cost g.cover .refl).pull g.forward
  have k := (s.noise_clip h.full true 0).cost .refl (s.slow_warm w)
  refine ((k.pull (s.mild w).2).size ?_).congr h.noise
  simpa using s.echo_amp.trans s.amp_gain

theorem noise_split {pc : ℋ (ℝ → X n)} (g : s.Guest L (pc (s.x 0))) :
    SplitPlotAt G s.S ⊤ nTail (fun _ => gain) pc (fun q => s.r.noise q ∘ (L q).chart) 0 s.p s.x := by
  have a := ((h.lab_noise 0).cost (g.cover.mul .refl) .refl).pull
    (s.accelerate g.forward s.iso_rush)
  refine ⟨fun _ => a.uc, fun _ => a.uc,
    fun m => h.noise_warm g ?_, fun _ => Gauge.Sym.zero, ?_, fun m => ?_⟩
  · exact fun c => (Ev.not_iff.mp (m.mono fun m => m.2)) (s.active_of c)
  · exact s.fits.not_under.mono fun h m => (h m).elim
  · simp only [Pi.zero_apply, sub_zero]
    exact h.noise_tail g (m.mono fun m => m.1)

end Post
end Site

/-! ## Assembly here or absent -/

variable {r : Reel n} {pc : ℋ (ℝ → X n)} {L : ℋ (X n → Loom)}
  {x e : ℋ (X 4)}

private theorem lab_tape {i : ℋ Kit.Lens} {y : ℋ (X 4)} (h : r.Full)
    (a : r.Center L pc) (sound : Sound r) (m : r.On i y e) (paid : r.Paid pc e) :
    let d : ℋ ℝ := (album i).s.d (y 3)
    Jet r.p r.waves e (bill (pc (e 0)) d) (flat (speed / d)) (gain * d ^ mass) := by
  let s := visit h.toValid m
  have k : s.Post := posted h sound m
  have he : Ev (s.e = e) := m.place
  dsimp only
  evrw [← he] at paid
  evrw [← he]
  exact (k.lab_main (s.guest k.box a paid).cover).cost (s.bill_cover _) .refl

private theorem seen {s : Site n} (h : s.Post) (a : s.r.Center L pc)
    (paid : s.r.Paid pc s.e) :
    s.r.WaveAt L pc s.r.waves s.x := by
  have g := s.guest h.box a paid
  have main := h.lab_main g.cover
  have align := main.pull (s.accelerate g.forward s.iso_rush)
  refine ⟨?_, ?_, s.low_rate align, fun m => s.warm_rate align ?_, ?_, ?_, ?_⟩
  · evrw [← g.forward.here] at paid
    intro i y _ m
    exact (lab_tape h.full a h.sound m paid :)
  · evrw [g.forward.here]
    exact s.low_rate main
  · exact fun c => (Ev.not_iff.mp m) (s.active_of c)
  · intro lo
    evrw [g.forward.here]
    exact s.warm_rate main (fun c => s.deep c lo)
  · rintro _ m
    exact h.wave_tail g (m.mono fun h => h.1)
      (g.open_fast.change .refl .refl s.dash_fast)
  · rintro _ m d
    have b : s.active := m.mono fun h => h.1
    exact h.wave_tail g b (g.open_run (s.soften ⟨b, d⟩))

/-- No wave or noise germ off all the tapes. -/
def Silence (f : ℋ (X n → TenF)) (p : ℋ (X n)) (x : ℋ (X 4)) : Prop :=
  Ev (uncurry f =ᶠ[𝓝 (p, x)] 0)

omit [Ladder] [Coast] in
theorem silence (sound : Sound r) (m : Ev (e ∉ album.zone (r.tubes r.p))) :
    Silence r.waves r.p e ∧ Silence r.noise r.p e :=
  ⟨(sound.and m).mono (fun h => h.1.absent h.2 (contribution r)),
    (sound.and m).mono (fun h => h.1.absent h.2 (hum r))⟩

namespace Silence
variable {f : ℋ (X n → TenF)} {p : ℋ (X n)}

omit [Epoch] [Ladder] [Coast] in
theorem sym {k c t} (h : Silence f p x) :
    G.Sym k (uncurry f) (p, x) c t Mask.simple.left :=
  Gauge.Sym.zero.congr h

omit [Epoch] [Ladder] [Coast] in
theorem uc (h : Silence f p x) : UCAt ⊤ (uncurry f) (p, x) :=
  (h.sym (c := 1) (t := 0)).uc

omit [Epoch] [Ladder] [Coast] in
theorem box (h : Silence f p x) (D : ℋ Drum) :
    Silence (fun q => f q ∘ D.boxMap x) p (D.boxPt x) := by
  unfold Silence at *
  evt [h] with e
  have c : ContinuousAt (fun z => D.boxMap x z) (D.boxPt x) :=
    (com_reg _ _ _ _).continuousAt
  have d : Tendsto (fun z => (z.1, D.boxMap x z.2)) (𝓝 (p, D.boxPt x)) (𝓝 (p, x)) := by
    simpa using (continuousAt_fst.prodMk (c.comp (x := (p, D.boxPt x)) continuousAt_snd)).tendsto
  exact d.eventually e

theorem align (h : Silence f r.p ((L r.p).chart x)) (k : r.Valid) (a : r.Center L pc) :
    Silence (fun q => f q ∘ (L q).chart) r.p x := by
  have m : Move r.p (fun q => (L q).chart) x ((L r.p).chart x)
      (pc (x 0)) (flat r.R) (flat r.R) :=
    ⟨.all rfl, (center_plume k a (x 0)).fits .fwd⟩
  exact m.germ h

omit [Coast] [Ladder] in
theorem noise (h : Silence f p x) (S : ℋ Slow) :
    SplitPlotAt G S ⊤ nTail (fun _ => gain) pc f 0 p x := by
  refine ⟨fun _ => h.uc, fun _ => h.uc, fun _ => h.sym, fun _ => Gauge.Sym.zero,
    h.mono (fun e _ => e.mono fun _ k _ => k), fun _ => ?_⟩
  simp only [Pi.zero_apply, sub_zero]
  exact (h.box S.toDrum).sym

theorem wave (h : Silence f r.p ((L r.p).chart x)) (k : r.Valid) (a : r.Center L pc) :
    r.WaveAt L pc f x :=
  let g := h.align k a
  let b := g.box Spool.plain.slow.toDrum
  ⟨fun _ => h.sym, h.sym, g.sym, fun _ => g.sym, fun _ => h.sym,
    fun _ => b.sym, fun _ _ => b.sym⟩

end Silence

/-- First two ledger entries for the assembled fields.
Waves: fast estimates, and soft-clock deep in the tail.
Noise: slow-split estimates with zero regular part.
Needs coverage of plot fees just at this point, if it's on a tape at all. -/
theorem fields (h : r.Full) (a : r.Center L pc) (paid : r.Paid pc ((L r.p).chart x)) :
    r.WaveAt L pc r.waves x ∧
    SplitPlotAt G (roll r.R).slow ⊤ nTail (fun _ => gain) pc
      (fun q => r.noise q ∘ (L q).chart) 0 r.p x := by
  have sound := (support h.toValid a).sound
  by_cases z : Ev ((L r.p).chart x ∈ album.zone (r.tubes r.p))
  · obtain ⟨i, y, m⟩ := r.cover_iff.mp z
    let s := visit h.toValid m
    have k : s.Post := posted h sound m
    have he : Ev (s.e = (L r.p).chart x) := m.place
    evrw [← he] at paid
    evrw [← aligned_eq s a he]
    exact ⟨seen k a paid, k.noise_split (s.guest k.box a paid)⟩
  · obtain ⟨f, g⟩ := silence sound (Ev.not_iff.mpr z)
    exact ⟨f.wave h.toValid a, (g.align h.toValid a).noise _⟩

/-! ## Station equation

On tape: our points are off the patch, so the station law agrees with
the local one (given `Joined`). Off tape: the station sees an identically
zero change, using locality at patch scope.
-/

private abbrev delta (r : Reel n) (L : ℋ (X n → Loom)) : ℋ (X n → TenF) :=
  fun q => (L q).law.F ((L q).G + r.waves q) - (L q).law.F (L q).G - r.noise q

omit [Ladder] [Coast] in
private theorem away [Cur] (fir : (station.law .inner).Patched readPatch Δ) {L V : Loom}
    {x : X 4} (a : x ∉ readPatch) (e : L.a =ᶠ[𝓝 x] V.a)
    {f g : TenF} (b : f =ᶠ[𝓝 x] g) :
    L.law.F f x = V.frozen.F g x :=
  ((fir.withAux L.a).F_off a _).trans (Frozen.F_congr_at b (Frozen.data_congr_at e
    (congrFun fir.lam _) (congrFun fir.f _)))

variable (fir : StationFIR)
include fir

namespace Site.Post

private theorem station_error {s : Site n} (h : s.Post)
    (wedge : Ev (s.x ∈ (drum 95).wedge)) (join : s.r.Joined L s.e) :
    s.Tiny (delta s.r L) := by
  intro b
  refine (h.local_error wedge b).congr ?_
  evt [s.not_patch, join (s.covered h.box), fir.patched] with off j k
  filter_upwards [continuousAt_snd.eventually (k.closed.isOpen_compl.mem_nhds off),
    spatialize j] with z off m
  have f : (L z.1).G =ᶠ[𝓝 z.2] s.host z.1 := m.mono fun _ h => h.1.symm
  have a : (L z.1).a =ᶠ[𝓝 z.2] (s.v z.1).a := m.mono fun _ h => h.2.symm
  simp only [uncurry, delta, error, changeF, Pi.sub_apply]
  rw [away k off a f, away k off a (f.add (EventuallyEq.refl _ (s.r.waves z.1)))]

end Site.Post

private theorem absent_error (h : r.Valid) (a : r.Center L pc)
    (out : Ev (e ∉ album.zone (r.tubes r.p))) :
    Silence (delta r L) r.p e := by
  let s := support h a
  unfold Silence
  evt [out, s.sound, s.patch, fir.patched] with out m dis k
  let u := fun q => (L q).G + r.waves q
  let v := fun q => (L q).G
  have vanish (x) (hx : x ∉ album.zone (r.tubes r.p)) :
      uncurry u =ᶠ[𝓝 (r.p, x)] uncurry v := by
    filter_upwards [m.absent hx (contribution r)] with z hz
    exact show (L z.1).G z.2 + r.waves z.1 z.2 = _ from
      add_eq_left.mpr hz
  have f := k.F_congr (fun q => (L q).a)
    (fun x hx => vanish x (fun e => disjoint_left.mp dis e hx)) (vanish _ out)
  filter_upwards [f, m.absent out (hum r)] with z eq n
  change r.noise z.1 z.2 = 0 at n
  simp only [delta, uncurry, Pi.sub_apply, n, sub_zero]
  exact (sub_eq_zero.mpr eq :)

private theorem equation (h : r.Full) (a : r.Center L pc) (paid : r.Paid pc e)
    (w : Ev ((L r.p).back e ∈ (drum 95).wedge)) (j : r.Joined L e) (b : ℝ) :
    G.Sym ⊤ (fun q => delta r L q e) r.p (pc (e 0)) (K.val ^ b) Mask.simple ∧
    ((¬ K.Negl (let y := (L r.p).back e; max ((drum 95).ρ y) |(drum 95).v y|)) →
      Jet r.p (delta r L) e (pc (e 0)) (flat 1) (K.val ^ b)) := by
  by_cases m : Ev (e ∈ album.zone (r.tubes r.p))
  · obtain ⟨i, y, m⟩ := r.cover_iff.mp m
    let s := visit h.toValid m
    have he : Ev (s.e = e) := m.place
    evrw [← he] at paid
    evrw [← he] at j
    have eq : Ev ((L r.p).back s.e = s.x) := back_eq s a
    evrw [← he, eq] at w
    evrw [← he, eq]
    have post : s.Post := posted h (support h.toValid a).sound m
    have t := post.station_error fir w j
    have c := (s.guest post.box a paid).cover
    refine ⟨(t.plot b).cost c, fun k => (t.high b ?_).cost c .refl⟩
    intro d
    apply k
    have cold : s.cold := by change ¬ G.Dom (1 : ℋ ℝ) s.d; dominance only [d]
    have v : G.Dom (s.S.v s.x) s.ρ := s.good.v_dom (s.active_of cold)
    change K.Negl (max s.ρ |s.S.v s.x|)
    dominance only [d, s.shell_cold cold, v, s.ρ_pos (s.active_of cold)]
  · have v : Jet r.p (delta r L) e (pc (e 0)) (flat 1) (K.val ^ b) :=
      (absent_error fir h.toValid a (Ev.not_iff.mpr m)).sym
    exact ⟨v.onBase, fun _ => v⟩

/-- Assembled estimates and equation. At a test point satisfying the
agreement conditions of the ledger. -/
theorem ledger (h : r.Full) (a : r.Center L pc) : r.Ledger L pc where
  waves p := (fields h a p).1
  noise p := (fields h a p).2
  equation p w j b := (equation fir h a p w j b).1
  equation_high p w k j b := (equation fir h a p w j b).2 k

end Reeling

-- end internal

/-- Assembler theorem: tape choice, support, bounds on waves,
noise and change in equation. -/
public theorem reels : Usually Reels := /-impl-/ by
  generic e =>
    have := demand% ladder
    have := demand% Reeling.coast
    exact ⟨Reeling.roll_ok, Reeling.support, Reeling.ledger (demand% stationFIR), Reeling.select⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
