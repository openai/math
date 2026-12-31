module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Flight
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Row
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Grip

/-!
# AV Peel: flight proof

For P9 TP.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped Gait.Echo.Low

open scoped NNReal
open Studio Light Gait Shore Real

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section Geometry
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable {s : Shore K} {d : Desk K}

private structure Gate (s : Shore K) (d : Desk K) : Prop where
  vac : s.d = d.v
  same : d.b = s.D.b
  valid : d.Valid
  diff : s.x ≠ s.y

variable (b : Gate s d)
include b

private lemma Gate.base (i) : s.width d.v i = d.width i := by
  simp only [width, boxWidth, Desk.width, b.same]

private lemma Gate.warm : s.Warm where
  ne := b.diff
  high := fun i => show 0 ≤ s.width s.d i by
    rw [b.vac, b.base]
    exact (b.valid.warm i).le

private lemma Gate.spare : firstPlace d.S ≠ sky := by
  classical
  rw [firstPlace, dite_eq_left b.valid.openWindow]
  exact (Finset.mem_erase.mp b.valid.openWindow.choose_spec).1

private lemma Gate.rise (i t) : s.width (d.sun i t) i = t := by
  rw [Desk.sun, Desk.zero, width_add, width_sub, b.base, Desk.header]
  change _ - Pole.width (coin K _ _) + Pole.width (coin K _ _) = _
  rw [coin_width, coin_width, sub_self, zero_add]

private lemma Gate.other {i j} (ne : i ≠ j) (t) : s.width (d.sun i t) j = d.width j := by
  rw [Desk.sun, Desk.zero, width_add' _ ne, width_sub' _ ne, b.base]

private lemma Gate.high (i) {t} (nn : 0 ≤ t) : s.High (d.sun i t) := by
  intro j
  change 0 ≤ s.width _ j
  by_cases e : i = j
  · rw [e, b.rise]; exact nn
  · rw [b.other e]; exact (b.valid.warm _).le

private lemma Gate.x (t) : s.Placed 0 0 (d.sun s.x t) := by
  rw [Desk.sun, Desk.zero, ← b.vac]
  have h := (s.origin.sub_x (Stamp.foreign b.spare (d.width s.x))).add_x
    (Stamp.foreign b.spare t)
  rwa [sub_self, add_zero] at h

private lemma Gate.y (t) : s.Placed 0 0 (d.sun s.y t) := by
  rw [Desk.sun, Desk.zero, ← b.vac]
  have h := (s.origin.sub_y (Stamp.foreign b.spare (d.width s.y))).add_y
    (Stamp.foreign b.spare t)
  rwa [sub_self, add_zero] at h

private lemma Gate.out (t) : s.Placed 0 0 (seat d s.x s.y t) := by
  simpa only [seat, sub_self] using
    (b.x t).sub_y (Stamp.foreign b.spare (d.width s.y - 1))

private lemma Gate.long (t) : s.width (seat d s.x s.y t) s.x = t := by
  rw [seat, width_sub' _ b.diff.symm, b.rise]

private lemma Gate.short (t) : s.width (seat d s.x s.y t) s.y = 1 := by
  rw [seat, width_sub, b.other b.diff, coin_width, sub_sub_cancel]

private lemma Gate.high_out {t} (nn : 0 ≤ t) : s.High (seat d s.x s.y t) :=
  (b.out t).high b.warm (by rw [b.long]; exact nn) (by rw [b.short]; exact zero_le_one)

private lemma Gate.goal (w : Weather) (spec : s.spec = w.σ) :
    s.Goal w (seat d s.x s.y w.h -
      Finsupp.single s.y (coin K (firstPlace d.S) (1-w.μ))) where
  area := spec
  place := by simpa only [sub_self] using
    (b.out w.h).sub_y (Stamp.foreign b.spare (1-w.μ))
  high := high_sub (b.high_out w.hp.le) (by
    rw [b.short, coin_width]
    exact sub_le_self _ w.pos.le)
  x := by rw [width_sub' _ b.diff.symm, b.long]
  y := by rw [width_sub, b.short, coin_width, sub_sub_cancel]

end Geometry

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma grip_sub {E : Point} (X : Rectangular K E) (x y : ℕ)
    {e : Seam K} {F : Profile K} (h : ∀ z, F z = e z) (v) :
    X.J x y e.Grip v ≤ X.J x y (Reads F) v := by
  have ef : (e : TimeGroup K → ℝ) = F := funext fun z => (h z).symm
  refine X.le_J.mpr ⟨inf_le_left, fun a b r =>
    (X.le_J.mp le_rfl).2 a b ?_⟩
  obtain ⟨_, _, _, _, ⟨_, _, t, rfl, rfl⟩, l, rfl, rfl⟩ := r
  rw [← RR.rake_eq, ← RR.rake_eq]
  exact RR.rake_grip (by rw [ef]; exact twinRect_iff.mpr t) l.le

section

variable {s : Shore K} {d : Desk K} (b : Gate s d)
    {w : Weather} (g : s.Rig w.C)
    {ι : Type} [Fintype ι] {r : Echo.Radar K ι} {e : Seam K}
    (ticket : Tickets r w.n w.h w.L w.μ e)
    {gx gy z : ι → s.A}
    (board : Boarding s.D s.dye d s.x s.y w.n w.h w.μ w.A w.θ s.m gx gy z)
    (wet : Wet r s.D s.dye s.d s.x s.y w.n w.h e s.m gx gy)

include b g board

omit [Fintype ι] in
private lemma echo_y (j : ι) : s.Echoes w (gy j) := by
  intro k k1 k2
  obtain ⟨u, hu, t, ht⟩ := board.ySide j k k1 k2
  have pl := (b.y t).sub_y (Stamp.ink k)
  rw [zero_sub] at pl
  exact ⟨_, pl.leW g.lit ht, _, b.y k, b.high _ (by positivity), hu⟩

include ticket

omit [Fintype ι] in
/-- through h absolute. -/
private lemma prefix_x (i : ι) :
    gx i - z i ∈ s.J 0 w.h (r.comb w.n e).P := by
  obtain ⟨u, ⟨t, hu⟩, h⟩ := board.xSide i
  have pl := (b.x t).sub_x (Stamp.ink w.h)
  rw [zero_sub] at pl
  rw [← sub_add_sub_cancel _ u]
  apply add_mem (W_le_J (pl.leW g.lit hu))
  rcases h with rfl | ⟨μ1, h⟩
  · simp
  let := g.valid
  have pa := (b.x w.h).sub_y (Stamp.ink 1)
  rw [zero_sub] at pa
  exact W_cover g.lit ticket.reads.ok.large.gentle
    (by rw [zero_add]; exact ticket.cover μ1) (pa.leW g.lit h)

include wet

/-- Agreement from a Blip. Prefix agreement removes both lower-box
terms as well as the difference between x-side Blip input and target. -/
private lemma agreement (i : ι) :
    s.Agreement w (r.comb w.n e) (r.sample w.n e i) (z i) gy := by
  obtain ⟨v, pl, hi, ε, low, blip⟩ := wet i
  obtain ⟨a, u, t, ping⟩ := blip
  change s.Placed ((w.n:ℝ)^5) 0 v at pl
  refine ⟨∑ j, a j, ε, pl.leW g.lit (sum_mem fun j _ => (ping.hits j).section_), ?_,
    ⟨_, pl, hi, low⟩, ?_⟩
  · intro p
    apply pl.leZ g.lit (ticket.reads.ok.small p).gentle
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun j _ => (ping.hits j).tooth p

  have gent := ticket.reads.ok.large.gentle
  let p := (w.n:ℝ)^5
  let M := s.J p w.h (r.comb w.n e).P
  let h := ∑ j, a j
  have seam : w.q • gx i - h - u - t - ε ∈ M := Z_le_J (pl.leZ g.lit gent
    (grip_sub (s.D.rect s.u) s.x s.y ticket.reads.seam v ping.seam))
  have cut := pl.sub_x (Stamp.ink (w.h + p))
  rw [show (w.n:ℝ)^5 - (w.h + p) = -(w.h:ℝ) by dsimp [p]; ring] at cut
  have hu : u ∈ M := W_le_J (cut.leW g.lit ping.whole)
  have ht : t ∈ M := W_le_J (cut.leW g.lit ping.far)
  have hz : gx i - z i ∈ M := J_grow g.lit gent (by dsimp [p]; positivity)
    (prefix_x b g ticket board i)
  change w.q • z i - (h + ε) ∈ M
  rw [show w.q • z i - (h + ε) =
    w.q • gx i - h - u - t - ε + (u+t) - w.q • (gx i - z i) by rw [smul_sub]; abel]
  exact sub_mem (add_mem seam (add_mem hu ht)) (nsmul_mem hz _)

private lemma deliver (hd : Fintype.card ι = w.d) (spec : s.spec = w.σ)
    (hr : r.R = g.R) (C : ℝ) (hc : ((w.d : ℝ)+1) * w.rate ≤ C) :
    s.D.E.Force (C*boxVol d.b (seat d s.x s.y w.h) * exp (-w.H))
      (fun t => ∀ i, t • (Echo.factor w.n • z i) ∈
        s.low (seat d s.x s.y w.h)
          (Echo.factor w.n * w.θ / √w.h * exp (C*(1+w.H)^2))) := by
  let v := seat d s.x s.y w.h
  have est (i) : s.D.E.Force w.cost
      (fun t => t • (w.q • z i) ∈ s.low v w.ball) := by
    obtain ⟨u, low, main⟩ := board.tail i
    exact estimate g hd (hr ▸ ticket.reads.ok) (ticket.pattern i)
      (agreement b g ticket board wet i) (echo_y b g board)
      (b.goal w spec) (b.out _)
      (sub_le_self _ (Finsupp.single_nonneg.mpr (coin_nonneg_iff.mpr
        (sub_nonneg.mpr w.small)))) main low b.spare
  have pi := Point.Force.pi est
  rw [Finset.sum_const, Finset.card_univ, hd, nsmul_eq_mul] at pi
  have hi := b.high_out w.hp.le
  have cost : (w.d : ℝ) * w.cost ≤ C*boxVol d.b v * exp (-w.H) := by
    rw [b.same]
    change _ ≤ C*s.vol v * _
    rw [(b.out _).vol b.warm hi, b.long, b.short, spec]
    calc
      _ = (w.d * w.rate) * (w.h*1*w.σ) * exp (-w.H) := by unfold Weather.cost; ring
      _ ≤ _ := by
        have := w.nn
        gcongr
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          w.positive.le).trans hc
  refine (pi.mono cost).imp fun t ht i => ?_
  have u1 : 1 ≤ w.unit := le_trans (one_le_mul_of_one_le_of_one_le w.q1
    (one_le_exp (by positivity))) w.unit_lower
  have c := (le_mul_of_one_le_left w.positive.le
    (le_add_of_nonneg_left (Nat.cast_nonneg w.d))).trans hc
  apply (g.swatch.ball hi).mono _ _ (ht i)
  · exact one_le_mul_of_one_le_of_one_le u1 (one_le_exp (mul_nonneg w.positive.le (sq_nonneg _)))
  · exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right c (sq_nonneg _))) w.unit_pos.le

end

/-- Peel estimate, assuming gauge and packing. -/
public theorem flight (D : Cadre K) (dye : D.Pigment) {R : Rates K} [R.Valid]
    (rect : ∀ U, (D.rect U).OK R.catalog.pulse) (sane : dye.OK)
    (tec : Tec D dye) (J : Type) [Fintype J] {L : ℕ} {a : ℝ}
    (l2 : 2 ≤ L) (a1 : 1 ≤ a) :
    ∃ C : ℕ, 2 ≤ C ∧ Flight D dye R L a C J := by
  obtain ⟨fee, sw⟩ := sane
  obtain ⟨pack, p2, rel⟩ := tec
  let c : Climate :=
    ⟨max fee pack, L, a, Fintype.card J, p2.trans (le_max_right ..), l2, a1⟩
  obtain ⟨C, hc⟩ := exists_nat_ge (((c.d:ℝ)+1) * c.rate)
  refine ⟨max 2 C, le_max_left .., ?_⟩
  intro d x y n h μ θ r e m nz gx gy z board wet hr ticket H hH
  let s : Shore K := { D, dye, m, x, y, d := d.v }
  have b : Gate s d := ⟨rfl, board.same, board.valid, board.diff⟩
  let w : Weather := ⟨c, n, h, μ, H, θ, s.spec,
    board.depth, board.pos, board.small, hH, board.pitch, s.spec_nonneg⟩
  let g : s.Rig w.C := {
    toWarm := b.warm
    two := c.c2
    R := R
    valid := inferInstance
    lit := (rect _).litPulse b.diff
    mono := (rect _).toRect.mono
    fee := fee
    lowFee := le_max_left ..
    swatch := sw m
    pack := pack
    positive := le_trans (by norm_num) p2
    lowPack := le_max_right ..
    reliable := rel m x y d.v
  }
  exact deliver b (w := w) g ticket board wet rfl rfl hr _
    (hc.trans (Nat.cast_le.mpr (le_max_right ..)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
