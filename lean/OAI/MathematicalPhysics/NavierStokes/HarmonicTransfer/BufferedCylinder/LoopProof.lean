module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Theater
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.CastleProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Alignment
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List

/-!
# Loop geometry

Each frame splits into the final root fold, then a "reel" map
(translation in longitude and rotations disregarded). The reel has
sharp sheets and no overlap except for periodicity. Indeed it is a
regular winding followed by an elementary pulse.

Phase shifts and twist-probe movements fit within reel sheets. For
pairs we can work either with two separated sheets or within one sheet
(`Sheet.pair_periodic`). In the twist test, longitude movements cancel
by construction and the remaining horizontal movements have the needed
periodic Lipschitz behavior, by the root strand pair estimate.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Set Excursion

section
variable [Scale] [Params]

/-- Shallow tail playback. -/
public structure Loop (w : Root) (D : LaunchDepth.Deck)
    (P : 𝓡 → Play) (width : ℝ) : Prop where
  good {δ} : δ ∈ phases →
    (P δ).Good aperture scoreErr width (dn (-1e-10)) univ
  family : Play.Family P (phases ×ˢ univ)
  image (t : 𝓡) : ∃ (s : HSpot) (v : 𝓡), D.s.fits s.depth ∧
    ‖D.s.len s.depth‖ ≤ dn 1e-10 ∧
    ∀ δ ∈ phases, (P δ).f t = (D.play (castleSize w) δ s).f v
end

open scoped FastCol

variable [Scale]

variable {p q : AsymptoticVector3} {d δ : 𝓡}

theorem wider (hp : p ∈ strip 0.4) (h : ‖q - p‖ < 1) : q ∈ strip 1 :=
  strip_near hp h (by norm_num) (by norm_num)

theorem widen (hp : p ∈ strip 0.4) : p ∈ strip 1 :=
  strip_mono (by norm_num) hp

theorem translated {h g} {F : AsymptoticVector3 → AsymptoticVector3}
    (b : AxBox F p h g) (d : 𝓡) :
    AxBox (fun p => shift d (F p)) p h g where
  fast := b.fast
  pos := b.pos
  slow := b.slow
  diff c := by simpa [shift] using b.diff c
  fill {y} hy := by
    obtain ⟨q, c, e⟩ := b.fill (y := y - mk3 0 d) (by rwa [sub_right_comm, sub_sub])
    exact ⟨q, c, by simp [shift, e]⟩
  disc := b.disc.add (.const _)
  axial c := by simpa [shift] using b.axial c

/-! ## Reel sheets -/

structure Reel (F : AsymptoticVector3 → AsymptoticVector3) (m : ℝ) : Prop where
  fast : 1 ≤ m
  sheet {p : AsymptoticVector3} : p ∈ strip 0.4 →
    Sheet F p (slender m) m
  repeats : Repeats F
  inj {p q : AsymptoticVector3} : p ∈ strip 1 → q ∈
    strip 1 → F p = F q → Same p q

theorem reel [Play.Laws] {D : LaunchDepth.Deck} {W ε r} (law : D.Law W ε)
    (hr : ‖r‖ = 1) {s : HSpot} (hs : D.s.fits s.depth) (t) :
    Reel (fun p => (D.play r 0 s).f t (r • ring p)) ‖D.s.len s.depth‖ where
  fast := D.s.norm_len_ge hs
  repeats := fun k hk p => by simp only [ring_repeats k hk p]
  inj hp hq h := by
    have e := (((law.playback hr).good 0 hs).at' _ (mem_univ t)).left.injective h
    have nr : r ≠ 0 := norm_pos_iff.mp (by rw [hr]; exact one_pos)
    exact (ring_eq (strip_subset_rim hp)
      (strip_subset_rim hq)).mp
      (smul_right_injective _ nr e)
  sheet {p} hp := by
    constructor; intro q c
    have hq := wider hp c.1
    obtain ⟨_, twin⟩ := law.twin
    have nr : r ≠ 0 := norm_pos_iff.mp (by rw [hr]; exact one_pos)
    let l := s.anc
    have dep : l.length = s.depth := LaunchDepth.Deck.anc_length s
    have hl : D.s.fits l.length := dep.symm ▸ hs
    let f y := shift (D.s.off l) (D.s.fold l y)
    have h := translated
      (box_fold (twin.law.good hl) (mem_univ _)
        (hor_of_strip (by simp) hq)) (D.s.off l)
    have dg : (D.s.fold l).g (q 2) = D.s.len s.depth := by
      simp [dep]
    rw [dg] at h
    have rim : f q ∈ rim := strip_subset_rim
      (shift_mem_strip _ (twin.law.fold_strip hl (by norm_num) le_rfl hq))
    have scale := LaunchDepth.Deck.norm_size hr hs
    have b := (h.post (box_ring rim)).post (box_scale scale _)
    have e : (D.play r 0 s).f t = (D.edge r 0 s).f t ∘ D.anchor r 0 l := rfl
    have good := law.edge hr 0 hs
    have sm : ‖D.size r s • ring (f q)‖ ≤ 1 := by
      rw [norm_smul, scale, one_mul]
      exact (ring_jet _).norm
    refine (b.post ((good.at' t trivial).core_box good.time_pos.le sm)).congr ?_
    intro y cy
    have a := law.anchor_room nr 0 hl false (wider hp (c.trans cy).1)
    rw [e, Function.comp_apply]
    simp [room, dep] at a
    rw [a]
    rfl

/-! ## Nontrivial probes on a frame -/

variable [Params]

abbrev posn (w : Root) (δ : 𝓡)
    (x : AsymptoticVector3) := shift δ (w.final x)

structure LoopFrame (w : Root) (R : ℝ) (b : Base)
    (F : AsymptoticVector3 → AsymptoticVector3) (m : ℝ)
    (a : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop extends Occupied w R b, Reel F m where
  shallow : m ≤ dn 1e-10
  place {δ x} : δ ∈ phases → x ∈ (b.tube w.final).space →
    a δ x = O2.rotate (-δ) (F (posn w δ x))

variable {w : Root} {R : ℝ} {b : Base}
  {F : AsymptoticVector3 → AsymptoticVector3} {m : ℝ}
variable {a : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
local notation "T" => b.tube w.final
variable {x y : AsymptoticVector3} {z : 𝓡}

namespace LoopFrame

variable (f : LoopFrame w R b F m a)
include f

theorem in_strip (hx : x ∈ (T).space) : posn w δ x ∈ strip 0.4 :=
  shift_mem_strip _ (f.law.image (f.toOccupied.cylinder_mem hx))

theorem box (hx : x ∈ (T).space) :
    Asymptotic.Wind.Box F (posn w δ x) (slender m) m :=
  (f.sheet (f.in_strip hx)).near close_self

theorem dist (hδ : δ ∈ phases) (hx : x ∈ (T).space) (hy : y ∈ (T).space) :
    ‖a δ x - a δ y‖ = ‖F (posn w δ x) - F (posn w δ y)‖ := by
  simp [f.place hδ hx, f.place hδ hy, ← map_sub]

variable [FarApart]

-- Phase and twist fit a common pattern. Around by z, change phase from
-- δ to γ. The changes are small provided γ - δ cancels z (up to twitch).

variable {γ : 𝓡}

omit f in
lemma spin (hz : ‖z‖ < 1) (hd : ‖z + d‖ < twitch) : ‖d‖ < 1 := by
  rw [← add_sub_cancel_left z d]
  exact um_sub_lt (hd.trans (by trop [])) hz

lemma jog (hx : x ∈ (T).space) (hz : ‖z‖ < 1) (h : ‖z + (γ - δ)‖ < twitch) :
    let u := posn w γ ((T).around z x) - posn w δ x
    Nudge (slender m) m u ∧ u 2 = z + (γ - δ) := by
  rw [posn, posn, shift, shift, add_sub_add_comm, ← mk3_sub, sub_self]
  intro u
  have e : u 2 = z + (γ - δ) := by
    simp [u, b.around, f.finalFold.good.f_delta (axial_box hx.1) hz]
  refine ⟨⟨um_add_lt ((f.ax f.last hx).small (f.around_close f.last hx hz))
    (by simpa using spin hz h), ?_⟩, e⟩
  rw [e]
  trop [h, f.shallow, f.fast]

lemma pair (hδ : δ ∈ phases) (hx : x ∈ (T).space) (hy : y ∈ (T).space)
    (hz : ‖z‖ < 1) (h : ‖z + (γ - δ)‖ < twitch) :
    ‖a γ ((T).around z x) - a γ ((T).around z y)‖ = ‖a δ x - a δ y‖ := by
  have hg := mem_phases_of_near hδ (spin hz h).le
  rw [f.dist hδ hx hy, f.dist hg (f.around_mem hx hz) (f.around_mem hy hz)]
  have u := f.jog hx hz h
  have v := f.jog hy hz h
  have e := (f.sheet (f.in_strip hy)).pair_periodic (f.sheet (f.in_strip hx)) f.repeats
    (fun _ c => f.inj (widen (f.in_strip hx)) (wider (f.in_strip hy) c.1))
    v.1 u.1 (u.2.trans v.2.symm) (by
      intro k hk
      rw [shift, add_right_comm, add_sub_cancel, add_sub_cancel]
      unfold posn shift
      rw [add_right_comm _ _ (mk3 0 k), add_right_comm _ (mk3 0 δ) (mk3 0 k),
        add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      exact f.deck_iso f.last hx hy hz k hk)
  simpa only [add_sub_cancel] using e

lemma disc (hδ : δ ∈ phases) (hx : x ∈ (T).space) {g s : 𝓡 → 𝓡}
    (dg : Disc g) (ds : Disc (fun z => w.final ((T).around (s z) x)))
    (hs : ∀ z, ‖z‖ < 1 → ‖s z‖ < 1)
    (h : ∀ z, ‖z‖ < 1 → ‖s z + (g z - δ)‖ < twitch) :
    Disc (fun z => a (g z) ((T).around (s z) x)) := by
  have hg z hz := mem_phases_of_near hδ (spin (hs z hz) (h z hz)).le
  have tile := f.box (δ := δ) hx
  refine (Disc.rotate dg.neg (tile.disc (ds.add (Disc.mk3 (Disc.const 0) dg)) ?_)
    (fun _ hz => by rw [neg_sub_neg]; exact um_sub (hg 0 (by simp)) (hg _ hz))).congr
      (fun _ hz => (f.place (hg _ hz) (f.around_mem hx (hs _ hz))).symm)
  intro z hz
  change Close _ (posn w (g z) ((T).around (s z) x)) m
  simpa only [add_sub_cancel] using
    (f.jog hx (hs z hz) (h z hz)).1.close (p := posn w δ x) tile.slow

theorem snap : Snapshot T a (fun x => m * ‖w.final.g (x 2)‖) where
  stable hx c := by rw [Root.final, (f.toOccupied.snap_node f.toCastle.last).stable hx c]
  bound _ := (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left f.shallow (norm_nonneg _))
  box {δ x} hδ hx := by
    rw [show slender (_ * _) = slender m * slender ‖w.final.g (x 2)‖ by trop []]
    exact (((f.box hx).comp (translated (f.toOccupied.ax f.toCastle.last hx) δ)).post
      (box_iso (O2.rotate (-δ)) (by simp) _)).congr
        (fun _ c => (f.place hδ (Tube.space_near hx c.1)).symm)
  phase_pair {δ d _ _} hδ hd hx hy := by
    simpa only [f.ready.around_zero hx, f.ready.around_zero hy] using
      f.pair hδ hx hy (γ := δ + d) (z := 0) (by simp) (by simpa)
  twist_pair hδ hz hx hy := f.pair hδ hx hy hz (by simp; trop [])
  twist_disc {δ _} hδ hx := f.disc hδ hx ((Disc.const δ).sub Disc.id) (f.folded_around f.last hx)
    (fun _ hz => hz) (fun _ _ => by simp; trop [])
  phase_disc {δ v _} hδ hv hx := by
    simpa only [f.ready.around_zero hx] using
      f.disc hδ hx (s := fun _ => 0) ((Disc.const δ).add (Disc.id.mul (.const v)))
        (.const _) (by simp) (fun z hz => by simp; trop [hz, hv])

end LoopFrame

/-- A shallow loop maintains a large stretch throughout the tube of an
occupied castle. -/
public theorem Occupied.loop_arena [FarApart] [Play.Laws] (c : Occupied w R b)
    {D : LaunchDepth.Deck} (law : D.Law aperture scoreErr) (hw : D.width = scoreTime)
    {P width} (loop : Loop w D P width) :
    Arena T (fun δ => castlePre w (P δ)) univ width ∧
      ∀ t u {x}, x ∈ (T).dom →
        dn 1e-20 ≤ (shot (fun δ => castlePre w (P δ)) t u).stretch x := by
  let Q δ := castlePre w (P δ)
  have g δ (hδ : δ ∈ phases) : (Q δ).Good aperture scoreErr width warpWidth univ :=
    ((loop.good hδ).pre c.pre).space (Real.exp_pos _) (by trop [])
  have fam : Play.Family Q (phases ×ˢ univ) :=
    Play.family_pre loop.family (c.pre.ni.comp NearlyInternalOn.id.snd (fun _ _ => trivial))
      (c.pre.ni_inv.comp NearlyInternalOn.id.snd (fun _ _ => trivial))
  suffices ∀ t, Scene T Q t ∧ ∀ u {x}, x ∈ (T).dom → dn 1e-20 ≤ (shot Q t u).stretch x from
    ⟨⟨g _, fam, fun _ => (this _).1⟩, fun t => (this t).2⟩
  intro t
  obtain ⟨s, v, hs, h, e⟩ := loop.image t
  have deck := law.playback c.size_norm
  have f : LoopFrame w R b _ _ (fun δ => (Q δ).f t) := {
    toOccupied := c
    toReel := reel law c.size_norm hs v
    shallow := h
    place := by
      intro δ x hδ hx
      change (P δ).f t (w.ambient w.n x) = _
      rw [e δ hδ, c.place c.toCastle.last hx, deck.conj δ hs]
      simp [Play.conj, posn, ← ring_rotate, O2.rotate, O2.proper_neg, Root.final] }
  have p := f.snap.picture c.ready (mem_univ t) g fam
  refine ⟨⟨?_, fun h => p.good h⟩, ?_⟩
  · intro δ hδ x
    change PullBound ((P δ).f t ∘ castleMap w) x _ _
    rw [e δ hδ]
    have k := deck.good δ hs
    rw [hw] at k
    exact c.toCastle.shallow_pull le_rfl (by trop [h, f.fast]) k v x
  · intro u x hx
    exact ((c.finalFold.high hx.2.1).trans
      (le_mul_of_one_le_left (norm_nonneg _) f.fast)).trans_eq
        (p.stretch hx.1 hx.2 u).symm

/-! ## The dive

At the end of one regular step, physical lengths in either horizontal
direction have shrunk by a large factor. This is a statement on
`clen`, not just the sharp norm.
-/

section

omit [Params]

theorem strip_range (hp : p ∈ strip 1) : 1 + p 1 / cpi ∈ Icc ((1 : 𝓡) / 2) 2 := by
  have h := fixed_le.mpr Real.two_le_pi
  rw [show fixed (2 : ℝ) = 2 from fixed_natCast 2] at h
  change 2 ≤ cpi at h
  have t : |p 1 / cpi| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos cpi_pos]
    exact div_le_div₀ zero_le_one hp.2 zero_lt_two h
  obtain ⟨a, b⟩ := abs_le.mp t
  exact ⟨(le_trans (by norm_num) (add_le_add_right a 1)),
    (add_le_add_right b 1).trans (by norm_num)⟩

theorem ring_gap (hp : p ∈ strip 1)
    (hq : q ∈ strip 1) (v : AsymptoticVector2) :
    clen (dirDerivWithin univ (inj2 v) ring q) ≤ 2 *
      clen (dirDerivWithin univ (inj2 v) ring p) := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (by norm_num) (clen_nonneg _))
  rw [mul_pow, sq_clen, sq_clen, ring_hor_dot (strip_subset_rim hp),
    ring_hor_dot (strip_subset_rim hq), mul_add]
  refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)) ?_
  have sp := strip_range hp
  have sq := strip_range hq
  rw [← mul_div_assoc, div_le_div_iff₀ (lt_of_lt_of_le (by norm_num) sq.1)
    (lt_of_lt_of_le (by norm_num) sp.1), mul_right_comm, mul_comm (_ ^ 2 * _) _]
  refine mul_le_mul_of_nonneg_left (sp.2.trans ?_) (sq_nonneg _)
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left sq.1 (sq_nonneg _))

theorem tiny_factor (s : Single) : |s.size 1 * s.wid 1| ≤ 1 / 200 := by
  have big : (40000 : 𝓡) ≤ s.len 1 := by
    rw [s.len_one]
    simpa using s.m_small.poly.colNat_mono (s.m_big 40000)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
  rw [sq_abs, div_pow, one_pow, le_div_iff₀ (by norm_num : (0 : 𝓡) < 200 ^ 2)]
  calc
    _ ≤ (s.size 1 * s.wid 1) ^ 2 * (s.size 1 * s.len 1) :=
      mul_le_mul_of_nonneg_left
        ((le_trans (by norm_num) big).trans
          (le_mul_of_one_le_left (s.len_pos s.fits_one).le (s.size_ge s.fits_one)))
        (sq_nonneg _)
    _ = s.size 1 ^ 3 * s.wid 1 ^ 2 * s.len 1 := by ring
    _ = 1 := s.det_pow s.fits_one

end

open Filter

omit [Params] in
theorem fold_cd {G : Fold} {Z} (good : G.Good Z) (x v) :
    HasRegularDerivAlongAt x (inj2 v) G (inj2 (G.h (x 2) • v)) :=
  ⟨good.reg.regAt univ_mem, by rw [good.dirDerivWithin_horizontal x rfl, map_smul]⟩

theorem chart_length {A G : AsymptoticVector3 → AsymptoticVector3} {v j : AsymptoticVector3} {r : 𝓡}
    (hx : x ∈ (T).space) (e : ∀ y ∈ (T).space, A y = r • ring (G y))
    (g : HasRegularDerivAlongAt x v G j) :
    clen (dirDerivWithin univ v A x) = |r| * clen
      (dirDerivWithin univ j ring (G x)) := by
  rw [dirDerivWithin_congr_open (T).isOpen_space hx e,
    ((g.after ring (ring_regular.regAt univ_mem)).const_smul r).eqn,
      clen_smul]

abbrev child : Hyper (List Ang) := Hyper.pureList 0

omit [Params] in
theorem endpoint {D : LaunchDepth.Deck} {W ε} (law : D.Law W ε) (hp : p ∈ strip 1) :
    D.pulse.f 1 (ring p) = D.s.size 1 • ring (D.s.fold child p) := by
  obtain ⟨_, t⟩ := law.twin
  have e := t.recur (l := .nil) D.s.fits_zero 0 (ring p)
  simp [t.nil, rehearse, Single.tilt, Single.off_nil] at e
  rw [(law.pulse.after (t := 1) (by norm_num)).f, ← e]
  have h : D.twin.s.fits child.length := by simpa [child] using D.s.fits_one
  simpa [child, Single.off_single, room] using! t.room h false p hp

/-- A horizontal label tangent is physically short after the dive, compared
with its length before the dive (castle layout). -/
public theorem Occupied.shrinks (c : Occupied w R b)
    {D : LaunchDepth.Deck} (law : D.Law aperture scoreErr)
    (hx : x ∈ (T).space) (v) :
    clen (dirDerivWithin univ (inj2 v) ((castlePre w (D.pulse.conj 1 (castleSize w))).f 1) x) ≤
      clen (dirDerivWithin univ (inj2 v) (castleMap w) x) / 100 := by
  obtain ⟨_, t⟩ := law.twin
  let r := castleSize w
  let H := D.s.fold child
  let j := w.final.h (x 2) • v
  have start y (hy : y ∈ (T).space) : castleMap w y = r • ring (w.final y) :=
    c.place c.toCastle.last hy
  have image y (hy : y ∈ (T).space) : w.final y ∈ strip 1 :=
    widen (c.law.image (c.cylinder_mem hy))
  have finish y (hy : y ∈ (T).space) :
      (castlePre w (D.pulse.conj 1 (castleSize w))).f 1 y =
        (r * D.s.size 1) • ring (H (w.final y)) := by
    change (D.pulse.conj 1 r).f 1 (castleMap w y) = _
    have nr : r ≠ 0 := c.size_pos.ne'
    simp [start _ hy, Play.conj, nr, endpoint law (image y hy), smul_smul, H]
  have h : D.s.fits child.length := by simpa [child] using D.s.fits_one
  have g : HasRegularDerivAlongAt x (inj2 v) w.final (inj2 j) := fold_cd (c.law.good c.last) x v
  have g' : HasRegularDerivAlongAt x (inj2 v) (fun y => H (w.final y)) (D.s.wid 1 • inj2 j) :=
    ((fold_cd (t.law.good h) _ j).comp g).of_eq (by simp [Single.fold])
  rw [chart_length hx start g, chart_length hx (G := fun y => H (w.final y)) finish g',
    dirDerivWithin_smul_dir, clen_smul, abs_mul,
      mul_assoc, ← mul_assoc |D.s.size 1|, ← abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have q : H (w.final x) ∈ strip 1 :=
    t.law.fold_strip h (by norm_num) le_rfl (image x hx)
  refine (mul_le_mul (tiny_factor D.s) (ring_gap (image x hx) q j)
    (clen_nonneg _) (by norm_num)).trans_eq ?_
  rw [← mul_assoc, div_eq_inv_mul, div_eq_inv_mul]; norm_num

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
