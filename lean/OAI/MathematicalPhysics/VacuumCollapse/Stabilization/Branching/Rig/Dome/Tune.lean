module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.FourierAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Quill
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Regular sums and weak arrays

We track support, echo and continuity of families, including for
expressions such as the reduced gravity residuals of individual
pulses. Then we sum the regularity estimates needed for placement:
wide control through `protect` in the strong case; `WoolOne` in
the weak case. (These are all before any delay.)

Finally the weak interaction estimate; we conclude the weak arrays.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.Render SmoothBranching.EAlg _root_.Filter
open SmoothBranching.Cyl hiding back
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology _root_.ContDiff

sb_fix_matrix

local macro:max "H" : term => `(Ten ℝ)
local macro:max "X" : term => `(V 4)

/-! ## Continuity -/

variable {x : Hy X} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {I : Type*} [TopologicalSpace I] {p : Hy I} {K : Hy (Set I)}

lemma arrives_pi {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ι : Type} [Fintype ι] {z : Hy D} {f : Hy (I → D → ι → E)}
    (h : ∀ i, Arrives K (fun t y => f t y i) p z) :
    Arrives K f p z := by
  intro n
  unfold Arrives Ev at h
  filter_upwards [eventually_all.mpr (fun i => h i n)] with _ h
  exact .pi h

section
variable (hx : Ev (x ≠ 0))
  {f : Hy (I → X → E)} (hf : Arrives K f p x)
include hf

lemma arrives_pd (i : Fin 4) :
    Arrives K (fun t => pd i (f t)) p x :=
  hf.fderiv.clm_apply (.constant _)

include hx

lemma arrives_puncture : Arrives K (fun t => puncture (f t)) p x := by
  intro n
  filter_upwards [hf n, hx] with _ hf hx
  apply hf.congr
  · exact (tendsto_snd.eventually (eventually_ne_nhds hx)).mono fun _ e => (puncture_eq _ e).symm
  · exact (eventually_ne_nhds hx).mono fun _ e => (puncture_eq _ e).symm

omit hf in
lemma arrives_rad : Arrives K (fun _ => rad) p x :=
  .fixed fun _ => hx.mono contDiffAt_rad

lemma arrives_rj1 : Arrives K (fun t => rj1 (f t)) p x :=
  hf.prodMk (arrives_pi fun i => (arrives_rad hx).smul (arrives_pd hf i))

lemma arrives_rj2 : Arrives K (fun t => rj2 (f t)) p x := by
  have hr := arrives_rad (K := K) (p := p) hx
  have hq : Arrives K (fun _ y => rad y ^ 2) p x := by
    simp only [pow_two]; exact hr.mul hr
  exact (arrives_rj1 hx hf).prodMk (arrives_pi fun i => arrives_pi fun j =>
    hq.smul (arrives_pd (arrives_pd hf j) i))

omit hf
attribute [local irreducible] Gravity.cJet Gravity.zJet quadJet ein

variable {g h : Hy (I → Fabric)} {b : Hy (I → BlockField)}
  (hg : Arrives K g p x) (hn : Ev ((mat (g p x)).det ≠ 0))

lemma arrives_C (hb : Arrives K b p x) (hh : Arrives K h p x) :
    Arrives K (fun t => gaugeC (b t) (h t)) p x := by
  unfold gaugeC
  exact arrives_puncture hx (((arrives_rj1 hx hb).prodMk (arrives_rj1 hx hh)).post
    (a := fun z => Gravity.cJet z.1 z.2) fun _ =>
      .of_forall (by intro; apply Gravity.cJet_cd; exact contDiffAt_fst; exact contDiffAt_snd))

lemma arrives_Z {u : Hy (I → VField)}
    (hb : Arrives K b p x) (hu : Arrives K u p x) :
    Arrives K (fun t => gaugeZ (b t) (u t)) p x := by
  have hd : Arrives K (fun _ => dir) p x :=
    .fixed fun _ => hx.mono contDiffAt_dir
  unfold gaugeZ
  exact arrives_puncture hx ((hd.prodMk (hb.prodMk (arrives_rj1 hx hu))).post
    (a := fun z => Gravity.zJet z.1 z.2.1 z.2.2) fun _ =>
      .of_forall (by
        intro; apply Gravity.zJet_cd
        · exact contDiffAt_fst
        · exact contDiffAt_snd.fst
        · exact contDiffAt_snd.snd))

include hg hn

lemma arrives_grav : Arrives K (fun t => grav (g t)) p x := by
  unfold grav
  exact arrives_puncture hx ((arrives_rj2 hx hg).post (a := ein 0)
    fun _ => hn.mono (by intro _ h; apply Slot.ein_smooth; exact h))

lemma arrives_gravLin (hh : Arrives K h p x) :
    Arrives K (fun t => gravLin (g t) (h t)) p x := by
  unfold gravLin
  refine arrives_puncture hx (((arrives_rj2 hx hg).post (a := fderiv ℝ (ein 0))
    (fun _ => hn.mono ?_)).clm_apply (arrives_rj2 hx hh))
  intro _ hn
  exact Gravity.ein_fderiv_cd contDiffAt_id hn

lemma arrives_quad (hh : Arrives K h p x) :
    Arrives K (fun t => quad (g t) (h t)) p x := by
  unfold quad
  refine arrives_puncture hx (((arrives_rj2 hx hg).prodMk (arrives_rj2 hx hh)).post
    (a := fun z => quadJet z.1 z.2) fun _ => hn.mono ?_)
  intro _ hn
  apply quadJet_cd
  · exact contDiffAt_fst
  · exact contDiffAt_snd
  · exact hn

end

end

variable {p : Hy Param}

/-! ## Locality and echo -/

section
variable {x : X} {h : Fabric}

lemma off_C (b : BlockField) (e : h =ᶠ[𝓝 x] 0) :
    gaugeC b h =ᶠ[𝓝 x] 0 :=
  e.eventuallyEq_nhds.mono fun _ ey => by
    rw [gaugeC_congr .rfl ey, (gaugeC_linear _).zero]

lemma off_ZC (b : BlockField) (e : h =ᶠ[𝓝 x] 0) :
    gaugeZ b (gaugeC b h) x = 0 := by
  rw [gaugeZ_congr .rfl (off_C b e), (gaugeZ_linear _).zero]; rfl

lemma off_F (g : Fabric) (Y : VField) (e : h =ᶠ[𝓝 x] 0) :
    F g Y h x = 0 := by
  have w : g + h =ᶠ[𝓝 x] g := by simpa only [add_zero] using (EventuallyEq.refl _ g).add e
  rw [F, Pi.add_apply, Pi.sub_apply, grav_congr w, sub_self, zero_add, off_ZC _ e]

lemma off_P (g : Fabric) (Y : VField) (e : h =ᶠ[𝓝 x] 0) :
    P g Y h x = 0 := by
  rw [P, Pi.add_apply, gravLin_congr .rfl e, (gravLin_linear _).zero,
    Pi.zero_apply, zero_add, off_ZC _ e]

lemma off_quad (g : Fabric) (e : h =ᶠ[𝓝 x] 0) :
    quad g h x = 0 := by
  by_cases hx : x = 0
  · simp [quad, hx, puncture]
  rw [quad_eq _ _ hx, rj2_congr e, rj2_linear.zero, Pi.zero_apply,
    quadJet, map_zero, smul_zero]

lemma quad_dilate {a : ℝ} (ha : 0 < a) (g h : Fabric) :
    quad (dilate a g) (dilate a h) = dilate a (quad g h) := by
  funext x
  change _ = quad g h (a • x)
  by_cases hx : x = 0
  · simp [quad, hx, puncture]
  rw [quad_eq _ _ hx, quad_eq _ _ (smul_ne_zero ha.ne' hx),
    rj2_dilate ha.le, rj2_dilate ha.le]
  rfl

variable {p : ℕ} {g : Fabric} {Y : VField}

omit [NormedSpace ℝ E] in
lemma OnBeat.add {f g : Fans E} (hf : OnBeat p f) (hg : OnBeat p g) :
    OnBeat p (fun i => f i + g i) := by
  intro i x
  dsimp only
  rw [Pi.add_apply, Pi.add_apply, hf, hg]

lemma OnBeat.amplify {f : Fans E} (hf : OnBeat p f) (c : ℕ → ℝ) :
    OnBeat p (fun i => c i.1 • f i) := by
  intro i x
  dsimp only
  rw [Pi.smul_apply, Pi.smul_apply, hf]; rfl

variable {f : Fans H} (hf : OnBeat p f) (hg : Echo p g)
  (hb : Echo p (panel g Y))
include hf hg hb

lemma OnBeat.parts :
    OnBeat p (fun i => F g Y (f i)) ∧ OnBeat p (fun i => P g Y (f i)) ∧
    OnBeat p (fun i => quad g (f i)) := by
  let a := (2 : ℝ) ^ (p : ℤ)
  have ha : 0 < a := by unfold a; positivity
  have eg : dilate a g = g := funext hg
  have ef (i) : dilate a (f (bump i)) = f i := funext (hf i)
  have eb : dilate a (panel g Y) = panel g Y := funext hb
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · dsimp only
    apply congrFun (f := dilate a (F g Y (f (bump i))))
    unfold F
    rw [map_add, map_sub, ← grav_dilate ha, ← grav_dilate ha,
      ← gaugeZ_dilate ha, ← gaugeC_dilate ha, map_add, eb, eg, ef]
  · dsimp only
    apply congrFun (f := dilate a (P g Y (f (bump i))))
    unfold P
    rw [map_add, ← gravLin_dilate ha, ← gaugeZ_dilate ha, ← gaugeC_dilate ha, eb, eg, ef]
  · apply congrFun (f := dilate a (quad g (f (bump i))))
    rw [← quad_dilate ha, eg, ef]

end

variable [Zoom] [Depth] [Bench]
  {d : Hy Kit} {i : Hy Lift} {k : Hy Keys} {s : Hy Suite}

lemma Plays.local_op {G : Type} [Zero G] {f : Hy (Fans H)} (hf : Plays d f)
    (L : Hy (Fabric → X → G))
    (hl : ∀ [UIdx] h x, h =ᶠ[𝓝 x] 0 → L h x = 0) :
    Plays d (fun i => L (f i)) :=
  hf.mono fun g i x hx => (EventuallyEq.eventuallyEq_nhds (g i x hx)).mono fun _ => hl _ _

namespace Choir

variable (c : Choir d k s)
include c

lemma beat_weak : Ev (OnBeat period (weakField d s)) := by
  filter_upwards [c.singer.voice₁.beat, c.singer.voice₂.beat] with _ a b
  exact (a.amplify (amp d)).add (b.amplify (fun i => amp d i ^ 2))

lemma beat_weakF : Ev (OnBeat period (weakF d s)) := by
  filter_upwards [c.singer.voice₁.beat, c.singer.voice₂.beat, c.hd.echo, c.hd.block_good]
    with _ a b g h
  obtain ⟨_, t, r⟩ := a.parts g h.1
  exact (t.amplify (amp d)).add (((b.parts g h.1).2.1.add r).amplify (fun i => amp d i ^ 2))

lemma beat_strongF : Ev (OnBeat period (strongF d s)) := by
  filter_upwards [c.singer.voice.beat, c.hd.echo, c.hd.block_good]
    with _ a g h using (a.parts g h.1).1

variable [Early] [Slow] [Brief]

lemma plays_strongF : Plays d (strongF d s) :=
  c.plays.local_op (F d.g (pole d)) (fun _ _ => off_F _ _)

lemma plays_weakF : Plays d (weakF d s) :=
  ((c.plays₁.local_op (P d.g (pole d)) (fun _ _ => off_P _ _)).amplify (fun i => amp d i.1)).add
    (((c.plays₂.local_op (P d.g (pole d)) (fun _ _ => off_P _ _)).add
      (c.plays₁.local_op (quad d.g) (fun _ _ => off_quad _))).amplify
        (fun i => amp d i.1 ^ 2))

lemma zero_weak : Ev (d.zero → weakField d s = 0 ∧ weakF d s = 0) := by
  filter_upwards [amp_zero d, c.plays_weak.point, c.plays_weakF.point] with _ hz f g h
  constructor
  · funext i y
    by_cases hi : d.has i
    · simp [weakField, hz h i hi]
    · exact f i y (fun e => hi e.1)
  · funext i y
    by_cases hi : d.has i
    · simp [weakF, hz h i hi]
    · exact g i y (fun e => hi e.1)

lemma zero_strongF (hw : weak = false) : Ev (d.zero → strongF d s = 0) := by
  filter_upwards [c.silent hw] with _ hz h
  funext i y
  exact off_F _ _ (by rw [(hz h).1]; exact .rfl)

end Choir

lemma Choir.single_safe [Early] [Slow] [Brief] (c : Choir d k s) (hw : weak = false)
    (hx : Ev (x ≠ 0)) (i : Hy Lift) :
    Ev (Slot.Safe (Slot.background d x, s.h i x)) := by
  obtain ⟨z, g, h⟩ := Slot.halo c.hd.toPost mac_subp (boost_meter hx)
  exact ((h.small ((c.raw_mold hw).size_slot c.venue i x)
    (by ugrow [b_tick])).safe g).at_zero

/-! ## Raw carols -/

/-- Sweep with input singles (`Choir`s). -/
structure Tour (a : Hy Lot) (S : Hy Songs) : Prop where
  sweep : Sweep a
  songs : Singly a S

variable {a : Hy Lot} {song : Hy Songs}

/-- For the slots outside `a.slots` rely on support for continuity. -/
lemma carols_of_arrives {G : Hy (Param → Fans E)}
    (ha : Sweep a)
    (hp : ∀ {t : Hy Param}, Ev (t ∈ a.K) → Plays (a.d t) (G t))
    (hb : ∀ {t : Hy Param}, Ev (t ∈ a.K) → Ev (OnBeat period (G t)))
    (hg : ∀ {t : Hy Param} {i : Hy Lift} {x : Hy X}, Ev (t ∈ a.K) → Ev (i.1 ∈ a.slots) →
      Ev (x ≠ 0) → Arrives a.K (fun u => G u i) t x) :
    Carols a G where
  plays := hp
  beat := hb
  tracks n := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    by_cases hi : Ev (i.1 ∈ a.slots)
    · exact hg ht hi hx n
    have hz : Ev (∀ u ∈ a.K, G u i = 0) := by
      refine ev_forall.mpr fun _ => ev_imp.mpr fun hu => (hp hu).absent ?_
      exact ev_not.mpr (fun hh => hi ((ha.has_iff hu).mp hh))
    filter_upwards [hz, ht] with _ h ht
    apply (tendsCAt_fixed (c := (0 : E))).congr
    · exact (tendsto_fst.eventually self_mem_nhdsWithin).mono fun z hz =>
        congrFun (h z.1 hz).symm _
    · exact EventuallyEq.of_eq (h t ht).symm

omit [Zoom] [Depth] [Bench] in
lemma arrives_tracks {g : Hy (Param → X → E)}
    (hg : ∀ n, Ev (Tracks n a.K g)) (hp : Ev (p ∈ a.K)) (hx : Ev (x ≠ 0)) :
    Arrives a.K g p x := by
  intro n
  filter_upwards [hg n, hp, hx] with _ h hp hx using h p hp x hx

namespace Tour

variable (m : Tour a song)
include m

lemma choir (hp : Ev (p ∈ a.K)) :
    Choir (a.d p) song.k (song.row p) :=
  ⟨m.sweep.spot hp, m.songs.row hp⟩

lemma amp_continuous {j : Hy ℕ} (hj : Ev (j ∈ a.slots)) :
    Ev (ContinuousOn (fun t => amp (a.d t) j) a.K) := by
  filter_upwards [m.sweep.steady 0, hj] with _ h hj
  have g := h.amp _ hj
  cases hw : weak
  · simpa only [amp, hw, Bool.false_eq_true, ↓reduceIte, Kit.strongAmp] using!
      (continuousOn_const (c:=√b)).mul g
  · let c := if j ∈ a.tiny then r ^ (1.463 : ℝ) else √r
    apply ((continuousOn_const (c := c)).mul g).congr
    intro t ht
    simp only [amp, hw, ↓reduceIte, Kit.weakAmp, h.tiny t ht]; rfl

section

variable (hp : Ev (p ∈ a.K)) (hx : Ev (x ≠ 0))
include hp hx

lemma det : Ev ((mat ((a.d p).g x)).det ≠ 0) :=
  ((m.sweep.spot hp).good.and hx).mono fun h => det_ne_of_good h.1 h.2

lemma arrives_g : Arrives a.K (fun t => (a.d t).g) p x :=
  arrives_tracks (fun n => (m.sweep.steady n).mono fun h => h.g) hp hx

lemma arrives_panel : Arrives a.K (fun t => panelField (a.d t)) p x :=
  arrives_tracks m.sweep.blocks hp hx

lemma arrives₁ (i : Hy Lift) : Arrives a.K (fun t => (song.row t).h₁ i) p x :=
  arrives_tracks (fun n => (m.songs.tracks₁ n).mono fun h => h _) hp hx

lemma arrives₂ (i : Hy Lift) : Arrives a.K (fun t => (song.row t).h₂ i) p x :=
  arrives_tracks (fun n => (m.songs.tracks₂ n).mono fun h => h _) hp hx

lemma arrives (i : Hy Lift) : Arrives a.K (fun t => (song.row t).h i) p x :=
  arrives_tracks (fun n => (m.songs.tracks n).mono fun h => h _) hp hx

lemma arrives_P {h : Hy (Param → Fabric)} (hh : Arrives a.K h p x) :
    Arrives a.K (fun t => P (a.d t).g (pole (a.d t)) (h t)) p x := by
  unfold P
  let hb := m.arrives_panel hp hx
  exact (arrives_gravLin hx (m.arrives_g hp hx) (m.det hp hx) hh).add
    (arrives_Z hx hb (arrives_C hx hb hh))

omit hx in
lemma arrives_mix {f g : Hy (Param → Fabric)}
    (hi : Ev (i.1 ∈ a.slots)) (hf : Arrives a.K f p x) (hg : Arrives a.K g p x) :
    Arrives a.K (fun t => amp (a.d t) i.1 • f t + amp (a.d t) i.1 ^ 2 • g t) p x := by
  have h : Arrives a.K (fun t _ => amp (a.d t) i.1) p x :=
    .const (((m.amp_continuous hi).and hp).mono fun h => h.1 _ h.2)
  simp only [pow_two]
  exact (h.smul hf).add ((h.mul h).smul hg)

end

variable [Early] [Slow] [Brief]

lemma weak_carols : Carols a (fun t => weakField (a.d t) (song.row t)) :=
  carols_of_arrives m.sweep (fun hp => (m.choir hp).plays_weak)
    (fun hp => (m.choir hp).beat_weak) (fun hp hi hx =>
      m.arrives_mix hp hi (m.arrives₁ hp hx _) (m.arrives₂ hp hx _))

lemma weakF_carols : Carols a (fun t => weakF (a.d t) (song.row t)) := by
  apply carols_of_arrives m.sweep (fun hp => (m.choir hp).plays_weakF)
    (fun hp => (m.choir hp).beat_weakF)
  intro p i x hp hi hx
  have h₁ := m.arrives₁ hp hx i
  exact m.arrives_mix hp hi (m.arrives_P hp hx h₁)
    ((m.arrives_P hp hx (m.arrives₂ hp hx i)).add
      (arrives_quad hx (m.arrives_g hp hx) (m.det hp hx) h₁))

lemma raw_carols : Carols a (fun t => (song.row t).h) :=
  ⟨fun hp => (m.choir hp).plays, fun hp => (m.choir hp).singer.voice.beat, m.songs.tracks⟩

lemma dye_carols : Carols a (fun t => (song.row t).dye) :=
  ⟨fun hp => (m.choir hp).color, fun hp => (m.choir hp).singer.color.beat, m.songs.tracks_dye⟩

lemma strongF_carols (hw : weak = false) :
    Carols a (fun t => strongF (a.d t) (song.row t)) := by
  apply carols_of_arrives m.sweep (fun hp => (m.choir hp).plays_strongF)
    (fun hp => (m.choir hp).beat_strongF)
  intro p i x hp hi hx
  have hg := m.arrives_g hp hx
  have hh := m.arrives hp hx i
  have hb := m.arrives_panel hp hx
  have hgh : Arrives a.K (fun t => grav ((a.d t).g + (song.row t).h i)) p x :=
    arrives_grav hx (hg.add hh) (((m.choir hp).single_safe hw hx i).mono fun h => h.2.1)
  unfold strongF F
  exact (hgh.sub (arrives_grav hx hg (m.det hp hx))).add
    (arrives_Z hx hb (arrives_C hx hb hh))

end Tour

/-! ## Regular estimates -/

variable {A : Hy ℝ}

lemma Sight.holds (p : Sight d i x) {P : Hy (X → Prop)} (h : Ev (P x)) :
    Ev (P ((chart d i).ψ (back d i x))) := by
  filter_upwards [p.right, h] with _ e h
  rwa [e]

lemma Sight.low (p : Sight d i x) (hl : Ev (lat x ≤ protect)) :
    Ev (lat ((chart d i).ψ (back d i x)) ≤ protect) :=
  p.holds (P := fun y => lat y ≤ protect) hl

lemma Sight.band (p : Sight d i x) (hl : Ev (lat x ∈ Set.Icc cap protect)) :
    Ev (lat ((chart d i).ψ (back d i x)) ∈ Set.Icc cap protect) :=
  p.holds (P := fun y => lat y ∈ Set.Icc cap protect) hl

lemma Sight.wide_here (p : Sight d i x) {f : Hy (X → E)}
    (h : wide A f ((chart d i).ψ (back d i x))) :
    Solo subp A (rad x) f x := by
  let z : Hy X := (chart d i).ψ (back d i x)
  apply AllJetAt.congr (show Solo subp A (rad z) f z from h)
  filter_upwards [p.right] with _ e
  change z = x at e
  rw [e]

namespace Choir

variable (c : Choir d k s) (hw : weak = false)
include c hw

lemma regular_at (p : Sight d i x) (hl : Ev (lat x ≤ protect)) :
    Solo subp (b * r) (rad x) (strongF d s i) x :=
  p.wide_here ((c.tone p).full_F hw (p.low hl))

lemma dye_at (p : Sight d i x) :
    Solo subp (b * r) (rad x) (s.dye i) x :=
  p.wide_here ((c.tone p).dye hw)

variable [Early] [Slow] [Brief]

lemma color_gain (p : Sight d i x) (hl : Ev (lat x ∈ Set.Icc cap protect)) :
    AtScale subp x (thin d i x) (r ^ 2)
      (fun _ => C d.g (pole d) (s.h i) - s.dye i) :=
  p.fetched ((c.tone p).full_C hw (p.band hl))

private lemma regular_sum {g : Hy (Fans E)} (hg : Plays d g) (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Sight d i x → Solo subp (b * r) (rad x) (g i) x) :
    Optic.RawJet subp r 1 (chorus g) x := by
  change Solo subp r (1 * rad x) _ x
  simp only [one_mul]
  apply solo_mono (hg.solo c.venue hx le_rfl (fun i hi => h i (c.venue.sight hi)))
  simp only [countCost, hw, Bool.false_eq_true, ↓reduceIte]
  ugrow []

lemma regular (hx : Ev (x ≠ 0)) (hl : Ev (lat x ≤ protect)) :
    Optic.RawJet subp r 1 (chorus (strongF d s)) x :=
  c.regular_sum hw c.plays_strongF hx fun _ p => c.regular_at hw p hl

lemma dye (hx : Ev (x ≠ 0)) : Optic.RawJet subp r 1 (chorus s.dye) x :=
  c.regular_sum hw c.color hx fun _ p => c.dye_at hw p

end Choir

variable [Early] [Slow] [Brief]

lemma Mold.cd {f : Hy (Fans H)} (hf : Mold d A f) (hd : Venue d)
    (n : ℕ) (i : Hy Lift) :
    Ev (IsCd n (f i)) := by
  have g : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ n (f i) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (hf.size_slot hd i x).solo.cd (boost_meter (β := subp) hx).nz n
  filter_upwards [hf.support.origin, g] with _ h g
  exact ⟨h i, fun hx => g _ hx⟩

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma mix_linear {G : Type} [AddCommGroup G] [Module ℝ G]
    {L : Fabric → G} {n : ℕ∞ω} (h : Gravity.Linear n L) {f g : Fabric}
    (hf : IsCd n f) (hg : IsCd n g) (a b : ℝ) :
    L (a • f + b • g) = a • L f + b • L g := by
  rw [h.add (hf.const_smul _) (hg.const_smul _), h.smul, h.smul]

lemma wool_sum (hd : Venue d) {f : Hy (X → E)} (g : Hy (Fans E))
    (e : Here x (fun _ y => f y = ∑ i ∈ roster d x, g i y))
    (h : ∀ i : Hy Lift, Ev (View d i x) →
      AtScale subp x (thin d i x) (A / age d i x) (fun _ => g i)) :
    WoolOne d A f x := by
  suffices j : AtScale poly x r (A * wool d x) (fun _ => rj1 f) from
    ⟨j.fst.solo, fun i => (j.snd.apply i).solo⟩
  have hh (i : Hy Lift) (hi : Ev (View d i x)) :
      AtScale poly x r (A * wool d x) (fun _ => rj1 (g i)) :=
    let p := hd.sight hi
    ((p.thin_boost le_rfl (p.thinMeter.rj1 (h i hi))).mono (by ugrow [hd.pays_wool hi])).mono_budget
      subp_poly
  apply (roster_sum hd (u := fun i _ => rj1 (g i)) hh).congr
  have hc : Ev (∀ i ∈ roster d x,
      ∀ᶠ p in 𝓝 ((0 : V 2), x), ContDiffAt ℝ 2 (g i) p.2) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      let hi := hd.mem_roster.mp hi
      (h i hi).cd2 (hd.sight hi).thinMeter.nz
  filter_upwards [e, hc] with _ e hc
  rw [nhds_prod_eq] at *
  filter_upwards [e.eventually_snd, (roster d x).eventually_all.mpr hc] with p ep cp
  have he := congrArg Prod.fst (rj2_sum cp ep)
  rw [Prod.fst_sum] at he
  exact he

namespace Choir

variable (c : Choir d k s) (hw : weak = true)
include c hw

private lemma through_two (p : Sight d i x) {f g : Hy (X → E)}
    (hf : wide (r ^ 2) f ((chart d i).ψ (back d i x)))
    (hg : Thin subp r (ε (back d i x)) (g ∘ (chart d i).ψ) (back d i x)) :
    AtScale subp x (thin d i x) (r ^ 2 / age d i x)
      (fun _ y => amp d i.1 • f y + amp d i.1 ^ 2 • g y) := by
  have ha := (c.hd.amp_weak hw p.has).mono mac_subp
  have j := p.fetched hg
  unfold ε at j
  pjet [p.thinMeter.of_unit (p.wide_here hf).joint, j, ha, p.ticks]

lemma weak_regular (hx : Ev (x ≠ 0)) (hl : Ev (lat x ≤ protect)) :
    WoolOne d (r ^ 2) (chorus (weakF d s)) x := by
  apply wool_sum c.venue (weakF d s)
  · filter_upwards [c.plays_weakF.local_chorus c.venue hx] with _ e
    filter_upwards [continuous_snd.continuousAt.eventually e] with p ep
    simpa only [Finset.sum_apply] using ep
  · intro i hi
    have p := c.venue.sight hi
    exact c.through_two hw p ((c.tone p).first_P 2 (p.low hl))
      ((c.tone p).second_P hw (p.low hl))

lemma weak_gauge (hx : Ev (x ≠ 0)) (hl : Ev (lat x ∈ Set.Icc cap protect)) :
    WoolOne d (r ^ 2) (C d.g (pole d) (chorus (weakField d s))) x := by
  refine wool_sum c.venue (fun i => C d.g (pole d) (weakField d s i))
    ((c.weak_mold hw).mold.gauge_sum c.hd hx) ?_
  intro i hi
  have p := c.venue.sight hi
  apply (c.through_two hw p ((c.tone p).first_C 2 (p.band hl))
    (((c.tone p).second_C hw (p.band hl)).mono (by unfold ε; ugrow [p.ticks]))).congr
  filter_upwards [c.first_mold.cd c.venue 1 i, (c.second_mold hw).cd c.venue 1 i] with _ hf hg
  exact .of_forall fun _ => congrFun (mix_linear (gaugeC_linear _) hf hg _ _) _

end Choir

/-! ## Weak interaction

Beyond terms in which one-jet slots fall on distinct sites (handled
by the general expansion), we have to compare a term per site
to its associated through-quadratic single. We follow Mo2.2.
-/

open Slot
open scoped FastSlots

/-- A weak site in view. -/
structure SoftSite (d : Hy Kit) (k : Hy Keys) (s : Hy Suite) (i : Hy Lift) (x : Hy X) :
    Prop where
  choir : Choir d k s
  hw : weak = true
  hi : Ev (View d i x)

namespace SoftSite

/-- Size of the slot field. -/
def vol : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => √r * r / age d i x

/-- Target residual size. -/
abbrev target : Hy (Kit → X → ℝ) :=
  fun d x => r ^ (2.5 : ℝ) * ledger d x

/-- What values of other slots are allowed (even under boosted jets)? -/
def toll : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => r * age d i x * thin d i x ^ 2 * ledger d x

def lo : Hy (Kit → Suite → Fans H) :=
  fun d s i => amp d i.1 • s.h₁ i
def hiPart : Hy (Kit → Suite → Fans H) :=
  fun d s i => amp d i.1 ^ 2 • s.h₂ i

variable (j : SoftSite d k s i x)
local macro:max "D" : term => `(thin d i x)
local macro:max "B" : term => `(vol d i x)
local macro:max "U" : term => `(toll d i x)
local macro:max "boost" : term => `(AtScale poly x r)
local macro:max "f" : term => `(lo d s i)
local macro:max "g₂" : term => `(hiPart d s i)
local macro:max "w" : term => `(weakField d s i)

include j

omit [Slow] in
lemma see : Sight d i x := j.choir.venue.sight j.hi

lemma charge :
    B ≲[subp] √r ∧ √r * B ≲[poly] U ∧ U * (B / D ^ 2) ≲[poly] target d x := by
  unfold vol toll target
  ugrow [j.see.ticks, j.choir.venue.pays j.hi]

lemma low : AtScale subp x D B (fun _ => f) :=
  ((j.choir.first_mold.slot j.hi).size.const_smul
    ((j.choir.hd.amp_weak j.hw j.see.has).mono mac_subp)).mono (by unfold vol; ugrow [])

lemma high : AtScale subp x D (√r * B) (fun _ => g₂) :=
  (((j.choir.second_mold j.hw).slot j.hi).size.const_smul (.refl _)).mono
    (by unfold vol; ugrow [j.choir.hd.amp_weak j.hw j.see.has, mac_subp])

lemma both : AtScale subp x D B (fun _ => w) :=
  ((j.choir.weak_mold j.hw).mold.slot j.hi).size

/-- Weak pulse: stronger than the bound B when the thickness is not small. -/
lemma fast : boost (r ^ 2 / (age d i x * D)) (fun _ => w) := by
  refine Joint.mono_budget (j.see.thin_boost le_rfl ?_) subp_poly
  change AtScale subp x D _ (fun _ y => amp d i.1 • s.h₁ i y + g₂ y)
  have jh := j.high
  unfold vol at jh
  pjet [j.choir.rapid j.see 1, jh, j.choir.hd.amp_weak j.hw j.see.has, j.see.ticks, mac_subp]

/-- For interaction with another vertex, either some slot has ordinary
thickness or both have ordinary age (then `ledger` allows a factor of
inverse thickness from both). -/
lemma spends [PairAPI] [Deep] {z : Hy Lift} (hz : Ev (View d z x)) (hne : Ev (z ≠ i)) :
    boost U (fun _ => weakField d s z) := by
  have jz : SoftSite d k s z x := ⟨j.choir, j.hw, hz⟩
  apply jz.fast.mono
  unfold toll
  have hd := j.choir.venue
  have tt := j.see.ticks
  have tz := jz.see.ticks
  by_cases a : 1 ≲[poly] D
  · ugrow [a, tt, tz, hd.pays hz, subp_poly]
  by_cases b' : 1 ≲[poly] thin d z x
  · ugrow [b', tt, tz, hd.pays j.hi, subp_poly]
  have ho : Ev (Off d i z) := hne.mono fun e => ⟨e.symm, fun h => by
    have := h.1; rw [j.hw] at this; cases this⟩
  have h := PairAPI.across j.choir.hd ⟨view_window j.hi, view_window hz, a, b'⟩ ho
  ugrow [tt, tz, h.left, h.right, hd.pays_pair j.hi hz ho]

lemma external [PairAPI] [Deep] :
    boost U (fun _ y => chorus (weakField d s) y - f y) := by
  have g : boost U (fun _ => g₂) :=
    ((j.see.thin_boost le_rfl j.high).mono_budget subp_poly).mono j.charge.2.1
  have hd := j.choir.venue
  apply (g.add (roster_sum_erase hd (u := fun z _ => weakField d s z)
    (fun _ => j.spends))).congr
  filter_upwards [j.choir.plays_weak.local_chorus hd j.see.ne,
    hd.mem_roster.mpr j.hi] with _ e hi
  filter_upwards [continuous_snd.continuousAt.eventually e] with q eq
  rw [eq, Finset.sum_apply, ← (roster d x).add_sum_erase _ hi,
    show w q.2 = f q.2 + g₂ q.2 from rfl, add_assoc, add_sub_cancel_left]

local macro:max "S₀" : term => `(background d)
local macro:max "allField" : term => `(chorus (weakField d s))
local notation "bg" y : max => (S₀ y, (0 : H))
local notation "ag" y : max => (S₀ y, allField y)

lemma split_jet :
    Ev (rj2 w = rj2 f + rj2 g₂) := by
  filter_upwards [j.choir.first_mold.cd j.choir.venue 2 i,
    (j.choir.second_mold j.hw).cd j.choir.venue 2 i] with _ a b
  exact rj2_linear.add (a.const_smul _) (b.const_smul _)

lemma split_slope :
    Ev (∀ y, slope w y = slope f y + slope g₂ y) :=
  j.split_jet.mono fun h y => congrArg (fun z => z.1.2) (congrFun h y)

/-- Through quadratic, single reduced contribution. -/
lemma principal [Gravity.API] :
    Here x (fun _ y =>
      weakF d s i y = alpha (bg y) (rj2 w y) +
        (dab (S₀ y) (f y) (rj2 f y) + bilin (bg y) (slope f y) (slope f y))) := by
  filter_upwards [ground j.choir.hd.toPost j.see.ne, j.split_jet,
    j.choir.first_mold.cd j.choir.venue 2 i,
    (j.choir.second_mold j.hw).cd j.choir.venue 2 i] with _ h e a b
  filter_upwards [h] with v hv
  rw [weakF, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.add_apply,
    hv.P_eq (a.contDiffAt hv.ne), hv.P_eq (b.contDiffAt hv.ne),
    e, Pi.add_apply, ← hv.quad]
  rw [quad_eq _ _ hv.ne, quad_eq _ _ hv.ne]
  simp only [lo, hiPart, rj2_linear.smul, Pi.smul_apply, map_add, map_smul, quadJet_smul,
    smul_add, add_assoc]

lemma low_jet :
    boost (B / D) (fun _ => slope f) :=
  (j.see.thin_boost le_rfl (j.see.thinMeter.slope j.low)).mono_budget subp_poly

lemma high_jet :
    boost (√r * B / D) (fun _ => slope g₂) ∧
    boost (√r * B / D ^ 2) (fun _ => rj2 g₂) :=
  ⟨(j.see.thin_boost le_rfl (j.see.thinMeter.slope j.high)).mono_budget subp_poly,
    (j.see.thin_boost le_rfl (j.see.thinMeter.rj2 j.high)).mono_budget subp_poly⟩

lemma both_jet :
    boost (B / D) (fun _ => slope w) ∧
    boost (B / D ^ 2) (fun _ => rj2 w) :=
  ⟨(j.see.thin_boost le_rfl (j.see.thinMeter.slope j.both)).mono_budget subp_poly,
    (j.see.thin_boost le_rfl (j.see.thinMeter.rj2 j.both)).mono_budget subp_poly⟩

variable [Deep] [PairAPI]

/-- For α, subtracting even the linear response to f costs toll:
step pf to pa costs toll directly; the Taylor error of α at pf
around the background costs B². -/
lemma coeff :
    boost U (fun _ y => alpha (ag y) - alpha (bg y) - dab (S₀ y) (f y)) ∧
    boost B (fun _ y => dab (S₀ y) (f y)) ∧
    boost √r (fun _ y => bilin (ag y) - bilin (bg y)) ∧
    boost 1 (fun _ y => bilin (bg y)) := by
  obtain ⟨z, hz, h⟩ := halo j.choir.hd.toPost mac_poly (boost_meter j.see.ne)
  have jf := (j.see.thin_boost le_rfl j.low).mono_budget subp_poly
  have ja := ((j.choir.weak_mold j.hw).mold.size j.choir.venue j.see.ne).mono_budget subp_poly
  change boost √r (fun _ => allField) at ja
  have pf := h.small jf (by ugrow [j.charge, subp_poly, r_poly])
  have pa := h.small ja (by ugrow [r_poly])
  have d_f : boost B (fun _ y => (S₀ y, f y) - bg y) := by
    simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using
      Joint.prodMk (E := State) Joint.zero jf
  have d_a : boost √r (fun _ y => ag y - bg y) := by
    simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using
      Joint.prodMk (E := State) Joint.zero ja
  have d_af : boost U (fun _ y => ag y - (S₀ y, f y)) := by
    simpa only [Prod.mk_sub_mk, sub_self] using Joint.prodMk (E := State) Joint.zero j.external

  refine ⟨?_, (h.smooth (hz.mono dab_cd)).act_one jf,
    pa.diff h.zero (hz.mono bilin_cd) d_a, (h.zero.expand hz).2⟩
  have t := pf.linearize h.zero h.zero (hz.mono alpha_cd) d_f d_f
    (by simp only [sub_self]; exact Joint.zero)
  have t' := pa.diff pf (hz.mono alpha_cd) d_af
  simp only [Prod.mk_sub_mk, sub_self, sub_zero] at t
  simpa only [← add_sub_assoc, sub_add_cancel] using!
    t'.add (t.mono (by ugrow [j.charge, subp_poly]))

lemma linear :
    boost (target d x) (fun _ y =>
      alpha (ag y) (rj2 w y) - alpha (bg y) (rj2 w y) -
        dab (S₀ y) (f y) (rj2 f y)) := by
  obtain ⟨delta, q, _, _⟩ := j.coeff
  have h := (delta.act j.both_jet.2).mono j.charge.2.2
  apply (h.add ((q.act j.high_jet.2).mono (by ugrow [j.charge]))).congr
  filter_upwards [j.split_jet] with _ e
  apply Eventually.of_forall
  intro v
  rw [_root_.sub_apply, _root_.sub_apply]
  rw [sub_add, e, Pi.add_apply, map_add (dab _ _), add_sub_cancel_right]

lemma quadratic :
    boost (target d x) (fun _ y =>
      bilin (ag y) (slope w y) (slope w y) - bilin (bg y) (slope f y) (slope f y)) := by
  obtain ⟨_, _, delta, z⟩ := j.coeff
  have p := (delta.act j.both_jet.1).act j.both_jet.1
  have q := (z.act_one j.high_jet.1).act j.both_jet.1
  have t := (z.act_one j.low_jet).act j.high_jet.1
  apply ((p.mono (by ugrow [j.charge])).add
    ((q.mono (by ugrow [j.charge])).add (t.mono (by ugrow [j.charge])))).congr
  filter_upwards [j.split_slope] with _ e
  apply Eventually.of_forall
  intro v
  simp only [_root_.sub_apply, e, map_add, _root_.add_apply]
  abel

lemma residual [Gravity.API] :
    boost (target d x) (fun _ y => term (ag y) w y - weakF d s i y) := by
  apply (j.linear.add j.quadratic).transport
  exact j.principal.imp (fun _ _ h => by rw [h, term]; abel)

end SoftSite

variable [Deep] [PairAPI] [Gravity.API]

lemma Choir.weakVisit (c : Choir d k s) (hw : weak = true) : WeakVisit d s where
  mold := c.weak_mold hw
  inset := c.weak_inset hw
  zero := c.zero_weak
  residual hx := by
    have h : WithMacro d √r (fun _ => 0) (fun i _ => weakField d s i) :=
      ⟨c.hd, by ugrow [r_tick], canvas_zero, (c.weak_mold hw).mold⟩
    have j := h.residual (B := r ^ (2.5 : ℝ)) hx (by apply weak_gain; exact hw) (by ugrow [r_pos])
      c.plays_weakF fun i hi => by
        simp only [Slot.total, Pi.zero_apply, zero_add]
        exact (show SoftSite d k s i _ from ⟨c, hw, hi⟩).residual
    simp only [before, add_zero] at j
    unfold F
    exact j.solo
  regular := c.weak_regular hw
  gauge := c.weak_gauge hw

lemma Tour.weakRun (m : Tour a song) (hw : weak = true) :
    WeakRun a song :=
  ⟨fun hp => (m.choir hp).weakVisit hw, m.weak_carols, m.weakF_carols⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
