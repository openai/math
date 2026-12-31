module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.BarrierKerrAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Trap microscope: late side
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] SmoothBranching.CdWithinAt SmoothBranching.HasJacWithinAt SmoothBranching.UniqueJacWithinAt

section
open SmoothBranching

/-!
## Looking at the edge

Basic geometry of markers in late cylinder coordinates; protection of winning rays.
-/

section

open Kerr Optics SmoothBranching.Lor

variable {S : Scene} {d : Deck S} {z w : V 4} {m : V 3}

namespace Late

/-- Spatially inside the cylinder. -/
def Inside (z : V 4) : Prop := x z ∈ Ioo 0 wallX

abbrev footprint (d : Deck S) := closure (d.half ∩ d.c.symm ⁻¹' S.R)
abbrev marker (d : Deck S) := footprint d \ d.c.symm ⁻¹' S.R

/-- A ray from a specified angle reaches first. -/
structure Hit (d : Deck S) (m : V 3) (z : V 4) : Prop where
  unit : rad m = 1
  reach : d.cyl.Causal (edgePt d.f m) z
  sharp : z ∉ d.cyl.chronFuture d.cap

abbrev Fine (d : Deck S) : Prop := d.cyl.Good 6 100

lemma Inside.half (hz : Inside z) (ht : 0 ≤ z 0) : z ∈ d.half :=
  Deck.mem_half.mpr ⟨ht, hz.1.le, hz.2⟩

lemma side_mem (hz : z ∈ footprint d) : 0 ≤ z 0 :=
  closure_minimal (t := {z : V 4 | 0 ≤ z 0}) (fun _ h => h.1.1.1)
    (isClosed_le continuous_const (continuous_apply _)) hz

lemma Inside.eventually (hz : Inside z) : ∀ᶠ w in 𝓝 z, Inside w :=
  (continuous_x.tendsto z) (isOpen_Ioo.mem_nhds hz)

variable (H : d.Ok)
include H

lemma edge_inside (hm : rad m = 1) : Inside (edgePt d.f m) := by
  rw [Inside, (Barrier.edge_eval H.toLate hm).1]
  exact H.edge.val _ hm

lemma seam (hz : z ∈ d.half) (ht : z 0 = 0) :
    d.c.symm z ∈ S.D ↔ x z < d.f (ang z) := by
  have k := (H.G_symm hz).mpr ht
  rw [S.D_early k.1, H.E0_iff k, H.right hz]

variable [Deck.API]

lemma edge_marker (hm : rad m = 1) : edgePt d.f m ∈ marker d := by
  refine ⟨?_, fun R => (H.edge_cap hm).2 ((S.D_early (H.edge_cap hm).1.1).mp R.1)⟩
  rw [← H.edge_chart hm]
  apply mem_closure_iff_frequently.mpr
  refine (d.c.continuousAt (H.source (H.edge_cap hm).1.2)).tendsto.frequently ?_
  exact (mem_closure_iff_frequently.mp (Barrier.edge_mem_closure H hm)).mono fun y hy =>
    ⟨H.halfL hy.1.2, show d.c.symm (d.c y) ∈ S.R by rw [H.left hy.1.2]; exact hy.2⟩

variable [PathTheory]

omit [Deck.API] in
lemma seam_closure (hz : Inside z) (ht : z 0 = 0) (hf : z ∈ footprint d) :
    d.c.symm z ∈ closure (S.G ∩ S.E0) := by
  have hd : z ∈ d.half := hz.half ht.ge
  have k := (H.G_symm hd).mpr ht
  rw [mem_closure_iff]
  intro U ho hu
  let V := U ∩ (S.A ∩ S.W)
  have hop : IsOpen V := ho.inter H.regular.isOpen
  have sn : V ⊆ S.A := fun _ h => h.2.1
  have g := H.goodOn.mono sn
  have hv : d.c.symm z ∈ V := ⟨hu, S.LA k.2, (H.W_symm hd).mpr hz.1⟩
  obtain ⟨y, hy⟩ := (g.frequent_chron (hop.mem_nhds hv)).2.exists
  have ye := H.pastE ((hy.causal g).mono sn) k.1
  have cont := d.c.symm.continuousAt (H.target_half hd)
  obtain ⟨w, ⟨wh, wr⟩, yw⟩ := ((mem_closure_iff_frequently.mp hf).and_eventually
    (cont.eventually (hy.eventually_right g hop))).exists
  obtain ⟨p, hp, m, h0, h1⟩ := yw.causal g
  have m' := m.mono_right sn
  obtain ⟨t, ht, hg⟩ := H.hitsG zero_le_one hp.continuousOn m' (h0.symm ▸ ye) (h1.symm ▸ H.late wh)
  have endp := hp.causal_of_le m' ht.2 (Icc_subset_Icc_left ht.1)
  rw [h1] at endp
  exact ⟨_, (m ht).1, hg, (S.D_early hg.1).mp (H.pastD endp wr.1)⟩

lemma base (ht : z 0 = 0) (hz : Inside z) :
    z ∈ footprint d ↔ x z ≤ d.f (ang z) := by
  have hd : z ∈ d.half := hz.half ht.ge
  constructor
  · intro hf
    have cl := seam_closure H hz ht hf
    rw [H.closure_G] at cl
    rcases cl with h|⟨n, hn, e⟩
    · exact ((seam H hd ht).mp (S.E0D h.2)).le
    · have e' : edgePt d.f n = z := by rw [← H.edge_chart hn, e, H.right hd]
      rw [← e', (Barrier.edge_eval H.toLate hn).1, (Barrier.edge_eval H.toLate hn).2]
  · intro le
    rcases le.eq_or_lt with eq|lt
    · rw [← Barrier.edge_eq ht eq]
      exact (edge_marker H (rad_ang (hz.2.trans wallX_lt_two))).1
    · exact subset_closure ⟨hd, (seam H hd ht).mpr lt, (H.W_symm hd).mpr hz.1⟩

variable [Cyl.API] (G : Fine d)
include G

lemma classify (hz : Inside z) (hf : z ∈ marker d) : ∃ m, Hit d m z := by
  have ht := side_mem hf.1
  have hd : z ∈ d.half := hz.half ht
  have hu : z ∈ d.cyl.future d.cap :=
    by_contra fun h => hf.2 ((H.R_symm hd).mpr ⟨h, hz.1⟩)
  have hs : z ∉ d.cyl.chronFuture d.cap := by
    rintro ⟨y, yc, yz⟩
    have ev := G.chron_open yz
    rw [eventually_nhdsWithin_iff] at ev
    obtain ⟨w, ⟨wh, wr⟩, he⟩ := ((mem_closure_iff_frequently.mp hf.1).and_eventually
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ev)).exists
    exact ((H.R_symm wh).mp wr).1 ⟨y, yc, G.causal_of_chron (he ⟨yc.1, wh.1⟩)⟩
  rcases ht.eq_or_lt with eq|lt
  · have e := Barrier.edge_eq eq.symm (le_antisymm ((base H eq.symm hz).mp hf.1)
      (not_lt.mp (fun k => hf.2 ⟨(seam H hd eq.symm).mpr k, (H.W_symm hd).mpr hz.1⟩)))
    exact ⟨ang z, rad_ang (hz.2.trans wallX_lt_two), by rw [e]; exact Causal.refl hd.1, hs⟩
  · obtain ⟨r, n, hr, rfl, hn, _, e, _⟩ := H.edge.launch G (le_refl _) hu hs lt
    exact ⟨n, hn, by rw [← e]; exact hr.causal G, hs⟩

omit H [PathTheory] [Deck.API] in
lemma Hit.edge (h : Hit d m z) (ht : z 0 = 0) : edgePt d.f m = z := by
  by_contra ne
  exact (show ¬ 0 < z 0 by simp [ht]) (G.causal_time_lt h.reach ne)

lemma Hit.marker (h : Hit d m z) (hz : Inside z) : z ∈ marker d := by
  have ht : 0 ≤ z 0 := G.causal_time h.reach
  have hd : z ∈ d.half := hz.half ht
  rcases ht.eq_or_lt with eq|lt
  · exact h.edge G eq.symm ▸ edge_marker H h.unit
  have hp : edgePt d.f m ∈ d.cap :=
    (H.cap_symm (H.edge_half h.unit)).mp (H.edge_cap h.unit)
  refine ⟨?_, fun hr => ((H.R_symm hd).mp hr).1 ⟨_, hp, h.reach⟩⟩
  have nbd : d.cyl.dom ∈ 𝓝 z := by
    filter_upwards [hz.eventually, (continuous_apply _).continuousAt.eventually
      (lt_mem_nhds lt)] with y hy yt
    exact (hy.half (d := d) yt.le).1
  apply mem_closure_iff_frequently.mpr
  refine ((G.goodOn.frequent_chron nbd).2.and_eventually hz.eventually).mono ?_
  rintro y ⟨yz, hy⟩
  have yh : y ∈ d.half := hy.half yz.left_mem.1
  refine ⟨yh, (H.R_symm yh).mpr ⟨?_, hy.1⟩⟩
  rintro ⟨w, wc, wy⟩
  exact h.sharp ⟨w, wc, G.pushUp.right wy yz⟩

omit [PathTheory] [Deck.API] in
lemma Hit.compare (hz : Hit d m z) (hw : Hit d m w) (ht : z 0 ≤ w 0) :
    d.cyl.Causal z w := by
  rcases (show 0 ≤ z 0 from G.causal_time hz.reach).eq_or_lt with eq|lt
  · rw [← hz.edge G eq.symm]
    exact hw.reach
  obtain ⟨r, hr, rfl, ra, re, rm⟩ := H.edge.launch_from G (le_refl _) hz.unit hz.reach hz.sharp lt
  obtain ⟨s, hs, rfl, sa, se, sm⟩ := H.edge.launch_from G (le_refl _) hw.unit hw.reach hw.sharp
    (lt.trans_le ht)
  have pos := (edge_inside H hz.unit).1
  have eq := hr.common G hs
    (fun _ h => hr.positive G (re.symm ▸ pos) h)
    (fun _ h => hs.positive G (se.symm ▸ pos) h)
    (re.trans se.symm) (by rw [ra, sa, rm, sm])
  have pe : r.dst = s.pos r.b := by
    rw [Optics.Ray.dst, Optics.Ray.pos, Optics.Ray.pos,
      eq ⟨hr.le, le_min le_rfl ht⟩]
  rw [pe]
  exact (hs.causalOn G).causal_of_le hs.maps (show r.b ≤ s.b from ht)
    (Icc_subset_Icc_left (sa.symm ▸ (ra ▸ hr.le)))

omit H [Deck.API] [PathTheory] [Cyl.API] G in
theorem front_half (hf : d.cyl.Front d.cap z) : z ∈ d.half :=
  ⟨hf.mem, hf.x_eq.trans_lt wallX_pos⟩

theorem front_closure (hf : d.cyl.Front d.cap z) : d.c.symm z ∈ closure (S.D ∩ S.scri) := by
  have source := H.edge.source G
  have zero : (0 : ℝ) ∈ d.cyl.times := show (0 : ℝ) ≤ 0 from le_rfl
  let n := d.cyl.label 0 z
  have hn : rad n = 1 := G.rad_label hf.mem
  have cut := hf.cut_label G source zero
  have ti := (hf.reaches G zero).cut_interior G source zero hn
  rw [cut] at ti
  let f (t : ℝ) := d.cyl.face 0 t n
  have fe : f (z 0) = z := G.face_label zero hf.mem hf.x_eq
  have ft : Tendsto f (𝓝[<] (z 0)) (𝓝 z) :=
    fe ▸ (Cyl.Tends.const G).face zero hf.mem.1 hn tendsto_const_nhds
      nhdsWithin_le_nhds tendsto_const_nhds
  apply mem_closure_of_tendsto
    ((d.c.symm.continuousAt (H.target hf.mem)).tendsto.comp ft)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp ti)] with t lt ht
  have fx : x (f t) = 0 := d.cyl.x_face _ _ hn
  have fh : f t ∈ d.half := ⟨G.face_mem ht hn, fx.trans_lt wallX_pos⟩
  refine ⟨(H.D_symm fh).mpr ?_, (H.scri_symm fh).mpr fx⟩
  intro hu
  have le := ((G.future_face source zero hn).mp hu).2
  exact not_lt_of_ge le (lt_of_lt_of_eq lt cut.symm)

omit [PathTheory] in
/-- Stop a winning ray at time t or scri, whichever is earlier. -/
theorem interpolate (hm : rad m = 1) (win : WinsAt d m) {t : ℝ} (ht : 0 ≤ t) :
    ∃ w ∈ d.half, Hit d m w ∧ w 0 ≤ t ∧ (0 < x w → w 0 = t) := by
  obtain ⟨z, hf, hz⟩ := win
  rcases le_total (z 0) t with le|le
  · exact ⟨z, front_half hf, ⟨hm, hz, hf.not_chron⟩, le, fun h => (h.ne' hf.x_eq).elim⟩
  obtain ⟨p, hp, hmap, h0, h1⟩ := hz
  have sub : t ∈ Icc (p 0 0) (p 1 0) := by rw [h0, h1]; exact ⟨ht, le⟩
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one
    ((continuous_apply _).comp_continuousOn hp.continuousOn) sub
  change p s 0 = t at e
  have cs := hp.causal_of_le hmap hs.1 (Icc_subset_Icc_right hs.2)
  have cz := hp.causal_of_le hmap hs.2 (Icc_subset_Icc_left hs.1)
  rw [h0] at cs
  rw [h1] at cz
  refine ⟨_, H.past_half cz (front_half hf), ⟨hm, cs, ?_⟩, e.le, fun _ => e⟩
  rintro ⟨u, uc, uw⟩
  exact hf.not_chron ⟨u, uc, G.pushUp.left uw cz⟩

variable [PushAPI] {K : Set S.N}

theorem front_safe (seed : Barrier.Seed S K)
    (hf : d.cyl.Front d.cap w) (h : d.cyl.Causal z w) :
    d.c.symm z ∉ S.h.chronFuture S.A K := by
  rintro ⟨u, uk, uz⟩
  have hw := front_half hf
  have uQ := H.outflow.pushUp.left uz ((H.causal_symm (H.past_half h hw) hw).mpr h)
  obtain ⟨q, hq, e⟩ := ((mem_closure_iff_frequently.mp (front_closure H G hf)).and_eventually
    (eventually_nhdsWithin_iff.mp (H.outflow.eventually_right uQ))).exists
  exact seed.dark _ uk _ hq (e hq.2.1)

theorem safe (seed : Barrier.Seed S K) (win : WinsAt d m) :
    d.edgeAt m ∉ S.h.chronFuture S.A K :=
  let ⟨_, hf, h⟩ := win
  front_safe H G seed hf h

theorem Hit.safe (h : Hit d m z) (hz : Inside z)
    (seed : Barrier.Seed S K) (win : WinsAt d m) :
    d.c.symm z ∉ S.h.chronFuture S.A K := by
  obtain ⟨w, hf, r⟩ := win
  have hw : Hit d m w := ⟨h.unit, r, hf.not_chron⟩
  rcases le_total (z 0) (w 0) with le|le
  · exact front_safe H G seed hf (h.compare H G hw le)
  · exact (hz.1.ne' (G.causal_scri (hw.compare H G h le) hf.x_eq)).elim

end Late

namespace Late

variable {F : Film} {ds : ∀ i, Deck (F.S i)} {i : ℕ}

section

variable [Deck.API] (H : (ds i).Ok)
include H

theorem good (hz : Inside z) (hf : z ∈ (late ds).cell i) :
    (late ds).Good {q | 0 ≤ q 0} i z := by
  have hh : z ∈ (ds i).half := hz.half (side_mem hf)
  obtain ⟨U, hu, _, iso⟩ := H.iso_phys
  have u := hu ⟨hh, hz.1⟩
  refine ⟨hf, side_mem hf, ?_, ?_, iso.mapsTo u, (iso.cdAt u).of_le (by decide), iso.det _ u⟩
  · apply closure_mono (s := (ds i).half ∩ (late ds).e i ⁻¹' (F.S i).R) _ hf
    exact fun _ k => ⟨subset_closure k, k.2⟩
  · intro hr
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hz.eventually, (iso.cdAt u).continuousAt
      (H.retain.openR.mem_nhds hr)] with y hy yr
    exact fun yt => subset_closure ⟨hy.half yt, yr⟩

theorem cone (hz : Inside z) (ht : 0 ≤ z 0) :
    ((late ds).met i).cone =ᶠ[𝓝 z] fun y =>
      ((ds i).cyl.lor.cone y).scale ((ds i).R ^ 2 * (x y)⁻¹ ^ 2) := by
  obtain ⟨U, hu, _, iso⟩ := H.iso_phys
  filter_upwards [iso.isOpen.mem_nhds (hu ⟨hz.half ht, hz.1⟩), hz.eventually] with y yu hy
  calc
    _ = (ds i).phys.cone y := iso.cone _ yu
    _ = _ := by
      change (Cone.ofSlice ((x y)⁻¹ ^ 2 • (ds i).m y)).scale ((ds i).R ^ 2) = _
      rw [Cone.ofSlice_smul (pow_pos (inv_pos.mpr hy.1) 2), Cone.scale_scale]
      rfl

theorem short [LimitAPI] [Cyl.API] (G : Fine (ds i))
    (hz : Inside z) (ht : 0 ≤ z 0) {U : Set (V 4)} (hu : U ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 z, (ds i).cyl.Causal z y → ((late ds).met i).Causal U z y := by
  have hd : z ∈ (ds i).half := hz.half ht
  obtain ⟨W, hw, k⟩ := LimitAPI.stronglyCausal G.temporal G.goodOn hd.1 _
    (inter_mem hu (show {q | Inside q} ∈ 𝓝 z from hz.eventually))
  filter_upwards [hw] with y yw h
  have h' : (ds i).cyl.lor.Causal
      {q ∈ (ds i).cyl.dom | q ∈ U ∧ Inside q} z y :=
    h.restrict fun q a b => ⟨a.right_mem, k (mem_of_mem_nhds hw) yw a b⟩
  refine (h'.change ?_).mono (fun _ hq => hq.2.1)
  rintro q ⟨qd, _, qi⟩ v hv
  change (((late ds).met i).cone q).causal v
  rw [(cone H qi qd.1).self_of_nhds, Cone.scale_causal _
    (mul_pos (pow_pos H.R_pos _) (pow_pos (inv_pos.mpr qi.1) _))]
  exact hv

end

end Late

end

/-!
## Microscope on the late cylinder at birth

* `start`: Dark seam points must concentrate on the edge.
* `clear`: Clean marker density by approximation by winning rays.
* `stain`: Spoiled markers concentrate along a single bad ray
  (we record just a causal bound near its initial point).
* `focused`: includes convergence of geometry up to the seam.

-/

section
open scoped VacuumCollapse.Extensions.Matrix

open Kerr Optics SmoothBranching.Lor

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

namespace NearBirth
open SmoothBranching.Cone.Extensions SmoothBranching.Extensions

open Late

variable {F : Film} {d : ∀ i, Deck (F.S i)} {n m : V 3} {z : V 4}
variable (H : NearBirth d n)
include H

lemma point {ms : ℕ → V 3} (hm : rad m = 1) (tm : Tendsto ms beam (𝓝 m)) :
    Tendsto (fun i => edgePt (d i).f (ms i)) beam (𝓝 (edgePt (d 0).f m)) := by
  have tf := (H.edge.smooth m hm).tendsto_apply tm
  have cp : Continuous (fun p : ℝ × V 3 => polar 0 p.1 p.2) :=
    (contDiff_polar (k := 0) contDiff_const contDiff_fst contDiff_snd).continuous
  exact (cp.tendsto _).comp (tf.prodMk_nhds tm)

lemma winners (hm : rad m = 1) :
    ∃ ms, Tendsto ms beam (𝓝 m) ∧ ∀ᶠ i in beam, rad (ms i) = 1 ∧ WinsAt (d i) (ms i) := by
  apply select_near (P := fun i m => rad m = 1 ∧ WinsAt (d i) m)
  intro U hu
  have : ∃ q ∈ U, q ≠ n ∧ rad q = 1 := by
    by_cases e : m = n
    · rw [← e]
      obtain ⟨q, hq, qu⟩ := ((frequently_angle hm).and_eventually hu).exists
      exact ⟨q, qu, hq⟩
    · exact ⟨m, mem_of_mem_nhds hu, e, hm⟩
  obtain ⟨q, qu, qn, qr⟩ := this
  exact (H.rare _ (compl_singleton_mem_nhds qn.symm)).mono fun i hi =>
    ⟨q, qu, qr, hi q qr (by simp)⟩

variable [Cyl.API]

lemma hit {ms : ℕ → V 3} (hm : rad m = 1) (tm : Tendsto ms beam (𝓝 m))
    {zs} (tz : Tendsto zs beam (𝓝 z)) (ev : ∀ᶠ i in beam, Hit (d i) (ms i) (zs i)) :
    Hit (d 0) m z := by
  refine ⟨hm, H.tends.causal (show 0 ≤ (0 : ℝ) from le_rfl) (H.point hm tm) tz
      (ev.mono fun _ => Hit.reach), fun h => ?_⟩
  obtain ⟨i, hi, hc⟩ := (ev.and (H.tends.chronFuture (H.edge.source H.tends) h tz
    (ev.mono fun _ e => e.reach.right_mem))).exists
  exact hi.sharp hc

variable [Deck.API] [PathTheory]

lemma source (hz : Inside z) {zs} (tz : Tendsto zs beam (𝓝 z))
    (ev : ∀ᶠ i in beam, zs i ∈ (late d).mark i) :
    ∃ m ms, Hit (d 0) m z ∧ Tendsto ms beam (𝓝 m) ∧
      ∀ᶠ i in beam, Hit (d i) (ms i) (zs i) := by
  obtain ⟨ms, em⟩ := select (((H.tends.eventually.and (tz.eventually hz.eventually)).and ev).mono
    fun i h => classify (H.ok i) h.1.1 h.1.2 h.2)
  obtain ⟨m, hm, tm⟩ := beam_limit (isCompact_rad_eq _) (em.mono fun _ => Hit.unit)
  exact ⟨m, ms, H.hit hm tm tz em, tm, em⟩

section
variable [PushAPI]

lemma clean (hz : Inside z) (h : Hit (d 0) m z) :
    z ∈ trace (late d).clean := by
  obtain ⟨ms, tm, em⟩ := H.winners h.unit
  have G := H.tends.limit
  have ht : 0 ≤ z 0 := G.causal_time h.reach
  obtain ⟨ws, ew⟩ := select ((em.and H.tends.eventually).mono fun i e =>
    interpolate (H.ok i) e.2 e.1.1 e.1.2 ht)
  obtain ⟨w, wd, wt, tw⟩ := H.tends.slab tendsto_const_nhds tendsto_const_nhds
    (show (0 : ℝ) ≤ 0 from le_rfl) (zs := ws)
    (ew.mono fun _ e => e.1.1) (ew.mono fun _ e => ⟨e.1.1.1, e.2.2.1⟩)
  have reach := H.hit h.unit tm tw (ew.mono fun _ e => e.2.1)
  have wz := reach.compare (H.ok 0) G h wt.2
  have wp : 0 < x w := wd.2.1.lt_of_ne fun e => hz.1.ne' (G.causal_scri wz e.symm)
  have tt : Tendsto (fun i => ws i 0) beam (𝓝 (z 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ew, ((continuous_x.tendsto w).comp tw).eventually (lt_mem_nhds wp)] with i e p
    exact (e.2.2.2 p).symm
  have eq := tendsto_nhds_unique ((continuous_apply 0).continuousAt.tendsto.comp tw) tt
  have wz' : w = z := by_contra fun ne => (G.causal_time_lt wz ne).ne eq
  subst w
  refine ⟨ws, tw, ?_⟩
  filter_upwards [ew, em, H.seed, H.tends.eventually, tw.eventually hz.eventually] with i e a s g u
  exact ⟨e.2.1.marker (H.ok i) g u, e.2.1.safe (H.ok i) g u s a.2⟩

lemma clear (hz : Inside z) : (late d).Clear z := by
  refine hz.eventually.mono ?_
  rintro y hy ⟨ys, ty, ey⟩
  obtain ⟨_, _, h, _⟩ := H.source hy ty ey
  exact H.clean hy h

lemma stained (hz : Inside z) (st : z ∈ trace (late d).stain) : Hit (d 0) n z := by
  obtain ⟨zs, tz, ez⟩ := st
  obtain ⟨m, ms, h, tm, em⟩ := H.source hz tz (ez.mono fun _ => And.left)
  have : Tendsto ms beam (𝓝 n) := by
    intro U hu
    change ∀ᶠ i in beam, ms i ∈ U
    filter_upwards [ez, em, tz.eventually hz.eventually, H.tends.eventually, H.rare _ hu, H.seed]
      with i e r u g win seed
    exact by_contra fun ne =>
      r.safe (H.ok i) g u seed (win _ r.unit ne) e.2
  exact tendsto_nhds_unique tm this ▸ h

lemma stain [LimitAPI] (hm : rad m = 1) {U} (hu : U ∈ 𝓝 (edgePt (d 0).f m)) :
    ∀ᶠ q in 𝓝 (edgePt (d 0).f m), q ∈ trace (late d).stain →
      m = n ∧ ((late d).met 0).Causal U (edgePt (d 0).f m) q := by
  have hi := edge_inside (H.ok 0) hm
  by_cases st : edgePt (d 0).f m ∈ trace (late d).stain
  · have h := H.stained hi st
    have eq : m = n := by
      rw [← (Barrier.edge_eval (H.ok 0).toLate hm).2, ← h.edge H.tends.limit rfl,
        (Barrier.edge_eval (H.ok 0).toLate h.unit).2]
    filter_upwards [hi.eventually, short (H.ok 0) H.tends.limit hi (show 0 ≤ (0 : ℝ) from le_rfl) hu]
      with q qi loc s
    exact ⟨eq, loc (eq.symm ▸ (H.stained qi s).reach)⟩
  · filter_upwards [(isClosed_trace _).isOpen_compl.mem_nhds st] with q h s
    exact (h s).elim

end

lemma excludes (hz : z ∈ (d 0).half) (zd : (d 0).c.symm z ∈ (F.S 0).D)
    {zs} (tz : Tendsto zs beam (𝓝 z))
    (ez : ∀ᶠ i in beam, zs i ∈ (d i).half ∧ (d i).c.symm (zs i) ∈ F.K i) : False := by
  -- Obtain visibility in the anchor and persist it.
  obtain ⟨q, qs, qd, tq, eq⟩ : ∃ q qs, q ∉ (d 0).cyl.future (d 0).cap ∧ Tendsto qs beam (𝓝 q) ∧
      ∀ᶠ i in beam, x (qs i) = 0 ∧ (d i).cyl.Chron (zs i) (qs i) := by
    have A := H.ok 0
    rcases hz.1.2.1.eq_or_lt with e|p
    · obtain ⟨qs, tq, eq⟩ := H.tends.escape_scri hz.1 e.symm tz (ez.mono fun _ h => h.1.1)
      refine ⟨z, qs, (A.D_symm hz).mp zd, tq, ?_⟩
      filter_upwards [eq, ez, H.seed] with i qi zi seed
      exact ⟨qi.1, qi.2.2 (((H.ok i).W_symm zi.1).mp (seed.sub zi.2).2)⟩
    · obtain ⟨y, ⟨yd, ys⟩, zy⟩ := H.visible _ ⟨zd, (A.W_symm hz).mpr p⟩
      have yl := (A.chronL zy (A.late hz)).right_mem
      rw [A.chron_iff (A.late hz) yl, A.right hz] at zy
      exact ⟨_, _, (A.D_iff yl).mp yd, tendsto_const_nhds,
        (H.tends.chron zy tz tendsto_const_nhds
          (ez.mono fun _ h => ⟨h.1.1, (A.halfL yl).1⟩)).mono fun _ => And.intro
          ((A.scri_iff yl).mp ys)⟩
  -- Dark traps would force deletion at these scri points,
  -- hence at q by upper continuity.
  refine qd (H.tends.future (H.edge.source H.tends) tq ?_)
  filter_upwards [eq, ez, H.seed] with i qi zi seed
  have qh : qs i ∈ (d i).half := ⟨qi.2.right_mem, qi.1.trans_lt wallX_pos⟩
  have A := H.ok i
  exact by_contra fun ne =>
    seed.dark _ zi.2 _ ⟨(A.D_symm qh).mpr ne, (A.scri_symm qh).mpr qi.1⟩
      ((A.chron_symm zi.1 qh).mpr qi.2)

lemma start : ∃ m, rad m = 1 ∧ edgePt (d 0).f m ∈ trace (late d).speck := by
  obtain ⟨zs, ez⟩ := select (P := fun i z =>
      z 0 = 0 ∧ z ∈ (d i).half ∧ (d i).c.symm z ∈ F.K i)
    (H.seed.mono fun i seed => by
      obtain ⟨p, hp, he, hl⟩ := seed.seam
      have A := H.ok i
      exact ⟨_, (A.E_iff hl).mp he, A.halfL hl, by rw [A.left hl]; exact hp⟩)
  obtain ⟨z, zd, zt, tz⟩ := H.tends.slab tendsto_const_nhds tendsto_const_nhds
    (show (0 : ℝ) ≤ 0 from le_rfl) (zs := zs)
    (ez.mono fun _ e => e.2.1.1) (ez.mono fun _ e => ⟨e.1.ge, e.1.le⟩)
  have ze : z 0 = 0 := le_antisymm zt.2 zt.1
  have lt : x z < 2 := zd.2.2.trans_lt wallX_lt_two
  have hm := rad_ang lt
  have le : x z ≤ (d 0).f (ang z) := by
    refine le_of_tendsto_of_tendsto ((continuous_x.tendsto _).comp tz)
      ((H.edge.smooth _ hm).tendsto_apply
        (((contDiffAt_ang (k := 0) lt).continuousAt).tendsto.comp tz)) ?_
    filter_upwards [ez, H.seed] with i e seed
    exact ((seam (H.ok i) e.2.1 e.1).mp (seed.sub e.2.2).1).le
  rcases le.eq_or_lt with eq|lt
  · refine ⟨ang z, hm, ?_⟩
    rw [Barrier.edge_eq ze eq]
    exact ⟨zs, tz, (ez.and H.seed).mono fun _ e =>
      ⟨subset_closure ⟨e.1.2.1, e.2.sub e.1.2.2⟩, e.1.2.2⟩⟩
  · have hz : z ∈ (d 0).half := ⟨zd, lt.trans ((H.ok 0).edge.val _ hm).2⟩
    exact (H.excludes hz ((seam (H.ok 0) hz ze).mpr lt) tz (ez.mono fun _ => And.right)).elim

omit [Cyl.API] [PathTheory] in
lemma conv (hz : Inside z) (ht : 0 ≤ z 0) : (late d).Converges z := by
  intro zs tz ez
  have zd := (hz.half (d := d 0) ht).1
  let s (i : ℕ) (y : V 4) := (d i).R ^ 2 * (x y)⁻¹ ^ 2
  let g (i : ℕ) := (d i).cyl.g
  let c (i : ℕ) (y : V 4) := (Cone.ofSlice (g i y)).scale (s i y)
  have js : TendsJet 1 beam s zs (s 0) z :=
    (TendsJet.const (H.scale.pow 2)).mul
      ((((contDiffAt_x (hz.2.trans wallX_lt_two)).inv hz.1.ne').pow 2).tendsCAt.tendsJet tz)
  have jg : TendsJet 1 beam g zs (g 0) z :=
    (((H.tends.interior zd hz.1).of_le (by decide)).tendsJet tz).fst
  have e0 : ((late d).met 0).cone =ᶠ[𝓝 z] c 0 := cone (H.ok 0) hz ht
  have ev := ez.and (tz.eventually hz.eventually)
  have ei : ∀ᶠ i in beam, ((late d).met i).cone =ᶠ[𝓝 (zs i)] c i :=
    ev.mono fun i h => cone (H.ok i) h.2 (side_mem h.1)
  constructor
  · have slice : Sliced (g 0 z) := H.tends.limit.sliced zd
    have symm : ∀ᶠ i in beam, (g i (zs i)).IsSymm :=
      (H.tends.eventually.and ev).mono fun i h =>
        (h.1.sliced (h.2.2.half (d := d i) (side_mem h.2.1)).1).isSymm
    have tc : Tendsto (fun i => c i (zs i)) beam (𝓝 (c 0 z)) :=
      (jg.tendsto.cone_ofSlice slice symm).cone_scale js.tendsto slice.good
        (mul_pos (pow_pos (H.ok 0).R_pos _) (pow_pos (inv_pos.mpr hz.1) _))
    rw [e0.self_of_nhds]
    exact tc.congr' (ei.mono fun _ h => h.self_of_nhds.symm)
  · exact (js.smul jg).congr
      (ei.mono fun _ h => h.symm.mono fun _ => congrArg Cone.g)
      (e0.symm.mono fun _ => congrArg Cone.g)

variable [PushAPI]

lemma focused (hm : rad m = 1) :
    (late d).Focused (edgePt (d 0).f m) {q | 0 ≤ q 0} := by
  have hi := edge_inside (H.ok 0) hm
  have hm0 := edge_marker (H.ok 0) hm
  refine ⟨?_, ?_, good (H.ok 0) hi hm0.1, hm0, H.conv hi (side_mem hm0.1), H.clear hi⟩
  · intro y ty ey
    filter_upwards [ey, ty.eventually hi.eventually] with i cl u
    exact good (H.ok i) u (closure_minimal Subset.rfl isClosed_closure cl)
  · exact ⟨_, H.point hm tendsto_const_nhds, .of_forall fun i => edge_marker (H.ok i) hm⟩

theorem lit [LimitAPI] : Lit d n where
  start := H.start
  focused _ := H.focused
  stain _ hm _ := H.stain hm
  base i _ := base (H.ok i)
  safe := (H.seed.and H.tends.eventually).mono fun i k _ _ => safe (H.ok i) k.2 k.1

end NearBirth

public theorem kerrAPI [Deck.API] [Cyl.API] [PathTheory] [PushAPI] [LimitAPI] :
    KerrAPI := ⟨fun H => H.lit⟩

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.JT.kerrAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
