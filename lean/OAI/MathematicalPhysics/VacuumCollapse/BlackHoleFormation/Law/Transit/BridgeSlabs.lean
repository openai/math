module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport.BridgeTransport
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Address
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Web
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# The compact pieces as corridors

Between the fold seam and the deck seam: first the old upstairs slab,
then the pulse. This and the next file identify their depths and address
charts and directly match the seams, estimating the changes in both.
This allows transport of cost comparisons and also through-passage
results for successful trials in these charts.

The experiment parameter varies on a compact set (the early geometry
and transition to the ferry being fixed as needed).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Filter Set Physical Transport Pulse SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-! ## Two faces for a corridor -/

private lemma framed {I : Set ℝ} {C : ℝ → Corridor} {p : Pair} (hp : p ∈ axis I C)
    (mat : ContDiffAt ℝ 1 (fun z : Pair => (C z.1).g.mat z.2) p)
    (q : ContDiffAt ℝ 2 (fun z : Pair => (C z.1).q z.2) p)
    (label : ContDiffAt ℝ 2 (fun z : Pair => (C z.1).label z.2) p)
    (advance : 0 < (C p.1).normal p.2 0)
    (null : fderiv ℝ (C p.1).q p.2 ((C p.1).normal p.2) = 0)
    (ruling : fderiv ℝ (C p.1).label p.2 ((C p.1).normal p.2) = 0)
    (near : ∀ᶠ z in 𝓝 p, z.1 ∈ I → ((C z.1).g.cone z.2).Good ∧
      ∀ w, (C z.1).g.causal z.2 w → 0 ≤ w 0)
    (lo : ℝ) (t : V 4 → ℝ)
    (shape : ∀ᶠ z in 𝓝 p, z.1 ∈ I →
      (z.2 ∈ (C z.1).K ↔ lo ≤ z.2 0 ∧ 0 ≤ (C z.1).q z.2 ∧ t z.2 ≤ 0) ∧
      (t z.2 = 0 → z.2 ∈ (C z.1).top))
    (below : t p.2 < 0 → ∀ᶠ y in 𝓝 p.2, t y < 0)
    (high : t p.2 = 0 → ContDiffAt ℝ 1 t p.2 ∧ lo < p.2 0 ∧
      0 < fderiv ℝ t p.2 ((C p.1).normal p.2)) :
    RegularAt I C p := by
  have up := ((shape.self_of_nhds hp.1.1).1.mp hp.1.2).2.2
  refine ⟨?_, mat, q, label, advance, null, ruling, ?_⟩
  · have inside : ∀ᶠ x in 𝓝 p.2, t x < 0 → ∀ᶠ y in 𝓝 x, t y < 0 := by
      rcases up.lt_or_eq with l | e
      · exact (below l).eventually_nhds.mono fun _ m _ => m
      · exact ((high e).1.eventually (by decide)).mono fun _ c l =>
          c.continuousAt.eventually (gt_mem_nhds l)
    filter_upwards [near, shape.eventually_nhds, q.eventually (by decide),
      continuousAt_snd.eventually inside] with z n sh cq ins h
    refine ⟨(n h.1).1, (n h.1).2, fun d nt => ?_⟩
    have s := sh.self_of_nhds h.1
    obtain ⟨bot, _, top⟩ := s.1.mp h.2
    have b := ins (top.lt_of_ne (mt s.2 nt))
    have c := cq.continuousAt.eventually (lt_mem_nhds d)
    filter_upwards [b, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (sh.and c)]
      with y l w v
    exact (w.1 h.1).1.mpr ⟨bot.trans v.le, w.2.le, l.le⟩
  · let P := (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)
    rcases up.lt_or_eq with l | e
    · refine ⟨(fun z => P z.2 - lo), (P.contDiff.contDiffAt.comp p contDiffAt_snd).sub contDiffAt_const, ?_, ?_⟩
      · filter_upwards [shape, continuousAt_snd.eventually (below l)] with z sh b
        refine ⟨?_, fun h => ⟨h.1, (sh h.1).1.mpr ⟨sub_nonneg.mp h.2.2, h.2.1, b.le⟩⟩⟩
        intro h
        obtain ⟨bot, q, _⟩ := (sh h.1).1.mp h.2
        exact ⟨h.1, q, sub_nonneg.mpr bot⟩
      · intro _
        rw [fderiv_sub_const, P.fderiv]
        exact advance.ne'
    · obtain ⟨ct, lt, pos⟩ := high e
      refine ⟨(fun z => -t z.2), (ct.comp p contDiffAt_snd).neg, ?_, ?_⟩
      · filter_upwards [shape, (P.continuous.comp continuous_snd).continuousAt.eventually
          (lt_mem_nhds lt)] with z sh bot
        simp only [neg_nonneg]
        exact ⟨fun h => ⟨h.1, ((sh h.1).1.mp h.2).2⟩,
          fun h => ⟨h.1, (sh h.1).1.mpr ⟨bot.le, h.2⟩⟩⟩
      · intro _
        rw [fderiv_fun_neg]
        exact (neg_neg_of_pos pos).ne

/-! ## A family -/

lemma restrict_series {I J : Set ℝ} {F : ℝ → Ferry} (h : Ferry.Series J F)
    (s : I ⊆ J) : Ferry.Series I F where
  stationary i j := h.stationary (s i) (s j)
  path_cd i := h.path_cd (s i)
  h_cd i := h.h_cd (s i)
  lag_cd i := h.lag_cd (s i)
  label_cd i := h.label_cd (s i)
  inward_near i x := (h.inward_near (s i) x).mono fun _ g j => g (s j)

variable {a : Hearth} {L : Beacon} {F : ℝ → Ferry}

structure Trunk (I : Set ℝ) (u : ∀ x, Setup a L (F x)) : Prop where
  compact : IsCompact I
  ne : I.Nonempty
  series : Ferry.Series I F
  ready {x} : x ∈ I → ∃ f m, (u x).Ready f m

def loft (a : Hearth) : Corridor where
  g := Lor.ofSlice a.f.G
  K := a.b.late.K
  top := {p | a.b.late.f p = 0}
  q p := -a.b.h p
  label := (dir ∘ sp) ∘ (a.b.web a.f.G).foot

def channel (f : Ferry) : Corridor where
  g := f.hP
  K := f.earlyP
  top := {p | f.toF p 0 = 0}
  q := f.lag
  label := f.label

def test (S : Scene) (e : OpenPartialHomeomorph (V 4) S.N) (T : Set S.N) : Test :=
  ⟨S.N, S.h, S.D, T, e⟩

abbrev oldTest {f : Ferry} (s : Setup a L f) := test s.scene s.seat.future
abbrev newTest {f : Ferry} (s : Setup a L f) := test s.scene s.foot.pp

private lemma present {S : Scene} {c : Corridor} {e : OpenPartialHomeomorph (V 4) S.N}
    {p : V 4} {T : Set S.N}
    (h : S.Retain) (g : S.h.Portal c.g e c.K) (hp : p ∈ c.K)
    (w : e p ∈ S.E ∩ S.W) (k : e p ∈ S.E0 ↔ 0 < c.q p)
    (t : T ⊆ S.D \ S.R) : Presented (test S e T) c p where
  source := g.source hp
  chart := g.chart
  time _ := g.time hp
  retained := (S.D_early w.1).trans k
  room pos := mem_of_superset (h.openR.mem_nhds ⟨S.E0D (k.mpr pos), w.2⟩) S.RD
  away hx := (t hx).2 ⟨(t hx).1, w.2⟩

namespace Trunk
variable {I : Set ℝ} {u : ∀ x, Setup a L (F x)} (h : Trunk I u)
  {c : ℝ} {b : Hy ℝ} {T : Ultra.Family (Set (u b).scene.N)}

include h

lemma seed : ∃ x f m, (u x).Ready f m :=
  let ⟨x, i⟩ := h.ne
  ⟨x, h.ready i⟩

lemma hearth : a.Valid :=
  let ⟨_, _, _, r⟩ := h.seed; r.hearth

lemma shape (i : c ∈ I) : (F c).Shape :=
  let ⟨_, _, r⟩ := h.ready i; r.foot.shape

private lemma good (i : Ev (b ∈ I)) : Ev ((u b).scene.h.GoodOn (u b).scene.D) :=
  i.mono fun m => let ⟨_, _, r⟩ := h.ready m; r.deck.goodOn.mono r.deck.DA

lemma old_trial [Deck.API] (i : Ev (b ∈ I)) (t : Ev (T ⊆ (u b).scene.D \ (u b).scene.R)) :
    Trial I (fun _ => loft a) b (oldTest (u b) T) := by
  refine ⟨h.good i, fun hx => ?_⟩
  filter_upwards [hx.1, t] with _ m t
  obtain ⟨_, _, r⟩ := h.ready m.1
  have w := r.incidence.futureE m.2
  exact present r.deck.retain r.stairs_portal m.2 ⟨w.1.1, w.2⟩
    ((r.incidence.future m.2).trans neg_pos.symm) t

lemma new_trial [Deck.API] (i : Ev (b ∈ I)) (t : Ev (T ⊆ (u b).scene.D \ (u b).scene.R)) :
    Trial I (channel ∘ F) b (newTest (u b) T) := by
  refine ⟨h.good i, fun hx => ?_⟩
  obtain ⟨p, hp, n⟩ := hx.2
  have s := (h.shape hp.1.1).ch_strip ⟨hp.1.2, hp.2⟩
  filter_upwards [hx.1, t, (n.snd.map_nhds Kerr.continuous_x.continuousAt).ev_pos s.1]
    with _ m t pos
  obtain ⟨_, _, r⟩ := h.ready m.1
  exact present r.deck.retain r.pp_portal m.2 (r.incidence.pulseE m.2 pos)
    (r.incidence.pulse m.2 pos) t

/-! ## Upstairs -/

section
open Pulse.Old

omit h in
lemma old_axis {p : Pair} :
    p ∈ axis I (fun _ => loft a) ↔ p.1 ∈ I ∧ p.2 ∈ a.b.ch :=
  and_assoc.trans (and_congr_right' (and_congr_right' neg_eq_zero))

omit h in
private lemma old_normal {y} (ho : Bichar.Optical a.f.G a.b.h y) :
    ∃ r : ℝ, 0 < r ∧ (loft a).normal y = r • (a.b.web a.f.G).ray y := by
  let v := (a.f.G y)⁻¹ *ᵥ grad a.b.h y
  have e : grad (loft a).q y = -grad a.b.h y := by
    ext; simp [grad, pd, loft, fderiv_fun_neg]
  refine ⟨-v 0, neg_pos.mpr ho.2, ?_⟩
  change (a.f.G y)⁻¹ *ᵥ grad (loft a).q y = -v 0 • ((v 0)⁻¹ • v)
  rw [e, Matrix.mulVec_neg, neg_smul, smul_smul, mul_inv_cancel₀ ho.2.ne, one_smul]

variable [AddressAPI]

lemma web : (a.b.web a.f.G).Valid :=
  let ⟨_, _, _, r⟩ := h.seed
  let ⟨_, _, k⟩ := r.cert
  h.hearth.web_valid k.toClean

private lemma apart {p} (hp : p ∈ a.b.ch) (ht : a.b.late.f p = 0) : p 0 ≠ 0 :=
  let ⟨_, _, _, r⟩ := h.seed
  by
    obtain ⟨_, m, rfl⟩ := r.lines.bij.surjOn hp
    exact mt (r.lines.bot m.1 m.2).mp (((r.lines.top m.1 m.2).mp ht).trans_ne one_ne_zero)

lemma foot_cd {p} (hp : p ∈ a.b.ch) : ContDiffAt ℝ 2 (a.b.web a.f.G).foot p :=
  h.web.cd_foot hp (by decide) (by decide) (fun _ hm =>
    Web.cd_ray (h.web.solution hm) (h.web.solution hm).regular.cd
      (((h.hearth.shape.late.label_h hm.1).2.2 hm.2).of_le (by decide)))

lemma old_regular : Regular I (fun _ => loft a) where
  closed := h.compact.isClosed
  compact := by
    rw [show axis I (fun _ => loft a) = I ×ˢ a.b.ch from Set.ext fun _ => old_axis]
    exact h.compact.prod h.web.compact
  regular {p} hm := by
    have hp := (old_axis.mp hm).2
    have z := h.web.zero hp
    have l : ContDiffAt ℝ 2 (loft a).label p.2 :=
      (h.web.angle_cd (p := (a.b.web a.f.G).foot p.2) ⟨z.mem, z.time⟩).comp _ (h.foot_cd hp)
    have s := h.web.solution hp
    have opt := s.optical_near.self_of_nhds
    obtain ⟨_, pos, e⟩ := old_normal opt
    refine framed hm
      ((s.regular.cd.of_le (by decide)).comp p contDiffAt_snd)
      (s.cd.neg.comp p contDiffAt_snd)
      (l.comp p contDiffAt_snd) ?_ ?_ ?_ ?_ 0 a.b.late.f ?_
      (h.web.inside hp) ?_
    · rw [e, Pi.smul_apply, Web.ray_time opt, smul_eq_mul, mul_one]
      exact pos
    · rw [e, map_smul, show (loft a).q = -(a.b.web a.f.G).h from rfl, fderiv_neg,
        neg_apply, Web.ray_tangent opt, neg_zero, smul_zero]
    · have hl : fderiv ℝ (loft a).label p.2 ((a.b.web a.f.G).ray p.2) = 0 :=
        h.web.label_tangent (φ := dir ∘ sp) hp (l.differentiableAt (by decide))
      rw [e, map_smul, hl, smul_zero]
    · filter_upwards [continuousAt_snd.eventually
        (h.hearth.matchAP.future.vacuum hp.1)] with _ m _
      exact ⟨m.2.1.good, fun _ => m.2.1.causal_nonneg⟩
    · filter_upwards [continuousAt_snd.eventually (h.hearth.shape.late.local_iff hp.1)]
        with _ m _
      exact ⟨m.trans (and_congr_right' (and_congr_left' neg_nonneg.symm)), id⟩
    · intro ht
      obtain ⟨c, d⟩ := h.web.face hp ht
      rw [e, map_smul]
      exact ⟨c, (h.web.nonneg hp).lt_of_ne (h.apart hp ht).symm, mul_pos pos d⟩

end

/-! ## Ferry -/

open Kerr

omit h in
private lemma directed {g : Corridor} {z v : V 4}
    (good : (g.g.cone z).Good) (up : ∀ w, g.g.causal z w → 0 ≤ w 0)
    (pos : 0 < v 0) (null : fderiv ℝ g.q z v = 0)
    (label : fderiv ℝ g.label z v = 0)
    (bil_v : ∃ r : ℝ, 0 < r ∧ ∀ w, bil (g.g.mat z) v w = r * fderiv ℝ g.q z w) :
    let n := g.normal z
    0 < n 0 ∧ fderiv ℝ g.q z n = 0 ∧ fderiv ℝ g.label z n = 0 ∧ g.g.causal z n := by
  have lor : Lorentz (g.g.mat z) := good.toLorentz
  obtain ⟨r, hr, eq⟩ := bil_v
  have e : v = r • g.normal z := by
    ext i
    have b (w) : bil (g.g.mat z) v w = bil (g.g.mat z) (r • g.normal z) w := by
      rw [eq, bil_smul_left, g.bil_normal lor]
    simpa only [lor.bil_raise_right, single_dotProduct, one_mul] using
      b ((g.g.mat z)⁻¹ *ᵥ Pi.single i 1)
  rw [e, Pi.smul_apply, smul_eq_mul] at pos
  rw [e, map_smul, smul_eq_zero_iff_right hr.ne'] at null label
  have p := pos_of_mul_pos_right pos hr.le
  refine ⟨p, null, label, ?_⟩
  rcases good.causal_or_neg ((g.bil_normal lor _).trans null).le with c | c
  · exact c
  · exact ((neg_neg_of_pos p).not_ge (up _ c)).elim

variable {p : V 4}

omit h in
lemma new_axis {z : Pair} :
    z ∈ axis I (channel ∘ F) ↔ z.1 ∈ I ∧ z.2 ∈ (F z.1).ch :=
  and_assoc

lemma channel_directed (i : c ∈ I) (m : p ∈ (F c).ch) :
    let n := (channel (F c)).normal p
    0 < n 0 ∧ fderiv ℝ (F c).lag p n = 0 ∧ fderiv ℝ (F c).label p n = 0 ∧
      (F c).hP.causal p n := by
  obtain ⟨_, k, rfl⟩ := (h.shape i).ray_bij.surjOn m
  obtain ⟨g, _, up⟩ := (h.series.inward_near i m).self_of_nhds i
  obtain ⟨pos, null, l, b⟩ := (h.shape i).ray_normal k.1 k.2
  exact directed (g := channel (F c)) g up pos null l b

omit h in
lemma strip_near (s : p ∈ Ferry.strip) : Ferry.strip ∈ 𝓝 p :=
  continuous_x.continuousAt (isOpen_Ioo.mem_nhds s)

omit h in
lemma new_cell {f : Ferry} (s : p ∈ Ferry.strip) :
    p ∈ f.earlyP ↔ f.v0 ≤ p 0 ∧ 0 ≤ f.lag p ∧ f.toF p 0 ≤ 0 :=
  and_congr_right' ((and_iff_right ⟨s.1.le, s.2⟩).trans
    (and_congr_right' (or_iff_right s.1.ne')))

lemma top_apart (i : c ∈ I) (m : p ∈ (F c).ch) (e : (F c).toF p 0 = 0) :
    (F c).v0 < p 0 := by
  obtain ⟨_, k, rfl⟩ := (h.shape i).ray_bij.surjOn m
  have eq := ((h.shape i).ray_t k.1 k.2).mp e
  exact m.1.1.lt_of_ne (Ne.symm (mt ((h.shape i).ray_v k.1 k.2).mp (eq.trans_ne one_ne_zero)))

lemma top_cd (i : c ∈ I) (s : p ∈ Ferry.strip) :
    ContDiffAt ℝ 1 (fun y => (F c).toF y 0) p :=
  contDiffAt_pi.mp (((h.shape i).toF_cd s).of_le (by decide)) 0

lemma new_regular : Regular I (channel ∘ F) where
  closed := h.compact.isClosed
  compact := by
    let g (p : ℝ × V 3 × ℝ) := (p.1, (F p.1).ray p.2.1 p.2.2)
    have eq : axis I (channel ∘ F) = g '' (I ×ˢ (Ferry.nr ×ˢ Icc 0 1)) := by
      ext ⟨b, z⟩
      rw [new_axis]
      constructor
      · rintro ⟨i, m⟩
        obtain ⟨_, k, e⟩ := (h.shape i).ray_bij.surjOn m
        exact ⟨(b, _), ⟨i, k⟩, Prod.ext rfl e⟩
      · rintro ⟨_, ⟨i, k⟩, e⟩
        rw [← e]
        exact ⟨i, (h.shape i).ray_bij.mapsTo k⟩
    rw [eq]
    exact (h.compact.prod ((isCompact_rad_eq _).prod isCompact_Icc)).image_of_continuousOn
      (fun _ k => (continuousAt_fst.prodMk
        (h.series.path_cd k.1 k.2.1 k.2.2).continuousAt).continuousWithinAt)
  regular {p} hp := by
    obtain ⟨i, m⟩ := new_axis.mp hp
    obtain ⟨adv, null, label, causal⟩ := h.channel_directed i m
    have s := (h.shape i).ch_strip m
    have ct := h.top_cd i s
    refine framed hp ((h.series.h_cd i m).of_le (by decide)) (h.series.lag_cd i m)
      (h.series.label_cd i m) adv null label
      ((h.series.inward_near i m).mono fun _ f j => ⟨(f j).1, (f j).2.2⟩)
      (F p.1).v0 (fun y => (F p.1).toF y 0) ?_
      (fun lt => ct.continuousAt.eventually (gt_mem_nhds lt)) ?_
    · filter_upwards [continuousAt_snd (strip_near s)] with _ s j
      obtain ⟨_, _, f, e, _⟩ := h.series.stationary i j
      rw [e, f]
      exact ⟨new_cell s, id⟩
    · intro e
      exact ⟨ct, h.top_apart i m e, (h.shape i).t_advance m e _ causal
        (fun z => adv.ne' (congrFun z 0))⟩

end Trunk

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit
