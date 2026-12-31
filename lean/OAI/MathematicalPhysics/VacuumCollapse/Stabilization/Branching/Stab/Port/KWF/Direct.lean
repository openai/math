module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Parameters
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

/-!
# The direct kernel off contact

Hi2, Xn2. Here we construct the direct kernel by tester line integration.
Geometry (`Terrain`) excludes trapped and lit conormals. Obtain also
echo symmetry and the exponential tail bound.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Filter _root_.Set MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Geometry Branching.EAlg SmoothBranching.EAlg SmoothBranching.Distr Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Distr.FastFD

sb_fix_matrix
attribute [local instance] calculus_thm parameters_thm

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

local notation "R" => Sector.R
local notation "chamber" => Geometry.shell 0 Sector.R

/-- Standing hypotheses through the KWF construction. -/
structure Terrain [Tracks] [Cal.SiteCore] (b : Scope e n) : Prop where
  geom : b.Zones
  hut : b.Hut
  once {z : Sky} {t u} : z.LivesTo b.g u → z.LivesTo b.g t →
    0 < b.sheet.gap (z.atTime b.g u).1 → u ≤ t → 0 < b.sheet.gap (z.atTime b.g t).1
  shift_g (k : ℤ) : Bichar.shift (k * b.P) b.g = b.g
  per_u (k : ℤ) : Function.Periodic b.s.u (k * b.P)
  shift_gap (k : ℤ) (x) : b.sheet.gap (x + tx (k * b.P) 0) = b.sheet.gap x
  shift_punctured (k : ℤ) (x) : x + tx (k * b.P) 0 ∈ b.punctured ↔ x ∈ b.punctured
  zone : ZoneOK e.farm b.shell b.O
  floor : Floor b.shell b.O
  arena_api : Sheet.ArenaAPI
  arena : b.sheet.Arena b.shell.fi b.shell.P Sector.R b.shell.κ
  testing : b.Testing
  wf : b.Wavefront
  reply : b.Reply

variable {z z' y : Sky} {s t : ℝ}

/-- Outgoing segment to exterior, with elapsed duration. -/
abbrev Trip (b : Scope e n) (z : Sky) (s : ℝ) : Prop :=
  b.Segment z (z.t + s)

abbrev room : Set (V 4) := {x | rad (sp x) < 0.12}

lemma warm_room : b.warm ⊆ room := fun _ hx => hx.2.1

lemma room_chamber : room ⊆ chamber :=
  fun _ hx => ⟨rad_nonneg _, (show rad _ < _ from hx).le.trans (by norm_num [Sector.R])⟩

lemma Trip.warm (h : Trip b z s) : z.ThroughTo b.g b.warm (z.t + s) :=
  ⟨h.through.lives, fun u hu => ⟨(h.through.mem u hu).1, (h.through.mem u hu).2,
    h.sm u (by rwa [uIcc_of_le h.pos.le] at hu)⟩⟩

lemma Trip.pos (h : Trip b z s) : 0 < s :=
  pos_of_lt_add_right (Scope.Segment.pos h)

lemma Trip.throughAt (h : Trip b z s) (ht : t ∈ Icc 0 s) :
    z.ThroughTo b.g b.warm (z.t + t) :=
  h.warm.sub (by simpa only [Sky.LivesFor.elapsed_mem, uIcc_of_le h.pos.le] using ht)

lemma Trip.deriv (h : Trip b z s) (ht : t ∈ Icc 0 s) :
    deriv (b.path z) t = ((z.advance b.g t).rayGen b.g).1 := by
  have H : z.LivesFor b.g t := (h.throughAt ht).livesTo
  exact ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t H.deriv).deriv

lemma warm_chamber : b.warm ⊆ chamber :=
  fun _ hx => room_chamber hx.2.1

lemma incidence_iff {g : Met} (hn : z.2 ≠ 0) {d : ℝ} {x : V 4} :
    Incidence g R d z.1 (dir z.2) x ↔
      0 ≤ d * (x 0 - z.t) ∧ z.ThroughTo g chamber (x 0) ∧ (z.atTime g (x 0)).1 = x := by
  let r := (rad z.2)⁻¹
  have hr : 0 < r := inv_pos.mpr (rad_pos_iff.mpr hn)
  let w := z.dilate r
  have pos :
      (ray g (z.1 0) (sp z.1, dir z.2) (x 0)).1 = sp x ↔ (z.atTime g (x 0)).1 = x := by
    rw [show (z.atTime g (x 0)).1 = (w.atTime g (x 0)).1 from
      (congrArg Prod.fst (Sky.atTime_dilate hr)).symm]
    change _ ↔ tx _ (ray _ _ _ _).1 = _
    exact ⟨fun h => (congrArg (tx _) h).trans (tx_sp _),
      fun h => by simpa using! congrArg sp h⟩
  exact ⟨fun h => ⟨h.sign, (Sky.throughTo_dilate hr).mp h.through, pos.mp h.pos⟩,
    fun ⟨a, b', c⟩ => ⟨rad_dir hn, a, (Sky.throughTo_dilate hr).mpr b', pos.mpr c⟩⟩

/-- For different future normalized ray tangents, the Lorentz product is negative. -/
lemma null_strict {g : Mat 4 4} (h : Sliced g) {v w : V 4}
    (hv : bil g v v = 0) (hw : bil g w w = 0) (ht : v 0 = w 0) (ne : v ≠ w) :
    bil g v w < 0 := by
  have H := h.bil_pos (by exact sub_eq_zero.mpr ht) (sub_ne_zero.mpr ne)
  rw [bil_sub_left, bil_sub_right, bil_sub_right, hv, hw, bil_comm h.isSymm w v] at H
  linarith only [H]

/-- Null conormal to outgoing tangent determines the direction. -/
lemma parallel {g : Met} (hx : y.1 = z.1) (hz : z.2 ≠ 0) (hy : y.2 ≠ 0)
    (hs : Sliced (g z.1)) (h : y.cov g ⬝ᵥ (z.rayGen g).1 = 0) :
    ∃ r > 0, y = z.dilate r := by
  rw [Sky.cov, hx, Sky.fst_rayGen, wav_dot hs hy] at h
  have ht : tang (g z.1) y.2 = tang (g z.1) z.2 := by
    by_contra ne
    exact (mul_ne_zero (aff_neg hs hy).ne
      (null_strict hs (tang_null hs hy) (tang_null hs hz) ((tang_time ..).trans (tang_time ..).symm) ne).ne) h
  refine ⟨_, div_pos (neg_pos.mpr (aff_neg hs hy)) (neg_pos.mpr (aff_neg hs hz)), Prod.ext hx ?_⟩
  change y.2 = _ • z.2
  exact (mom_tang hs hy).symm.trans (by
    conv_rhs => rhs; rw [← mom_tang hs hz]
    rw [ht, smul_smul, div_mul_cancel₀ _ (neg_ne_zero.mpr (aff_neg hs hz).ne)])

lemma noParallel {g : Met} (hx : y.1 = z.1) (hz : z.2 ≠ 0) (hy : y.2 ≠ 0)
    (hs : Sliced (g z.1)) (h : ¬ ∃ r > 0, y = z.dilate r) :
    (y.rayGen g).1 ≠ (z.rayGen g).1 := by
  intro he
  exact h (parallel hx hz hy hs (he ▸ Sky.cov_dot_gen (hx.symm ▸ hs) hy))

namespace Terrain

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma incoming (hz : z ∈ b.recv) (ht : t ≤ z.t) : z.ThroughTo b.g b.warm t :=
  Sky.throughTo_iff.mpr ⟨hz.2.2.1.lives _ ht, fun u hu =>
    p.geom.heart_warm (p.geom.inside_heart (p.geom.recv_past hz
      ((uIcc_of_ge ht ▸ hu : u ∈ Icc t z.t).2)).1)⟩

lemma ne (hz : z ∈ b.O) : z.2 ≠ 0 := (p.geom.O_recv hz).2.1

lemma trip (hz : z ∈ b.O) : ∃ s, Trip b z s := by
  obtain ⟨t, ht⟩ := p.geom.segment (p.geom.O_send hz)
    (p.geom.inside_heart (p.geom.O_recv hz).1)
  exact ⟨t-z.t, by rwa [Trip, add_sub_cancel]⟩

lemma trip_ev (h : Trip b z s) : ∀ᶠ w in 𝓝 z, Trip b w s :=
  (continuousAt_id.prodMk (Sky.continuous_t.continuousAt.add continuousAt_const)).eventually
    (p.geom.segment_open h)

lemma pathSm (h : Trip b z s) : RaySm (Icc 0 s) b.path z :=
  fun t ht => (p.reply.segment_sm h t ht).1

lemma weightSm (h : Trip b z s) : RaySm (Icc 0 s) b.weight z :=
  fun t ht => (p.reply.segment_sm h t ht).2

lemma fake (hx : b.Patch z.1) (hn : z.2 ≠ 0) {d : ℝ} {x : V 4} :
    Incidence b.shell.fi R d z.1 (dir z.2) x ↔
      0 ≤ d * (x 0 - z.t) ∧ z.ThroughTo b.g chamber (x 0) ∧ (z.atTime b.g (x 0)).1 = x := by
  rw [incidence_iff hn, Sky.ThroughTo, ← p.geom.patch_through hx hn]
  exact and_congr_right fun _ => and_congr_right fun h => by
    rw [(p.geom.patch_agree hx hn ((p.geom.patch_through hx hn _).mp h)).1]

/-! No ray connection for ordered pairs, even at contact. -/

lemma no_join (ho : Ordered b.shell b.O z z') (hx : y.1 = z.1)
    (h : y.ThroughTo b.g chamber z'.t) (he : (y.atTime b.g z'.t).1 = z'.1) : False := by
  have H := p.floor.pair ho
  let := p.arena_api
  refine p.arena.not_chord H.first H.second (.inl rfl)
    (p := dir y.2) (p' := dir z'.2) (y := z'.1) ?_ ?_ ho.earlier.time
  · rw [← hx]
    exact (p.fake (hx.symm ▸ ho.src.1) h.livesTo.start.2).mpr
      ⟨by rw [one_mul, sub_nonneg, Sky.t, hx]; exact ho.earlier.lt.le, h, he⟩
  · exact (p.fake ho.dst.1 (p.ne ho.dst)).mpr
      ⟨by simp [Sky.t],
        (p.incoming (p.geom.O_recv ho.dst) le_rfl).mono warm_chamber,
        congrArg Prod.fst (Sky.atTime_self ..)⟩

lemma no_continue (ho : Ordered b.shell b.O z z') (hz : z.ThroughTo b.g chamber t)
    (hy : ∃ r > 0, y = (z.atTime b.g t).dilate r)
    (h : y.ThroughTo b.g chamber z'.t) (he : (y.atTime b.g z'.t).1 = z'.1) : False := by
  obtain ⟨_, hr, rfl⟩ := hy
  have hy' := hz.trans ((Sky.throughTo_dilate hr).mp h)
  rw [Sky.atTime_dilate hr, hz.livesTo.comp hy'.livesTo] at he
  exact p.no_join ho rfl hy' he

end Terrain

/-- Actual meeting at absolute time t. -/
structure Meet (b : Scope e n) (z z' : Sky) (t : ℝ) : Prop where
  left : z.t ≤ t
  right : t ≤ z'.t
  through : z.ThroughTo b.g chamber t
  eq : (z.atTime b.g t).1 = (z'.atTime b.g t).1

namespace Terrain

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma meet_of (ho : Ordered b.shell b.O z z') (hc : Control.Contact b.shell z z') :
    ∃ t, Meet b z z' t := by
  obtain ⟨x, h, h'⟩ := hc
  obtain ⟨le, h, hx⟩ := (p.fake ho.src.1 (p.ne ho.src)).mp h
  obtain ⟨le', _, hx'⟩ := (p.fake ho.dst.1 (p.ne ho.dst)).mp h'
  exact ⟨_, by simpa using le, by simpa using le', h, hx.trans hx'.symm⟩

lemma meet_spec (ho : Ordered b.shell b.O z z') (m : Meet b z z' t) :
    Control.Contact b.shell z z' ∧ z.t < t ∧ t < z'.t ∧
      partner b.shell.fi R 1 z.1 z'.1 (dir z.2) =
        ((z.atTime b.g t).1, dir z'.2) := by
  let := p.arena_api
  let x := (z.atTime b.g t).1
  have h := (p.fake ho.src.1 (p.ne ho.src) (x := x) (d := 1)).mpr
    ⟨by simpa using! m.left, m.through, rfl⟩
  have h' := (p.fake ho.dst.1 (p.ne ho.dst) (x := x) (d := -1)).mpr
    ⟨by simpa using! m.right, (p.incoming (p.geom.O_recv ho.dst) m.right).mono warm_chamber,
      m.eq.symm⟩
  have H := p.floor.pair ho
  obtain ⟨ne, ne', _⟩ := p.arena.transverse H h h'
  refine ⟨⟨_, h, h'⟩, m.left.lt_of_ne ?_, m.right.lt_of_ne ?_, p.arena.partner_eq H h h'⟩
  · rintro rfl
    exact ne (congrArg Prod.fst (Sky.atTime_self ..))
  · rintro rfl
    exact ne' (m.eq.trans (congrArg Prod.fst (Sky.atTime_self ..)))

lemma meet_unique (ho : Ordered b.shell b.O z z') (m : Meet b z z' t)
    (m' : Meet b z z' s) : s = t :=
  congrArg (fun q => q.1 0)
    ((p.meet_spec ho m').2.2.2.symm.trans (p.meet_spec ho m).2.2.2)

lemma meet_mem (ho : Ordered b.shell b.O z z') (m : Meet b z z' t) (h : Trip b z s) :
    t ∈ Ioo z.t (z.t+s) := by
  refine ⟨(p.meet_spec ho m).2.1, ?_⟩
  by_contra! le
  have H := p.once h.warm.livesTo m.through.livesTo h.outside le
  rw [m.eq] at H
  exact lt_asymm H (p.geom.recv_past (p.geom.O_recv ho.dst) m.right).1

lemma meet_not (hf : Free b.shell b.O z z') : ¬ Meet b z z' t :=
  fun m => hf.not_contact (p.meet_spec hf.toOrdered m).1

lemma meet_tangents (ho : Ordered b.shell b.O z z') (m : Meet b z z' t) :
    ((z'.atTime b.g t).rayGen b.g).1 ≠ ((z.atTime b.g t).rayGen b.g).1 := by
  have h := m.through.livesTo.finish
  have h' := p.incoming (p.geom.O_recv ho.dst) m.right
  exact noParallel m.eq.symm h.2 h'.livesTo.finish.2 h.1.sliced fun hy =>
    p.no_continue ho m.through hy (h'.rev.mono warm_chamber) (congrArg Prod.fst h'.livesTo.back)

/-! ## Conormal analysis -/

omit p [Tracks] [Cal.SiteCore] in
private lemma cases_direction {v : V 4} (h : Trip b z s) (ht : t ∈ Icc 0 s)
    (hv : v ≠ 0) (co : v ⬝ᵥ deriv (b.path z) t = 0 ∨ t ∈ frontier (Icc 0 s))
    (hx : y.1 = b.path z t) (hy : y.2 ≠ 0)
    (he : ∃ r : ℝ, v = r • y.cov b.g) :
    (∃ r > 0, y = (z.atTime b.g (z.t+t)).dilate r) ∨ y.1 = z.1 ∨ t = s := by
  obtain ⟨r, rfl⟩ := he
  rcases co with hc | hfr
  · rw [h.deriv ht, smul_dotProduct] at hc
    have H := (h.throughAt ht).livesTo.finish
    exact Or.inl (parallel hx H.2 hy H.1.sliced
      ((smul_eq_zero.mp hc).resolve_left (left_ne_zero_of_smul hv)))
  right
  rw [frontier_Icc h.pos.le] at hfr
  rcases hfr with rfl|ht
  · exact Or.inl (by simpa [Scope.path] using hx)
  · exact Or.inr ht

lemma not_trapped {v : V 4} (hz : z ∈ b.O) (h : Trip b z s) (ht : t ∈ Icc 0 s)
    (hv : v ≠ 0) (co : v ⬝ᵥ deriv (b.path z) t = 0 ∨ t ∈ frontier (Icc 0 s)) :
    ¬ b.Trapped (b.path z t) v := by
  rintro ⟨y, hx, hy, he, ne⟩
  apply ne
  have H := h.throughAt ht
  rcases cases_direction h ht hv co hx hy he with ⟨_, hr, rfl⟩|eq|rfl
  · refine ⟨_, add_le_add_right ht.2 z.t, (Sky.throughTo_dilate hr).mpr
      ((H.changeStart h.warm).mono warm_room), ?_⟩
    rw [Sky.atTime_dilate hr, H.livesTo.comp h.warm.livesTo]
    exact h.outside
  · exact p.geom.patch_escapes (eq.symm ▸ hz.1) hy
  · have hw : y.1 ∈ b.warm := hx.symm ▸ H.finish
    exact ⟨_, le_rfl, Sky.throughTo_self (p.hut.warm_reg hw) hy (warm_room hw),
      by rw [Sky.atTime_self, hx]; exact h.outside⟩

lemma not_lit {v : V 4} (ho : Ordered b.shell b.O z z') (h : Trip b z s)
    (ht : t ∈ Icc 0 s) (hn : ¬ Meet b z z' (z.t+t))
    (hv : v ≠ 0) (co : v ⬝ᵥ deriv (b.path z) t = 0 ∨ t ∈ frontier (Icc 0 s)) :
    ¬ b.Lit z' (b.path z t) v := by
  have through := (h.throughAt ht).mono warm_chamber
  rintro (⟨u, hu, eq⟩|⟨y, hx, hy, he, hle, h', eq⟩)
  · obtain rfl : u = z.t+t := congrFun eq 0
    exact hn ⟨le_add_of_nonneg_right ht.1, hu, through, eq.symm⟩
  have g : y.ThroughTo b.g chamber z'.t := h'.mono room_chamber
  rcases cases_direction h ht hv co hx hy he with he|he|rfl
  · exact p.no_continue ho through he g eq
  · exact p.no_join ho he g eq
  · have f := p.once (g.livesTo.sub left_mem_uIcc) g.livesTo
      (by rw [Sky.atTime_self, hx]; exact h.outside) hle
    rw [eq] at f
    exact lt_asymm f (p.geom.O_recv ho.dst).1

lemma safe (ho : Ordered b.shell b.O z z') (h : Trip b z s)
    (ht : t ∈ Icc 0 s) (hn : ¬ Meet b z z' (z.t+t))
    {ξ : V 4 →L[ℝ] ℝ} (hv : ξ ≠ 0)
    (co : ξ (deriv (b.path z) t) = 0 ∨ t ∈ frontier (Icc 0 s)) :
    RF (b.testerR z') (b.path z t) ξ ∧ ParamClean b.testerR z' (b.path z t) ξ := by
  obtain ⟨v, rfl⟩ := dotDual.surjective ξ
  have ne : v ≠ 0 := fun eq => hv (by rw [eq, map_zero])
  exact p.wf.R (p.geom.O_recv ho.dst) (h.throughAt ht).finish ne
    (p.not_trapped ho.src h ht ne co) (p.not_lit ho h ht hn ne co)

/-! ## The line integral -/

lemma shoots (hf : Free b.shell b.O z z') (h : Trip b z s) :
    Shoots (Icc 0 s) (b.testerR z') (b.path z) where
  compact := isCompact_Icc
  sm _ := (p.pathSm h).sm
  weak _ _ := (p.testing.R (p.geom.O_recv hf.dst)).weak _
  rf _ ht _ ne co := (p.safe hf.toOrdered h ht (p.meet_not hf) ne co).1

lemma beam (hf : Free b.shell b.O z z') (h : Trip b z s) :
    Beam (Icc 0 s) b.testerR b.path z' z where
  sm := p.pathSm h
  param _ _ := p.testing.R_param (p.geom.O_recv hf.dst) _
  clean _ ht _ ne co := (p.safe hf.toOrdered h ht (p.meet_not hf) ne co).2
  loc := by
    exact ⟨_, (continuousAt_snd.eventually (p.trip_ev h)).and
      ((continuousAt_snd.prodMk continuousAt_fst).eventually (p.floor.free_nhds hf)),
      ev_const.mpr fun q hq => p.shoots hq.2 hq.1⟩

end Terrain

/-- Direct kernel. Defined as zero outside Free. -/
def kernel [Tracks] (b : Scope e n) : Kernel := fun z z' => by
  classical
  exact if Free b.shell b.O z z' then
    Distr.line (Icc 0 (Classical.epsilon (Trip b z))) (b.testerR z') (b.path z) (b.weight z)
  else 0

lemma kernel_zero [Tracks] (le : z'.t ≤ z.t) : kernel b z z' = 0 := by
  unfold kernel
  exact ite_eq_right fun hf => hf.earlier.lt.not_ge le

section
variable {u : Sq (V 4 → G)} {r : ℝ → V 4} {w : ℝ → G →L[ℝ] ℝ}
  {a d c : ℝ}

def Clear (u : Sq (V 4 → G)) (x : V 4) : Prop :=
  ∀ ξ : V 4 →L[ℝ] ℝ, ξ ≠ 0 → RF u x ξ

lemma split_shoots (h : Shoots (Icc a c) u r) (hd : d ∈ Icc a c) (gd : Clear u (r d)) :
    Shoots (Icc a d) u r ∧ Shoots (Icc d c) u r := by
  suffices ∀ k, k ⊆ Icc a c → IsCompact k → frontier k ⊆ insert d (frontier (Icc a c)) →
      Shoots k u r from
    ⟨this _ (Icc_subset_Icc_right hd.2) isCompact_Icc (by
      rw [frontier_Icc hd.1, frontier_Icc (le_trans hd.1 hd.2)]
      intro _ h'; simp only [mem_insert_iff, mem_singleton_iff] at h' ⊢; tauto),
    this _ (Icc_subset_Icc_left hd.1) isCompact_Icc (by
      rw [frontier_Icc hd.2, frontier_Icc (le_trans hd.1 hd.2)]
      intro _ h'; simp only [mem_insert_iff, mem_singleton_iff] at h' ⊢; tauto)⟩
  refine fun _ sub hc f => ⟨hc, fun _ ht => h.sm _ (sub ht), fun _ ht => h.weak _ (sub ht),
    fun t ht ξ ne co => ?_⟩
  by_cases he : t = d
  · exact he.symm ▸ gd ξ ne
  exact h.rf _ (sub ht) _ ne (co.imp_right fun ht => (f ht).resolve_left he)

lemma split_line (h : Shoots (Icc a c) u r) (hw : ∀ t ∈ Icc a c, Sm w t)
    (hd : d ∈ Icc a c) (gd : Clear u (r d)) :
    Distr.line (Icc a c) u r w =
      Distr.line (Icc a d) u r w + Distr.line (Icc d c) u r w := by
  obtain ⟨h₁, h₂⟩ := split_shoots h hd gd
  have w₁ := fun t ht => hw t (Icc_subset_Icc_right hd.2 ht)
  have w₂ := fun t ht => hw t (Icc_subset_Icc_left hd.1 ht)
  refine Conv.sqlim_eq (((h₁.line_conv w₁).add (h₂.line_conv w₂)).congr ?_)
  intro i
  rw [integral_Icc_eq_integral_Ioc (x := d), ← setIntegral_union _ measurableSet_Ioc
    (h₁.integrableOn w₁) ((h₂.integrableOn w₂).mono_set Ioc_subset_Icc_self),
    Icc_union_Ioc_eq_Icc hd.1 hd.2]
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁.2

lemma line_zero {k : Set ℝ} (h : Shoots k u r) (hw : ∀ t ∈ k, Sm w t)
    (hz : ∀ t ∈ k, u =ᵈ[r t] 0) : Distr.line k u r w = 0 := by
  have h0 : Shoots k (0 : Sq (V 4 → G)) r :=
    ⟨h.compact, h.sm, fun _ _ => .zero, fun _ _ _ ne _ => .zero ne⟩
  rw [h.line_same h0 hw hz]
  refine Conv.sqlim_eq ((Conv.const 0).congr ?_)
  intro i; simp

lemma cut_line (h : Shoots (Icc a c) u r) (hw : ∀ t ∈ Icc a c, Sm w t)
    (hd : d ∈ Icc a c) (gd : Clear u (r d))
    (hz : ∀ t ∈ Icc d c, u =ᵈ[r t] 0) :
    Distr.line (Icc a c) u r w = Distr.line (Icc a d) u r w := by
  rw [split_line h hw hd gd,
    line_zero (split_shoots h hd gd).2 (fun _ ht => hw _ (Icc_subset_Icc_left hd.1 ht)) hz, add_zero]

lemma clear_same_zero {x} (h : u =ᵈ[x] 0) (hRF : ∀ {ξ}, Clean u x ξ → RF u x ξ) :
    Clear u x :=
  fun _ ne => hRF (h.clean (RF.zero ne).clean)

end

namespace Terrain

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma kernel_eq (hf : Free b.shell b.O z z') (h : Trip b z s) :
    kernel b z z' = Distr.line (Icc 0 s) (b.testerR z') (b.path z) (b.weight z) := by
  let L := fun t => Distr.line (Icc 0 t) (b.testerR z') (b.path z) (b.weight z)
  have rep := p.testing.R (p.geom.O_recv hf.dst)
  have e {s t} (h : Trip b z s) (g : Trip b z t) (le : s ≤ t) : L t = L s := by
    have hz : ∀ u ∈ Icc s t, b.testerR z' =ᵈ[b.path z u] 0 := fun _ hu =>
      rep.exterior (p.once h.warm.livesTo
        (g.throughAt (Icc_subset_Icc_left h.pos.le hu)).livesTo h.outside
        (add_le_add_right hu.1 z.t)).not_ge
    exact cut_line (p.shoots hf g) (fun _ => (p.weightSm g).sm) ⟨h.pos.le, le⟩
      (clear_same_zero (hz s (left_mem_Icc.mpr le)) rep.rf_of_clean) hz
  unfold kernel
  rw [ite_eq_left hf]
  have g := Classical.epsilon_spec (p.trip hf.src)
  exact (le_total _ _).elim (e h g) fun le => (e g h le).symm

lemma kernel_sm (hf : Free b.shell b.O z z') :
    Sm (Function.uncurry (kernel b)) (z, z') := by
  obtain ⟨s, h⟩ := p.trip hf.src
  have g : Sm Prod.swap (z, z') :=
    Eventually.of_forall fun _ => contDiffAt_snd.prodMk contDiffAt_fst
  refine (((p.beam hf h).line_sm (p.weightSm h)).comp (f := Prod.swap) (x := (z, z')) g).congr ?_
  exact ((p.floor.free_nhds hf).and (continuousAt_fst.eventually (p.trip_ev h))).mono
    fun _ hw => p.kernel_eq hw.1 hw.2

/-! ## Shifting both endpoints -/

lemma shift_path (z : Sky) (k : ℤ) (t : ℝ) :
    b.path (z.shift (k * b.P)) t = b.path z t + tx (k * b.P) 0 := by
  unfold Scope.path
  rw [Sky.t_shift, add_right_comm, Sky.atTime_shift, p.shift_g]
  rfl

lemma shift_u (k : ℤ) (x) :
    b.τ.u.uncurry (x + tx (k * b.P) 0) = b.τ.u.uncurry x := by
  simp only [Ground.uncurry_apply, sp_add, sp_tx, add_zero]
  exact congrFun (p.per_u k _) _

lemma shift_weight (z : Sky) (k : ℤ) :
    b.weight (z.shift (k * b.P)) = b.weight z := by
  funext t
  unfold Scope.weight Scope.emitCoef
  rw [Sky.t_shift, add_right_comm, Sky.atTime_shift, p.shift_g, mul_add (2 : ℝ) _ ((k:ℝ)*_),
    mul_add (2 : ℝ) z.t ((k:ℝ)*_), add_sub_add_right_eq_sub]
  dsimp only
  rw [Sky.src_shift, p.shift_g, Sky.shift]
  dsimp only
  rw [p.shift_u]

omit p [Tracks] [Cal.SiteCore] in
lemma sm_periodic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} {x v} (hp : Function.Periodic f v) (h : Sm f x) :
    Sm f (x + v) := by
  have hg : Sm (fun y => y + -v) (x + v) :=
    Eventually.of_forall fun _ => contDiffAt_id.add contDiffAt_const
  rw [← add_neg_cancel_right x v] at h
  exact (h.comp (f := fun y => y + -v) hg).congr (Eventually.of_forall fun _ => (hp.neg _).symm)

lemma shift_trip (h : Trip b z s) (k : ℤ) : Trip b (z.shift (k * b.P)) s := by
  rw [Trip, Sky.t_shift, add_right_comm]
  refine ⟨by rw [Sky.t_shift]; exact add_lt_add_left (Scope.Segment.pos h) _, h.ne, ?_, ?_, ?_⟩
  · apply (Sky.throughTo_shift _ (U := b.punctured ∩ room) ?_).mpr
    · rw [p.shift_g]; exact h.through
    · intro x
      simp [p.shift_punctured, sp_add, room]
  · rw [Sky.atTime_shift, p.shift_g]
    exact (p.shift_gap k _).symm ▸ h.outside
  · rw [Sky.t_shift]
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + k * b.P := ⟨_, (sub_add_cancel ..).symm⟩
    obtain ⟨hg, hu⟩ := h.sm u (by simpa using ht)
    rw [Sky.atTime_shift, p.shift_g]
    exact ⟨sm_periodic (congrFun (p.shift_g k)) hg, sm_periodic (p.shift_u k) hu⟩

end Terrain

lemma pull_shoots {I : Set ℝ} {u : Sq (V 4 → G)} {f : V 4 → V 4} {r : ℝ → V 4}
    (h : Shoots I u (f ∘ r)) (hf : ContDiff ℝ ∞ f) (hr : ∀ t ∈ I, Sm r t) :
    Shoots I (u ∘ f) r := by
  have H (t) (ht : t ∈ I) (ξ : V 4 →L[ℝ] ℝ)
      (co : ξ (deriv r t) = 0 ∨ t ∈ frontier I)
      (η : V 4 →L[ℝ] ℝ) (ne : η ≠ 0)
      (he : η.comp (fderiv ℝ f (r t)) = ξ) :
      RF u (f (r t)) η := by
    apply h.rf t ht _ ne
    rw [((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hr t ht).cd.differentiableAt (by simp)).hasDerivAt).deriv]
    rw [← he] at co
    exact co
  have g (t) (ht : t ∈ I) : Transverse u f (r t) :=
    ⟨Eventually.of_forall fun _ => hf.contDiffAt, h.weak t ht, H t ht 0 (.inl rfl)⟩
  refine ⟨h.compact, hr, fun t ht => (g t ht).pull_weak,
    fun t ht ξ ne co => (g t ht).pull_rf ne fun η he => H t ht ξ co η ?_ he⟩
  rintro rfl
  exact ne (he.symm.trans (by simp))

namespace Terrain

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma kernel_shift (hf : Free b.shell b.O z z') (k : ℤ) :
    kernel b (z.shift (k * b.shell.P)) (z'.shift (k * b.shell.P)) = kernel b z z' := by
  obtain ⟨s, h⟩ := p.trip hf.src
  have g := (p.floor.free_shift _ _ k).mpr hf
  rw [← p.hut.period] at g ⊢
  let f := fun x : V 4 => x + tx (k * b.P) 0
  have h' := p.shift_trip h k
  have H := p.shoots g h'
  rw [p.kernel_eq g h', p.kernel_eq hf h, p.shift_weight]
  rw [show b.path (z.shift (k * b.P)) = f ∘ b.path z from funext (p.shift_path z k)] at H ⊢
  exact (pull_shoots H (contDiff_id.add contDiff_const)
    (p.shoots hf h).sm).line_same (p.shoots hf h) (fun _ => (p.weightSm h).sm)
    (fun _ _ => p.testing.R_shift (p.geom.O_recv hf.dst) k _)

/-! ## Tail -/

lemma green (hf : Free b.shell b.O z z') (h : Trip b z s) :
    Shoots (Icc 0 s) (b.testerG z') (b.path z) ∧
      remainder (kernel b) b.responses z z' =
      Distr.line (Icc 0 s) (b.testerG z') (b.path z) (b.weight z) := by
  have hz := p.geom.O_recv hf.dst
  have e := p.testing.remainder hz
  have rep := p.testing.G_rep hz
  have R' := p.shoots hf h
  obtain ⟨B, eq⟩ := p.reply.B_line hf.src h (b.C z')
  have g := R'.sub B
  have H : Shoots (Icc 0 s) (b.testerG z') (b.path z) :=
    ⟨g.compact, g.sm, fun _ _ => rep.weak _, fun _ ht _ ne co =>
      rep.rf_of_clean ((e _).clean (g.rf _ ht _ ne co).clean)⟩
  refine ⟨H, ?_⟩
  have w := fun t (ht : t ∈ Icc 0 s) => (p.weightSm h).sm ht
  rw [H.line_same g w (fun _ _ => e _), R'.line_sub B w, eq, dotProduct_comm,
    remainder, p.kernel_eq hf h]
  rfl

lemma late (h : Trip b z s) (k : ℕ)
    (hf : Free b.shell b.O z (z'.shift (k * b.P))) :
    Shoots (Icc 0 s) (b.late k z') (b.path z) ∧
      remainder (kernel b) b.responses z (z'.shift (k * b.P)) =
        Real.exp (-b.η * (k * b.P)) •
          Distr.line (Icc 0 s) (b.late k z') (b.path z) (b.weight z) := by
  obtain ⟨g, eq⟩ := p.green hf h
  refine ⟨g.smulR _, ?_⟩
  unfold Scope.late
  rw [eq, g.line_smul (fun _ => (p.weightSm h).sm), smul_smul, ← Real.exp_add,
    neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

lemma tail (hz : z ∈ b.O) (hz' : z' ∈ b.O)
    (k : Hy ℕ) (hk : Near atTop k)
    (q : Hy (Sky × Sky)) (hq : Near (𝓝 (z, z')) q) :
    AllJetAt .base (Real.exp (-b.η * (k * b.shell.P)))
      (fun w : Sky × Sky =>
        remainder (kernel b) b.responses w.1 (w.2.shift (k * b.shell.P))) q := by
  obtain ⟨s, h⟩ := p.trip hz
  obtain ⟨U, hU, V, hV, hf⟩ := p.floor.long hz hz'
  rw [← p.hut.period] at hf ⊢
  have fee : Ev (∀ x ∈ U, ∀ y ∈ V, Free b.shell b.O x (y.shift (k * b.P))) := hk hf
  have hr := p.geom.O_recv hz'
  have H : Beam (Icc 0 s) (b.late k) b.path z' z := by
    refine ⟨p.pathSm h, ⟨_, prod_mem_nhds hV (inter_mem hU (p.trip_ev h)),
      fee.mono fun free _ mem => (p.late mem.2.2 k (free _ mem.2.1 _ mem.1)).1⟩,
      fun _ _ => p.wf.late_param hk hr _, fun t ht ξ ne co => ?_⟩
    obtain ⟨v, rfl⟩ := dotDual.surjective ξ
    have nv : v ≠ 0 := fun eq => ne (by rw [eq, map_zero])
    exact p.wf.late_clean hk hr (h.throughAt ht).finish nv
      (p.not_trapped hz h ht nv co)
  have A := H.line_jet (p.weightSm h) q.swap (hq.snd.prodMk hq.fst)
  have S : AllJetAt .base 1 Prod.swap q :=
    .of_near (contDiffAt_snd.prodMk contDiffAt_fst) hq
  have B := (S.comp_left A).const_smul (c := Real.exp (-b.η * (k * b.P))) .rfl
  simp only [mul_one] at B
  have hv : Ev (((U ∩ {z | Trip b z s}) ×ˢ V) ∈ 𝓝 q) :=
    hq (eventually_mem_nhds_iff.mpr (prod_mem_nhds (inter_mem hU (p.trip_ev h)) hV))
  exact B.congr ((fee.and hv).mono fun ⟨free, m⟩ =>
    mem_of_superset m fun _ mem => (p.late mem.1.2 k (free _ mem.1.1 _ mem.2)).2)

end Terrain

/-! ## Windowing -/

section
variable {u v : Sq (V 4 → G)} {g : V 4 → ℝ} {x : V 4}

lemma weak_mul (h : Distr.Weak u x) (hg : Sm g x) :
    Distr.Weak (fun y => g y • u y) x :=
  h.clm_apply (hg.smul (.const (.id ℝ G)))

lemma same_mul (h : u =ᵈ[x] v) (hg : Sm g x) :
    (fun y => g y • u y) =ᵈ[x] (fun y => g y • v y) :=
  h.clm_apply (hg.smul (.const (.id ℝ G)))

lemma pair_mul (u : Sq (V 4 → G)) (g : V 4 → ℝ) (a : V 4 → G →L[ℝ] ℝ) :
    pair (fun y => g y • u y) a = pair u (fun y => g y • a y) := by
  simp only [pair, Distr.eval, map_smul, smul_apply]

lemma clear_zero (hz : g =ᶠ[𝓝 x] 0) : Clear (fun y => g y • u y) x :=
  fun _ ne => (RF.zero ne).congr (hz.mono fun _ hy _ => hy.symm ▸ zero_smul ..)

lemma shoots_mul {I : Set ℝ} {r : ℝ → V 4} (h : Shoots I u r)
    (hg : ∀ t ∈ I, Sm g (r t)) : Shoots I (fun y => g y • u y) r :=
  ⟨h.compact, h.sm, fun _ ht => weak_mul (h.weak _ ht) (hg _ ht),
    fun _ ht _ ne co => (h.rf _ ht _ ne co).smul (hg _ ht)⟩

variable {u' : Sky → Sq (V 4 → G)} {ξ : V 4 →L[ℝ] ℝ}

lemma param_mul (h : Param u' z x) (hg : ∀ y, Sm g y) :
    Param (fun z => fun y => g y • u' z y) z x := by
  refine h.mono fun p hp w hw => ?_
  obtain ⟨⟨s, hs, hs'⟩, ha⟩ := hp w hw
  refine ⟨⟨s, hs, hs'.mono fun m y hy => weak_mul (m y hy) (hg _)⟩, fun a h => ?_⟩
  simp_rw [pair_mul]
  exact ha _ (h.smul_left (hg _).cb)

lemma clean_mul (h : ParamClean u' z x ξ) (hg : ∀ y, Sm g y) :
    ParamClean (fun z => fun y => g y • u' z y) z x ξ :=
  h.mono fun _ hp w hw => (hp w hw).smul (hg _).cb

lemma clean_zero (hz : g =ᶠ[𝓝 x] 0) (ne : ξ ≠ 0) :
    ParamClean (fun z => fun y => g y • u' z y) z x ξ :=
  ((continuousAt_snd.fst.eventually hz.eventually_nhds).and
    (continuousAt_snd.snd.eventually (eventually_ne_nhds ne))).mono fun _ hp _ _ =>
      HSame.pclean (.of_eq fun _ hy => Ev.mono (hy hp.1) fun he _ =>
        (congrArg (· • _) he).trans (zero_smul ..)) (PClean.zero hp.2)
end

namespace Terrain

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma meet_near (ho : Ordered b.shell b.O z z') {P : Sky → Sky → ℝ → Prop}
    (hp : ∀ t, Meet b z z' t → ∀ᶠ q in 𝓝 ((z, z'), t), P q.1.1 q.1.2 q.2) :
    ∀ᶠ q in 𝓝 (z, z'), ∀ t, Meet b q.1 q.2 t → P q.1 q.2 t := by
  obtain ⟨s, h⟩ := p.trip ho.src
  suffices ∀ᶠ q in 𝓝 (z, z'), ∀ u ∈ Icc 0 s, Meet b q.1 q.2 (q.1.t+u) →
      P q.1 q.2 (q.1.t+u) by
    filter_upwards [this, p.floor.ordered_nhds ho,
      continuousAt_fst.eventually (p.trip_ev h)] with q g order trip t meet
    have ht := p.meet_mem order meet trip
    have a := g (t - q.1.t) ⟨sub_nonneg.mpr ht.1.le,
      (sub_le_iff_le_add').mpr ht.2.le⟩
    rw [add_sub_cancel] at a
    exact a meet
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
  have ct : ContinuousAt (fun q => q.1.1.t + q.2) ((z, z'), u) :=
    (Sky.continuous_t.continuousAt.comp continuousAt_fst.fst).add continuousAt_snd
  rcases le_or_gt (z.t + u) z'.t with le | gt
  · have a := h.throughAt hu
    by_cases he : (z.atTime b.g (z.t+u)).1 = (z'.atTime b.g (z.t+u)).1
    · exact ((continuousAt_fst.prodMk ct).eventually
        (hp _ ⟨le_add_of_nonneg_right hu.1, le, a.mono warm_chamber, he⟩)).mono fun _ g _ => g
    · have a' := p.incoming (p.geom.O_recv ho.dst) le
      have ca := (continuousAt_fst.fst.prodMk ct).tendsto
      have ca' := (continuousAt_fst.snd.prodMk ct).tendsto
      exact (((a.livesTo.continuousAt.fst.tendsto.comp ca).prodMk_nhds
        (a'.livesTo.continuousAt.fst.tendsto.comp ca')).eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds he)).mono
        fun _ ne m => (ne m.eq).elim
  · exact (((Sky.continuous_t.continuousAt.comp continuousAt_fst.snd).prodMk ct).eventually
      (isOpen_lt continuous_fst continuous_snd |>.mem_nhds gt)).mono
      fun _ lt m => (not_lt_of_ge m.right lt).elim

lemma window_shoots {g : V 4 → ℝ} (hg : ∀ x, Sm g x)
    (ho : Ordered b.shell b.O z z') (h : Trip b z s)
    (hz : ∀ t, Meet b z z' t → g =ᶠ[𝓝 (z.atTime b.g t).1] 0) :
    Shoots (Icc 0 s) (fun y => g y • b.testerR z' y) (b.path z) where
  compact := isCompact_Icc
  sm _ := (p.pathSm h).sm
  weak _ _ := weak_mul ((p.testing.R (p.geom.O_recv ho.dst)).weak _) (hg _)
  rf t ht _ ne co := by
    by_cases m : Meet b z z' (z.t+t)
    · exact clear_zero (hz _ m) _ ne
    exact (p.safe ho h ht m ne co).1.smul (hg _)

lemma window_sm {g : V 4 → ℝ} (hg : ∀ x, Sm g x)
    (ho : Ordered b.shell b.O z z') (h : Trip b z s)
    (hz : ∀ t, Meet b z z' t → g =ᶠ[𝓝 (z.atTime b.g t).1] 0) :
    Sm (fun q => Distr.line (Icc 0 s) (fun y => g y • b.testerR q.1 y)
      (b.path q.2) (b.weight q.2)) (z', z) := by
  suffices Beam (Icc 0 s) (fun w => fun y => g y • b.testerR w y) b.path z' z from
    this.line_sm (p.weightSm h)
  refine ⟨p.pathSm h, ?_, fun _ _ => param_mul
    (p.testing.R_param (p.geom.O_recv ho.dst) _) hg, fun t ht _ ne co => ?_⟩
  · have H : ∀ᶠ q in 𝓝 (z, z'), ∀ t, Meet b q.1 q.2 t → g =ᶠ[𝓝 (q.1.atTime b.g t).1] 0 :=
      p.meet_near ho (P := fun w _ t => g =ᶠ[𝓝 (w.atTime b.g t).1] 0) fun t m =>
        ((m.through.livesTo.continuousAt.fst.tendsto.comp (show
          ContinuousAt (fun q => (q.1.1, q.2)) ((z, z'), t) from
          continuousAt_fst.fst.prodMk continuousAt_snd)).eventually
          (hz t m).eventually_nhds)
    exact ⟨_, (continuousAt_snd.prodMk continuousAt_fst).eventually
      ((p.floor.ordered_nhds ho).and ((continuousAt_fst.eventually (p.trip_ev h)).and H)),
      ev_const.mpr fun _ hm => p.window_shoots hg hm.1 hm.2.1 hm.2.2⟩
  · by_cases m : Meet b z z' (z.t+t)
    · exact clean_zero (hz _ m) ne
    exact clean_mul (p.safe ho h ht m ne co).2 hg

/-! ## Local coefficients -/

variable {x : V 4}

lemma sliced (hx : x ∈ b.warm) : Sliced (b.g x) := (p.hut.warm_reg hx).sliced

lemma decode (hx : x ∈ b.warm) : b.g x = Reduced.decode (b.τ.u.uncurry x) :=
  p.hut.west (show sp x ∈ Ha.ki from hx.2.1.le.trans (by norm_num))

lemma good (hx : x ∈ b.warm) : Reduced.Good (b.τ.u.uncurry x) :=
  (Reduced.sliced_decode _).mp ((p.decode hx) ▸ p.sliced hx)

lemma principal (hx : x ∈ b.warm) :
    (b.lc x).a = (-((b.g x)⁻¹ 0 0))⁻¹ • (b.g x)⁻¹ := by
  rw [p.decode hx, ← Reduced.psym_decode]; rfl

omit p [Tracks] [Cal.SiteCore] in
lemma flight (hz : z.ThroughTo b.g b.warm t) :
    Sm (fun q : Sky × ℝ => q.1.atTime b.g q.2) (z, t) :=
  hz.livesTo.sm fun _ ht => (hz.sub ht).finish.2.2.1

omit p [Tracks] [Cal.SiteCore] in
private lemma recvAux (q : Sky × ℝ) {a : Sky × ℝ → Sky} {r : Sky → G} {u : V 4 → G}
    (ca : ContDiffAt ℝ ∞ a q) (cr : ContDiffAt ℝ ∞ r (a q)) (cu : ContDiffAt ℝ ∞ u (a q).1) :
    ContDiffAt ℝ ∞ (fun z i =>
      -(r (a z) ⬝ᵥ ten (fderiv ℝ Reduced.decode (u (a z).1) (Pi.single i 1)))) q := by
  have f : ContDiff ℝ ∞ Reduced.decode :=
    contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd contDiffAt_id
  have d : ContDiff ℝ ∞ (fderiv ℝ Reduced.decode) := f.fderiv_right (by simp)
  have cu' := cu.comp (f := fun z => (a z).1) q ca.fst
  refine contDiffAt_pi.mpr fun i => ?_
  have dh := (d.contDiffAt.comp q cu').clm_apply (contDiffAt_const (c := Pi.single i 1))
  exact ((cr.comp q ca).dotProduct (ten.contDiff.contDiffAt.comp q dh)).neg

lemma recvSm (hz : z.ThroughTo b.g b.warm t) :
    Sm (Function.uncurry b.receiveCoef) (z, t) := by
  refine (hz.eventually p.geom.warm_open).mono fun q h => ?_
  have s := (flight h).cd
  have c := Sky.cd_src (p.sliced h.finish) h.livesTo.finish.2 h.finish.2.2.1.cd
  exact recvAux q s c h.finish.2.2.2.cd

lemma emitSm (h : Trip b z s) (ht : t ∈ Icc 0 s) :
    Sm (fun q : Sky × ℝ => b.emitCoef q.1 (q.1.t+q.2)) (z, t) :=
  (p.weightSm h t ht).mono fun q hw =>
    (dotDual.symm.contDiff.contDiffAt.comp q hw).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (dotDual.symm_apply_apply _).symm)

lemma patchWarm (hz : z ∈ b.O) : b.warm \ b.τ.setup.locus ∈ 𝓝 z.1 :=
  mem_of_superset (p.geom.patch_open.mem_nhds hz.1) fun _ hx =>
    ⟨p.geom.heart_warm (p.geom.inside_heart (p.geom.patch_inside hx)), hx.2⟩

end Terrain

/-! ## Change of variables for beams -/

lemma tx_volume (m : ℕ) : MeasurePreserving (txCLE m) volume volume := by
  -- As in Laser.Core.Wave.
  refine .symm (txCLE m).symm.toHomeomorph.toMeasurableEquiv ?_
  change MeasurePreserving (txCLE m).symm volume volume
  have e : ⇑(txCLE m).symm = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext x
    change (x 0, sp x) = (x 0, fun i => x ((0 : Fin (m+1)).succAbove i))
    rw [Fin.succAbove_zero]; rfl
  rw [e]
  exact volume_preserving_piFinSuccAbove _ _

def pack : (Desk × ℝ) ≃L[ℝ] V 4 :=
  .trans (.trans (.prodComm ..) ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (txCLE 2)))
    (txCLE 3)

lemma pack_volume : MeasurePreserving pack volume volume :=
  (tx_volume 3).comp (((MeasurePreserving.id volume).prod (tx_volume 2)).comp
    Measure.measurePreserving_swap)

/-- Setup for testing a distribution against an emission along a
compact family of segments. Here `P` is a packing; `Y` in those
variables traces the rays. `D` is the emission, possibly localized. -/
structure Family (b : Scope e n)
    (Z : Desk → ℝ) (z : Desk → Sky) (s : ℝ) (g : V 4 → ℝ) (D : V 4 → G)
    (K : Set Desk) (S : Set (Desk × ℝ)) (P : Desk × ℝ → V 4) (Y : V 4 → V 4) : Prop where
  compact : IsCompact K
  cd : ContDiff ℝ ∞ Z
  support : Function.support Z ⊆ K
  sky : ∀ l ∈ K, Sm z l
  trip : ∀ l ∈ K, Trip b (z l) s
  sub : S ⊆ K ×ˢ Icc 0 s
  meas : MeasurableSet S
  pack : MeasurePreserving P volume volume
  emb : MeasurableEmbedding P
  diff : ∀ q ∈ S, DifferentiableAt ℝ Y (P q)
  path : ∀ q ∈ S, Y (P q) = b.path (z q.1) q.2
  inj : InjOn (fun q => b.path (z q.1) q.2) S
  density : ∀ q ∈ S,
    let w := z q.1
    let x := b.path w q.2
    |(fderiv ℝ Y (P q)).det| • D x =
      Z q.1 • g x • b.emitCoef w (w.t + q.2)
  outside : ∀ q ∈ K ×ˢ Icc 0 s, g (b.path (z q.1) q.2) ≠ 0 → q ∈ S
  cover : Function.support D ⊆ (fun q => b.path (z q.1) q.2) '' S

namespace Family

variable {Z : Desk → ℝ} {z : Desk → Sky} {s : ℝ} {g : V 4 → ℝ} {D : V 4 → G}
    {K : Set Desk} {S : Set (Desk × ℝ)} {P : Desk × ℝ → V 4} {Y : V 4 → V 4}
    (h : Family b Z z s g D K S P Y)
include h

local notation "w" => b.weight
local notation "r" => b.path

lemma cv_raw (u : V 4 → G) :
    (∫ x, D x ⬝ᵥ u x) =
      ∫ q in K ×ˢ Icc 0 s,
        let x := r (z q.1) q.2
        Z q.1 * w (z q.1) q.2 (g x • u x) := by
  dsimp only
  have diff y (hy : y ∈ P '' S) : HasFDerivWithinAt Y (fderiv ℝ Y y) (P '' S) y := by
    obtain ⟨_, hq, rfl⟩ := hy
    exact (h.diff _ hq).hasFDerivAt.hasFDerivWithinAt
  have inj : InjOn Y (P '' S) := by
    rintro _ ⟨_, h₁, rfl⟩ _ ⟨_, h₂, rfl⟩ he
    rw [h.path _ h₁, h.path _ h₂] at he
    exact congrArg P (h.inj h₁ h₂ he)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Y '' (P '' S)),
      integral_image_eq_integral_abs_det_fderiv_smul _
        (h.emb.measurableSet_image' h.meas) diff inj, h.pack.setIntegral_image_emb h.emb,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (h.compact.measurableSet.prod measurableSet_Icc) h.sub]
  · refine setIntegral_congr_fun h.meas fun q hq => ?_
    rw [h.path _ hq, ← smul_dotProduct, h.density _ hq, smul_dotProduct, smul_dotProduct,
      map_smul]
    rfl
  · rintro q ⟨hq, ne⟩
    rw [not_ne_iff.mp (mt (h.outside _ hq) ne), zero_smul, map_zero, mul_zero]
  · intro x hx
    have hd : D x = 0 := by
      by_contra ne
      obtain ⟨q, hq, rfl⟩ := h.cover ne
      exact hx ⟨_, ⟨_, hq, rfl⟩, h.path q hq⟩
    rw [hd, zero_dotProduct]

private lemma raw_to_line {X : Desk → ℝ → V 4} {W : Desk → ℝ → G →L[ℝ] ℝ}
    {v : Sq (V 4 → G)}
    (g₀ : ∀ l ∈ K, RaySm (Icc 0 s) X l)
    (g₁ : ∀ l ∈ K, RaySm (Icc 0 s) W l)
    (hu : ∀ l ∈ K, Shoots (Icc 0 s) v (X l)) :
    Conv (∫ q in K ×ˢ Icc 0 s, Z q.1 * W q.1 q.2 (v (X q.1 q.2)))
      (∫ l in K, Z l * Distr.line (Icc 0 s) v (X l) (W l)) := by
  let F : Sq (Desk → ℝ) := fun l => Z l * ∫ t in Icc 0 s, W l t (v (X l t))
  refine (conv_integral_tends (v := @F) h.compact (fun l hl => h.cd.contDiffAt.tendsCAt.mul
    ((hu l hl).line_tends (g₀ l hl) (g₁ l hl)))).2.congr ?_
  intro i
  let L := fun q : Desk × ℝ => Z q.1 * W q.1 q.2 (v (X q.1 q.2))
  change _ = ∫ q in K ×ˢ Icc 0 s, L q ∂(volume.prod volume)
  rw [setIntegral_prod L]
  · exact setIntegral_congr_fun h.compact.measurableSet fun _ _ =>
      (integral_const_mul _ _).symm
  · refine ContinuousOn.integrableOn_compact (h.compact.prod isCompact_Icc) ?_
    intro q hq
    exact ((h.cd.contDiffAt.comp q contDiffAt_fst).mul
      ((g₁ _ hq.1 _ hq.2).cd.clm_apply
        (((hu _ hq.1).weak _ hq.2).reps.cd.comp q (g₀ _ hq.1 _ hq.2).cd))).continuousAt.continuousWithinAt

variable [Tracks] [Cal.SiteCore]

lemma cv (p : Terrain b) {u : Sq (V 4 → G)}
    (hu : ∀ l ∈ K, Shoots (Icc 0 s) (fun y => g y • u y) (r (z l))) :
    dotPair u D = ∫ l, Z l *
      Distr.line (Icc 0 s) (fun y => g y • u y) (r (z l)) (w (z l)) := by
  have g₀ : ∀ l ∈ K, RaySm (Icc 0 s) (r ∘ z) l := by
    intro l hl t ht
    exact (p.pathSm (h.trip l hl) t ht).comp (f := fun q => (z q.1, q.2)) (x := (l, t))
      ((continuousAt_fst.eventually (h.sky _ hl)).mono fun q hq =>
        (hq.comp q contDiffAt_fst).prodMk contDiffAt_snd)
  have g₁ : ∀ l ∈ K, RaySm (Icc 0 s) (w ∘ z) l := by
    intro l hl t ht
    exact (p.weightSm (h.trip l hl) t ht).comp (f := fun q => (z q.1, q.2)) (x := (l, t))
      ((continuousAt_fst.eventually (h.sky _ hl)).mono fun q hq =>
        (hq.comp q contDiffAt_fst).prodMk contDiffAt_snd)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  swap
  · intro l hl
    rw [not_ne_iff.mp (mt (@h.support l) hl), zero_mul]
  exact Conv.sqlim_eq ((h.raw_to_line g₀ g₁ hu).congr (h.cv_raw u).symm)

end Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
