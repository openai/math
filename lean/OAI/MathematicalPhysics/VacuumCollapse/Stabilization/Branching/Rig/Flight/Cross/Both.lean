module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.Sight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.IVBaseTrack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseSetting
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross

/-!
# Flights to both ends

Part of the flight envelope and sight proofs, using the paired
chambers. In a header, pictures cover both tails of fake flights
and let us identify a collection of full clean rays. Exponential
budgets apply for strong convergence whenever the limiting launch
has two tail entries; fake picture rays come with nonfocusing
bounds too.
-/

noncomputable section
set_option autoImplicit false

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Flight

open Cal SmoothBranching.PRS SmoothBranching.Rig.Geo SmoothBranching.Geometry SmoothBranching.Bichar Set Filter SmoothBranching.Ultra
open SmoothBranching.Cyl hiding face
open SmoothBranching.Stab.Port
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances

/-! ## Double billing -/

lemma Heat.other {g : Hy Fabric} {g₀ : Fabric} {ν κ κ' : ℝ}
    {h h' : Hy Sheet} {h₀ h₀' : Sheet}
    (a : Heat false g g₀ ν h h₀ κ)
    (a' : Heat false (face true g) (face true g₀) ν h' h₀' κ') :
    Heat true g g₀ ν h' h₀' κ' :=
  ⟨⟨a'.seed.base, a.seed.live, a'.seed.live⟩,
    (a.target.and a'.target).mono fun ⟨w,e⟩ => ⟨e.base,w.live,e.live⟩,
    a.plus, a'.pos, a'.margin, a'.high⟩

section

variable {s : Shell} {t : Hy Shell}

/-- Wing choice on each ray. `P` flags when we're estimating lens too. -/
lemma pair_bill [LensAPI] [ChangeAPI] [Sheet.GentleHighAPI]
    {g : Hy Fabric} {g₀ : Fabric} {ν : ℝ} {x : Hy (V 4)} {p : Hy (V 3)}
    {x₀ : V 4} {p₀ : V 3} {B : Hy ℝ}
    (ha : ∀ b, Heat b g g₀ ν (side t b).sheet (side s b).sheet (side s b).κ)
    (hx : Near (𝓝 x₀) x) (hp : Near (𝓝 p₀) p) (hb : Near atTop B)
    (P : Prop)
    (he : ∀ b, ∃ τ, Entry b g₀ (side s b).sheet x₀ p₀ τ ∧
      (P → Focus b g₀ (side s b).sheet x₀ p₀ τ)) :
    Ev (∀ q, through g (x,p) q ∧ Bounds B ν (met g) x p q ∧
      (P → Flight.Lens B ν (met g) x p q)) := by
  refine ev_forall.mpr fun q => ?_
  obtain ⟨b, hq⟩ : ∃ b, Ev (toward b q ≤ toward b (x 0)) := by
    rcases ev_or.mp (Ev.of_forall (le_total q (x 0))) with h|h
    · exact ⟨false, h.mono fun h => by simpa⟩
    · exact ⟨true, h.mono fun h => by simpa⟩
  obtain ⟨τ,he,hf⟩ := he b
  have T : Track b g g₀ ν (side t b).sheet (side s b).sheet (side s b).κ x x₀ p p₀ :=
    ⟨ha b, hx, hp⟩
  obtain ⟨h₁,h₂⟩ := T.past_cases hb he hq
  refine ((T.entry he).and hq |>.mono fun ⟨e,hq⟩ => e.past hq).and (h₁.and ?_)
  by_cases h : P
  · exact (h₂ (hf h)).mono fun h _ => h
  · exact .of_forall (fun w => (h w).elim)

end

lemma good_full {g : Fabric} {x : V 4} {p : V 3} {c B ν : ℝ} {a : Half}
    (hc : 1 ≤ c)
    (ht : ∀ q, through g (x,p) q)
    (hb : ∀ q, Bounds B ν (met g) x p q) :
    Good c B ν (met g) a x p where
  segment _ q hq := ⟨hq, by rw [work_full hc]; exact ht q⟩
  future h := (h.not_ge hc).elim
  bounds q _ := hb q

public lemma shrink_full {g : Met} {x : V 4} {p : V 3} {c d B ν : ℝ} {a : Half}
    (hc : 1 ≤ c) (hd : 1 ≤ d) (h : Good d B ν g a x p) :
    Good c B ν g a x p where
  segment _ q hq := by
    simpa only [Segment, work_full hc, work_full hd] using h.segment (.inr hd) q hq
  future h := (h.not_ge hc).elim
  bounds q hq := h.bounds q (by simpa only [Segment, work_full hc, work_full hd] using hq)

lemma side_g (s b) : (side s b).g = face b s.g := by cases b <;> rfl

lemma side_f (s b) : (side s b).f = face b s.f := by cases b <;> rfl

lemma side_fi (s b) : (side s b).fi = PRS.Flight.shrink b s.f := by cases b <;> rfl

variable [SiteCore] [HeaderWorld] {φ : Farm} {r : ℝ} {s : Shell} {b : Bool} {u v : Sky}
    (H : Header φ r s)
include H

public lemma side_header (b : Bool) : Header φ r (side s b) := by
  cases b
  · exact H
  · exact H.rev

public lemma side_actual (b : Bool) : Side b s.g where
  base := (side_g ..) ▸ (side_header H b).base
  live := H.live
  side := (side_g ..) ▸ (side_header H b).live

lemma side_fake (b : Bool) : Side b s.f where
  base := (side_f ..) ▸ (side_header H b).base_f
  live := H.live_f
  side := (side_f ..) ▸ (side_header H b).live_f

lemma entries_actual {x : V 4} {p : V 3} (hs : Sails s r x p) (b : Bool) :
    ∃ τ, Entry b s.g (side s b).sheet x p τ := by
  cases b
  · exact sails_entry H hs
  · obtain ⟨τ,ht,hr,ha⟩ := hs.other.exists
    exact ⟨τ, side_actual H true, ht, hr, ha⟩

lemma tracks (b : Bool) (x : V 3) (hx : rad x ≤ φ.rho) : PRS.Flight.Track s.f b x := by
  cases b
  · exact H.track x hx
  · exact (PRS.Flight.track_face _ false x).mp (H.rev.track x hx)

variable [HeaderFace]

lemma paired_sheet (b : Bool) : PRS.Flight.sheet s.f b = (side s b).sheet :=
  H.course.toBasic.eq_valid (side_fi s b ▸ (side_header H b).arena_f.setting.valid)
    fun t x => ((side_header H b).front.band t x).2.le.trans (by norm_num [PRS.Flight.radius])

lemma entries_fake (P : Picture s.f b u v) (c : Bool) :
    ∀ᶠ τ in atBot, Entry c s.f (side s c).sheet v.1 v.2 τ ∧
      Focus c s.f (side s c).sheet v.1 v.2 τ := by
  rw [← paired_sheet H c]
  refine (P.tail c (by norm_num : (0.11:ℝ) < 0.114) (H.course.small c)).mono fun τ ⟨hr,ha,hk⟩ => ?_
  have e : Entry c s.f (PRS.Flight.sheet s.f c) v.1 v.2 τ :=
    ⟨side_fake H c, P.through _, hr, ha⟩
  refine ⟨e, ?_, fun t ht => P.lens _ (fun h => ht.ne (congrArg (toward c) h))⟩
  intro w hw; rw [← e.vertical]; exact hk w hw

section

variable [HeaderStrong] [ChangeAPI] [LensAPI] [Sheet.GentleHighAPI]
    {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
    {B : Hy ℝ} (hb : Near atTop B)
include ht hb

public lemma duet_actual {x₀ : V 4} {p₀ : V 3}
    {x : Hy (V 4)} {p : Hy (V 3)}
    (hx : Near (𝓝 x₀) x) (hp : Near (𝓝 p₀) p)
    (hs : Sails s r x₀ p₀) :
    Ev (∀ a, Good (cutAll 0.203) B (rate φ.θ.S) (met t.g) a x p) := by
  have h (b) : Heat b t.g s.g (rate φ.θ.S) (side t b).sheet (side s b).sheet (side s b).κ := by
    cases b
    · exact heat_actual H ht
    · exact (heat_actual H ht).other (heat_actual H.rev ht.rev)
  refine (pair_bill h hx hp hb False ?_).mono fun hq _ =>
    good_full (cutAll_pos _).le (fun q => (hq q).1) fun q => (hq q).2.1
  intro b
  obtain ⟨τ,e⟩ := entries_actual H hs b
  exact ⟨τ,e,False.elim⟩

public lemma duet_bill (P : Picture s.f b u v)
    {w : Hy Sky} (hw : Near (𝓝 v) w) :
    Ev (∀ q, through t.f w q ∧
      Bounds B (rate φ.θ.S) (met t.f) w.1 w.2 q ∧
      Flight.Lens B (rate φ.θ.S) (met t.f) w.1 w.2 q) := by
  have h (b) : Heat b t.f s.f (rate φ.θ.S) (side t b).sheet (side s b).sheet (side s b).κ := by
    cases b
    · exact heat_fake H ht
    · exact (heat_fake H ht).other (heat_fake H.rev ht.rev)
  refine (pair_bill h hw.fst hw.snd hb True ?_).mono fun hq q =>
    ⟨(hq q).1, (hq q).2.1, (hq q).2.2 trivial⟩
  intro b
  obtain ⟨τ,e,f⟩ := (entries_fake H P b).exists
  exact ⟨τ,e,fun _ => f⟩

public lemma duet_fake [Geo.API] {x₀ : V 4} {p₀ : V 3}
    {x : Hy (V 4)} {p : Hy (V 3)} {a : Half}
    (hx : Near (𝓝 x₀) x) (hp : Near (𝓝 p₀) p)
    (h₀ : TubeStart φ a x₀ p₀) :
    Ev (Flight.Cone (cutAll r) B (rate φ.θ.S) (met t.f) a x p) := by
  obtain ⟨u,K,-,he⟩ := tube_cast (v := (x₀,p₀)) H.course.toBasic H.track
    H.farm.rho_lt h₀.tube (unit_ne h₀.unit)
  have P := K.picture
  rw [he] at P
  exact (duet_bill H ht hb P (hx.prodMk hp)).mono fun h =>
    ⟨good_full (cutAll_pos _).le (fun q => (h q).1) (fun q => (h q).2.1),
      fun q _ => (h q).2.2⟩

end

omit [HeaderFace] in
public lemma duet_clash [ChangeAPI] [Geo.API] {x x' : V 4} {p p' : V 3} {a : Half} {q : ℝ}
    (hx : TubeStart φ a x p) (hx' : TubeStart φ a x' p')
    (h : x = x' ∨ (Lor.ofSlice s.fi).Chron (shell 0 Sector.R) (toI x) (toI x'))
    (ha : 0 ≤ a.sign * (q - x 0)) (ha' : 0 ≤ a.sign * (q - x' 0))
    (hn : q ≠ x 0) (hn' : q ≠ x' 0)
    (he : pos (met s.f) x p q = pos (met s.f) x' p' q) :
    x = x' ∧ p = p' := by
  obtain ⟨u,K,hu,hv⟩ := tube_cast (v := (x,p)) H.course.toBasic H.track
    H.farm.rho_lt hx.tube (unit_ne hx.unit)
  obtain ⟨u',K',hu',hv'⟩ := tube_cast (v := (x',p')) H.course.toBasic H.track
    H.farm.rho_lt hx'.tube (unit_ne hx'.unit)
  have hl : |a.sign| = 1 := by cases a <;> simp
  have hnz := abs_pos.mp (hl.ge.trans_lt' (by norm_num))
  have hm := K.unique (q := q) K' (by rw [hu,hu']; exact h.imp_left (congrArg _)) hl
  rw [hv,hv'] at hm
  obtain ⟨rfl,hdir⟩ := hm
    (ha.lt_of_ne' (mul_ne_zero hnz (sub_ne_zero.mpr hn)))
    (ha'.lt_of_ne' (mul_ne_zero hnz (sub_ne_zero.mpr hn'))) he
  exact ⟨rfl, unit_eq hx.unit hx'.unit hdir⟩

/-! ## From sight to clean ray -/

omit H [SiteCore] [HeaderWorld] [HeaderFace] in
lemma side_clean {z : V 4} (hz : z ∉ (side s b).dirty) (hr : rad (sp z) ≤ 0.211) :
    s.g =ᶠ[𝓝 (into b z)] s.f := by
  apply face_inj_germ (b := b) (into_ne b z)
  rw [into, turn_turn, ← side_g, ← side_f]
  exact Shell.eq_off hr hz

omit [HeaderWorld] in
lemma beyond {z : V 4} (hz : 0 < s.sheet.gap z) : φ.rho ≤ rad (sp z) := by
  have h := (H.front.band (z 0) (angle (sp z))).1.trans (sub_pos.mp hz)
  exact (H.farm.rho_lt.trans ((show _ < (0.0995:ℝ) by norm_num).trans h)).le

/-- Opposite closed sheet-interior lies at strict away times and is
therefore missed by picture rays. -/
public lemma picture_avoids (P : Picture s.f b u v) {z : V 4} {q : ℝ}
    (he : (atQ s.f v q).1 = into (!b) z) :
    0 < (side s (!b)).sheet.gap z := by
  by_contra! h
  have hr := (sub_nonpos.mp h).trans_lt
    ((side_header H (!b)).front.band (z 0) (angle (sp z))).2
  have hi := inside_117 (hr.le.trans (by norm_num))
  have he' : q = slice (!b) (z 0) :=
    (congrFun he 0).trans (time_inside (u := (z,0)) s.f (!b) hi)
  have hq : 0 ≤ toward b q := by
    have hn : toward (!b) q < 0 := by rw [he', toward_slice]; exact qTime_neg _
    cases b
    · simpa using hn.le
    · simpa using hn.le
  obtain ⟨t,-,hg,-,ht⟩ := P.away q hq
  rw [← ht] at he
  rw [paired_sheet H, into_injective _ he] at hg
  exact hg.not_ge h

variable [ChangeAPI] [Geo.API] (hs : Sight φ (side s b) u.1 u.2)
include hs

omit [HeaderFace] in
public lemma picture_sight : Picture s.f b u (toCart s.g b u) := by
  have K : Cast (φ.θ.S / 2) s.p s.f b u :=
    ⟨H.course.toBasic, tracks H b _ hs.tube, hs.ne⟩
  have hi := inside_117 (hs.tube.trans (H.farm.rho_lt.le.trans (by norm_num)))
  have he : toCart s.g b u = toCart s.f b u := by
    have ha := phase_cart (u := u) H.live (side_actual H b).side hi
    have hf := phase_cart (u := u) H.live_f (side_fake H b).side hi
    have h := congrArg Prod.snd (ha.trans hf.symm)
    exact Prod.ext rfl h
  rw [he]
  exact K.picture

variable [BeamAPI]

lemma sight_clean (q : ℝ) :
    s.g =ᶠ[𝓝 (atQ s.f (toCart s.g b u) q).1] s.f := by
  have P := picture_sight H hs
  rcases le_total (toward b q) 0 with hq|hq
  · obtain ⟨t,ht,he⟩ := P.home q hq
    have hy : FakeI (side s b) u.1 u.2 (PRS.Flight.home s.f b u t).1 := by
      unfold FakeI
      rw [side_fi]
      exact RayOn.of_through ht
    have hv := (side_header H b).beams.visionI hs
    rw [← he]
    exact side_clean (hv.clean (hv.fake.mpr hy)) (hy.mem.2.trans (by norm_num [Sector.R]))
  · obtain ⟨t,-,hg,hr,he⟩ := P.away q hq
    rw [paired_sheet H] at hg
    have h := side_header H (!b)
    rw [← he]
    exact side_clean (h.notMem_dirty (beyond h hg)) (hr.trans (by norm_num))

public lemma complete_sight (q : ℝ) :
    let w := toCart s.g b u
    through s.g w q ∧ s.g =ᶠ[𝓝 (atQ s.g w q).1] s.f ∧ atQ s.g w q = atQ s.f w q := by
  intro w
  let U := {z ∈ X | s.g =ᶠ[𝓝 z] s.f}
  have t := (picture_sight H hs).through q
  have ht : Through (met s.f) U w.t w.phase q :=
    ⟨t.lives, fun a ha => ⟨t.mem a ha, sight_clean H hs a⟩⟩
  obtain ⟨ht',he⟩ := ht.congr (g' := met s.g) fun _ hz =>
    hz.2.mono fun _ h => congrArg EAlg.mat h
  exact ⟨ht'.mono (fun _ hz => hz.1), ht'.finish.2, congrArg (Sky.ofPhase q) he⟩

omit hs in
/-- A sight from side I has, in particular, actual tail entries on the second side.
To see the chamber `Approaches` condition there, transfer the tracking ray:
it stays outside the sheet and hence away from dirt. -/
public lemma other_entry (h : Sight φ s u.1 u.2) :
    let w := toCart s.g false u
    ∀ᶠ τ in atBot, Entry true s.g s.rev.sheet w.1 w.2 τ := by
  intro w
  have P := picture_sight H (b := false) (u := u) h
  filter_upwards [entries_fake H P true] with τ heτ
  have he : Entry true s.f s.rev.sheet w.1 w.2 τ := heτ.1
  let e := phase true s.f w.1 w.2 τ
  let f := ray s.rev.fi τ e
  have high {t : ℝ} (ht : t ≤ τ) : φ.rho ≤ rad (sp (tx t (f t).1)) := by
    have hi := bay_in (he.past_i ht).finish
    have hr : (atQ s.f w (slice true t)).1 = into true (tx t (f t).1) := by
      change tx _ (ray (met s.f) (w.1 0) (sp w.1,w.2) _).1 = _
      rw [(he.continues ht).2]
      exact (into_inside true hi).symm
    exact beyond H.rev (picture_avoids H P hr)
  let U := {z | s.rev.i =ᶠ[𝓝 z] s.rev.fi}
  have tf {t : ℝ} (ht : t ≤ τ) : Through s.rev.fi U τ e t := by
    have t' := he.past_i ht
    refine ⟨t'.lives, fun a ha => ?_⟩
    exact H.rev.eq_i (high ((uIcc_of_ge ht ▸ ha).2))
      ((bay_shell (t'.mem a ha)).2.trans (by norm_num [Sector.R]))
  have tg {t : ℝ} (ht : t ≤ τ) := (tf ht).congr (g' := s.rev.i) fun _ hz => hz
  have ha : s.rev.sheet.Approaches s.rev.i τ e := by
    have ha' : s.rev.sheet.Approaches s.rev.fi τ e := he.approaches
    refine ⟨fun _ ht => (tg ht).1.lives, ha'.defect.congr' ?_⟩
    filter_upwards [eventually_le_atBot τ] with t ht
    rw [pRay,pRay,(tg ht).2]
  obtain ⟨ht,-,heq⟩ := complete_sight H (b := false) (u := u) h (slice true τ)
  have hp : phase true s.g w.1 w.2 τ = e := by
    have hp := congrArg Sky.phase heq
    unfold atQ Sky.atTime at hp
    rw [Sky.phase_ofPhase, Sky.phase_ofPhase] at hp
    change entry s.g w true τ = entry s.f w true τ
    rw [entry,entry,hp]
  exact ⟨side_actual H true, ht, hp.symm ▸ he.small, hp.symm ▸ ha⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross
