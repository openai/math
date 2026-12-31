module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Chorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverPress

/-!
# Finishing Tone

For ADS qscreen. We finish with snapping and Taylor estimates,
using the regular painted fields. At the end: assembly of
`ToneTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Chorus.Setting
open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]
variable {S : Scope X} {m : K} {j v w : ℝ}
variable (s : Setting S m j)
variable {g h f : X → LabTen} {n : ℕ} {a : X}

/-! ## Adding adjustments -/

variable [HearTheory]

theorem line_congr (p : s.Same f h) (hf : S.Line m j n v f) :
    S.Line m j n v h where
  field := hf.field.congr s.valid s.mass fun a ha θ x _ => by
    simp only [pitch, p a ha]
  symm a ha := p a ha ▸ hf.symm a ha
  invt a ha := p a ha ▸ hf.invt a ha
  radial a ha := p a ha ▸ hf.radial a ha
  coef1 a ha := p a ha ▸ hf.coef1 a ha
  atf a ha := p a ha ▸ hf.atf a ha
  odd a ha := p a ha ▸ hf.odd a ha

include s

theorem lyric_price (hf : S.Lyric m j 0 v f) (ha : a ∈ S.F.dom)
    (θ) {x} (hx : x ∈ fieldSet m) : Price v (f a θ x) :=
  (hf.field_zero.eval s.valid s.mass a ha).price θ x hx

variable [SecNorm] [SolverOps] [SolverTheory]

section
variable [ArcTheory] [KmanTheory] [GenericTheory] [LinearTheory]

theorem adjust_song (hg : S.Song m j w g) (hw : 0 < w)
    (hl : S.Line m j 0 w (f - g)) :
    S.Song m j w f where
  line := by
    rw [← sub_add_sub_cancel f g S.bg]
    exact s.add_line (hl.mono hw.le) hg.line
  det := by
    obtain ⟨p, hp, d⟩ := hg.det
    refine ⟨_, lt_min hw hp, fun a ha θ x hx => ?_⟩
    have u : Price w (f a θ x - g a θ x) := s.lyric_price hl.toLyric ha θ hx
    have t := s.lyric_price (s.song_lyric hg) ha θ hx
    have v := (t.via (u.mono hw.le)).det_sub_unit t u
    exact (v.mono (min_le_left ..)).sub_trans ((d a ha θ x hx).mono (min_le_right ..))
  outer a ha θ x hx hX :=
    Price.sub_trans (s.lyric_price hl.toLyric ha θ hx) (hg.outer a ha θ x hx hX)

end

/-! ## Snap and its linearization

Use the fact (Clef) that the painted fields receive exactly
the same corrections as the original ones.
-/

variable [Cal.ZoomTheory] [Collar.Theory] [KShellTheory]

section
variable {s}

theorem Tune.snap (p : s.Tune w g) (hw : toll S.F.k ≤ w) :
    s.Tune (w - toll S.F.k / 10) (S.snap g) := by
  refine ⟨s.hot_solver.snap hw p.metric, ?_⟩
  intro a b r hs
  have t := s.valid.sync hs
  have e : S.F.strip a = S.F.strip b := t.strip
  simp only [Scope.snap, Family.snap, e]
  exact InRegister.snap (p.synced hs).coef t.rel (p.harmony hs) _

theorem Tune.dsnap (p : s.Tune (toll S.F.k) g) (q : s.Stem v h) :
    s.Stem (v - toll S.F.k / 10) (S.dsnap g h) := by
  refine ⟨s.hot_solver.dsnap p.metric q.variation, ?_⟩
  intro a b r hs
  have t := s.valid.sync hs
  have e : S.F.strip a = S.F.strip b := t.strip
  simp only [Scope.dsnap, Family.dsnap, e]
  exact InRegister.dsnap (p.synced hs).coef t.rel (q.synced hs).coef (q.harmony hs) _

end

variable [ArcTheory] [KmanTheory] [GenericTheory] [LinearTheory] [PhasePaletteTheory]

theorem snap (hg : S.Song m j w g) (hw : toll S.F.k ≤ w) :
    S.Song m j (w - toll S.F.k / 10) (S.snap g) ∧
    S.OnTune (S.snap g) ∧
    ∀ a ∈ S.F.dom, S.drive (S.snap g) a = S.drive g a := by
  have p := s.tune_track hg hw
  have u := s.cover_track g
  refine ⟨?_, u.snap.onTune.mp ?_, ?_⟩
  · have t := s.toll_pos
    have le : w - toll S.F.k / 10 ≤ w := by linarith only [t]
    have hp := (p.snap hw).sub (p.mono le)
    exact s.adjust_song (hg.mono le) (by linarith only [t, hw])
      (s.line_congr u.same_snap hp.line)
  · exact fun _ ha => (s.protocol ha).snap_clean ((p.mono hw).eval ha)
  · intro a ha
    rw [← u.snap.drive a ha, ← u.drive a ha]
    exact (s.protocol ha).snap_drive ((p.mono hw).eval ha)

theorem dsnap (hh : S.Line m j n v h) (le : n ≤ 4)
    (hg : S.Song m j (toll S.F.k) g) (hc : S.OnTune g) :
    S.Hold m j n (v - S.bend) g (S.dsnap g h) ∧
    ∀ a ∈ S.F.dom, S.dDrive (S.dsnap g h) a = S.dDrive h a := by
  have p := s.tune_track hg le_rfl
  have u := s.cover_track g
  have q := s.stem_paint hh le
  have l := s.cover_paint h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have d := (p.dsnap q).sub (q.mono (by linarith only [s.toll_pos]))
    have hd := s.line_congr (u.same_dsnap l) d.line
    rw [← sub_add_cancel (S.dsnap g h) h]
    apply s.add_line
    · exact (hd.raise s.valid s.mass (Nat.zero_le n)).mono
        (by linarith only [s.whisper_cost, s.toll_pos])
    · exact hh.mono (by unfold bend; linarith only [s.kpos])
  · intro a ha
    rw [show g a = S.snap g a from (snap_clean _ _ (hc a ha)).symm]
    exact (u.snap.cleanVar (u.dsnap l) ha).mp
      ((s.protocol ha).dsnap_clean (p.eval ha) (q.eval ha))
  · intro a ha
    rw [← (u.dsnap l).dDrive a ha, ← l.dDrive a ha]
    exact (s.protocol ha).dsnap_drive (p.eval ha) (q.eval ha)

end Chorus.Setting
end

/-! ## Taylor on regular fills

Echo already provides Taylor, including Lipschitz comparison of the
actions of two derivatives on the **same** variation. We include a
version comparing two different variations (at clean base metrics;
our use only needs that). The three estimates travel together:
for the field, equation and momentum.
-/

section
namespace Chorus
open ZoomCalc Wave Wave.Lab Echo

variable [Request] [Design] [Block] [Loom]

def Triple (v : ℝ) (g h : LabTen) (p : WallTen) : Prop :=
  PriceT v g ∧ PriceT v h ∧ Price v p

variable {v w : ℝ} {g h : LabTen}

theorem Triple.mono {p} (t : Triple v g h p) (le : w ≤ v) : Triple w g h p :=
  ⟨t.1.mono le, t.2.1.mono le, t.2.2.mono le⟩

theorem Triple.sub_trans {g₁ g₂ h₁ h₂ : LabTen} {p p₁ p₂ : WallTen}
    (t : Triple v (g - g₁) (h - h₁) (p - p₁))
    (u : Triple v (g₁ - g₂) (h₁ - h₂) (p₁ - p₂)) :
    Triple v (g - g₂) (h - h₂) (p - p₂) :=
  ⟨t.1.sub_trans u.1, t.2.1.sub_trans u.2.1, t.2.2.sub_trans u.2.2⟩

variable {P : Plan} {k : ℝ} {σ : Speed} {g₀ h₀ : LabTen}

section
variable [SolverOps] (p : P.Protocol k σ) (hg : P.Metric k σ (toll k) g)
include p hg

theorem triple_lip (hg₀ : P.Metric k σ (toll k) g₀) (hd : PriceT w (g - g₀)) :
    let f := snap P.s σ g
    let f₀ := snap P.s σ g₀
    Triple (w - toll k) (f - f₀) (res σ.ν f - res σ.ν f₀) (mom σ f - mom σ f₀) :=
  ⟨p.snap_taylor.lip hg hg₀ hd,
    p.snap_res_taylor.lip hg hg₀ hd,
    p.snap_mom_taylor.lip hg hg₀ hd⟩

variable (hc : Clean σ.ν g)
include hc

section
variable (hg₀ : P.Metric k σ (toll k) g₀) (hc₀ : Clean σ.ν g₀)
  (hd : PriceT w (g - g₀)) (hh : P.Variation k σ v h)
include hg₀ hc₀ hd hh

theorem triple_sec (hv : toll k ≤ v) (le : w ≤ v) :
    let f := snap P.s σ (g + h)
    let l := dsnap P.s σ g₀ h
    Triple (v + w - toll k) (f - g - l)
      (res σ.ν f - res σ.ν g - linRes σ.ν g₀ l) (mom σ f - mom σ g - dmom σ g₀ l) := by
  have t := p.snap_taylor.sec hg hg₀ hd hh hv le
  have u := p.snap_res_taylor.sec hg hg₀ hd hh hv le
  have e := p.snap_mom_taylor.sec hg hg₀ hd hh hv le
  rw [snap_clean _ _ hc] at t u e
  rw [snap_clean _ _ hc₀] at u e
  exact ⟨t, u, e⟩

theorem triple_dlip :
    let l := dsnap P.s σ g h
    let l₀ := dsnap P.s σ g₀ h
    Triple (v + w - toll k) (l - l₀)
      (linRes σ.ν g l - linRes σ.ν g₀ l₀) (dmom σ g l - dmom σ g₀ l₀) := by
  have u := p.snap_res_taylor.dlip hg hg₀ hd hh
  have e := p.snap_mom_taylor.dlip hg hg₀ hd hh
  rw [snap_clean _ _ hc, snap_clean _ _ hc₀] at u e
  exact ⟨p.snap_taylor.dlip hg hg₀ hd hh, u, e⟩

end

variable (ht : 0 < toll k)
include ht

theorem triple_linear (hh : P.Variation k σ v h) :
    let l := dsnap P.s σ g h
    Triple (v - 2 * toll k) l (linRes σ.ν g l) (dmom σ g l) := by
  have u := p.dsnap hg hh
  have cv := p.dsnap_clean hg hh
  rw [snap_clean _ _ hc] at cv
  have b : Triple (v - toll k / 10 - toll k) _ _ _ :=
    ⟨u.price.mono (sub_le_self _ ht.le), (p.linRes hg hc u cv).price, (p.dmom hg u).price⟩
  exact b.mono (by linarith only [ht])

variable [LinearTheory] [Cal.ZoomTheory] [Collar.Theory] [PhasePaletteTheory]
variable (hn : Price 0 σ.ν) {e : ℝ}
include hn

theorem triple_compare (hg₀ : P.Metric k σ (toll k) g₀) (hc₀ : Clean σ.ν g₀)
    (hd : PriceT w (g - g₀)) (hh : P.Variation k σ e h) (hh₀ : P.Variation k σ v h₀)
    (hp : PriceT (v + w) (h - h₀)) :
    let l := dsnap P.s σ g h
    let l₀ := dsnap P.s σ g₀ h₀
    Triple (v + w - 2 * toll k) (l - l₀)
      (linRes σ.ν g l - linRes σ.ν g₀ l₀) (dmom σ g l - dmom σ g₀ l₀) := by
  refine Triple.sub_trans ?_ ((triple_dlip p hg hc hg₀ hc₀ hd hh₀).mono (by linarith only [ht]))
  have hb := (hh.mono (min_le_left e v)).sub (hh₀.mono (min_le_right e v))
  obtain ⟨t, u, m⟩ := triple_linear p hg hc ht { hb with price := hp }
  rw [(dsnap_linear_tube _ _ _ hn).sub hh.ready.smoothTube hh₀.ready.smoothTube] at t u m
  have a := (p.dsnap hg hh).ready.toSmoothT
  have b := (p.dsnap hg hh₀).ready.toSmoothT
  have wall : shell 1 1 ⊆ shell 0 1 := fun _ hx => ⟨zero_le_one.trans hx.1, hx.2⟩
  rw [(dmom_linear _ _).sub (a.mono wall) (b.mono wall)] at m
  refine ⟨t, fun θ x hx => ?_, m⟩
  rw [Pi.sub_apply, Pi.sub_apply,
    ← (linRes_linear hg.ready.toFitG θ (Trim.shell_full.symm ▸ hx)).sub a b]
  exact u θ x hx

end

/-! Also compatibility. -/

variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
  [LinearTheory] [Box.StepTheory]

theorem drift_compare (hr : P.Run k σ) (hg : P.Metric k σ (toll k) g)
    (hg₀ : P.Metric k σ (toll k) g₀) (hd : PriceT w (g - g₀))
    (hh : P.Bulk k h) (hh₀ : P.Bulk k h₀)
    (hq : PriceT v h₀) (hp : PriceT (v + w) (h - h₀)) :
    PriceT (v + w - toll k) (divB σ.ν g h - divB σ.ν g₀ h₀) := by
  refine PriceT.sub_trans ?_ (hg.divB_lip hr hg₀ hd hh₀ hq)
  intro θ x hx
  rw [Pi.sub_apply, Pi.sub_apply, ← (divB_linear _ _ _ hx).sub hh.smoothT hh₀.smoothT]
  exact hg.divB_price hr (hh.sub hh₀) hp θ x hx

end Chorus
end

/-! ## Taylor on outer bands

Transfer the Taylor estimates above, by the agreements of Clef.
The painted fields have the prices required to do this: given
prices only for X≥½ for the original fields, the painting gives
those prices on the cylinder.
-/

section
namespace Chorus.Setting
open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]
variable {S : Scope X} {m : K} {j v w : ℝ}
variable (s : Setting S m j)
variable {g h : X → LabTen} {n : ℕ} {a : X}
variable {g₀ h₀ : X → LabTen} {n₀ : ℕ} {e e₀ : ℝ}

theorem Same.sub {s : Setting S m j} {A : Type} [Sub A] {f f' g g' : X → A}
    (u : s.Same f f') (l : s.Same g g') :
    s.Same (f - g) (f' - g') :=
  fun a ha => congrArg₂ (· - ·) (u a ha) (l a ha)

section
variable {p p₀ : X → WallTen}

theorem transfer (u : s.Cover g g₀) (l : s.Cover h h₀) (d : s.Same p p₀)
    (t : ∀ a ∈ S.F.dom, Triple v (g a) (h a) (p a)) :
    S.Margin m j 1 v g₀ ∧ S.Margin m j 1 v h₀ ∧
    ∀ a ∈ S.F.dom, Price v (p₀ a) :=
  ⟨u.margin (fun a ha => (t a ha).1), l.margin (fun a ha => (t a ha).2.1),
    fun a ha => d a ha ▸ (t a ha).2.2⟩

theorem transfer_sec (u : s.Same g g₀) (l : s.Cover h h₀) (d : s.Same p p₀)
    (t : ∀ a ∈ S.F.dom, Triple v (g a) (h a) (p a)) :
    (∀ a ∈ S.F.dom, PriceT v (g₀ a)) ∧ S.Margin m j 1 v h₀ ∧
    ∀ a ∈ S.F.dom, Price v (p₀ a) :=
  ⟨fun a ha => u a ha ▸ (t a ha).1, (s.transfer (.of_same u) l d t).2⟩

end

include s

theorem bend_budget : 2 * toll S.F.k ≤ S.bend := by
  unfold toll bend
  linarith only [s.kpos]

theorem bend_one : toll S.F.k ≤ S.bend := by
  linarith only [s.bend_budget, s.toll_pos]

theorem paint_distance (hd : S.Margin m j (1 / 2) w (h - h₀))
    (ha : a ∈ S.F.dom) :
    PriceT w (S.paint j h a - S.paint j h₀ a) := by
  have t := s.paint_price hd a ha
  rwa [paint_sub] at t

theorem track_distance (hd : S.Margin m j (1 / 2) w (g - g₀))
    (ha : a ∈ S.F.dom) :
    PriceT w (s.track g a - s.track g₀ a) := by
  rw [← Pi.sub_apply, track_sub]
  exact s.paint_price hd a ha

variable [HearTheory]

theorem paint_var (hh : S.Line m j n e h) (le : n ≤ 4)
    (hq : S.Margin m j (1 / 2) v h) (ha : a ∈ S.F.dom) :
    ((S.hot j).plan a).Variation S.F.k (S.σ a) v (S.paint j h a) :=
  ((s.stem_paint hh le).reprice (s.paint_price hq)).eval ha

theorem paint_reg (hh : S.Lyric m j n e h) (le : n ≤ 4)
    (ha : a ∈ S.F.dom) :
    ((S.hot j).plan a).Bulk S.F.k (S.paint j h a) :=
  (s.paint_lyric hh le).2.bulk.bulk a ha

variable [SecNorm] [SolverOps] [SolverTheory]

theorem tracked (hg : S.Song m j (toll S.F.k) g) (ha : a ∈ S.F.dom) :
    ((S.hot j).plan a).Metric S.F.k (S.σ a) (toll S.F.k) (s.track g a) :=
  (s.tune_track hg le_rfl).eval ha

variable (hg : S.Song m j (toll S.F.k) g) (hg₀ : S.Song m j (toll S.F.k) g₀)
include hg hg₀

section
variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
  [LinearTheory] [Box.StepTheory]

theorem divB_compare (hh : S.Lyric m j n e h) (le : n ≤ 4)
    (hh₀ : S.Lyric m j n₀ e₀ h₀) (le₀ : n₀ ≤ 4)
    (hd : S.Margin m j (1 / 2) w (g - g₀))
    (hq : S.Margin m j (1 / 2) v h₀) (hp : S.Margin m j (1 / 2) (v + w) (h - h₀)) :
    S.Margin m j 1 (v + w - S.bend) (S.divB g h - S.divB g₀ h₀) := by
  apply (((s.cover_track g).divB (s.cover_paint h)).sub
    ((s.cover_track g₀).divB (s.cover_paint h₀))).margin
  intro a ha
  exact (drift_compare (s.strike.run_hot.eval a ha)
    (s.tracked hg ha) (s.tracked hg₀ ha) (s.track_distance hd ha)
    (s.paint_reg hh le ha) (s.paint_reg hh₀ le₀ ha)
    (s.paint_price hq a ha) (s.paint_distance hp ha)).mono
    (sub_le_sub_left s.bend_one _)

end

variable [Cal.ZoomTheory] [Collar.Theory]

theorem snap_lip (hd : S.Margin m j (1 / 2) w (g - g₀)) :
    S.Margin m j 1 (w - S.bend) (S.snap g - S.snap g₀) ∧
    S.Margin m j 1 (w - S.bend) (S.res (S.snap g) - S.res (S.snap g₀)) ∧
    ∀ a ∈ S.F.dom, Price (w - S.bend) (S.mom (S.snap g) a - S.mom (S.snap g₀) a) := by
  have u := (s.cover_track g).snap
  have l := (s.cover_track g₀).snap
  refine s.transfer (u.sub l) (u.res.sub l.res) (u.mom.sub l.mom) (fun _ ha => ?_)
  exact (triple_lip (s.protocol ha)
    (s.tracked hg ha) (s.tracked hg₀ ha) (s.track_distance hd ha)).mono
    (sub_le_sub_left s.bend_one _)

variable (hc : S.OnTune g) (hc₀ : S.OnTune g₀)
  (hh : S.Line m j n e h) (le : n ≤ 4)
include hc hc₀ hh le

theorem snap_sec (hd : S.Margin m j (1 / 2) w (g - g₀))
    (hq : S.Margin m j (1 / 2) v h) (hv : toll S.F.k ≤ v) (hw : w ≤ v) :
    let k := S.dsnap g₀ h
    let p := S.snap (g + h)
    (∀ a ∈ S.F.dom, PriceT (v + w - S.bend) (p a - g a - k a)) ∧
    S.Margin m j 1 (v + w - S.bend) (S.res p - S.res g - S.linRes g₀ k) ∧
    ∀ a ∈ S.F.dom, Price (v + w - S.bend) (S.mom p a - S.mom g a - S.dmom g₀ k a) := by
  have u := s.cover_track g
  have l := s.cover_track g₀
  have d := s.cover_paint h
  have p := (u.add d).snap
  have k := l.dsnap d
  have t := (u.add d).same_snap.sub (l.same_dsnap d)
  simp only [← sub_sub, sub_sub_sub_cancel_right] at t
  refine s.transfer_sec t ((p.res.sub u.res).sub (l.linRes k))
    ((p.mom.sub u.mom).sub (l.dmom k)) (fun a ha => ?_)
  exact (triple_sec (s.protocol ha)
    (s.tracked hg ha) (u.onTune.mpr hc a ha)
    (s.tracked hg₀ ha) (l.onTune.mpr hc₀ a ha)
    (s.track_distance hd ha) (s.paint_var hh le hq ha) hv hw).mono
    (sub_le_sub_left s.bend_one _)

variable [PhasePaletteTheory] [LinearTheory]

theorem dsnap_compare (hh₀ : S.Line m j n₀ e₀ h₀) (le₀ : n₀ ≤ 4)
    (hd : S.Margin m j (1 / 2) w (g - g₀))
    (hq : S.Margin m j (1 / 2) v h₀) (hp : S.Margin m j (1 / 2) (v + w) (h - h₀)) :
    let k := S.dsnap g h
    let k₀ := S.dsnap g₀ h₀
    S.Margin m j 1 (v + w - S.bend) (k - k₀) ∧
    S.Margin m j 1 (v + w - S.bend) (S.linRes g k - S.linRes g₀ k₀) ∧
    ∀ a ∈ S.F.dom, Price (v + w - S.bend) (S.dmom g k a - S.dmom g₀ k₀ a) := by
  have u := s.cover_track g
  have l := s.cover_track g₀
  have p := u.dsnap (s.cover_paint h)
  have q := l.dsnap (s.cover_paint h₀)
  refine s.transfer (p.sub q) ((u.linRes p).sub (l.linRes q)) ((u.dmom p).sub (l.dmom q))
    (fun a ha => ?_)
  exact (triple_compare (s.protocol ha)
    (s.tracked hg ha) (u.onTune.mpr hc a ha)
    s.toll_pos (s.valid.speed.ν.price a ha)
    (s.tracked hg₀ ha) (l.onTune.mpr hc₀ a ha)
    (s.track_distance hd ha)
    ((s.stem_paint hh le).eval ha) (s.paint_var hh₀ le₀ hq ha)
    (s.paint_distance hp ha)).mono (sub_le_sub_left s.bend_budget _)

end Chorus.Setting
end

/-! ## Conclusion -/

section
open ZoomCalc Wave Wave.Lab Echo Hear Chorus

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [KmanTheory] [GenericTheory] [KShellTheory]
  [Cal.ZoomTheory] [Collar.Theory] [LinearTheory] [DetuneTheory]
  [Box.StepTheory] [PaletteTheory] [PhasePaletteTheory] [HearTheory]
  [SecNorm] [SolverOps] [SolverTheory]

theorem Chorus.Setting.tones {X R : Type} [Reps X R] {S : Scope X} {m : K} {j : ℝ}
    (s : Setting S m j) : S.Tones m j where
  span := s.span
  det_field := s.det_field
  kBg_field := s.kBg_field
  bg_close := s.bg_close
  bg_master := s.bg_master
  master_hot := s.master_hot
  master_song := s.master_song
  master_key := s.master_key
  output := s.output
  fit_line := s.fit_line
  fit_song := s.fit_song
  add_lyric := s.add_lyric
  add_line := s.add_line
  add_hold := s.add_hold
  smul_lyric := s.smul_lyric
  smul_line := s.smul_line
  smul_hold := s.smul_hold
  song_lyric := s.song_lyric
  zero_lyric := s.zero_lyric
  child := s.child
  line_of_variation := s.line_of_variation
  paint_lyric := s.paint_lyric
  paint_line := s.paint_line
  paint_price := s.paint_price
  coef_paint := s.coef_paint
  drive := s.drive
  mom := s.mom
  dDrive := s.dDrive
  dmom := s.dmom
  snap := s.snap
  dsnap := s.dsnap
  res := s.res
  linRes := s.linRes
  divB := s.divB
  divB_paint g := s.divB_paint g
  divB_compare hg hg₀ := s.divB_compare hg hg₀
  snap_lip hg hg₀ := s.snap_lip hg hg₀
  dsnap_compare hg hg₀ hc hc₀ hh le := s.dsnap_compare hg hg₀ hc hc₀ hh le
  snap_sec hg hg₀ := s.snap_sec hg hg₀

theorem toneTheory : ToneTheory where
  tones hs hm := Setting.tones ⟨hs, hm⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.toneTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
