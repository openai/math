module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Picture
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ChartAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Playing probes at the principal station

Reflecting proof, ADS hcell and isynth. On a clean lane one may remove
the sky response, then superpose taps at small amplitude. The radial
derivative of occupation along the sky direction gives the induced
change in marginal, up to negligible tap terms.

* Uniform reference tap profile `choral`.
* `Echoing`: tap responses close to the references (`rattle`,
  `tap_error`). The extra small scale `ping` on tap marginals.
  Lesser bounds for other probes.
* `Sky`: sky differs by a small tap from radial scaling, for
  which we can use the unprojected orbital variation.
* `Dressing`: combining with the upstream principal estimates,
  reducing sharp cleanliness to the marginal conditions `Sharp`.
* `Satellite activation`: spill response main part narrow,
  correction wide. Collect into `readings`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
open ZoomCalc Ultra

open Angle Hart Reel Pack Tone WGeo Finset

section
variable [Zoom] {p : ℝ} {b : Budget} {M N : K} {u v : Wire} {n : ℕ}

theorem soft_wire (r : Ribbon p u) (a : ∀ φ, u φ ≲ₖ[b] M)
    (s : ∀ φ ψ, u φ - u ψ ≲ₖ[b] M * (φ-ψ)) :
    WireOK p b 1 M u :=
  ⟨r, ⟨r.lifts, a, (fun _ h φ => by simpa using s (φ+h) φ), by omega⟩⟩

variable [IntegrationTheory] [GenericTheory] [Wispy b] [ArcTheory]

theorem WireOK.ratio (h : WireOK p b n M u) (a : Spool p b n v) :
    WireOK p b n M (fun φ => u φ / (2 * v φ)) := by
  simp only [div_eq_mul_inv, mul_inv]
  exact (h.mul ((WireOK.const (show (2:K)⁻¹ ≲ₖ[b] 1 by kgrow [])).mul a.inverse.ok)).mono
    (by rw [one_mul, mul_one])

omit [ArcTheory] in
theorem wire_axpy (h : WireOK p b n M u) (g : WireOK p b n N v)
    {c} (l : c*N ≲ₖ[b] M) : WireOK p b n M (u + c • v) :=
  ⟨h.ribbon.add ((Ribbon.const _).mul g.ribbon),
    h.fret.add (((Fret.const .rfl).mul g.fret).mono l)⟩

theorem Brook.scale {v} (h : Brook p b n M v) (c : K) :
    Brook p b n (c*M) (c • v) :=
  (h.smul (.const _) (.const .rfl)).mono (by kgrow [])

end

variable [Request] [Design] [Block] [Loom] {i : Species} {s : Seat}

def parts (z : Vars) (i : Species) := z.u (col i)

theorem colnz (a : i ∈ active false) : col i ≠ 0 :=
  fun e => active_ns a (col_injective e)

theorem looking {z i q} (k : BandOK z i mar q) : Looking s z i (z.u i) where
  band j φ := ⟨_, (k.u j).band φ⟩
  same _ _ := rfl

abbrev Fits (s : Seat) (t : Tune) := t.Fits s.board ∧ Reel.softTune t

theorem fits_hush : Fits s .hush := ⟨trivial, trivial⟩

theorem fits_sky : Fits s .sky := ⟨trivial, trivial⟩

def Tap (s : Seat) (c : Clr) (t : K) := (Tune.tap c t).Fits s.board

variable {c : Clr} {t : K}

theorem Tap.active (τ : Tap s c t) : s.Active c := τ.1

theorem Tap.value (τ : Tap s c t) : t ≲ₖ[haze] 1 := τ.2

theorem Tap.good (τ : Tap s c t) : Fits s (.tap c t) := ⟨τ, trivial⟩

/-- Summed mass row. -/
def note (z : Vars) : Wire := ∑ i ∈ active false, ∑ j, z.m (col i) j

theorem note_add {x y z : Vars} {a : K} (e : x.m = y.m + a • z.m) :
    note x = note y + a • note z := by
  unfold note
  simp only [e, Pi.add_apply, Pi.smul_apply, sum_add_distrib, smul_sum]

variable [Selection] [Limit] [Hart.Theory]
  {p : Reel} {j : Fin 2} {x : Modulation} {z : Vars}

/-- Tap profile of the reference uniform response, per orbital row. -/
def chisel (p : Reel) (t : K) (i : Species) :=
  gleamQ (token p i 0) (width i 0) (p.U 0 i) (p.tapped t i)

def choral (p : Reel) (t : K) : Sheet :=
  ∑ i ∈ active false, ∑ _j : Fin 2, (2:K) • chisel p t i

def winkAt (p : Reel) (x : Modulation) (z : Vars)
    (i : Species) (j : Fin 2) (v : Pattern KC) :=
  shimmer (token p i x) (width i x) (p.U x i) (z.m (col i) j)
    (fun φ => z.f (col i) j φ / (2*bell i x φ)) v

theorem wink_eq [Book] [Prime] (a : i ∈ active false) (p : Reel) (α) (v) :
    wink (p.front α).base z (col i) j v = winkAt p (film p) z i j v := by
  rw [wink, fm i (used p a), fs a, fu i (used p a)]
  unfold droop
  rw [ff a]
  rfl

def ping (p : Reel) := (p.k ^ 2)⁻¹

omit [Loom] [Limit] [Hart.Theory] in
theorem Good.ping_small (h : Good p) : ping p ≲ₖ[haze] p.k⁻¹ := by
  unfold ping; kgrow [h.k_large]

structure Rattle (p : Reel) (t : K) (z : Vars) (i : Species) (j : Fin 2) : Prop where
  m : WireOK mar haze 2 (ping p) (z.m (col i) j)
  f : WireOK mar haze 2 (ping p) (z.f (col i) j)
  orb : TwinB mar haze 2 p.k⁻¹ (z.u (col i) j) (p.tapped t i)

theorem Rattle.flutter (r : Rattle p t z i j) (h : Good p) :
    Flutter z i j (parts z i j) 2 1 :=
  ⟨r.m.mono (by kgrow [h.ping_small, h.k_large]), r.f.mono (by kgrow [h.ping_small, h.k_large]),
   r.orb.left⟩

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [RibbonTheory]
  {M N : K} {n : ℕ} {v : Pattern KC}

omit [Selection] [Limit] [Hart.Theory] [RibbonTheory] in
theorem Flutter.axpy {a b : Vars} {w} {c}
    (u : Flutter a i j v n M) (d : Flutter b i j w n N)
    (m : z.m = a.m + c • b.m) (f : z.f = a.f + c • b.f)
    (l : c*N ≲ₖ[haze] M) :
    Flutter z i j (v + c • w) n M :=
  ⟨m.symm ▸ wire_axpy u.m d.m l, f.symm ▸ wire_axpy u.f d.f l,
    u.orb.add ((d.orb.scale _).mono l)⟩

omit [Selection] [Limit] [Hart.Theory] [IntegrationTheory] in
theorem flutter_calm (c : Calm z (col i) M M 1) (r : BandOK z (col i) mar 0) :
    Flutter z i j (parts z i j) 1 M :=
  ⟨soft_wire (r.m j) (c.m j) (c.m_sub j),
    soft_wire (r.f j) (by simpa using c.f j) (by simpa using c.f_sub j),
    Brook.lip (r.u j) (c.u j) (c.u_sub j)⟩

variable [ElemTheory] [FilterTheory] [TransferTheory]

theorem Upright.wink_mass {q} (u : Upright p x i) (b : ∀ φ, Band q (v φ)) (φ) :
    collect (winkAt p x z i j v) φ = z.m (col i) j φ :=
  collect_shimmer (u.band _) (b _) (u.unit _) (u.width'.pos _) (Run.reg u.run) _ _

theorem Upright.wink_run (u : Upright p x i)
    (r : Flutter z i j v n M) (L : 1 ≤ n) (H : n ≤ 2) :
    Run mar haze n M (winkAt p x z i j v) :=
  shimmer_run (u.m.down H).ok (u.width'.down H) (u.orb.down H)
    r.m (r.f.ratio (u.f.down H)) r.orb mar_valid L

theorem Rattle.wink_near (r : Rattle p t z i j) (h : Good p)
    (k : Kin p.k⁻¹ p x p 0 i) :
    Run mar haze 2 p.k⁻¹ (winkAt p x z i j (parts z i j) - (2:K) • chisel p t i) := by
  rw [winkAt, shimmer, add_sub_assoc, ← smul_sub]
  have a := gleam_twin k.money k.width' k.body r.orb mar_valid (by decide)
  intro
  exact (glint_run k.left.m.ok k.left.width' k.left.orb (r.m.mono h.ping_small)
    ((r.f.ratio k.left.f).mono h.ping_small) mar_valid (by decide)).add a.diff.twice

end

/-! ### Echoing a tap over test canvases -/

section
open ZoomCalc Ultra Angle Hart Reel Pack Tone WGeo Finset

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory]
  {p : Reel} {i : Species} {t : K}

theorem tap_brook [GenericTheory] (k : p.TapOK t) (a : i ∈ active false) :
    Brook mar haze 2 1 (p.tapped t i) := by
  rw [funext (k.const i a)]
  exact .flat (k.tame _ a _)

namespace Echo

variable [Loom]
  {y : Wire → Vars} (e : p.EchoOK t y) (a : i ∈ active false) (j : Fin 2)
include e a

theorem scent_m : Scent 2 2 (ping p) (fun V => (y V).m (col i) j) where
  slide v q φ := by
    unfold slide
    rw [e.shift v]
    change (y _).m _ _ (φ - -q) = _
    rw [sub_neg_eq_add]
  joint v l φ :=
    ((e.joint l v).m _ _).comp (LiftsOn.id.pair (.const _)) (fun _ m => m)
  fog v φ := (e.fog (fun _ => v.atD) v.fog _ a j φ).1

theorem scent_f : Scent 2 2 (ping p) (fun V => (y V).f (col i) j) where
  slide v q φ := by
    unfold slide
    rw [e.shift v]
    change (y _).f _ _ (φ - -q) = _
    rw [sub_neg_eq_add]
  joint v l φ :=
    ((e.joint l v).f _ _).comp (LiftsOn.id.pair (.const _)) (fun _ m => m)
  fog v φ := (e.fog (fun _ => v.atD) v.fog _ a j φ).2.1

theorem whiff [GenericTheory] (k : p.TapOK t) :
    Whiff 2 2 p.k⁻¹ (fun V => (y V).u (col i) j - p.tapped t i) where
  slide v q φ := by
    unfold slide
    rw [e.shift v]
    change (y _).u _ _ (φ - -q) - p.tapped t i φ = _
    rw [Pi.sub_apply, sub_neg_eq_add, k.const i a φ, k.const i a (φ+q)]
  joint v l φ :=
    (((e.joint l v).u _ _).comp
      (LiftsOn.id.fst.pair ((LiftsOn.const _).pair LiftsOn.id.snd))
      (fun _ m => m.1)).sub (LiftsOn.id.snd.post ((tap_brook k a).web.band φ).lifts)
  fog v φ := (e.fog (fun _ => v.atD) v.fog _ a j φ).2.2

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [RibbonTheory]
  [ElemTheory] [FilterTheory] [TransferTheory]

theorem rattle (k : p.TapOK t) (l : p.k⁻¹ ≲ₖ[haze] 1)
    {V z} (v : Soft V) (b : BandOK z (col i) mar 0)
    (matchup : z.m (col i) = (y V).m (col i) ∧ z.f (col i) = (y V).f (col i) ∧
      z.u (col i) = (y V).u (col i)) : Rattle p t z i j := by
  refine ⟨⟨b.m j, ?_⟩, ⟨b.f j, ?_⟩, ?_⟩
  · rw [matchup.1]
    exact (scent_m e a j).fret le_rfl v (matchup.1 ▸ b.m j)
  · rw [matchup.2.1]
    exact (scent_f e a j).fret le_rfl v (matchup.2.1 ▸ b.f j)
  rw [matchup.2.2]
  have u := tap_brook k a
  have d := (whiff e a j k).brook le_rfl v (Web.sub (matchup.2.2 ▸ b.u j) u.web)
  exact ⟨by simpa using u.add (d.mono l), u, d⟩

end Echo

namespace Good
variable [Loom] [Stages] (h : Good p)
include h

theorem choral_plain (k : p.TapOK t) : Plain (choral p t) := by
  refine .sum fun i a => .sum fun _ _ => .smul (fun y φ => ?_) _
  exact gleam_here (by rw [token0, token0]) (by rw [width_zero, width_zero])
    (h.state_flat _ _) (k.const i a φ) y

variable [GenericTheory] [ElemTheory] [IntegrationTheory]

theorem choral_mass (k : p.TapOK t) (φ) : collect (choral p t) φ = 0 := by
  rw [choral, collect_sum]
  refine sum_eq_zero fun i a => ?_
  let u := h.flat i
  rw [collect_sum]
  refine sum_eq_zero fun _ _ => ?_
  rw [collect_smul, chisel,
    collect_gleam (u.band _) ((tap_brook k a).web.band _) (u.unit _) (u.width'.pos _), mul_zero]

end Good
end

section
open ZoomCalc Ultra Angle Hart Reel Pack Tone WGeo Finset

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory] [Loom] [Book]
  [Through] [Prime]
  {p : Reel} {α : K} {i : Species} {r : Tune} {c : Clr} {t : K}
  {n : ℕ} {M : K}

/-- Full profile estimate on probe response and mass identity. -/
structure Plays (p : Reel) (α : K) (r : Tune) (n : ℕ) (M : K) : Prop where
  run : Run mar haze n M ((p.front α).stave r)
  marginal : collect ((p.front α).stave r) = note ((p.front α).hammer r)

namespace Good
variable [Deck] (h : Good p)
include h

theorem zero_tap (α) : Tap (p.front α) (col .broad) 0 :=
  ⟨h.awake (used p (broad_active _)) α, .zero⟩

theorem fits_shove (α) {δ} (a : High 0 δ) : Fits (p.front α) (.shove δ) :=
  ⟨⟨h.awake (used p (narrow_active _)) α, h.awake (used p (broad_active _)) α⟩, a⟩

theorem probe (g : Fits (p.front α) r) : p.Probe (p.front α) r ((p.front α).hammer r) :=
  (h.here α).stage.probe _ g.1 g.2

theorem castProbe (g : Fits (p.front α) r) :
    CastZ (active false) col (p.front α) ((p.front α).hammer r)
      (parts ((p.front α).hammer r)) where
  off a e := (h.probe g).off (h.not_awake a e α)
  look _ a := looking ((h.probe g).band _ (colnz a))

theorem silent (α) : (p.front α).stave .hush = 0 := by
  rw [Seat.stave, (h.probe fits_hush).hush rfl]
  funext y φ
  simp only [Seat.traceQ, mul_zero, smul_zero]
  exact (HasDifZ.const _).difZ

variable [Stages] [Cusp]
  [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [FilterTheory] [TransferTheory]
  [RibbonTheory]

theorem plays {v} (L : 1 ≤ n) (H : n ≤ 2)
    (k : CastZ (active false) col (p.front α) ((p.front α).hammer r) v)
    (d : ∀ i ∈ active false, ∀ j, Flutter ((p.front α).hammer r) i j (v i j) n M) :
    Plays p α r n M := by
  constructor <;> rw [Seat.stave, (h.cast α).traceQ k]
  · refine Pour.total fun i a => .total fun j _ => ?_
    rw [wink_eq a]
    exact (h.leaf a).wink_run (d i a j) L H
  · funext φ
    rw [collect_sum, note, Finset.sum_apply]
    refine sum_congr rfl fun i a => ?_
    rw [collect_sum, Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [wink_eq a]
    exact (h.leaf a).wink_mass (d i a j).orb.web.band φ

theorem plays_calm (g : Fits (p.front α) r)
    (d : ∀ i, i ≠ 0 → Calm ((p.front α).hammer r) i M M 1) :
    Plays p α r 1 M :=
  h.plays le_rfl (by decide) (h.castProbe g) fun i a _ =>
    flutter_calm (d _ (colnz a)) ((h.probe g).band _ (colnz a))

theorem plays_all (g : Fits (p.front α) r) : Plays p α r 1 1 :=
  h.plays_calm g (h.probe g).calm

theorem probe_lint (g : Fits (p.front α) r) {ρ} {a : K}
    (u : Pastiche p.ell ((p.front α).stave r) ρ)
    (sm : High 0 a) : Lint p.ell (a • ρ) :=
  ((h.plays_all g).run.scale a).lint h.gauge (by kgrow [sm]) (u.smul sm.price)

theorem shove_lint {δ} (sm : High 0 δ) {ρ}
    (u : Pastiche p.ell ((p.front α).stave (.shove δ)) ρ) : Lint p.ell ρ := by
  have g := h.fits_shove α sm
  obtain ⟨_, a, d⟩ := (h.probe g).shove rfl
  exact (h.plays_calm g d).run.lint h.gauge a u

section
variable (τ : Tap (p.front α) c t)
include τ

theorem rattle (a : i ∈ active false) (j) :
    Rattle p t ((p.front α).hammer (.tap c t)) i j := by
  obtain ⟨_, e⟩ := Stages.echo h τ.value
  exact Echo.rattle e a j (Stages.tap h τ.value) (by kgrow [h.k_large]) h.soft
    ((h.probe τ.good).band _ (colnz a))
    (e.agrees (h.here α).cloth (p.pose α) (α • p.wind) c τ.active _ a)

theorem plays_tap : Plays p α (.tap c t) 2 1 :=
  h.plays (by decide) le_rfl (h.castProbe τ.good)
    fun _ a j => (h.rattle τ a j).flutter h

theorem svar :
    Fret haze 2 (ping p) (note ((p.front α).hammer (.tap c t))) := by
  unfold note
  rw [show ∀ z : Vars, (∑ i ∈ active false, ∑ j, z.m (col i) j) =
    fun φ => ∑ i ∈ active false, ∑ j, z.m (col i) j φ by
      intro z; funext φ; simp only [Finset.sum_apply]]
  exact .sum fun _ a => .sum fun j _ => (h.rattle τ a j).m.fret

theorem tap_error :
    Run mar haze 2 p.k⁻¹ ((p.front α).stave (.tap c t) - choral p t) := by
  rw [Seat.stave, (h.cast α).traceQ (h.castProbe τ.good), choral]
  simp only [← sum_sub_distrib]
  refine Pour.total fun i a => .total fun j _ => ?_
  rw [wink_eq a]
  exact (h.rattle τ a j).wink_near h (h.reel_kin (used p a))

theorem choral_run : Run mar haze 2 1 (choral p t) := by
  rw [← sub_sub_cancel ((p.front α).stave (.tap c t)) (choral p t)]
  exact (h.plays_tap τ).run.sub ((h.tap_error τ).mono (by kgrow [h.k_large]))

end
end Good
end

/-! ### Sky -/

section
open ZoomCalc Ultra Angle Hart Reel Pack Tone WGeo Finset

variable [Request] [Design] [Block]

theorem across_self {u v : Plane} (a : kip2 u v = 0) : across u v = v := by
  simp [across, alongside, a]

theorem across_add (u v w : Plane) :
    across u (v + w) = across u v + across u w := by
  simp only [across, alongside, kip2_add_right, add_smul, add_sub_add_comm]

variable [Loom] [Book] [Prime] [Selection] [Limit] [Hart.Theory] [Through]
  {p : Reel} {α : K}

def skyMass (p : Reel) := note (p.skySlope p.hue)

namespace Good
variable [Deck] [Stages] [Cusp]
  [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [FilterTheory] [TransferTheory]
  [RibbonTheory]
  (h : Good p)
include h

theorem plays_sky (α) :
    Plays p α .sky 2 p.k⁻¹ ∧
    Fret haze 2 (nu * ping p) (note ((p.front α).hammer .sky) - skyMass p) := by
  let s := p.front α
  let c := col .broad
  let x := p.skySlope p.hue
  let y := s.hammer .sky
  let z := s.hammer (.tap c 0)
  have τ : Tap s c 0 := h.zero_tap α
  have k : p.SkyMatch p.hue y z := (h.here α).stage.sky _ τ.active
  obtain ⟨δ, sm, m, f, r⟩ := k.agrees
  change x.m = y.m - δ • z.m at m
  change x.f = y.f - δ • z.f at f
  have m' := (eq_sub_iff_add_eq.mp m).symm
  have f' := (eq_sub_iff_add_eq.mp f).symm
  let v := parts x + δ • parts z
  have orb i (a : i ∈ active false) (j) : Flutter y i j (v i j) 2 p.k⁻¹ :=
    (h.sky h.soft a j).axpy ((h.rattle τ a j).flutter h) m' f' (by rwa [mul_one])
  refine ⟨h.plays (by decide) le_rfl ?_ orb, ?_⟩
  · have g := h.castProbe (α := α) fits_sky
    refine ⟨g.off, fun i a => ⟨fun j φ => ⟨_, (orb i a j).orb.web.band φ⟩, ?_⟩⟩
    intro j φ
    let u := s.base.u (col i) j φ
    change across u (y.u _ _ _) = across u (x.u _ _ _ + δ • z.u _ _ _)
    have e : across u (x.u (col i) j φ) = y.u (col i) j φ - δ • z.u (col i) j φ := r ..
    rw [across_add, cross_smul, e, across_self, across_self, sub_add_cancel]
    · exact (h.probe τ.good).tangent ..
    · exact (h.probe (α := α) fits_sky).tangent ..
  · change Fret _ _ _ (note y - note x)
    rw [note_add m', add_sub_cancel_left]
    exact (Fret.const (sm.trans h.inv_nu)).mul (h.svar τ)

end Good
end

/-! ### Dressing with the sharp marginal estimates still as parameters -/

section
open scoped KArith
open ZoomCalc Ultra Angle Hart Reel Pack Tone WGeo Finset

section
variable [Zoom] {p : ℝ} {n : ℕ} {M N : K} {f : Sheet}
  [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]

theorem Run.gain (h : Run p haze n M f) {a : K} (l : a*M ≲ₖ[haze] N) :
    Run p haze n N (a • f) :=
  (h.scale a).mono l
end

variable [Request] [Design] [Block] [Selection]
  {p : Reel} {V : Wire}

/-- Normalized density variation from the uniformly occupied marginal. -/
def voice (p : Reel) (x : Modulation) : Wire :=
  fun φ => ∑ i ∈ active false, p.piece i * (x i φ).1

variable [Limit] [Hart.Theory] [Loom]

def singing (p : Reel) (V) := voice p (p.roll V)

omit [Loom] in
theorem sum_token (p : Reel) (V φ) :
    (∑ i ∈ active false, ∑ _j : Fin 2, token p i (p.roll V) φ) =
      p.σ + p.σ * singing p V φ := by
  conv_rhs => lhs; rw [← sum_mass p]
  rw [singing, voice, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i a => ?_
  rw [Fin.sum_univ_two, token, mass_eq a]
  karith

variable [Book] [Prime]

def raw (p : Reel) := singing p p.hue

/-- Euler-subtracted marginal defect from the uniform cell. -/
def washed (p : Reel) := raw p - gust (singing p) p.hue

structure Sharp (p : Reel) : Prop where
  primary : Zyg slot (raw p)
  second : ∀ v, Fret haze 2 (nu * ping p) (v - washed p) → Zyg slot v

def birch (p : Reel) : Sheet := p.σ⁻¹ • (broad p (film p) - broad p 0)

variable [Through] {α vert : K} {ρ ρ' : KS2 → K}

def rinse (p : Reel) (α : K) : Sheet := birch p - p.σ⁻¹ • (p.front α).stave .sky

namespace Good
variable (h : Good p)
include h

omit [Limit] [Hart.Theory] [Loom] [Book] [WGeo.Prime] [Through] in
theorem sig_price : Price 0 p.σ⁻¹ := by kgrow [h.sig_ok]

variable [Deck] [Stages] [Cusp]
  [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [FilterTheory] [TransferTheory]
  [RibbonTheory]

omit [ElemTheory] [FilterTheory] [TransferTheory] in
theorem washed_eq : washed p = raw p - p.σ⁻¹ • skyMass p := by
  unfold washed
  apply congrArg
  funext φ
  let V := p.hue
  have a : HasDifZ (fun t => p.σ + p.σ * singing p (puff V t) φ) 0 1 (skyMass p φ) := by
    simp only [← sum_token, skyMass, note, Finset.sum_apply]
    refine HasDifZ.sum fun i l => .sum fun j _ => ?_
    simpa only [m_eq (used p l)] using h.skym h.soft.toCanvas (col i) j φ
  change difZ (fun x => singing p (puff V x) φ) 0 1 = p.σ⁻¹ * skyMass p φ
  simpa only [smul_eq_mul, add_sub_cancel_left, inv_mul_cancel_left₀ h.sig_ne, sub_zero]
    using ((a.sub (.const p.σ)).const_smul p.σ⁻¹).difZ

theorem raw_mass : collect (birch p) = raw p := by
  funext φ
  have a : collect (broad p (film p)) φ = p.σ + p.σ * raw p φ := by
    rw [broad, collect_sum, raw, ← sum_token]
    refine sum_congr rfl fun i l => ?_
    rw [collect_sum]
    exact sum_congr rfl fun _ _ => (h.leaf l).collected _
  rw [birch, collect_smul, collect_sub, a, h.broad_collect, add_sub_cancel_left,
    inv_mul_cancel_left₀ h.sig_ne]

theorem washed_mass (α) :
    Fret haze 2 (nu * ping p) (collect (rinse p α) - washed p) := by
  rw [h.washed_eq]
  have a := h.plays_sky α
  have t : -p.σ⁻¹ ≲ₖ[haze] 1 := by kgrow [h.sig_ok]
  refine (((Fret.const t).mul a.2).mono (by rw [one_mul])).eq fun φ => ?_
  rw [Pi.sub_apply, rinse, collect_sub, h.raw_mass, collect_smul, a.1.marginal]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  karith

theorem raw_run : Run mar haze 2 p.k⁻¹ (birch p) :=
  Run.gain h.wide_run (by kgrow [h.sig_ok])

theorem washed_run (α) : Run mar haze 2 p.k⁻¹ (rinse p α) :=
  h.raw_run.sub (Run.gain (h.plays_sky α).1.run (by kgrow [h.sig_ok]))

variable (u : Pastiche p.ell ((p.front α).paint 0 0) ρ)
include u

theorem raw_paste : Pastiche p.ell (p.σ⁻¹ • broad p 0 + birch p) (p.σ⁻¹ • ρ) := by
  rw [birch, ← smul_add, add_sub_cancel, ← h.painted α]
  exact u.smul h.sig_price

theorem washed_paste (v : Pastiche p.ell ((p.front α).stave .sky) ρ') :
    Pastiche p.ell (p.σ⁻¹ • broad p 0 + rinse p α) (p.σ⁻¹ • (ρ - ρ')) := by
  rw [rinse, ← add_sub_assoc, smul_sub]
  exact paste_sub (h.raw_paste u) (v.smul h.sig_price)

variable [KmanTheory] [Tone.Cyl] (f : p.Finish vert) (s : Sharp p)
include f s

theorem color :
    Clean false p.ell vert (place p.ell (mount p.ell p.ts)) (p.σ⁻¹ • ρ) := by
  refine h.broad_clean f (u := 0) (fun _ _ => rfl) Pour.zero
    (fun _ => integralZ_zero _) h.raw_run (fun _ => h.raw_mass.symm ▸ s.primary) ?_
  rw [add_zero]
  exact h.raw_paste u

theorem clean (v : Pastiche p.ell ((p.front α).stave .sky) ρ') :
    Clean false p.ell vert (place p.ell (mount p.ell p.ts)) (p.σ⁻¹ • (ρ - ρ')) := by
  refine h.broad_clean f (u := 0) (fun _ _ => rfl) Pour.zero
    (fun _ => integralZ_zero _) (h.washed_run α)
    (fun _ => s.second _ (h.washed_mass α)) ?_
  rw [add_zero]
  exact h.washed_paste u v

theorem add_tap (v : Pastiche p.ell ((p.front α).stave .sky) ρ')
    {c t ρ'' a} (τ : Tap (p.front α) c t)
    (z : Pastiche p.ell ((p.front α).stave (.tap c t)) ρ'')
    (sm : a * K.sqrt K.logSize ≲ₖ[haze] 1) :
    Clean false p.ell vert (place p.ell (mount p.ell p.ts))
      (p.σ⁻¹ • (ρ - ρ') + a • ρ'') := by
  have l : a ≲ₖ[haze] nu := by unfold nu; kgrow [sm, haze_logSize, K.logSize_pos]
  have l' : a ≲ₖ[haze] 1 := by kgrow [l, h.cost_small, h.cost_nu]
  have k := Stages.tap h τ.value
  refine h.broad_clean f
    (v := rinse p α + a • ((p.front α).stave (.tap c t) - choral p t))
    ((h.choral_plain k).smul a)
    (Run.gain (h.choral_run τ) (by rw [mul_one]; exact l)) ?_
    ((h.washed_run α).add (Run.gain (h.tap_error τ) (a := a) (by kgrow [l'])))
    (fun _ => s.second _ ?_) ?_
  · intro φ; rw [collect_smul, h.choral_mass k, mul_zero]
  · refine ((h.washed_mass α).add ((Fret.const l).mul (h.svar τ))).eq fun φ => ?_
    rw [Pi.sub_apply, collect_add, collect_smul, collect_sub, h.choral_mass k,
      sub_zero, (h.plays_tap τ).marginal, Pi.sub_apply]
    karith
  · convert (h.washed_paste u v).add (z.smul (a := a) (by kgrow [l'])) using 1
    rw [smul_sub]
    abel

end Good
end

/-!
# Satellite activation and collection of principal profiles

Reflecting proof, ADS hcell. The satellite term on its own scale
is exactly the seed profile; the other part lives on the ordinary
width and is controlled with a few derivatives to spare for angular
synthesis.
-/

section
open ZoomCalc Ultra

open Angle Hart Reel Pack Tone WGeo Finset

variable [Request] [Design] [Block]

variable [Selection]

namespace Good
variable {p : Reel} (h : Good p)
include h

theorem top : p.r ≤ auxTop := h.sat_lo.trans h.sat_hi

theorem beam_width : auxTop - p.r ≤ mar := by unfold mar auxTop; price [h.r_lo]

theorem use_tip : p.meter.Use true p.r true false :=
  ⟨⟨le_refl _, h.top⟩, le_refl _, le_refl _, by simp⟩

theorem use_sat : p.meter.Use true auxTop false false :=
  ⟨⟨h.top, le_refl _⟩, by simp, le_refl _, by simp⟩

theorem size_k : p.size / p.k ≲ₖ[haze] 1 := by kgrow [h.size_bound, h.k_large]

end Good

variable [Loom]

variable [Book] [Limit] [Hart.Theory] [Prime] [Through]

def kick (p : Reel) (α) :=
  (p.front α).resolvent true (-(p.front α).tilt)

def dose (p : Reel) (α) :=
  (p.front α).resolvent false (-(p.front α).jdose)

namespace Good
variable [Deck] {p : Reel} {α : K} (h : Good p)
include h

theorem cast_fit {r sat q z}
    (u : ((p.front α).venue r sat q).Fit z) :
    CastZ (active false) col (p.front α) z (parts z) where
  off a e := (u.off (h.not_awake a e α)).1
  look _ _ := ⟨fun j φ => ⟨_, ((u.u _).web j).band φ⟩, fun _ _ => rfl⟩

theorem tip (α) : p.Tip (kick p α) := (h.here α).stage.tip

theorem active_sat (s : p.ts ≠ 0) (α) : (p.front α).Active 0 :=
  (h.here α).sat.mpr s

theorem kick_fit (α) :
    ((p.front α).venue p.r p.sat p.r).Fit (kick p α) :=
  let k := h.here α
  ((k.head.kernel h.use_tip).inv_pool ⟨k.resolution.tilt_fit.neg, by simp⟩).1

theorem dose_fit (s : p.ts ≠ 0) (α) :
    ((p.front α).venue p.r p.sat auxTop).Fit (dose p α) :=
  let k := h.here α
  ((k.head.kernel h.use_sat).inv_pool ⟨(k.head.dose rfl (h.active_sat s α)).1.neg, by simp⟩).1

end Good
end

open ZoomCalc Ultra Angle Hart Reel Pack Tone WGeo Finset

section
variable [Zoom] {p : ℝ} {u : Wire}

/-- Promotion drops to Lip since that's all we need. -/
theorem Spool.thin' (s : Spool p haze 2 u) : Spool p thin 1 u :=
  ⟨s.ribbon, s.pos, fun φ => by kgrow [s.lower φ],
    ⟨s.fret.lifts, fun φ => by kgrow [s.fret.val φ],
      fun _ a φ => by kgrow [s.fret.step (by decide) a φ], by omega⟩⟩

theorem lip_cost {t φ ψ : K} (a : Price 0 (t/(φ-ψ))) (e : φ = ψ → t = 0) :
    t ≲ₖ[thin] φ-ψ := by
  by_cases h : φ = ψ
  · rw [e h]; exact .zero
  kgrow [a, sub_ne_zero.mpr h]

theorem wire_thin (r : Ribbon p u) (t : Price 0 u)
    (s : ∀ φ ψ, Price 0 ((u φ - u ψ)/(φ-ψ))) :
    WireOK p thin 1 1 u :=
  soft_wire r (fun φ => by kgrow [t.apply φ])
    (fun φ ψ => (lip_cost (s φ ψ) (fun e => by rw [e, sub_self])).trans (by rw [one_mul]))

end

variable [Request] [Design] [Block] [Loom]

/-- The estimates for a degree-two wide profile response. -/
structure Wash (q : ℝ) (z : Vars) (i : Clr) (j : Fin 2) : Prop where
  m : WireOK mar thin 1 1 (z.m i j)
  f : WireOK mar thin 1 1 (z.f i j)
  val : Wet mar q 0 4 (z.u i j)
  lip : Wet mar q 1 3 (z.u i j)

variable [SobTheory] [GenericTheory]

omit [GenericTheory] in
theorem spill_wash {p : Reel} {z} (s : Spill z) (b : p.Broad z) {i} (a : i ≠ 0) (j) :
    Wash (auxTop-p.r) z i j := by
  have r := b.band i a
  have v : Wet mar (auxTop-p.r) 0 5 (z.u i j) :=
    ⟨r.u j, fun φ => by kgrow [s.u i a j φ], by omega⟩
  refine ⟨wire_thin (r.m j) ((s.m i a).apply j) (s.m_lip i a j),
    wire_thin (r.f j) ((s.f i a).apply j) (s.f_lip i a j),
    v.cut (by decide), ⟨r.u j, (v.cut (by decide)).val, fun _ φ ψ => ?_⟩⟩
  refine lip_cost (s.u_lip i a j φ ψ) ((sob_eq_zero (((r.u j).band φ).sub
    ((r.u j).band ψ)).softZ _).mpr ∘ (fun e => by funext; simp [e]))

variable [Book] [Prime] [Selection] [Limit] [Hart.Theory] [Through]
  [ArcTheory] [FilterTheory] [TransferTheory] [IntegrationTheory] [RibbonTheory] [ElemTheory]
  [Stages] [Deck] [Cusp]
  {p : Reel} {i : Species}

namespace Good
variable (h : Good p)
include h

theorem wet (a : i ∈ active false) : Wet mar 0 1 4 (p.U (film p) i) := by
  refine ⟨(h.leaf a).orb.web, ?_, ?_⟩ <;> rw [← fu i (used p a) 0 0]
  · intro φ
    exact ((schwartzCap_iff_sob.mp (((h.here 0).stage.calm (col i)).u 0 φ)).2 4).mono (wisp_le _)
  · intro _ φ ψ
    have t := (schwartzCap_iff_sob.mp (((h.here 0).stage.calm (col i)).u_sub 0 φ ψ)).2 4
    refine (t.mono (wisp_le _)).trans ?_
    kgrow [h.size_k]

variable [KIPTheory]

theorem pour_wink {z} (a : i ∈ active false) {j}
    (w : Wash (auxTop-p.r) z (col i) j) :
    Pour mar thin 1 2 1 (winkAt p (film p) z i j (parts z i j)) :=
  let u := h.leaf a
  shimmer_low (sub_nonneg.mpr h.top) h.beam_width
    u.m.thin'.ok u.width'.thin' ((u.orb.down (by decide)).larger (wisp_le _)) (h.wet a)
    w.m (w.f.ratio u.f.thin') w.val w.lip

variable (sat : p.ts ≠ 0)
include sat

omit [SobTheory] in
theorem spills (α) : Spills (p.front α) :=
  fun j => ⟨h.spillSource sat α j, h.spillWidth sat α j⟩

theorem wide_dose (α) : Pour mar thin 1 2 1 ((p.front α).traceQ 0 (dose p α)) := by
  rw [(h.cast α).traceQ (h.cast_fit (h.dose_fit sat _))]
  refine Pour.total fun i a => .total fun j _ => ?_
  rw [wink_eq a]
  have d := (h.here α).stage
  have u := h.active_sat sat α
  exact h.pour_wink a (spill_wash (d.spill u (h.spills sat _)) (d.broad u) (colnz a) j)

omit [SobTheory] [KIPTheory] in
theorem octave (α y φ) :
    (p.front α).octave p.ts y φ =
      seed p (film p) y φ + p.ts * (p.front α).traceQ 0 (dose p α) (p.ts*y) φ := by
  have d := h.dose_fit sat α
  have k : Looking (p.front α) (dose p α) 0 ((dose p α).u 0) :=
    ⟨fun j φ => ⟨_, ((d.u _).web j).band φ⟩, fun _ _ => rfl⟩
  change p.ts * (p.front α).traceQ 1 (dose p α) _ _ = _
  rw [(h.cast α).trace_sat (h.cast_fit d) (h.sat_lens sat α) k,
    ← (h.cast α).traceQ (h.cast_fit d), Pi.add_apply, Pi.add_apply, mul_add]
  simp only [seed, Finset.sum_apply, mul_sum, h.sat_glow sat]

variable [KmanTheory] [Tone.Cyl]

theorem dose_reply {vert} (f : p.Finish vert) {α ρ}
    (u : Pastiche (p.ts*p.ell) ((p.front α).octave p.ts) ρ) :
    ∃ N H,
      Clean true (p.ts*p.ell) vert (place (p.ts*p.ell) (baseSeed p.ell p.ts)) N ∧
      Wide p.ell H ∧ ρ = N + H := by
  obtain ⟨_, _, n, w, e⟩ := unmix h.gauge (h.wide_dose sat α) (h.octave sat α) u
  exact ⟨_, _, h.seed_clean f h.soft sat n, w, e⟩

omit sat

theorem readings {vert} (f : p.Finish vert) (s : Sharp p) (α) :
    Readings p (p.front α) vert (place p.ell (mount p.ell p.ts))
      (place (p.ts*p.ell) (baseSeed p.ell p.ts)) where
  color u := h.color u f s
  dose t u := h.dose_reply t f u
  clean u v := h.clean u f s v
  add_tap u v τ := h.add_tap u f s v τ
  probe τ a := h.probe_lint ⟨τ, a⟩
  hush := by intro; rw [h.silent, pastiche_zero]; exact id
  shove t := h.shove_lint t

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
