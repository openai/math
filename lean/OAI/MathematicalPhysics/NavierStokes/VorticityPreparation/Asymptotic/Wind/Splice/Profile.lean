module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Lower.SharpGeometryFromWarpBounds
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Splice.Stage
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.TubeAmbient
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.TwoRoomGeometry


open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Splice

open Taper Lower Set Filter
open scoped FastCol Topology FastVector Hyper

variable [Scale]

section
variable {m : Prop} {A B : Gate} {F G : AsymptoticVector3 → AsymptoticVector3} {L M : ℝ}

/-! ## Extracting folds -/

open Root

def stem (z : 𝓡) := mk3 0 z

/-- Assume the input gate is a straight cylinder. Extract a fold from the
axis and derivative data. -/
def extract (F : AsymptoticVector3 → AsymptoticVector3) : Fold :=
  ⟨width F ∘ stem, hor ∘ F ∘ stem, lon F ∘ stem⟩

private theorem regular_stem : Regular stem := RegOn.mk3 (RegularOn.const 0) .id

private theorem jet_stem {r : ℝ} (h : 0 ≤ r) (z) :
    CJetOffset (directions r) stem z r :=
  (CJetOffset.mk3_same
    ((JetBound.const_of (by simpa : ‖(0 : AsymptoticVector2)‖ ≤ r)).toOffset) (.id_box z h))

private theorem speed_extract (r : Rail A F) :
    (extract F).g = stretch F ∘ stem := by
  funext x
  rw [Function.comp_apply, stretch, asymptoticUnitVec_two]
  exact ((CDAt.mk3 (HasRegularDerivAlongAt.const 0) .id).after (lon F)
    (r.regular_lon.regAt univ_mem)).eqn

structure StraightIn (A : Gate) (W : ℝ) : Prop where
  size : 0 ≤ fixed W
  flat : ¬A.curved
  core : cylinder W ⊆ A.core

variable {W : ℝ} {z : 𝓡} {p q : AsymptoticVector3}

namespace StraightIn

variable (s : StraightIn A W)
include s

private theorem mem (hp : p ∈ cylinder W) : p ∈ A.scope := A.mem (s.core hp)

theorem axis_mem (hz : z ∈ Z) : stem z ∈ A.scope :=
  s.mem ⟨⟨by simpa [stem] using s.size, by simpa [stem] using s.size⟩, hz⟩

private theorem axis (hz : z ∈ Fold.box Z) : stem z ∈ A.scope := by
  obtain ⟨_, hw, d⟩ := hz
  exact A.near (s.axis_mem hw) (by simpa [stem, ← mk3_sub])

private theorem good (t : Truss A F) (u : MapsTo F A.scope rim) :
    (extract F).Good Z where
  regular_h := t.toRail.regular_width.after regular_stem
  regular_c := (t.reg.after regular_stem).clm hor
  regular_f := t.toRail.regular_lon.after regular_stem
  h_pos _ hz := t.width_pos _ (s.axis hz)
  g_pos _ hz := by rw [speed_extract t.toRail]; exact t.positive _ (s.axis hz)
  fast _ hz := by rw [speed_extract t.toRail]; exact t.fast _ (s.axis hz)
  match_norm _ hz := by rw [speed_extract t.toRail]; exact t.width_norm _ (s.axis hz)
  h_jet _ hz := (jet_stem zero_le_one _).feed (t.width_jet _ (s.axis hz))
  g_jet _ hz := by
    rw [speed_extract t.toRail]
    exact (jet_stem zero_le_one _).feed (t.stretch_jet _ (s.axis hz))
  c_jet _ hz := by
    rw [speed_extract t.toRail]
    exact (jet_stem (inv_nonneg.mpr (norm_nonneg _)) _).feed
      ((t.jet _ (s.axis hz)).feed (cjet_hor_of_rim (u (s.axis hz))))

private def ray (p : AsymptoticVector3) (x : 𝓡) := stem (p 2) + x • (p - stem (p 2))

private theorem radial (hp : p ∈ cylinder W)
    (d : ‖q - p‖ < 1) (x : 𝓡) (hx : x ∈ Icc 0 1) :
    ray q x ∈ A.scope := by
  have bound (y : 𝓡) : |x * y| ≤ |y| := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  have rx : ray p x ∈ cylinder W :=
    ⟨⟨by simpa [ray, stem] using (bound _).trans hp.1.1,
      by simpa [ray, stem] using (bound _).trans hp.1.2⟩,
      show ray p x 2 ∈ Z by simp [ray, stem]; exact hp.2⟩
  apply A.near (s.mem rx)
  have near : ‖stem (q 2) - stem (p 2)‖ < 1 := by
    simpa [stem, ← mk3_sub] using (norm_le_pi_norm (q - p) 2).trans_lt d
  have ux : ‖x‖ ≤ 1 := by simpa using norm_mono hx.1 hx.2
  rw [ray, ray, add_sub_add_comm, ← smul_sub, sub_sub_sub_comm]
  apply um_add_lt near
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ux).trans_lt (um_sub_lt d near)

-- Integrate horizontally along rays: folding agrees with F even in the monad tube.
private theorem shape (t : Truss A F) (hp : p ∈ cylinder W) (d : ‖q - p‖ < 1) :
    (extract F) q = F q := by
  have e := t.horizontal (s.radial hp d) rfl
  exact Eq.trans (by simp [sub_eq_iff_eq_add.mp e, stem, Fold.toFun, extract, lon])
    (mk3_hor (F q))

private theorem read (t : Truss A F) (hp : p ∈ cylinder W) : (extract F) p = F p :=
  s.shape t hp (by simp)

private theorem tune (f : Seam m A B F L M)
    (hp : p ∈ cylinder W) {t : 𝓡} (ht : ‖t‖ < 1) :
    (extract F).delta (p 2) t = wiggle F p t := by
  have d := f.rail.wiggle_small (s.mem hp) ht
  apply Eq.trans _ ((s.good f.truss f.rim).delta_fix (z := p 2) ⟨_, hp.2, by simp⟩ d)
  congr 1
  rw [← shift_z]
  change t = extract F _ 2 - extract F _ 2
  rw [s.shape f.truss hp (shift_near d _), s.read f.truss hp,
    f.rail.shift_wiggle (s.mem hp) ht, add_sub_cancel_left]

private theorem follow (f : Seam m A B F L M) (j : Truss A G)
    (T : Leaf) {b t : 𝓡} (hb : ‖b‖ ≤ L) (ht : ‖t‖ < 1)
    (hp : p ∈ cylinder W) :
    (extract G) ((extract F).follow T b t p) = G (T.stride b (wiggle F p t) p) := by
  rw [Fold.follow, s.tune f hp ht]
  apply s.shape j hp
  have u : Test A F b 1 T :=
    start_test f.lower norm_one.ge (by simpa) (fun h => (s.flat h).elim)
  simpa [seed, tuck, Leaf.stride] using u.close f.rail (s.mem hp) ht

private theorem push (f : Seam m A B F L M) (T : Leaf) (b : 𝓡) (hb : ‖b‖ ≤ L) :
    ∃ S : Leaf, S.Periodic ∧ ∀ t, ‖t‖ < 1 → ∀ p ∈ cylinder W,
      S.fly t ((extract F) p) = extract F ((extract F).follow T b t p) := by
  obtain ⟨S, r, d⟩ := f.push b 1 (by simp) (by simpa) T (fun h => (s.flat h).elim)
  refine ⟨S, r, fun t ht p hp => ?_⟩
  rw [s.read f.truss hp, ← Straight.stride S ht, d _ (s.core hp) t (by simpa),
      s.follow f f.truss T hb ht hp]

private theorem pair (f : Seam m A B F L M) (c : Cut m A B F L M G)
    (T : Leaf) {b t : 𝓡} (hb : ‖b‖ ≤ L) (ht : ‖t‖ < 1)
    (hp : p ∈ cylinder W) (hq : q ∈ cylinder W) :
    let u x := extract G ((extract F).follow T b t x) - extract G x
    ‖u p - u q‖ ≤ ‖t‖ * ‖ring (extract G p) - ring (extract G q)‖ := by
  dsimp only
  rw [s.read c.truss hp, s.read c.truss hq, s.follow f c.truss T hb ht hp,
      s.follow f c.truss T hb ht hq]
  exact c.pair f T (fun h => (s.flat h).elim) hb ht (s.core hp) (s.core hq)

end StraightIn

/-- Final expansion profile along the stem. -/
structure Profile (F : AsymptoticVector3 → AsymptoticVector3) (L M : ℝ) : Prop where
  middle {z : 𝓡} : z ∈ Z → |z| ≤ 0.88 → ‖stretch F (stem z)‖ = L
  fast {z : 𝓡} : z ∈ Z → 0.895 ≤ |z| → ‖stretch F (stem z)‖ = M

/-- Root data come from a full stage with the right gates and profile. -/
theorem Stage.extractRoot {D : ℝ} (t : Stage m A B F L (L * D))
    (s : StraightIn A W)
    (image : MapsTo F A.scope (strip 0.4)) (h : Profile F L (L * D)) :
    ∃ R : Root, R.Law W L D := by
  obtain ⟨a, u, j⟩ := t.play
  choose! G size c p e using j
  let R : Root := ⟨{a with r := max 1 a.r}, extract ∘ G, size⟩
  have eq : R.final = extract F := congrArg extract (e _ ⟨u.n_pos, le_rfl⟩ rfl)
  have end_rate : R.final.g = stretch F ∘ stem := by rw [eq, speed_extract t.seam.rail]
  exact ⟨R, {
    r_ge := le_max_left ..
    toOK := { u with
      radius := Size.one.max u.radius
      step := fun hi => weaken (u.step hi) (le_max_right ..) }
    good hi := s.good (c _ hi).truss (c _ hi).rim
    size hi := (p _ hi).size
    rim {i} hi x hx := by
      show extract (G i) x ∈ rim
      rw [s.read (c _ hi).truss hx]
      exact (c _ hi).rim (s.mem hx)
    placed {i} hi x hx := by
      show a.ambient i x = size i • ring (extract (G i) x)
      rw [s.read (c _ hi).truss hx]
      simpa [start, s.flat] using (p _ hi).placed _ (s.mem hx)
    image _ hx := by rw [eq, s.read t.seam.truss hx]; exact image (s.mem hx)
    g_le {i} hi z hz := by
      change ‖(extract (G i)).g z‖ ≤ _
      rw [speed_extract (c _ hi).truss.toRail, end_rate]
      exact (c _ hi).le t.seam (s.axis_mem hz)
    g_range := by rw [end_rate]; exact fun _ hz => ⟨t.seam.lower _ (s.axis_mem hz),
      t.seam.upper _ (s.axis_mem hz)⟩
    g_middle hz := by rw [end_rate]; exact h.middle hz
    g_fast hz := by rw [end_rate]; exact h.fast hz
    push := by rw [eq]; exact s.push t.seam
    pair T _ _ _ hb ht hi _ hx _ hy := by rw [eq]; exact s.pair t.seam (c _ hi) T hb ht hx hy
  }⟩

end

/-! ## Warp and requests at unit sharp cost -/

/-- The Coil geometry uses a different axis; change to ours. -/
def cycle (T : Motion) := T.conjOrtho cyc3

/-- Sequence of motions all of whose bounds are slow. -/
structure Light (T : RepresentativeSequence Motion) (P : RepresentativeSequence ℝ) : Prop where
  cheap : Ev i, PotentialSynthesis.Device.Input (P i) (P i) (T i)
  slow : P ≼ 1

namespace Light

variable {T : RepresentativeSequence Motion} {P : RepresentativeSequence ℝ} (h : Light T P)
include h

theorem cycleLight : Light (cycle ∘ T) P :=
  ⟨h.cheap.mono (fun _ => input_cycle), h.slow⟩

theorem board : ∃ d r, Boards T P d r :=
  Lower.board h.slow h.cheap

private theorem paid : Paid T P (fun i => 32 * P i ^ 3) (fun _ => 1) 1 where
  suit := h.cheap.mono fun _ k =>
    ⟨k.supp.mono Metric.ball_subset_closedBall,
      fun _ => ⟨1, 1, le_rfl, le_rfl, by simp, k.bound.tame 1 _⟩⟩
  localize := h.slow
  fee := by simpa using! (Growth.const (32 : ℝ)).mul (h.slow.pow 3)
  scale := Represents.one

theorem oneStep {m : Prop} {A B : Gate} {F : AsymptoticVector3 → AsymptoticVector3}
    (u : ∀ E, Plays T E → Seam m A B F 1 1 ∧ ∃ s, Position A F E s) :
    Stage m A B F 1 1 := by
  obtain ⟨d, r, b⟩ := h.board
  obtain ⟨E, e⟩ := h.paid.exists_plays
  obtain ⟨c, _, p⟩ := u E e
  refine stage ⟨one_pos.trans_le b.ge, b.unit⟩ b.request ?_ ?_ p c
  · intro x
    obtain ⟨_, v⟩ := VRep.exists_rep x
    exact (e.endpoint v).eq (b.f Represents.one v)
  · simpa using e.warp h.paid

end Light

/-! ## On-ramps -/

section

def angl (s l : 𝓡) (v w : AsymptoticVector2) (p : AsymptoticVector3) :=
  mk3 (s • hor p + (v + p 2 • w)) (l * p 2)

/-- Conditions for crossing a short affine stage of the form `angl`.
Use this both when entering (from straight) and upon resizing. -/
structure OnRamp (A : Gate) (s l : 𝓡) (w : AsymptoticVector2) : Prop where
  width : Size s
  speed : Size l
  drift : ‖w‖ ≤ 1
  curved : A.curved → w = 0 ∧ l = 1

variable {A B : Gate} {s l : 𝓡} {v w : AsymptoticVector2}

theorem seated {F E z} (pos : Position A F E z)
    (r : MapsTo F A.scope rim) : Seated A F := by
  refine ⟨r, fun p hp q hq h => ?_⟩
  have eq : start A p = start A q := by
    apply E.injective
    rw [pos.placed _ hp, pos.placed _ hq, (ring_eq (r hp) (r hq)).mpr h]
  by_cases ac : A.curved
  · right
    simp [start, ac] at eq
    exact ⟨ac, (ring_eq (A.on_rim hp ac) (A.on_rim hq ac)).mp eq⟩
  · left; simpa [start, ac] using eq

namespace OnRamp

variable (a : OnRamp A s l w) {p : AsymptoticVector3}
include a

private theorem linear : Taper.Linear A (angl s l v w) l s where
  reg := RegOn.mk3 (((RegularOn.const s).smul (RegularOn.id.clm hor)).add
    ((RegularOn.const v).add ((RegularOn.id.apply 2).smul (.const w))))
    ((RegularOn.const l).mul (RegularOn.id.apply 2))
  axial _ := rfl
  repeats c _ _ _ := by simp [angl, (a.curved c).1]
  jet p _ := by
    rw [a.speed.unit, inv_one]
    have x := varJet p
    have z : CJetOffset (directions 1) (· 2) p 1 := x.offset.apply 2
    exact CJetOffset.mk3_same
      ((((CJetOffset.hor x).const_smul s).mono (by rw [a.width.unit, mul_one])).add_same
      (((z.smul (.const w)).mono (by simpa using a.drift)).const_add v))
      ((z.const_mul l).mono (by rw [a.speed.unit, mul_one]))
  pos := a.speed.pos
  fast := a.speed.unit.ge
  degree c := by rw [(a.curved c).2]; exact cInt.one_mem
  shrink := a.width.pos
  shape := by rw [a.width.unit, a.speed.unit, one_pow, mul_one]
  transverse x _ y hy := by
    unfold angl
    rw [(CDAt.mk3 (((HasRegularDerivAlongAt.id.clm hor).const_smul s).add
      ((HasRegularDerivAlongAt.const v).add ((HasRegularDerivAlongAt.id.apply 2).smul (.const w))))
        ((HasRegularDerivAlongAt.id.apply 2).const_mul l)).eqn]
    have e := mk3_smul s (hor y) (y 2)
    rw [mk3_hor] at e
    simpa [hy] using e

theorem cross {T P z}
    (t : Light T P) (c : B.curved)
    (maps : MapsTo (angl s l v w) A.scope B.core)
    (pos : ∀ E, Plays T E → Position A (angl s l v w) E z) :
    Stage True A B (angl s l v w) 1 1 := by
  apply t.oneStep
  intro E e
  refine ⟨shortSeam a.linear a.speed.unit c (fun _ hp => B.mem (maps hp))
    (fun _ hp => maps (A.mem hp)) ?_, _, pos _ e⟩
  exact seated (pos _ e) (fun _ hp => B.on_rim (B.mem (maps hp)) c)

end OnRamp

/-! ## Resize from any curved gate -/

private abbrev pinch := angl (1000 : 𝓡)⁻¹ 1 0 0

private theorem tiny {x : 𝓡} (h : |x| ≤ 9) : |1000⁻¹ * x| ≤ 0.4 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : 𝓡) < 1000⁻¹)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)

private theorem tight {p} (hp : p ∈ rim) : pinch p ∈ snug.core := by
  apply snug_core
  simp only [pinch, angl, smul_zero, add_zero]
  exact ⟨tiny hp.1, tiny (hp.2.trans (by norm_num))⟩

private theorem pinch_rep {x p} (hx : VRep x p) :
    VRep (fun i => !₂[x i 0 / 1000, x i 1 / 1000, x i 2]) (pinch p) := by
  have r : Represents (fun _ => (1000 : ℝ)⁻¹)
    (1000 : 𝓡)⁻¹ := (Represents.natCast 1000).inv (by norm_num)
  simp only [pinch, angl, smul_zero, add_zero, one_mul, div_eq_inv_mul]
  apply cases_fin_three
  · exact r.mul (hx.comp 0)
  · exact r.mul (hx.comp 1)
  · exact hx.comp 2

private theorem rim_in {x p} (hx : VRep x p) (hp : p ∈ rim) :
    Ev i, x i ∈ VortexWinding.ctube 10 (11 / 4) := by
  have l := (hx.comp 0).abs.lt (Represents.natCast 10) (hp.1.trans_lt (by norm_num))
  have r := (hx.comp 1).abs.lt ((Represents.natCast 11).div (Represents.natCast 4) (by norm_num))
    (hp.2.trans_lt (by norm_num))
  exact (l.and r).mono fun _ k => ⟨k.1.le, k.2.le⟩

private theorem aperture :
    ∀ B : Gate, B.curved → ∃ G, Stage True B snug G 1 1 := by
  obtain ⟨T, m, g, c, h⟩ :=
    VortexWinding.resize_volumeCoordinates 10 (11 / 4) 100 1000
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, k⟩ := (cheap m g c).exists
  have fee := (Light.mk (holds_of_all fun _ => k) (Growth.const _)).cycleLight
  intro A b
  have a : OnRamp A 1000⁻¹ 1 0 := ⟨⟨by norm_num, by simp⟩,
    Size.one, by simp, fun _ => ⟨rfl, rfl⟩⟩
  refine ⟨pinch, a.cross (z := 100) fee trivial (fun _ hp => tight (A.on_rim hp b)) ?_⟩
  intro E e
  refine ⟨⟨by norm_num, by simp⟩, fun p hp => ?_⟩
  rw [start, ite_eq_left b]
  obtain ⟨x, xp⟩ := VRep.exists_rep p
  have r := A.on_rim hp b
  have y := snug.on_rim (snug.mem (tight r)) trivial
  refine (e.endpoint (circum xp r)).eq
    (((circum (pinch_rep xp) y).smul (Represents.natCast 100)).congr ?_)
  exact (rim_in xp r).mono fun _ hx => by
    simp [VortexWinding.circZ, cycle, Motion.conjOrtho_apply, h _ hx]

end

/-!
## Regular winding after the cap

From the non-uniform expansion profile supplied by the cap,
shrink to fit the regular gate and add positive-depth regular
winding to reach the sharp targets.
-/

theorem sz (s : Single) {j} (h : s.fits j) : Size (s.size j) :=
  ⟨s.size_pos h, s.norm_size h⟩

/-- A loop through gate A up to any fitting depth for expansion clock s.
Covered dynamics F over ambient E: same step d repeated, with inflation
`s.size`. Lower expansion budget L; upper from the clock-lengths. -/
structure Loop (s : Single) (m : Prop) (A : Gate)
    (F : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3)
    (L : Hyper ℕ → ℝ) (E : Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3)
      (d : AsymptoticSynthesis.Travel) (r : 𝓡) : Prop where
  radius : Size r
  step : AsymptoticSynthesis.Request 0 r d
  start : E 0 = .refl _
  recur {i} : s.fits i → ∀ x, E (i + 1) x = enlarge (s.size i) d.f 1 (E i x)
  warp {i} : s.fits i → Warp (E i) ‖s.len i‖
  ni : NearlyInternalOn (fun p : Hyper ℕ × AsymptoticVector3 => E p.1 p.2) {p | s.fits p.1}
  ni_symm : NearlyInternalOn
    (fun p : Hyper ℕ × AsymptoticVector3 => (E p.1).symm p.2) {p | s.fits p.1}
  seam {i} : s.fits i → Seam m A A (F i) (L i) ‖s.len i‖
  add {i j} : s.fits i → s.fits j → EqOn (F (i + j)) (F j ∘ F i) A.scope
  mul {i j} : s.fits i → s.fits j → L (i + j) = L i * L j
  pos {i} : s.fits i → Position A (F i) (E i) (s.size i)

section

variable {s : Single} {m A F L E d r} (l : Loop s m A F L E d r)
  {n : Hyper ℕ} (h : s.fits n)
include l h

private theorem cut {i} (hi : i ≤ n) :
    Cut m A A (F n) (L n) ‖s.len n‖ (F i) := by
  have a := h.mono hi
  have b := h.sub i
  rw [← add_tsub_cancel_of_le hi, l.mul a b, s.len_add a b, norm_mul]
  exact .mk (l.seam a) (l.seam b) (l.add a b)

/-- A loop supplies stages of any fitting positive depth. -/
theorem Loop.stage (p : 0 < n) : Stage m A A (F n) (L n) ‖s.len n‖ :=
  ⟨l.seam h, ⟨s.size n * r, n, fun i => dilate (s.size i) d, E⟩, {
    n_pos := p
    n_small := h.small
    radius := (sz s h).mul l.radius
    step hi := large (sz s (h.mono hi.le)) l.step
      (mul_le_mul_of_nonneg_right (s.size_mono h hi.le) l.radius.pos.le)
    start := l.start
    recur hi := l.recur (h.mono hi.le)
    warp hi := (l.warp (h.mono hi)).mono (s.norm_len_mono h hi)
    ni := l.ni.mono (fun _ hp => h.mono hp.1)
    ni_symm := l.ni_symm.mono (fun _ hp => h.mono hp.1)
    ni_step := by
      have a : NearlyInternalOn
        (fun y : Hyper ℕ × 𝓡 × AsymptoticVector3 => s.size y.1) (Iio n ×ˢ univ) :=
        s.ni_size.comp NearlyInternalOn.id.fst (fun _ hp => h.mono (le_of_lt hp.1))
      have z := a.inv (fun _ hp => (sz s (h.mono (le_of_lt hp.1))).pos.ne')
      exact a.smul (l.step.regular_v.ni.after
        (NearlyInternalOn.id.snd.fst.prod (z.smul NearlyInternalOn.id.snd.snd)))
  }, fun _ hi => ⟨_, _, cut l h hi.2, l.pos (h.mono hi.2), congrArg F⟩⟩

end

private theorem snug_seam {s : Single} (f : s.Filled) {j} (h : s.fits j) :
    Seam True snug snug (s.fold (zeros j)) ‖s.len j‖ ‖s.len j‖ :=
  linearSeam (linear s h.zeros) (by rw [zeros_length]) trivial
    (f.returns h.zeros).maps.1 (f.returns h.zeros).maps.2
    (by simpa only [zeros_length] using f.push h.zeros)

omit [Scale] in
private theorem ni_zero : NearlyInternal zeros := by ni_hyper

private theorem snug_loop {t : Twin} {r} (l : t.Law r) (a : Size r) :
    Loop t.s True snug (fun i => t.s.fold (zeros i)) (fun i => ‖t.s.len i‖)
      (fun i => t.ambient (zeros i)) t.move r where
  radius := a
  step := l.request
  start := by simp [zeros_zero, l.nil]
  recur h x := by
    rw [zeros_add, show zeros 1 = Hyper.pureList 0 by transfer k; rfl, l.recur h.zeros,
      Single.tilt, off_zero h, Hyper.colAng_zero, sub_zero, zeros_length, heat]
    rfl
  warp h := by simpa only [zeros_length] using l.warp h.zeros
  ni := l.ni.comp ((ni_zero.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    (fun _ hp => hp.zeros)
  ni_symm := l.ni_symm.comp ((ni_zero.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    (fun _ hp => hp.zeros)
  seam := snug_seam l.law.toFilled
  add h k _ _ := by rw [zeros_add]; exact t.s.fold_append h.zeros k.zeros _
  mul h k := by rw [t.s.len_add h k, norm_mul]
  pos h := ⟨sz _ h, fun p hp => by
    simpa [start, show snug.curved from trivial, room, off_zero h, zeros_length]
      using l.room h.zeros false p (snug_strip hp)⟩

/-- Attained expansion range, along with endpoint. -/
def Reached (W : ℝ) (B : Gate) (L M : ℝ) :=
  ∃ A F, StraightIn A W ∧ Stage False A B F L M ∧ Profile F L M

variable {W : ℝ} {A B C : Gate} {F G : AsymptoticVector3 → AsymptoticVector3} {L M K H D : ℝ}

private theorem expand (s : StraightIn A W) (f : Seam False A B F L M)
    (p : Profile F L M)
    (g : Seam True B C G K K) :
    Profile (G ∘ F) (L * K) (M * K) :=
  have e {z} (hz : z ∈ Root.Z) :
      ‖stretch (G ∘ F) (stem z)‖ = ‖stretch F (stem z)‖ * K := by
    have h := f.maps (s.axis_mem hz)
    rw [f.stretch_comp g (s.axis_mem hz), norm_mul,
      le_antisymm (g.upper _ h) (g.lower _ h)]
  { middle := fun hz d => by rw [e hz, p.middle hz d]
    fast := fun hz d => by rw [e hz, p.fast hz d] }

private theorem resize (h : Reached W B L M) : Reached W snug L M := by
  obtain ⟨_, _, s, f, p⟩ := h
  obtain ⟨_, g⟩ := aperture B f.seam.curved
  have t := f.join g (Or.inr trivial)
  have q := expand s f.seam p g.seam
  rw [mul_one, mul_one] at t q
  exact ⟨_, _, s, t, q⟩

/-- Finish by adding regular winding. -/
theorem land (u : Reached W B 1 D) (h : 1 ≤ H) :
    ∃ R : Root, R.Law W H D := by
  obtain ⟨_, _, s, f, p⟩ := resize u
  obtain ⟨t, _, a, b, l⟩ := buildTwin
  obtain ⟨j, m, jp, rfl⟩ := t.s.depth h
  have g := (snug_loop l ⟨one_pos.trans_le a, b⟩).stage m jp
  have q := expand s f.seam p g.seam
  have y := f.join g (Or.inr trivial)
  rw [one_mul, mul_comm D] at q y
  refine y.extractRoot s (fun _ hx => ?_) q
  exact l.law.image m.zeros (by rwa [zeros_length]) (snug_strip (f.seam.maps hx))

end VorticityPreparation.Asymptotic.Wind.Splice

end

end OAI.MathematicalPhysics.NavierStokes
