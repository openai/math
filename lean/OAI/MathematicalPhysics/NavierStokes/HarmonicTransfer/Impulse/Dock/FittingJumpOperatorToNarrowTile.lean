module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.FieldAlgebras
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Surfaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.AlgebraOfSheetMotion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc

/-! # Fitting the jump operator to the narrow tile -/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
namespace Dock
open Analysis.AsymptoticField Set Filter Topology TrigonometricField FiberEquations
open EmissionCurve.Shoal (et ex ea)
open scoped FastPack

/-! ## Static geometry -/

section

open EmissionCurve
section

variable [Scale] [Params] [FarApart]

variable [EmissionCurve] [Props]

lemma right : platform.base.Right where
  radial := (mul_comm ..).trans (surface_R_mul_ri tile)
  length := by
    change algebraMap 𝓡 Ground (c ^ 2)⁻¹ *
      (dz _ * dz _ + dz _ * dz _) = _
    rw [← sq, ← sq, surface_arclength, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ c_ne), map_one]
  dx_mul := pd_mul ex
  da_mul := pd_mul ea
  dt_mul := pd_mul et
  dt_dx := pd_comm et ex
  da_R := (stamp_R tile).pd_eq_zero (v := ea) rfl
  dt_R := (stamp_R tile).dt
  da_Z := (stamp_Z tile).pd_eq_zero (v := ea) rfl
  dt_Z := (stamp_Z tile).dt
  da_nr := (stamp_nr tile).pd_eq_zero (v := ea) rfl
  dt_nr := (stamp_nr tile).dt
  da_nz := (stamp_nz tile).pd_eq_zero (v := ea) rfl
  dt_nz := (stamp_nz tile).dt

lemma jac :
    ri tile * gi tile * (surface tile).jac dz 0 = 1 := by
  rw [Wall.jac, Wall.r, zero_mul, add_zero, mul_comm,
    mul_mul_mul_comm, surface_R_mul_ri, surface_g_mul_gi, one_mul]

end

variable [Scale]

lemma metric_map {A B : Space} {s : Sheet A} {u : Watch A s.dt} (h : MetricOK s u)
    (F : A →L[𝓒] B) {t x a : B →L[𝓒] B} {v : Watch B t}
    (hone : F 1 = 1) (hmul : ∀ f g, F (f * g) = F f * F g)
    (hx : ∀ f, x (F f) = F (s.dx f))
    (hm : Moves u v F 1) :
    MetricOK (s.via F t x a) v := by
  have liftJet {f} (hf : Jet u (fun _ => f) 1 0) :
      Jet v (fun _ => F f) 1 0 := (hf.map hm).mono (one_mul _).le (one_mul _).le
  have liftDx {f} (hf : Jet u (fun _ => s.dx f) 1 0) :
      Jet v (fun _ => x (F f)) 1 0 := by simp only [hx]; exact liftJet hf
  refine ⟨?_, liftJet h.ri, liftJet h.gi, (hm.map h.ei).mono (one_mul _).le,
    liftDx h.ex, liftDx h.ez, liftJet h.nr, liftJet h.nz, liftDx h.dxnr, liftDx h.dxnz⟩
  have e := congrArg F h.mul_gi
  change ((s.w.via F).g x 0) * F s.gi = 1
  simpa only [Sheet.g, Wall.g, Wall.er, Wall.ez, Wall.via,
    zero_mul, add_zero, hmul, map_sub, hone, hx]
    using e

variable [Params] [FarApart] [EmissionCurve]

/-- Macro and time/seam/etc tracking on ground. -/
abbrev walk : Watch platform.B page.dt :=
  ⟨loom.major.mood, pd_mul _⟩

/-- Macro and time/seam/etc tracking on cloud. -/
abbrev float : Watch platform.C col.dt :=
  ⟨highLoom.major.mood, pd_mul _⟩

/-- Stack with chosen micro class. -/
abbrev swim [PagesTheory] (S : Spine loom) : Watch platform.L page.dtL :=
  ⟨S.mood, page.dtL_mul⟩

lemma lift [PagesTheory] (S : Spine loom) : Moves walk (swim S) page.lift 1 :=
  ⟨S.lift, page.dtL_lift⟩

lemma rise : Moves walk float col.lift 1 := by
  refine ⟨?_, fun _ => pd_fst _ _⟩
  refine Works.clm ((fst (a := tile) (b := Column.heightTile)).restrictScalars 𝓡)
    (fun _ h => (Weave.pair_fst (Weave.pair h)).mem) ?_ zero_le_one
  intro f _ i
  change ‖fst (f i)‖ ≤ 1 * ‖f i‖
  rw [norm_fst, one_mul]

lemma stamp_fit {f A} {F : Ground} (h : Stamp F f A) : loom.major.Fits F where
  pace := Rate.of_pd_eq_zero (fun _ _ => (rate_pos _).le) h.dt
  turns i := by
    cases i
    · exact h.periodic
    · intro x hx hx'
      rw [h.apply hx', h.apply hx, map_add]
      change (f (_ + 0) : 𝓒) = _
      rw [add_zero]
  real := h.star
  mem := by
    obtain ⟨M, hM⟩ := h.symbol.bounded
    refine fun i => rate_of_jet (fun _ _ => norm_K_pos)
      (fun _ hx => (h.jet hx).mono (hM _)) (fun _ _ s hs => ?_)
    change ‖Frame.z _‖ ≤ span
    rw [map_smul, smul_eq_mul, norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (hs.trans (by tfast))
    cases i
    · exact norm_one.le
    · exact norm_zero.le.trans zero_le_one

lemma stamp_jet {f A r} {F : Ground} (h : Stamp F f A) (hn : ‖F‖ ≤ r) :
    Jet walk (fun _ => F) r 0 :=
  ⟨(stamp_fit h).good hn, by
    change Good _ (fun _ => dt F) 0
    rw [h.dt]
    exact .zero⟩

variable [Props]

lemma base_metric : MetricOK platform.base walk where
  mul_gi := surface_g_mul_gi tile
  ri := stamp_jet (stamp_ri tile) (norm_ri tile)
  gi := stamp_jet (stamp_gi tile) (norm_gi tile)
  ei := by
    have h := (Good.one (m := loom.major.mood)).smul (c ^ 2)⁻¹
    simp only [norm_inv, norm_pow, speed_norm, one_pow, inv_one, mul_one,
      ← Algebra.algebraMap_eq_smul_one] at h
    exact h
  ex := stamp_jet (stamp_R tile).dz (norm_surface_dR tile)
  ez := stamp_jet (stamp_Z tile).dz (norm_surface_dZ tile)
  nr := stamp_jet (stamp_nr tile) (norm_surface_nr tile)
  nz := stamp_jet (stamp_nz tile) (norm_surface_nz tile)
  dxnr := stamp_jet (stamp_nr tile).dz ((norm_surface_dnr tile).trans (by tfast))
  dxnz := stamp_jet (stamp_nz tile).dz ((norm_surface_dnz tile).trans (by tfast))

instance [PagesTheory] : platform.Rail where
  toStack := inferInstanceAs page.Stack
  right := right
  shape := by
    change page.Shape page.dom (surface tile) (ri tile * gi tile)
    apply Page.shape_of_norm
    · exact fun x _ => congrArg (page.ev x) jac
    · rw [mul_comm _ (gi tile), mul_assoc]
      exact um_mul_left (norm_gi tile) (base_metric.c₂ right.radial).norm_const
    · rw [mul_comm _ (gi tile), mul_assoc]
      exact um_mul_left (norm_gi tile) base_metric.c₃.norm_const

lemma ground_R : Good walk.m (fun _ => platform.w.R) span :=
  (stamp_fit (stamp_R tile)).good (norm_surface_R tile)

lemma cloud_metric : MetricOK platform.sky float :=
  metric_map (B := platform.C) (v := float) (x := col.dx) (a := col.da)
    base_metric col.lift (pull_one _)
    (pull_mul _) (fun _ => pd_fst _ _) rise

variable [PagesTheory] (S : Spine loom)

lemma layer_metric : MetricOK platform.layer (swim S) :=
  metric_map (B := platform.L) (v := swim S) (x := page.dxL) (a := page.daL)
    base_metric page.lift page.lift_one page.lift_mul page.dxL_lift (lift S)

lemma layer_R : Good S.mood (fun _ => platform.layer.w.R) span :=
  ((lift S).map ground_R).mono (one_mul _).le

end

/-!
## The wide tile

A macro field has the jet at the wider horizontal scale and at the
local time scale simultaneously. This permits the use of the
jump operator, and of its budget estimates for the passage to
vacuum.
-/

section

open EmissionCurve.Shoal (box rad Rounds RoundsSky)

variable [Scale] [Params]

def steps (t : 𝓡) := {s : 𝓡 | ‖s‖ ≤ (rate t)⁻¹}

def testCap (t : 𝓡) := box (steps t) ‖K‖⁻¹ ‖K‖⁻¹

lemma zero_steps (t : 𝓡) : 0 ∈ steps t :=
  norm_zero.le.trans (inv_nonneg.mpr (rate_pos _).le)

lemma time_dir {t s} (hs : s ∈ steps t) : s • et ∈ testCap t := by
  have hz := zTile.zero_mem_cap
  rw [show s • et = ((s, 0), 0) by simp [et]]
  exact ⟨⟨hs, hz⟩, hz⟩

omit [Params] in
lemma lane_dir {cap : Set 𝓡} (hc : 0 ∈ cap) (i) {s : 𝓡} {r} (hs : ‖s‖ ≤ r) :
    s • lane i ∈ box cap r r := by
  have hz : ‖(0 : 𝓡)‖ ≤ r := norm_zero.le.trans ((norm_nonneg _).trans hs)
  cases i
  · rw [show s • lane false = ((0, s), 0) by simp [lane, ex]]
    exact ⟨⟨hc, hs⟩, hz⟩
  · rw [show s • lane true = ((0, 0), s) by simp [lane, ea]]
    exact ⟨⟨hc, hz⟩, hs⟩

lemma narrowB_apply (f : port) {x} (hx : x ∈ tile.dom) : narrowB f x = f x :=
  restrict_apply _ _ f hx

lemma narrowB_injective : Function.Injective narrowB :=
  fun _ _ e => TrigonometricField.ext fun _ hx => by rw [← narrowB_apply _ hx, e, narrowB_apply _ hx]

lemma narrowC_apply (f) {x} (hx : x ∈ tile.sky.dom) : narrowC f x = f x :=
  restrict_apply _ _ f hx

lemma germ_narrowC (f) {x} (hx : x ∈ tile.sky.dom) : narrowC f =ᶠ[𝓝 x] (f : _ → 𝓒) :=
  mem_of_superset (tile.sky.isOpen.mem_nhds hx) fun _ => narrowC_apply f

variable [FarApart] [EmissionCurve] {F : Ground}

abbrev Fair := loom.major.Fits

lemma fair_pd (h : Fair F) (v) : Fair (pd v F) := (h.pair.pd v).fits true

lemma ground_jet (h : Fair F) {x} (hx : x ∈ tile.dom) :
    JetBound (testCap x.1.1) F x ‖F‖ := by
  refine Free.jet_plus (P := Fair) (fun _ => fair_pd) hx loom.time.dir (rate_pos _)
    (fun _ hg => hg.pace.promoted hx) ?_ h
  rintro ⟨⟨t, z⟩, a⟩ ⟨⟨ht, hz⟩, ha⟩
  refine ⟨t, ht, ?_⟩
  rw [show ((t, z), a) - t • loom.time.dir = z • loom.dir false + a • loom.dir true from
    show ((t, z), a) - t • et = z • ex + a • ea by simp [et, ex, ea]]
  exact ((Free.horizontal loom false hz).add
    (Free.horizontal loom true ha)).smaller (fun _ hg => hg.mem)

lemma widen_apply (h : Fair F) {x} (hx : x ∈ tile.dom) : widen F x = F x :=
  have k : Real.exp (-Ex.K) ≤ ‖K‖⁻¹ := by tfast
  build_apply (a := wide) ⟨F.reg, _, fun _ hy =>
    (ground_jet h hy).mono_set (fun _ hv =>
      ⟨⟨le_trans hv.1.1 (timeWidth_le_inv_rate _), le_trans hv.1.2 k⟩, le_trans hv.2 k⟩)⟩ hx

lemma widen_jet (h : Fair F) {x} (hx : x ∈ tile.dom) :
    JetBound (testCap x.1.1) (widen F) x ‖F‖ :=
  (ground_jet h hx).congr (mem_of_superset (tile.isOpen.mem_nhds hx) fun _ => widen_apply h)

lemma narrow_widen (h : Fair F) : narrowB (widen F) = F :=
  TrigonometricField.ext fun _ hx => (narrowB_apply _ hx).trans (widen_apply h hx)

lemma widen_star (h : Fair F) : star (widen F) = widen F := TrigonometricField.ext fun _ hx => by
  rw [star_apply, widen_apply h hx, ← star_apply, h.real]

lemma widen_round (h : Fair F) : Rounds (widen F) :=
  ⟨fun _ hx hy => by rw [widen_apply h hx, widen_apply h hy]; exact h.turns false hx hy,
   fun _ hx hy => by rw [widen_apply h hx, widen_apply h hy]; exact h.turns true hx hy⟩

omit [FarApart] [EmissionCurve] in
lemma narrow_pd (f) (v) : narrowB (pd v f) = pd v (narrowB f) :=
  (pd_restrict ..).symm

lemma pd_widen (h : Fair F) (v) : pd v (widen F) = widen (pd v F) :=
  narrowB_injective (by rw [narrow_pd, narrow_widen h, narrow_widen (fair_pd h v)])

lemma disc_widen {f : 𝓡 → Ground} (hf : Disc f) (h : ∀ z, ‖z‖ < 1 → Fair (f z)) :
    Disc (fun z => widen (f z)) :=
  disc_iff.mpr fun x hx => (disc_iff.mp hf x hx).congr fun z hz => (widen_apply (h z hz) hx).symm

lemma cloud_fit {f : TrigonometricField wide.sky} (real : star f = f) (round : RoundsSky f)
    {D : Set 𝓡} (zero : 0 ∈ D) {r : ℝ}
    (h : ∀ x ∈ wide.sky.dom, JetBound (testCap x.1.1.1 ×ˢ D) f x r) :
    highLoom.major.Fits (narrowC f) ∧ ‖narrowC f‖ ≤ r := by
  have k x (hx : x ∈ tile.sky.dom) := (h x hx).congr (germ_narrowC f hx)
  have p : highLoom.Turns (narrowC f) := by
    intro i x hx hy
    rw [narrowC_apply f hy, narrowC_apply f hx]
    cases i
    · have e : highLoom.lap false = EmissionCurve.per • (ex, 0) := by
        simp [highLoom, Cloth.left, loom, lap]
      rw [e] at hy ⊢
      exact round.1 hx hy
    · exact round.2 hx hy
  refine ⟨⟨?_, p, ?_, ?_⟩, TrigonometricField.norm_le (fun x hx => (k x hx).norm)⟩
  · exact fun i => rate_of_jet (fun _ _ => norm_K_pos) k
      (fun _ _ _ hs => ⟨lane_dir (zero_steps _) i hs, by change _ • (0 : 𝓡) ∈ D; rwa [smul_zero]⟩)
  · exact TrigonometricField.ext fun _ hx => by rw [star_apply,
      narrowC_apply _ hx, ← star_apply, real]
  · exact rate_of_jet (fun _ _ => rate_pos _) k
      (fun _ _ _ hs => ⟨time_dir hs, by change _ • (0 : 𝓡) ∈ D; rwa [smul_zero]⟩)

/-! ### The two jump fields -/

lemma norm_widen (h : Fair F) : ‖widen F‖ ≤ ‖F‖ :=
  TrigonometricField.norm_le fun x hx => by rw [widen_apply h hx]; exact norm_apply_le ..

lemma zero_fair : Fair 0 :=
  (Weave.pair (A := loom.major) (f := fun _ => 0) loom.major.mood.alg.zero_mem).fits true

lemma widen_zero : widen 0 = 0 := narrowB_injective (by rw [narrow_widen zero_fair, map_zero])

lemma pair_zero : pair 0 0 0 = 0 := by simp [pair, widen_zero]

structure ClearPair (j x a : Ground) : Prop where
  j : Fair j
  x : Fair x
  a : Fair a

def projected (x : Ground) := (EmissionCurve.surface tile).R * x

def swept (x a : Ground) := pd ex (projected x) + pd ea a

omit [EmissionCurve] in
lemma range_cap (t) : EmissionCurve.Shoal.Range (steps t) ‖K‖⁻¹ ‖K‖⁻¹ :=
  ⟨zero_steps _, by tfast, by tfast, by tfast, by tfast⟩

open EmissionCurve

variable [Props]

lemma narrow_R : narrowB (surface wide).R = (surface tile).R :=
  TrigonometricField.ext fun _ hx => by
    rw [narrowB_apply _ hx, (stamp_R wide).apply hx, (stamp_R tile).apply hx]

lemma projected_pair {x} (hx : loom.major.Pair x) :
    loom.major.Pair (fun i => projected (x i)) :=
  (stamp_fit (stamp_R tile)).pair.mul hx

lemma projected_fair (h : Fair F) : Fair (projected F) :=
  (projected_pair h.pair).fits true

lemma swept_pair {x a} (hx : loom.major.Pair x) (ha : loom.major.Pair a) :
    loom.major.Pair (fun i => swept (x i) (a i)) :=
  ((projected_pair hx).pd _).add (ha.pd _)

lemma wide_projected (h : Fair F) :
    (surface wide).R * widen F = widen (projected F) := by
  apply narrowB_injective
  rw [narrow_widen (projected_fair h)]
  change narrowB (surface wide).R * narrowB (widen F) = _
  rw [narrow_R, narrow_widen h]
  rfl

namespace ClearPair

variable {j x a : Ground} (h : ClearPair j x a)
include h

lemma swept_fair : Fair (swept x a) := (swept_pair h.x.pair h.a.pair).fits true

lemma narrow_snd : narrowB (pair j x a).2 = swept x a := by
  simp only [pair, wide_projected h.x, map_add, narrow_pd, narrow_widen h.a,
    narrow_widen (projected_fair h.x), swept]

lemma eq : pair j x a = (widen j, widen (swept x a)) :=
  Prod.ext rfl (narrowB_injective (h.narrow_snd.trans (narrow_widen h.swept_fair).symm))

lemma pair_star : star (pair j x a) = pair j x a := by
  rw [h.eq]
  exact Prod.ext (widen_star h.j) (widen_star h.swept_fair)

lemma rounds : Rounds (pair j x a).1 ∧ Rounds (pair j x a).2 := by
  rw [h.eq]
  exact ⟨widen_round h.j, widen_round h.swept_fair⟩

lemma derivative :
    Shoal.derivative (pair j x a) = pair (pd et j) (pd et x) (pd et a) := by
  simp only [Shoal.derivative, pair, map_add, pd_comm et ex, pd_comm et ea, pd_mul et,
    show pd et _ = 0 from (stamp_R wide).dt,
    zero_mul, zero_add, pd_widen h.j et, pd_widen h.x et, pd_widen h.a et]

variable {M : ℝ} (hj : ‖j‖ ≤ M) (hx : ‖x‖ ≤ M) (ha : ‖a‖ ≤ M)
include hj hx ha

lemma norm : ‖pair j x a‖ ≤ ‖K‖ * (span * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hj
  have hl : M ≤ span * M := le_mul_of_one_le_left hM (by tfast)
  have he : ‖projected x‖ ≤ span * M :=
    (norm_mul_le ..).trans (mul_le_mul (norm_surface_R tile) hx (norm_nonneg _) (by tfast))
  rw [h.eq, Prod.norm_mk]
  refine max_le ((norm_widen h.j).trans (hj.trans (hl.trans
    (le_mul_of_one_le_left (hM.trans hl) (by tfast))))) ?_
  exact (norm_widen h.swept_fair).trans ((IsUltrametricDist.norm_add_le_max ..).trans
    (max_le ((Cloth.Mild.bound (c := loom) (projected_fair h.x).mem false).trans
      (mul_le_mul_of_nonneg_left he (by tfast)))
    ((Cloth.Mild.bound (c := loom) h.a.mem true).trans
      (mul_le_mul_of_nonneg_left (ha.trans hl) (by tfast)))))

lemma budget (t) (ht : t ∈ clock.dom) :
    Shoal.Budget (pair j x a) 0 ((surface wide).R * widen x) (widen a) t
      (steps t) ‖K‖⁻¹ ‖K‖⁻¹ M where
  widths := range_cap t
  jump := h.rounds.1
  part0 := ⟨.zero, .zero⟩
  partX := by rw [wide_projected h.x]; exact widen_round (projected_fair h.x)
  partA := widen_round h.a
  eqn := by rw [zero_add]; rfl
  jet_jump z θ := (widen_jet h.j ((mem_tile (x := ((t, z), θ))).mpr ht)).mono hj
  jet0 _ _ := (JetBound.const (0 : 𝓒)).mono (by simpa using (norm_nonneg _).trans hj)
  jetX z θ := by
    exact (((stamp_R wide).jet ((mem_wide (x := ((t, z), θ))).mpr ht)).mono_set
      (fun _ hv => le_trans hv.1.2 (show ‖K‖⁻¹ ≤ span by tfast))).mul
      ((widen_jet h.x ((mem_tile (x := ((t, z), θ))).mpr ht)).mono hx)
  jetA z θ := (widen_jet h.a ((mem_tile (x := ((t, z), θ))).mpr ht)).mono ha

end ClearPair

omit [Props] in
lemma disc_pair {j x a : 𝓡 → Ground} (hj : Disc j) (hx : Disc x) (ha : Disc a)
    (h : ∀ z, ‖z‖ < 1 → ClearPair (j z) (x z) (a z)) :
    Disc (fun z => pair (j z) (x z) (a z)) :=
  (disc_widen hj (fun z hz => (h z hz).j)).prodMk
    ((((Disc.const (surface wide).R).mul (disc_widen hx (fun z hz => (h z hz).x))).map
      ((pd ex).restrictScalars 𝓡)).add
    ((disc_widen ha (fun z hz => (h z hz).a)).map ((pd ea).restrictScalars 𝓡)))

/-- Agreement of the jump fields on the formation seam. -/
lemma pair_meets {j x a} (hj : loom.major.Pair j)
    (hx : loom.major.Pair x) (ha : loom.major.Pair a)
    {p} (hp : p ∈ tile.dom) (he : p.1.1 ≤ start) :
    let d i := pair (j i) (x i) (a i)
    (d false).1 p = (d true).1 p ∧ (d false).2 p = (d true).2 p := by
  dsimp only
  have c i : ClearPair (j i) (x i) (a i) := ⟨hj.fits i, hx.fits i, ha.fits i⟩
  rw [(c _).eq, (c true).eq]
  dsimp only
  rw [widen_apply (hj.fits _) hp, widen_apply (hj.fits _) hp,
    widen_apply (c _).swept_fair hp, widen_apply (c _).swept_fair hp]
  exact ⟨hj.seam.iic p hp he, (swept_pair hx ha).seam.iic p hp he⟩

end

/-!
## Cost of the jump

Tracking Air components in parallel.
-/

section

def fee [Scale] (k : Air.Key) (M : ℝ) := match k with
  | .pot => M
  | _ => ‖K‖ * M

open EmissionCurve
variable [Scale] [Params] [FarApart] [EmissionCurve]

omit [FarApart] in
lemma get_jump (k : Air.Key) (j x a s) :
    k.get (jump j x a s) = narrowC (k.get (solve s (pair j x a))) := k.via ..

lemma jump_zero (s) : jump 0 0 0 s = 0 := by
  rw [jump, pair_zero, map_zero]
  have h := map_zero narrowC
  exact Prod.ext h (Prod.ext h (Prod.ext h h))

variable [Props]

omit [FarApart] in
lemma sky_fee (k : Air.Key) {u : Air (TrigonometricField wide.sky)} {p : Node × 𝓡} {U M}
    (h : Shoal.SkyBound u p U ‖K‖⁻¹ ‖K‖⁻¹ M
      (M / Shoal.scale ‖K‖⁻¹ ‖K‖⁻¹ p.1.1.2)) :
    JetBound (Shoal.box U ‖K‖⁻¹ ‖K‖⁻¹ ×ˢ Shoal.rad Shoal.base)
      (k.get u : TrigonometricField wide.sky) p (fee k M) := by
  rw [Shoal.scale, min_eq_left (le_mul_of_one_le_left (inv_nonneg.mpr (norm_nonneg _)) (one_le_r _)),
    show M / ‖K‖⁻¹ = ‖K‖ * M by rw [div_inv_eq_mul, mul_comm]] at h
  cases k
  · exact h.φ
  · exact h.v.r
  · exact h.v.z
  · exact h.v.a

lemma ClearPair.jump_cost {j x a : Ground} (h : ClearPair j x a)
    {M} (hj : ‖j‖ ≤ M) (hx : ‖x‖ ≤ M) (ha : ‖a‖ ≤ M) (s) (k : Air.Key) :
    highLoom.major.Fits (k.get (jump j x a s)) ∧ ‖k.get (jump j x a s)‖ ≤ fee k M := by
  rw [get_jump]
  refine cloud_fit ?_ (k.all (JumpSolver.rounds ..))
    (D := Shoal.rad Shoal.base) (norm_zero.le.trans (Real.exp_pos _).le) ?_
  · rw [k.star_get, ← JumpSolver.solve_star, h.pair_star]
  · intro p hp
    have ht := mem_wide.mp hp.1
    exact sky_fee k (JumpSolver.sky_bound s (h.budget hj hx ha _ ht) ht _ _ _ hp.2)

lemma ClearPair.dt {j x a : Ground} (h : ClearPair j x a) (s) (k : Air.Key) :
    col.dt (k.get (jump j x a s)) =
      k.get (jump (pd et j) (pd et x) (pd et a) s) := by
  rw [get_jump, get_jump, ← h.derivative, ← JumpSolver.solve_dt, k.via]
  exact pd_restrict ..

lemma jump_meets {j x a} (hj : loom.major.Pair j)
    (hx : loom.major.Pair x) (ha : loom.major.Pair a) (s) (k : Air.Key) :
    Meets highLoom.time (Iio start)
      (k.get (jump (j false) (x false) (a false) s))
      (k.get (jump (j true) (x true) (a true) s)) := by
  rw [get_jump, get_jump]
  intro p hp he
  rw [narrowC_apply _ hp, narrowC_apply _ hp]
  have ht := mem_tile.mp hp.1
  have g z θ := pair_meets hj hx ha (p := ((p.1.1.1, z), θ)) (mem_tile.mpr ht) (le_of_lt he)
  exact k.eq_via (solve_congr s ht ht (fun z θ => (g z θ).1)
    (fun z θ => (g z θ).2) p.1.1.2 p.1.2 hp.2)

variable {j x a : Probe → Ground} {M D : ℝ}

section
variable (hj : Good loom.major.mood j M) (hx : Good loom.major.mood x M)
  (ha : Good loom.major.mood a M)
include hj hx ha

omit [Props] in
lemma clear {z : 𝓡} (hz : ‖z‖ < 1) (b) :
    ClearPair (j (z, b)) (x (z, b)) (a (z, b)) :=
  ⟨(Weave.pair (hj.mem hz)).fits _, (Weave.pair (hx.mem hz)).fits _, (Weave.pair (ha.mem hz)).fits _⟩

lemma jump_good (s) (k : Air.Key) :
    Good highLoom.major.mood (fun p => k.get (jump (j p) (x p) (a p) s)) (fee k M) := by
  have h {z : 𝓡} (hz : ‖z‖ < 1) b :=
    (clear hj hx ha hz b).jump_cost (hj.norm hz b) (hx.norm hz b) (ha.norm hz b) s k
  refine ⟨fun b => ?_, fun hz => ?_, fun hz b => (h hz b).2⟩
  · have hd := disc_pair (hj.disc b) (hx.disc b) (ha.disc b)
      (fun _ hz => clear hj hx ha hz b)
    simp only [get_jump]
    exact (k.disc (hd.map ((solve s).restrictScalars 𝓡))).map (narrowC.restrictScalars 𝓡)
  · exact Weave.Pair.mem ⟨fun b => (h hz b).1,
      jump_meets (Weave.pair (hj.mem hz)) (Weave.pair (hx.mem hz))
        (Weave.pair (ha.mem hz)) s k⟩

end

lemma jump_jet (hj : Jet walk j M D) (hx : Jet walk x M D) (ha : Jet walk a M D) (s) :
    Jet float (fun p => (jump (j p) (x p) (a p) s).φ) M D ∧
    TriJet float (fun p => (jump (j p) (x p) (a p) s).v) (‖K‖ * M) (‖K‖ * D) := by
  have h (k : Air.Key) :
      Jet float (fun p => k.get (jump (j p) (x p) (a p) s)) (fee k M) (fee k D) :=
    ⟨jump_good hj.val hx.val ha.val s k,
      (jump_good hj.dt hx.dt ha.dt s k).congr fun _ hz b =>
        (clear hj.val hx.val ha.val hz b).dt s k⟩
  exact ⟨h .pot, h .r, h .z, h .a⟩

end

end Dock
end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
