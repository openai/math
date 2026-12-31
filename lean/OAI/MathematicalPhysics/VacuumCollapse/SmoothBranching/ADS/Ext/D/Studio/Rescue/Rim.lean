module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Switches and apertures

Here we prepare tools for the prescription argument of one pen:
ruling integrals and working zones.

For the rescue API, we need to preserve a tape under integration along the
rulings. In detail this requires the *same* moves as provided in the crew
and palette API. We dyadically synthesize the integral in slope coordinates,
then change variables back to the affine time. This realizes the retarded
switch integral (cf. ADS bchirp, breact).

We separate the tape construction, without aperture assumptions at roots,
from actual evaluation in a bright patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue

set_option autoImplicit false

public section
noncomputable section

section
namespace Rim

open ZoomCalc ChirpPair DSL Hull

variable [Zoom]

/-! ## Tape synthesis of a half integral -/

variable (s : Side)

/-- Test amplitude on a half ruling, at signed slope difference `u`. -/
@[expose] def sample (r : Ruling) (F : K4 → KC) (a : Coord K) (u : K) : KC :=
  let b := (a.1, r.warp.slope a + s.sign*u)
  flare 1 (r.chart.light a) * (r.weight s 0 0 b * F (r.chart.pos (r.warp.unbend b)))

/-- Half integral. -/
@[expose] def half (r : Ruling) (F : K4 → KC) (a : Coord K) : KC :=
  ∫ᶻ u in 0..3, sample s r F a u

section
variable {β ρ : Type} (p : Palette β ρ) (f : Ground β ρ)
local notation "V" => (ρ → K)

@[expose] def rim : Coat β ρ :=
  fun i z => half s (p.rule i z.1) (fun x => f i (z.1,x)) z.2

omit [Zoom] in
private theorem lc {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T]
    {f : A → B} {g : B → C} (h : Lifts g) (k : Lifts f) :
    Lifts (fun x => g (f x)) := h.comp k (Set.mapsTo_univ ..)

private def probe (d : K) (χ : K → KC) : Move where
  side := s
  scale := d
  kernel p := χ (s.sign * p.1)
  root := 0
  child := 0
  guard := 0

private theorem legal {w : ℝ} (hw : 0 ≤ w) {d : K} (hd : 0 < d) {χ} (h : Ringlet χ) :
    (probe s d χ).Legal w := by
  refine ⟨hd, ⟨⟨⟨lc (g := χ) (f := fun p : K × K => s.sign * p.1)
    h.uniform.lifts ((LiftsOn.const _).mul LiftsOn.id.fst), ?_⟩, ?_⟩,
    fun hp => (h.support hp).1⟩⟩
  · intro p
    refine (h.uniform.hol (s.sign * p.1)).comp ((Hol.const _).mul Hol.id.fst) ?_
    intro q hq
    have high := (disc_anti hw hq).fst
    change High 0 (s.sign * q.1 - s.sign * p.1)
    rw [← mul_sub]
    cases s
    · rw [Side.sign_plus, one_mul]; exact high
    rw [Side.sign_minus, neg_one_mul]; exact high.neg
  · intro p hp
    obtain ⟨l,u⟩ := h.support hp
    rw [← one_mul |p.1|, ← Side.abs_sign s, ← abs_mul]
    exact abs_le.mpr ⟨by linarith only [l], by linarith only [u]⟩

private theorem flip [IntegrationTheory] (G : K → KC) (h : Lifts G)
    (hs : ∀ u, G u ≠ 0 → |u| ≤ 3) (t : K) :
    integralZ volumeZ G = ∫ᶻ y, G (s.sign * (y - t)) := by
  have hprice (u : K) (hu : |u| ≤ 3) : Price 0 u :=
    (Price.ofNat 3).of_abs_le (hu.trans (le_abs_self _))
  have hg : IntegrableZ G volumeZ :=
    integrableZ_volumeZ.mpr ⟨h, 0, fun u hu => hprice _ (hs u hu)⟩
  have h' : IntegrableZ (fun y => G (s.sign * y)) volumeZ :=
    integrableZ_volumeZ.mpr ⟨lc h ((LiftsOn.const _).mul LiftsOn.id), 0, fun y hy => hprice _ (by
      simpa only [abs_mul, Side.abs_sign, one_mul] using hs _ hy)⟩
  simp only [sub_eq_add_neg]
  rw [volumeZ_translate (-t) h']
  cases s
  · simp only [Side.sign_plus, one_mul]
  · simp only [Side.sign_minus, neg_one_mul, volumeZ_neg hg]

local notation "X" => (V × Coord K)

private def body (i) (z : X) :=
  sample s (p.rule i z.1) (fun x => f i (z.1,x)) z.2

private theorem bound
    (sl : ∀ i v a, Visible ((p.chart i v).light a) → |(p.warp i v).slope a| ≤ 1)
    (warp : ∀ i v, (p.warp i v).Legal (p.chart i v)) (i z u)
    (h : body s p f i z u ≠ 0) : |u| ≤ 3 := by
  rcases z with ⟨v,a⟩
  let w := p.warp i v
  let t := w.slope a + s.sign*u
  let b := w.unbend (a.1,t)
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  have hc : |t| ≤ 1 := by
    rw [← (warp i v).slope_aff a.1 t]
    exact sl i v b ⟨0,(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h2).1).1⟩
  have ha : |w.slope a| ≤ 1 := sl i v a ⟨1,h1⟩
  rw [← one_mul |u|, ← s.abs_sign, ← abs_mul,
    ← add_sub_cancel_left (w.slope a) (s.sign*u)]
  exact (abs_sub t (w.slope a)).trans ((add_le_add hc ha).trans (by norm_num))

variable {w η cost : ℝ}

private theorem lift [ChartTheory]
    (q : p.Quality w η cost) (hf : Good f) (i) :
    Lifts (Function.uncurry (body s p f i)) := by
  have h : Lifts (fun z : X × K => z) := LiftsOn.id
  have fl n := (flare_uniform n).lifts
  have fr := lc (fl 1) (lc (q.chart i).light.lifts h.fst)
  have slope := lc (q.warp i).slope.lifts h.fst
  have b := h.fst.snd.fst.pair (slope.add ((LiftsOn.const s.sign).mul h.snd))
  have a := h.fst.fst.pair (b.fst.pair (lc (q.warp i).aff.lifts (h.fst.fst.pair b)))
  have fc := lc (fl 0) (lc (q.chart i).light.lifts a)
  have lim : Lifts (fun z : X => (p.warp i z.1).limit s z.2) := by
    cases s
    · exact (q.warp i).plus.lifts
    · exact (q.warp i).minus.lifts
  have guard := lc (fl 0) (lc lim (h.fst.fst.pair b))
  have endp := lc (hf i) (a.fst.pair (lc (q.chart i).pos.lifts a))
  have out := fr.mul ((fc.mul guard).mul endp)
  exact out

private theorem push_congr [ChartTheory] {c : Chart K} (hc : c.Legal) {F G : Coord K → KC}
    (h : ∀ a, flare 1 (c.light a) = 1 → F a = G a) (x) :
    c.push 0 F x = c.push 0 G x := by
  unfold Chart.push
  by_cases hx : flare 0 (c.pad x) = 0
  · rw [hx, zero_mul, zero_mul]
  have pad := (show Visible (c.pad x) from ⟨_,hx⟩).pos
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rcases (hc.share j x).1.eq_or_lt with e | hs
  · simp [← e]
  rw [h _ (by rw [hc.light_back pad hs]; exact flare_next hx)]

private theorem probe_eq [IntegrationTheory]
    (r : Ruling) (F : K4 → KC) (d : K) (χ : K → KC) (a : Coord K)
    (fa : flare 1 (r.chart.light a) = 1)
    (l : Lifts (fun u => sample s r F a u * χ (u / d)))
    (b : ∀ u, sample s r F a u ≠ 0 → |u| ≤ 3) :
    (∫ᶻ u, sample s r F a u * χ (u / d)) = (probe s d χ).onChart r F a := by
  let t := r.warp.slope a
  rw [flip s _ l (fun _ h => b _ (mul_ne_zero_iff.mp h).1) t]
  apply integralZ_congr'
  intro y _
  have child : r.warp.slope a + s.sign * (s.sign * (y-t)) = y := by
    cases s <;> simp [t]
  rw [kernel]
  simp only [sample, fa, one_mul, child, probe, gap_fst, ← mul_div_assoc]
  exact mul_comm _ _

/-- Membership under all legal annular moves suffices for the half integral. -/
theorem rim_mem [Finite ρ] [ChartTheory] [IntegrationTheory] [HullTheory] [SepTheory]
    (q : p.Quality w η cost)
    (sl : ∀ i v a, Visible ((p.chart i v).light a) → |(p.warp i v).slope a| ≤ 1)
    {P : Ground β ρ → Prop} (st : Stable P) (hf : P f)
    (act : ∀ m : Move, m.Legal p.band → P (p.act m f)) :
    P (p.push 0 (rim s p f)) := by
  have up := stable_good.comap st (q.vision.normal_push 0)
  have lift := lift s p f q (st.good hf)
  have bound := bound s p f sl (fun i => (q.warp i).legal)
  refine (up.dyad_plus lift (by norm_num : (0 : K) ≤ 3)
    (fun _ _ _ h => (le_abs_self _).trans (bound _ _ _ h)) ?_).2
  intro d hd χ hχ
  let G i z u := body s p f i z u * χ (u/d)
  have good (i) : Lifts (Function.uncurry (G i)) := by
    have h : Lifts (fun p : X × K => χ (p.2/d)) := by
      simp only [div_eq_mul_inv]
      exact lc hχ.uniform.lifts (LiftsOn.id.snd.mul (LiftsOn.const _))
    exact (lift i).mul h
  constructor
  · refine stable_good.volume good ?_ ?_
    · intro i _
      refine ⟨0, fun z _ u hu => (Price.ofNat 3).of_abs_le ?_⟩
      exact (bound _ _ _ (mul_ne_zero_iff.mp hu).1).trans (le_abs_self _)
    · intro u i
      have := lc (good i) (LiftsOn.id.pair (LiftsOn.const u)); exact this
  · have pay := act _ (legal s q.band hd hχ)
    refine (congrArg P ?_).mpr pay
    funext i ⟨v,x⟩
    refine push_congr ((q.chart i).legal v) ?_ x
    intro a fa
    have h := lc (good i) ((LiftsOn.const (v,a)).pair LiftsOn.id)
    exact probe_eq s _ _ d χ a fa h (bound i (v,a))

end

/-! ## Evaluation on a bright patch -/

open Stave Rotate

variable (r : Gear) (f : Wing K) (a : Coord K)

/-- A wing determines a ruling. -/
@[expose] def ruling : Ruling := ⟨f.chart, f.warp⟩

/-- The affine endpoint on this side. All lit points
are strictly between the two endpoints. -/
@[expose] def far : K := s.sign * mon (-r.b-1)

/-- Switching weight. -/
@[expose] def weight : K :=
  match s with
  | .plus => 1 - f.hinge a
  | .minus => f.hinge a

@[expose] def payload (F : K4 → KC) (l : Launch K) (t : K) : KC :=
  weight s f (l,t) • F (f.chart.pos (l,t))

/-- The actual affine integral over one leg. -/
@[expose] def leg (F : K4 → KC) (a : Coord K) : KC :=
  integralZ (boxZ a.2 (far s r)) (payload s f F a.1)

/-- Input field in affine coordinates, paying stretch and switch. -/
@[expose] def Pays (F Z : K4 → KC) : Prop :=
  ∀ a, flare 0 (f.chart.light a) ≠ 0 →
    Z (f.chart.pos a) =
      f.warp.stretch (f.warp.bend a) • payload s f F a.1 a.2

/-- Both signals appreciable enough for exact ruling motions. -/
structure Awake : Prop where
  shine : 0 < f.shine a.1
  canvas : 0 < f.canvas a

variable {r f a}
section

variable (ap : f.Aperture r)
include ap

theorem Awake.light (h : Awake f a) : f.chart.light a = 1 := ap.light h.canvas

theorem Awake.lit (h : Awake f a) : f.Lit a :=
  ⟨1, one_pos, by rw [h.light ap, map_one]⟩

theorem trail_canvas (hs : 0 < f.shine a.1) {u : K} (ht : Trail f a u) :
    f.canvas a ≤ f.canvas (a.1,u) := by
  obtain ⟨lo,hi,l,r,L,R⟩ := ap.switch hs
  have c := (ap.canvas a).2
  rcases ht with ⟨h,h'⟩ | ⟨h,h'⟩
  · have e : u ≤ hi := le_of_lt ((ap.mono hs).reflect_lt (by rwa [R]))
    exact le_trans (le_min le_rfl (by rwa [r])) (ap.between _ h e)
  · have e : lo ≤ u := le_of_lt ((ap.mono hs).reflect_lt (by rwa [L]))
    exact le_trans (le_min (by rwa [l]) le_rfl) (ap.between _ e h)

theorem Awake.trail (h : Awake f a) {u : K} (ht : Trail f a u) :
    Awake f (a.1,u) :=
  ⟨h.shine, h.canvas.trans_le (trail_canvas ap h.shine ht)⟩

private theorem trail_of {u : K} (le : s.sign * a.2 ≤ s.sign * u)
    (nz : weight s f (a.1,u) ≠ 0) : Trail f a u := by
  have q := ap.hinge (a.1,u)
  cases s
  · simp only [Side.sign_plus, one_mul] at le
    exact .inl ⟨le, q.2.lt_of_ne (Ne.symm (sub_ne_zero.mp nz))⟩
  · simp only [Side.sign_minus, neg_one_mul, neg_le_neg_iff] at le
    exact .inr ⟨le, q.1.lt_of_ne (Ne.symm nz)⟩

private theorem far_gt (h : f.Lit a) : s.sign * a.2 < s.sign * far s r := by
  have small := ((ap.extent h).high (sub_lt_self (-r.b) one_pos)).abs_lt_mon
  cases s
  · simpa only [far, Side.sign_plus, one_mul] using (abs_lt.mp small).2
  · simpa only [far, Side.sign_minus, neg_one_mul, neg_neg] using neg_lt.mp (abs_lt.mp small).1

theorem Awake.trail_far (h : Awake f a) {u : K} (hu : u ∈ Set.uIcc a.2 (far s r))
    (nz : weight s f (a.1,u) ≠ 0) : Trail f a u := by
  refine trail_of s ap ?_ nz
  have le := (far_gt s ap (h.lit ap)).le
  cases s
  · simp only [Side.sign_plus, one_mul] at le ⊢
    rw [Set.uIcc_of_le le] at hu; exact hu.1
  · simp only [Side.sign_minus, neg_one_mul, neg_le_neg_iff] at le ⊢
    rw [Set.uIcc_of_ge le] at hu; exact hu.2

theorem far_off (h : Awake f a) :
    weight s f (a.1, far s r) = 0 := by
  by_contra nz
  have awake := h.trail ap (h.trail_far s ap Set.right_mem_uIcc nz)
  exact lt_irrefl _ (far_gt s ap (awake.lit ap))

private theorem off_interval (h : Awake f a) {v}
    (off : weight s f (a.1,v) = 0) {u} (hu : u ∈ Set.uIcc v (far s r)) :
    weight s f (a.1,u) = 0 := by
  have off' := far_off s ap h
  have k := (ap.mono h.shine).mapsTo_uIcc hu
  cases s
  · have e := (sub_eq_zero.mp off).symm
    have e' := (sub_eq_zero.mp off').symm
    rw [e,e',Set.uIcc_self, Set.mem_singleton_iff] at k
    exact sub_eq_zero.mpr k.symm
  · simp only [weight] at off off'
    rw [off,off',Set.uIcc_self, Set.mem_singleton_iff] at k
    exact k

end

section
variable {g} (rich : f.Rich r g)
include rich

theorem payload_lifts {F} (hf : Lifts F) (l) : Lifts (payload s f F l) := by
  have put : Lifts (fun t : K => (l,t)) := (LiftsOn.const l).pair LiftsOn.id
  have hi := lc rich.smooth.hinge.lifts put
  have hp := lc hf (lc rich.smooth.chart_pos.lifts put)
  cases s
  · exact ((LiftsOn.const 1).sub hi).smul hp
  · exact hi.smul hp

theorem leg_eq [IntegrationTheory] {F} (hf : Lifts F) (h : Awake f a)
    {v} (off : weight s f (a.1,v) = 0) :
    leg s r f F a = integralZ (boxZ a.2 v) (payload s f F a.1) := by
  unfold leg
  have z : integralZ (boxZ v (far s r)) (payload s f F a.1) = 0 := by
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    intro u hu
    rw [boxZ_set_k] at hu
    rw [payload, off_interval s rich.aperture h off hu, zero_smul]
  rw [← boxZ_add_k (b := v) ((payload_lifts s rich hf _).mono (Set.subset_univ _)), z, add_zero]

/-- Slope interval path. -/
private def path (s : Side) (f : Wing K) (a : Coord K) (u : K) : Coord K :=
  (a.1, f.warp.slope a + s.sign*u)

private def node (s : Side) (f : Wing K) (a : Coord K) (u : K) : K :=
  f.warp.aff (path s f a u)

private theorem slope_node (u : K) :
    f.warp.slope (a.1,node s f a u) = f.warp.slope a + s.sign*u := rich.warp.slope_aff ..

private theorem node_zero : node s f a 0 = a.2 := by
  rw [node,path,mul_zero,add_zero]; exact rich.warp.aff_slope ..

private theorem child {u : K} (hu : 0 ≤ u) (h : Awake f a)
    (nz : weight s f (a.1,node s f a u) ≠ 0) :
    Awake f (a.1,node s f a u) := by
  refine h.trail rich.aperture (trail_of s rich.aperture ?_ nz)
  have m := rich.warp.strictMono_slope a.1
  cases s
  · simp only [Side.sign_plus, one_mul]
    refine m.le_iff_le.mp ?_
    rw [slope_node _ rich]
    exact le_add_of_nonneg_right (by simpa only [Side.sign_plus, one_mul] using hu)
  · simp only [Side.sign_minus, neg_one_mul, neg_le_neg_iff]
    refine m.le_iff_le.mp ?_
    rw [slope_node _ rich]
    exact add_le_of_nonpos_right (by simp [hu])

private theorem node_off (h : Awake f a) :
    weight s f (a.1,node s f a 3) = 0 := by
  by_contra bad
  have up := abs_le.mpr (rich.aperture.slope
    ((child s rich (by norm_num : (0:K) ≤ 3) h bad).lit rich.aperture))
  have cent := abs_le.mpr (rich.aperture.slope (h.lit rich.aperture))
  have low := (abs_sub _ _).trans (add_le_add up cent)
  rw [slope_node _ rich, add_sub_cancel_left, abs_mul, Side.abs_sign] at low
  norm_num at low

private theorem guard (h : Awake f a) (nz : weight s f a ≠ 0) :
    f.warp.limit s (f.warp.bend a) = 1 := by
  cases s
  · exact rich.aperture.guard_plus (h.lit rich.aperture) h.shine
      (Ne.symm (sub_ne_zero.mp nz))
  · exact rich.aperture.guard_minus (h.lit rich.aperture) h.shine nz

private theorem weight_eq [ChartTheory]
    {F Z} (pays : Pays s f F Z) (b : Coord K)
    (awake : weight s f b ≠ 0 → Awake f b) :
    (ruling f).weight s 0 0 (f.warp.bend b) * Z (f.chart.pos b) =
      f.warp.stretch (f.warp.bend b) • payload s f F b.1 b.2 := by
  change flare 0 (f.chart.light (f.warp.unbend _)) *
    flare 0 (f.warp.limit s _) * _ = _
  rw [rich.warp.unbend_bend]
  by_cases nz : weight s f b ≠ 0
  · have hb := awake nz
    have fl : flare 0 (f.chart.light b) = 1 :=
      flare_one (by rw [hb.light rich.aperture]; norm_num)
    rw [fl, guard s rich hb nz, flare_one (by norm_num), one_mul, one_mul]
    exact pays b (fl.symm ▸ one_ne_zero)
  · have hr : payload s f F b.1 b.2 = 0 := by
      simp only [payload, Prod.mk.eta, not_ne_iff.mp nz, zero_smul]
    by_cases hz : flare 0 (f.chart.light b) = 0
    · rw [hz, zero_mul, zero_mul, hr, smul_zero]
    · rw [pays b hz, hr, smul_zero, mul_zero]

private theorem sample_eq [ChartTheory] {F Z}
    (pays : Pays s f F Z) (h : Awake f a) {u : K} (hu : 0 ≤ u) :
    sample s (ruling f) Z a u =
      f.warp.stretch (path s f a u) • payload s f F a.1 (node s f a u) := by
  have t := weight_eq s rich pays (f.warp.unbend (path s f a u)) (child s rich hu h)
  rw [rich.warp.bend_unbend] at t
  have root : flare 1 ((ruling f).chart.light a) = 1 :=
    flare_one (by change 1 ≤ 2^1 * f.chart.light a; rw [h.light rich.aperture]; norm_num)
  simp only [sample, root, one_mul]
  exact t

variable [ArcTheory]

private theorem node_dif (u : K) :
    HasDifZ (node s f a) u 1 (s.sign * f.warp.stretch (path s f a u)) := by
  let m (v : K) := f.warp.slope a + s.sign*v
  have md : HasDifZ m u 1 s.sign := by
    have hi : HasDifZ (fun v : K => v) u 1 1 := .id
    have d := (HasDifZ.const (f.warp.slope a)).add ((HasDifZ.const s.sign).mul hi)
    rw [zero_mul, mul_one, zero_add, zero_add] at d
    exact d
  have line : HasDifZ (fun t : K => (a.1,t)) (m u) 1 (0,1) :=
    (HasDifZ.const _).pair .id
  have ha : HolAt f.warp.aff (a.1,m u) := ⟨_, rich.smooth.warp_aff.hol _⟩
  have d : HasDifZ (fun t => f.warp.aff (a.1,t)) (m u) 1 (difZ f.warp.aff (a.1,m u) (0,1)) :=
    line.comp ha
  have out := d.comp_k md
  exact out

variable [ChartTheory] [IntegrationTheory]

/-- Change from slope to affine variable. -/
theorem half_eval {F Z}
    (lt : Lifts f.warp.stretch)
    (pays : Pays s f F Z)
    (hf : Lifts F) (h : Awake f a) :
    s.sign • half s (ruling f) Z a = leg s r f F a := by
  have lp : Lifts (path s f a) :=
    (LiftsOn.const _).pair ((LiftsOn.const _).add ((LiftsOn.const _).mul LiftsOn.id))
  have ln : Lifts (node s f a) := by have := lc rich.smooth.warp_aff.lifts lp; exact this
  have ld := (LiftsOn.const s.sign).mul (lc lt lp)
  have cv := boxZ_subst (a:=0) (b:=3) (payload_lifts s rich hf a.1)
    (ln.mono (Set.subset_univ _)) (ld.mono (Set.subset_univ _))
    (fun _ _ => node_dif s rich _)
  rw [node_zero s rich] at cv
  rw [leg_eq s rich hf h (node_off s rich h), ← cv, half, ← integralZ_smul]
  refine integralZ_congr' (fun u hu => ?_)
  rw [boxZ_set_k, Set.uIcc_of_le (by norm_num : (0 : K) ≤ 3)] at hu
  rw [sample_eq s rich pays h hu.1, mul_smul]

end

section
variable {F G : K4 → KC} {g : Wing K} {b : Coord K}

private theorem leg_congr
    (ap : f.Aperture r) (ap' : g.Aperture r)
    (a1 : Awake f a) (b1 : Awake g b)
    (time : a.2 = b.2)
    (agree : ∀ t, Trail f a t ∨ Trail g b t →
      payload s f F a.1 t = payload s g G b.1 t) :
    leg s r f F a = leg s r g G b := by
  rw [leg, leg, time]
  apply integralZ_congr'
  intro t ht
  rw [boxZ_set_k] at ht
  by_cases i : weight s g (b.1,t) = 0
  · by_cases j : weight s f (a.1,t) = 0
    · rw [payload, payload, i, j, zero_smul, zero_smul]
    · exact agree _ (.inl (a1.trail_far s ap (time.symm ▸ ht) j))
  exact agree _ (.inr (b1.trail_far s ap' ht i))

theorem leg_deck {g₀} (rich : f.Rich r g₀) (F)
    (a1 : Awake f a) (b1 : Awake f b) (same : f.chart.Same a b) :
    leg s r f F a = leg s r f F b := by
  refine leg_congr s rich.aperture rich.aperture a1 b1
    (rich.chart.deck_snd same) (fun t trail => ?_)
  have mate : f.Mate (a.1,t) (b.1,t) := by
    have ab : f.Mate a b := ⟨a1.lit rich.aperture, b1.lit rich.aperture, same⟩
    rcases trail with ht | ht
    · exact (rich.twins ab).along ((a1.trail rich.aperture ht).lit rich.aperture)
    · have ba : f.Mate b a := ⟨ab.right,ab.left,same.symm⟩
      have rev := (rich.twins ba).along ((b1.trail rich.aperture ht).lit rich.aperture)
      exact ⟨rev.right,rev.left,rev.same.symm⟩
  rw [payload, payload, mate.same.pos]
  cases s <;> rw [weight, weight, (rich.twins mate).hinge]

theorem leg_pair {i : Iso} {z pitch ratio U full}
    (ap : f.Aperture r) (ap' : g.Aperture r)
    (a1 : Awake f a) (b1 : Awake g b)
    (pair : BridgePair pitch ratio U i full f g z a b)
    (sync : ∀ t, Trail f a t → Trail g b t →
      g.chart.pos (b.1,t) = i.pos (f.chart.pos (a.1,t)) →
      G (g.chart.pos (b.1,t)) = F (f.chart.pos (a.1,t))) :
    leg s r g G b = leg s r f F a := by
  have time := pair.here.patch.ruling
  refine leg_congr s ap' ap b1 a1 time (fun t trail => ?_)
  have patch := (pair.trail trail.symm).2.patch
  have iff : Trail g b t ↔ Trail f a t := by
    rw [Trail, Trail, time, patch.hinge]
  have ht := trail.elim iff.mp id
  rw [payload, payload, sync _ ht (iff.mpr ht) patch.pos]
  cases s <;> rw [weight, weight, patch.hinge]

end

private theorem push_eval [ChartTheory] [ArcTheory] [IntegrationTheory]
    {F Z : K4 → KC} {g₀} (rich : f.Rich r g₀)
    (lt : Lifts f.warp.stretch)
    (pays : Pays s f F Z) (hf : Lifts F) (h : Awake f a) :
    s.sign • f.chart.push 0 (half s (ruling f) Z) (f.chart.pos a) =
      leg s r f F a := by
  have ha := h.light rich.aperture
  let x := f.chart.pos a
  have al : 0 < f.chart.light a := ha.symm ▸ one_pos
  have pad : f.chart.pad x = 1 := (rich.chart.pad_at al).trans ha
  have pad' := pad.symm ▸ (show (0:K) < 1 from one_pos)
  have share : ∑ j, (f.chart.share j x : KC) = 1 := by
    rw [← KC.ofK_sum, rich.chart.sum_share pad', KC.ofK_one]
  have back j (hj : 0 < f.chart.share j x) :
      s.sign • half s (ruling f) Z (f.chart.back j x) = leg s r f F a := by
    have same : f.chart.Same a (f.chart.back j x) :=
      ⟨al, by rw [rich.chart.light_back pad' hj]; exact pad',
        (rich.chart.pos_back pad' hj).symm⟩
    have deck := rich.deck (h.lit rich.aperture) same
    have awake : Awake f (f.chart.back j x) :=
      ⟨deck.shine ▸ h.shine, deck.canvas ▸ h.canvas⟩
    rw [half_eval s rich lt pays hf awake, ← leg_deck s rich F h awake same]
  change s.sign • f.chart.push _ _ x = _
  rw [Chart.push, pad, flare_one (by norm_num), one_mul, Finset.smul_sum]
  calc
    _ = ∑ j, (f.chart.share j x : KC) * leg s r f F a := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (rich.chart.share j x).1.eq_or_lt with e | e
      · rw [← e, KC.ofK_zero, zero_mul, smul_zero, zero_mul]
      rw [← mul_smul_comm, back j e]
    _ = _ := by rw [← Finset.sum_mul, share, one_mul]

/-! ## Realization on a tape -/

variable {β ρ : Type}
local notation "V" => (ρ → K)

/-- Palette for a family of wings. -/
@[expose] def palette (W : β → V → Wing K) (band : ℝ) : Palette β ρ :=
  ⟨band, fun i v => ruling (W i v)⟩

private def slice (F : Ground β ρ) (i : β) (v : V) : K4 → KC :=
  fun x => F i (v,x)

variable {P A : Ground β ρ → Prop} {W : β → (ρ → K) → Wing K}
  {band fee w η cost : ℝ}

private theorem pays_field
    (installed : (palette W band).Installed fee A)
    (hinge : (palette W band).Allows A (fun i z => ((W i z.1).hinge z.2 : KC)))
    (st : Stable P)
    (mul : ∀ {c F}, A c → P F → P (c * F))
    {F} (hf : P F) :
    ∃ Z, P Z ∧ ∀ i v, Pays s (W i v) (slice F i v) (slice Z i v) := by
  obtain ⟨m, hm, em⟩ := installed.stretch 0
  obtain ⟨h, hh, eh⟩ := hinge 0
  dsimp only [Palette.chart, Palette.warp, palette, ruling] at em eh
  cases s
  · refine ⟨_, mul hm (st.sub hf (mul hh hf)), ?_⟩
    intro i v a ha
    unfold payload slice
    rw [Pi.mul_apply, Pi.mul_apply, Pi.sub_apply, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
      ← em i v a ha, ← eh i v a ha, weight, sub_smul, one_smul,
      KC.smul_def, KC.smul_def]
  · refine ⟨_, mul hm (mul hh hf), ?_⟩
    intro i v a ha
    unfold payload slice
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      ← em i v a ha, ← eh i v a ha,
      KC.smul_def, KC.smul_def, weight]

/-- Affine-switch move preserving the tape, through any awake aperture. -/
theorem leg_field [Finite ρ]
    [ArcTheory] [IntegrationTheory] [HullTheory] [SepTheory] [ChartTheory]
    {g : β → V → K4 → Wing.M4}
    (rich : ∀ i v, (W i v).Rich r (g i v))
    (quality : (palette W band).Quality w η cost)
    (installed : (palette W band).Installed fee A)
    (hinge : (palette W band).Allows A (fun i z => ((W i z.1).hinge z.2 : KC)))
    (st : Stable P)
    (mul : ∀ {c F}, A c → P F → P (c * F))
    (act : ∀ {F}, P F → ∀ m : Move, m.Legal band → P ((palette W band).act m F))
    {F} (hf : P F) :
    ∃ Y, P Y ∧ ∀ i v a, Awake (W i v) a →
      Y i (v,(W i v).chart.pos a) = leg s r (W i v) (fun x => F i (v,x)) a := by
  obtain ⟨Z,hz,pays⟩ := pays_field s installed hinge st mul hf
  have h := rim_mem s _ _ quality (fun i v _ vis =>
    abs_le.mpr ((rich i v).aperture.slope (visible_iff.mp vis))) st hz (act hz)
  refine ⟨_, st.smul (s.sign : KC) h, fun i v a ha => ?_⟩
  have lt := lc (quality.vision.warp i).stretch.lifts ((LiftsOn.const v).pair LiftsOn.id)
  have lf := lc (st.good hf i) ((LiftsOn.const v).pair LiftsOn.id)
  have e := push_eval s (rich i v) lt (pays i v) lf ha
  rw [KC.smul_def] at e
  exact e

end Rim
end

/-!
# Aperture geometry for rescue

Threshold predicates for a zone on a wing of an untiled stave,
linking spacetime support with pose support; geometry along
motions and Euclidean pairing. See ADS bchirp and breact.
-/

open ZoomCalc DSL Stave Rotate Filter

variable [Zoom]

/-! ## Untiled poses -/

section
variable {w : Wing K} (plain : w.Plain)
include plain

theorem plain_hit (z a) : w.hit z a = w.chart.pos a := by
  simp [Wing.hit, Wing.enter, plain.skew]

theorem plain_frame (z a) :
    w.frame 0 z a = w.frame 0 0 a := by
  have jac : w.jac z a = w.jac 0 a := by
    apply Matrix.ext
    intro i j
    refine congrFun (difZ_congr_line (Eventually.of_forall ?_)) i
    intro
    rw [plain_hit plain, plain_hit plain]; rfl
  have opt : w.opt z a = w.opt 0 a := funext fun _ =>
    difZ_congr_line (Eventually.of_forall fun _ =>
      (congrFun (plain.u _) _).trans (congrFun (plain.u _) _).symm)
  rw [Wing.frame, Wing.frame, Wing.adapt, Wing.adapt, jac, opt]

theorem plain_screen (g z a) :
    w.screen g 0 z a = w.screen g 0 0 a := by
  rw [Wing.screen, Wing.screen, Wing.metric, Wing.metric,
    plain_hit plain, plain_hit plain, plain_frame plain]

end

/-! ## Slope geometry of a paired patch

Pairing in a halo is given in affine coordinates, so compare
the slope germs by first locating both evaluation points.
-/

variable {r : Gear} {f g : Wing K} {a b : Coord K}
  {nom nom' : K4 → Wing.M4}

theorem lit_shift (rich : f.Rich r nom) (la : f.Lit a) {h} (hh : High r.b h) :
    f.Lit (a + h) := by
  have ha := Bright.pos la
  exact ((rich.twins ⟨la, la, ha, ha, rfl⟩).mate_shift hh).left

theorem paired_warp [ArcTheory]
    (fa : f.Rich r nom) (gb : g.Rich r nom')
    (la : f.Lit a) (lb : g.Lit b)
    {pitch ratio i} (h : Paired pitch ratio i f g a b) :
    g.warp.stretch (g.warp.bend b) = f.warp.stretch (f.warp.bend a) ∧
    g.warp.gSlope (g.warp.bend b) = f.warp.gSlope (f.warp.bend a) := by
  suffices ∀ᶠ t : K in nhdsZ 0,
      let c := g.warp.bend b + t • (0, 1)
      let d := f.warp.bend a + t • (0, 1)
      g.warp.aff c = f.warp.aff d ∧ g.warp.g c = f.warp.g d from
    ⟨difZ_congr_line (this.mono fun _ e => e.1), difZ_congr_line (this.mono fun _ e => e.2)⟩
  have ct : HolAt f.warp.aff (f.warp.bend a) := ⟨_, fa.smooth.warp_aff.hol _⟩
  have lim := (limZ_line (f.warp.bend a) (0, 1)).cont ct.contAtZ
  rw [Warp.bend, fa.warp.aff_slope] at lim
  refine (lim.high (max pitch r.b)).mono ?_
  intro t hi
  let y := f.warp.slope a + t
  let s := f.warp.aff (a.1, y)
  simp only [Warp.bend, h.patch.slope, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
    Prod.mk_add_mk, add_zero] at hi ⊢
  have hd : High (max pitch r.b) ((0, s - a.2) : Coord K) :=
    high_prod_iff.mpr ⟨.zero, hi⟩
  have ea : a + (0, s - a.2) = (a.1, s) := by ext <;> simp
  have eb : b + (0, s - a.2) = (b.1, s) := by ext <;> simp [h.patch.ruling]
  have patch := h.halo (hd.mono (le_max_left ..))
  rw [ea, eb] at patch
  have yf : f.warp.slope (a.1, s) = y := fa.warp.slope_aff ..
  have yg := patch.slope.trans yf
  refine ⟨?_, ?_⟩
  · change g.warp.aff (b.1, y) = s
    rw [← yg, gb.warp.aff_slope]
  · have qa := (fa.calibration (ea ▸ lit_shift fa la (hd.mono (le_max_right ..)))).wq
    have qb := (gb.calibration (eb ▸ lit_shift gb lb (hd.mono (le_max_right ..)))).wq
    rw [Warp.bend, yf] at qa
    rw [Warp.bend, yg, patch.q, patch.w] at qb
    exact qb.symm.trans qa

/-! ## Closed support criterion -/

private theorem misses {w : ℝ} [ArcTheory] {f : K4 → K}
    (h : UniformZ w f) {x y} (ne : f x ≠ y) : ∀ᶠ z in nhdsZ x, f z ≠ y := by
  have hl : HolAt f x := ⟨_, h.hol _⟩
  obtain ⟨_, low⟩ := exists_low (sub_ne_zero.mpr ne)
  have t := (LimZ.id.cont hl.contAtZ).sub (.const y)
  exact (t.eventually_low low).mono fun _ l => sub_ne_zero.mp l.ne_zero

theorem positive_branch {c : Chart K} (h : c.Legal)
    {x} (hx : 0 < c.pad x) : ∃ j, 0 < c.share j x := by
  by_contra! neg
  have total : 0 < ∑ j, c.share j x := (h.sum_share hx).symm ▸ one_pos
  exact total.not_ge (Finset.sum_nonpos fun _ _ => neg _)

/-- The position image of a fully bright closed zone is closed. -/
private theorem closed_image [ArcTheory] (rich : f.Rich r nom)
    {P : Coord K → Prop}
    (light : ∀ ⦃a⦄, P a → f.chart.light a = 1)
    (deck : ∀ ⦃a b⦄, P a → f.chart.Same a b → P b)
    (closed : ∀ ⦃a⦄, ¬ P a → ∀ᶠ b in nhdsZ a, ¬ P b)
    {x} (hx : ¬ ∃ a, P a ∧ x = f.chart.pos a) :
    ∀ᶠ y in nhdsZ x, ¬ ∃ b, P b ∧ y = f.chart.pos b := by
  have up a (ha : P a) : 0 < f.chart.light a := (light ha).symm ▸ one_pos
  have pad a (ha : P a) : f.chart.pad (f.chart.pos a) = 1 :=
    (rich.chart.pad_at (up _ ha)).trans (light ha)
  by_cases h : f.chart.pad x ≠ 1
  · refine (misses rich.smooth.chart_pad h).mono ?_
    rintro _ miss ⟨_, hb, rfl⟩; exact miss (pad _ hb)
  have p : 0 < f.chart.pad x := (not_ne_iff.mp h).symm ▸ one_pos
  obtain ⟨j, sj⟩ := positive_branch rich.chart p
  have np : ¬ P (f.chart.back j x) := fun hb =>
    hx ⟨_, hb, (rich.chart.pos_back p sj).symm⟩
  have ct : HolAt (f.chart.back j) x := ⟨_, (rich.smooth.chart_back j).hol _⟩
  refine ((misses (rich.smooth.chart_share j) sj.ne').and
    (ct.contAtZ.tendsto.eventually (closed np))).mono ?_
  rintro _ ⟨nz, miss⟩ ⟨b, hb, rfl⟩
  have pb : 0 < f.chart.pad (f.chart.pos b) := (pad _ hb).symm ▸ one_pos
  have sjb := lt_of_le_of_ne (rich.chart.share _ _).1 nz.symm
  apply miss
  exact deck hb ⟨up _ hb, (rich.chart.light_back pb sjb).symm ▸ pb, (rich.chart.pos_back pb sjb).symm⟩

/-! ## Zones

On pose space we have:

* a working zone (`Zone`), through launches with high shine (`Glow`);
* a thin buffer (`Buffer`) on neighboring launches, as support margin.

The position image of the zone (`Here`) is where we'll issue notes.
-/

open SlotAperture

@[expose] def Glow (f : Wing K) (l : Launch K) : Prop :=
  ShadeLE 0.96 (f.shine l)

@[expose] def Zone (f : Wing K) (a : Coord K) : Prop :=
  Glow f a.1 ∧ ShadeLE 0.17 (f.canvas a)

@[expose] def Buffer (f : Wing K) (a : Coord K) : Prop :=
  ¬ Glow f a.1 ∧ ShadeLE 0.94 (f.shine a.1) ∧ ShadeLE 0.17 (f.canvas a)

@[expose] def Here (f : Wing K) (x : K4) : Prop :=
  ∃ a, Zone f a ∧ x = f.chart.pos a

theorem Glow.high {l} (h : Glow f l) : 0.95 ≤ f.shine l :=
  (ShadeLE.gt h (.milli (by norm_num))).le

theorem Glow.deck {l : Launch K} (h : Glow f l) {m} (eq : f.shine m = f.shine l) :
    Glow f m := by rwa [Glow,eq]

theorem Zone.canvas (h : Zone f a) : 0.16 ≤ f.canvas a :=
  (h.2.gt (.milli (by norm_num))).le

theorem Zone.awake (h : Zone f a) : Rim.Awake f a :=
  ⟨lt_of_lt_of_le (by norm_num) h.1.high, lt_of_lt_of_le (by norm_num) h.canvas⟩

theorem Zone.light (h : Zone f a) (rich : f.Rich r nom) :
    f.chart.light a = 1 :=
  h.awake.light rich.aperture

theorem Zone.lit (h : Zone f a) (rich : f.Rich r nom) : f.Lit a :=
  h.awake.lit rich.aperture

theorem Zone.flare (h : Zone f a) (rich : f.Rich r nom) [ChartTheory] :
    flare 0 (f.chart.light a) = 1 :=
  flare_one (by rw [h.light rich]; norm_num)

theorem Zone.flash (h : Zone f a) : Flash f a :=
  ⟨le_trans (by norm_num) h.1.high, le_trans (by norm_num) h.canvas⟩

theorem Zone.transfer {ratio i} (patch : Patch ratio i f g a b) :
    Zone g b ↔ Zone f a := by
  rw [Zone, Zone, Glow, Glow, patch.shine, patch.canvas]

theorem Zone.deck (h : Zone f a) (rich : f.Rich r nom) (same : f.chart.Same a b) : Zone f b :=
  let d := rich.deck (h.lit rich) same
  ⟨h.1.deck d.shine.symm, d.canvas ▸ h.2⟩

theorem Zone.trail (h : Zone f a) (rich : f.Rich r nom) {t} (trail : Trail f a t) :
    Zone f (a.1,t) :=
  ⟨h.1, h.2.trans_le (Rim.trail_canvas rich.aperture h.awake.shine trail)⟩

theorem Zone.here (h : Zone f a) : Here f (f.chart.pos a) := ⟨a,h,rfl⟩

/-- Through light, the image in position reflects zone membership. -/
theorem of_here (rich : f.Rich r nom) (light : 0 < f.chart.light a)
    (h : Here f (f.chart.pos a)) : Zone f a :=
  let ⟨_,z,e⟩ := h
  z.deck rich ⟨Bright.pos (z.lit rich), light, e.symm⟩

theorem Buffer.awake (h : Buffer f a) : Rim.Awake f a :=
  ⟨h.2.1.pos (.milli (by norm_num)), h.2.2.pos (.milli (by norm_num))⟩

theorem Buffer.trail (h : Buffer f a) (rich : f.Rich r nom) {t} (trail : Trail f a t) :
    Buffer f (a.1,t) :=
  ⟨h.1, h.2.1, h.2.2.trans_le (Rim.trail_canvas rich.aperture h.awake.shine trail)⟩

theorem Buffer.outside (h : Buffer f a) (rich : f.Rich r nom) :
    ¬ Here f (f.chart.pos a) :=
  fun hz => h.1 (of_here rich (Bright.pos (h.awake.lit rich.aperture)) hz).1

/-! ## Neighborhoods -/

variable [ArcTheory] (rich : f.Rich r nom)
include rich

private theorem shine_small {l m} (high : High r.b (m - l)) :
    High 0 (f.shine m - f.shine l) := by
  refine (rich.smooth.shine.hol l).mapsTo_disc ?_ high
  intro u _
  exact Price.one.of_le (rich.aperture.shine u).1 (rich.aperture.shine u).2

private theorem canvas_small (high : High r.b (b - a)) :
    High 0 (f.canvas b - f.canvas a) := by
  refine (rich.smooth.canvas.hol a).mapsTo_disc ?_ high
  intro u _
  exact Price.one.of_le (rich.aperture.canvas u).1 (rich.aperture.canvas u).2

theorem Glow.near {l m} (h : Glow f l) (high : High r.b (m - l)) : Glow f m :=
  ShadeLE.of_high_right h (shine_small rich high)

theorem Zone.near (h : Zone f a) (high : High r.b (b - a)) : Zone f b :=
  ⟨h.1.near rich high.fst, h.2.of_high_right (canvas_small rich high)⟩

theorem Buffer.near (h : Buffer f a) (high : High r.b (b - a)) : Buffer f b :=
  ⟨fun hb => h.1 (hb.near rich high.sub_symm.fst),
   h.2.1.of_high_right (shine_small rich high.fst),
   h.2.2.of_high_right (canvas_small rich high)⟩

theorem closed {x} (hx : ¬ Here f x) : ∀ᶠ y in nhdsZ x, ¬ Here f y :=
  closed_image rich (fun _ h => Zone.light h rich) (fun _ _ h => Zone.deck h rich)
    (fun _ h => (LimZ.id.high r.b).mono fun _ high z => h (z.near rich high.sub_symm)) hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue
