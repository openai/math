module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Feather.Tags
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay
public import OAI.Analysis.AsymptoticField.ElemJet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
import OAI.Analysis.AsymptoticField.JetScale


open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ChargingGeometry.Feather
open Analysis.AsymptoticField Set Filter
open scoped Topology FastCol

variable [Scale]

/-!
## An interpolation calculation

The interpolant connects values on **moving** tags. Its derivative
is still a convex combination (of tag slopes and the secant).
-/

section

def blend (t x y : 𝓡) := (1 - t) * x + t * y

def angle (s x y : 𝓡) := (s - x) / (y - x)

def secant (x y X Y : 𝓡) := (Y - X) / (y - x)

/-- Positive of norm one. -/
structure Full (x : 𝓡) : Prop where
  pos : 0 < x
  norm : ‖x‖ = 1

variable {t x y : 𝓡}

theorem blend_self (t x) : blend t x x = x := by
  rw [blend, ← add_mul, sub_add_cancel, one_mul]

theorem blend_mono (ht : t ∈ Icc 0 1) {a b} (hx : x ≤ a) (hy : y ≤ b) :
    blend t x y ≤ blend t a b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)

theorem blend_mem (ht : t ∈ Icc 0 1) (h : x ≤ y) : blend t x y ∈ Icc x y :=
  ⟨(blend_self t x).symm.trans_le (blend_mono ht le_rfl h),
    (blend_mono ht h le_rfl).trans_eq (blend_self t y)⟩

theorem blend_full (ht : t ∈ Icc 0 1) (hx : Full x) (hy : Full y) :
    Full (blend t x y) := by
  have aux {l r} (fl : Full l) (fr : Full r) (hl : l ≤ blend t x y) (hr : blend t x y ≤ r) :
      Full (blend t x y) :=
    ⟨fl.pos.trans_le hl, le_antisymm
      ((norm_mono (fl.pos.le.trans hl) hr).trans_eq fr.norm)
      (fl.norm.symm.trans_le (norm_mono fl.pos.le hl))⟩
  rcases le_total x y with h | h
  · exact aux hx hy (blend_mem ht h).1 (blend_mem ht h).2
  · exact aux hy hx ((blend_self t y).symm.trans_le (blend_mono ht h le_rfl))
      ((blend_mono ht le_rfl h).trans_eq (blend_self t x))

theorem angle_recover (s) (h : y - x ≠ 0) :
    blend (angle s x y) x y = s := by
  rw [blend, sub_mul, one_mul, sub_add, ← mul_sub,
    ← neg_sub y, mul_neg, angle, div_mul_cancel₀ _ h]
  rw [neg_sub, sub_sub_cancel]

/-- derivative value, expressed as nested convex combinations -/
def slope (d m a b u v : 𝓡) :=
  blend d (blend a m u) (blend b m v)

private theorem blend_deriv {s} {x y d : 𝓡 → 𝓡} {a b e}
    (hx : HasDerivAt x a s) (hy : HasDerivAt y b s) (hd : HasDerivAt d e s) :
    HasDerivAt (fun r => blend (d r) (x r) (y r))
      (e * (y s - x s) + blend (d s) a b) s := by
  have h := ((hd.const_sub 1).mul hx).add (hd.mul hy)
  rw [mul_sub, blend, sub_eq_add_neg, add_comm (e * _), add_add_add_comm,
    ← neg_mul]
  exact h

private theorem slope_formula (d m a b u v : 𝓡) :
    slope d m a b u v = (1 - blend d a b) * m + blend d (a * u) (b * v) := by
  unfold slope blend
  ring

theorem bridge_deriv {s} {x y X Y : 𝓡 → 𝓡} {a b u v}
    (hne : ∀ r, y r - x r ≠ 0)
    (hx : HasDerivAt x a s) (hy : HasDerivAt y b s)
    (hX : HasDerivAt X (a * u) s) (hY : HasDerivAt Y (b * v) s) :
    HasDerivAt (fun r => blend (angle r (x r) (y r)) (X r) (Y r))
      (slope (angle s (x s) (y s)) (secant (x s) (y s) (X s) (Y s)) a b u v) s := by
  let d r := angle r (x r) (y r)
  have hd : DifferentiableAt 𝓡 d s :=
    (((hasDerivAt_id' s).sub hx).div (hy.sub hx) (hne s)).differentiableAt
  have recover : (fun r => blend (d r) (x r) (y r)) = fun r => r :=
    funext fun r => angle_recover _ (hne r)
  have a' := blend_deriv hx hy hd.hasDerivAt
  rw [recover] at a'
  have eq := eq_sub_of_add_eq (a'.unique (hasDerivAt_id' s))
  rw [slope_formula, ← eq, mul_assoc, secant, mul_div_cancel₀ _ (hne s)]
  exact blend_deriv hX hY hd.hasDerivAt

variable [Selected] {k s : 𝓡}

def fraction (k s) := angle s (left k s) (right k s)

theorem fraction_mem (k s) : fraction k s ∈ Icc 0 1 :=
  ⟨div_nonneg (sub_nonneg.mpr (left_le ..)) (gap_pos ..).le,
    (div_le_one (gap_pos k s)).mpr (sub_le_sub_right (le_right k s) _)⟩

theorem fraction_edge (h : left k s = s ∨ right k s = s) (F : 𝓡 → 𝓡) :
    blend (fraction k s) (F (left k s)) (F (right k s)) = F s := by
  rw [fraction, angle, blend]
  rcases h with h | h
  · rw [h, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
  · have ne := (gap_pos k s).ne'
    rw [h] at ne ⊢
    rw [div_self ne, sub_self, zero_mul, zero_add, one_mul]

theorem fraction_regular : Regular (fun z : 𝓡 × 𝓡 => fraction z.2 z.1) :=
  (RegularOn.id.fst.sub left_regular).div (right_regular.sub left_regular)
    fun _ _ => (gap_pos ..).ne'

theorem Gap.jet_fraction (g : Gap k s) (h : Band s) :
    JetBound capOne (fraction k) s 1 := by
  have a := g.jet_left h
  have b := g.jet_right h
  exact ((h.jet.sub a).div (b.sub a) (gap_pos ..).ne'
    (by rw [max_self]; exact (g.norm_gap h).ge)).mono
      (by rw [max_self, div_one])

end

/-! ## Filling the gaps in log-speed -/

abbrev Pair := 𝓡 × 𝓡
abbrev Portal := Pair × 𝓡

theorem cap_zero [MovingLoop] (p) : (0 : Pair) ∈ MovingLoop.cap p :=
  ⟨norm_zero.trans_le zero_le_one, norm_zero.trans_le (inv_nonneg.mpr (norm_nonneg _))⟩

theorem jet_snd {cap : Set Pair} {Q : Set 𝓡} (hQ : 0 ∈ Q)
    {x : Portal} {f : 𝓡 → 𝓡} {A} (hf : JetBound Q f x.2 A) :
    JetBound (cap ×ˢ Q) (fun y => f y.2) x A :=
  hf.comp (positiveOrderJetBound_snd hQ fun _ h => h.2)

theorem capOne_zero : (0 : 𝓡) ∈ capOne := norm_zero.trans_le zero_le_one

/-- Substitute in the speed parameter. -/
theorem jet_bend [MovingLoop] {p : Pair} {s B} {Q : Set 𝓡} (hQ : 0 ∈ Q)
    {f : Portal → 𝓡} {r : 𝓡 → 𝓡} {A}
    (hr : JetBound Q r s B)
    (hf : JetBound (MovingLoop.cap p ×ˢ {v | ‖v‖ ≤ B}) f (p, r s) A) :
    JetBound (MovingLoop.cap p ×ˢ Q) (fun y => f (y.1, r y.2)) (p, s) A :=
  hf.comp (f := fun y : Portal => (y.1, r y.2))
    ((positiveOrderJetBound_fst (cap_zero p) fun _ h => h.1).prod (jet_snd hQ hr).map)

theorem window_open : IsOpen (strip window) := isOpen_Ioo.prod isOpen_univ

section

variable [Selected]

/-- Admissible arguments for the geodesic in log coordinates. -/
def lanes : Set 𝓡 := {r | ExpOK r ∧ grid.Safe (cexp r)}

/-- Larger domain where we construct the interpolated profile. -/
def deck : Set Portal := strip window ×ˢ {s | Band s}

theorem lanes_open : IsOpen lanes := by
  refine isOpen_iff_mem_nhds.mpr fun r hr => ?_
  have e := isOpen_expOK.mem_nhds hr.1
  exact inter_mem e ((niOn_cexp.continuousOn.continuousAt e)
    ((safe_open grid).mem_nhds hr.2))

theorem deck_open : IsOpen deck := by
  refine window_open.prod (isOpen_iff_mem_nhds.mpr fun s h => ?_)
  change Band s at h
  have e := isOpen_expOK.mem_nhds h.ok
  have c := niOn_cexp.continuousOn.continuousAt e
  have p := zero_lt_one.trans (h.fast.trans_le h.bound)
  filter_upwards [e, c.norm (lt_mem_nhds h.fast), c ((um_box_isOpen p).mem_nhds h.bound)]
    with z hz l r using ⟨hz, l, r⟩

variable [MovingLoop] [Ray] {p : Pair} {r : 𝓡}

/-- Geodesic in log coordinates. -/
def profile (x : Portal) := clog (Ray.P (cexp x.2) x.1)
def push (p : Pair) (r) := cexp r * Ray.J (cexp r) p / Ray.P (cexp r) p

theorem profile_reg : RegularOn profile (strip window ×ˢ lanes) :=
  (Ray.P_reg.comp (RegularOn.id.fst.prod (RegularOn.id.snd.cexp fun _ h => h.2.1))
    (fun _ h => ⟨h.1, h.2.2⟩)).clog (fun _ h => (Ray.beam h.2.2 h.1.1).P_pos.ne')

theorem profile_jet (hp : p.1 ∈ window) (hr : r ∈ lanes) :
    JetBound (MovingLoop.cap p ×ˢ capOne) profile (p, r) 1 :=
  (jet_bend capOne_zero (cjet_cexp hr.1) (Ray.beam hr.2 hp).P_jet).clog
    (Ray.beam hr.2 hp).P_pos.ne' le_rfl

theorem push_full (hp : p.1 ∈ window) (hr : r ∈ lanes) : Full (push p r) := by
  have a := (Ray.beam hr.2 hp).P_pos
  refine ⟨div_pos (mul_pos hr.2.pos (Ray.beam hr.2 hp).J_pos) a, ?_⟩
  rw [push, norm_div, norm_mul, ← (Ray.beam hr.2 hp).norm_P,
    div_self (norm_ne_zero_iff.mpr a.ne')]

theorem profile_deriv (hp : p.1 ∈ window) (hr : r ∈ lanes) :
    HasDerivAt (fun z => profile (p, z)) (push p r) r := by
  rw [push, div_eq_mul_inv, mul_comm (cexp r), mul_comm]
  exact (hasDerivAt_clog (Ray.beam hr.2 hp).P_pos.ne').comp r
    ((Ray.beam hr.2 hp).speed.comp r (hasDerivAt_cexp hr.1))

variable {k s : 𝓡}

omit [MovingLoop] [Ray] in
theorem Tag.lanes (t : Tag s r) : r ∈ lanes := ⟨t.ok, t.safe⟩

def branch (k : 𝓡) (x : Portal) :=
  blend (fraction k x.2) (profile (x.1, left k x.2)) (profile (x.1, right k x.2))

/-- Interpolated log momentum at a log speed. -/
def logP (x : Portal) := branch (cell x.2) x

theorem glue (x : Portal) :
    ∀ᶠ z in 𝓝 x, branch (count x.2 - 1) z = branch (count x.2) z := by
  filter_upwards [continuous_snd.continuousAt.eventually (seam x.2)] with z hz
  exact (fraction_edge (.inr hz.2) (fun r => profile (z.1, r))).trans
    (fraction_edge (.inl hz.1) (fun r => profile (z.1, r))).symm

theorem freeze (x : Portal) : logP =ᶠ[𝓝 x] branch (cell x.2) := by
  unfold logP cell
  exact eventually_floor_comp (x := x) (f := fun z : Portal => count z.2)
    (g := fun z => branch z.2 z.1)
    (((count_regular.after RegularOn.id.snd).regAt univ_mem).diff.continuousAt)
    (fun _ => glue x)

private def loops : Set (Portal × 𝓡) :=
  {z | z.1.1 ∈ strip window ∧ left z.2 z.1.2 ∈ lanes ∧ right z.2 z.1.2 ∈ lanes}

theorem logP_reg : RegularOn logP deck := by
  have sk : Regular (fun z : Portal × 𝓡 => (z.1.2, z.2)) :=
    RegularOn.id.fst.snd.prod RegularOn.id.snd
  have l := left_regular.after sk
  have r := right_regular.after sk
  have op : IsOpen loops :=
    (window_open.preimage continuous_fst.fst).inter
      ((lanes_open.preimage (continuousOn_univ.mp l.continuousOn)).inter
        (lanes_open.preimage (continuousOn_univ.mp r.continuousOn)))
  unfold logP cell
  refine RegularOn.floor_comp (f := fun z : Portal => count z.2) (s := deck)
    (g := fun z => branch z.2 z.1) (count_regular.after RegularOn.id.snd) ?_
    deck_open op ?_ (fun x _ _ => glue x)
  · have d := (fraction_regular.after sk).mono (subset_univ loops)
    have f : RegularOn (fun z : Portal × 𝓡 => z.1.1) loops := RegularOn.id.fst.fst
    unfold branch blend
    refine (((RegularOn.const _).sub d).mul ?_).add (d.mul ?_)
    · exact profile_reg.comp (f.prod (l.mono (subset_univ loops))) fun _ h => ⟨h.1, h.2.1⟩
    · exact profile_reg.comp (f.prod (r.mono (subset_univ loops))) fun _ h => ⟨h.1, h.2.2⟩
  · intro z h
    have g := gap_mk h.2.1 h.2.2
    exact ⟨h.1.1, (g.tag_left h.1.2).lanes, (g.tag_right h.1.2).lanes⟩

theorem logP_jet (hp : p.1 ∈ window) (h : Band s) :
    JetBound (MovingLoop.cap p ×ˢ capOne) logP (p, s) 1 := by
  refine JetBound.congr ?_ (freeze _)
  have g := gap s
  have l := jet_bend capOne_zero (g.jet_left h) (profile_jet hp (g.tag_left h).lanes)
  have r := jet_bend capOne_zero (g.jet_right h) (profile_jet hp (g.tag_right h).lanes)
  have d := jet_snd (cap := MovingLoop.cap p) (x := (p, s)) capOne_zero (g.jet_fraction h)
  exact ((((JetBound.const 1).sub d).mul l).add (d.mul r)).mono
    (by rw [norm_one, max_self, one_mul, max_self])

theorem logP_deep (p) (h : Deep s) : logP (p, s) = profile (p, s) :=
  fraction_edge (h.eq (gap s).whole) (fun r => profile (p, r))

theorem logP_still (hp : p.1 ∈ still) (h : Band s) : logP (p, s) = s := by
  have eq (r) : profile (p, r) = clog (cexp r) :=
    congrArg clog (Ray.P_still _ hp)
  unfold logP branch
  dsimp only
  rw [eq, eq, ((gap s).tag_left h).log, ((gap s).tag_right h).log]
  exact angle_recover s (gap_pos ..).ne'

theorem logP_period (hp : p.1 ∈ window) (h : Band s) : logP (p + (0, 1), s) = logP (p, s) :=
  congrArg₂ (blend (fraction (cell s) s))
    (congrArg clog (Ray.beam ((gap s).tag_left h).safe hp).P_period)
    (congrArg clog (Ray.beam ((gap s).tag_right h).safe hp).P_period)

/-! ### Positivity: profile slopes are good, secant slopes via geodesic ordering. -/

private theorem delta (hp : p.1 ∈ window) (g : Gap k s) (h : Band s) :
    Full (profile (p, right k s) - profile (p, left k s)) := by
  have a := (g.tag_left h).safe
  have b := (g.tag_right h).safe
  obtain ⟨l, d⟩ := (polyLogLT_iff_clog (Ray.beam a hp).P_pos (Ray.beam b hp).P_pos).mp
    (Ray.order a b (g.separated h) hp)
  have ge : 1 ≤ profile (p, right k s) - profile (p, left k s) := by
    unfold profile; dsimp only
    ctrop [d, sub_pos.mpr l, one_archLT_clog_clogN]
  exact ⟨sub_pos.mpr l, le_antisymm
    (um_sub (norm_clog_le _) (norm_clog_le _))
    (norm_one.symm.trans_le (norm_mono zero_le_one ge))⟩

theorem logP_mem (hp : p.1 ∈ window) (h : Band s) :
    logP (p, s) ∈ Icc (profile (p, left (cell s) s)) (profile (p, right (cell s) s)) :=
  blend_mem (fraction_mem ..) (sub_pos.mp (delta hp (gap s) h).pos).le

private theorem branch_deriv (hp : p.1 ∈ window) (g : Gap k s) (h : Band s) :
    ∃ v, Full v ∧ HasDerivAt (fun z => branch k (p, z)) v s := by
  have l := (g.tag_left h).lanes
  have r := (g.tag_right h).lanes
  have a := leftD_spec k s
  have b := rightD_spec k s
  have x := (profile_deriv hp l).comp s a
  have y := (profile_deriv hp r).comp s b
  rw [mul_comm] at x y
  refine ⟨_, ?_, bridge_deriv (fun z => (gap_pos k z).ne') a b x y⟩
  have d := delta hp g h
  have m : Full (secant (left k s) (right k s)
      (profile (p, left k s)) (profile (p, right k s))) :=
    ⟨div_pos d.pos (gap_pos ..),
      by rw [secant, norm_div, d.norm, g.norm_gap h, div_one]⟩
  exact blend_full (fraction_mem ..)
    (blend_full (leftD_mem ..) m (push_full hp l))
    (blend_full (rightD_mem ..) m (push_full hp r))

theorem logP_deriv (hp : p.1 ∈ window) (h : Band s) :
    ∃ v, Full v ∧ HasDerivAt (fun z => logP (p, z)) v s := by
  obtain ⟨v, f, d⟩ := branch_deriv hp (gap s) h
  exact ⟨v, f, d.congr_of_eventuallyEq
    ((continuous_const.prodMk continuous_id).continuousAt.eventually (freeze (p, s)))⟩

end

/-!
## Extending the ray momentum

We use the log fit above a modest soft speed floor. Multiplying
the resulting *gain* back by the original speed is harmless
even very near zero: the derivative is still positive and has
the same valuation as the gain.
-/

variable [Selected] {V : 𝓡}

@[expose] def vet : Set 𝓡 := {V | max ‖low‖ ‖V‖ ≤ grid.top}
abbrev stage := strip window ×ˢ vet

theorem vet_open : IsOpen vet := by
  refine isOpen_iff_mem_nhds.mpr fun V hv => ?_
  change max ‖low‖ ‖V‖ ≤ grid.top at hv
  obtain ⟨l, h⟩ := max_le_iff.mp hv
  exact ((um_box_isOpen (zero_lt_one.trans (one_lt_norm_low.trans_le l))).eventually_mem h).mono
    fun _ hz => max_le l hz

theorem stage_open : IsOpen stage := window_open.prod vet_open

private def label (V) := clog (clip V)

omit [Selected] in
private theorem exp_label (V) : cexp (label V) = clip V := cexp_clog (clip_pos _)

private theorem band (hv : V ∈ vet) : Band (label V) :=
  ⟨expOK_clog _,
    by
      rw [exp_label]
      exact one_lt_norm_low.trans_le (norm_mono low_pos.le (low_le_clip _)),
    by rw [exp_label]; exact (norm_clip_le _).trans hv⟩

variable [MovingLoop] [Ray] {p : Pair}

private theorem logP_ok (hp : p.1 ∈ window) {s} (h : Band s) : ExpOK (logP (p, s)) :=
  (expOK_clog _).mono (logP_mem hp h).2

private def expnt (x : Portal) := logP (x.1, label x.2) - label x.2

private theorem ok (hp : p.1 ∈ window) (hv : V ∈ vet) : ExpOK (expnt (p, V)) :=
  (logP_ok hp (band hv)).add (expOK_neg_clog _)

/-- Gain: factor between extended leading velocity and speed argument. -/
def G (x : Portal) := cexp (expnt x)

/-- Extended leading velocity. -/
@[expose] def P (x : Portal) := x.2 * G x

/-- Velocity derivative in speed. -/
def J : Portal → 𝓡 := dirDerivWithin univ (0, 1) P

theorem G_reg : RegularOn G stage := by
  have l : RegularOn (fun x : Portal => label x.2) stage :=
    (regular_clip.after RegularOn.id.snd).clog fun _ _ => (clip_pos _).ne'
  exact ((logP_reg.comp (RegularOn.id.fst.prod l)
    (fun _ h => ⟨h.1, band h.2⟩)).sub l).cexp fun _ h => ok h.1.1 h.2

theorem P_reg : RegularOn P stage := RegularOn.id.snd.mul G_reg

theorem J_reg : RegularOn J stage :=
  P_reg.cds_univ stage_open [(0, 1)]

theorem speed (hp : p.1 ∈ window) (hv : V ∈ vet) :
    HasDerivAt (fun z => P (p, z)) (J (p, V)) V := by
  rw [J, dirDerivWithin_univ]
  have h : (p, V) ∈ stage := ⟨⟨hp, trivial⟩, hv⟩
  exact (P_reg.regAt (stage_open.mem_nhds h)).diff.hasFDerivAt.comp_hasDerivAt V
    (f := fun z => (p, z)) ((hasDerivAt_const V p).prodMk (hasDerivAt_id' V))

abbrev scope (V : 𝓡) := {v : 𝓡 | ‖v‖ ≤ max 1 ‖V‖}

omit [Selected] [MovingLoop] [Ray] in
theorem scope_zero (V) : (0 : 𝓡) ∈ scope V :=
  norm_zero.trans_le (zero_le_one.trans (le_max_left ..))

theorem G_jet (hp : p.1 ∈ window) (hv : V ∈ vet) (h0 : 0 ≤ V) :
    JetBound (MovingLoop.cap p ×ˢ scope V) G (p, V) ‖G (p, V)‖ := by
  have l := (cjet_clip h0).clog (clip_pos V).ne' le_rfl
  have b := jet_bend (scope_zero V) l (logP_jet hp (band hv))
  exact (b.sub (jet_snd (scope_zero V) l)).cexp (ok hp hv) (max_self _).le

theorem J_jet (hp : p.1 ∈ window) (hv : V ∈ vet) (h0 : 0 ≤ V) :
    JetBound (MovingLoop.cap p ×ˢ scope V) J (p, V) ‖G (p, V)‖ := by
  have pos : 0 < max 1 ‖V‖ := zero_lt_one.trans_le (le_max_left ..)
  have j : JetBound _ P (p, V) (max 1 ‖V‖ * ‖G (p, V)‖) :=
    (jet_snd (scope_zero V) (.id (le_max_right ..) (fun _ => id))).mul
      (G_jet hp hv h0)
  refine (j.dirDerivWithin_of_width (0, 1) pos ?_).mono (by rw [div_le_iff₀' pos])
  intro t ht
  change (t • 0, t * 1) ∈ _
  rw [smul_zero, mul_one]
  exact ⟨cap_zero _, ht.le⟩

private theorem G_formula (hp : p.1 ∈ window) (hv : V ∈ vet) :
    G (p, V) = cexp (logP (p, label V)) / clip V := by
  rw [G, expnt]
  dsimp only
  rw [cexp_sub (logP_ok hp (band hv)) (band hv).ok (expOK_neg_clog _), exp_label]

/-- Bounds on the extended gain via geodesic bounds on both sides. -/
private theorem G_span (hp : p.1 ∈ window) (hv : V ∈ vet) :
    ∃ a b, grid.Safe a ∧ grid.Safe b ∧ ‖a‖ = ‖clip V‖ ∧ ‖b‖ = ‖clip V‖ ∧
      0 < G (p, V) ∧
      ‖Ray.J a p‖ ≤ ‖G (p, V)‖ ∧ ‖G (p, V)‖ ≤ ‖Ray.J b p‖ := by
  have h := band hv
  have g := gap (label V)
  have l := g.tag_left h
  have r := g.tag_right h
  have nl := l.size.trans (congrArg norm (exp_label V))
  have nr := r.size.trans (congrArg norm (exp_label V))
  rw [G_formula hp hv]
  refine ⟨_, _, l.safe, r.safe, nl, nr, ?_⟩
  have x := cexp_le_cexp (logP_ok hp h) (logP_mem hp h).1
  have y := cexp_le_cexp (expOK_clog _) (logP_mem hp h).2
  have lp := (Ray.beam l.safe hp).P_pos
  rw [profile, cexp_clog lp] at x
  rw [cexp_clog (Ray.beam r.safe hp).P_pos] at y
  have lx := norm_mono lp.le x
  have ry := norm_mono (cexp_nonneg _) y
  rw [(Ray.beam l.safe hp).norm_P, nl] at lx
  rw [(Ray.beam r.safe hp).norm_P, nr] at ry
  have n := norm_pos_iff.mpr (clip_pos V).ne'
  refine ⟨div_pos (lp.trans_le x) (clip_pos V), ?_⟩
  rw [norm_div, le_div_iff₀' n, div_le_iff₀' n]
  exact ⟨lx, ry⟩

theorem G_pos (hp : p.1 ∈ window) (hv : V ∈ vet) : 0 < G (p, V) := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := G_span hp hv
  exact h

theorem G_unit (hp : p.1 ∈ window) (hv : V ∈ vet) : ‖G (p, V)‖ ≤ 1 := by
  obtain ⟨_, _, _, r, _, _, _, _, h⟩ := G_span hp hv
  exact h.trans (Ray.beam r hp).J_le

theorem G_dilute (hp : p.1 ∈ window) (hv : V ∈ vet) (ht : p.1 ≤ join) :
    ‖MovingLoop.g p‖ * ‖G (p, V)‖ ≤ diskCost := by
  obtain ⟨_, _, _, r, _, _, _, _, h⟩ := G_span hp hv
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ((Ray.beam r hp).dilute ht)

theorem G_lower (hp : p.1 ∈ window) (hv : V ∈ vet) :
    1 ≤ grid.top * ‖G (p, V)‖ * ‖MovingLoop.g p‖ := by
  obtain ⟨_, _, l, _, _, _, _, h, _⟩ := G_span hp hv
  apply (Ray.beam l hp).lower.trans
  rw [(Ray.beam l hp).norm_P]
  exact mul_le_mul_of_nonneg_right (mul_le_mul l.norm_upper h (norm_nonneg _)
    ((norm_nonneg _).trans l.norm_upper)) (norm_nonneg _)

theorem P_size (hp : p.1 ∈ window) (hv : V ∈ vet) (h0 : 0 ≤ V) :
    ‖P (p, V)‖ ≤ max 1 (‖V‖ / ‖MovingLoop.len p.1‖) := by
  change ‖V * G (p, V)‖ ≤ _
  rw [norm_mul]
  obtain ⟨_, b, _, r, _, n, _, _, h⟩ := G_span hp hv
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  have size := le_max_right 1 ‖Ray.P b p‖
  rw [(Ray.beam r hp).size_P, (Ray.beam r hp).norm_P] at size
  rcases le_max_iff.mp size with l | l
  · rw [n] at l
    exact le_max_of_le_left ((mul_le_mul_of_nonneg_right
      (norm_mono h0 (le_clip _)) (norm_nonneg _)).trans l)
  · rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (norm_pos_iff.mpr r.pos.ne')] at l
    rw [div_eq_mul_inv]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left l (norm_nonneg _))

theorem G_period (hp : p.1 ∈ window) (hv : V ∈ vet) :
    G (p + (0, 1), V) = G (p, V) := by
  unfold G expnt
  dsimp only
  rw [logP_period hp (band hv)]

theorem G_still (hp : p.1 ∈ still) (hv : V ∈ vet) : G (p, V) = 1 := by
  unfold G expnt
  dsimp only
  rw [logP_still hp (band hv), sub_self, cexp_zero]

private def slopeClip (V : 𝓡) := (clip V)⁻¹ * (1 - cstep (startClip V))

omit [Selected] [MovingLoop] [Ray] in
private theorem slew (h0 : 0 ≤ V) : V * slopeClip V ∈ Icc 0 1 := by
  rw [slopeClip, ← mul_assoc, ← div_eq_mul_inv]
  have z := div_nonneg h0 (clip_pos V).le
  exact ⟨mul_nonneg z (sub_nonneg.mpr (cstep_le_one _)),
    (mul_le_of_le_one_right z (sub_le_self _ (cstep_nonneg _))).trans
      ((div_le_one (clip_pos V)).mpr (le_clip _))⟩

omit [Selected] [MovingLoop] [Ray] in
private theorem reorganize (v V d g : 𝓡) :
    1 * g + V * (g * (v * d - d)) = g * blend (V * d) 1 v := by
  unfold blend
  ring

theorem J_full (hp : p.1 ∈ window) (hv : V ∈ vet) (h0 : 0 ≤ V) :
    0 < J (p, V) ∧ ‖J (p, V)‖ = ‖G (p, V)‖ := by
  obtain ⟨v, f, m⟩ := logP_deriv hp (band hv)
  have l : HasDerivAt label (slopeClip V) V :=
    (hasDerivAt_clog (clip_pos V).ne').comp V (clip_deriv V)
  have z : HasDerivAt (fun w => expnt (p, w)) _ V :=
    (m.comp V l).sub l
  have g : HasDerivAt (fun w => G (p, w)) (G (p, V) * _) V :=
    (hasDerivAt_cexp (ok hp hv)).comp V z
  rw [(speed hp hv).unique ((hasDerivAt_id' V).mul g), reorganize]
  have a := blend_full (slew h0) (x := 1) ⟨zero_lt_one, norm_one⟩ f
  exact ⟨mul_pos (G_pos hp hv) a.pos, by rw [norm_mul, a.norm, mul_one]⟩

theorem J_period (hp : p.1 ∈ window) (hv : V ∈ vet) :
    J (p + (0, 1), V) = J (p, V) := by
  have hp' : (p + (0, 1)).1 ∈ window := by change p.1 + 0 ∈ _; rwa [add_zero]
  refine (speed hp' hv).unique ((speed hp hv).congr_of_eventuallyEq ?_)
  exact (vet_open.eventually_mem hv).mono fun z hz =>
    congrArg (z * ·) (G_period hp hz)

theorem J_still (hp : p.1 ∈ window) (hv : V ∈ vet) (hs : p.1 ∈ still) : J (p, V) = 1 :=
  (speed hp hv).unique ((hasDerivAt_id' V).congr_of_eventuallyEq
    ((vet_open.eventually_mem hv).mono fun z hz =>
      (congrArg (z * ·) (G_still hs hz)).trans (mul_one _)))

/-- Deep fast bands are unchanged. -/
theorem on_ray (hp : p.1 ∈ window) (hv : V ∈ vet)
    (hs : grid.Safe V) (hl : ‖low‖ < ‖V‖) (hd : Deep (clog V)) :
    P (p, V) = Ray.P V p ∧ J (p, V) = Ray.J V p := by
  suffices same : (fun z => P (p, z)) =ᶠ[𝓝 V] (fun z => Ray.P z p) from
    ⟨same.self_of_nhds, (speed hp hv).unique
      ((Ray.beam hs hp).speed.congr_of_eventuallyEq same)⟩
  filter_upwards [vet_open.eventually_mem hv, (safe_open grid).eventually_mem hs,
    eventually_clip_eq hs.pos.le hl,
    (hasDerivAt_clog hs.pos.ne').continuousAt.eventually hd.nhds]
    with z hz sz ez dz
  change z * G (p, z) = _
  rw [G_formula hp hz, label, ez, logP_deep _ dz]
  change z * (cexp (clog (Ray.P (cexp (clog z)) p)) / z) = _
  change grid.Safe z at sz
  rw [cexp_clog sz.pos, cexp_clog (Ray.beam sz hp).P_pos, mul_div_cancel₀ _ sz.pos.ne']

end HarmonicTransfer.ChargingGeometry.Feather

end

end OAI.MathematicalPhysics.NavierStokes
