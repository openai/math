module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksSeamEntry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Data for placement

PRS I.D. To place paired caps, we organize the data into a "tape",
to allow shifting to arbitrary time windows. It consists of:

* the **raw** pair of pulses, through a collar across the seam;
* a gauge for each to convert from seam coordinates to a canonical
  normalization; in that gauge we shall have a Minkowski center collar,
  allowing definition all the way to the centers;
* a **phase**, indicating the stationary pair being tracked.

We set up the internal specifications partway to placement. Two important
conveniences we arrange are:

* the placed strip depth, seam collar width and gas support bound can
  be chosen before fixing precisions and paces;
* for the early end of the inner cap, the control up to high order can
  be expressed by smoothly extending the data in a family to an
  exponential compactification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Sphere
open scoped Topology ContDiff FastInstances

@[elab_without_expected_type]
lemma link {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {k : ℕ∞ω}
    (h : ContDiffAt ℝ k f x) (h' : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (fun t => g (f t)) x :=
  h'.comp x h

lemma via {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {f g : E → F} (h : ContDiff ℝ n f) (e : ∀ x, g x = f x) : ContDiff ℝ n g :=
  (funext e).symm ▸ h

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Fwd.unique {f : E → F} {x dx : E} {y dy z dz : F}
    (h : Fwd f x dx y dy) (k : Fwd f x dx z dz) : dy = dz :=
  h.fd.symm.trans k.fd

variable [FiniteDimensional ℝ E] {n : ℕ∞ω}

lemma descend {f : E → E} {g : E → F} {x} (hn : n ≠ 0) (c : ContDiffAt ℝ n f x)
    (ker : ∀ v, Fwd f x v (f x) 0 → v = 0)
    (b : ContDiffAt ℝ n (fun t => g (f t)) x) : ContDiffAt ℝ n g (f x) := by
  let L := (fderiv ℝ f x).toLinearMap
  have df := c.differentiableAt hn
  have i : Function.Injective L :=
    (injective_iff_map_eq_zero _).mpr fun v h => ker v (.of_df df h)
  let e := (LinearEquiv.ofBijective L
    ⟨i, LinearMap.injective_iff_surjective.mp i⟩).toContinuousLinearEquiv
  have d : HasFDerivAt f (e : E →L[ℝ] E) x := df.hasFDerivAt
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [← c.localInverse_apply_image d hn] at b
  refine (link (c.to_localInverse d hn) b).congr_of_eventuallyEq ?_
  filter_upwards [(c.hasStrictFDerivAt' d hn).eventually_right_inverse] with t ht
  exact congrArg g ht.symm

lemma descend_scalar {f : E × ℝ → ℝ} {g : E × ℝ → F} {x a}
    (hn : n ≠ 0) (c : ContDiffAt ℝ n f x)
    (d : HasDerivAt (fun u => f (x.1, u)) a x.2) (ne : a ≠ 0)
    (b : ContDiffAt ℝ n (fun t : E × ℝ => g (t.1, f t)) x) :
    ContDiffAt ℝ n g (x.1, f x) := by
  refine descend hn (contDiffAt_fst.prodMk c) ?_ b
  rintro ⟨v, u⟩ h
  have e : v = 0 := (Fwd.self _ _).fst.unique h.fst
  subst v
  have h₁ := ((Fwd.const x.1).prod (Fwd.self x.2 u)).thenDo h.snd
  have h₂ := (Fwd.of_deriv d).scale u
  rw [smul_eq_mul, mul_one] at h₂
  have hu : u * a = 0 := h₂.unique h₁
  exact Prod.ext rfl ((mul_eq_zero.mp hu).resolve_right ne)

end

/-! ## The working strip -/

/-- Strip parameters in raw coordinates; Z bounds the gas momentum (squared variable). -/
structure Strip where
  depth : ℝ
  η : ℝ
  Z : ℝ

namespace Strip

variable (S : Strip)

def bulk : Set ℝ := Ioo (-S.depth) S.η

def collar : Set ℝ := Ioo (-S.η) S.η

structure Valid : Prop where
  depth : 4 < S.depth
  pos : 0 < S.η
  small : S.η < 0.1
  Z : 0 < S.Z

variable {S}

lemma Valid.zero (h : S.Valid) : 0 ∈ S.collar := ⟨neg_lt_zero.mpr h.pos, h.pos⟩

lemma Valid.sub (h : S.Valid) : S.collar ⊆ S.bulk :=
  Ioo_subset_Ioo (neg_le_neg (h.small.le.trans
    ((by norm_num : (0.1 : ℝ) ≤ 4).trans h.depth.le))) le_rfl

end Strip

/-! ## Tape -/

structure Tape where
  raw : Bool → Pulse
  dial : Bool → Dial
  phase : ℝ → ℝ

namespace Tape
open scoped RealArith

variable (W : Tape)

/-- Stationary reference tape with a specified phase. -/
def still (p : Pair) (θ : ℝ) : Tape where
  raw i := (p.shift i).pulse
  dial i := ⟨fun _ => p.offset i, fun _ => 1, fun _ => 0, fun _ => -p.m i, fun _ => 0⟩
  phase _ := θ

structure At (n : ℕ) (Z : ℝ) (p : Pulse) (x : ℝ × ℝ) : Prop where
  positive : p.Positive x
  regular : p.Regular n x
  solves : p.Solves 1 x
  support : p.Support Z x

/-- Raw radial coordinate at raw time `t`, corresponding to central radial coordinate `v`. -/
def back (i : Bool) (t v : ℝ) : ℝ := v * (W.dial i).a t + (W.dial i).b t

def paint (i : Bool) : Pulse := (W.dial i).repaint (W.raw i)

/-- Strip conditions at a raw time. -/
structure Slice (S : Strip) (n : ℕ) (t : ℝ) : Prop where
  valid : ∀ i, ∀ y ∈ S.bulk, At n S.Z (W.raw i) (t, y)
  seam : ∀ i, Seam.Match (W.raw i) (W.raw (!i)) t
  q : ∀ i, ∀ y ∈ S.collar, (W.raw i).q (t, y) ∈ Ioo 0 21
  gap : ∀ i, ∀ y ∈ S.collar, ∀ u ≤ S.η, (W.raw i).gas ((t, y), u) = 0
  a : ∀ i, 0.5 ≤ (W.dial i).a t
  foot : ∀ i, ∀ v ∈ Icc (-4.1) (-3.9),
    W.back i t v ∈ Ioo (-S.depth) (-S.η) ∧
    (W.paint i).Same Pulse.flat (t, W.back i t v) (t, v)

/-- Strip, matching and gauge properties (without any tracking). -/
structure Ready (S : Strip) (n : ℕ) : Prop where
  strip : S.Valid
  order : 4 ≤ n
  slice : ∀ t, W.Slice S n t
  good : ∀ i, (W.dial i).Good n
  cd : ContDiff ℝ n W.phase
  range : ∀ t, W.phase t ∈ Icc 0 1

variable {W} {S : Strip} {n : ℕ}

lemma Ready.mono (h : W.Ready S n) {m : ℕ} (hm : 4 ≤ m) (l : m ≤ n) :
    W.Ready S m := by
  have c := (Nat.cast_le (α := ℕ∞ω)).mpr l
  refine ⟨h.strip, hm, fun t => { h.slice t with valid := ?_ }, ?_, h.cd.of_le c, h.range⟩
  · intro i y hy
    exact { (h.slice t).valid i y hy with regular := ((h.slice t).valid i y hy).regular.mono l }
  · intro i
    let g := h.good i
    exact { g with
      cd_d := g.cd_d.of_le c, cd_a := g.cd_a.of_le c, cd_a' := g.cd_a'.of_le c,
      cd_b := g.cd_b.of_le c, cd_b' := g.cd_b'.of_le c }

lemma At.congr {Z} {p p' : Pulse} {x} (h : At n Z p x) (e : p'.Agree p x) :
    At n Z p' x :=
  ⟨h.positive.congr e.same, h.regular.congr e, h.solves.congr e, h.support.congr e.same⟩

/-! ## Conversion to centered coordinates -/

variable (W) (i : Bool)

/-- Domain of the centered solution, in central coordinates. -/
def zone (S : Strip) : Set (ℝ × ℝ) :=
  {x | ((W.dial i).old x).2 < S.η}

def central : Pulse :=
  (W.dial i).adjust (W.raw i)

def sel (x : ℝ × ℝ) : Pulse :=
  if -4 ≤ x.2 then W.central i else Pulse.flat

/-- Central solution with Minkowski extension. -/
def center : Pulse where
  q x := (W.sel i x).q x
  k x := (W.sel i x).k x
  R x := (W.sel i x).R x
  l x := (W.sel i x).l x
  P x := (W.sel i x).P x
  gas v := (W.sel i v.1).gas v

lemma central_same (x) : (W.central i).Same (W.paint i) x ((W.dial i).old x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

lemma center_same (x) :
    (W.center i).Same (if -4 ≤ x.2 then W.central i else Pulse.flat) x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

variable {W i} {x : ℝ × ℝ}

namespace Ready

variable (h : W.Ready S n)
include h

lemma npos : n ≠ 0 := by have := h.order; omega

lemma cast_pos : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr h.npos

lemma zone_open (i) : IsOpen (W.zone i S) :=
  isOpen_lt (h.good i).cd_old.continuous.snd continuous_const

lemma tag_zone (i) : (W.dial i).tag x ∈ W.zone i S ↔ x.2 < S.η := by
  simp only [zone, mem_ofPred_eq, (h.good i).old_tag]

lemma back_tag (i) : W.back i x.1 ((W.dial i).tag x).2 = x.2 := by
  simp only [Dial.tag, back, div_mul_cancel₀ _ ((h.good i).a_ne _), sub_add_cancel]

lemma tag_back (i) (t v) :
    (W.dial i).tag (t, W.back i t v) = ((W.dial i).σ t, v) := by
  simp only [Dial.tag, back, add_sub_cancel_right, mul_div_cancel_right₀ _ ((h.good i).a_ne _)]

lemma back_strict (i) (t) : StrictMono (W.back i t) := fun _ _ e =>
  add_lt_add_left (mul_lt_mul_of_pos_right e ((h.good i).a_pos t)) _

lemma below (l : x.2 ≤ -3.9) : ((W.dial i).old x).2 < -S.η :=
  lt_of_le_of_lt ((h.back_strict i _).monotone l)
    ((h.slice _).foot i _ ⟨by norm_num, le_rfl⟩).1.2

lemma floor_zone (i) (l : x.2 ≤ -3.9) : x ∈ W.zone i S :=
  (h.below l).trans ((neg_neg_of_pos h.strip.pos).trans h.strip.pos)

lemma bulk (z : x ∈ W.zone i S) (l : -4.1 ≤ x.2) : ((W.dial i).old x).2 ∈ S.bulk :=
  ⟨lt_of_lt_of_le (((h.slice _).foot i _ ⟨le_rfl, by norm_num⟩).1.1)
    ((h.back_strict i _).monotone l), z⟩

lemma collar_top (i) (c : -S.η ≤ x.2) : -3.9 < ((W.dial i).tag x).2 := by
  by_contra! l
  have := h.below (i := i) l
  rw [(h.good i).old_tag] at this
  exact this.not_ge c

lemma foot (i) (l : x.2 ∈ Icc (-4.1) (-3.9)) : (W.central i).Same Pulse.flat x x := by
  refine (W.central_same i x).trans (((h.slice ((W.dial i).old x).1).foot i _ l).2.trans ?_)
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

lemma floor (i) (l : x.2 ≤ -3.9) : (W.center i).Same Pulse.flat x x := by
  have c := W.center_same i x
  split at c
  · exact c.trans (h.foot i ⟨le_trans (by norm_num) ‹-4 ≤ x.2›, l⟩)
  · exact c

lemma above (i) (l : -4.1 ≤ x.2) : (W.center i).Same (W.central i) x x := by
  have c := W.center_same i x
  split at c
  · exact c
  · rename_i e
    exact c.trans (h.foot i ⟨l, (le_of_not_ge e).trans (by norm_num)⟩).symm

lemma floor_agree (i) (l : x.2 < -3.9) : (W.center i).Agree Pulse.flat x :=
  (continuousAt_snd.eventually (gt_mem_nhds l)).mono fun _ hl => h.floor i (le_of_lt hl)

lemma above_agree (i) (l : -4.1 < x.2) : (W.center i).Agree (W.central i) x :=
  (continuousAt_snd.eventually (lt_mem_nhds l)).mono fun _ hl => h.above i (le_of_lt hl)

lemma painted (i) (c : -4.1 ≤ ((W.dial i).tag x).2) :
    (W.center i).Same (W.paint i) ((W.dial i).tag x) x :=
  (h.above i c).trans (h.good i).same

lemma collar_paint (i) (c : -S.η ≤ x.2) :
    (W.center i).Same (W.paint i) ((W.dial i).tag x) x :=
  h.painted i (le_trans (by norm_num) (h.collar_top i c).le)

lemma valid (i) (b : x.2 ∈ S.bulk) : At n S.Z (W.raw i) x :=
  (h.slice x.1).valid i x.2 b

lemma central (i) (b : x.2 ∈ S.bulk) : At n (4 * S.Z) (W.central i) ((W.dial i).tag x) := by
  have g := h.good i
  have p := h.valid i b
  refine ⟨g.positive p.positive, g.regular p.regular, g.solves h.npos p.regular p.solves,
    (g.support p.support).mono ?_⟩
  refine (div_le_iff₀ (pow_pos (g.a_pos _) 2)).mpr ?_
  have := pow_le_pow_left₀ (by norm_num) ((h.slice x.1).a i) 2
  norm_num at this
  rarith [this * h.strip.Z]

lemma center (z : x ∈ W.zone i S) : At n (4 * S.Z) (W.center i) x := by
  by_cases l : -4.1 < x.2
  · refine At.congr ?_ (h.above_agree i l)
    rw [← (h.good i).tag_old x]
    exact h.central i (h.bulk z l.le)
  have low : x.2 < -3.9 := lt_of_le_of_lt (le_of_not_gt l) (by norm_num)
  have neg : x.2 < 0 := lt_trans low (by norm_num)
  exact At.congr ⟨Pulse.flat_positive neg, Pulse.flat_regular neg.ne _,
    Pulse.flat_solves neg.ne, Pulse.flat_support _ _⟩ (h.floor_agree i low)

end Ready

/-! ## Shifting and local comparison -/

def tr (T : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1 + T, x.2)

lemma cd_tr (T) (m : ℕ∞ω) : ContDiff ℝ m (tr T) :=
  (contDiff_fst.add contDiff_const).prodMk contDiff_snd

def slide (T : ℝ) (p : Pulse) : Pulse where
  q x := p.q (tr T x)
  k x := p.k (tr T x)
  R x := p.R (tr T x)
  l x := p.l (tr T x)
  P x := p.P (tr T x)
  gas v := p.gas (tr T v.1, v.2)

lemma slide_same (p : Pulse) (T x) : (slide T p).Same p x (tr T x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

lemma At.slide {Z} {p : Pulse} {T : ℝ} (h : At n Z p (tr T x)) :
    At n Z (slide T p) x where
  positive := h.positive.congr (slide_same ..)
  support := h.support.congr (slide_same ..)
  regular := by
    let r := h.regular
    have c := (cd_tr T n).contDiffAt (x := x)
    exact ⟨⟨r.cd_q.comp x c, r.cd_k.comp x c, r.cd_R.comp x c, fun u =>
      link ((c.comp (x, u) contDiffAt_fst).prodMk contDiffAt_snd) (r.cd_gas u), by
      obtain ⟨Z, hZ⟩ := r.support
      exact ⟨Z, c.continuousAt.eventually hZ⟩⟩, r.cd_l.comp x c, r.cd_P.comp x c⟩
  solves := by
    have d (f : ℝ × ℝ → ℝ) :
        fderiv ℝ (fun y => f (tr T y)) x = fderiv ℝ f (tr T x) := by
      simp only [show ∀ y, tr T y = y + (T, 0) from fun y => by ext <;> simp [tr], fderiv_comp_add_right]
    have g (v) :
        fderiv ℝ (Tape.slide T p).gas v = fderiv ℝ p.gas (tr T v.1, v.2) := by
      simp only [Tape.slide, show ∀ v : (ℝ × ℝ) × ℝ, (tr T v.1, v.2) = v + ((T, 0), 0) from
        fun v => by ext <;> simp [tr], fderiv_comp_add_right]
    let s := h.solves
    exact {
      transport := fun u => by rw [g]; exact s.transport u
      dy_q := by erw [Pulse.dy, d p.q]; exact s.dy_q
      dy_R := by erw [Pulse.dy, d p.R]; exact s.dy_R
      dy_k := by erw [Pulse.dy, d p.k]; exact s.dy_k
      dy_l := by erw [Pulse.dy, d p.l]; exact s.dy_l
      dy_P := by erw [Pulse.dy, d p.P]; exact s.dy_P
      K_R := by erw [Pulse.K, d p.R]; exact s.K_R
      K_l := by erw [Pulse.K, d p.l]; exact s.K_l
      K_P := by erw [Pulse.K, d p.P]; exact s.K_P
    }

variable (W)

def window (T : ℝ) : Tape where
  raw i := slide T (W.raw i)
  dial i :=
    { d := fun t => (W.dial i).d (t + T)
      a := fun t => (W.dial i).a (t + T)
      a' := fun t => (W.dial i).a' (t + T)
      b := fun t => (W.dial i).b (t + T)
      b' := fun t => (W.dial i).b' (t + T) }
  phase t := W.phase (t + T)

lemma window_window (r t) : (W.window r).window t = W.window (t + r) := by
  simp only [window, slide, tr, add_assoc]

lemma window_zero : W.window 0 = W := by
  simp only [window, slide, tr, add_zero]

lemma still_window (p : Pair) (θ T) : (still p θ).window T = still p θ := rfl

variable {W} {t T : ℝ}

lemma Slice.window (h : W.Slice S n (t + T)) : (W.window T).Slice S n t where
  valid i y hy := (h.valid i y hy).slide
  seam i := by
    let m := h.seam i
    refine ⟨m.q, m.R, ?_, m.l, m.f⟩
    erw [deriv_comp_add_const (fun s => (W.raw i).q (s, 0)) T]
    exact m.k
  q := h.q
  gap := h.gap
  a := h.a
  foot i v hv := by
    obtain ⟨l, s⟩ := h.foot i v hv
    exact ⟨l, s.q_eq, s.k_eq, s.R_eq, s.l_eq, s.P_eq, s.gas_eq⟩

lemma Ready.window (h : W.Ready S n) (T) : (W.window T).Ready S n := by
  have c : ContDiff ℝ n (fun t => t + T) := contDiff_id.add contDiff_const
  refine ⟨h.strip, h.order, fun _ => (h.slice _).window,
    ?_, h.cd.comp c, fun _ => h.range _⟩
  intro i
  let g := h.good i
  obtain ⟨L, U, p, b⟩ := g.bounded
  exact ⟨fun _ => g.d_pos _, fun _ => g.a_pos _, ⟨L, U, p, fun _ => b _⟩,
    g.cd_d.comp c, g.cd_a.comp c, g.cd_b.comp c, g.cd_a'.comp c, g.cd_b'.comp c,
    fun _ => (g.dd _).comp_add_const _ _, fun _ => (g.da _).comp_add_const _ _,
    fun _ => (g.db _).comp_add_const _ _⟩

variable (W)

lemma window_σ (i T t) :
    ((W.window T).dial i).σ t + T = (W.dial i).σ (t + T) := by
  simp only [Dial.σ, window]
  rarith

lemma window_tag (i T x) :
    tr T (((W.window T).dial i).tag x) = (W.dial i).tag (tr T x) :=
  Prod.ext (W.window_σ i T _) rfl

variable {W}

namespace Ready

variable (h : W.Ready S n)
include h

lemma window_old (i T x) :
    tr T (((W.window T).dial i).old x) = (W.dial i).old (tr T x) := by
  rw [← (h.good i).old_tag (tr T _), ← window_tag, ((h.window T).good i).tag_old]

lemma window_zone (i T x) :
    x ∈ (W.window T).zone i S ↔ tr T x ∈ W.zone i S := by
  simp only [zone, mem_ofPred_eq]
  rw [← h.window_old]
  rfl

lemma window_center (i T x) :
    ((W.window T).center i).Same (W.center i) x (tr T x) := by
  refine ((W.window T).center_same i x).trans
    (Pulse.Same.trans ?_ (W.center_same i (tr T x)).symm)
  rw [show (tr T x).2 = x.2 from rfl]
  split
  · refine ((W.window T).central_same i x).trans (Pulse.Same.trans ?_ (W.central_same ..).symm)
    rw [← h.window_old]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

end Ready

/-! ## Plateaux

We shall arrange exact agreements with the last stationary pair in
the positive tail. As a useful byproduct, this gives a ready-made ready
stationary tape at that pair. (In particular this will give that result
for the *initial* stationary pair of the reversed trip.)
-/

variable (W)

/-- Plateau property at a raw time, for data other than phase. -/
structure Holds (S : Strip) (p : Pair) (t : ℝ) : Prop where
  raw : ∀ i, ∀ y ∈ S.bulk, (W.raw i).Same (p.shift i).pulse (t, y) (t, y)
  d : ∀ i, (W.dial i).d t = p.offset i
  a : ∀ i, (W.dial i).a t = 1
  a' : ∀ i, (W.dial i).a' t = 0
  b : ∀ i, (W.dial i).b t = -p.m i
  b' : ∀ i, (W.dial i).b' t = 0

def Late (S : Strip) (p : Pair) : Prop :=
  ∀ᶠ t in atTop, W.Holds S p t ∧ W.phase t = 1

variable {W} {p : Pair}

lemma bulk_top (hp : p.Valid) (i) :
    0.1 + p.m i < p.Y - p.c (!i) := by
  cases i <;> simp only [Pair.Y, Bool.not_false, Bool.not_true] <;>
    linarith only [hp.m_lower false, hp.m_lower true]

lemma offset_pos (hp : p.Valid) (i) : 0 < p.offset i :=
  (hp.frozen i _ (lt_trans (by linarith only) (bulk_top hp i))).R_pos

lemma still_holds (S : Strip) (p : Pair) (θ t) : (still p θ).Holds S p t :=
  ⟨fun _ _ _ => .refl .., fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace Holds

variable (k : W.Holds S p t)
include k

lemma σ (i) : (W.dial i).σ t = t - Real.log (p.offset i) := by
  rw [Dial.σ, k.d]

lemma tag (i y) :
    (W.dial i).tag (t, y) = (t - Real.log (p.offset i), y + p.m i) := by
  simp [Dial.tag, k.σ, k.b, k.a]

lemma back (i v) : W.back i t v = v - p.m i := by
  simp [Tape.back, k.a, k.b, sub_eq_add_neg]

lemma paint (hp : p.Valid) (i s) {y} (b : y ∈ S.bulk) :
    (W.paint i).Same (p.rad i).pulse (t, y) (s, y + p.m i) := by
  have r := k.raw i y b
  constructor <;> simp only [Tape.paint, Dial.repaint, k.a, k.d, k.b', k.a', div_one, add_zero,
    mul_zero, sub_zero, one_pow, one_mul]
  · exact r.q_eq
  · exact r.k_eq
  · rw [r.R_eq]
    exact mul_div_cancel₀ _ (offset_pos hp i).ne'
  · exact r.l_eq
  · exact r.P_eq
  · intro u
    rw [r.gas_eq]
    simp only [Radial.pulse, Pair.shift]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (offset_pos hp i).ne']

lemma old (h : W.Ready S n) (i v) :
    (W.dial i).old (t - Real.log (p.offset i), v) = (t, v - p.m i) := by
  convert (h.good i).old_tag (t, v - p.m i) using 2
  rw [k.tag, sub_add_cancel]

lemma old' (h : W.Ready S n) (i v) {s} (e : s + Real.log (p.offset i) = t) :
    (W.dial i).old (s, v) = (t, v - p.m i) := by
  rw [show s = t - Real.log (p.offset i) from eq_sub_of_add_eq e, k.old h]

end Holds

lemma Holds.center (h : W.Ready S n) (hp : p.Valid)
    (k : W.Holds S p ((W.dial i).old x).1)
    (z : x ∈ W.zone i S) : (W.center i).Same (p.rad i).pulse x x := by
  by_cases c : -4.1 ≤ x.2
  · refine (h.above i c).trans ((W.central_same i x).trans ?_)
    have e : ((W.dial i).old x).2 + p.m i = x.2 :=
      (congrArg Prod.snd ((k.tag i _).symm.trans ((h.good i).tag_old x)))
    have r := k.paint hp i x.1 (h.bulk z c)
    rw [e] at r
    exact r
  · have l := le_of_not_ge c
    exact (h.floor i (l.trans (by norm_num))).trans
      ((hp.core i _ (l.trans (by norm_num))).pulse_same (lt_of_le_of_lt l (by norm_num)).ne).symm

lemma Holds.window (k : W.Holds S p (t + T)) : (W.window T).Holds S p t where
  d := k.d
  a := k.a
  a' := k.a'
  b := k.b
  b' := k.b'
  raw i y hy := by
    have r := k.raw i y hy
    exact ⟨r.q_eq, r.k_eq, r.R_eq, r.l_eq, r.P_eq, r.gas_eq⟩

private lemma match_congr {p p' r r' : Pulse} (h : Seam.Match p p' t)
    (e : r.Agree p (t, 0)) (e' : r'.Same p' (t, 0) (t, 0)) :
    Seam.Match r r' t where
  q := by rw [e'.q_eq, e.same.q_eq, h.q]
  R := by rw [e'.R_eq, e.same.R_eq, h.R]
  l := by rw [e'.l_eq, e.same.P_eq, e.same.q_eq, h.l]
  f z hz := by rw [e'.f_eq, e.same.f_eq, e.same.q_eq, h.f z hz]
  k := by
    have g : (fun s => r.q (s, 0)) =ᶠ[𝓝 t] (fun s => p.q (s, 0)) :=
      (continuousAt_id.prodMk continuousAt_const).eventually e.q_eq
    rw [e'.k_eq, e.same.k_eq, g.deriv_eq, e.same.q_eq, h.k]

lemma still_good (hp : p.Valid) (n : ℕ) (θ i) : ((still p θ).dial i).Good n :=
  ⟨fun _ => offset_pos hp i, fun _ => zero_lt_one, ⟨_, _, offset_pos hp i, fun _ => ⟨le_rfl, le_rfl⟩⟩,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const, fun t => by
      simp only [still, sub_self, zero_mul]; exact hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩

private lemma still_slice (h : W.Ready S n) (hp : p.Valid) (θ)
    (e : ∀ᶠ s in 𝓝 t, W.Holds S p s) : (still p θ).Slice S n t := by
  have a (i) {y} (hy : y ∈ S.bulk) :
      ((still p θ).raw i).Agree (W.raw i) (t, y) := by
    filter_upwards [continuousAt_fst.eventually e,
      continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hy)] with x hx hy
    exact (hx.raw i _ hy).symm
  let s := h.slice t
  have z := h.strip.sub h.strip.zero
  refine ⟨fun i y hy => (s.valid i y hy).congr (a i hy),
    fun i => match_congr (s.seam i) (a i z) (a _ z).same, ?_, ?_, fun _ => ?_, ?_⟩
  · intro i y hy
    rw [(a i (h.strip.sub hy)).same.q_eq]
    exact s.q i y hy
  · intro i y hy u hu
    rw [(a i (h.strip.sub hy)).same.gas_eq]
    exact s.gap i y hy u hu
  · exact (by norm_num : (0.5 : ℝ) ≤ 1)
  · intro i v hv
    let k := still_holds S p θ t
    rw [k.back]
    obtain ⟨l, r⟩ := s.foot i v hv
    rw [e.self_of_nhds.back] at l r
    have b : v - p.m i ∈ S.bulk :=
      ⟨l.1, lt_trans (l.2.trans (neg_neg_of_pos h.strip.pos)) h.strip.pos⟩
    exact ⟨l, (k.paint hp i t b).trans ((e.self_of_nhds.paint hp i t b).symm.trans r)⟩

lemma Late.still_ready (k : W.Late S p) (h : W.Ready S n) (hp : p.Valid) {θ}
    (b : θ ∈ Icc (0 : ℝ) 1) : (still p θ).Ready S n := by
  obtain ⟨T, e⟩ := eventually_atTop.1 k
  have s : (still p θ).Slice S n (T + 1) :=
    still_slice h hp θ ((lt_mem_nhds (lt_add_one T)).mono fun _ l => (e _ (le_of_lt l)).1)
  refine ⟨h.strip, h.order, ?_, still_good hp n θ, contDiff_const, fun _ => b⟩
  intro t
  rw [show T + 1 = t + (T + 1 - t) from by rarith] at s
  exact s.window

/-! ## Families of tapes

We use a scalar parameter for the family and record joint regularity.
-/

/-- Family of ready tapes with joint regularity of the indicated fields. -/
structure Joint (F : ℝ → Tape) (S : Strip) (n : ℕ) : Prop where
  ready : ∀ z, (F z).Ready S n
  phase : ContDiff ℝ n (fun x : ℝ × ℝ => (F x.1).phase x.2)
  d : ∀ i, ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).d x.2)
  a : ∀ i, ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).a x.2)
  a' : ∀ i, ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).a' x.2)
  b : ∀ i, ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).b x.2)
  b' : ∀ i, ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).b' x.2)
  q : ∀ i z x, x.2 ∈ S.bulk →
    ContDiffAt ℝ n (fun v => ((F v.1).raw i).q v.2) (z, x)
  R : ∀ i z x, x.2 ∈ S.bulk →
    ContDiffAt ℝ n (fun v => ((F v.1).raw i).R v.2) (z, x)
  gas : ∀ i z x, x.2 ∈ S.bulk → ∀ u,
    ContDiffAt ℝ n (fun v => ((F v.1).raw i).gas v.2) (z, (x, u))

namespace Joint

variable {F : ℝ → Tape} (h : Joint F S n)
include h

lemma σ (i) : ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).σ x.2) :=
  contDiff_snd.sub ((h.d i).log fun _ => ((h.ready _).good i).d_ne _)

lemma time (i) : ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).time x.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨z, s⟩
  let g := (h.ready z).good i
  obtain ⟨t, rfl⟩ := g.onto s
  apply descend_scalar (x := (z, t)) (h.ready z).cast_pos
    (h.σ i).contDiffAt (g.dσ t) (g.a_ne t)
  exact contDiffAt_snd.congr_of_eventuallyEq
    (.of_forall fun u => ((h.ready u.1).good i).time_σ u.2)

lemma tag (i) : ContDiff ℝ n (fun x : ℝ × (ℝ × ℝ) => ((F x.1).dial i).tag x.2) := by
  have c : ContDiff ℝ n (fun x : ℝ × (ℝ × ℝ) => (x.1, x.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  exact ((h.σ i).comp c).prodMk
    ((contDiff_snd.snd.sub ((h.b i).comp c)).div ((h.a i).comp c)
      (fun _ => ((h.ready _).good i).a_ne _))

lemma old (i) : ContDiff ℝ n (fun x : ℝ × (ℝ × ℝ) => ((F x.1).dial i).old x.2) := by
  have c : ContDiff ℝ n (fun x : ℝ × (ℝ × ℝ) => ((F x.1).dial i).time x.2.1) :=
    (h.time i).comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact c.prodMk ((contDiff_snd.snd.mul ((h.a i).comp (contDiff_fst.prodMk c))).add
    ((h.b i).comp (contDiff_fst.prodMk c)))

lemma zone_open (i) : IsOpen {x : ℝ × (ℝ × ℝ) | x.2 ∈ (F x.1).zone i S} :=
  isOpen_lt (h.old i).continuous.snd continuous_const

lemma center {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {z u : E → ℝ} {x : E → ℝ × ℝ}
    (cz : ContDiffAt ℝ n z v) (cx : ContDiffAt ℝ n x v) (cu : ContDiffAt ℝ n u v)
    (hx : x v ∈ (F (z v)).zone i S) :
    ContDiffAt ℝ n (fun t => ((F (z t)).center i).q (x t)) v ∧
    ContDiffAt ℝ n (fun t => ((F (z t)).center i).R (x t)) v ∧
    ContDiffAt ℝ n (fun t => ((F (z t)).center i).gas (x t, u t)) v := by
  by_cases low : (x v).2 < -3.9
  · have e : ∀ᶠ t in 𝓝 v, ((F (z t)).center i).Same Pulse.flat (x t) (x t) := by
      filter_upwards [cx.snd.continuousAt.eventually (gt_mem_nhds low)] with t ht
      exact (h.ready _).floor i (le_of_lt ht)
    have neg : (x v).2 < 0 := low.trans (by norm_num)
    have r := Pulse.flat_regular neg.ne n
    exact ⟨(link cx r.cd_q).congr_of_eventuallyEq (e.mono fun _ ht => ht.q_eq),
      (link cx r.cd_R).congr_of_eventuallyEq (e.mono fun _ ht => ht.R_eq),
      (link (cx.prodMk cu) (r.cd_gas _)).congr_of_eventuallyEq (e.mono fun _ ht => ht.gas_eq _)⟩
  have l : -4.1 < (x v).2 := lt_of_lt_of_le (by norm_num) (le_of_not_gt low)
  let y t := ((F (z t)).dial i).old (x t)
  have e : ∀ᶠ t in 𝓝 v, ((F (z t)).center i).Same ((F (z t)).paint i) (x t) (y t) := by
    filter_upwards [cx.snd.continuousAt.eventually (lt_mem_nhds l)] with t ht
    exact ((h.ready _).above i (le_of_lt ht)).trans ((F _).central_same i _)
  have b := (h.ready _).bulk hx l.le
  let g := (h.ready (z v)).good i
  have cy : ContDiffAt ℝ n y v := link (cz.prodMk cx) (h.old i).contDiffAt
  have cs := cz.prodMk cy.fst
  have ct := cz.prodMk cy
  have cd := link cs (h.d i).contDiffAt
  have ca := link cs (h.a i).contDiffAt
  refine ⟨?_, ?_, ?_⟩
  · have term := (link ct (h.tag i).contDiffAt).snd.mul (link cs (h.a' i).contDiffAt)
    have num := ((link ct (h.q i _ _ b)).sub (link cs (h.b' i).contDiffAt)).sub term
    exact ((num.div ca (g.a_ne _)).div ca (g.a_ne _)).congr_of_eventuallyEq
      (e.mono fun _ ht => ht.q_eq)
  · exact (cd.mul (link ct (h.R i _ _ b))).congr_of_eventuallyEq (e.mono fun _ ht => ht.R_eq)
  · have gas := link (cz.prodMk (cy.prodMk ((ca.pow 2).mul cu))) (h.gas i _ _ b _)
    exact (((ca.pow 2).mul gas).div cd (g.d_ne _)).congr_of_eventuallyEq
      (e.mono fun _ ht => ht.gas_eq _)

end Joint

lemma Ready.joint_const (h : W.Ready S n) : Joint (fun _ => W) S n where
  ready _ := h
  phase := h.cd.comp contDiff_snd
  d i := (h.good i).cd_d.comp contDiff_snd
  a i := (h.good i).cd_a.comp contDiff_snd
  a' i := (h.good i).cd_a'.comp contDiff_snd
  b i := (h.good i).cd_b.comp contDiff_snd
  b' i := (h.good i).cd_b'.comp contDiff_snd
  q i z x hx := (h.valid i hx).regular.cd_q.comp (z, x) contDiffAt_snd
  R i z x hx := (h.valid i hx).regular.cd_R.comp (z, x) contDiffAt_snd
  gas i z x hx u := ((h.valid i hx).regular.cd_gas u).comp (z, (x, u)) contDiffAt_snd

/-! ## High-order tracking via exponential compactification -/

/-- The extended family: run the tape from time α log z when z is positive;
use the stationary one when z is nonpositive. -/
def curl (W : Tape) (p : Pair) (α z : ℝ) : Tape :=
  if 0 < z then W.window (α * Real.log z) else still p 0

variable {α : ℝ}

lemma curl_window (W : Tape) (p : Pair) (ha : α ≠ 0) (z T) :
    W.curl p α (z * Real.exp (T / α)) = (W.curl p α z).window T := by
  simp only [curl, mul_pos_iff_of_pos_right (Real.exp_pos _)]
  split
  · rename_i zp
    rw [Real.log_mul zp.ne' (Real.exp_ne_zero _), Real.log_exp, mul_add, mul_div_cancel₀ _ ha,
      add_comm, window_window]
  · rfl

lemma curl_one (W : Tape) (p : Pair) (α) : W.curl p α 1 = W := by
  simp [curl, window_zero]

lemma curl_zero (W : Tape) (p : Pair) (α) : W.curl p α 0 = still p 0 := by
  simp [curl]

open Loom

/-- Trace identities in stationary reference vacuum. -/
structure Trace (p : Pair) (i : Bool) (r : Pulse) (t y : ℝ) : Prop where
  c : c r y t = p.offset i
  e : e r (t, y) = 1
  b : b r (t, y) = -p.m i
  j : j r (t, y) = 0
  A : r.A (t, y) = 1

lemma trace (hp : p.Valid) {r : Pulse} {y} (l : y + p.m i ≤ -3.5)
    (s : r.Same (p.shift i).pulse (t, y) (t, y)) : Trace p i r t y := by
  have ne : y + p.m i ≠ 0 := (lt_of_le_of_lt l (by norm_num)).ne
  have h : (p.rad i).pulse.Same Pulse.flat (t, y + p.m i) (t, y + p.m i) :=
    (hp.core i _ l).pulse_same ne
  have R : r.R (t, y) = -(y + p.m i) / p.offset i :=
    s.R_eq.trans (congrArg (· / p.offset i) h.R_eq)
  have q : r.q (t, y) = -((y + p.m i) ^ 2 + 2 * (y + p.m i)) / 2 := s.q_eq.trans h.q_eq
  have k : r.k (t, y) = y + p.m i + 1 := s.k_eq.trans h.k_eq
  have l : r.l (t, y) = -1 / (y + p.m i) := s.l_eq.trans h.l_eq
  have P : r.P (t, y) = -(y + p.m i) / 2 := s.P_eq.trans h.P_eq
  constructor
  · rw [c, β, l, R, ← mul_div_assoc, neg_div, neg_mul_neg, div_mul_cancel₀ _ ne,
      one_div, inv_inv]
  · rw [e, k, P]; rarith
  · rw [b, P]; rarith
  · rw [j, q, P, k]; rarith
  · rw [Pulse.A, l, P]
    field_simp

structure Wound (W : Tape) (y : ℝ) : Prop where
  a : ∀ i t, (W.dial i).a t = c (W.raw i) y t / (W.dial i).d t
  a' : ∀ i t, (W.dial i).a' t =
    ((W.dial i).a t - e (W.raw i) (t, y)) * (W.dial i).a t
  b : ∀ i t, (W.dial i).b t = b (W.raw i) (t, y)
  b' : ∀ i t, (W.dial i).b' t = j (W.raw i) (t, y)

lemma Wound.window {y} (h : W.Wound y) (T) : (W.window T).Wound y :=
  ⟨fun _ _ => h.a _ _, fun _ _ => h.a' _ _, fun _ _ => h.b _ _, fun _ _ => h.b' _ _⟩

lemma still_wound (hp : p.Valid) {y} (l : ∀ i, y + p.m i ≤ -3.5) :
    (still p 0).Wound y := by
  have r (i t) : Trace p i ((still p 0).raw i) t y :=
    trace hp (l i) (.refl ..)
  exact ⟨fun i t => by rw [(r i t).c]; exact (div_self (offset_pos hp i).ne').symm,
    fun i t => by rw [(r i t).e]; simp [still], fun i t => (r i t).b.symm,
    fun i t => (r i t).j.symm⟩

/-- High-order hypothesis for early tracking (one order to spare). -/
structure Head (W : Tape) (p : Pair) (S : Strip) (n : ℕ) (σ y : ℝ) : Prop where
  order : 4 ≤ n
  valid : p.Valid
  rate : 0 < σ
  bulk : y ∈ S.bulk
  deep : ∀ i, y + p.m i ≤ -3.5
  ready : W.Ready S (n + 1)
  still : (still p 0).Ready S (n + 1)
  echo : ∀ i, Echo (c (W.raw i) y) (W.dial i).d
  wound : W.Wound y
  phase : ∀ᶠ t in atBot, W.phase t = 0
  high : ∀ᶠ t in atBot, ∀ i, ∀ v ∈ S.bulk,
    Seam.High (n + 1) (W.raw i) ((p.shift i).pulse) t v (Real.exp (σ * t))

namespace Head

structure Large (n : ℕ) (σ α : ℝ) : Prop where
  pos : 0 < α
  big : n + (1 : ℝ) ≤ α
  rate : n + (3 : ℝ) ≤ σ * α

variable {σ y : ℝ}

-- Generic pullback of a scalar with high-order estimates for the difference.

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma scalar (l : Large n σ α) (hs : 0 < σ)
    (move : ℝ → E → E) (t : E → ℝ) (f g : E → ℝ) (u : E)
    (em : ∀ x a, move (α * a) x = x + a • u)
    (et : ∀ x T, t (move T x) = t x + T) (ct : Continuous t)
    (stat : ∀ x T, g (move T x) = g x)
    (D : Set E) (ho : IsOpen D) (inv : ∀ x ∈ D, ∀ T, move T x ∈ D)
    (cf : ∀ x ∈ D, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f x)
    (cg : ∀ x ∈ D, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) g x)
    (hi : ∀ᶠ s in atBot, ∀ x ∈ D, t x = s → Seam.NearJet (n + 1) f g x (Real.exp (σ * s)))
    (z) {x} (hx : x ∈ D) :
    ContDiffAt ℝ n (fun v : ℝ × E =>
      if 0 < v.1 then f (move (α * Real.log v.1) v.2) else g v.2) (z, x) := by
  have k : (n : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (by omega)
  rcases lt_trichotomy z 0 with h|rfl|h
  · refine (((cg x hx).of_le k).comp (z, x) contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with v hv
    exact ite_eq_right (not_lt.mpr (le_of_lt hv))
  · simp only [em]
    refine Face.extend (fun v a => by rw [← em, stat]) ((cg x hx).of_le k) ?_
    obtain ⟨T, hT⟩ := eventually_atBot.mp hi
    obtain ⟨B, hB⟩ := exists_gt (t x)
    have ev (A : ℝ) : ∀ᶠ v : ℝ × E in 𝓝 (0, x), 0 < v.1 → Real.log v.1 ≤ A := by
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (Real.exp_pos A))] with v h p
      exact (Real.log_le_iff_le_exp p).mpr (le_of_lt h)
    filter_upwards [ev 0, ev ((T - B) / α), ev (-(σ * B)), continuousAt_snd.eventually (ho.mem_nhds hx),
      (ct.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hB)]
        with v h0 hT' hσ hv hb p
    rw [← em]
    have b : t v.2 < B := hb
    have d := inv _ hv (α * Real.log v.1)
    refine ⟨cf _ d, cg _ d, fun i hi => ?_⟩
    have le : t v.2 + α * Real.log v.1 ≤ T := by
      rarith [b, (le_div_iff₀ l.pos).mp (hT' p)]
    refine (hT _ le _ d (et ..) i (by omega)).trans ?_
    rw [← Real.exp_log p, Real.log_exp, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    rarith [hs * b, hσ p, l.rate * h0 p]
  · have m : ContDiffAt ℝ n (fun v : ℝ × E => move (α * Real.log v.1) v.2) (z, x) := by
      simp only [em]
      exact contDiffAt_snd.add ((contDiffAt_fst.log h.ne').smul contDiffAt_const)
    refine (link m ((cf _ (inv x hx _)).of_le k)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with v hv
    exact ite_eq_left hv

end

variable (h : W.Head p S n σ y) (l : Large n σ α)
include h l

private lemma field_cd (field : Pulse → ℝ × ℝ → ℝ)
    (trf : ∀ r T x, field (slide T r) x = field r (tr T x))
    (cf : ∀ {r : Pulse} {x}, r.Regular (n + 1) x →
      ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) (field r) x)
    (hi : ∀ {r r' t v d}, Seam.High (n + 1) r r' t v d →
      Seam.NearJet (n + 1) (field r) (field r') (t, v) d)
    (i z) (x : ℝ × ℝ) (hx : x.2 ∈ S.bulk) :
    ContDiffAt ℝ n (fun v => field ((W.curl p α v.1).raw i) v.2) (z, x) := by
  have e (v : ℝ × (ℝ × ℝ)) : field ((W.curl p α v.1).raw i) v.2 =
      if 0 < v.1 then field (W.raw i) (tr (α * Real.log v.1) v.2)
      else field ((Tape.still p 0).raw i) v.2 := by
    rw [curl]
    split
    · exact trf ..
    · rfl
  simp only [e]
  refine scalar l h.rate tr Prod.fst _ _ (α, 0) ?_ (fun _ _ => rfl)
    continuous_fst (fun x T => (trf _ T x).symm)
    {x | x.2 ∈ S.bulk} (isOpen_Ioo.preimage continuous_snd) (fun _ b _ => b)
    (fun _ b => cf (h.ready.valid i b).regular)
    (fun _ b => cf (h.still.valid i b).regular) ?_ z hx
  · intros; ext <;> simp [tr, mul_comm]
  · filter_upwards [h.high] with t ht v b e
    subst t
    exact hi (ht i v.2 b)

private lemma gas_cd (i z) (x : ℝ × ℝ) (hx : x.2 ∈ S.bulk) (u) :
    ContDiffAt ℝ n (fun v => ((W.curl p α v.1).raw i).gas v.2) (z, (x, u)) := by
  have e (v : ℝ × (ℝ × ℝ) × ℝ) : ((W.curl p α v.1).raw i).gas v.2 =
      if 0 < v.1 then (W.raw i).gas (tr (α * Real.log v.1) v.2.1, v.2.2)
      else ((Tape.still p 0).raw i).gas v.2 := by
    rw [curl]
    split <;> rfl
  simp only [e]
  refine scalar l h.rate (fun T v => (tr T v.1, v.2)) (fun v => v.1.1)
    _ _ ((α, 0), 0) ?_ (fun _ _ => rfl)
    continuous_fst.fst (fun _ _ => rfl)
    {v | v.1.2 ∈ S.bulk} (isOpen_Ioo.preimage
      (show Continuous (fun v : (ℝ × ℝ) × ℝ => v.1.2) from continuous_fst.snd)) (fun _ b _ => b)
    (fun v b => (h.ready.valid i b).regular.cd_gas v.2)
    (fun v b => (h.still.valid i b).regular.cd_gas v.2) ?_ z hx
  · intros; ext <;> simp [tr, mul_comm]
  · filter_upwards [h.high] with t ht v b e
    subst t
    exact (ht i v.1.2 b).gas v.2

private lemma d_cd (i)
    (cc : ContDiff ℝ n (fun x : ℝ × ℝ => c ((W.curl p α x.1).raw i) y x.2)) :
    ContDiff ℝ n (fun x : ℝ × ℝ => ((W.curl p α x.1).dial i).d x.2) := by
  have m : ContDiff ℝ n (Echo.face α (p.offset i) (c (W.raw i) y)) := by
    have e (z : ℝ) : Echo.face α (p.offset i) (c (W.raw i) y) z =
        c ((W.curl p α z).raw i) y 0 := by
      rw [Echo.face, curl]
      split
      · exact (congrArg (c (W.raw i) y) (zero_add (α * Real.log z))).symm
      · exact (trace h.valid (h.deep i) (.refl _ (0, y))).c.symm
    exact via (cc.comp (contDiff_id.prodMk contDiff_const)) e
  have d : ContDiff ℝ n (fun z => ((W.curl p α z).dial i).d 0) := by
    refine via ((h.echo i).cd_face l.big m) fun z => ?_
    rw [Echo.face, curl]
    split
    · exact congrArg (W.dial i).d (zero_add (α * Real.log z))
    · rfl
  refine via (d.comp (contDiff_fst.mul (contDiff_snd.div_const α).exp)) fun x => ?_
  rw [Function.comp_apply, curl_window _ _ l.pos.ne']
  exact (congrArg ((W.curl p α x.1).dial i).d (zero_add x.2)).symm

private lemma phase_cd : ContDiff ℝ n (fun x : ℝ × ℝ => (W.curl p α x.1).phase x.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases z : 0 < x.1
  · have k : (n : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (by omega)
    have m : ContDiffAt ℝ n (fun v : ℝ × ℝ => v.2 + α * Real.log v.1) x :=
      contDiffAt_snd.add (contDiffAt_const.mul (contDiffAt_fst.log z.ne'))
    refine (link m (h.ready.cd.of_le k).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds z)] with v hv
    rw [curl, ite_eq_left hv]
    rfl
  obtain ⟨T, ht⟩ := eventually_atBot.mp h.phase
  have e : x.1 < Real.exp ((T - x.2) / α) := lt_of_le_of_lt (not_lt.mp z) (Real.exp_pos _)
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  have c : ContinuousAt (fun v : ℝ × ℝ => Real.exp ((T - v.2) / α)) x :=
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.sub continuousAt_snd).div_const _)
  filter_upwards [continuousAt_fst.eventually_lt c e] with v hv
  rw [curl]
  split
  · rename_i p
    apply ht
    rarith [(le_div_iff₀ l.pos).mp ((Real.log_le_iff_le_exp p).mpr hv.le)]
  · rfl

private lemma joint : Joint (W.curl p α) S n := by
  let F := W.curl p α
  have r (z) : (F z).Ready S n := by
    have u : (F z).Ready S (n + 1) := by
      unfold F curl
      split
      · exact h.ready.window _
      · exact h.still
    exact u.mono h.order (Nat.le_succ _)
  have w (z) : (F z).Wound y := by
    unfold F curl
    split
    · exact h.wound.window _
    · exact still_wound h.valid h.deep
  have cq := h.field_cd l Pulse.q (fun _ _ _ => rfl) (fun r => r.cd_q) (fun s => s.q)
  have cR := h.field_cd l Pulse.R (fun _ _ _ => rfl) (fun r => r.cd_R) (fun s => s.R)
  have ck := h.field_cd l Pulse.k (fun _ _ _ => rfl) (fun r => r.cd_k) (fun s => s.k)
  have cl := h.field_cd l Pulse.l (fun _ _ _ => rfl) (fun r => r.cd_l) (fun s => s.l)
  have cP := h.field_cd l Pulse.P (fun _ _ _ => rfl) (fun r => r.cd_P) (fun s => s.P)
  have pull (field : Pulse → ℝ × ℝ → ℝ)
      (cf : ∀ i z x, x.2 ∈ S.bulk →
        ContDiffAt ℝ n (fun v => field ((F v.1).raw i) v.2) (z, x)) (i) :
      ContDiff ℝ n (fun x : ℝ × ℝ => field ((F x.1).raw i) (x.2, y)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have cy : ContDiffAt ℝ n (fun v : ℝ × ℝ => (v.1, (v.2, y))) x :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
    exact link cy (cf i _ _ h.bulk)
  have cc (i) : ContDiff ℝ n (fun x : ℝ × ℝ => c ((F x.1).raw i) y x.2) := by
    refine ((pull _ cl i).mul (pull _ cR i)).inv (fun x => ?_)
    have p := ((r x.1).valid i (x := (x.2, y)) h.bulk).positive
    exact (mul_pos p.l_pos p.R_pos).ne'
  have d i := h.d_cd l i (cc i)
  have a (i) : ContDiff ℝ n (fun x : ℝ × ℝ => ((F x.1).dial i).a x.2) :=
    via ((cc i).div (d i) (fun x => ((r x.1).good i).d_ne _)) fun x => (w x.1).a _ _
  have two (i) := (contDiff_const (c := (2 : ℝ))).mul (pull _ cP i)
  refine ⟨r, h.phase_cd l, d, a, ?_, ?_, ?_, cq, cR, h.gas_cd l⟩
  · exact fun i => via (((a i).sub ((pull _ ck i).add (two i))).mul (a i)) fun x =>
      (w x.1).a' i _
  · exact fun i => via ((contDiff_const (c := y)).add (two i)) fun x => (w x.1).b i _
  · exact fun i => via ((pull _ cq i).sub ((two i).mul ((pull _ ck i).add (pull _ cP i))))
      fun x => (w x.1).b' i _

omit l

/-- From early jet estimates for raw fields to joint regularity across an exponential
face, including for the gauge parameters, losing one order. -/
lemma compactify : ∃ α : ℝ, 0 < α ∧ Joint (W.curl p α) S n := by
  obtain ⟨α, l⟩ : ∃ α, Large n σ α := by
    exact ⟨max (n + 1) ((n + 3) / σ), lt_max_of_lt_left (by positivity), le_max_left ..,
      (div_le_iff₀' h.rate).mp (le_max_right ..)⟩
  exact ⟨α, l.pos, h.joint l⟩

end Head
end Tape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
