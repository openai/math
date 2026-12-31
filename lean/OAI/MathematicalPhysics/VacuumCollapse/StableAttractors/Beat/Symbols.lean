module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack

/-!
# Principal symbols

Inside the Beat algebra `A K S` of germs along S:

* `Low m`: order m at slow scale (strong: no powers lost upon
  differentiation; weak: tested at the slow cap). `Slow`: low of order 0.
  Think demodulated amplitudes.
* `Gr K S`: principal algebra (order zero modulo order `lo`).
  `gd`: induced differential.
* `powK`: powers of iK. Normalize to order zero with these.
  Vanishing in `Gr` then gives a definite improvement, useful for
  bootstraps (`lowered`, `lower_order`; `moderate` helps start).
* Also here: `Shows` and `WShows`, the representation relation
  for purely strong or weak fields. Twin APIs allow convenient
  dot-notation reasoning on ordinary functions.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Weak
open scoped Room Accelerate

variable {E ι : Type} [Fintype ι] [Room E ι]
  {K : Scale} {S T : Set E} {r s : Raw E}
  {a b : A K S}

variable {m n : ℝ}

/-- Order at slow scale. -/
def Raw.Low (K : Scale) (S : Set E) (m : ℝ) (r : Raw E) : Prop :=
  ∀ᶠ U in along S, Bound K U 0 m r.f ∧ WBound K U 0 m r.w

theorem Raw.Low.add (hr : Raw.Low K S m r) (hs : Raw.Low K S m s) : Raw.Low K S m (r+s) :=
  (hr.and hs).mono fun _ ⟨h, g⟩ => ⟨h.1.add g.1, h.2.add g.2⟩

theorem Dust.low (hr : Dust K S r) : Raw.Low K S m r :=
  hr.mono fun _ h => ⟨h.1.bound, (h.2 m).cap zero_le_one⟩

def Low (m : ℝ) (a : A K S) : Prop :=
  Raw.Low K S m a.rep

theorem Stage.Rel.low (hr : Rep r a) : Low m a ↔ Raw.Low K S m r :=
  ⟨fun h => by simpa using (hr.small a.rel).low.add h,
   fun h => show Raw.Low K S m _ by simpa using (a.rel.small hr).low.add h⟩

namespace Low

theorem zero : Low m (0 : A K S) :=
  Stage.Rel.zero.low.mpr (Eventually.of_forall fun _ => ⟨.zero, .zero⟩)

theorem inc (ha : Low m a) (h : m ≤ n) : Low n a :=
  ha.mono fun _ ha => ⟨ha.1.inc h, ha.2.inc h⟩

theorem add (ha : Low m a) (hb : Low m b) : Low m (a+b) :=
  (a.rel.add b.rel).low.mpr (Raw.Low.add ha hb)

theorem neg (ha : Low m a) : Low m (-a) :=
  a.rel.neg.low.mpr (ha.mono fun _ ha => ⟨ha.1.neg, ha.2.neg⟩)

theorem sub (ha : Low m a) (hb : Low m b) : Low m (a-b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem project (ha : Low m a) : Low m (pr a) :=
  a.rel.project.low.mpr (ha.mono fun _ ha => ⟨ha.1, .zero⟩)

theorem tangent (ha : Low m a) : Low m (wk a) :=
  ha.sub ha.project

theorem prod (ha : Low m a) (hb : Low n b) : Low (m+n) (a*b) :=
  (a.rel.mul b.rel).low.mpr <| (ha.and hb).mono fun _ ⟨h, g⟩ =>
    ⟨h.1.mul g.1, (g.2.mul_left h.1).add ((h.2.mul_left g.1).inc (add_comm ..).le)⟩

theorem d (ha : Low m a) (i : ι) : Low m (d i a) :=
  (a.rel.d i).low.mpr (ha.mono fun _ ha =>
    ⟨(ha.1.pd i).inc (add_zero _).le, (ha.2.pd i).inc (add_zero _).le⟩)

theorem res (ha : Low m a) (h : T ⊆ S) : Low m (res h a) :=
  (a.rel.res h).low.mpr (along_mono h ha)

theorem rat (q : ℚ) : Low 0 (algebraMap ℚ (A K S) q) :=
  (Stage.Rel.rat q).low.mpr (Eventually.of_forall fun _ => ⟨.const₀ (algebraMap ℚ ℂ q), .zero⟩)

theorem sum {κ : Type*} {p : κ → A K S}
    (t : Finset κ) (h : ∀ i, Low m (p i)) : Low m (∑ i ∈ t, p i) :=
  Finset.sum_induction _ (Low m) (fun _ _ => add) zero fun i _ => h i

end Low

abbrev Slow (a : A K S) := Low 0 a

theorem Low.mul_left (ha : Low m a) (hb : Slow b) : Low m (b*a) :=
  (hb.prod ha).inc (zero_add _).le

theorem Low.mul_right (ha : Low m a) (hb : Slow b) : Low m (a*b) :=
  (ha.prod hb).inc (add_zero _).le

theorem Low.mul (ha : Slow a) (hb : Slow b) : Slow (a*b) := ha.mul_right hb

/-- Exponent defining the lower-order ideal; cf. `Hits`. -/
abbrev lo : ℝ := -1/8

theorem lo_neg : lo < 0 := by norm_num [lo]

def principal (K : Scale) (S : Set E) : Stage (A K S) where
  Ok := Slow
  Small := Low lo
  zero := .zero
  ok h := h.inc lo_neg.le
  rat := Low.rat
  add := Low.add
  mul := Low.mul
  small_add := Low.add
  small_mul ha hb := hb.mul_left ha

abbrev Gr (K : Scale) (S : Set E) := (principal K S).Out

abbrev Lead (a : A K S) (b : Gr K S) := Stage.Rel a b

variable {α : Gr K S}

abbrev gr (a : A K S) : Gr K S := (principal K S).out a

theorem Low.lead (ha : Slow a) : Lead a (gr a) := Stage.rel_out ha

theorem Low.lead_zero (ha : Low lo a) : Lead a (0 : Gr K S) :=
  Stage.rel_zero_iff.mpr ha

theorem Stage.Rel.slow (ha : Lead a α) : Slow a := ha.ok

private theorem lead_d (ha : Lead a α) (i) : Lead (d i a) (gr (d i α.rep)) := by
  apply (α.rel.slow.d i).lead.change
  have h : Low lo (a - α.rep) := (ha.eq α.rel).mp rfl
  have e := d.add i (a - α.rep) α.rep
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]
  exact h.d i

@[no_expose] def gd : Diff ι (Gr K S) where
  D i x := gr (d i x.rep)
  add i x y := by
    apply (lead_d (x.rel.add y.rel) i).unique
    rw [d.add]
    exact (lead_d x.rel i).add (lead_d y.rel i)
  mul i x y := by
    apply (lead_d (x.rel.mul y.rel) i).unique
    rw [d.mul]
    exact ((lead_d x.rel i).mul y.rel).add (x.rel.mul (lead_d y.rel i))
  swap i j x := by
    apply (lead_d (lead_d x.rel j) i).unique
    rw [d.swap]
    exact lead_d (lead_d x.rel i) j

theorem Stage.Rel.gd (ha : Lead a α) (i) : Lead (Beat.d i a) (gd i α) :=
  lead_d ha i

/-! ### Bounded orders on compact sets -/

/-- On a compact set, pointwise estimates monotone in an exponent admit
a uniform exponent. -/
theorem along_compact {E : Type} [TopologicalSpace E] {S : Set E}
    {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] {p : ι → Set E → Prop}
    (hc : IsCompact S) (hm : Monotone p)
    (h : ∀ x ∈ S, ∃ i, ∀ᶠ U in patches x, p i U) : ∃ i, ∀ᶠ U in along S, p i U := by
  let V i := {x | ∀ᶠ U in patches x, p i U}
  have ho i : IsOpen (V i) := isOpen_iff_mem_nhds.mpr fun _ hx => patches_near hx
  have md : Monotone V := fun i _ hij x hx =>
    (show ∀ᶠ U in patches x, p i U from hx).mono (hm hij)
  exact hc.elim_directed_cover V ho (fun x hx => Set.mem_iUnion.mpr (h x hx)) md.directed_le

theorem moderate_wk (a : A K S) (hc : IsCompact S) : ∃ m, Low m (wk a) := by
  obtain ⟨m, h⟩ : ∃ m, ∀ᶠ U in along S, WBound K U 1 m a.rep.w := by
    refine along_compact hc (fun _ _ h _ g => WBound.inc g h) ?_
    intro x hx
    obtain ⟨U, ho, hxU, -, m, h⟩ := get_patch (along_iff.mp a.rel.good x hx)
    exact ⟨_, (patches_subset (ho.mem_nhds hxU)).mono fun _ hi => h.mono hi⟩
  refine ⟨m, a.rel.tangent.low.mpr ?_⟩
  rw [Raw.wk_def]
  exact h.mono fun _ h => ⟨.zero, h.cap zero_le_one⟩

theorem moderate (hc : IsCompact S) (ha : Slow (pr a)) : ∃ m, Low m a := by
  obtain ⟨m, h⟩ := moderate_wk a hc
  refine ⟨max m 0, ?_⟩
  simpa [wk_def] using (h.inc (le_max_left m 0)).add (ha.inc (le_max_right ..))

/-! ### Pure representatives -/

def Shows (f : ℋ (E → ℂ)) (a : A K S) := Rep ⟨f, 0⟩ a
def WShows (u : ℋ (𝒲 (E → ℂ))) (a : A K S) := Rep ⟨0, u⟩ a

variable {f g : ℋ (E → ℂ)} {u v : ℋ (𝒲 (E → ℂ))}

theorem Shows.rep (hf : Shows f a) : Rep ⟨f, 0⟩ a := hf
theorem WShows.rep (hu : WShows u a) : Rep ⟨0, u⟩ a := hu

theorem Stage.Rel.shows (hr : Rep r a) : Shows r.f (pr a) := hr.project

theorem Stage.Rel.wshows (hr : Rep r a) : WShows r.w (wk a) := by
  simpa only [Raw.wk_def, WShows] using hr.tangent

theorem Shows.fixed (hf : Shows f a) : pr a = a := hf.rep.project.unique hf.rep

theorem WShows.null (hu : WShows u a) : pr a = 0 := hu.rep.project.unique .zero

theorem Shows.mk (h : ∀ᶠ U in along S, Poly K U f) : Shows f (embed K S ⟨f, 0⟩) :=
  Good.rep (h.mono fun _ h => ⟨h, .zero⟩)

theorem WShows.mk (h : ∀ᶠ U in along S, WPoly K U u) : WShows u (embed K S ⟨0, u⟩) :=
  Good.rep (h.mono fun _ h => ⟨.zero, h⟩)

namespace Shows

theorem low (hf : Shows f a) : Low m a ↔ ∀ᶠ U in along S, Bound K U 0 m f :=
  hf.rep.low.trans (eventually_and.trans (and_iff_left (Eventually.of_forall fun _ => .zero)))

theorem poly (hf : Shows f a) : ∀ᶠ U in along S, Poly K U f :=
  hf.rep.good.mono fun _ h => h.1

theorem zero : Shows (fun _ => 0) (0 : A K S) := Stage.Rel.zero

theorem unique (hf : Shows f a) (hg : Shows f b) : a = b := hf.rep.unique hg.rep

theorem res (hf : Shows f a) (h : T ⊆ S) : Shows f (res h a) :=
  hf.rep.res h

theorem ofEq (hr : Rep r a) (he : r = ⟨f, 0⟩) : Shows f a :=
  show Rep _ _ from he ▸ hr

theorem add (hf : Shows f a) (hg : Shows g b) : Shows (fun x => f x + g x) (a+b) := by
  apply ofEq (hf.rep.add hg.rep); apply Raw.ext <;> intros <;> simp

theorem neg (hf : Shows f a) : Shows (fun x => -f x) (-a) := by
  apply ofEq hf.rep.neg; apply Raw.ext <;> intros <;> simp

theorem sub (hf : Shows f a) (hg : Shows g b) : Shows (fun x => f x - g x) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem d (hf : Shows f a) (i) : Shows (pd i f) (d i a) := by
  apply ofEq (hf.rep.d i)
  apply Raw.ext <;> intros <;> first | rfl | exact pd_const i 0

theorem sum {ι : Type*} [Fintype ι] {f : ℋ (ι → E → ℂ)} {a : ι → A K S}
    (hf : ∀ j, Shows (f j) (a j)) :
    Shows (fun x => ∑ j, f j x) (∑ j, a j) := by
  rw [← sum_fn₂]
  exact sum_induction₂ Shows add zero fun i _ => hf i

end Shows

namespace WShows

theorem low (hf : WShows u a) : Low m a ↔ ∀ᶠ U in along S, WBound K U 0 m u :=
  hf.rep.low.trans (eventually_and.trans (and_iff_right (Eventually.of_forall fun _ => .zero)))

theorem poly (hf : WShows u a) : ∀ᶠ U in along S, WPoly K U u :=
  hf.rep.good.mono fun _ h => h.2

theorem zero : WShows (fun _ => 0) (0 : A K S) := Stage.Rel.zero

theorem unique (hf : WShows u a) (hg : WShows u b) : a = b := hf.rep.unique hg.rep

theorem res (hf : WShows u a) (h : T ⊆ S) : WShows u (res h a) :=
  hf.rep.res h

theorem ofEq (hr : Rep r a) (he : r = ⟨0, u⟩) : WShows u a :=
  show Rep _ _ from he ▸ hr

theorem add (hf : WShows u a) (hg : WShows v b) : WShows (fun x => u x + v x) (a+b) := by
  apply ofEq (hf.rep.add hg.rep); apply Raw.ext <;> intros <;> simp

theorem neg (hf : WShows u a) : WShows (fun x => -u x) (-a) := by
  apply ofEq hf.rep.neg; apply Raw.ext <;> intros <;> simp

theorem sub (hf : WShows u a) (hg : WShows v b) : WShows (fun x => u x - v x) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem d (hf : WShows u a) (i) : WShows (pd i u) (d i a) := by
  apply ofEq (hf.rep.d i)
  apply Raw.ext <;> intros <;> first | rfl | exact pd_const i 0

theorem sum {ι : Type*} [Fintype ι] {u : ℋ (𝒲 (ι → E → ℂ))} {a : ι → A K S}
    (hf : ∀ j, WShows (u j) (a j)) :
    WShows (fun x => ∑ j, u j x) (∑ j, a j) := by
  rw [← sum_fn₃]
  exact sum_induction₂ WShows add zero fun i _ => hf i

end WShows

theorem Shows.one : Shows (fun _ => 1) (1 : A K S) := Stage.Rel.one

theorem Shows.mul (hf : Shows f a) (hg : Shows g b) :
    Shows (fun x => f x * g x) (a*b) := by
  apply ofEq (hf.rep.mul hg.rep); apply Raw.ext <;> intros <;> simp

theorem WShows.mul_left (hu : WShows u b) (hf : Shows f a) :
    WShows (fun x => f x * u x) (a*b) := by
  apply ofEq (hf.rep.mul hu.rep); apply Raw.ext <;> intros <;> simp

theorem Shows.congr (hf : Shows f a) (he : ∀ᶠ U in along S, Ev (U.EqOn f g)) :
    Shows g a :=
  hf.rep.congr (he.mono fun _ h => h.mono fun h => ⟨h.symm, fun _ => rfl⟩)

theorem WShows.congr (hu : WShows u a) (he : ∀ᶠ U in along S, Ev (WEqOn u v U)) :
    WShows v a :=
  hu.rep.agree (he.mono fun _ h => h.mono fun h => ⟨fun _ _ => rfl, h⟩)

theorem Shows.eqOn (hf : Shows f a) (hg : Shows g b) (he : ∀ᶠ U in along S, Ev (U.EqOn f g)) :
    a = b :=
  (hf.congr he).unique hg

theorem Shows.zero_iff : Shows f (0 : A K S) ↔ ∀ᶠ U in along S, Tiny K U f :=
  rep_zero_iff.trans (eventually_and.trans (and_iff_left (Eventually.of_forall fun _ => .zero)))

theorem WShows.zero_iff : WShows u (0 : A K S) ↔ ∀ᶠ U in along S, WTiny K U u :=
  rep_zero_iff.trans (eventually_and.trans (and_iff_right (Eventually.of_forall fun _ => .zero)))

theorem Shows.eq (hf : Shows f a) (hg : Shows g b) :
    a = b ↔ ∀ᶠ U in along S, Tiny K U (fun x => f x - g x) := by
  rw [← Shows.zero_iff, ← sub_eq_zero]
  exact ⟨fun h => h ▸ hf.sub hg, (hf.sub hg).unique⟩

theorem WShows.eq (hu : WShows u a) (hv : WShows v b) :
    a = b ↔ ∀ᶠ U in along S, WTiny K U (fun x => u x - v x) := by
  rw [← WShows.zero_iff, ← sub_eq_zero]
  exact ⟨fun h => h ▸ hu.sub hv, (hu.sub hv).unique⟩

/-! ### Powers of iK -/

def ik (K : Scale) (m : ℝ) [Cur] : ℂ :=
  Complex.exp ((m * (Real.pi/2) : ℝ) * Complex.I) * (K.val ^ m : ℝ)

theorem ik_zero (K : Scale) [Cur] : ik K 0 = 1 := by simp [ik]

theorem ik_one (K : Scale) [Cur] : ik K 1 = Complex.I * K.val := by
  simp [ik, Complex.exp_pi_div_two_mul_I]

theorem ik_add (K : Scale) (m n : ℝ) [Cur] : ik K (m+n) = ik K m * ik K n := by
  unfold ik
  rw [Real.rpow_add K.pos, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.ofReal_mul (K.val ^ m)]
  ring

theorem ik_bd : K.Bd m (ik K m) := by
  refine .of_le (Ev.all ?_)
  intro
  rw [ik, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]

@[no_expose] def powK (m : ℝ) : A K S :=
  embed K S ⟨fun _ => ik K m, 0⟩

theorem shows_powK (m) : Shows (fun _ => ik K m) (powK m : A K S) :=
  Shows.mk (Eventually.of_forall fun _ => (Bound.const ik_bd).poly)

theorem low_powK (m) : Low m (powK m : A K S) :=
  (shows_powK m).low.mpr (Eventually.of_forall fun _ => Bound.const ik_bd)

@[simp] theorem powK_zero : (powK 0 : A K S) = 1 :=
  (shows_powK _).eqOn Shows.one (Eventually.of_forall fun _ => Ev.all (fun _ => ik_zero K))

theorem powK_add (m n) : (powK (m+n) : A K S) = powK m * powK n :=
  (shows_powK _).eqOn ((shows_powK _).mul (shows_powK _))
    (Eventually.of_forall fun _ => Ev.all (fun _ => ik_add ..))

@[simp] theorem powK_cancel (m) : (powK m : A K S) * powK (-m) = 1 := by
  rw [← powK_add, add_neg_cancel, powK_zero]

@[simp] theorem powK_cancel' (m) : (powK (-m) : A K S) * powK m = 1 :=
  (mul_comm ..).trans (powK_cancel _)

@[simp] theorem powK_cancel_left (m) (a : A K S) : powK m * (powK (-m) * a) = a := by
  rw [← mul_assoc, powK_cancel, one_mul]

@[simp] theorem powK_cancel_left' (m) (a : A K S) : powK (-m) * (powK m * a) = a := by
  rw [← mul_assoc, powK_cancel', one_mul]

theorem powK_unit (m) : IsUnit (powK m : A K S) := ⟨⟨_, _, powK_cancel m, powK_cancel' m⟩, rfl⟩

@[simp] theorem pr_powK (m) : pr (powK m : A K S) = powK m := (shows_powK m).fixed

@[simp] theorem d_powK (i m) : d i (powK m : A K S) = 0 :=
  ((shows_powK m).d i).eqOn Shows.zero
    (Eventually.of_forall fun _ => Ev.all (fun _ => pd_const ..))

@[simp] theorem res_powK (h : T ⊆ S) (m) : res h (powK m : A K S) = powK m :=
  ((shows_powK m).res h).unique (shows_powK m)

theorem Low.normalize (h : Low m a) : Slow (powK (-m) * a) :=
  ((low_powK _).prod h).inc (neg_add_cancel _).le

theorem lowered (h : Lead (powK (-m) * a) (0 : Gr K S)) : Low (m+lo) a := by
  simpa using (low_powK m).prod (show Low lo _ from Stage.rel_zero_iff.mp h)

theorem moderate_high (hc : IsCompact S) (ha : Slow (pr a)) :
    ∀ᶠ m in atTop, Low m a :=
  let ⟨m, h⟩ := moderate hc ha
  (eventually_ge_atTop m).mono fun _ => h.inc

/-- Bootstrapping to order zero, given an improvement step. -/
theorem lower_order (p : ℝ → Prop) (high : ∀ᶠ m in atTop, p m)
    (step : ∀ m, -lo ≤ m → p m → p (m+lo)) : p 0 := by
  obtain ⟨c, hc⟩ := eventually_atTop.1 high
  refine arch_back p (neg_pos.mpr lo_neg) c hc fun b hb ih => ?_
  simpa using step _ (le_add_of_nonneg_left hb) ih

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
