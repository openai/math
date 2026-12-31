module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Two-step estimates

Conveniences for rectangular (two parameter) differences in
verification and secant arguments. Specializing the general cube theory
helps manage *anisotropic* differences — the two steps can have very
different sizes.

Open `Ultra.Cross`.

* `quad a b c d` puts four values in a cube. Vertex accessors
  `c00`, `c10`, `c01`, `c11`; corner computations are definitional.
* `Step h` says the step is in $(0,1]$. Test boxes are `two h k`.
* `EvValid.two_iff`, `GBound.mixed` to build / exploit box estimates.
* `taylor_two` for Taylor bounds. Two-step estimates through tiny
  steps are enough assuming existence of a pointwise derivative.
  Proof by comparison along dyadic progressively finer scales.
* `shrink b` is a filter of "large" infinitesimal steps. Used to
  pass little-o estimates on the horizontal and twisted differences
  into and out of box estimates (with a shrunk horizontal step).
  `EvValid.two_shrink`, `EvValid.twist_shrink`. In particular, one
  can compare vertical secants to those on a fixed reference curve
  (`Cross.secant`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open Set Filter
open scoped Topology

namespace Cross

def quad {α : Sort*} (a b c d : α) : Cu α :=
  if 1 ∈ bits then (if 0 ∈ bits then d else c)
  else if 0 ∈ bits then b else a

variable {α : Sort*}

def c00 (x : Cu α) : α := vertex ∅ x
def c10 (x : Cu α) : α := vertex {0} x
def c01 (x : Cu α) : α := vertex {1} x
def c11 (x : Cu α) : α := vertex {0, 1} x

lemma c11_quad (a b c d : α) : c11 (quad a b c d) = d := rfl

abbrev Step (h : Hy ℝ) : Prop := Ev (h ∈ Ioc (0 : ℝ) 1)

lemma Step.one : Step 1 := .of_forall ⟨one_pos, le_rfl⟩
lemma Step.ne {h : Hy ℝ} (hh : Step h) : Ev (h ≠ 0) :=
  hh.mono fun h => h.1.ne'

def unit (x : ℝ) : ℝ := if 0 < x ∧ x ≤ 1 then x else 1

lemma unit_mem (x : ℝ) : unit x ∈ Ioc (0 : ℝ) 1 := by
  unfold unit; split
  · assumption
  exact ⟨one_pos, le_rfl⟩

def two (h k : ℝ) : Box where
  axes := {0, 1}
  len i := unit (if i = 0 then h else k)
  pos _ := (unit_mem _).1
  le_one _ := (unit_mem _).2

variable {h k : ℝ}

private lemma options {s : Finset ℕ} (hs : s ⊆ {0,1}) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0,1} := by
  have he : ({0,1} : Finset ℕ).powerset = {∅, {0}, {1}, {0,1}} := by decide
  have h := Finset.mem_powerset.mpr hs
  simpa only [he, Finset.mem_insert, Finset.mem_singleton] using h

lemma all {p : Cu Prop} (a : c00 p) (b : c10 p) (c : c01 p) (d : c11 p) :
    (two h k).At p := by
  rintro ⟨s⟩ hs
  rcases options (s := s) hs with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d

lemma ev_all {h k : Hy ℝ} {p : HC Prop} (a : Ev (c00 p)) (b : Ev (c10 p))
    (c : Ev (c01 p)) (d : Ev (c11 p)) :
    Ev ((two h k).At p) := filter_all _i => all ¡a ¡b ¡c ¡d

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (x : Cu E)

private lemma coeff10 (hh : h ∈ Ioc (0 : ℝ) 1) :
    (two h k).coeff {0} x = h⁻¹ • (c10 x - c00 x) := by
  rw [Box.coeff, cdif_singleton, Box.step, Finset.prod_singleton]
  have : unit h = h := ite_eq_left hh
  rw [show (two h k).len 0 = h from this]
  rfl

private lemma coeff01 (hk : k ∈ Ioc (0 : ℝ) 1) :
    (two h k).coeff {1} x = k⁻¹ • (c01 x - c00 x) := by
  rw [Box.coeff, cdif_singleton, Box.step, Finset.prod_singleton]
  have : unit k = k := ite_eq_left hk
  rw [show (two h k).len 1 = k from this]
  rfl

/-- Difference of the two vertical quotients. Divide by the
horizontal step to obtain the mixed coefficient. -/
def twist (k : ℝ) (y : Cu E) : E :=
  k⁻¹ • (c11 y - c10 y) - k⁻¹ • (c01 y - c00 y)

private lemma coeff11 (hh : h ∈ Ioc (0 : ℝ) 1) (hk : k ∈ Ioc (0 : ℝ) 1) :
    (two h k).coeff {0, 1} x = h⁻¹ • twist k x := by
  rw [Box.coeff, cdif_insert (by decide), cdif_singleton, cdif_singleton]
  have hh' : unit h = h := ite_eq_left hh
  have hk' : unit k = k := ite_eq_left hk
  rw [Box.step, Finset.prod_insert (by decide), Finset.prod_singleton,
    show (two h k).len 0 = h from hh', show (two h k).len 1 = k from hk',
    mul_inv, twist, ← smul_sub, smul_smul]
  have : vertex {1} (cshift {0} x) = c11 x := by
    change vertex ({1} ∪ {0}) x = _
    rw [show ({1} : Finset ℕ) ∪ {0} = {0,1} by decide]
    rfl
  rw [this]
  rfl

end Cross

open Cross

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {p : Hy (Gauge E)} {x : HC E}
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {h k r : Hy ℝ}

lemma GBound.horizontal (hx : GBound R (p.box (two h k)) x r) (hh : Step h) :
    GBound R p (h⁻¹ • (c10 x - c00 x)) r :=
  (hx.coeff (s := {0}) (.of_forall (by intro _; change ({0} : Finset ℕ) ⊆ {0,1}; decide))).congr
    (hh.mono (coeff10 x))

lemma GBound.vertical (hx : GBound R (p.box (two h k)) x r) (hk : Step k) :
    GBound R p (k⁻¹ • (c01 x - c00 x)) r :=
  (hx.coeff (s := {1}) (.of_forall (by intro _; change ({1} : Finset ℕ) ⊆ {0,1}; decide))).congr
    (hk.mono (coeff01 x))

lemma GBound.mixed (hx : GBound R (p.box (two h k)) x r) (hh : Step h) (hk : Step k) :
    GBound R p (h⁻¹ • twist k x) r :=
  (hx.coeff (s := {0,1}) (.of_forall (by intro _; exact Subset.rfl))).congr
    (filter_all _i => coeff11 x ¡hh ¡hk)

lemma EvValid.two_iff [GRel R b] (hp : EvValid p) (hh : Step h) (hk : Step k) :
    GBound R (p.box (two h k)) x r ↔
      GBound R p (c00 x) r ∧
      GBound R p (h⁻¹ • (c10 x - c00 x)) r ∧
      GBound R p (k⁻¹ • (c01 x - c00 x)) r ∧
      GBound R p (h⁻¹ • twist k x) r := by
  refine ⟨fun hx => ⟨hx.vertex (.of_forall (by intro _; exact Finset.empty_subset _)),
    hx.horizontal hh, hx.vertical hk, hx.mixed hh hk⟩, ?_⟩
  rintro ⟨a,b',c,d⟩
  apply hp.box_of_coeff (show b.PowClosed 2 from .const _)
  intro s hs
  have : Ev (s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0,1}) := hs.mono options
  rcases ev_or.mp this with h | h
  · exact a.congr (filter_all _i => by rw [¡h, Box.coeff_empty]; rfl)
  rcases ev_or.mp h with h | h
  · exact b'.congr (filter_all _i => by rw [¡h, coeff10 _ ¡hh])
  rcases ev_or.mp h with h | h
  · exact c.congr (filter_all _i => by rw [¡h, coeff01 _ ¡hk])
  · exact d.congr (filter_all _i => by rw [¡h, coeff11 _ ¡hh ¡hk])

lemma EvValid.from_quad [GRel R b] (hp : EvValid p) (hh : Step h) (hk : Step k)
    {a b' c d : Hy E}
    (base : GBound R p a r)
    (side : GBound R p (h⁻¹ • (b' - a)) r)
    (rise : GBound R p (k⁻¹ • (c - a)) r)
    (tw : GBound R p (h⁻¹ • (k⁻¹ • (d - b') - k⁻¹ • (c - a))) r) :
    GBound R (p.box (two h k)) (quad a b' c d) r :=
  (hp.two_iff hh hk).mpr ⟨base, side, rise, tw⟩

/-- Supplying the endpoint values can make these steps simpler for a
cube that isn't given by `quad`, such as the result of composition
or applying an operation. However, when the endpoints are given by the
composition formulae by definition, consider using `EvValid.two_iff`
directly. -/
lemma GBound.of_quad {a b' c d : Hy E}
    (g : GBound R (p.box (two h k)) (quad a b' c d) r)
    (ha : Ev (a = c00 x)) (hb : Ev (b' = c10 x)) (hc : Ev (c = c01 x))
    (hd : Ev (d = c11 x)) :
    GBound R (p.box (two h k)) x r :=
  g.box_congr (ev_all ha hb hc hd)

lemma EvValid.double_step [GRel R b] (hp : EvValid p) (hh : Step h)
    {a v : Hy E} (ha : GBound R p a r) (hv : GBound R p v r) :
    GBound R (p.box (two h h))
      (quad a (a + h • v) (a + h • v) (a + (h + h) • v)) r := by
  have h' : GBound R p (h⁻¹ • (a + h • v - a)) r :=
    hv.congr (hh.ne.mono fun h => by rw [add_sub_cancel_left, inv_smul_smul₀ h])
  apply hp.from_quad hh hh ha h' h'
  exact hp.zero.congr (.of_forall (by
    intro _
    rw [add_smul, ← add_assoc, add_sub_cancel_left, add_sub_cancel_left, sub_self, smul_zero]))

lemma EvValid.unscale [GRel R b] (hp : EvValid p) {v : Hy E} (hh : Ev (h ≠ 0)) :
    GBound R p (h⁻¹ • v) r ↔ GBound R p v (h * r) := by
  constructor
  · intro hv
    exact (hp.smul (.rfl (x := h)) hv).congr (hh.mono (fun h => smul_inv_smul₀ h _))
  intro hv
  refine (hp.smul .rfl hv).trans_base ?_
  exact .of_ev_eq (hh.mono (fun h => inv_mul_cancel_left₀ h _))

lemma Cross.Step.of_tiny (hh : Ev (0 < h)) (hs : h ≺ 1) :
    Step h := filter_all _i => ⟨¡hh, by
      have hs := ¡(hs.lt)
      rw [abs_one, abs_of_pos ¡hh] at hs
      exact hs.le⟩

lemma Cross.Step.mul (hh : Step h) (hk : Step k) :
    Step (h*k) :=
  filter_all _i => ⟨mul_pos (¡hh).1 (¡hk).1,
    (mul_le_of_le_one_left (¡hk).1.le (¡hh).2).trans (¡hk).2⟩

omit [AddCommGroup E] [Module ℝ E] in
/-- Small-o bounds are big-O at some smaller positive step. -/
lemma GBound.step {v : Hy E} (hv : v ≺₀g[b,p] r) :
    ∃ h : Hy ℝ, Step h ∧ h ≺[b] 1 ∧ v ≲g[b,p] h*r := by
  obtain ⟨s,hs,ht⟩ := hv
  obtain ⟨h,hh,hp,hb⟩ := ht.out
  refine ⟨h, Step.of_tiny hp (fun g => hh (b.of_bound g)), hh,
    s, hs, b.of_bound (.of_abs_le ?_)⟩
  filter_upwards [hb,hp] with i hb hp
  rwa [abs_mul, abs_of_pos hp]

namespace Cross

/-- "An infinitesimal step, not too small." This filter device lets us
use any finite number of little-o inputs with one shrinking-axis choice,
by combining the corresponding eventual properties. -/
def shrink (b : Budget) : Filter (Hy ℝ) where
  sets := {s | ∃ h : Hy ℝ, Step h ∧ h ≺[b] 1 ∧
    ∀ k : Hy ℝ, Step k → k ≺[b] 1 → h ≲ k → @k ∈ s}
  univ_sets :=
    let ⟨h,hh,hp⟩ := b.exists_eps
    ⟨h, Step.of_tiny hp (fun g => hh (b.of_bound g)), hh, fun _ _ _ _ => trivial⟩
  sets_of_superset := fun ⟨h,hp,ht,hh⟩ hsub =>
    ⟨h,hp,ht,fun k p t d => hsub (hh k p t d)⟩
  inter_sets := by
    rintro s t ⟨h,hp,ht,hh⟩ ⟨j,jp,jt,jj⟩
    rcases bound_total h j with d | d
    · exact ⟨j,jp,jt,fun k p t b => ⟨hh k p t (d.trans b), jj k p t b⟩⟩
    · exact ⟨h,hp,ht,fun k p t b => ⟨hh k p t b, jj k p t (d.trans b)⟩⟩

instance (b : Budget) : (shrink b).NeBot := ⟨fun hb =>
  let ⟨h,p,t,d⟩ := show ∅ ∈ shrink b by rw [hb]; simp
  d h p t .rfl⟩

lemma shrink_ty (b : Budget) : ∀ᶠ h : Hy ℝ in shrink b, Step h ∧ h ≺[b] 1 :=
  let ⟨h,p,t,_⟩ := (shrink b).univ_sets
  ⟨h,p,t,fun _ p t _ => ⟨p,t⟩⟩

end Cross

omit [AddCommGroup E] [Module ℝ E] in
lemma g_little_iff_shrink {v : Hy E} :
    v ≺₀g[b,p] r ↔ ∀ᶠ h : Hy ℝ in shrink b, v ≲g[b,p] h*r := by
  constructor
  · intro hv
    obtain ⟨h,hp,ht,hh⟩ := hv.step
    exact ⟨h,hp,ht,fun _ _ _ d => hh.trans_base (d.mul .rfl)⟩
  intro ha
  obtain ⟨h,hh,-,ht⟩ := (ha.and (shrink_ty b)).exists
  apply hh.trans_rel
  simpa only [one_mul] using GRel.mul_left ht.little (Budget.Bound.refl r)

lemma EvValid.two_shrink (hp : EvValid p) (hh : Step h) (hk : Step k)
    (corner : c00 x ≲g[b,p] 1)
    (side : c10 x - c00 x ≺₀g[b,p] h)
    (rise : k⁻¹ • (c01 x - c00 x) ≲g[b,p] 1)
    (mixed : twist k x ≺₀g[b,p] h) :
    ∀ᶠ d : Hy ℝ in shrink b, x ≲g[b,p.box (two (d*h) k)] 1 := by
  filter_upwards [g_little_iff_shrink.mp side, g_little_iff_shrink.mp mixed,
    shrink_ty b] with d h₁ h₂ dh
  refine (hp.two_iff (dh.1.mul hh) hk).mpr ⟨corner, ?_, rise, ?_⟩
  · exact (hp.unscale (dh.1.mul hh).ne).mpr (by simpa only [mul_one])
  · exact (hp.unscale (dh.1.mul hh).ne).mpr (by simpa only [mul_one])

lemma EvValid.twist_shrink (hp : EvValid p) (hh : Step h) (hk : Step k)
    (hx : ∀ᶠ d : Hy ℝ in shrink b, x ≲g[b,p.box (two (d*h) k)] 1) :
    twist k x ≺₀g[b,p] h := by
  apply g_little_iff_shrink.mpr
  filter_upwards [hx,shrink_ty b] with d hx hd
  simpa only [mul_one] using
    (hp.unscale (hd.1.mul hh).ne).mp (hx.mixed (hd.1.mul hh) hk)

/-! ## Quadratic estimates -/

private lemma taylor_half {q : Gauge E} (hp : q.Valid)
    {f : ℝ → E} {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R)
    (mix : ∀ t ∈ Ioc (0 : ℝ) e,
      q (f (t+t)-f t-(f t-f 0)) (t^2*R)) (n : ℕ) :
    q (f e - f 0 - e • ((e/2^n)⁻¹ • (f (e/2^n)-f 0))) (e^2*R) := by
  induction n generalizing e with
  | zero =>
    rw [pow_zero, div_one, smul_inv_smul₀ he.ne', sub_self]
    exact hp.mono hp.zero (by positivity)
  | succ n ih =>
    have hpos : 0 < e/2 := half_pos he
    have hle := (half_lt_self he).le
    have a := mix _ ⟨hpos, hle⟩
    rw [add_halves] at a
    have b := ih hpos (fun t ht => mix t ⟨ht.1, ht.2.trans hle⟩)
    rw [pow_succ', div_mul_eq_div_div]
    have eq (v : E) :
        f e - f 0 - e • v = (f e - f (e/2) - (f (e/2) - f 0)) +
          (2:ℝ) • (f (e/2) - f 0 - (e/2) • v) := by module
    rw [eq]
    apply hp.mono (hp.add a (hp.smul 2 b))
    rw [abs_of_pos zero_lt_two]
    linarith only [mul_nonneg (sq_nonneg e) hR]

section Closed

variable [TopologicalSpace E] [ContinuousSub E] [ContinuousConstSMul ℝ E]

lemma taylor_closed {q : Gauge E} (hp : q.Valid) (hc : ∀ r, IsClosed {x | q x r})
    {f : ℝ → E} {v : E} {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R)
    (hd : Tendsto (fun t => t⁻¹ • (f t-f 0)) (𝓝[>] 0) (𝓝 v))
    (mix : ∀ t ∈ Ioc (0 : ℝ) e,
      q (f (t+t)-f t-(f t-f 0)) (t^2*R)) :
    q (f e - f 0 - e • v) (e^2*R) := by
  have ht : Tendsto (fun n : ℕ => e/2^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop e,
        .of_forall fun _ => div_pos he (pow_pos zero_lt_two _)⟩
  exact (hc _).mem_of_tendsto
    (tendsto_const_nhds.sub ((hd.comp ht).const_smul e))
    (.of_forall fun n => taylor_half hp he hR mix n)

variable [hr : GRel R b] {f : Hy (ℝ → E)} {v : Hy E} {e : Hy ℝ}
include hr

lemma EvValid.taylor_two (hp : EvValid p) (hc : Ev (∀ r, IsClosed {x | p x r}))
    (hd : Ev (Tendsto (fun t => t⁻¹ • (f t-f 0)) (𝓝[>] 0) (𝓝 v))) (he : Ev (0 < e))
    (mix : ∀ {t : Hy ℝ}, Ev (t ∈ Ioc (0 : ℝ) e) →
      GBound R p (f (t+t) - f t - (f t - f 0)) (t^2*r)) :
    GBound R p (f e - f 0 - e • v) (e^2*r) := by
  obtain ⟨C,hC,hpos,m⟩ := hp.uniform (fun t => t ∈ Ioc (0 : ℝ) e)
    (fun t => f (t+t) - f t - (f t - f 0)) (fun t => t^2*r) (fun _ => mix)
  refine ⟨e^2*(C*|r|), ?_, GRel.mul_right .rfl (GRel.scale hC r)⟩
  exact filter_all _i => taylor_closed ¡hp ¡hc ¡he (mul_nonneg (¡hpos).le (abs_nonneg _)) ¡hd
    (fun t ht => by
      have ht := (¡m) t ht
      rw [abs_mul, abs_of_nonneg (sq_nonneg t), mul_left_comm] at ht
      exact ht)

lemma EvValid.taylor_box (hp : EvValid p) (hc : Ev (∀ r, IsClosed {x | p x r}))
    (hd : Ev (Tendsto (fun t => t⁻¹ • (f t-f 0)) (𝓝[>] 0) (𝓝 v))) (he : Step e)
    (mix : ∀ {t : Hy ℝ}, Ev (t ∈ Ioc (0 : ℝ) e) →
      GBound R (p.box (two t t)) (f (quad 0 t t (t+t))) r) :
    GBound R p (f e - f 0 - e • v) (e^2*r) := by
  apply hp.taylor_two hc hd (he.mono fun h => h.1)
  intro t ht
  have st : Step t := filter_all _i => ⟨(¡ht).1, (¡ht).2.trans (¡he).2⟩
  simp only [sq, mul_assoc]
  apply (hp.unscale st.ne).mp
  apply (hp.unscale st.ne).mp
  exact ((mix ht).mixed st st).congr (.of_forall (by
    intro _
    rw [twist, ← smul_sub]
    rfl))

end Closed

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Hy (ℝ → F)} {v : Hy F} {e : Hy ℝ}

omit [NormedSpace ℝ F] in
private lemma closedNorm (r : ℝ) : IsClosed {x : F | Gauge.ofNorm x r} :=
  isClosed_le continuous_norm continuous_const

private lemma slope_aux (hd : Ev (HasDerivAt f v 0)) :
    Ev (Tendsto (fun t => t⁻¹ • (f t-f 0)) (𝓝[>] 0) (𝓝 v)) :=
  hd.mono fun h => by simpa only [zero_add] using h.tendsto_slope_zero_right

lemma taylor_two [GRel R b]
    (hd : Ev (HasDerivAt f v 0)) (he : Ev (0 < e))
    (mix : ∀ {t : Hy ℝ}, Ev (t ∈ Ioc (0 : ℝ) e) →
      R ‖f (t+t) - f t - (f t - f 0)‖ (t^2*r)) :
    R ‖f e - f 0 - e • v‖ (e^2*r) :=
  gbound_ofNorm_iff.mp (EvValid.taylor_two (Ev.of_forall Gauge.ofNorm_valid)
    (.of_forall closedNorm) (slope_aux hd) he (fun ht => gbound_ofNorm_iff.mpr (mix ht)))

lemma taylor_box [GRel R b]
    (hd : Ev (HasDerivAt f v 0)) (he : Step e)
    (mix : ∀ {t : Hy ℝ}, Ev (t ∈ Ioc (0 : ℝ) e) →
      GBound R (Gauge.ofNorm.box (two t t)) (f (quad 0 t t (t+t))) r) :
    R ‖f e - f 0 - e • v‖ (e^2*r) :=
  gbound_ofNorm_iff.mp (EvValid.taylor_box (Ev.of_forall Gauge.ofNorm_valid)
    (.of_forall closedNorm) (slope_aux hd) he mix)

lemma Cross.secant {y : HC F} {ℓ : ℝ → F} {w : F}
    (hd : HasDerivAt ℓ w 0)
    (hp : Step k) (ht : k ≺₀ 1)
    (a : Ev (c00 y = ℓ 0)) (b' : Ev (c01 y = ℓ k))
    (hy : ∀ᶠ d : Hy ℝ in shrink .base,
      y ≲g[Gauge.ofNorm.box (two d k)] 1) :
    ‖k⁻¹ • (c11 y - c10 y) - w‖ ≺₀ 1 := by
  have vg : EvValid (Gauge.ofNorm (E := F)) := Ev.of_forall Gauge.ofNorm_valid
  have hi := vg.twist_shrink Step.one hp (by simpa only [mul_one] using hy)
  have lo : k⁻¹ • (ℓ k - ℓ 0) - w ≺₀g[Gauge.ofNorm] 1 := by
    rw [gbound_ofNorm_iff, Budget.little_base, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
    rw [little_iff_isLittleO, Asymptotics.isLittleO_one_iff] at ht
    have h := hd.tendsto_slope_zero_right.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, hp.mono fun h => h.1⟩)
    simpa only [Function.comp_apply, zero_add] using tendsto_iff_norm_sub_tendsto_zero.mp h
  apply Budget.little_base.mp
  apply gbound_ofNorm_iff.mp
  exact (vg.add hi lo).congr (filter_all _i => by
    rw [twist, ¡a, ¡b', ← add_sub_assoc, sub_add_cancel])

end Normed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
