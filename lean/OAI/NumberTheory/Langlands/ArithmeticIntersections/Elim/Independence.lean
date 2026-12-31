module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Debt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Stability
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Best
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# The discrepancy induction

For a book attaining the ceiling, take as *base* the subsystem
of retained and compatible cuts. It contains seeds and is closed
under prefixes of tilted slopes with references in the subsystem.

We prove by induction on queries that

* the requested cut is orthogonal to everything retained;
* its query score is preserved by all children
  (for any pivot with references in base; any funded budget).

By induction, all children already reach the ceiling earlier.
So their score here is capped by the parent's. Testing single-term
pivots on narrow symbols, the accounting bound yields discrepancy
small. Thus by the narrow test our cut has discrepancy nonpositive
against the base.

Inside the base impose orthogonality to this cut. We still have
a subsystem, containing seeds. Key: this subsystem too is closed
under tilted prefixes! Indeed the accounting bounds force tightness
in the integral of discrepancies against levels of the pivot.
Therefore the subsystem contains the entire book by syntactic
induction; so all retained cuts are orthogonal by density.
Now all pivots give tight bounds, hence scores are preserved.

This shortcut through density lets us avoid tracking a decreasing
sequence of subsystems as in the manuscript.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac NNReal

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type} {A B : C}

section Individual
variable {W : WireSys C} [W.Complete] {T : Trial S I W}

private theorem single_range (P : Pricing S W) (y : S.sym B)
    (a r : ℝ) (hr : 0 ≤ r) (h : (P.degree y).hn.InRange a (a + r))
    (u : W.pred B) :
    (P.tilt y [(⟨r, hr⟩, u)]).hn.InRange a (a + 2 * r) := by
  constructor
  · rw [Degree.constant_le_hn_iff]
    intro v
    let J : CutTilt (W.pred B) := [(⟨r, hr⟩, u)]
    change P.tilt y J v ≤ _
    have ht := ((P.degree y).constant_le_hn_iff a).mp h.1 v
    rw [Pricing.tilt, Degree.total_add, CutTilt.total_degree, Degree.add_apply,
      CutTilt.degree_apply, add_sub_right_comm, EReal.coe_add]
    exact add_le_add ht (EReal.coe_le_coe_iff.mpr (J.bonus_mono le_top))
  · rw [Degree.hn_le_constant_iff]
    intro v
    have hb := ((P.degree y).hn_le_constant_iff _).mp h.2 v
    rw [Pricing.tilt, Degree.add_apply, CutTilt.degree_apply, CutTilt.bonus_cons,
      CutTilt.bonus_nil, add_zero, two_mul, ← add_assoc, add_mul, EReal.coe_add]
    exact add_le_add hb (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_left (rk_mono inf_le_left) hr))

private theorem discrepancy_zero_mass (v : W.pred A) (hz : W.mass B = 0)
    (u : W.pred B) : W.discrepancy v u = 0 := by
  have hu : u = ⊤ :=
    eq_of_le_of_rk_ge le_top (hz.le.trans (rk_nonneg u))
  rw [hu, W.discrepancy_top]

namespace Book.Best

variable {b : Book T} (h : b.Best)

private def base : W.Sub := T.compat ⊓ h.retained

private theorem base_ge (y : S.sym B) (J : CutTilt (W.pred B))
    (hj : J.Uses h.base.mem) (x : ℝ) :
    h.base.mem ((T.price.tilt y J).hn.ge x) :=
  ⟨T.hn_mem y J (fun r hr => (hj r hr).1) x,
   h.retained_ge y J (fun r hr => (hj r hr).2) x⟩

private theorem base_slope (p : Pivot T B) (hp : p.tilt.Uses b.Retained) (x : ℝ) :
    h.base.mem (p.slope.ge x) :=
  h.base_ge _ _ (fun r hr => ⟨p.uses r hr, hp r hr⟩) x

include h in
/-- The book occurs inside any subsystem with the basic closure properties. -/
public theorem pick_mem (U : W.Sub)
    (hs : ∀ {A} (i : I A), U.mem (T.seed i))
    (hg : ∀ {A} (x : S.sym A) (J : CutTilt (W.pred A)), J.Uses U.mem →
      ∀ t, U.mem ((T.price.tilt x J).hn.ge t))
    (q : Query S I) : U.mem (b.pick q) := by
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    obtain ⟨t, he⟩ := h.get_eq_ge q.ask
    change U.mem (b.get q.ask)
    rw [he]
    refine hg _ _ ((CutTilt.uses_refMap ..).mpr ?_) _
    rintro ⟨w, r⟩ hr
    have hlt : r.Before q := q.ask.refs_before _ hr
    change U.mem (b.read r)
    clear hr w
    revert hlt
    generalize q.wire = A' at r
    intro hlt
    cases r with
    | seed i => exact hs i
    | direct v => exact ih v.query hlt
    | pre f v => exact U.pre f (ih v.query hlt)
    | cyl v B => exact U.cyl B (ih v.query hlt)

end Book.Best
end Individual

namespace Ceiling

variable {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
variable {T : ∀ t, Trial S I (W t)} {t : Ω} {b : Book (T t)}

variable (h : Ceiling T b.score)

include h in
public theorem exists_funded (o : Optimizable T) (p : Pivot (T t) B) (hp : p.tilt.Uses b.Retained) :
    ∃ d : p.Budget, Funded T d :=
  o.condition t p (h.stable p hp)

private structure Step (T : ∀ t, Trial S I (W t)) (b : Book (T t)) (q : Query S I) : Prop where
  orth {A : C} (u : (W t).pred A) : b.Retained u → (W t).discrepancy (b.pick q) u = 0
  eq {B : C} (p : Pivot (T t) B) (hp : p.tilt.Uses b.Retained)
    {d : p.Budget} (hd : Funded T d) {s} (hs : 0 < p.mass s)
    {t'} (c : Pivot.Child d s (T t')) :
    (c.book b).score q = b.score q

section

variable (o : Optimizable T) {q : Query S I} (ih : ∀ r < q, Step T b r)

include h ih in
private theorem cap (p : Pivot (T t) B) (hp : p.tilt.Uses b.Retained)
    {d : p.Budget} (hd : Funded T d) : Cap T d b q :=
  ⟨hd, fun hs _ c => h (c.book b) q fun r hr => (ih r hr).eq p hp hd hs c⟩

include h o ih

private theorem semi : h.optimal.base.Semi (b.pick q) := by
  apply (T t).narrow h.optimal.base (b.pick q) (q.ask.bid.bonus)⁻¹
  intro r hr B y a hrange u hu
  rcases ((W t).mass_nonneg B).eq_or_lt with hz | hp
  · rw [discrepancy_zero_mass _ hz.symm, ← hz, mul_zero]
  let p : Pivot (T t) B := ⟨y, [(⟨r, hr.le⟩, u)], (CutTilt.uses_cons ..).mpr
    ⟨hu.1, CutTilt.uses_nil _⟩, hp⟩
  have hm : p.tilt.Uses b.Retained :=
    (CutTilt.uses_cons ..).mpr ⟨hu.2, CutTilt.uses_nil _⟩
  obtain ⟨d, hd⟩ := h.exists_funded o p hm
  have hle := (h.cap ih p hm hd).narrow hr
    (single_range (T t).price y a r hr.le hrange u)
  dsimp only [p] at hle
  rw [WireSys.tiltCorrection_cons, WireSys.tiltCorrection_nil, add_zero] at hle
  refine (mul_le_mul_iff_right₀ hr).mp (hle.trans_eq ?_)
  ring

/-- Orthogonality propagates to levels. -/
private theorem levels (p : Pivot (T t) B) (hp : p.tilt.Uses b.Retained)
    (hu : p.tilt.Uses (fun v => (W t).discrepancy (b.pick q) v = 0))
    (x : ℝ) : (W t).discrepancy (b.pick q) (p.slope.ge x) = 0 := by
  obtain ⟨d, hd⟩ := h.exists_funded o p hp
  refine (W t).discrepancy_zero_of_correction _ p.l1
    (fun s => h.semi o ih _ (h.optimal.base_slope p hp s)) ?_ x
  have hg := (h.cap ih p hp hd).gain_nonpos
  rwa [Pivot.gain, (W t).tiltCorrection_zero _ _ hu, sub_nonpos] at hg

private theorem orth (u : (W t).pred A) (hu : b.Retained u) :
    (W t).discrepancy (b.pick q) u = 0 := by
  apply hu.induction (hc := isClosed_eq ((W t).continuous_discrepancy _) continuous_const)
  intro v
  let U := h.optimal.base.orth _ (h.semi o ih)
  suffices hm : U.mem (b.pick v.query) from hm.2
  apply h.optimal.pick_mem
  · exact fun i => ⟨⟨(T t).seed_mem i, h.optimal.retained_read (.seed i)⟩,
      (T t).discrepancy_seed (b.mem_pick q) i⟩
  · intro B y J hj x
    refine ⟨h.optimal.base_ge _ _ (fun r hr => (hj r hr).1) _, ?_⟩
    rcases ((W t).mass_nonneg B).eq_or_lt with hz | hp
    · exact discrepancy_zero_mass _ hz.symm _
    let p : Pivot (T t) B := ⟨y, J, fun r hr => (hj r hr).1.1, hp⟩
    exact h.levels o ih p (fun r hr => (hj r hr).1.2) (fun r hr => (hj r hr).2) x

private theorem step_of_prev : Step T b q := by
  refine ⟨h.orth o ih, ?_⟩
  intro B p hp d hd s hs t' c
  refine (h.cap ih p hp hd).score_eq ?_ hs c
  rw [Pivot.gain, sub_nonneg, (W t).tiltCorrection_zero _ _
    (fun r hr => h.orth o ih _ (hp r hr))]
  exact (W t).flagCorrection_nonpos _ fun x =>
    h.semi o ih _ (h.optimal.base_slope p hp x)

end

variable (o : Optimizable T)
include h o

private theorem step (q : Query S I) : Step T b q := by
  induction q using WellFoundedLT.induction with
  | ind q ih => exact h.step_of_prev o ih

/-- All children still score at the ceiling. -/
public theorem child_score (p : Pivot (T t) B) (hp : p.tilt.Uses b.Retained)
    {d : p.Budget} (hd : Funded T d) {s} (hs : 0 < p.mass s)
    {t'} (c : Pivot.Child d s (T t')) :
    (c.book b).score = b.score :=
  funext fun q => (h.step o q).eq p hp hd hs c

public theorem discrepancy_retained {u : (W t).pred A} {v : (W t).pred B}
    (hu : b.Retained u) (hv : b.Retained v) :
    (W t).discrepancy u v = 0 := by
  exact hu.induction (P := fun w => (W t).discrepancy w v = 0)
    (fun q => (h.step o q.query).orth _ hv)
    (isClosed_eq ((W t).continuous_discrepancy_left _) continuous_const)

/-- Independence of the retained system. -/
public theorem independent : h.optimal.retained.sys.Independent := by
  rw [WireSys.independent_iff_discrepancy]
  intro A B u v
  rw [← h.optimal.retained.incl.discrepancy_app]
  exact h.discrepancy_retained o u.property v.property

end Ceiling
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
