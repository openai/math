module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstSolvePulse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.RowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

/-!
# Field estimates and quasilinear secants

Two-speed budgets: normal (`cold`) for V C2–3, and `hot` for C4,
where we test at very high order with a priori bounds only at much lower
order (at high order we're free to make the budget huge).
Together with physical-space jet and smooth composition estimates
we control the coefficients of `Tay.L`. Also the nonlinear secant
(`Cloth.secant`), moving the top jet slot last to fully exploit
quasilinearity.

See downstream file `Rough`, especially
the rough skew estimate (`Hush.rough`) giving us back a derivative
in the energy estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open scoped Accelerate FastAdditive
open scoped FastGear
open Gear

attribute [local instance 950] FiniteDimensional.rclike_to_real -- faster synthesis

open Red.Tide (post_eq post_zero)

/-! ## Two-speed budget -/

/-- Parameters of a nonlinear test: level `s ≥ 0`, budget `d ≥ 0`.
For a hot test (very high regularity upgrade), `s ≥ 100`, `d ≥ 1`. -/
inductive Tariff (k : ℋ ℕ) (s : ℝ) (d : ℋ ℝ)
  | cold (lo : 0 ≤ s) (cost : Ev (0 ≤ d))
  | hot (tall : 100 ≤ s) (rich : Ev (1 ≤ d))

variable {k : ℋ ℕ} {s : ℝ} {d : ℋ ℝ}

namespace Tariff

variable (D : Tariff k s d)

include D in
lemma nn : 0 ≤ s := by
  cases D with
  | cold lo => exact lo
  | hot tall => exact (by norm_num : (0 : ℝ) ≤ 100).trans tall

include D in
lemma cost : Ev (0 ≤ d) := by
  cases D with
  | cold _ h => exact h
  | hot _ r => exact r.mono fun h => zero_le_one.trans h

/-- Read off bounds needed to satisfy the budget.
`D.Need T B b t c`: for field `f` to meet the budget of type `(T, B)`,
require pace `b` (big or little) at level `t` relative to `c`.
See `Layer` (`T` false) and `Wave` (`T` true). -/
inductive Need : Tariff k s d → Bool → Bool → Bool → ℝ → ℋ ℝ → Prop
  -- Uniform-local norms for coefficients
  | thin {D B} : Need D false B B 12 1
  | whole {l c B} : Need (.cold l c) false B B (max 12 s) 1
  | top {t r B} : Need (.hot t r) false B true s d
  -- Total norms for waves
  | high {D B} : Need D true B B s d
  | low {t r B} : Need (.hot t r) true B false 12 1

def Due {G : Type} [Gear G] (T B : Bool) (r : ℝ) (f : ℋ G) : Prop :=
  ∀ ⦃b t c⦄, D.Need T B b t (@c) → Pace T b k (t + r) f c

/-- `D.Layer B r f` : coefficient field in uniformly local Sobolev.
Ordinary budget: bounded at level `max 12 s`; in
a hot test, bounded at level 12 and O(d) at high level.

The boolean is big-O vs little-o. If false, require infinitesimal (for
a hot test: only at level 12). Shift both levels by the offset `r`. -/
abbrev Layer {G : Type} [Gear G] := D.Due (G := G) false

/-- `D.Wave B r f` : test wave or source in global Sobolev. O(d) if `B`
and o(d) otherwise, at level `s`.
For hot tests, in addition must be infinitesimal at level 12.
Shift both levels by the offset `r`. -/
abbrev Wave {G : Type} [Gear G] := D.Due (G := G) true

variable {D} {T B b : Bool} {t r q : ℝ} {c : ℋ ℝ}

lemma Need.nn (h : D.Need T B b t (@c)) : Ev (0 ≤ c) := by
  cases h with
  | high => exact D.cost
  | @top _ rich => exact rich.mono fun h => zero_le_one.trans h
  | _ => exact Ev.all zero_le_one

section

variable {G : Type} [Gear G] {f g : ℋ G}

lemma Due.hi (h : D.Wave B 0 f) : Pace true B k s f d := add_zero s ▸ h .high

lemma Due.big (h : D.Due T B r f) : D.Due T true r f := by
  intro _ _ _ n
  cases n with
  | thin => exact (h .thin).big
  | whole => exact (h .whole).big
  | top => exact h .top
  | high => exact (h .high).big
  | low => exact h .low

lemma wave {lo cd} (h : Pace true B k (s + r) f d) :
    (cold lo cd : Tariff k s d).Wave B r f := by
  intro _ _ _ n; cases n; exact h

lemma wave_hot {tall rich} (h : Pace true B k (s + r) f d)
    (l : o k (12 + r) f 1) :
    (hot tall rich : Tariff k s d).Wave B r f := by
  intro _ _ _ n; cases n <;> assumption

lemma layer_hot {tall rich} (h : Pace false B k (12 + r) f 1)
    (l : UO k (s + r) f d) :
    (hot tall rich : Tariff k s d).Layer B r f := by
  intro _ _ _ n; cases n <;> assumption

lemma Due.congr (h : D.Due T B r f) (e : Ev (f = g)) : D.Due T B r g :=
  fun _ _ _ n => (h n).congr e

variable [AddCommGroup G] [Module ℝ G] [Lawful G]

lemma Due.lower (h : D.Due T B r f) (l : q ≤ r) : D.Due T B q f :=
  fun _ _ _ n => (h n).lower (by gcongr)

lemma due_zero : D.Due T B r (0 : ℋ G) :=
  fun _ _ _ n => pace_zero n.nn

lemma Due.add (h : D.Due T B r f) (l : D.Due T B r g) : D.Due T B r (f + g) :=
  fun _ _ _ n => (h n).add (l n)

lemma due_refl : D.Due T B r (f - f) :=
  fun _ _ _ n => pace_refl n.nn

lemma Due.flip (h : D.Due T B r (f - g)) : D.Due T B r (g - f) :=
  fun _ _ _ n => (h n).flip

lemma Due.lhs (h : D.Due T B r (f - g)) (l : D.Due T B r g) : D.Due T B r f :=
  fun _ _ _ n => (h n).lhs (l n)

lemma layer_bound (h : Pace false B k (max 12 s + r) f 1) :
    D.Layer B r f := by
  intro _ _ _ n
  cases n with
  | thin => exact h.lower (by price only)
  | whole => exact h
  | @top _ rich => exact (h.big.lower (by price only)).mono rich

end

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {f : ℋ (X 4 → E)} {g : ℋ (X 4 → F)}
  {ι : Type} [Fintype ι]

lemma Due.clm (h : D.Due T B r f) (A : E →L[ℝ] F) :
    D.Due T B r (fun x => A (f x)) :=
  fun _ _ _ n => (h n).clm A

lemma Due.apply {f : ℋ (X 4 → ι → E)} (h : D.Due T B r f) (i : ι) :
    D.Due T B r (fun x => f x i) :=
  h.clm (.proj i)

lemma due_pi {f : ℋ (X 4 → ι → E)} (h : ∀ i, D.Due T B r (fun x => f x i)) :
    D.Due T B r f :=
  fun _ _ _ n => pace_pi n.nn fun i => h i n

lemma Due.pair (h : D.Due T B r f) (l : D.Due T B r g) :
    D.Due T B r (fun x => (f x, g x)) :=
  fun _ _ _ n => (h n).pair (l n)

lemma Due.origin (h : D.Layer B r f) : Ev (f 0 = 0) :=
  (h .thin).has.mono fun e => e.1

/-! ### Products -/

/-- Represent either pace with an explicit converging gain. -/
lemma with_gain (h : Pace T B k s f d) :
    ∃ (M : ℝ) (m : ℋ ℝ), (B = false → M = 0) ∧ Cv m M ∧
      Ev (Level T k s f (m * d)) := by
  cases B
  · obtain ⟨m, t, _, e⟩ := h.factor
    exact ⟨_, _, fun _ => rfl, t, e⟩
  · obtain ⟨M, _, e⟩ := h
    exact ⟨_, _, fun b => by contradiction, tendsto_const_nhds, e⟩

lemma of_gain {m : ℋ ℝ} {M : ℝ} (z : B = false → M = 0) (c : Cv m M)
    (hd : Ev (0 ≤ d)) (h : Pace T true k s f (m * d)) :
    Pace T B k s f d := by
  cases B
  · exact h.tiny_mul (z rfl ▸ c) hd
  · obtain ⟨N, n⟩ := exists_gt (max 0 M)
    refine h.relax ((le_max_left ..).trans_lt n) ?_
    have e : Ev (m ≤ N) := c.eventually (ge_mem_nhds ((le_max_right ..).trans_lt n))
    evt [e, hd]
    gcongr

lemma hot_bilinear (h : Pace true B k s f d) (l : UO k s g d)
    (u : o k t f 1) (v : Pace false b k t g 1)
    (J : E →L[ℝ] F →L[ℝ] G) (hs : 0 < s) (ht : 2 < t) :
    Pace true (B && b) k s (fun x => J (f x) (g x)) d := by
  obtain ⟨C, _, e⟩ := DSS.bd_bilin_mixed 4 s t hs (by price only [ht]) J
  obtain ⟨A, hA, a⟩ := DSS.ub_eval 4 F t (by price only [ht])
  obtain ⟨M, m, hM, cm, x⟩ := with_gain h
  obtain ⟨N, n, hN, cn, y⟩ := with_gain v
  obtain ⟨P, _, z⟩ := l
  obtain ⟨q, cq, _, w⟩ := u.factor
  -- The mixed estimate costs d times C (q P + A n m).
  -- Here q→0; if either B or b is false, the product n m tends to zero too.
  refine of_gain ?_ (((cq.mul_const P).add ((cn.const_mul A).mul cm)).const_mul C)
    h.nn (pace_big ?_)
  · intro eq
    cases B
    · simp [hM rfl]
    · simp [hN eq]
  evt [x, y, z, w]
  rw [mul_one] at y w
  rw [mul_assoc, add_mul, mul_assoc q, mul_assoc (A * n)]
  refine .of_dyadic ?_ (e x.dyadic w.dyadic z.per z.uniform (mul_nonneg hA.le y.nonneg)
    (fun _ j => a y.uniform j))
  rw [z.atZero, map_zero]

/-- Mixed product. At high order in a hot test, use the tame estimate:
a high Wave factor sees only the thin Layer cost; a high Layer factor
is multiplied by the infinitesimal low Wave cost. -/
lemma Due.interact (h : D.Wave B r f) (l : D.Layer b r g)
    (J : E →L[ℝ] F →L[ℝ] G) (hr : -5 ≤ r) :
    D.Wave (B && b) r (fun x => J (f x) (g x)) := by
  cases D with
  | cold lo =>
    have band : Red.Tide.Band 4 (max 12 s + r) (s + r) := by
      constructor <;> price only [lo, hr]
    apply wave
    cases b with
    | false => exact (Red.Tide.tiny J band (h .high) (l .whole)).any
    | true => rw [Bool.and_true]; exact Red.Tide.times J band (h .high) (l .whole)
  | hot tall =>
    exact wave_hot
      (hot_bilinear (h .high) (l .top) (h .low) (l .thin) J
        (by price only [tall, hr]) (by price only [hr]))
      (Red.Tide.times J (Red.Tide.band (by price only [hr])) (h .low) (l .thin).big)

/-! ### Composition -/

/-- Coefficients within budget, taking values off zero
in some compact subset of `K`. -/
structure Lining (D : Tariff k s d) (K : Set E) (f : ℋ (X 4 → E)) : Prop where
  size : D.Layer true 0 f
  deck : Red.Tide.Deck f K

open Red.Tide (post Arrayed)

section

variable {K : Set E} {P : E → F} {n : ℕ} {f' : ℋ (X 4 → E)}

lemma Lining.pair {K' : Set F} (h : D.Lining K f) (l : D.Lining K' g) :
    D.Lining (K ×ˢ K') (fun x => (f x, g x)) :=
  ⟨h.size.pair l.size, h.deck.pair l.deck⟩

lemma Lining.compose (h : D.Lining K f) (p : COn n P K) (hn : max 12 s + 1 < n) :
    D.Layer true 0 (post P f) := by
  intro b t c need
  have ⟨lo, hi, cash, bb⟩ : 12 ≤ t ∧ t ≤ max 12 s ∧ Ev (1 ≤ c) ∧ b = true := by
    cases need with
    | thin => exact ⟨le_rfl, le_max_left .., Ev.all le_rfl, rfl⟩
    | whole => exact ⟨le_max_left .., le_rfl, Ev.all le_rfl, rfl⟩
    | @top tall rich => exact ⟨by price only [tall], le_max_right .., rich, rfl⟩
  subst b
  exact h.deck.post_growth (h.size need) cash (by price only [lo]) (by price only [hn, hi]) p

lemma Lining.smooth (h : D.Lining K f) (p : COn ⊤ P K) :
    D.Layer true 0 (post P f) :=
  let ⟨_, l⟩ := exists_nat_gt (max 12 s + 1)
  h.compose (p.lower le_top) l

lemma Lining.stay (h : D.Lining K f) (l : D.Lining K f')
    (p : COn (n + 1) P K) (hn : max 12 s + 1 < n)
    (g : D.Layer false 0 (f - f')) :
    D.Layer false 0 (post P f - post P f') := by
  have lip {t : ℝ} (lo : 12 ≤ t) (hi : t ≤ max 12 s)
      (a : Bounded k (t + 0) f) (b : Bounded k (t + 0) f')
      (g : Uo k (t + 0) (f - f') 1) :
      Uo k (t + 0) (post P f - post P f') 1 :=
    let u : (4 : ℕ) / (2 : ℝ) < t + 0 := by price only [lo]
    Arrayed.lipschitz_finite (Red.Tide.band u) (by price only [hn, hi]) p
      ⟨u, a, h.deck⟩ ⟨u, b, l.deck⟩ g
  cases D with
  | cold =>
    exact layer_bound <| lip (le_max_left ..) le_rfl (h.size .whole) (l.size .whole) (g .whole)
  | hot =>
    have q : COn n P K := p.lower le_self_add
    exact layer_hot
      (lip le_rfl (le_max_left ..) (h.size .thin) (l.size .thin) (g .thin))
      ((h.compose q hn .top).sub (l.compose q hn .top))

/-- Change by a wave that is also layer-small. The nonlinear remainder
is wave-small; `divided` writes it as a mixed product. -/
lemma Lining.remainder (h : D.Lining K f) (l : D.Lining K f') (p : COn ⊤ P K)
    (g : D.Layer false 0 (f - f')) (w : D.Wave true 0 (f - f')) :
    D.Wave false 0 (fun x => P (f x) - P (f' x) - fderiv ℝ P (f x) (f x - f' x)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 12 s + 1)
  obtain ⟨Q, q, e⟩ := Arrayed.divided (m := n+1) (p.lower le_top) h.deck l.deck h.deck
  have a := (h.pair l).stay (h.pair h)
    (by simpa using q : COn (n + 1) Q _) hn (due_refl.pair g.flip)
  refine (w.interact a (ContinuousLinearMap.apply ℝ _) (by norm_num)).congr ?_
  evt [e, g.origin] with e z
  funext x
  simp only [← e.1, Pi.sub_apply, ContinuousLinearMap.apply_apply, sub_apply]
  by_cases hx : x = 0
  · have v : f 0 = f' 0 := sub_eq_zero.mp z
    simp [hx, v]
  rw [post_eq hx, post_eq hx]
  congr 1
  simpa only [Pi.sub_apply, post_eq hx] using congrFun e.2.symm x

end

/-! ### Differential slots -/

open Tay

def slot (z : Dr) (g : X 4 → E) (x : X 4) :=
  len x ^ z.word.length • pds z.word g x

lemma pace_slot (h : Pace T B k s f c) (hf : Ev (COn 2 f {0}ᶜ))
    (z : Dr) (l : t ≤ s - z.word.length) :
    Pace T B k t (slot z f) c := by
  have h₁ := fun i => h.rpd (hf.mono fun e => e.lower (by decide)) i
  cases z with
  | val =>
    exact (h.lower (by simpa [Dr.word] using l)).congr
      (Ev.all (by intro; funext; simp [slot, Dr.word, pds]))
  | one i =>
    exact ((h₁ i).lower (by simpa [Dr.word] using l)).congr
      (Ev.all (by intro; funext; simp [slot, Dr.word, pds, DSS.rpd]))
  | two i j =>
    have a : Ev (COn 1 (DSS.rpd j f) {0}ᶜ) :=
      hf.mono fun e x v => (contDiffAt_len v).smul ((e x v).pd j (l := 1) le_rfl)
    have b : Bounded k (max s (10 - s)) (ang (n := 4)) :=
      bounded_of_all_periods (fun n x => ang_smul (by positivity) x)
        (fun _ v => contDiffAt_ang v) ang_zero
    simp only [Dr.word, List.length_cons, List.length_nil] at l
    have v := Red.Tide.times (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (by constructor <;> price only) (h₁ j) (b.apply i)
    refine ((((h₁ j).rpd a i).lower (by price only [l])).sub
      (v.lower (by price only [l]))).congr ?_
    refine hf.mono fun e => funext fun x => ?_
    have m : x i / len x = ang x i := by rw [div_eq_inv_mul]; rfl
    exact (m ▸ DSS.pds_two_eq e i j x).symm

variable {m : ℋ Met}

lemma Due.mark (h : D.Due T B r m) (hm : Ev (COn 2 m {0}ᶜ))
    (z : Slot) (l : q ≤ r - deg z) :
    D.Due T B q (fun x => atx m x z) :=
  fun _ _ _ n =>
    ((pace_slot (h n) hm z.1 (by unfold deg at l; price only [l])).apply z.2.1).apply z.2.2

lemma Due.jet (h : D.Due T B r m) (hm : Ev (COn 2 m {0}ᶜ)) (l : q ≤ r - 2) :
    D.Due T B q (atx m) :=
  due_pi fun z => h.mark hm z (by price only [l, deg_le z])

lemma c_two {k : ℕ} {f : X 4 → E} (h : Gear.Has k t f) (l : 4 < t) : COn 2 f {0}ᶜ :=
  h.2.cOn (n := 2) (by price only [l])

lemma Due.jetLayer (h : D.Layer B 2 m) : D.Layer B 0 (atx m) :=
  h.jet ((h .thin).has.mono fun a => c_two a (by norm_num)) (by norm_num)

end Tariff

namespace Tariff
open Tay
open Red.Tide (post)

variable {D : Tariff k s d} {b g g' h : ℋ Met} {B : Bool} {r : ℝ}

/-! ## Admissible jets -/

/-- Field convention convenient for linear identities on jets. -/
structure Regular (u : Met) : Prop where
  reg : COn 2 u {0}ᶜ
  zero : u 0 = 0

lemma regular {k : ℕ} {s : ℝ} {u : Met} (hu : Gear.Has k s u) (hs : 4 < s) : Regular u :=
  ⟨c_two hu hs, hu.1⟩

lemma Regular.sub {u v : Met} (a : Regular u) (b : Regular v) :
    Regular (u - v) :=
  ⟨fun x h => (a.reg x h).sub (b.reg x h),
    by rw [Pi.sub_apply, a.zero, b.zero, sub_self]⟩

lemma Regular.atx_sub {u v : Met} (a : Regular u) (b : Regular v) :
    atx (u - v) = atx u - atx v := by
  rw [eq_sub_iff_add_eq]
  exact (funext fun x => (atx_add ((a.sub b).reg x) (b.reg x)).symm).trans
    (congrArg atx (sub_add_cancel ..))

lemma Regular.jet_zero {u : Met} (hu : Regular u) : atx u 0 = 0 := by
  rw [atx_origin, hu.zero, base_linear.map_zero]

structure Basic (g : Met) : Prop extends Regular g where
  temp : Red.Temp g

lemma basic (a : Red.Based k 6 g) : Ev (Basic g) := by
  obtain ⟨_, a⟩ := a
  exact a.mono fun e => ⟨regular e.has (by norm_num), e.temp⟩

lemma Basic.sym {g : Met} (a : Basic g) : g.Symm := by
  intro x
  by_cases hx : x = 0
  · rw [hx, a.zero]
    exact fun i j => rfl
  · exact (a.temp x hx).lorentz.isMetric.symm

lemma Basic.metric {g : Met} (h : Basic g) {j : ℕ∞} (hj : j ≤ 2) {x : X 4} (hx : x ≠ 0) :
    MetricAt j g x :=
  ⟨(h.reg x hx).lower hj, .of_forall h.sym, (h.temp x hx).lorentz.isMetric.det⟩

lemma Basic.E {g : Met} (h : Basic g) (x : X 4) : Red.E g x = Tay.E (atx g x) :=
  Red.E_atx (h.metric le_rfl)

lemma Basic.linear {b g u : Met} (a : Basic b) (f : Basic g)
    (hu : Regular u) (hs : u.Symm) :
    Red.dE g u + Red.Z b (Red.C u) = Tay.L b g u :=
  funext fun _ => Red.dE_ZC (a.metric (by decide)) (f.metric le_rfl)
    (hu.reg _) (fun _ => .of_forall hs)

abbrev Stack := X 4 → Jt ℝ

def fit : Set (Jt ℝ) := {j | Temporal (met j)}

lemma fit_det {j : Jt ℝ} (h : j ∈ fit) : (met j).det ≠ 0 :=
  (show Temporal _ from h).lorentz.isMetric.det

/-- Admissible jet field (needn't be holonomic). -/
abbrev Fitted (D : Tariff k s d) := D.Lining fit

/-- Admissible metric field. -/
structure Cloth (D : Tariff k s d) (g : ℋ Met) : Prop where
  base : Red.Based k 6 g
  size : D.Layer true 2 g

variable {I J I' J' : ℋ Stack}

lemma fitted (a : D.Layer true 0 J) (b : Red.Based k 6 g)
    (e : Ev (∀ x, mat (J x) .val = g x)) : D.Fitted J := by
  obtain ⟨_, c, _, i⟩ := Red.Tide.deck (by norm_num) (a .thin)
  obtain ⟨M, b⟩ := b
  refine ⟨a, _, c.inter_right ((isCompact_temporal _ M).isClosed.preimage met_cont),
    fun j hj => hj.2.1, ?_⟩
  evt [b, e, i]
  intro x h
  have t := b.temp x h
  refine ⟨i x h, ?_⟩
  rw [Set.mem_preimage, met_eq, e, sym_eq t.lorentz.isMetric.symm]
  exact ⟨t, b.bound x h⟩

lemma Cloth.jet (a : D.Cloth g) : D.Fitted (atx g) :=
  fitted a.size.jetLayer a.base (Ev.all (fun _ => mat_jet_val ..))

lemma Cloth.good (a : D.Cloth g) : Ev (Basic g) := basic a.base

lemma Cloth.jet_gap (a : D.Cloth g) (c : D.Cloth g') (h : D.Layer B 2 (g - g')) :
    D.Layer B 0 (atx g - atx g') := by
  refine h.jetLayer.congr ?_
  evt [a.good, c.good] with x y
  exact x.atx_sub y.toRegular

/-! ## Coefficient arrays for the local operator -/

abbrev Array4 := X 4 → Slot → Mat 4

def press (A : Array4) (J : Stack) : Met :=
  fun x => ∑ i, (J x i) • A x i

lemma press_sub (A : Array4) (I J : Stack) :
    press A (I - J) = press A I - press A J := by
  funext x
  simp only [press, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma Due.press {C : Bool} {A : ℋ Array4}
    (h : D.Wave B r J) (l : D.Layer C r A) (hr : -5 ≤ r) :
    D.Wave (B && C) r (press A J) :=
  fun _ _ _ n => pace_field_sum n.nn fun i _ =>
    (h.apply i).interact (l.apply i) (.lsmul ℝ ℝ) hr n

/-- Degree-two differential operator with coefficient array `A`. -/
def run (A : Array4) (u : Met) : Met := press A (atx u)

lemma run_sub (A B : Array4) (u : Met) :
    run (A - B) u = run A u - run B u := by
  funext x
  simp only [run, press, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma run_right {u v : Met} (hu : Regular u) (hv : Regular v) (A : Array4) :
    run A (u - v) = run A u - run A v := by
  rw [run, hu.atx_sub hv, press_sub]
  rfl

lemma Due.run {C : Bool} {A : ℋ Array4}
    (h : D.Wave B (r + 2) g) (l : D.Layer C r A)
    (u : Ev (Regular g)) (hr : -5 ≤ r) :
    D.Wave (B && C) r (run A g) :=
  (h.jet (u.mono fun e => e.reg) (by price only)).press l hr

/-- Coefficient array of the local linearization at two background jets. -/
def page (I J : Stack) : Array4 :=
  post (Function.uncurry Tay.l) (fun x => (I x, J x))

lemma run_page {u : Met} (hu : Regular u) (I J : Stack) (x : X 4) :
    run (page I J) u x = Tay.lin (I x) (J x) (atx u x) := by
  by_cases e : x = 0
  · simp [run, press, Tay.lin, e, hu.jet_zero]
  · rw [run, press, page, post_eq e]
    rfl

lemma run_L {u : Met} (hu : Regular u) (b g : Met) :
    run (page (atx b) (atx g)) u = Tay.L b g u :=
  funext (run_page hu _ _)

lemma fit_smooth : COn ⊤ (Function.uncurry Tay.l) (fit ×ˢ fit) :=
  fun _ h => Tay.l_smooth (fit_det h.1) (fit_det h.2)

lemma Fitted.layer (a : D.Fitted I) (c : D.Fitted J) :
    D.Layer true 0 (page I J) :=
  (a.pair c).smooth fit_smooth

lemma Due.linear (a : D.Cloth b) (c : D.Cloth g) (u : D.Wave B (r + 2) h)
    (e : Ev (Regular h)) (hr : -5 ≤ r) (hi : r ≤ 0) :
    D.Wave B r (Tay.L b g h) := by
  simpa only [Bool.and_true] using
    (u.run ((a.jet.layer c.jet).lower hi) e hr).congr (e.mono fun x => run_L x _ _)

/-! ### Symmetry -/

/-- Symmetric principal symbol in coefficient form. -/
def Twin (p : Slot → Mat 4) : Prop :=
  ∀ i j (a b : IX), p (.two i j, a) b.1 b.2 + p (.two j i, a) b.1 b.2 =
    p (.two i j, b) a.1 a.2 + p (.two j i, b) a.1 a.2

lemma Twin.sub {p q : Slot → Mat 4} (a : Twin p) (b : Twin q) : Twin (p - q) := by
  intro i j x y
  simp only [Pi.sub_apply]
  rw [sub_add_sub_comm, a, b, ← sub_add_sub_comm]

private lemma quad_entry {j : Jt ℝ} (f : j ∈ fit) (h : Jt ℝ) (a b : IX) (ξ : X 4) :
    ∑ i, ∑ n, ξ i * ξ n * Tay.l h j (.two i n, a) b.1 b.2 =
      -(principal (met j) ξ b a).re := by
  rw [principal_row h _ (fit_det f)]
  simp [rowTwo, Matrix.sum_apply, row]

lemma polar {p q : Fin 4 → Fin 4 → ℝ}
    (e : ∀ ξ : X 4, ∑ i, ∑ j, ξ i * ξ j * p i j = ∑ i, ∑ j, ξ i * ξ j * q i j)
    (i j : Fin 4) : p i j + p j i = q i j + q j i := by
  let d (i j : Fin 4) : ℝ := if i = j then 1 else 0
  have test (p : Fin 4 → Fin 4 → ℝ) (i j) :
      ∑ a, ∑ b, d i a * d j b * p a b = p i j := by simp [d]
  have diag (i) : p i i = q i i := by simpa only [test] using e (d i)
  have h := e (fun k => d i k + d j k)
  simp only [add_mul, mul_add, Finset.sum_add_distrib, test] at h
  price only [h, diag i, diag j]

lemma twin_l {j : Jt ℝ} (f : j ∈ fit) (h : Jt ℝ) : Twin (Tay.l h j) := by
  intro i n a b
  refine polar (p := fun i n => Tay.l h j (.two i n, a) b.1 b.2)
    (q := fun i n => Tay.l h j (.two i n, b) a.1 a.2) (fun ξ => ?_) i n
  rw [quad_entry f, quad_entry f]
  conv_lhs =>
    rw [← principal_star _ (show Temporal (met j) from f), Matrix.star_apply, principal_real]

lemma Fitted.twin (c : D.Fitted J) (I : ℋ Stack) :
    Ev (∀ x, Twin (page I J x)) := by
  evt [c.deck.range] with e
  intro x
  unfold page
  by_cases z : x = 0
  · rw [z, post_zero]
    exact fun _ _ _ _ => rfl
  · rw [post_eq z]
    exact twin_l (e x z) _

/-- A perturbation small in the energy estimate:
after the order −1 right multiplier, `Twin` yields a skew symbol at order 1. -/
structure Hush (D : Tariff k s d) (A : ℋ Array4) : Prop where
  small : D.Layer false 0 A
  twin : Ev (∀ x, Twin (A x))

lemma Fitted.hush (a : D.Fitted I) (c : D.Fitted J) (a' : D.Fitted I') (c' : D.Fitted J')
    (i : D.Layer false 0 (I - I')) (j : D.Layer false 0 (J - J')) :
    D.Hush (page I J - page I' J') := by
  obtain ⟨_, hn⟩ := exists_nat_gt (max 12 s + 1)
  refine ⟨(a.pair c).stay (a'.pair c') (fit_smooth.lower le_top) hn
    (i.pair j), ?_⟩
  evt [c.twin I, c'.twin I'] with e f
  exact fun x => (e x).sub (f x)

/-! ## Quasilinear secant -/

def trunc (g : Met) : Stack :=
  fun x i => if deg i ≤ 1 then atx g x i else 0

lemma Due.first {T : Bool} (a : D.Due T B 1 g) (u : Ev (Regular g)) :
    D.Due T B 0 (Tariff.trunc g) := by
  refine due_pi fun i => ?_
  by_cases hi : deg i ≤ 1
  · simpa [Tariff.trunc, hi] using a.mark (u.mono fun e => e.reg) i (q := 0) (by price only [hi])
  · simp only [Tariff.trunc, ite_eq_right hi]
    exact due_zero

lemma agree_low {u v : Met} (a : Basic u) (b : Basic v)
    (x : X 4) (i : Slot) (hi : deg i ≤ 1) :
    (atx u + trunc (v - u)) x i = atx v x i := by
  simp [trunc, hi, b.atx_sub a.toRegular]

lemma secant_id {g u v : Met} (a : Basic g) (b : Basic u) (c : Basic v)
    {M : Stack} (z : M 0 = 0)
    (h : ∀ x, x ≠ 0 → M x ∈ fit)
    (l : ∀ x i, deg i ≤ 1 → M x i = atx v x i)
    (I : Stack) (x : X 4) :
    Tay.E (M x) - Tay.E (atx u x) - fderiv ℝ Tay.E (M x) (M x - atx u x) =
      (Red.E v - Red.E u - Red.dE g (v - u) -
        run (page I M - page I (atx g)) (v - u)) x := by
  have e := c.sub b.toRegular
  have q : Tay.E (atx v x) - Tay.E (M x) =
      fderiv ℝ Tay.E (M x) (atx v x - M x) := by
    by_cases hx : x = 0
    · rw [hx, z, c.jet_zero, sub_self, sub_self, map_zero]
    exact Tay.quasilinear_fderiv (fit_det (h x hx)) (l x)
  -- The page difference changes just the metric linearization, not gauge.
  have z :
      Red.dE g (v - u) x + run (page I M - page I (atx g)) (v - u) x =
        fderiv ℝ Tay.E (M x) (atx v x - atx u x) := by
    rw [Red.dE_atx (a.metric le_rfl) (e.reg _) (fun _ => .of_forall (c.sym.sub b.sym)),
      run_sub, Pi.sub_apply, run_page e, run_page e, lin_eq, lin_eq,
      add_sub_add_right_eq_sub, add_sub_cancel, c.atx_sub b.toRegular, Pi.sub_apply, fderiv_E]
  simp only [Pi.sub_apply, c.E, b.E]
  rw [sub_sub _ (Red.dE _ _ x), z,
    ← sub_add_sub_cancel (atx v x) (M x) (atx u x), map_add, ← q,
    ← sub_sub, sub_sub_sub_cancel_left]

lemma fit_E : COn ⊤ Tay.E fit :=
  fun _ e => Tay.E_smooth (fit_det e)

/-- Einstein secant. One side `u` is close at +2; the other side
`v` only needs to be close at +1. Move the top slot last, charging
the entire loss as a rough skew term. -/
lemma Cloth.secant {u v : ℋ Met}
    (a : D.Cloth g) (b : Red.Based k 6 u) (c : Red.Based k 6 v)
    (i : D.Layer false 2 (u - g))
    (j : D.Layer false 1 (v - u))
    (p : D.Wave true 1 (v - u)) :
    Ev (Regular (v - u)) ∧
    ∃ A : ℋ Array4, D.Hush A ∧
      D.Wave false 0 (Red.E v - Red.E u - Red.dE g (v - u) - run A (v - u)) := by
  have u' : D.Cloth u := ⟨b, i.big.lhs a.size⟩
  -- Intermediate jet M: start at u and adjust slots of degree ≤ 1 to v's.
  let M : ℋ Stack := atx u + trunc (v - u)
  have z : Ev (Regular (v - u)) := by
    evt [basic c, basic b] with x y
    exact x.sub y.toRegular
  have h : D.Layer false 0 (M - atx u) :=
    (j.first z).congr (Ev.all (add_sub_cancel_left ..).symm)
  have m : D.Fitted M := by
    refine fitted (h.big.lhs u'.jet.size) c ?_
    evt [basic b, basic c] with x y
    intro w
    have r : mat (atx v w) .val = v w := mat_jet_val ..
    rw [← r]
    exact funext fun _ => funext fun _ => agree_low x y w _ zero_le_one

  -- The rough term is just the difference of linearizations at M and at g.
  have gap : D.Layer false 0 (M - atx g) :=
    fun _ _ _ n => (h n).trans (u'.jet_gap a i n)
  refine ⟨z, _, a.jet.hush m a.jet a.jet due_refl gap, ?_⟩
  -- The only remaining error comes from the move to M (before moving
  -- any slots of degree 2); thus a regular tame composition remainder.
  refine (m.remainder u'.jet fit_E h
    ((p.first z).congr (Ev.all (add_sub_cancel_left ..).symm))).congr ?_
  evt [a.good, basic b, basic c, m.deck.range, m.size.origin] with x y z l e
  exact funext (secant_id x y z e l (agree_low y z) _)

end Tariff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
