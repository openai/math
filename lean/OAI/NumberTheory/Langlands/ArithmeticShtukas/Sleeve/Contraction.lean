module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Approx
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Back
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom.Tight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Reseed
import OAI.NumberTheory.Langlands.Price.Flush
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceRay
import OAI.NumberTheory.Langlands.RankBand

/-!
# Saving via reseeding and strict contraction via layers

This proves `SleeveAPI`. The backward estimates (in `Back`) are complete
before the reseeding/boot argument, so large constants compensating for
tiny aperture choices never need to enter the reseeding choices.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory

/-! Tightness of reseeded images. -/

namespace Loom

open Detect.Signal (Good)

variable {C : TriCat.{0}} {P : Price C} {t : Loom P} {a : Bow C}

lemma passes_pow (pa : t.Passes t a.A) (pt : t.Passes t a.T) (n : ℕ) :
    t.Passes t (a ^ n).A ∧ t.Passes t (a ^ n).T := by
  induction n with
  | zero =>
    rw [pow_zero, Bow.one_A, Bow.one_T]
    exact ⟨passes_id t, passes_id t⟩
  | succ n ih =>
    rw [pow_succ, Bow.mul_A, Bow.mul_T]
    exact ⟨ih.1.comp pa, ih.2.comp pt⟩

lemma passes_good (pa : t.Passes t a.A) (pt : t.Passes t a.T) (n k : ℕ) :
    ∃ l, ∀ ⦃d X⦄, t.Tight d k X →
      ∀ ⦃φ E p c f Y⦄, Good P a φ E p c n f X Y → t.Tight d l Y := by
  obtain ⟨an, tn⟩ := passes_pow pa pt n
  obtain ⟨u, hu⟩ := an k
  obtain ⟨v, hv⟩ := tn k
  refine ⟨(v + (u + 1)) + 1 + v, ?_⟩
  intro d X x φ E p c f Y good
  obtain ⟨K, Q, _, b, g, _, _, kb, gq, hk, lq⟩ := good.image
  obtain ⟨S, s⟩ := C.exists_susp K
  obtain ⟨_, bs⟩ := kb.rot s
  obtain ⟨Z, _, z⟩ := C.cone (b ≫ g)
  have cut : P.IsCut (p + 1) S Z Q :=
    ⟨(P.high_susp s).mpr hk, lq, bs.oct_ext gq z⟩
  have tz := (hu x).thd (hv x) z.ext
  exact (hv x).fst (tz.cut cut).2 gq.ext

end Loom

/-! Uniform narrow layers from period powers. -/

namespace Loom

open Price.Flush

variable {C : TriCat.{0}} {P : Price C} {t : Loom P} {m : Mesh} {y : C → ℝ}

lemma Layers.narrow {X : C} {p q : ℝ} (layer : t.Layers m y)
    (lo : p ≤ q) (hi : q ≤ p + 1) (x : P.Ioc p q X) :
    ∃ k, ∀ j, Layering P p q (t.Tight (m.d j) k) (j + 1) ((t.T (m.d j)).obj X) := by
  obtain ⟨B, bd⟩ := layer.bound X
  obtain ⟨k, kb⟩ := exists_nat_ge (max (6 * B) (max 1 (max (-p) q)))
  obtain ⟨kB, kp, kl, kh⟩ := (show
    6 * B ≤ (k : ℝ) ∧ 1 ≤ (k : ℝ) ∧ -p ≤ k ∧ q ≤ k from by simpa using kb)
  refine ⟨k, ?_⟩
  intro j
  let g := (t.g (m.d j)).app X
  have d := t.display (m.d j)
  refine flush (V := fun _ => (t.T (m.d j)).obj X) lo hi (fun _ => g)
    (fun _ _ => ⟨d.high x.1, d.low x.2⟩)
    (power g) (power_zero _) (fun i _ => (power_succ _ i).symm)
    (layer.nil X j) ?_
  intro _ _ L l
  refine ⟨?_, ?_, ?_⟩
  · intro δ
    linarith only [l.bound (t.fee_K δ), bd j δ, mul_le_mul_of_nonneg_right kB δ.property.le]
  · obtain ⟨_, e⟩ := layer.factor X j
    refine power_eq_zero ?_ (show 1 ≤ k by exact_mod_cast kp)
    rw [power_one]
    exact l.kill d d _ e
  · have ph : P.Icc p q L := ⟨P.high_ge l.phases.1, l.phases.2⟩
    exact ph.widen (by linarith) kh

end Loom

/-! Boot: saving on tight objects. -/

section

open LatticeModifications.Sweep Filter

variable {p : Plan} {A : Shelf}

namespace Boot

/-- A strict improvement at shrinking scale, uniform up to o(depth)
at each fixed tightness bound. -/
def Saving (m : Mesh) (A : Shelf) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ E : ℝ, 0 < E ∧
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in m.along, ∀ X, A.loom.Tight (m.d j) k X →
        ∀ φ : ℝ, |φ| ≤ 1 / 2 → A.P.Icc (φ - E) (φ + E) X →
        |A.y X| ≤ r * A.P.mass X + ε * m.d j

open Detect.Signal (Quick Good Reseed)

lemma quick_sign {C : TriCat.{0}} {P : Price C} {a : Bow C} {δ c : ℝ} {k : ℕ}
    {y : C → ℝ} (q : Quick P a δ c k y) (X : C) :
    ∃ f : C → ℝ, Quick P a δ c k f ∧ f X = |y X| ∧ (∀ Y, f Y ≤ |y Y|) := by
  rcases le_total 0 (y X) with h|h
  · exact ⟨y, q, (abs_of_nonneg h).symm, fun Y => le_abs_self _⟩
  refine ⟨fun Y => -y Y, ?_, (abs_of_nonpos h).symm, fun Y => neg_le_abs _⟩
  exact {
    charge := by
      intro Y T Z e
      simpa only [neg_add] using congrArg Neg.neg (q.charge e)
    unit := fun Y => by simpa using q.unit Y
    drift := fun Y => by
      rw [← neg_sub', abs_neg]
      exact q.drift Y
    signal := by
      intro j hj hj' p Y ph
      rw [abs_neg]
      exact q.signal j hj hj' ph }

lemma sizes {c J : ℝ} (hc : 16 ≤ c) (hJ : 1 ≤ J) :
    ∃ (k : ℕ) (E η : ℝ), 0 < k ∧ 0 < E ∧ E ≤ 1 / 1000 ∧ 0 < η ∧ k * η ≤ E / 2 ∧
      c * (1000 * E + J * (2 / k) + 8 * η) ≤ 1 / 2 := by
  have cp : 0 < c := by linarith
  have jp : 0 < J := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * c * J)
  have kp : (0 : ℝ) < k := (by positivity : 0 < 8 * c * J).trans hk
  have jm : c * (J * (2 / k)) ≤ 1 / 4 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ kp]
    linarith
  have kn : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast kp)
  obtain ⟨E, ep, ee⟩ := Back.tiny (by norm_num : (0 : ℝ) < 1 / 4) (c * 1004)
  obtain ⟨η, ηp, ηk⟩ := Back.tiny (half_pos ep) (k : ℝ)
  have ηle : η ≤ E / 2 := (le_mul_of_one_le_right ηp.le (by exact_mod_cast kn)).trans ηk
  refine ⟨k, E, η, kn, ep, ?_, ηp, (mul_comm _ _).trans_le ηk, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc ep.le]
  · linarith [mul_le_mul_of_nonneg_left ηle cp.le]

lemma improve {c J η t E x mX mY f z a : ℝ}
    (hc : 16 ≤ c) (hJ : 1 ≤ J) (ηp : 0 < η)
    (small : c * (1000 * E + J * t + 8 * η) ≤ 1 / 2)
    (m0 : 0 ≤ mX) (z0 : 0 ≤ z) (miss : a ≤ t * mX)
    (lo : x ≤ c * mY) (hi : mY ≤ 2 * mX)
    (deficit : mY - f ≤ mX - x + 1000 * E * mX)
    (est : f ≤ J * a + 3 * η * mY + z) :
    x + η * mX ≤ (c + 1 / 2) / (c + 1) * mX + z := by
  have sum : x + mY ≤ mX + (1000 * E + J * t + 6 * η) * mX + z := by
    have j0 : 0 ≤ J := by linarith
    linarith only [deficit, est, mul_le_mul_of_nonneg_left miss j0,
      mul_le_mul_of_nonneg_left hi ηp.le]
  have cp : 0 ≤ c := by linarith
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have c1 : 1 ≤ c := by linarith
  linarith only [mul_le_mul_of_nonneg_left sum cp, lo, mul_le_mul_of_nonneg_right small m0, z0,
    mul_le_mul_of_nonneg_right c1 (mul_nonneg ηp.le m0)]

lemma carry {x f d : ℝ} (h : |x - f| ≤ d) : |x| ≤ |f| + d := by
  linarith [abs_sub_abs_le_abs_sub x f]

lemma saving (reseed : Reseed) (cal : ApproxCalendar p A) :
    Saving p.mesh A := by
  obtain ⟨J, j1, prep⟩ := Back.initialEstimate cal
  obtain ⟨k, E, η, kp, ep, ee, ηp, ηk, small⟩ := sizes p.c_ge j1
  obtain ⟨B, r, ok, init⟩ := prep η ηp k kp
  have cp : 0 < p.c := by linarith [p.c_ge]
  have r1 : (p.c + 1 / 2) / (p.c + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨_, by positivity, r1, E / 2, half_pos ep, ?_⟩
  intro b ε εp
  choose l tight using fun n => Loom.passes_good ok.passesA ok.passesT n b
  filter_upwards [eventually_all.mpr (fun n : Fin k => init ε εp (l n))] with j est
  intro X x φ ph px
  obtain ⟨_, q', near⟩ := ok.quick
  obtain ⟨f, q, fx, fy⟩ := quick_sign q' X
  obtain ⟨n, nk, Y, g, m⟩ := reseed ηp.le kp ηk ep ee p.c_ge
    (p := φ - 1 / 2) (φ := φ) (by linarith) (by linarith)
    ok.passive ok.loss ok.move (ι := Unit) (f := fun _ => f) (X := fun _ => X)
    (fun _ => q) (fun _ => px)
  have y := g ()
  have iy := est ⟨n, nk⟩ (Y ()) (tight n x y) φ ph (y.band.widen (by linarith) (by linarith))
  apply le_trans (carry (near X))
  rw [← fx]
  refine improve p.c_ge j1 ηp small (A.P.mass_nonneg X)
    (a := miss A.P (φ - 1 / 2) (r.a.β.app (Y ())))
    (mul_nonneg εp.le (p.mesh.d j).property.le) ?_ y.lower y.upper y.deficit ?_
  · simpa [miss] using m
  · specialize near (Y ())
    rw [abs_sub_comm] at near
    linarith only [fy (Y ()), carry near, iy]

end Boot

end

/-! From uniform saving on tight objects to all readings. -/

open Filter LatticeModifications.Sweep Price.Flush
open scoped Real

namespace Boot

variable {A : Shelf} {m : Mesh}

lemma aggregate {p q φ r z : ℝ} {good : A.Act → Prop} {X : A.Act} {n : ℕ}
    (bd : ∀ L, A.P.Ioc p q L → good L → |A.y L| ≤ r * turnRe φ (A.P.Z L) + z)
    (layers : Layering A.P p q good n X) :
    |A.y X| ≤ r * turnRe φ (A.P.Z X) + n * z := by
  induction layers with
  | nil iso =>
    rw [A.charge.isZero iso, A.P.isCharge.isZero iso]
    simp
  | @step X Y L n _ e ph g _ ih =>
    rw [A.charge e, A.P.isCharge e, turnRe_add]
    refine (abs_add_le _ _).trans ((add_le_add (bd L ph g) ih).trans ?_)
    rw [Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

lemma global {r d : ℝ} (dp : 0 < d)
    (bd : ∀ (φ : ℝ), |φ| ≤ 1 / 2 → ∀ X, A.P.Ioc (φ - d) (φ + d) X →
      |A.y X| ≤ r * A.P.mass X) :
    ∀ X, |A.y X| ≤ r * A.P.mass X := by
  refine A.P.induction_centered dp ?_ ?_
  · intro φ X ph
    let n := -⌊φ + 1 / 2⌋
    have a : |φ + n| ≤ 1 / 2 := by
      rw [abs_le]
      dsimp [n]
      push_cast
      constructor <;> linarith [Int.floor_le (φ + 1 / 2), Int.lt_floor_add_one (φ + 1 / 2)]
    rw [← charge_shift A.charge X n, ← mass_shift A.P X n]
    apply bd _ a
    rw [add_sub_right_comm, add_right_comm φ (n : ℝ)]
    exact ⟨(high_shift _ _ _ _).mpr ph.1, (low_shift _ _ _ _).mpr ph.2⟩
  · intro _ _ _ _ cut i j
    rw [A.charge cut.ext, A.P.mass_split cut, mul_add]
    exact (abs_add_le _ _).trans (add_le_add i j)

open Topology in
lemma radius {r E : ℝ} (hr : r < 1) (ep : 0 < E) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 2 ∧ d < E ∧ r < Real.cos (π * d) := by
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine Eventually.and self_mem_nhdsWithin ?_
  apply Eventually.filter_mono nhdsWithin_le_nhds
  refine (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((eventually_lt_nhds ep).and ?_)
  have c : Continuous (fun d : ℝ => Real.cos (π * d)) := by fun_prop
  exact c.continuousAt.eventually (eventually_gt_nhds (by simpa using hr))

lemma conclude (layer : A.loom.Layers m A.y) (save : Saving m A) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ X, |A.y X| ≤ R * A.P.mass X := by
  obtain ⟨r, rp, r1, E, ep, save⟩ := save
  obtain ⟨d, dp, d2, dE, cosd⟩ := radius r1 ep
  let R := r / Real.cos (π * d)
  have cp := rp.trans cosd
  have Rpos : 0 < R := div_pos rp cp
  have mul : R * Real.cos (π * d) = r := div_mul_cancel₀ _ cp.ne'
  refine ⟨R, Rpos, (div_lt_one cp).mpr cosd, global dp ?_⟩
  intro φ a X ph
  obtain ⟨k, layers⟩ := layer.narrow (by linarith) (by linarith) ph
  apply le_of_forall_pos_le_add
  intro ε εp
  have := m.neBot
  obtain ⟨j, hj⟩ := (save k (ε / m.w) (div_pos εp m.w.property)).exists
  have err : (j + 1 : ℝ) * (ε / m.w * m.d j) = ε := by
    change (j + 1 : ℝ) * (ε / m.w * (m.w / (j + 1 : ℝ))) = ε
    field_simp [m.w.property.ne']
  rw [← layer.preserves X j]
  refine (aggregate (r := R) (φ := φ) (z := ε / m.w * m.d j) ?_ (layers j)).trans ?_
  · intro L p tight
    have q : A.P.Icc (φ - d) (φ + d) L := ⟨A.P.high_ge p.1, p.2⟩
    refine (hj L tight φ a (q.widen (by linarith) (by linarith))).trans
      (add_le_add ?_ le_rfl)
    rw [← mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.P.cos_mul_mass_le_narrow dp d2 p) Rpos.le
  · rw [(A.loom.display _).charge, Nat.cast_add, Nat.cast_one, err]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ Rpos.le) le_rfl
    exact (le_abs_self _).trans ((abs_turnRe_le _ _).trans (A.P.norm_Z_le_mass X))

end Boot

public theorem approxAPI : ApproxAPI :=
  fun _ _ l c => Boot.conclude l (Boot.saving Detect.Signal.reseed c)
public theorem sleeveAPI : SleeveAPI := by
  intro p A l c
  apply approxAPI p A l
  intro η ηp k kp
  obtain ⟨B, r, ready, run⟩ := c η ηp k kp
  refine ⟨B, r, { ready with quick := ⟨_, ready.quick, ?_⟩ }, run⟩
  intro X
  simpa using mul_nonneg ηp.le (A.P.mass_nonneg X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
