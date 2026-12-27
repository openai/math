module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties

/-!
# The chart of a rational arrow at a prime

Identifying reduction data `β` attached to a rational arrow `f`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Vol Probe SharedCat _root_.CategoryTheory CategoryTheory Limits Opposite Adic

namespace Viewport

section
variable (z : Viewport) (p : Nat.Primes)
variable {P : Probe} {X Y : Lat P}

abbrev towerOf (X : Lat P) := tower p.val X.disc

abbrev level (n : ℕ) (β : towerOf p X ⟶ towerOf p Y) :
    Red (p.val ^ n) X.disc ⟶ Red (p.val ^ n) Y.disc :=
  β.app (op n)

variable [P.Saturated] (f : X ⟶ Y) (β : towerOf p X ⟶ towerOf p Y)

/-- Evaluate the tower arrow at the completion. -/
def atLimit : X.unit p ⟶ Y.unit p := limMap β

omit [P.Saturated] in
@[reassoc (attr := simp)]
lemma atLimit_π (n : ℕ) :
    atLimit p β ≫ Hat.π p Y.disc n = Hat.π p X.disc n ≫ level p n β :=
  limMap_π β (op n)

/-- `β` describes the restriction to the completed lattice. -/
def Chart : Prop :=
  X.unitι p ≫ f.adic p = atLimit p β ≫ Y.unitι p

/-- At every level the domain span factors through the graph of `β`. -/
def Reflect : Prop :=
  ∀ n, Red.map (p.val ^ n) f.left ≫ level p n β = Red.map (p.val ^ n) f.right

def asArrow :
    ((z.power p).eval P).obj X ⟶ ((z.power p).eval P).obj Y :=
  ((z.power p).U P).arrow _ _ (fun i => level p (z.m i) β)

/-- Match the description in an ultralimit. -/
def Test : Prop :=
  ((z.power p).eval P).map f = asArrow z p β

omit [P.Saturated] in
lemma reflect_iff :
    Reflect p f β ↔ Hat.map p f.left ≫ atLimit p β = Hat.map p f.right := by
  constructor
  · intro h
    apply Hat.hom_ext
    intro n
    rw [Category.assoc, atLimit_π, Hat.map_π_assoc, Hat.map_π, h]
  · intro h n
    rw [← cancel_epi (Hat.π p _ n), ← Hat.map_π_assoc, ← Hat.map_π,
      ← atLimit_π, ← Category.assoc, h]

lemma chart_iff_reflect : Chart p f β ↔ Reflect p f β := by
  rw [reflect_iff, Chart]
  constructor
  · intro h
    rw [← cancel_mono (Y.unitι p), Category.assoc, ← h, Lat.left_unitι_adic]
  · intro h
    rw [← Frac.ι_map]
    have e : f.adic p = (Frac.functor _).map (atLimit p β) := by
      rw [← cancel_epi (f.domLeft.adic p), ← Lat.comp_adic, Lat.Hom.domLeft_comp,
        Lat.adic_integral p _ f.integral_domLeft, Lat.adic_integral p _ f.integral_domRight,
        Lat.Hom.domLeft_disc, Lat.Hom.domRight_disc, ← (Frac.functor _).map_comp, h]
    rw [e]

lemma atLimit_bijective (X Y : Lat P) :
    Function.Bijective (atLimit p (X := X) (Y := Y)) := by
  constructor
  · intro a b e
    apply NatTrans.ext; funext n
    change level p n.unop a = level p n.unop b
    rw [← cancel_epi (Hat.π p _ n.unop), ← atLimit_π, ← atLimit_π, e]
  · intro g
    let f (n : ℕ) :=
      (Hat.redIso p X.disc n).inv ≫ Red.map _ g ≫ (Hat.redIso p Y.disc n).hom
    have e (n : ℕ) : Hat.π p X.disc n ≫ f n = g ≫ Hat.π p Y.disc n := by
      unfold f
      rw [← Hat.mk_redIso, Category.assoc, Iso.hom_inv_id_assoc, Red.mk_map_assoc,
        Hat.mk_redIso]
    have h {m n : ℕ} (l : m ≤ n) :
        Red.restrict (pow_dvd_pow p.val l) _ ≫ f m =
          f n ≫ Red.restrict (pow_dvd_pow _ l) _ := by
      rw [← cancel_epi (Hat.π p _ n), Hat.π_restrict_assoc, e, ← Category.assoc _ (f n), e,
        Category.assoc, Hat.π_restrict] <;> exact l
    exact ⟨⟨fun n => f n.unop, fun _ _ l => h (leOfHom l.unop)⟩,
      Hat.hom_ext (fun n => (atLimit_π _ _ n).trans (e n))⟩

lemma chart_integral (hf : f.Integral) :
    Chart p f β ↔ ∀ n, Red.map (p.val ^ n) (f.disc hf) = level p n β := by
  rw [Chart, Lat.unitι_adic p _ hf, cancel_mono]
  constructor
  · intro e n
    rw [← cancel_epi (Hat.π p _ n), ← Hat.map_π, ← atLimit_π, e]
  · intro h
    exact Hat.hom_ext (by intro n; simp only [Hat.map_π, atLimit_π, h])

variable {p f β}

lemma Chart.test (h : Chart p f β) : Test z p f β := by
  rw [Test, ← cancel_epi (((z.power p).eval P).map f.domLeft),
    ← Functor.map_comp, Lat.Hom.domLeft_comp, asArrow,
    eval_integral _ _ f.integral_domRight, eval_integral _ _ f.integral_domLeft,
    Ultra.arrow_comp_arrow, Lat.Hom.domLeft_disc, Lat.Hom.domRight_disc]
  congr 1
  exact funext fun i => ((chart_iff_reflect ..).mp h _).symm

end

/-! ## Representation of reductions and convergence of gap -/

open Filter
open scoped ENNReal Topology ERankMetric RankMetric

section

variable (z : Viewport) {P : Probe} {V : z.I → P.RAb} {A : (z.U P).UL}
variable {v : (z.U P).Rep V A} {s t : ∀ i, Subobject (V i)} {S T : Subobject A}

lemma tendsto_gap (h : v.Sub s S) (k : v.Sub t T) :
    Tendsto (fun i => edist (s i) (t i) / z.unit i) z.φ (𝓝 (edist S T)) := by
  rw [edist_dist, dist_eq_dirDist_add, ENNReal.ofReal_add (dirDist_nonneg ..) (dirDist_nonneg ..)]
  simp only [edist_eq_edefect_add, ENNReal.add_div]
  exact (h.tendsto_dirDist k).add (k.tendsto_dirDist h)

end

section

variable (z : Viewport) (p : Nat.Primes)

lemma unit_power (i : z.I) :
    (z.power p).unit i = ENNReal.ofReal (Real.log p.val) * z.m i := by
  change ENNReal.ofReal (Real.log (p.val ^ z.m i : ℕ)) = _
  rw [Nat.cast_pow, Real.log_pow, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, mul_comm]

/-- For a fixed prime, vanishing normalized error means "little-o(depth)". -/
lemma eventually_lt_depth {d : z.I → ℝ≥0∞}
    (h : Tendsto (fun i => d i / (z.power p).unit i) z.φ (𝓝 0))
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ i in z.φ, d i < δ * z.m i := by
  have hp := ENNReal.ofReal_pos.mpr (Real.log_pos (by exact_mod_cast p.prop.one_lt) :
    0 < Real.log p.val)
  filter_upwards [
    (z.power p).high.eventually (eventually_gt_atTop 1),
    h.eventually (gt_mem_nhds (ENNReal.div_pos hδ.ne' ENNReal.ofReal_ne_top :
      0 < δ / ENNReal.ofReal (Real.log p.val)))] with i i1 hi
  have lt := (ENNReal.div_lt_iff (.inl ((z.power p).unit_pos i1).ne')
    (.inl ((z.power p).unit_ne_top i))).mp hi
  rw [unit_power, ← mul_assoc, ENNReal.div_mul_cancel hp.ne' ENNReal.ofReal_ne_top] at lt
  exact lt

end

variable (z : Viewport) {P : Probe} [P.Saturated] {X Y : Lat P}

abbrev rep (X : Lat P) :
    (z.U P).Rep (fun i => Red (z.m i) X.disc) ((z.eval P).obj X) :=
  (z.U P).refl ((z.eval P).obj X)

lemma rep_integral (f : X ⟶ Y) (hf : f.Integral) :
    (z.rep X).Hom (z.rep Y) (fun i => Red.map (z.m i) (f.disc hf)) ((z.eval P).map f) := by
  rw [eval_integral _ _ hf]
  exact (z.U P).hom_arrow ((z.eval P).obj X) ((z.eval P).obj Y) _

lemma rep_left (f : X ⟶ Y) :
    (z.rep f.domLat).Hom (z.rep X) (fun i => Red.map (z.m i) f.left)
      ((z.eval P).map f.domLeft) := by
  simpa only [Lat.Hom.domLeft_disc] using z.rep_integral _ f.integral_domLeft

lemma rep_right (f : X ⟶ Y) :
    (z.rep f.domLat).Hom (z.rep Y) (fun i => Red.map (z.m i) f.right)
      ((z.eval P).map f.domRight) := by
  simpa only [Lat.Hom.domRight_disc] using z.rep_integral _ f.integral_domRight

lemma rep_asArrow (p : Nat.Primes) (β : towerOf p X ⟶ towerOf p Y) :
    ((z.power p).rep X).Hom ((z.power p).rep Y) (fun i => level p (z.m i) β)
      (z.asArrow p β) :=
  ((z.power p).U P).hom_arrow (((z.power p).eval P).obj X) (((z.power p).eval P).obj Y) _

end Viewport
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
