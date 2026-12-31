module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.TariffLower
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Price

/-!
# Mixed differences inequality (sw:X2:mixed), ordered disjoint pitch supports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Mixed

open Analysis.Langlands
open Surface Transverse Section.Fam

/-- Compact nonnegative ordered relative pitches (separated at a cut;
zero meet as divisors). -/
structure Ordered (f g : Age G) : Prop where
  left : 0 ≤ f
  right : 0 ≤ g
  closed₁ : f.Compact
  closed₂ : g.Compact
  separate : ∃ a, f.InPitch (Set.Iic a) ∧ g.InPitch (Set.Ici a)
  meet : f ⊓ g = 0

variable (B) {p : Nat.Primes}


/-- Contact density. -/
def touch (f g : Age G) (z : PhasePair G p) : ℝ :=
  ∑ᶠ n, ∑ᶠ m,
    let x := phaseLeg (B.phi p) n z
    let y := phaseLeg (B.phi p) m z
    f x * g y * min (Age.u x) (Age.u y)

def charges (f g : Age G) (p : B.good) : ℝ :=
  ∫ z, touch B f g z ∂legMeasure G p

/-- Thus (by Price.hessian and Surface.cross_rel), also ΔΔ of every twisted
regular intercept dominates contact × rank. -/
def Bound : Prop :=
  ∀ f g, Ordered f g →
    (∀ p, Integrable (touch B f g) (legMeasure G p)) ∧
    Summable (charges B f g) ∧ ∑' p, charges B f g p ≤ B.score.I f g

variable {f g : Age G}

private lemma footprint {a : ℝ} (hf : f.InPitch (Set.Iic a)) (hg : g.InPitch (Set.Ici a))
    (z : PhasePair G p) :
    let s := Real.exp (-a)
    touch B f g z = B.foot z s (B.rel f) * B.foot z s (B.rel g) / s := by
  intro s
  unfold touch
  rw [foot_rel, foot_rel, div_eq_mul_inv, finsum_mul, finsum_mul]
  refine finsum_congr fun n => ?_
  rw [mul_finsum, finsum_mul]
  refine finsum_congr fun m => ?_
  generalize phaseLeg _ n z = x
  generalize phaseLeg _ m z = y
  simp only [rayFactor]
  by_cases hx : x.1.toAdd ≤ a
  · by_cases hy : a ≤ y.1.toAdd
    · have ux : s * Age.u x ≤ 1 := by
        unfold Age.u s; rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
      have uy : 1 ≤ s * Age.u y := by
        unfold Age.u s; rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      have uxy : Age.u x ≤ Age.u y := Real.exp_le_exp.mpr (hx.trans hy)
      rw [min_eq_left uxy, min_eq_right ux, min_eq_left uy]
      have hs : 0 < s := Real.exp_pos _
      field_simp
    · simp [hg y hy]
  · simp [hf x hx]

variable {B} [SecondCountableTopology G] [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]
  {R : Radar F}

theorem bound (jet : R.JetLaws) (adm : F.AdmFacts) (price : Price.Laws F) : Bound B := by
  intro f g h
  obtain ⟨a, hf, hg⟩ := h.separate
  let s := Real.exp (-a)
  have hs : 0 < s := Real.exp_pos _
  let d := B.rel f
  let e := B.rel g
  have d0 : Cap d := .rel h.left h.closed₁
  have e0 : Cap e := .rel h.right h.closed₂
  have int (p) : Integrable (touch B f g) (legMeasure G p) := by
    obtain ⟨C,c⟩ := B.bounded_foot (p := p) hs.le d0.compact
    obtain ⟨D,c'⟩ := B.bounded_foot (p := p) hs.le e0.compact
    rw [show touch B (p := p) f g = _ from funext (footprint B hf hg)]
    refine Integrable.div_const (Integrable.of_bound (((B.aemeasurable_foot s d0.compact).mul
      (B.aemeasurable_foot s e0.compact)).aestronglyMeasurable) (C*D) ?_) _
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (c z) (c' z) (abs_nonneg _) ((abs_nonneg _).trans (c z))
  refine ⟨int, ?_⟩
  have dn {p} (z : PhasePair G p) := B.foot_nonneg z hs.le d0.nonneg
  have en {p} (z : PhasePair G p) := B.foot_nonneg z hs.le e0.nonneg
  have nn : 0 ≤ charges B f g := fun _ => integral_nonneg fun z => by
    rw [footprint B hf hg]
    exact div_nonneg (mul_nonneg (dn z) (en z)) hs.le
  suffices q : ∀ t : Finset _, ∑ p ∈ t, charges B f g p ≤ B.score.I f g by
    have w := summable_of_sum_le nn q
    exact ⟨w, le_of_tendsto' w.hasSum q⟩
  intro t
  have meet : d ⊓ e = 0 := by unfold d e; rw [← InfHomClass.map_inf, h.meet, map_zero]
  have c := F.rr.regular_bot.cell F.rr.regular_top bot_le
  have a0 := adm.free
  have st := stamp_neg_cross (fun x => (adm.twist a0 x).finite) c meet
  have pr := (price _ a0 c).hessian (-(d+e)) d e
  rw [F.basic.rk_top, rk_bot, sub_zero, one_mul, cross_rel, show -(d+e) + d = -e by abel,
    show -(d+e) + e = -d by abel, neg_add_cancel] at pr
  simp only [Price.euler, twist_zero] at pr
  rw [← pr]
  refine (st.collect jet t _ (fun _ => int _) ?_).trans (le_of_eq ?_)
  · intro p
    filter_upwards [jet.contact a0 c d0.nonneg d0.compact p.property,
      jet.contact a0 c e0.nonneg e0.compact p.property] with z u v
    have q := jet.mixed a0 (adm.twist a0 (-d)) (adm.twist a0 (-e)) c p.property hs
      (dn z) (en z) (by rw [add_comm]; exact u hs _) (v hs _)
    rw [F.basic.rk_top,rk_bot,sub_zero,one_mul] at q
    rw [footprint B hf hg]
    exact q.trans ((R.j _ _).anti_right le_sup_left)
  · unfold Model.euler
    ring

end Mixed

end OAI.NumberTheory.Langlands.BlochKato.Sheets
