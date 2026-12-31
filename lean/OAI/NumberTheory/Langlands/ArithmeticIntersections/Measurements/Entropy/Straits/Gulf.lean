module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Tilt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

/-!
# Sweep parameters for story boxes

Sharp-story geometry specialized to the chart law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Straits

open Filter Meters Comparison Thin Horiz PF _root_.NumberField
open scoped Topology
open Real (log)

set_option autoImplicit false


/-- Canonical grid. -/
def grid (F : GField) : Grid := ⟨F, RingOfIntegers.basis F⟩

lemma grid_box (F : GField) (n : ℕ+) :
    (grid F).Box (OKMod.rep (K := F) (n := n)) n := by
  intro i
  refine ⟨-((n : ℕ):ℤ) / 2 + 1, fun x => ?_⟩
  change OKMod.coord F x.rep i ∈ Set.Ico _ _
  obtain ⟨l,r⟩ := x.rep_bound i
  rw [Set.mem_Ico]
  omega

def schedule (F : Forecast) : Story.Schedule where
  C K := F.C (grid K)
  nonneg K := F.ge (grid K)
  floor E K := F.floor E (grid K)

variable (F : Forecast) (b : Story.Box) (g : Show) (s : ℕ) (j : Fin b.J)

def base : Job := ⟨b.c.a, b.c.b, b.M, b.T⟩

def aperture (r : Job) (g : Show) (s : ℕ) : Pole → ℝ
  | .plus => r.plus g s
  | .minus => r.minus g s

lemma aperture_box (p) :
    aperture (boxJob b j) g s p = aperture (base b) g s p / b.α j := by
  cases p <;> simp only [aperture, Job.plus, Job.minus, base, boxJob, div_eq_mul_inv] <;> ring

lemma aperture_pos {r : Job} (h : r.Valid) (p) : 0 < aperture r g s p := by
  cases p
  · exact h.plus_pos ..
  · exact h.minus_pos ..


lemma span_iff {r : Job} (h : r.Valid) (p) (x) :
    r.Span g s (p.slice x) x ↔ 1 / aperture r g s p ≤ x := by
  rw [div_le_iff₀' (aperture_pos g s h p)]
  constructor
  · rintro ⟨_,l,u⟩
    cases p
    · exact u
    · simpa [aperture] using l
  · intro hx
    have hx' := pos_of_mul_pos_right (zero_lt_one.trans_le hx) (aperture_pos g s h p).le
    refine ⟨hx'.le, ?_⟩
    have hp := mul_pos (h.plus_pos g s) hx'
    have hm := mul_pos (h.minus_pos g s) hx'
    cases p <;> simp [aperture] at hx ⊢ <;> constructor <;> linarith

def sweep : Sweep where
  E := g.E
  P := ⟨grid b.c.F, b.c.color⟩
  a := b.c.a
  b := b.c.b
  CI := b.CI
  J := b.J
  q := b.c.q
  N := b.c.N
  v j := (boxJob b j).v g s
  M p := 1 / aperture (base b) g s p

lemma arc_half : (sweep b g s).arc / 2 = (base b).width g / scale s := by
  have hp : (Finset.univ : Finset Pole) = {.minus, .plus} := by
    ext p; cases p <;> simp
  simpa [Sweep.arc,hp,sweep,aperture] using (base b).aperture_width g s


section

variable {F b g} {l : Filter ℕ} (hb : b.Valid (schedule F) g.E l)
include hb

lemma base_valid : (base b).Valid :=
  ⟨hb.cube.a_pos,hb.cube.lt,hb.base,hb.duration⟩

lemma job_valid : (boxJob b j).Valid := by
  have ha := alpha_pos b.J j.val
  have hj := hb.cube.dil ha
  exact ⟨hj.a_pos,hj.lt, div_nonneg hb.base ha.le, div_pos hb.duration ha⟩

lemma wedge (p : Pole) (x) :
    x ∈ (sweep b g s).wedge j p ↔ (boxJob b j).Span g s (p.slice x) x := by
  rw [span_iff g s (job_valid j hb), aperture_box, one_div, inv_div]
  change b.α j * (1 / _) ≤ x ↔ _
  rw [← mul_div_assoc,mul_one]

lemma valid : ∀ᶠ s in atTop, (sweep b g s).Valid F := by
  filter_upwards [scale_top.eventually (eventually_ge_atTop (2 * (base b).width g))] with s hs
  refine ⟨g.two,hb.cube.a_pos,hb.cube.lt,hb.cube.width_lt,hb.ci,hb.bins,hb.cube.order,
    b.c.N.2,hb.large,hb.size_le,hb.cube.dvd, ?_, ?_⟩
  · have k := base_valid hb
    have hp := k.plus_pos g s
    have hm := k.minus_pos g s
    have hw := (base b).aperture_width g s
    have hh : (base b).width g / scale s ≤ 1/2 :=
      (div_le_iff₀ (scale_pos s)).mpr (by linarith)
    intro p
    apply (one_le_div (aperture_pos g s k p)).mpr
    cases p <;> simp only [aperture] <;> linarith
  · intro j p x hx
    have hi := (wedge s j hb p x).mp hx
    refine ((job_valid j hb).mark_bound hi).trans ?_
    apply mul_le_mul_of_nonneg_right _ hi.1
    change b.M / b.α j + 4*(b.T / b.α j) ≤ _
    rw [← mul_div_assoc,← add_div]
    exact le_trans (div_le_self (by linarith [hb.base,hb.duration]) (one_le_alpha ..)) hb.parameters

end

/-- Copies normalized per scene after dividing out α². -/
def weight := (Nat.card ((b.copies j).index s) : ℝ) / (2 * scale s ^ 2) / b.α j ^ 2

/-- Uniform majorant, tending to w/J. -/
def share := b.w / b.J + ∑ j, |weight b s j - b.w / b.J|

lemma weight_le : weight b s j ≤ share b s := by
  rw [share,← sub_le_iff_le_add']
  refine (le_abs_self _).trans ?_
  apply Finset.single_le_sum (f := fun j => |weight b s j - b.w / b.J|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

def factor := 2 * scale s ^ 2 * share b s

def cap := factor b s * (b.J * (sweep b g s).target F)

lemma card_le :
    (Nat.card ((b.copies j).index s) : ℝ) ≤ factor b s * b.α j ^ 2 := by
  have h := weight_le b s j
  have ha : 0 < b.α j := alpha_pos ..
  have hs := scale_pos s
  rwa [factor,mul_assoc,← div_le_iff₀' (by positivity),← div_le_iff₀ (by positivity)]

variable {F b g} {l : Filter ℕ}

lemma factor_nonneg (hj : 0 < b.J) : 0 ≤ factor b s := by
  have := weight_le b s ⟨0,hj⟩
  apply mul_nonneg (by positivity)
  apply le_trans _ this
  unfold weight
  positivity


variable (hb : b.Valid (schedule F) g.E l)
include hb

lemma weight_limit : Tendsto (fun s => weight b s j) l (𝓝 (b.w / b.J)) := by
  convert! (hb.rate j).div_const (b.α j ^ 2) using 2
  have ha : 0 < b.α j := alpha_pos ..
  field_simp

lemma share_limit : Tendsto (share b) l (𝓝 (b.w / b.J)) := by
  unfold share
  simpa using
    (tendsto_finsetSum Finset.univ fun j _ => ((weight_limit j hb).sub_const (b.w/b.J)).abs).const_add
      (b.w/b.J)

lemma cap_limit : Tendsto (fun s => cap F b g s / scale s) l
    (𝓝 (g.K / g.J * b.bill (schedule F))) := by
  let p := g.K / g.J * (b.T * b.c.q * b.c.nu *
    (log b.c.N + (schedule F).C b.c.F * b.c.q / b.c.width^2))
  have hj : (0 : ℝ) < b.J := by exact_mod_cast hb.bins
  have h := ((share_limit hb).mul_const (b.J : ℝ)).mul_const p
  rw [div_mul_cancel₀ _ hj.ne', show b.w * p = g.K / g.J * b.bill (schedule F) by
    unfold p Story.Box.bill; ring] at h
  apply h.congr
  intro s
  rw [cap, Sweep.target, arc_half, factor, Job.width]
  have := scale_pos s
  dsimp [p, sweep, base, Sweep.nu, Sweep.W, Sweep.width, schedule, Story.Cube.nu, Story.Cube.width]
  field_simp


open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

variable [VerticalSystem]

theorem bins (ridge : RidgeLaw F) :
    ∀ᶠ s in atTop, ∃ d, (sweep b g s).Good d ∧
      ∀ (V : Desk.Venue), Pricing V → b.c.F ∈ V.fields →
      ∀ P, Selection P → Stocked P (sweep b g s).P →
      ∀ (l : Law P) h, l.MinimalHeight h →
      ∃ x : ∀ j, Suite V P l.rigid ((sweep b g s).req d j),
        ∑ j, (Nat.card ((b.copies j).index s) : ℝ) *
          ((sweep b g s).req d j).charge g.E.card (showings (x j) h) ≤ cap F b g s := by
  filter_upwards [valid hb] with s hs
  obtain ⟨d,hd,t⟩ := ridge _ hs
  refine ⟨d,hd,?_⟩
  intro V price hp P sel ok l h hh
  obtain ⟨x,hlt⟩ := t V hp P sel ok l h hh
  refine ⟨x,le_trans ?_ (mul_le_mul_of_nonneg_left hlt.le (factor_nonneg s hb.bins))⟩
  rw [Sweep.total, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (card_le b s j)
    ((hd j).charge_nonneg g.two (fun i => ?_)
      (fun i => (price.deficit _ _ g.two (hd j) P sel _ (x j) h i).2)
      (by positivity))
  exact div_nonneg (hh.1.nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Cone.arch_pos _).le)

end Straits

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
