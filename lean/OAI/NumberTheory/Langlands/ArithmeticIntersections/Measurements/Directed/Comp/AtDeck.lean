module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Settle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Upper

/-! Convexity, homogeneity, coloring of prices at a single deck. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

open Filter
open scoped Ac NNReal
open Tensor (Format)

theorem le_test {x y : WithBot ℝ} (h : ∀ z : ℝ, y ≤ ↑z → x ≤ ↑z) : x ≤ y := by
  by_contra! hg
  obtain ⟨z, h₁, h₂⟩ := WithBot.lt_iff_exists_coe_btwn.mp hg
  exact h₂.not_ge (h z h₁.le)

theorem eq_test {x y : WithBot ℝ} (h : ∀ z : ℝ, x ≤ ↑z ↔ y ≤ ↑z) : x = y :=
  le_antisymm (le_test fun z => (h z).mpr) (le_test fun z => (h z).mp)

theorem scale_test {r : ℝ} (hr : 0 < r) {x y : WithBot ℝ}
    (h : ∀ z : ℝ, x ≤ ↑z ↔ y ≤ ↑(r*z)) : y = ↑r * x := by
  apply eq_test
  intro w
  obtain ⟨z, rfl⟩ : ∃ z, w = r*z := ⟨_, (mul_div_cancel₀ _ hr.ne').symm⟩
  rw [← h]
  cases x with
  | bot =>
    rw [WithBot.mul_bot (by exact_mod_cast hr.ne')]
    simp
  | coe x => rw [← WithBot.coe_mul, WithBot.coe_le_coe, WithBot.coe_le_coe,
      mul_le_mul_iff_right₀ hr]

variable {C : Ac.{0}} [Tensor C]
  {I P Q S L H N : Type}
variable {t : Timer I} {k : Kit C} [QLinear C] [BatchAPI]
  {R : Ledger I (RayStar N)}
  {b : Deck I C (RayStar N)} {p : Price C (RayStar N)}

theorem colorless (hR : R.Certified t) (hp : Issuance R k b p) (h : b.Paintless t k) :
    p.score.Colorless k.good := by
  constructor
  intro A B L _ F σ f hf
  let s := home (RayStar N) A B id
  let s' := home (RayStar N) A B (fun _ => 0)
  have r₁ : s.Runs A B f := hf.runs
  have r₂ : s'.Runs A B f := home_runs _ hf.runs _
  rw [← value_paint, ← value_home p A B]
  symm
  apply eq_test
  intro z
  constructor
  · intro hz
    by_contra! he
    obtain ⟨v, hv, low⟩ := capture hR hp hf.source hf.target r₂ hf.scores he
      (Set.finite_singleton s) zero_lt_one
    exact low.ne' ((h.paint hv.safe s.across _).mp
      (hv.pay hp hf.source hf.target (s := s) rfl r₁ hf.scores hz))
  · intro hz
    by_contra! he
    obtain ⟨v, hv, low⟩ := capture hR hp hf.source hf.target r₁ hf.scores he
      (Set.finite_singleton s') zero_lt_one
    exact low.ne' ((h.paint hv.safe s.across _).mpr
      (hv.pay hp hf.source hf.target (s := s') rfl r₂ hf.scores hz))

omit [QLinear C] [BatchAPI] in
theorem Ticket.quote_scale (v : Ticket C I P Q S L) (r m z : ℝ) (σ : L → ℝ) (times) :
    v.quote (r*m) (r*z) (r • σ) (r • times) = r * v.quote m z σ times := by
  rw [quote, map_smul, map_smul, smul_eq_mul, smul_eq_mul, quote]
  ring

theorem homogeneous (hR : R.Certified t) (hp : Issuance R k b p) (h : b.Radial t k) :
    p.score.Homogeneous k.good := by
  constructor
  intro A B L _ F σ f hf r hr
  have hr' : 0 < (r : ℝ) := hr
  let s := home (RayStar N) A B id
  let s' : Seating A.pos B.pos (Book N) (RayStar N) :=
    ⟨(r : ℝ) • s.times, RayStar.dilate r ∘ s.across, (r * ·)⟩
  have r₁ : s.Runs A B f := hf.runs
  have r₂ : s'.Runs A B f := by
    intro i
    have u := (hf.runs i).scale r
    unfold Ports.scale Ports.mapTime Ports.mapColor at u
    rw [Ports.vectors_eq, Ports.vectors_eq, Ports.vectors_eq, Ports.vectors_eq] at u
    exact u
  have hs : F.LocalSum ((r : ℝ) • σ) := hf.scores.mul _
  rw [← value_home p A B]
  unfold Ports.scale Ports.mapTime Ports.mapColor
  rw [Ports.vectors_eq, Ports.vectors_eq, Ports.vectors_eq, Ports.vectors_eq]
  change value p A B F f s' ((r : ℝ) • σ) = ↑(r : ℝ) * value p A B F f s σ
  apply scale_test hr'
  intro z
  constructor
  · intro hz
    by_contra! he
    obtain ⟨v, hv, low⟩ := capture hR hp hf.source hf.target r₂ hs he
      (Set.finite_singleton s) (mul_pos hr' zero_lt_one)
    rw [v.quote_scale (r : ℝ) 1 z σ s.times] at low
    exact low.ne' ((h.scale hv.safe r hr s.across _).mp
      (hv.pay hp hf.source hf.target (s := s) rfl r₁ hf.scores hz))
  · intro hz
    by_contra! he
    obtain ⟨v, hv, low⟩ := capture hR hp hf.source hf.target r₁ hf.scores he
      (Set.finite_singleton s') (inv_pos.mpr hr')
    apply low.ne'
    apply (h.scale hv.safe r hr s.across _).mpr
    rw [← v.quote_scale, mul_inv_cancel₀ hr'.ne']
    exact hv.pay hp hf.source hf.target (s := s') rfl r₂ hs hz

omit [BatchAPI] [QLinear C] in
theorem center {ι : Type} [Fintype ι] (v : Ticket C I P Q S L)
    (w : ι → ℝ) (x : ι → Config P Q S L) (u : ι → ℝ) (z)
    (h : z = ∑ i, w i • x i) (hw : ∑ i, w i = 1) :
    (horiz z.layout, v.quote 1 (∑ i, w i * u i) z.score (times z.layout)) =
      ∑ i, w i • (horiz (x i).layout, v.quote 1 (u i) (x i).score (times (x i).layout)) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    change horiz (layout z) = _
    simp only [h, map_sum, map_smul]
    rfl
  rw [Prod.snd_sum]
  nth_rw 1 [← hw]
  change v.quote (∑ i, w i) (∑ i, w i * u i) (scores z) (times (layout z)) =
      ∑ i, w i * v.quote 1 (u i) (scores (x i)) (times (layout (x i)))
  simp only [Ticket.quote, h, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

-- Generic BookLaw once width supplied.

open Classical in
theorem book (hR : R.Certified t) (hp : Issuance R k b p) (h : b.Joint t k)
    (hw1 : ∀ (a : Apt N) (s : Finset Plane), p.width (s.image a.site) = Tensor.meanWidth s)
    (hw2 : ∀ x y, p.width {x, y} = Book.distE x y) :
    p.score.BookLaw k.good where
  toLaw := hp.score.law
  width_apt := hw1
  width_pair := hw2
  joint := by
    intro A B ha hb S L ι _ _ F a f w x z hw hw1 hz hs hx hr
    let := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype] at hw1 hz ⊢
    have hsz : F.LocalSum (scores z) := by
      simp only [hz, map_sum, map_smul]
      generalize (Finset.univ : Finset ι) = s
      induction s using Finset.induction with
      | empty => rw [Finset.sum_empty]; exact .const _
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact ((hs i).mul _).add ih
    apply le_sum hw
    intro u hu
    by_contra! hg
    let loc (i) := seat a id (x i)
    rw [← value_seat] at hg
    obtain ⟨v, hv, low⟩ := capture hR hp ha hb (seat_runs a hr id) hsz hg
      (Set.finite_range loc) zero_lt_one

    apply low.ne'
    change (horiz z.layout, v.quote 1 (∑ i, w i * u i) z.score (times z.layout)) ∈
      {q : (S → ℝ) × ℝ | b.row v.src v.tgt v.run id a q.1 q.2 = 0}
    rw [center v w x u z hz hw1]
    apply (h.convex hv.safe a).sum_mem (fun i _ => hw i) hw1
    intro i _
    exact hv.pay hp ha hb (Set.mem_range_self i) (seat_runs a (hx i) id) (hs i) (hu i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp
