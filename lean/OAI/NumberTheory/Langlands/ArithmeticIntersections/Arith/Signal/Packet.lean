module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal.Table
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price.Catch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Sparse
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique

/-!
# Stable pole facts on a signal
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal

open  ArithmeticIntersections ArithmeticIntersections FundamentalCurve FundamentalCurve Forms Trop CategoryTheory Filter Topology
open scoped Ac Ac

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}
open Trop.System

private lemma step_limit {L : Type*} [Lattice L] [Nonempty L] (w : LatticeData k A L)
    (a : A) (H : L) :
    Tendsto (fun n : ℕ => w.gain (pencil k (a^n)) H / n) atTop
      (𝓝 (w.low (pencil k a))) := by
  let f : Bool → A := fun i => if i then a else 1
  have h : Ideal.span (Set.range f) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨false, rfl⟩) isUnit_one
  have hp : pencil k a = System.of_tuple k f h := by
    apply System.sub_injective
    simp [f]
  rw [hp]
  refine (w.tendsto_gain_tuple f h H).congr fun n => ?_
  congr 2
  apply System.sub_injective
  simp [f]

private lemma approx {L : Type*} [Lattice L] [Nonempty L] (w : LatticeData k A L)
    {ι : Type} [Fintype ι] (X : ι → System k A) (ε : ℝ) (hε : 0 < ε) :
    ∃ H, ∀ i, w.gain (X i) H < w.low (X i) + ε := by
  classical
  let Y := ∏ i, X i
  obtain ⟨H, h⟩ : ∃ H, w.gain Y H < w.low Y + ε := by
    by_contra! he
    exact (lt_add_of_pos_right _ hε).not_ge (w.le_low he)
  refine ⟨H, fun i => ?_⟩
  let Z := ∏ j ∈ Finset.univ.erase i, X j
  rw [show Y = Z * X i from (Finset.prod_erase_mul _ X (Finset.mem_univ i)).symm,
    w.gain_mul, w.low_mul, add_assoc] at h
  exact lt_of_add_lt_add_left ((add_le_add_left (w.low_le Z _) _).trans_lt h)

/-- Package of prices and simultaneous approximations. -/
public structure Packet (x : Signal s A) (a : Price k A) : Prop where
  market : x.Market a
  gains : x.Gains a
  lower (u : Aˣ) (L : x.carrier.Chart) :
    x.rank * a (pair k u.val) ≤ fee (x.hom u) L
  upper {ι : Type} [Fintype ι] (u : ι → Aˣ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : x.carrier.Chart, ∀ i, fee (x.hom (u i)) L < x.rank * a (pair k (u i).val) + ε

variable {x : Signal s A}

public theorem Packet.unique (hx : x.Good) {a b : Price k A} (p : Packet x a)
    (h : Market x b) : b = a :=
  Price.ext (p.gains.many.unique b a (fun u =>
    mul_left_cancel₀ hx.pos.ne' <| tendsto_nhds_unique
      (h u x.carrier.form.base) (p.market u x.carrier.form.base)))

public theorem packet (hx : x.Good) (hi : x.Inversive)
    (pm : x.meter.Priced) {ℓ : R.TorsionLength} (t : ℓ.FullTariff) :
    x.Packet ((Reading.fixed x.act).price x.meter) := by
  let := pm.regular
  let := pm.carries
  let := pm.regular.uncountable
  have hr := Reading.ok_fixed hx.rat
  have many := hr.manyUnits_of_saturated hr (fun b h _ => hi b (h 0))
  have co d (b : Fin d → A) (hb : Ideal.span (Set.range b) = ⊤) :
      Set.Countable {c : k | ¬ IsUnit (∑ i, c ^ i.val • b i)} := by
    apply (hr.primitive d b hb).mono
    exact fun _ h hu => h (hi _ (hu 0))
  let a := (Reading.fixed x.act).price x.meter
  have on : x.carrier.form.On x.act := ⟨hx.rat, many⟩
  let w := on.lat t.toTariff
  have eq D : a D = w.alpha D := by
    rw [show a D = _ from hr.price_eq D, on.beta_fixed t.toTariff hr]
    intro b
    unfold Form.fee
    rw [t.full]; rfl
  have ha (X : System k A) : a X.term = w.low X := (eq _).trans (w.alpha_term X)

  have binds X L M : x.Integral X L M ↔ X.sub ≤ w.binds L M := by
    rw [show w.binds L M = _ from on.binds _ L M]
    exact ⟨fun h b => h b, fun h _ hb => h hb⟩
  have gains : x.Gains a := by
    refine ⟨many, fun X L => ⟨w.act X L, (binds ..).mpr (w.act_binds ..),
      fun N h => (w.act_le ..).mpr ((binds ..).mp h)⟩, ?_, a.catch_pencil co⟩
    intro X L M h
    have le := w.alpha_le ((binds ..).mp h)
    rw [on.full_deg t M, on.full_deg t L, ← sub_div, sub_sub_sub_cancel_right] at le
    rw [eq]
    exact (le_div_iff₀' hx.pos).mp le
  have pen b : a (pair k b) = w.low (pencil k b) := by rw [← ha, term_pencil]
  have ft (u : Aˣ) L : fee (X := x.carrier) (x.hom u) L =
      x.rank * w.gain (pencil k u.val) L := by
    rw [LatticeData.gain, w.act_pencil, ← LatticeData.δ, on.delta_perm t.toTariff, t.full]
    exact (mul_div_cancel₀ _ hx.pos.ne').symm
  change Packet x a
  refine ⟨?_, gains, ?_, ?_⟩
  · intro u L
    rw [pen]
    refine ((step_limit w u.val L).const_mul x.rank).congr fun n => ?_
    rw [← hom_pow, ← Units.val_pow_eq_pow_val, ft, mul_div_assoc]
  · intro u L
    rw [pen, ft]
    exact mul_le_mul_of_nonneg_left (w.low_le ..) hx.pos.le

  · intro ι _ u ε he
    obtain ⟨L, h⟩ := approx w (fun i => pencil k (u i).val) _ (div_pos he hx.pos)
    refine ⟨L, fun i => ?_⟩
    rw [ft, pen]
    have hu := mul_lt_mul_of_pos_left (h i) hx.pos
    rwa [mul_add, mul_div_cancel₀ _ hx.pos.ne'] at hu

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal
