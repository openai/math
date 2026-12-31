module

public import OAI.MathematicalPhysics.NewtonianGravity.One.World
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
public import OAI.MathematicalPhysics.NewtonianGravity.One.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
import OAI.MathematicalPhysics.NewtonianGravity.One.Order
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound

/-!
# Bridges for Paper III

Pass from the quantitative guarantees of Paper III to the qualitative
calculi used in Paper I.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

private lemma cauchy {x y : E} {f : E → F} {r b c : ℝ}
    (h : ABound r f x b) (hr : 0 < r) (hd : ‖y - x‖ * r⁻¹ ≤ 1/2)
    (k : ℕ) (hc : (1 + k * (2 * r⁻¹)) ^ k * b ≤ c) : CBound k f y c := by
  rw [← div_eq_mul_inv, div_le_iff₀ hr, one_div, inv_mul_eq_div, ← dist_eq_norm] at hd
  have hs := half_pos hr
  have hm := h.move ((add_le_add_left hd (r/2)).trans_eq (add_halves r))
  refine ⟨hm.contDiffAt hs, fun j hj => ?_⟩
  refine (hm.norm_iteratedFDeriv_le hs j).trans ((mul_le_mul_of_nonneg_right ?_
    (h.nonneg hr)).trans hc)
  refine (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hs.le) ?_ j).trans
    (pow_le_pow_right₀ ?_ hj)
  · rw [div_eq_mul_inv, inv_div, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
      (by positivity : 0 ≤ 2 * r⁻¹)).trans (le_add_of_nonneg_left zero_le_one)
  · exact le_add_of_nonneg_right (by positivity)

variable {k : ℕ} {l : Filter ι} {a r b w : ι → ℝ} {f : ι → E → F} {x : ι → E}

/-- Local analytic bounds imply tameness in all orders, provided the
buffer isn't too small. -/
lemma Tame.of_abound (hr : ∀ᶠ i in l, 0 < r i)
    (hr' : Moderate l a fun i => (r i)⁻¹)
    (hb : ModLe l a b w)
    (h : ∀ᶠ i in l, ABound (r i) (f i) (x i) (b i)) :
    Tame k l a x f w := by
  have hm := ((Moderate.const 1).add ((Moderate.const (k:ℝ)).mul
    ((Moderate.const 2).mul hr'))).pow k
  have bound : ModLe l a (fun i => (1 + k * (2 * (r i)⁻¹)) ^ k * b i) w := by
    apply ModLe.trans _ hb
    exact .of_le_mul hm.norm (Eventually.of_forall fun _ => le_of_eq (norm_mul ..))
  obtain ⟨n,hn⟩ := bound
  have ht : Tendsto (fun p => ‖p.2 - x p.1‖ * (r p.1)⁻¹) (micro l a x) (nhds 0) :=
    (tiny_micro.norm.mul (hr'.comp_tendsto micro_fst)).tendsto
  refine ⟨⟨n,?_⟩⟩
  filter_upwards [micro_fst.eventually hr, micro_fst.eventually h, micro_fst.eventually hn,
    ht.eventually (ge_mem_nhds (half_pos zero_lt_one))] with p hr h hn hd
  exact cauchy h hr hd k ((le_abs_self _).trans hn)

end OAI.MathematicalPhysics.NewtonianGravity.One

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Here

open Filter NC Three

/-!
### Predictor bridge

Application of a III `Predict` guarantee in the context of Paper I.

Three bookkeeping issues:

* the rates and precisions as a function of the knobs;
* changing size between neighboring encounters;
* selecting algorithms according to some outer finite choice (e.g. site).

The last two are handled using general techniques bundled with
Paper III's prediction calculus.
-/

variable {P : Problem} {α A E F : Type} [Encode A] {S : Late P.Outer α} {q : α → P.Query}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  {x : α → E} {w : α → A} {y : α → F}

private theorem decay {i j : ℕ} (h : i < j) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in hierarchy, k.lo j ≤ r * k.lo i := by
  refine (hierarchy_split j).mpr (Eventually.of_forall fun k => ?_)
  simp only [Knobs.lo_eq_inv, Knobs.hi, Knobs.hiq, hybrid_ge le_rfl, hybrid_lt h]
  exact (tendsto_inv_atTop_zero.comp (tendsto_knob_hi j)).eventually
    (ge_mem_nhds (mul_pos hr (inv_pos.mpr (k.hi_pos i))))

private theorem gated (r p d : ℝ) (R : ℕ → A → E → F → Prop) :
    Predict r p d (fun n w x y => Predict r p d R ∧ R n w x y) := by
  by_cases h : Predict r p d R
  · exact h.restrict (Eventually.of_forall fun _ _ _ _ => And.right)
  refine ⟨Eventually.of_forall (fun _ _ _ _ hv => (h hv.1).elim), ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ hv
  exact ⟨_, Runs.const [], hv.mono fun _ h' => (h h'.1).elim⟩

private lemma feed' (h : Here S q)
    (R : P.Outer → ℕ → A → E → F → Prop) {i : ℕ} (hi : 19000 < i)
    (hn : Free S (fun a => (q a).n))
    (hw : Free S w) (hx : Cheap S x)
    (hv : ∀ᶠ a in S.l,
      Predict ((q a).k.lo i) ((q a).k.hi i) 100 (R (q a).o) ∧
      R (q a).o (q a).n (w a) (x a) (y a)) :
    Cheap S y := by
  have hk := P.outer_k.mono_left h.outer
  refine cheap_of_predict_resize
    (Eventually.of_forall fun o => gated (o.k.lo i) (o.k.hi i) 100 (R o))
    (fun r hr => ?_) ((tendsto_knob_hi i).comp hk) hn h.size hw hx ?_
  · rw [h.rate]
    exact hk.eventually (decay hi hr)
  · filter_upwards [hv, h.proj] with a ha he
    rw [he]
    exact ha

/-- Use a predictor. The index picks the `Predict` guarantee at design level
(e.g. a different relation at each station). -/
lemma feed (h : Here S q)
    {ι : Type} [Nonempty ι] [Encode ι] {j : α → ι}
    (R : P.Outer → ι → ℕ → A → E → F → Prop) {i : ℕ} (hi : 19000 < i)
    (hn : Free S (fun a => (q a).n))
    (hj : Free S j) (hf : S.FiniteChoices j)
    (hw : Free S w) (hx : Cheap S x)
    (hv : ∀ᶠ a in S.l,
      Predict ((q a).k.lo i) ((q a).k.hi i) 100 (R (q a).o (j a)) ∧
      R (q a).o (j a) (q a).n (w a) (x a) (y a)) :
    Cheap S y := by
  refine Cheap.freeze hj hf (fun u => ?_)
  have e := Late.Ext.on S {a | j a = u (S.proj a)}
  refine (h.lift e).feed' (fun o => R o (u o)) hi (hn.lift e) (hw.lift e) (hx.lift e) ?_
  filter_upwards [e.tendsto.eventually hv, e.tendsto.eventually h.proj, Late.mem_on]
    with a hv ho (hj : j _ = _)
  exact hj.trans (congrArg u ho) ▸ hv

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Here
