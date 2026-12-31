module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusPath
public import OAI.NumberTheory.Langlands.FundamentalCurve.Focus.FocusCheap

/-!
# Arithmetic opening of the intrinsic path

Main lower-bound module of the focus argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Path

open ArithmeticIntersections Arith Filter _root_.MeasureTheory Topology
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {ι : Type}
variable {R : Arith} {F : TFun C R.B}

/-- Horizontal wires are neutral; the path witnesses are clear at
this realization; rational lenses shrinking on the vertical axis
(the Cheap conclusion of FocusCheap). -/
structure Realized (P : Path S T ι) (f : S.Emb (R.wireOver F)) : Prop where
  neutral (X) : Bundle.Neutral (F X)
  clear {X} {x : S.pred X} : P.H.mem x → Bundle.Clear (F X) (f x)
  pos : 0 < P.r
  wide (u : NNReal) : S.mass (T u) = P.r * u
  ne {u} : 0 < u → (P.focus u).NeBot
  cheap {u : NNReal} (hu : 0 < u) {ε} (he : 0 < ε) :
    ∀ᶠ i in P.focus u, ∃ ν, Cheap u P.r ν ε (F (T u)) (f (P.k u i))

variable {P : Path S T ι} {f : S.Emb (R.wireOver F)}

theorem Realized.frames (h : P.Realized f) :
    ∀ᶠ u in atTop, ∀ᶠ i in P.focus u, Frame f (P.k u i) := by
  filter_upwards [eventually_gt_atTop 0] with u hu
  filter_upwards [h.cheap hu zero_lt_one] with i hi
  obtain ⟨ν,b⟩ := hi
  obtain ⟨j,_⟩ := b.frame h.pos
  exact j

variable [RankQuotients.{0}] [R.TraceKit] [R.Compatible] [DeviationAPI]
    {v : R.Place} {s : Specialization v} [s.Good]

theorem Realized.open_path (h : P.Realized f)
    {d : v.Eval → ℝ} (i : Integrable d (law v)) (hd : ∀ e, 0 ≤ d e)
    (good : ∀ e, (WinRead.chamber e s f (d e)).Good (d e))
    (lights : ∀ e, (WinRead.chamber e s f (d e)).Lights P.H) :
    P.Open (law v) (fun e => WinRead.chamber e s f (d e)) d where
  i := i
  hd := hd
  good := good
  lenses := by
    filter_upwards [h.frames] with u hu
    filter_upwards [hu] with t j using fun e => j.lens (good e)
  safe w := {
    r_pos := h.pos
    ne := by
      constructor
      intro hbot
      obtain ⟨u,hu,b⟩ := ((eventually_gt_atTop 0).and
        (eventually_rolls.mp (Filter.empty_mem_iff_bot.mpr hbot))).exists
      have := h.ne hu
      exact b.exists.choose_spec
    sound := by
      rw [eventually_rolls]
      filter_upwards [h.frames] with u hu
      filter_upwards [hu] with t j using j.sound good lights _
    lower := by
      intro X ε he
      rw [eventually_rolls]
      have up : Tendsto (fun u : NNReal => (u:ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
      have down := tendsto_inv_atTop_zero.comp up
      have tail := (tendsto_held i).comp (up.atTop_div_const v.weight_pos)
      have err := (down.add ((tail.const_sub (∫ e, d e ∂law v)).const_mul P.r)).const_mul
        (S.mass X)
      rw [sub_self, mul_zero, add_zero, mul_zero] at err
      filter_upwards [eventually_gt_atTop 0, err.eventually (ge_mem_nhds he)] with u hu err
      filter_upwards [h.cheap hu (inv_pos.mpr (NNReal.coe_pos.mpr hu))] with t b
      obtain ⟨ν,b⟩ := b
      obtain ⟨j,hp,hν⟩ := b.frame h.pos
      have herr := (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (S.mass_nonneg X)).trans err
      change Roll.Lower _ _ P.r _ (P.r * (w - _) * _) _
      rw [mul_sub, ← h.wide]
      exact j.lower (h.neutral _) (fun _ => h.clear) i hd good
        u.coe_nonneg (h.wide u) b.pos hν herr _
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Path
