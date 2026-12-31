module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import Mathlib.SetTheory.Cardinal.Continuum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber

/-!
# Evaluations in towers and returns
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable [EvalMPAPI] {R S T : Arith} {v : R.Place} {w : S.Place} {z : T.Place}

theorem Map.id_eval (e : v.Eval) : (id R).eval v v e = e :=
  Place.Eval.ext fun X _ => (id R).eval_len (id_place v) e X

theorem Map.seq_eval (f : Map R S) (g : Map S T)
    (hf : f.place v = w) (hg : g.place w = z) (e : z.Eval) :
    (f.seq g).eval v z e = f.eval v w (g.eval w z e) := by
  apply Place.Eval.ext
  intro X _
  rw [eval_len _ (f.seq_place_eq g hf hg), f.eval_len hf, g.eval_len hg]
  rfl

namespace ReturnFilter

open Cardinal Filter

variable {f : Map R S} {θ} (F : ReturnFilter f θ)

/-- Return fixes any continuous reading of evaluations into a metrizable space. -/
theorem back_eval (large : 𝔠 < θ) (hf : f.place v = w)
    {A : Type*} [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A]
    {h : v.Eval → A} (hh : Continuous h) :
    ∀ᶠ r in F.l, ∀ e, h (f.eval v w (r.eval w v e)) = h e := by
  obtain ⟨xs, count, local', fix⟩ := v.exists_countable_eval hh
  have := count.to_subtype
  have all : ∀ᶠ r in F.l, ∀ X : xs, (r.backC X.1).IsIso :=
    (eventually_cardinal_forall
      (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans large))).mpr
      fun X => F.isoC X.1
  filter_upwards [F.place_eq hf large, all] with r hr hback e
  refine fix _ _ fun X hX => ?_
  rw [f.eval_len hf, Map.eval_len _ hr]
  exact e.len_iso_aux (local' X hX) (hback ⟨X,hX⟩).iso

end ReturnFilter

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
