module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Incline
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GapTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable (T : Tape A) {a : ℝ}

/-- Length of the image at a depth after evaluating on a profile. -/
def noise (d : Depth A) (U : Cut (T.obj a)) (p : Profile) : ℝ :=
  dgap ((sat U).push (T.eval a p)) (d.down _)

/-- The pin test. -/
structure Silent (F : Level) (d : Depth A) (U : Cut (T.obj a)) : Prop where
  clear : Clear U
  test (J : Concert F) : ∀ ε > 0, ∀ᶠ n in atTop, T.noise d U (J.beat n) ≤ ε * J.m n

variable {T} {d : Depth A} {U : Cut (T.obj a)}

lemma bleed_cyl_iff [T.Base] (c : Clear U) {p : Profile} {e : ℝ} (X : A.C) [Neutral X] :
    T.Bleed (cylL U X) (d.down X) p e ↔ T.noise d U p * mass X ≤ e := by
  rw [Bleed, cylL, c.rational.sat_tensor_top, Subobject.push_tensor_whiskerRight,
    tensor_down, gapLE_iff (by simp), ← down_tensor, dgap_tensor_top (by simp)]
  rfl

lemma Silent.cyl [T.Base] (h : T.Silent F d U) (X : A.C) [Neutral X] :
    T.Reads F (cylL U X) (d.down X) := by
  refine ⟨h.clear.tensor (clear_top _), fun J ε hε ↦ ?_⟩
  have m := mass_nonneg X
  filter_upwards [h.test J (ε/(mass X+1)) (by positivity)] with n hn
  rw [bleed_cyl_iff h.clear]
  apply (mul_le_mul_of_nonneg_right hn m).trans
  rw [mul_right_comm]
  gcongr
  · exact (J.pos n).le
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

variable [Shifts A] [H.Good A] [T.Good]

private lemma amp_gap [Neutral X] (J : Concert F) {n : ℕ} (h : J.m n < a)
    (V : Cut (T.obj a ⊗ X)) (d : Depth A) (e : ℝ) :
    T.Bleed V (d.down X) (J.beat n) e ↔
      d.gap (sat V) (sat (T.wall a (J.beat n) X)) ≤ e := by
  have : Epi (T.eval a (J.beat n)) := by
    have := J.iso T h
    unfold eval; infer_instance
  rw [Bleed, tensor_down, gapLE_push_iff, ← d.push_down_of_epi (T.eval a (J.beat n) ▷ X),
    Subobject.pull_push, ← Subobject.pull_bot]
  have := (rational_bot _).sat_pull (T.eval a (J.beat n) ▷ X)
  rw [pull_eval_bot (J.echo T _), sat_bot] at this
  rw [← this, Depth.gapLE_sup_down, wall]

variable {v : Place F} {s : ℝ}

lemma stage_uniform [T.Detection] (hs : 0 < s) (J : Concert F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : ℝ, J.m n < a → ∀ U : Cut (T.obj a ⊗ T.obj 1),
      Anchored F (A.shiftAt F v s) U →
      T.Bleed U ((A.shiftAt F v s).down _) (J.beat n) (ε * J.m n) := by
  obtain ⟨δ,hδ,k⟩ := T.stage v hs hε
  filter_upwards [J.within hδ] with n hn a ha U h
  rw [amp_gap J ha]
  have i : Inc F a 0 (J.beat n) := ⟨.zero, ⟨J.regular n,ha⟩, (J.regular n).nonneg⟩
  specialize k 1 i (by rwa [sub_zero]) h
  rw [wind_one, wall_zero, inf_top_eq, TimeType.one_R, mul_one, sub_zero] at k
  exact k

lemma Anchored.reads [T.Detection] {l : Cut (T.obj a ⊗ T.obj 1)}
    (h : Anchored F (A.shiftAt F v s) l) (hs : 0 < s) (ha : 0 < a) :
    T.Reads F l ((A.shiftAt F v s).down _) := by
  refine ⟨h.clear, fun J ε hε ↦ ?_⟩
  filter_upwards [stage_uniform (T := T) (v := v) hs J hε, J.tendsto.eventually (gt_mem_nhds ha)]
    with n hn kn
  exact hn a kn l h

lemma off_place_eventually (v : Place F) :
    ∀ᶠ r : Nat.Primes in cofinite, v.below ℚ ≠ .finite r := by
  rw [eventually_cofinite]
  simp only [not_not, ne_eq]
  exact Set.Subsingleton.finite (fun _ hx _ hy ↦ Place.finite.inj
    ((show v.below ℚ = _ from hx).symm.trans hy))

lemma off_place (A : Arith) [Shifts A] {r : Nat.Primes}
    (h : v.below ℚ ≠ .finite r) (s t : ℝ) :
    (A.shiftAt F v s).Coprm (A.shiftP r t) :=
  (A.shiftBase_coprm h s t).of_le_left (A.shiftAt_le_shiftBase F v s)

lemma Anchored.greatest [T.Detection] {l : Cut (T.obj a ⊗ T.obj 1)}
    (h : Anchored F (A.shiftAt F v s) l) (hs : 0 < s) (ha : 0 < a) :
    IsGreatest {U | T.Reads F U ((A.shiftAt F v s).down _)} l := by
  obtain ⟨r,hr⟩ := (off_place_eventually v).exists
  apply (h.reads hs ha).ceiling_greatest r (off_place A hr s)
  simpa [mass_obj, wall_zero] using h.rank (show Safe F a 0 from ⟨.zero, by simpa⟩)

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
