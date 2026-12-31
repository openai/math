module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.EyeExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic

/-!
# Operations on the maximum observations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ}

namespace EyeLaws

variable {X Y : R.C} {S : Sb X} {U : Sb ((k.T w).obj ⊗ₒ X)}

variable (l : k.EyeLaws F w)
include l

theorem obs (hx : NeutralObj X) (S : Sb X) : k.Obs F w S (k.eye F w S) :=
  (l.greatest hx S).1

theorem neutral (hx : NeutralObj X) (S : Sb X) : NeutralObj (k.eye F w S).obj :=
  (l.obs hx S).neutral

theorem le_eye (h : k.Obs F w S U) : U ≤ k.eye F w S :=
  (l.greatest h.ambient S).2 h

theorem mono (hx : NeutralObj X) : Monotone (k.eye F w (X := X)) :=
  fun _ _ h ↦ l.le_eye ((l.obs hx _).mono h)

theorem perfect_of_ge (h : k.Obs F w S U) (hr : k.mult * R.capacity w S.obj ≤ R.rk U.obj) :
    k.Perfect F w S :=
  (l.bound h.ambient S).antisymm (hr.trans (R.rk_mono (l.le_eye h)))

theorem eye_eq_of_ge (h : k.Obs F w S U) (hr : k.mult * R.capacity w S.obj ≤ R.rk U.obj) :
    k.eye F w S = U :=
  (R.eq_of_le_of_deg (l.le_eye h)
    ((R.rk_mono (l.le_eye h)).antisymm ((l.bound h.ambient S).trans hr))
    (by rw [(l.neutral h.ambient S).deg, h.neutral.deg])).symm

theorem eye_bot [R.Coherent] (hx : NeutralObj X) : k.eye F w (⊥ : Sb X) = ⊥ := by
  apply l.eye_eq_of_ge (Obs.bot l.tape hx)
  have hz : (0 : Mor 0 X).Monic := fun _ _ _ ↦ Subsingleton.elim ..
  let e := (⊥ : Sb X).incl_monic.iso hz (by simp)
  rw [R.capacity_iso _ e, R.capacity_zero, mul_zero]
  exact R.rk_nonneg _

variable [R.NeutralTensor]

theorem eye_top (hx : NeutralObj X) : k.eye F w (⊤ : Sb X) = ⊤ :=
  top_unique (l.le_eye (Obs.top l.tape hx))

theorem eye_inf (hx : NeutralObj X) (S T : Sb X) :
    k.eye F w (S ⊓ T) = k.eye F w S ⊓ k.eye F w T :=
  (le_inf (l.mono hx inf_le_left) (l.mono hx inf_le_right)).antisymm
    (l.le_eye ((l.obs hx S).inf (l.obs hx T)))

theorem eye_pull (hx : NeutralObj X) (hy : NeutralObj Y)
    (f : Mor X Y) (T : Sb Y) :
    k.eye F w (f.pull T) = ((k.T w).obj ◁ₐ f).pull (k.eye F w T) := by
  refine le_antisymm ?_ (l.le_eye ((l.obs hy T).pull hx f))
  rw [← Mor.push_le_iff]
  exact l.le_eye (((l.obs hx _).push hy f).mono (by rw [Mor.push_le_iff]))

theorem eye_tRight_le (hx : NeutralObj X) (hy : NeutralObj Y) (S : Sb X) :
    (tAssoc _ _ _).hom.push ((tRight Y).sub (k.eye F w S)) ≤
      k.eye F w ((tRight Y).sub S) :=
  l.le_eye ((l.obs hx S).tRight hy)

theorem eye_of_neutral [R.Coherent] (hx : NeutralObj X) (hn : NeutralObj S.obj) :
    k.eye F w S = (tLeft (k.T w).obj).sub S := by
  have h := hx.quot S hn.deg
  have b := l.eye_pull hx h S.proj ⊥
  rw [l.eye_bot h, Mor.pull_bot, Sb.ker_proj, Mor.pull_bot] at b
  exact b.trans (R.exact_left (k.T w).obj S.short).exact.range.symm

end EyeLaws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
