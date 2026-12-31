module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Arena.ArenaEigen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TrackTrace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Seeds
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixFrob
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Images

/-!
# Natural action on middle cycles

Base change of correspondences gives naturality for normalized rotation
because of the half-weight factor in `Images.assign_baseF`.
This handles cyc:naturality.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)]
  {θ : Equiv.Perm E}

universe u

open Arena

section
variable {S : Arena.{u} p k n E θ} (law : S.Law)

include law

lemma middle_law : S.middle.Law where
  rotate_nil _ x := S.out_inj <| by
    rw [S.out_rotate, wordDim_nil, tate_zero, one_smul]
    exact (law.rotating.rotate_nil _ _).trans (S.out_transfer _ _).symm
  rotate_append _ _ _ x := S.out_inj <| by
    simp only [S.out_rotate, S.out_transfer, map_smul]
    rw [law.rotating.rotate_append, wordDim_append, tate_add, mul_smul]

lemma act_mid {α : Corr p k A B} {x} (ha : IsMid α) (hx : x ∈ S.mid A) :
    S.act α x ∈ S.mid B := by
  rcases isMid_iff.mp ha with rfl | ⟨i, hi, ha'⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  rcases mem_centerPart.mp hx with rfl | ⟨j, hj, hx'⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  apply mem_centerPart.mpr
  exact Or.inr ⟨_, by omega, law.grade ha' hx'⟩

omit law in
lemma act_smul (q : ℚ) (α : Corr p k A B) :
    S.act (q • α) = (q : ℂ) • S.act α := by
  let : Module ℚ (S.space A →ₗ[ℂ] S.space B) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  exact map_rat_smul (S.act) q α

variable [CorrMatrix p k n E]

def arg : Mat A B ℚ →+ S.middle.space A →ₗ[ℂ] S.middle.space B where
  toFun f := (S.act (assign p k f)).restrict (fun _ => act_mid law (isMid_assign f))
  map_zero' := by
    apply LinearMap.ext; intro x; apply S.out_inj
    change S.act (assign p k 0) (S.out x) = 0
    rw [map_zero, map_zero]; rfl
  map_add' f g := by
    apply LinearMap.ext; intro x; apply S.out_inj
    change S.act (assign p k (f + g)) (S.out x) = _
    rw [map_add, map_add]; rfl

lemma out_arg (f : Mat A B ℚ) (x) :
    S.out (arg law f x) = S.act (assign p k f) (S.out x) := rfl

variable [ChainOrientation p k n E] [CorrMatrixLaws p k n E] [CorrMatrixFrob p k n E]
  (images : Images p k n E)
include images

lemma arg_rotate {f : Mat A A' ℚ} {g : Mat B B' ℚ}
    (hf : Intertwines (qmap ℂ f)) (hg : Intertwines (qmap ℂ g)) (x) :
    S.middle.rotate A' B' (arg law (tensor f g) x) =
      arg law (tensor (rename θ g) f) (S.middle.rotate A B x) := by
  have hg' : Intertwines (qmap ℂ (rename θ g)) := by rw [qmap_rename]; exact hg.rename θ
  apply S.out_inj
  rw [out_rotate, out_arg, out_arg, out_rotate, map_smul,
    images.assign_tensor hf hg, images.assign_tensor hg' hf,
    ← law.rotate (isMid_assign _).degree (isMid_assign _).degree,
    images.assign_baseF hg, one_mul, map_smul, act_smul, LinearMap.smul_apply, map_smul,
    smul_smul, Rat.cast_zpow, Rat.cast_natCast]
  rcases isMid_iff.mp (isMid_assign (p := p) (k := k) g) with h | ⟨i, hi, -⟩
  · simp [h]
  have hp := (Fact.out : p.Prime).pos
  rw [tate_shift (b := wordDim B') hp _]
  omega

def rationalAction : RationalOps S.middle where
  op := arg law
  one A := LinearMap.ext fun x => S.out_inj <| by rw [out_arg, assign_one, law.id]; rfl
  mul hf hg := LinearMap.ext fun x => S.out_inj <| by
    rw [LinearMap.comp_apply, out_arg, out_arg, out_arg, images.assign_mul hg hf,
      law.comp (isMid_assign _).degree (isMid_assign _).degree]; rfl
  rotate := arg_rotate law images

public theorem Arena.compatible_exists [NeZero n] [Finite E] (ext : ActionExtension.{u}) :
    ∃ c : ComplexOps S.middle, S.Compatible c := by
  obtain ⟨c, hc⟩ := ext n E θ S.middle (middle_law law) (rationalAction law images)
  refine ⟨c, ?_⟩
  intro A B α f ha x
  rw [hc, ← ha.assigned]
  exact out_arg law _ _

end

variable [CorrMatrix p k n E]

public theorem Arena.TracksEigen.generates [NeZero n] [Finite E] (sat : SatakeAction.{u})
    {S : Arena.{u} p k n E θ} {Φ : S.middle.space []} {s : D n E ℂ}
    (h : S.TracksEigen (S.out Φ) s) : S.Generates Φ s := by
  intro c hc
  apply sat
  apply c.cycles.loopEigen_of_track
  intro σ r A t
  obtain ⟨α, β, ha, hb, e⟩ := h σ r A t
  change c.op _ (S.middle.rotate _ _ (c.op _ Φ)) = _ • Φ
  apply S.out_inj
  have m : qmap ℂ (t.cap t.next) = t.cap t.next := t.map_cap ..
  rw [← m, ← qmap_cup, hc hb, out_rotate, hc ha, map_smul]
  exact e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
