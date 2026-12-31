module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Floe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Secants in converging smooth families

Two main rules. First, smooth divided differences (`slopeAt` etc.) in
families. Then `path_secant`: the limit of a secant in one variable
as a smooth function of the rest.

"ice" indicates tools for `Floe` (local smooth convergence about a
base point; a `❄` family consists of the sequence plus its limit at
index `noon`).
-/

public section

open scoped Accelerate FastAdditive
open Red Filter Topology MeasureTheory Set

variable {k : ℕ∞} {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

theorem iceId (k : ℕ∞) (x : E) : Floe k (fun y => y) x :=
  .fixed contDiffAt_id

theorem iceC (c : F) : Floe k (fun _ => c) x :=
  .fixed contDiffAt_const

theorem iceCons {d : ℕ} {a : ❄ (E → ℝ)} {v : ❄ (E → X d)}
    (ha : Floe k a x) (hv : Floe k v x) :
    Floe k (fun y => X.cons (a y) (v y)) x :=
  (ha.prodMk hv).smooth (g := fun z => X.cons z.1 z.2) (by unfold CAt; fun_prop)

variable [Fintype ι] {f : ❄ (E → F)}

theorem iceLine {g : ❄ (E → F)} (hf : Floe k f x) (hg : Floe k g x) :
    Floe k (fun p : ℝ × E => f p.2 + p.1 • g p.2) (0, x) :=
  let i := iceId k ((0 : ℝ), x)
  (i.snd.chain hf).add (i.fst.smul (i.snd.chain hg))

variable [CompleteSpace F]

theorem iceSlopeMap (h : Floe (k+1) f x) :
    Floe k (slopeMap f) (x, 0) := by
  have eq (g : E → F) :
      slopeMap g = fun z =>
        ∫ t in Icc (0:ℝ) 1, fderiv ℝ g (z.1 + t • z.2) := by
    funext z
    rw [slopeMap_def, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp only [eq]
  apply Floe.integral isCompact_Icc
  intro t _
  have i := iceId k ((x, (0:E)), t)
  exact (i.fst.fst.add (i.snd.smul i.fst.snd)).chain (g := fderiv ℝ f)
    (by simpa using! h.fderivJet)

omit [Fintype ι] in
private theorem iceSlopeAt_val (h : Floe (k+1) f x)
    (v : E) (p : ℋ (E × ℝ)) (hp : Cv p (x, 0)) :
    Ev (slopeAt f p.1 v p.2 = slopeMap f (p.1, p.2 • v) v) := by
  suffices Ev (∀ t ∈ uIcc (0:ℝ) 1, CAt 1 f (p.1 + t • (p.2 • v))) by
    evt [this]; exact (slopeMap_eq_slopeAt this).symm
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  obtain ⟨t₀, -, ct⟩ := exists_cv_mem isCompact_uIcc ht
  have cv : Cv (p.1 + t • (p.2 • v)) x := by
    simpa using hp.fst_nhds.add (ct.smul (hp.snd_nhds.smul (tendsto_const_nhds (x := v))))
  exact (h _ cv).uc 1 (by simp)

theorem iceSlopeAt (h : Floe (k+1) f x) (v : E) :
    Floe k (fun p : E × ℝ => slopeAt f p.1 v p.2) (x, 0) := by
  have i := iceId k (x, (0:ℝ))
  apply (((i.fst.prodMk (i.snd.smul (iceC v))).chain (g := slopeMap f)
    (by simpa using! iceSlopeMap h)).eval (iceC v)).congr
  · exact eventually_of_follows (iceSlopeAt_val (Floe.fixed h.reg) v)
  · exact fun _ => Spillover.germ (iceSlopeAt_val h v)

theorem path_secant {q : ❄ (ℝ × E → F)} (h : Floe (k+1) q (0, x))
    {t : ℋ ℝ} (ht : Cv t 0) (nt : Ev (t ≠ 0)) :
    ∀ y : ℋ E, Cv y x →
      CvJet k (fun z => t⁻¹ • (q (t, z) - q (0, z))) y
        (fun z => fderiv ℝ (@q noon) (0, z) (1, 0)) x := by
  have i := (((iceC (0:ℝ)).prodMk (iceId k x)).prodMk
    (Floe.const (c := snow t 0) ht)).chain (iceSlopeAt h (1, 0))
  intro y hy
  refine (i y hy).congr ?_ ?_
  · evt [nt]
    filter_upwards with z
    change _ = slopeAt q (0, z) (1, 0) t
    simp [slopeAt, nt]
  · filter_upwards with z
    rw [show @snow _ t 0 noon = 0 by rfl, slopeAt_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
