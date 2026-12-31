module

public import OAI.NumberTheory.Langlands.Calibration.Optimal
public import OAI.NumberTheory.Langlands.Calibration.Euler
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
import all OAI.NumberTheory.Langlands.Calibration.Zig.Zag
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Rank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Probing by a cone

We use the zigzag to make a differential in the sense of the
deformation theorem. Thus we can take the cone even without retaining
any sampled frames from the realization.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open scoped Ac
open ActionA Law _root_.CategoryTheory LatticeModifications.Lifting Wk

variable {C : TriCat.{0}} {D : Ac.{0}} [Abel D] [Measured D]

namespace Zig

variable (z : Zig C D)

private lemma cone (s : TriShift C) {u v w : C → ℝ}
    (hu : ∀ X, len D (z.F.sample X) = u X)
    (hv : ∀ X, len D (z.G.sample X) = v X)
    (bu : Bounded u) (bv : Bounded v)
    (hw : ∀ X, w X =
      len D ((s.shift.seq z.K).sample X) + len D (z.Q.sample X)) (X : C) :
    Function.HasFiniteSupport (fun n => w (C.shift X n)) ∧
    chi w X = chi v X - chi u X := by
  let k n := len D (z.K.sample (C.shift X n))
  let q n := len D (z.Q.sample (C.shift X n))
  have rk (Y : C) : len D (z.K.sample Y) + (len D).rk (z.t.app (C.pack Y)) = u Y := by
    rw [← hu, AF.sample, ← (len D).rk_monic (z.mono _)]
    exact (len D).rk_add (z.left _)

  have rq (Y : C) : (len D).rk (z.t.app (C.pack Y)) + len D (z.Q.sample Y) = v Y := by
    rw [← hv, AF.sample, ← (len D).rk_epic (z.epi _)]
    exact (len D).rk_add (z.right _)
  have fk : Function.HasFiniteSupport k := by
    apply (bu X).subset
    intro n hn h
    have b := rk (C.shift X n)
    dsimp only at h
    rw [h] at b
    exact hn ((add_eq_zero_iff_of_nonneg ((len D).nonneg _) ((len D).rk_nonneg _)).mp b).1
  have fq : Function.HasFiniteSupport q := by
    apply (bv X).subset
    intro n hn h
    have b := rq (C.shift X n)
    dsimp only at h
    rw [h] at b
    exact hn ((add_eq_zero_iff_of_nonneg ((len D).rk_nonneg _) ((len D).nonneg _)).mp b).2
  have eq : (fun n => w (C.shift X n)) = fun n => k (n+1) + q n := by
    funext n
    obtain ⟨e⟩ := (s.susp _).iso (C.susp_shift X n)
    rw [hw]
    exact congrArg₂ (· + ·) ((len D).iso (z.K.sampleIso e)) rfl
  refine ⟨eq.symm ▸ finite_add (finite_succ fk) fq, ?_⟩
  have b : (fun n => u (C.shift X n) + q n) = fun n => k n + v (C.shift X n) := by
    funext n
    rw [← rk, ← rq]; exact add_assoc ..
  have c : chi u X + alt q = alt k + chi v X :=
    (alt_add (bu X) fq).symm.trans ((congrArg alt b).trans (alt_add fk (bv X)))
  change alt (fun n => w (C.shift X n)) = _
  rw [eq, alt_add (finite_succ fk) fq, alt_succ]
  linarith

end Zig

variable {A : Ac.{0}} [Tensor A] {S : ActionA C.ac A} {T : ActionA D A}

private def mv (w : Wk S T) : S.Move T (af w) :=
  ⟨Wk.move w, Wk.square w⟩

variable [Abel A] [Measured A] [TensorMeasured A] [EnvelopeAPI] [DeformationAPI]
  {F G : ModFun S T}

public theorem probe_cone (join : JoinPrinciple A) (s : ActionShift S) (real : T.IsRealizable)
    (t : ModTrans F G) (hf : F.toAF.Cohom) (hg : G.toAF.Cohom)
    {u v : C → ℝ} (hu : ∀ X, len D (F.toAF.sample X) = u X)
    (hv : ∀ X, len D (G.toAF.sample X) = v X)
    (bu : Bounded u) (bv : Bounded v) :
    ∃ w, Probe S w ∧ chi w = chi v - chi u ∧
      ∀ X, w X = (len D).sb (t.app (s.shift (C.pack X))).ker +
        len D (t.app (C.pack X)).range.quot := by
  have flat : Flat T := fun a => (real.measured.right_scales a).exact
  let L := ofMod F
  let R := ofMod G
  let e : Mor L R := ⟨t.toAT, t.natural_move⟩
  let K := (Ker.std e).obj flat
  let i : Mor K L := (Ker.std e).incl flat
  let Q := (Coker.std e).obj flat
  let p : Mor R Q := (Coker.std e).proj flat

  let z : Zig C D :=
    ⟨af L, af R, hf, hg, e.1, af K, af Q, i.1, p.1,
      fun X => (t.app X).ker.incl_monic, fun X => (t.app X).range.proj_epic,
      fun X => (t.app X).exact_ker, fun X => (t.app X).exact_range⟩
  let shift : Wk S S := ⟨s.shift, s.move.app, s.move.natural⟩
  have res := z.respects (mv L) (mv R) (mv K) (mv Q)
    (over e) (over i) (over p) flat s (mv (Wk.seq shift K)) (fun _ _ => rfl)
  obtain ⟨N, compat, rank⟩ := DeformationAPI.deform join real res
  let w (X : C) :=
    len D ((s.shift.seq z.K).sample X) + len D (z.Q.sample X)
  have c := z.cone s.toTriShift (w := w) hu hv bu bv (fun _ => rfl)
  have mass (X : C) : N.mass (C.pack X) = w X :=
    (rank _).trans (Differential.rank_aid ..)
  refine ⟨w, ⟨fun X => (c X).1, N, compat, ?_, mass⟩, funext fun X => (c X).2, fun _ => rfl⟩
  intro _ _ _ _ _ t
  rw [rank, rank, mass]
  exact z.rank_add _ t

end OAI.NumberTheory.Langlands.Calibration
