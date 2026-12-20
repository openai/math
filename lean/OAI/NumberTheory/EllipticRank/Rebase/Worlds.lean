module
public import OAI.NumberTheory.EllipticRank.Rebase.TreeZero
public import OAI.NumberTheory.EllipticRank.Rebase.Count
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.EllipticRank.Down.Pencil

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params) {p}

open Classical

theorem mul_assocL (a b c : z.localMat p) : a*b*c = a*(b*c) := by
  zstd z; exact mul_assoc ..

theorem mul_addL (a b c : z.localMat p) : a*(b+c) = a*b+a*c := by
  zstd z; exact mul_add ..

end Params

open OAI.NumberTheory.RankCircuits.HX.Obj Arbor

namespace Plates
variable (z : Plates true) [Rooted z]

/-- Action of local matrix after paying separation. -/
def cleared (s p) (a : z.localMat p) :=
  z.air.fly₂ s p (z.vertical p (z.powMat p (z.sepBill s p)) * a)

@[legal] theorem legal_cleared : Legal z.cleared := by unfold cleared; legal

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem cleared_line {a b c} (ha : z.OkLocal a) (hb : z.OkLocal b)
    (hc : z.Flies s p .canon .canon c) :
    z.cleared s p (a + c*b) =
      z.cleared s p a + (z.air.fly₂ s p c).comp (z.cleared s p b) := by
  unfold cleared
  rw [z.mul_addL, ← z.mul_assocL,z.powComm _ c,z.mul_assocL,
    z.breeze.fly₂_add hs hp (z.flies_cleared ha s) (z.flies_mul hc (z.flies_cleared hb s)),
    z.breeze.fly₂_mul hs hp hc (z.flies_cleared hb s)]

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem cleared_branch {a} (h : z.OkB a) :
    (z.cleared s p (z.atPrime p a)).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  rw [Plates.cleared,Params.vertical,← z.atPrime_mul]
  apply u.branch₂ hs hp
  · exact Params.OkB.mul ((z.okB_vert _).mpr (z.ok_powMat ..)) h
  rw [Plates.FliesB,z.atPrime_mul]
  exact z.flies_cleared (h.okLocal p) s

/-- Interpolating in embedding index, act on double-bar binding by
cleared integral families allowed to vary with embedding. -/
theorem cleared_worlds {g} (h : z.OKs g) :
    (z.cleared s p g).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  have := small z
  have md (t : Fork) : z.G.Mod (hval t) := by
    have : 0 ≤ (hval t : ℝˢ) ∧ (hval t : ℝˢ) < degree := by
      standardize; exact_mod_cast And.intro (Nat.zero_le _) t.isLt
    trop [modest z]
  obtain ⟨f,⟨i,rfl⟩,step⟩ := z.grow depth degree (room z p) h
  let X := z.knot₂ U s p
  rw [← Sub.leak_eq_zero]
  refine le_antisymm (Arbor.zero z (fun j => ((z.cleared s p (f j)).image X).leak X) ?_ i)
    (Sub.leak_nonneg _ _)
  intro j
  rcases step j with ⟨a,ha,e⟩|⟨a,b,m,ha,hb,e,c,H⟩
  · rw [e]; exact .inl (Sub.leak_eq_zero.mpr (u.cleared_branch hs hp ha)).le
  refine .inr ⟨c,fun t => (H t).1,?_⟩
  have line := @Plates.cleared_line z _ s p hs hp a b
  rw [e, line ha.okLocal hb.okLocal (z.flies_mask ..)]
  simpa only [sub_zero] using Pencil.eval X X (z.cleared s p a) (z.cleared s p b)
    (fun t : Fork => z.count₂ s p (hval t))
    (fun t => z.count₂_stable hs hp (md t))
    (fun i j ne => z.count₂_sub_inj hs hp (md i) (md j)
      (by standardize with ne; exact fun e => ne (Fin.ext e)))
    (fun t => z.cleared s p (f (c t))) (fun t => by
      rw [(H t).2]; exact line ha.okLocal hb.okLocal (z.flies_nat ..))
    (z.air.fly₂ s p (z.mask m)) 0
    (fun _ _ => (Sub.leak_eq_zero.mpr (z.breeze.fly₂_mask hs hp _ m)).le)

end Sync

end OAI.NumberTheory.RankCircuits.Square
