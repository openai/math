module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Roll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-! Reduction to housing on a suitable Lie level. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Filter ArithmeticIntersections FundamentalCurve Tower

variable {B : Base} [B.Valid] [B.R.Ambient]
variable {T : Tower B}
variable {I M : Type}

omit [B.Valid] in
private theorem radial (A : T.Atlas) [A.Valid] (L : T.Level) :
    Radial (A.proj L).source := by
  intro x w hx hw h H
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨A.tape.radT p x w, fun f => ?_⟩
  have hv : (A.proj L).Valid := by
    cases L with
    | full => exact A.labelValid
    | lie q => exact (A.phase q).label
  exact hv.kernel_rad_pull A.tapeValid (p := p) (by rw [A.uses]; exact Set.mem_univ _) hx h f

variable [T.Valid] [TowerCompletionAPI]
variable {L : T.Level} {U : T.Lock}

private theorem frozen (deep : U.H ≤ L.proj.ker)
    {X : B.R.N} {p : B.R.wires.pred X} (hp : L.D.sub.mem p) :
    ∃ x : U.unary.pred X, U.ambient x = p ∧
      ∀ a, U.ambient (U.shift a x) = L.D.eval (TimeGroup.map L.proj a) p := by
  have hm : T.D.sub.mem p := (Level.sub_le L.le_full) hp
  have eval : ∀ a, T.D.sub.incl (T.D.action.act a ⟨p,hm⟩)
      = L.D.eval (TimeGroup.map L.proj a) p :=
    fun a => (T.D.eval_of_mem a hm).symm.trans (L.quotient.eval a hp)
  have hx : U.unarySub.mem ⟨p, hm⟩ := by
    refine U.mem_unarySub.mpr fun k hk => T.D.sub.incl.injective ?_
    have e : TimeGroup.map L.proj (1,k) = 1 := Prod.ext rfl (deep hk)
    rw [eval,e,L.D.eval_one hp]
    rfl
  exact ⟨⟨_,hx⟩,rfl,eval⟩

variable [SecondCountableTopology T.K] [LevelSourceAPI]

private theorem carried (deep : U.H ≤ L.proj.ker)
    (A : T.Atlas) [A.Valid] (j : M → T.Z) :
    Carried U.ambient (U.shift ∘ j) (TimeGroup.map L.proj ∘ j) (A.proj L).source := by
  intro H w hw f
  obtain ⟨p,h,h'⟩ := frozen deep ((A.proj_isTape L).mem_kernel hw f)
  exact ⟨p,h,fun a => (h' (j a)).trans ((A.proj_isTape L).eval_kernel hw f _)⟩

theorem servable_of_level [KernelAPI] [OptimizationAPI] [FocusSlopeAPI]
    (deep : U.H ≤ L.proj.ker) (A : T.Atlas) [A.Valid]
    {j : M → T.Z} {t : Request M I} {v : I → B.R.Place} {l : Filter M}
    (hj : Tendsto (fun a => (j a).1.toAdd) l atTop)
    (housing : Housing v (TimeGroup.map L.proj ∘ j) t l (A.proj L).source) :
    Servable v U.ambient l (fun a => (j a).scale) (U.shift ∘ j) t :=
  servable_of_housing (z := TimeGroup.map L.proj ∘ j) (A.proj_isTape L).source_good
    (radial A L) (carried deep A j) hj housing

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
