module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Twin

/-!
# Normal jets from a noncharacteristic slice

An evolution equation gives full `Twin` control directly on a slice,
from the tangential jets. We induct on regularity rather than the
number of normal derivatives: adjoin spatial derivatives as variables
and apply the induction hypothesis to this bigger system. Thus we
get one-lower `Twin` on all spatial derivatives, hence also on the
normal derivative by the equation.

Main results: `Twin.cauchy` and `Twin.transport`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter Topology

variable {E P F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype κ] {ε : ℋ ℝ}

theorem Close.pi {a b : ℋ (κ → F)} (h : ∀ i, Close ε (a i) (b i)) :
    Close ε a b :=
  (Twin.pi (k := 0) (E := ℝ) (x := 0) (y := 0) (fun i => Twin.const (h i))).val

namespace Tangential

abbrev Pack (κ F : Type) := F × (κ → F)

def lift (s : κ → ι) (f : E → F) (z : E) : Pack κ F :=
  (f z, fun i => pd (s i) f z)

variable {s : κ → ι} {t : ι}

theorem lift_reg {k : ℕ} {f : E → F} {z : E} (hf : CAt (k + 1 : ℕ) f z) :
    CAt k (lift s f) z :=
  (hf.lower (by simp)).prodMk (contDiffAt_pi.mpr (fun _ => hf.pd _ (by simp)))

/-- Partial derivatives of the lifted field list precisely the corresponding
partials of f and of its tangential derivatives. -/
theorem lift_pds {f : E → F} {z : E} (w : List ι)
    (hf : CAt (w.length + 1 : ℕ) f z) :
    pds w (lift s f) z = (pds w f z, fun i => pds (w ++ [s i]) f z) := by
  have hd : CAt w.length (fun z i => pd (s i) f z) z :=
    contDiffAt_pi.mpr (fun _ => hf.pd _ (by simp))
  unfold lift
  rw [pds_prod w (hf.lower (by simp)) hd]
  congr 1
  funext i
  rw [pds_append]
  exact (pds_apply w hd i).symm

def prolong (L : P × Pack κ F → F)
    (w : Pack κ P × Pack κ (Pack κ F)) : Pack κ F :=
  let z := (w.1.1, w.2.1)
  (L z, fun i => fderiv ℝ L z (w.1.2 i, w.2.2 i))

variable {L : P × Pack κ F → F}

theorem regular_prolong {k : ℕ} {w : Pack κ P × Pack κ (Pack κ F)}
    (hL : CAt (k + 1 : ℕ) L (w.1.1, w.2.1)) :
    CAt k (prolong L) w := by
  let base (w : Pack κ P × Pack κ (Pack κ F)) := (w.1.1, w.2.1)
  have h : CAt k base w := contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd.fst
  change CAt _ L (base w) at hL
  unfold prolong
  refine ((hL.lower (by simp)).chain h).prodMk (contDiffAt_pi.mpr fun i => ?_)
  exact ((hL.fderiv_c (by simp)).chain h).clm_apply (by fun_prop)

structure SolAt (k : ℕ) (t : ι) (s : κ → ι) (L : P × Pack κ F → F)
    (p : E → P) (f : E → F) (z : E) : Prop where
  reg : CAt k f z
  smooth : 0 < k → CAt k L (p z, lift s f z)
  eqn : 0 < k → pd t f =ᶠ[𝓝 z] fun v => L (p v, lift s f v)

theorem SolAt.up {k : ℕ} {f : E → F} {p : E → P} {z : E}
    (h : SolAt (k + 1) t s L p f z) (hp : CAt (k + 1 : ℕ) p z) :
    SolAt k t s (prolong L) (lift s p) (lift s f) z := by
  refine ⟨lift_reg h.reg, fun _ => regular_prolong (h.smooth (Nat.succ_pos _)), ?_⟩
  intro hk
  let U (v : E) := (p v, lift s f v)
  have hU : CAt k U z := (hp.lower (by simp)).prodMk (lift_reg h.reg)
  have hL : CAt (k + 1 : ℕ) L (U z) := h.smooth (Nat.succ_pos _)
  have he := h.eqn (Nat.succ_pos _)
  filter_upwards [h.reg.ev_nat, hp.ev_nat, hU.ev_nat, hU.continuousAt.eventually hL.ev_nat,
      he.eventuallyEq_nhds] with v hf hp hU hL he
  have ha : (2 : ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hk
  change pds [t] (lift s f) v = _
  rw [lift_pds [t] (hf.lower ha)]
  refine Prod.ext he.self_of_nhds (funext fun i => ?_)
  change pd t (pd (s i) f) v =
    fderiv ℝ L (U v) (pd (s i) p v, pd (s i) (lift s f) v)
  rw [pd_comm t (s i) (hf.lower ha), pd_congr _ he]
  change pd (s i) (fun v => L (U v)) v = _
  rw [pd_chain _ (hL.diff (by simp)) (hU.diff (by exact_mod_cast hk))]
  congr 1
  exact pd_prod _ (hp.diff (by simp)) ((lift_reg hf).diff (by exact_mod_cast hk))

private theorem climb {k : ℕ} {f g : ℋ (E → F)} {x y : ℋ E} {p q : ℋ (E → P)}
    (hs : ∀ i, s i ≠ t) (hall : ∀ j, j = t ∨ ∃ i, s i = j)
    (hp : Twin k ε p q x y)
    (hf : Ev (SolAt k t s L p f x)) (hg : Ev (SolAt k t s L q g y))
    (hL : 0 < k → ∀ a, Cv (q y, lift s g y) a → CAt k L a)
    (hz : ∀ w : List ι, w.length ≤ k → t ∉ w → Close ε (pds w f x) (pds w g y)) :
    Twin k ε f g x y := by
  induction k generalizing F P with
  | zero =>
    exact Twin.intro (hf.mono fun h => h.reg) (hg.mono fun h => h.reg)
      (hz [] le_rfl (by simp)) (by simp)
  | succ k ih =>
    have hh := hp.lower (Nat.le_succ k)
    have hp' : Twin k ε (lift s p) (lift s q) x y :=
      hh.prod (Twin.pi fun i => hp.slope (s i))
    have h : Twin k ε (lift s f) (lift s g) x y := by
      apply ih (L := prolong L) hp'
      · evt [hf, hp.reg] with hf hr
        exact hf.up hr
      · evt [hg, hp.reg'] with hg hr
        exact hg.up hr
      · intro _ a ha
        exact regular_prolong (hL (Nat.succ_pos _) _
          (ha.fst_nhds.fst_nhds.prodMk_nhds ha.snd_nhds.fst_nhds))
      · intro w hw ht
        have hz' := (hz w (Nat.le_succ_of_le hw) ht).prod (Close.pi fun i =>
          hz (w ++ [s i]) (by simpa) (by simp [ht, (hs i).symm]))
        have hl : ((w.length + 1 : ℕ) : ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hw
        exact hz'.congr
          (hf.mono fun h => (lift_pds w (h.reg.lower hl)).symm)
          (hg.mono fun h => (lift_pds w (h.reg.lower hl)).symm)
    refine Twin.intro (hf.mono fun h => h.reg) (hg.mono fun h => h.reg)
      (hz [] (Nat.zero_le _) (by simp)) (fun _ j => ?_)
    rcases hall j with rfl | ⟨i, rfl⟩
    · obtain ⟨a, _, ha⟩ := (hh.prod h).val.cv
      exact ((hh.prod h).smooth L ha (hL (Nat.succ_pos _) a ha)).congr
        (hf.mono fun h => h.eqn (Nat.succ_pos _))
        (hg.mono fun h => h.eqn (Nat.succ_pos _))
    · exact h.lin ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ F (κ → F)))

end Tangential
open Tangential

/-- Jet comparison by evolution. Direction `t`, tangential directions
`s` exhausting the remaining axes. Equation
`pd t f = L (p, f, (pd (s i) f))` as germs, and analogously for g with q.

Supply tangential comparisons and regularity of L at the reference
input limit (the latter exists when needed).
-/
theorem Twin.cauchy {k : ℕ} {f g : ℋ (E → F)} {x y : ℋ E} {p q : ℋ (E → P)}
    (t : ι) (s : κ → ι) (L : P × Pack κ F → F)
    (hs : ∀ i, s i ≠ t) (hall : ∀ j, j = t ∨ ∃ i, s i = j)
    (hp : Twin k ε p q x y)
    (hf : Ev (CAt k f x)) (hg : Ev (CAt k g y))
    (he : Ev (pd t f =ᶠ[𝓝 x] fun z => L (p z, f z, fun i => pd (s i) f z)))
    (he' : Ev (pd t g =ᶠ[𝓝 y] fun z => L (q z, g z, fun i => pd (s i) g z)))
    (hL : ∀ a, Cv (q y, g y, fun i => pd (s i) g y) a → CAt k L a)
    (hz : ∀ w : List ι, w.length ≤ k → t ∉ w → Close ε (pds w f x) (pds w g y)) :
    Twin k ε f g x y := by
  rcases k with _ | k
  · exact Twin.intro hf hg (hz [] le_rfl (by simp)) (by simp)
  have hv : Close ε (p x, Tangential.lift s f x) (q y, Tangential.lift s g y) :=
    hp.val.prod ((hz [] (Nat.zero_le _) (by simp)).prod
      (Close.pi (a := fun i => pd (s i) f x)
        (b := fun i => pd (s i) g y)
        (fun i => hz [s i] (Nat.succ_pos _) (by simp [(hs i).symm]))))
  obtain ⟨a, cv, cv'⟩ := hv.cv
  have ha := (hL a cv').ev_nat
  refine climb (L := L) hs hall hp ?_ ?_ (fun _ => hL) hz
  · evt [hf, he, cv.ev ha] with hf he hl
    exact ⟨hf, fun _ => hl, fun _ => he⟩
  · evt [hg, he', cv'.ev ha] with hg he hl
    exact ⟨hg, fun _ => hl, fun _ => he⟩

omit [Fintype κ] in
theorem Tangential.range_spatial (t : ι) (s : κ → ι)
    (hall : ∀ j, j = t ∨ ∃ i, s i = j)
    (w : List ι) (ht : t ∉ w) : ∃ v, List.map s v = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons j w ih =>
    simp only [List.mem_cons, not_or] at ht
    obtain ⟨i, rfl⟩ := (hall j).resolve_left (Ne.symm ht.1)
    obtain ⟨v, rfl⟩ := ih ht.2
    exact ⟨i :: v, rfl⟩

/-- ODE version, still giving full joint jets from initial spatial jets. -/
theorem Twin.transport [Fintype ι]
    {k : ℕ} {f g : ℋ (ℝ × E → F)} {x y : ℋ E} {a b : ℋ ℝ}
    {p q : ℋ (ℝ × E → P)} (L : P × F → F)
    (hp : Twin k ε p q (a, x) (b, y))
    (hf : Ev (CAt k f (a, x))) (hg : Ev (CAt k g (b, y)))
    (he : Ev (pd (.inl ()) f =ᶠ[𝓝 (a, x)] fun z => L (p z, f z)))
    (he' : Ev (pd (.inl ()) g =ᶠ[𝓝 (b, y)] fun z => L (q z, g z)))
    (hL : ∀ v, Cv (q (b, y), g (b, y)) v → CAt k L v)
    (hz : Twin k ε (fun z => f (a, z)) (fun z => g (b, z)) x y) :
    Twin k ε f g (a, x) (b, y) := by
  let r (w : P × Pack ι F) := (w.1, w.2.1)
  have hall : ∀ j : Unit ⊕ ι, j = .inl () ∨ ∃ i, Sum.inr i = j := by
    rintro (_|i)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  refine Twin.cauchy (.inl ()) Sum.inr (fun w => L (r w)) (by simp) hall
    hp hf hg he he' ?_ ?_
  · intro v hv
    have hl := hL (r v) (hv.fst_nhds.prodMk_nhds hv.snd_nhds.fst_nhds)
    exact hl.chain (contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst)
  · intro w hw ht
    obtain ⟨v, rfl⟩ := range_spatial _ _ hall w ht
    simp only [List.length_map] at hw
    exact (hz.jet v hw).congr
      (hf.mono fun h => pds_right v (h.lower (by exact_mod_cast hw)))
      (hg.mono fun h => pds_right v (h.lower (by exact_mod_cast hw)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
