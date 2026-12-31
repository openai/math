module

public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-!
# Twisted trace transfer

The algebraic lemma about multiplicity one. Items (twisted intertwiners)
give twisted trace functions. Suppose these functions transfer across
a relation, scaled by a type-specific scalar on each irreducible.
If for an invertible item on any representation its trace function transfers
by a scalar, that scalar equals the type-specific scalar of each twist-stable
type occurring with multiplicity one.

Proof: inspect diagonal entries of operators w.r.t. simple constituents.
A matrix unit supported on the multiplicity-one constituent lies in
the group algebra image by density; trace tested there can isolate this type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

open Function

local notation "tr" => LinearMap.trace ℂ _
local notation "End" => Module.End ℂ

variable {H : Type} [Group H]

/-- An item: T intertwines with twist θ. -/
def Item (θ : H → H) (X : FRep ℂ H) (T : End X) : Prop :=
  ∀ h v, T (X.ρ h v) = X.ρ (θ h) (T v)

def tt (X : FRep ℂ H) (T : End X) (h : H) : ℂ := tr (X.ρ h ∘ₗ T)

def Scales (r : H → H → Prop) (t : H → ℂ) (c : ℂ) : Prop :=
  ∀ h k, r h k → t h = c * t k

variable [TopologicalSpace H]

def Transfer (θ : H → H) (r : H → H → Prop) (d : UDual H → ℂ) : Prop :=
  ∀ y T, Item θ y.rep T → Scales r (tt y.rep T) (d y)

namespace Transfer
variable {θ : H → H} {r : H → H → Prop} {d : UDual H → ℂ} {X Y : FRep ℂ H}

private lemma quotient_unitary (h : X.UNITARY) (p : X.Hom Y)
    (hp : Surjective p) : Y.UNITARY := by
  apply (Y.UNITARY_iff).mpr
  constructor
  · intro y f
    obtain ⟨x, rfl⟩ := hp y
    simp_rw [← p.isIntertwining]
    exact h.isContinuous x (f ∘ₗ p.toLinearMap)
  · intro y f
    obtain ⟨x, rfl⟩ := hp y
    simp_rw [← p.isIntertwining]
    exact h.bounded x (f ∘ₗ p.toLinearMap)

private lemma factor_induction (hx : X.UNITARY) (P : End X → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (factor : ∀ (y : UDual H) (i : y.rep.Hom X) (j : X.Hom y.rep),
      P (i.toLinearMap ∘ₗ j.toLinearMap)) :
    P LinearMap.id := by
  let Q (Y : FRep ℂ H) := ∀ (i : Y.Hom X) (j : X.Hom Y),
    P (i.toLinearMap ∘ₗ j.toLinearMap)
  suffices Q X from this X.idHom X.idHom
  have iso A B (e : A.Iso B) (ha : Q A) : Q B := by
    intro i j
    obtain ⟨e⟩ := e
    convert ha (i.comp e.toIntertwiningMap) (e.symm.toIntertwiningMap.comp j) using 1
    apply LinearMap.ext; intro v
    change i (j v) = i (e (e.symm (j v)))
    simp
  have simple A (ha : A.Simple) : Q A := by
    intro i j
    by_cases hj : j = 0
    · subst j
      change P (i.toLinearMap ∘ₗ 0)
      simpa using zero
    obtain ⟨V, hV⟩ := quotient_unitary hx j (ha.surjective hj)
    have e := V.cl_iso.trans hV.symm
    let y : UDual H := ⟨V.cl, e.simple.mpr ha⟩
    exact iso _ _ e (factor y) i j
  refine hx.semisimple.induction (P := Q) iso ?_ ?_
  · intro i j
    convert zero using 1
    apply LinearMap.ext; intro v
    change i (j v) = 0
    rw [show j v = 0 from rfl, map_zero]
  · intro A B ha _ hb i j
    convert add _ _ (simple A ha (i.comp (A.inl B)) ((A.fst B).comp j))
      (hb (i.comp (A.inr B)) ((A.snd B).comp j)) using 1
    apply LinearMap.ext; intro v
    change i (j v) = i ((j v).1, 0) + i (0, (j v).2)
    rw [← map_add]
    exact congrArg i (Prod.ext (add_zero _).symm (zero_add _).symm)

private def entry (A : End X) (i : Y.Hom X) (j : X.Hom Y) : ℂ :=
  tr (j.toLinearMap ∘ₗ A ∘ₗ i.toLinearMap)

private lemma diag (hx : X.UNITARY) (A B : End X) (c : ℂ)
    (h : ∀ (y : UDual H) (i : y.rep.Hom X) (j : X.Hom y.rep),
      entry A i j = c * entry B i j) : tr A = c * tr B := by
  refine factor_induction hx (fun u => tr (A ∘ₗ u) = c * tr (B ∘ₗ u)) ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [LinearMap.comp_add, LinearMap.comp_add, map_add, map_add, ha, hb, mul_add]
  · intro y i j
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      LinearMap.trace_comp_comm' j.toLinearMap]
    exact h y i j

private def Rel (d : UDual H → ℂ) (A B : End X) : Prop :=
  ∀ (y : UDual H) (i : y.rep.Hom X) (j : X.Hom y.rep),
    entry A i j = d y * entry B i j

variable {T : End X} {c : ℂ}

private lemma entry_transfer (s : Transfer θ r d) (hT : Item θ X T) {h k : H} (e : r h k) :
    Rel d (X.ρ h ∘ₗ T) (X.ρ k ∘ₗ T) := by
  intro y i j
  have twist : Item θ y.rep (j.toLinearMap ∘ₗ T ∘ₗ i.toLinearMap) := by
    intro g v
    change j (T (i _)) = _
    rw [i.isIntertwining, hT, j.isIntertwining]
    rfl
  simpa only [entry, tt, ← LinearMap.comp_assoc, j.isIntertwining']
    using s y _ twist h k e

theorem all (s : Transfer θ r (fun _ => 1)) (hx : X.UNITARY) (hT : Item θ X T) :
    Scales r (tt X T) 1 := fun _ _ e => diag hx _ _ 1 (entry_transfer s hT e)

/-- If the full trace also transfers with scalar c, extend both
transfer rules linearly to any P in the group algebra image. -/
private lemma entry_span (s : Transfer θ r d) (full : ∀ k, ∃ h, r h k)
    (hT : Item θ X T) (match_c : Scales r (tt X T) c)
    (P : End X) (hp : P ∈ Submodule.span ℂ (Set.range X.ρ)) :
    ∃ A : End X, tr A = c * tr (P ∘ₗ T) ∧ Rel d A (P ∘ₗ T) := by
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨k, rfl⟩ := hp
    obtain ⟨h, e⟩ := full k
    exact ⟨_, match_c h k e, entry_transfer s hT e⟩
  | zero =>
    exact ⟨0, by simp, fun _ _ _ => by simp [entry]⟩
  | add P Q _ _ ih ik =>
    obtain ⟨A, tA, rA⟩ := ih
    obtain ⟨B, tB, rB⟩ := ik
    rw [LinearMap.add_comp]
    refine ⟨A+B, by rw [map_add, map_add, tA, tB, mul_add], fun y i j => ?_⟩
    have add (U V : End X) : entry (U+V) i j = entry U i j + entry V i j := by
      unfold entry
      rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
    rw [add, add, rA y, rB y, mul_add]
  | smul a P _ ih =>
    obtain ⟨A, tA, rA⟩ := ih
    rw [LinearMap.smul_comp]
    refine ⟨a • A, by rw [map_smul, map_smul, tA, mul_smul_comm], fun y i j => ?_⟩
    have smul (U : End X) : entry (a • U) i j = a • entry U i j := by
      unfold entry
      rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul]
    rw [smul, smul, rA y, mul_smul_comm]

section
variable (hs : X.Semisimple) (hy : Y.Simple) (m : Y.homDim X = 1)
    (i : Y.Hom X) (j : X.Hom Y) (hji : LeftInverse j i)

omit [TopologicalSpace H]

include hji hy m

private lemma via_i (k : Y.Hom X) : ∃ a : ℂ, ∀ y, a • i y = k y := by
  have := hy.nontrivial
  have hi : i ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0:Y)
    intro e
    exact hy (hji.injective (by rw [e]; rfl))
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp m k
  exact ⟨a, fun _ => rfl⟩

include hs in
/-- Sandwiching an arbitrary endomorphism between inclusion
and projection of this multiplicity-one constituent gives
an operator in the group algebra image. -/
private lemma span_sandwich (U : End Y) :
    i.toLinearMap ∘ₗ U ∘ₗ j.toLinearMap ∈ Submodule.span ℂ (Set.range X.ρ) := by
  let P := i.toLinearMap ∘ₗ U ∘ₗ j.toLinearMap
  suffices ∀ (f : X.Hom X) x, f (P x) = P (f x) by
    obtain ⟨a, e⟩ := hs.density P this
    change P ∈ _
    rw [← e]
    exact X.alg_mem_span _
  have := hy.nontrivial
  have mj : X.homDim Y = 1 := (hs.homDim_comm hy.semisimple).trans m
  have hj : j ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0:Y)
    intro e
    exact hy ((hji y).symm.trans (by rw [e]; rfl))
  intro f x
  obtain ⟨a, ha⟩ := via_i hy m i j hji (f.comp i)
  change ∀ y, a • i y = f (i y) at ha
  obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero' j hj).mp mj (j.comp f)
  have scale z : b • j z = j (f z) := DFunLike.congr_fun hb z
  have equal : b • j x = a • j x := by
    simpa only [← ha, map_smul, hji _] using scale (i (j x))
  change f (i (U (j x))) = i (U (j (f x)))
  rw [← ha, ← scale, equal, map_smul, map_smul]

private lemma tr_sandwich (surj : Surjective θ) (hT : Item θ X T) (inj : Injective T)
    (u : Y ≃ₗ[ℂ] Y) (hu : Item θ Y u.toLinearMap) :
    tr ((i.toLinearMap ∘ₗ u.symm.toLinearMap ∘ₗ j.toLinearMap) ∘ₗ T) ≠ 0 := by
  -- T ∘ i ∘ u^-1 is an intertwiner, hence nonzero scalar times i.
  let k : Y.Hom X := ⟨T ∘ₗ i.toLinearMap ∘ₗ u.symm.toLinearMap, by
    intro h
    obtain ⟨g, rfl⟩ := surj h
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := u.surjective y
    change T (i (u.symm _)) = X.ρ _ (T (i (u.symm (u y))))
    change ∀ g y, u (Y.ρ g y) = Y.ρ (θ g) (u y) at hu
    rw [← hu, u.symm_apply_apply, u.symm_apply_apply, i.isIntertwining, hT]⟩
  have hij : Injective k := inj.comp (hji.injective.comp u.symm.injective)
  obtain ⟨a, ha⟩ := via_i hy m i j hji k
  have hn : a ≠ 0 := by
    have := hy.nontrivial
    obtain ⟨y, hy⟩ := exists_ne (0:Y)
    rintro rfl
    exact hy (hij (by rw [← ha, zero_smul, map_zero]))
  have eq : j.toLinearMap ∘ₗ k.toLinearMap = a • LinearMap.id :=
    LinearMap.ext fun y => show j (k y) = a • y by rw [← ha, map_smul, hji y]
  rw [← LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  change tr (j.toLinearMap ∘ₗ k.toLinearMap) ≠ 0
  rw [eq, map_smul, LinearMap.trace_id]
  exact mul_ne_zero hn (Nat.cast_ne_zero.mpr hy.dim_pos.ne')

end

theorem once (s : Transfer θ r d) (full : ∀ k, ∃ h, r h k) (surj : Surjective θ)
    (hx : X.UNITARY) (hT : Item θ X T) (inj : Injective T)
    (match_c : Scales r (tt X T) c)
    (y : UDual H) (m : y.rep.homDim X = 1)
    (u : y.rep ≃ₗ[ℂ] y.rep) (hu : Item θ y.rep u.toLinearMap) :
    d y = c := by
  obtain ⟨i, hi⟩ := y.simple.embeds_iff.mpr (m.symm ▸ Nat.zero_lt_one)
  obtain ⟨j, hji⟩ := hx.semisimple.exists_leftInverse i hi
  let P := i.toLinearMap ∘ₗ u.symm.toLinearMap ∘ₗ j.toLinearMap
  have nonzero := tr_sandwich y.simple m i j hji surj hT inj u hu
  obtain ⟨A, tA, rA⟩ := entry_span s full hT match_c P
    (span_sandwich hx.semisimple y.simple m i j hji _)
  apply mul_right_cancel₀ nonzero
  refine (diag hx A (P ∘ₗ T) (d y) ?_).symm.trans tA
  intro z k l
  rw [rA z]
  by_cases e : y = z
  · rw [e]
  · have : l.toLinearMap ∘ₗ i.toLinearMap = 0 :=
      congrArg Representation.IntertwiningMap.toLinearMap
        (y.simple.hom_eq_zero z.simple (mt (y.iso_iff z).mp e) (l.comp i))
    simp [entry, P, ← LinearMap.comp_assoc, this]

end Transfer
end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
