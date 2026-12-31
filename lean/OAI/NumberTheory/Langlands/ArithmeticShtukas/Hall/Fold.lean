module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockCollapse

/-!
# Folding horizontal systems

One choice of raw specialization from all levels at once. Compose it
with moving the input to arrange exact coherence (even before enough lag
for the secant identity to apply).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]
  {X : B.R.N}

/-- Specialize to a single axis, at full level. -/
structure Fold (T : Tower B) (J : Type) [Finite J] where
  cut : (T.prod J).Spec T.unary
  axis (j : J) {X} (x : T.unary.pred X) : cut.sp (T.axis j x) = x

namespace Fold

variable (τ : Fold T J) (L : T.Lock)

/-- Specialization with placings. -/
def land (h : J → T.Z) : (T.prod J).Spec T.unary :=
  τ.cut.comp (T.act h).spec

/-- Specialization for a flight: from the generic system to the regular one. -/
def fly (h : J → T.Z) : (L.prod J).Spec T.unary :=
  (τ.land h).comp (L.prodSub J).incl.spec

lemma land_mul (h k : J → T.Z) (x : (T.prod J).pred X) :
    (τ.land (h*k)).sp x = (τ.land k).sp (T.act h x) :=
  congrArg τ.cut.sp (T.act_mul h k x)

lemma fly_mul (h k : J → T.Z) (x : (L.prod J).pred X) :
    (τ.fly L (h*k)).sp x = (τ.fly L k).sp (L.act h x) := τ.land_mul ..

variable [T.ProductLaws]

lemma land_axis (h : J → T.Z) (j : J) (x : T.unary.pred X) :
    (τ.land h).sp (T.axis j x) = T.D.action.act (h j) x := by
  rw [land, Spec.comp_sp, Emb.spec_sp, T.act_axis, τ.axis]

lemma fly_places (h : J → T.Z) :
    L.Places (fun j => L.unarySub.incl.comp (L.shift (h j))) (τ.fly L h) := by
  intro j _ x
  rw [fly, Spec.comp_sp, Emb.spec_sp, L.incl_axis, land_axis]
  rfl

/-- Existence using the trivial subgroup as a lock. -/
lemma nonempty (can : ∀ L : T.Lock, L.CanFold) : Nonempty (Fold T J) := by
  let L : T.Lock := ⟨⊥, inferInstance, isClosed_singleton⟩
  let := can L
  obtain ⟨g,hg⟩ := L.exists_places (1 : J → T.Z)
  have liftable {X} (x : (T.prod J).pred X) : (L.prodSub J).mem x := by
    refine L.mem_prodSub.mpr fun k hk => ?_
    have : k = 1 := funext hk
    subst k
    exact (T.action J).act_one_app x
  let e := (L.prodSub J).lift (.id _) (fun x => liftable x)
  refine ⟨⟨L.unarySub.incl.spec.comp (g.comp e.spec), ?_⟩⟩
  intro j X x
  let y : L.unary.pred X :=
    ⟨x, (L.axis_mem j x).mp (liftable _)⟩
  change L.unarySub.incl (g.sp (L.axis j y)) = x
  rw [hg]
  have hy := L.unaryAct.act_one_app y
  exact congrArg L.unarySub.incl.app hy

end Fold
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
