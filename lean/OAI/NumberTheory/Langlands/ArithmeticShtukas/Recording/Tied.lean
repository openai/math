module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Drop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Restore
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.FundamentalCurve.LockTie
public import OAI.NumberTheory.Langlands.Junction
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Placement through a tie

At lags where the parent packets separate, the tied child
can be read via a solo. This comparison does not require
choosing a coherent family of specialization maps before
passing to the UL.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open FundamentalCurve WireSys Pulse

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
  (r : Recording L D p)
variable {J J₀ : Type} [Finite J] [Finite J₀] [DecidableEq J]
  (e : J₀ ↪ J) (y : J) (merge : J → J₀)
  (he : ∀ j, j ∈ Set.range e ↔ j ≠ y)
  (hm : Function.LeftInverse merge e)
variable {I : Type} {U : UFrame I} {k : I → J₀ → ℤ}


include he hm in
omit [Finite J] [Finite J₀] [DecidableEq J] in
lemma tied_escape (hk : Lags.Escapes U k) :
    PartialEscape U (fun i => k i ∘ merge) y where
  high j _ := hk.high (merge j)
  sep j j' hj hj' h := by
    obtain ⟨a,rfl⟩ := (he j).mpr hj
    obtain ⟨b,rfl⟩ := (he j').mpr hj'
    simp only [Function.comp_apply,hm _]
    exact hk.sep (fun hab => h (congrArg _ hab))

variable [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  (μ : (L.prod (Option J)).Spec (L.prod (Option J₀)))
  (hμ : ∀ j {X} (x : L.unary.pred X),
    μ.sp (L.axis j x) = L.axis (Option.map merge j) x)

include he hm hμ

variable [RankQuotients.{0}]

/-- A crossing from parent reading lag placements
also reads solo-drops from tied child. -/
theorem rel_tied
    {c : (L.prod (Option J₀)).Junction (fun _ : I => D)} (vc : c.Valid U)
    (root : ∀ j {X} (x : L.unary.pred X),
      c.rel (L.axis j x) (fun i => r.still (L.shift (r.turn 1 (k i) j) x)))
    (g : I → (L.prod (Option J)).Spec (L.prod Bool))
    (hg : ∀ i, r.Solo 1 y (k i ∘ merge) (g i))
    (f : I → (L.prod Bool).Spec D)
    (hf : ∀ i, r.Drop (k i (merge y)) (f i))
    {X} (x : (L.prod (Option J)).pred X) :
    c.rel (μ.sp x) (fun i => (f i).sp ((g i).sp x)) := by
  let h i := (f i).comp (g i)
  have lh (i) : r.Lags 1 (k i ∘ merge) (h i) := by
    have : Function.update (k i ∘ merge) y (k i (merge y)) = k i ∘ merge :=
      Function.update_eq_self y (k i ∘ merge)
    rw [← this]
    exact r.drop_solo 1 (hg i) (hf i)

  obtain ⟨_,⟨Q⟩⟩ := vc.bdd.exists_ul
  let u := vc.emb Q
  have he' (j) : j ∈ Set.range e.optionMap ↔ j ≠ some y := by
    constructor
    · rintro ⟨i,rfl⟩
      cases i
      · simp
      · exact fun hj => (he _).mp ⟨_,rfl⟩ (Option.some.inj hj)
    · cases j
      · exact fun _ => ⟨none,rfl⟩
      · intro hj
        obtain ⟨i,rfl⟩ := (he _).mpr (fun h => hj (congrArg some h))
        exact ⟨some i,rfl⟩

  have : u.spec.comp μ = Q.liftSpec h := by
    refine L.tie_ext _ _ he' (some (merge y)) 1 u _ _ ?_ ?_ ?_
    · intro i _ z
      have : Option.map merge (e.optionMap i) = i := by
        cases i <;> simp [hm _]
      rw [Spec.comp_sp,hμ,this]
      rfl
    · intro _ z
      rw [Spec.comp_sp,hμ,L.unaryAct.act_one_app]
      rfl
    · intro j _ z
      rw [Spec.comp_sp,hμ,UL.liftSpec_sp]
      symm
      apply (vc.rel_iff Q).mp
      refine vc.congr (root _ z) (.of_forall fun i => ?_)
      rw [lh i]
      cases j <;> rfl
  apply (vc.rel_iff Q).mpr
  change _ = (u.spec.comp μ).sp x
  rw [this]; rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
