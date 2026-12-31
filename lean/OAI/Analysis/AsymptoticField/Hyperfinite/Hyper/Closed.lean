module

public import OAI.Analysis.AsymptoticField.Saturation
public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.KSet

/-!
# Predicates on hyper-objects

On `Hyper α`, predicates (including set membership) are nearly
internal precisely when internal. In particular, the corresponding
sets satisfy both `KSet` and `OpenRep`.

Here `Hyper.Closed` is type-definability by countably many internal
predicates (cf. `NClosed` on sequences).
The tactic `hyper_closed` proves it for the fragment built from
internal predicates and slowness bounds, with quantifiers.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Hyperfinite.Hyper

variable {α β : Type}

/-! ## Internal predicates -/

section

open Set

theorem ni_iff_internal {p : Hyper α → Prop} :
    NearlyInternal p ↔ NInternal (fun x => p (mk x)) := by
  constructor
  · rintro ⟨P, h⟩
    exact ⟨P, fun _ => represents_prop_iff.mp (h trivial rfl)⟩
  · rintro ⟨P, h⟩
    refine ⟨P, ?_⟩
    rintro x _ - (rfl : mk _ = _)
    exact represents_prop_iff.mpr (h x)

variable {S : Set (Hyper α)}

theorem kSet_of_ni (h : NearlyInternal (fun x => x ∈ S)) : KSet S := by
  obtain ⟨P, h⟩ := ni_iff_internal.mp h
  refine ⟨fun i => {a | P i a}, fun u _ => ⟨mk u, rfl⟩, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨_, (h _).mp (by simpa only [mk_seq]), x.mk_seq⟩
  · rintro ⟨u, hu, (rfl : mk _ = _)⟩
    exact (h _).mpr hu

theorem openRep_of_ni (h : NearlyInternal (fun x => x ∈ S)) : OpenRep S :=
  (ni_iff_internal.mp h).isOpen.congr fun x => Rep.mem_iff (show Represents x (mk x) from rfl)

theorem kSet_univ : KSet (univ : Set (Hyper α)) :=
  kSet_of_ni (NearlyInternalOn.const True)

variable [Preorder α]

theorem kSet_Iio (x : Hyper α) : KSet (Iio x) :=
  kSet_of_ni (NearlyInternalOn.cut_lt NearlyInternalOn.id (.const _))

theorem kSet_Iic (x : Hyper α) : KSet (Iic x) :=
  kSet_of_ni (NearlyInternalOn.cut_le NearlyInternalOn.id (.const _))

theorem openRep_Iio (x : Hyper α) : OpenRep (Iio x) :=
  openRep_of_ni (NearlyInternalOn.cut_lt NearlyInternalOn.id (.const _))

theorem openRep_Iic (x : Hyper α) : OpenRep (Iic x) :=
  openRep_of_ni (NearlyInternalOn.cut_le NearlyInternalOn.id (.const _))

end

/-! ## Countable type-definability -/

/-- Predicate cut out by countably many internal predicates. -/
def Closed (P : Hyper α → Prop) : Prop := NClosed (fun x => P (mk x))

theorem diagonal {ι : Type*} [Countable ι] {P : ι → Hyper α → Prop}
    (hc : ∀ i, Closed (P i))
    (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, P i x) :
    ∃ x, ∀ i, P i x := by
  unfold Closed at hc
  obtain ⟨x, hx⟩ := saturation_countable hc (fun s => by
    obtain ⟨x, hx⟩ := h s
    exact ⟨x.seq, by simpa only [mk_seq]⟩)
  exact ⟨_, hx⟩

namespace Closed

variable {P Q : Hyper α → Prop}

theorem and (p : Closed P) (q : Closed Q) : Closed (fun x => P x ∧ Q x) :=
  NClosed.and p q

theorem or (p : Closed P) (q : Closed Q) : Closed (fun x => P x ∨ Q x) :=
  NClosed.or p q

theorem imp (p : NInternal (fun x => P (mk x))) (q : Closed Q) : Closed (fun x => P x → Q x) :=
  (NInternal.isOpen p).imp q

theorem of_int (p : NInternal (fun x => P (mk x))) : Closed P :=
  NInternal.closed p

theorem intPred (r : RepresentativeSequence (α → Prop))
    (h : ∀ x, Transfer.Form (P (mk x)) (fun i => r i (x i))) :
    NInternal (fun x => P (mk x)) :=
  ⟨r, h⟩

variable {R : Hyper α → Hyper β → Prop}

open Filter

theorem all (h : Closed (fun x : Hyper (α × β) =>
    R (Germ.map Prod.fst x) (Germ.map Prod.snd x))) :
    Closed (fun x => ∀ y, R x y) := by
  have h' : NClosed (fun x => ∀ y, R (mk x) (mk y)) := by
    apply NClosed.forall_seq; exact h
  exact h'.congr fun x => ⟨fun H y => mk_seq y ▸ H y.seq, fun H _ => H _⟩

theorem ex (h : Closed (fun x : Hyper (α × β) =>
    R (Germ.map Prod.fst x) (Germ.map Prod.snd x))) :
    Closed (fun x => ∃ y, R x y) := by
  have h' : NClosed (fun x => ∃ y, R (mk x) (mk y)) := by
    apply NClosed.exists_seq; exact h
  exact h'.congr fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨y, h⟩ => ⟨y.seq, by rwa [mk_seq]⟩⟩

theorem slow [Scale] [SeminormedAddCommGroup β] (f : Hyper α → Hyper β)
    (g : RepresentativeSequence (α → β))
    (h : ∀ x, Transfer.Term (f (mk x)) (fun i => g i (x i))) :
    Closed (fun x => (f x).Slow) := by
  apply ((LocalSeq.of g).closed_growth (LocalSeq.of (fun _ _ => 1))).congr
  intro x
  beta_reduce
  rw [← h, slow_mk]; rfl

end Closed
end Hyperfinite.Hyper
end

public meta section
namespace Hyperfinite.Hyper.Closed

open Lean Meta Elab Tactic Transfer Filter

def internalProof (α P : Expr) : MetaM Expr :=
  withLocalDeclD `xs (mkApp (mkConst ``RepresentativeSequence [.succ .zero]) α) fun xs => do
    let w ← lower (mkApp P (mkApp2 (mkConst ``mk) α xs))
    return mkApp4 (mkConst ``intPred) α P (← localize α xs w.seq) (← mkLambdaFVars #[xs] w.pf)

/-- Recurse on the "closed" fragment, calling into the transfer tactic
when we reach subexpressions that should be internal (including to
produce internal functions at the `slow` rule). At a quantifier, the
recursive call changes the ambient type to a product. -/
partial def prove (α P : Expr) : MetaM Expr :=
  withLocalDeclD `x (mkApp (mkConst ``Hyper) α) fun x => do
    checkSystem "hyper_closed"
    let close t := mkLambdaFVars #[x] t
    let binary (lemmaName : Name) (p q : Expr) : MetaM Expr := do
      let p ← close p
      let q ← close q
      let hp ← if lemmaName == ``imp then internalProof α p else prove α p
      return mkApp5 (mkConst lemmaName) α p q hp (← prove α q)
    let quantifier (lemmaName : Name) (type R : Expr) : MetaM Expr := do
      let β ← hyperType type
      let R ← close R
      let pf := mkApp3 (mkConst lemmaName) α β R
      let goal := (← inferType pf).bindingDomain!
      let #[γ, S] := goal.getAppArgs | throwError "unexpected type"
      return mkApp pf (← prove γ S)
    let prop ← whnfHeadPred (mkApp P x) fun t =>
      return !([``Slow, ``LT.lt, ``Germ.LiftPred, ``Germ.LiftRel, ``Not].any t.isAppOf)
    match_expr prop with
    | Slow β sc inst u =>
      let f ← close u
      withLocalDeclD `xs (mkApp (mkConst ``RepresentativeSequence [.succ .zero]) α) fun xs => do
        let w ← lowerTerm β (mkApp f (mkApp2 (mkConst ``mk) α xs))
        return mkAppN (mkConst ``slow)
          #[α, β, sc, inst, f, ← localize α xs w.seq, ← mkLambdaFVars #[xs] w.pf]
    | And p q => binary ``and p q
    | Or p q => binary ``or p q
    | Exists type R => quantifier ``ex type R
    | _ =>
      if prop.isForall then
        let type := prop.bindingDomain!
        if prop.isArrow && (← isProp type) then binary ``imp type prop.bindingBody!
        else quantifier ``all type (mkLambda `y .default type prop.bindingBody!)
      else return mkApp3 (mkConst ``of_int) α P (← internalProof α P)

/-- Prove `Hyper.Closed`, for internal formulas (`transfer` fragment),
also allowing `Slow` on internal expressions in positive contexts
(and, or, quantifiers on hyper-objects, implication with internal antecedent).
Use `mk_iff` and simplify first if needed to replace structure
predicates with conjunctions. -/
elab &"hyper_closed" : tactic => liftMetaTactic fun m => m.withContext do
  let t ← instantiateMVars (← m.getType)
  match_expr t with
  | Closed α P =>
    let pf ← prove α P
    check pf
    unless ← isDefEq t (← inferType pf) do throwError "hyper_closed type mismatch"
    m.assign pf
    return []
  | _ => throwError "expected Hyper.Closed"

end Hyperfinite.Hyper.Closed

end

end OAI.Analysis.AsymptoticField
