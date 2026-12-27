module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Braid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Observe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Market
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Guard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# From braids to vanishing

Scalar via a spare axis. Transfer to words.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open _root_.CategoryTheory CategoryTheory Limits P2 P3 Log SharedCat QSlot TopologicalSpace
open scoped Cut

variable {R : Realization} [R.World] {ℓ p : Nat.Primes}
variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable (S : Sense R ℓ I) {x y : I} {X : Cut Pole} {E G : Cut Seam}

private theorem deck : Grid.Deck S.mat :=
  ⟨S.fplus.frame S.B,_,(S.fplus.isPMat S.B).toIsSheaf⟩

private theorem regular (xy : x ≠ y) (cE : E.val.Compact) :
    Regular S.mat (pair _ x y X E) :=
  (deck S).regular_forest (rooted xy cE).forest

omit [R.World] in
private lemma faithful (m : ℕ) {T U : Subring (End (R.Wmod m))} (h : T ≤ U) :
    (reps _ ⋙ Obj.change (RawOver.enlarge h) ⋙ R.apply m U).Faithful := by
  change (RawOver.enlarge h ⋙ reps _ ⋙ R.apply m U).Faithful
  have : (reps _ ⋙ R.apply m U).Faithful := .of_iso (R.applyReps m U).symm
  infer_instance

private abbrev extend (e : I ↪ J) :=
  Twist.inflateMap (S := Seam) (ordinary (RefinedPole ℓ) R.ref) e

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
private lemma on_edge (e : I ↪ J) :
    (extend (R := R) (ℓ := ℓ) e).cut (seamCut x y E) = seamCut (e x) (e y) E :=
  Subtype.ext (Twist.extend_pair ..)

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
private lemma on_pair (e : I ↪ J) :
    (pair _ x y X E).map (extend (R := R) (ℓ := ℓ) e).cut = pair _ (e x) (e y) X E := by
  simp only [pair,List.map_cons,List.map_nil,on_edge,List.cons.injEq,and_true]
  exact Subtype.ext (Twist.extend_unary ..)

private lemma extra (xy : x ≠ y) (cE : E.val.Compact) (cG : G.val.Compact)
    (s : Small p X) (cast : Cast p X E G) (e : I ↪ J) (z : J) (nz : z ∉ Set.range e)
    {B : AxBlock (Refinement.Axis 0) J} (h : S.B.Sub e B) :
    Killed (QSlot S.mat (pair _ x y X E)) (seamCut x y G) := by
  have xy' := e.injective.ne xy
  have n (i : I) : e i ≠ z := fun k => nz ⟨i,k⟩
  have a := S.fplus.isPMat S.B
  have b := S.fplus.isPMat B
  have r := regular (X := X) S xy cE
  have d : (S.fplus.grow e h).Descends (pair _ x y X E) (pair _ (e x) (e y) X E) :=
    Txn.descends _ (Twist.inflateMap_rays _ _ _) a.toIsWeak b.toIsWeak a.conc_high
      r (regular (S.withB B) xy' cE) (fun _ => by rw [on_pair])
  refine observe ((S.fplus.grow e h).qslot d) _ (faithful _ _) (a.qslot r) ?_
  let := Fintype.ofFinite J
  rw [on_edge]
  exact Account.spare ⟨b.toIsSheaf,(R.refine ℓ).fplus_priced S.n B⟩ xy'
    (n _) (n _).symm cE cG s cast

private lemma scalar (xy : x ≠ y) (cE : E.val.Compact) (cG : G.val.Compact)
    (s : Small p X) (cast : Cast p X E G) :
    Killed (QSlot S.mat (pair _ x y X E)) (seamCut x y G) := by
  obtain ⟨u,hu⟩ := (Set.finite_range S.B.ord.k).insert 0 |>.exists_notMem
  rw [Set.mem_insert_iff,not_or] at hu
  let v : Refinement.Axis 0 := ⟨u,hu.1⟩
  have fresh : v ∉ Set.range S.B.k := by
    rintro ⟨i,h⟩
    exact hu.2 ⟨i,congrArg Subtype.val h⟩
  let B : AxBlock _ (WithBot I) := ⟨S.B.k.optionElim v fresh, Set.univ, fun _ => trivial⟩
  have : Finite (WithBot I) := inferInstanceAs (Finite (Option I))
  exact extra S xy cE cG s cast (Refinement.adjoinZ I) ⊥ (by simp)
    (B := B) ⟨Set.subset_univ _,fun _ => rfl⟩

public theorem pass (xy : x ≠ y) (cE : E.val.Compact) (cG : G.val.Compact)
    (a : Cut ℝ) (U : Clopens (PlaceOver (.finite p)))
    (e : X.val = a.val • Pole.sector (.finite p) U)
    (loc : 0 < a.val → ∀ v ∈ U, ∃ (W : Clopens (PlaceOver (.finite p))) (P : Cut Pole),
      v ∈ W ∧ P.val = a.val • Pole.sector (.finite p) W ∧ Cast p P E G) :
    S.Killed [LegTwist.edgeCut x y E, STw.ordPin ℓ x X] (LegTwist.edgeCut x y G) := by
  obtain rfl : X = wedge a U := Subtype.ext e
  have k : Killed (QSlot S.mat (pair _ x y (wedge a U) E)) (seamCut x y G) := by
    let := Fintype.ofFinite I
    apply patch a (deck S) x _ U
    intro pos v hv
    obtain ⟨W,P,m,w,c⟩ := loc pos v hv
    obtain rfl : P = wedge a W := Subtype.ext w
    exact ⟨W,m, scalar S xy cE cG (small_wedge ..) c⟩
  refine (S.transfer_killed_full (regular S xy cE) {x,y} ?_ ?_ k).res
    (S.restr (List.Perm.swap ..).subset)
  · simp [pair,Set.ncard_pair xy]
  · intro i hi
    let := Fintype.ofFinite I
    obtain ⟨_,hi'⟩ := both (deck S) xy cE (small_wedge p a U) i hi
    exact ⟨_,hi'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
