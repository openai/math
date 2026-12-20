module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Test
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Bloat
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Of
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Pair wires

Identification of the slot-calculus cylinder of a cut on two slots
with the weave-based pair cylinder used in the record test.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Wire
open Sheet Arr Ob Finset Weave

variable {G : Sheet} [G.Tensor] [G.Rectangle]
variable {I J : Type} {M : G.Ob} {U : G.Cut}

private theorem map_prefix {X : I → G.Ob} {l r t} {f : G.Arr}
    (h : Route X (l ++ r) (l ++ t) f) (nd : (l ++ r).Nodup)
    (hu : U ≤ (l.ten X).full) :
    f.map (U * (r.ten X).full) = U * (t.ten X).full := by
  obtain ⟨a,ha⟩ := Route.exists_of_perm X ((List.perm_append_left_iff _).mp h.perm)
  rw [h.unique (.mul (.id _) ha) nd, ← ha.on.src, map_id_mul hu le_rfl,
    map_full rfl, ha.iso.epi.im, ha.on.tgt]

private theorem map_into [Fintype I] [Fintype J] (b : I ↪ J) {t} {f : G.Arr}
    (h : Route (fun _ => M) (univ.toList.map b ++ t) univ.toList f)
    (hu : U ≤ (M.letter I 1).full) :
    f.map (U * (t.ten fun _ => M).full) = M.bloat b 1 U := by
  have r := route_splitTen (fun _ => M) (Rest.split b)
  rw [← peel_splitTen] at r
  have hf : f.tgt = (M.extract b 1).src := h.on.tgt.trans r.on.src.symm
  apply ((iso_extract M b 1).mono.map_inj ?_ ?_).mp
  · rw [map_extract_bloat b hu, ← map_comp]
    simpa [extract] using map_prefix (r.comp h) (h.perm.symm.nodup univ.nodup_toList)
      (U := U) (by simpa using hu)
  · rw [← hf]; wt
  · wt

@[expose] public noncomputable section

def sides : Unit ⊕ Unit ≃ Bool := Equiv.boolEquivPUnitSumPUnit.symm

def pair (M : G.Ob) : G.Arr := M.peel sides 1 1

def duo (i j : J) : Bool ↪ J × Bool where
  toFun b := (if b then j else i, b)
  inj' _ _ h := congrArg Prod.snd h

end

omit [G.Rectangle] in
public theorem unit (M : G.Ob) : M.letter Unit 1 = M := by
  simp [Finset.univ_unique]

omit [G.Rectangle] in
public theorem pair_on (M : G.Ob) :
    pair M :ₒ M.letter Bool 1 ⟶ M * M :=
  ⟨by rw [pair, src_peel, mul_one], by rw [pair, tgt_peel, unit]⟩

omit [G.Rectangle] in
public theorem pair_iso (M : G.Ob) : (pair M).Iso := iso_peel ..

omit [G.Rectangle] in
private theorem pair_route (M : G.Ob) :
    Route (fun _ => M) univ.toList [false,true] (pair M) := by
  rw [pair, peel_splitTen]
  simpa [univ_unique] using! route_splitTen (fun _ => M) sides

variable [Fintype J]

public theorem cyl (i j : J) (hu : U ≤ (M.letter Bool 1).full) :
    (of (fun _ => M)).pairCyl i j ((pair M).map U) = M.bloat (duo i j) 1 U := by
  classical
  let X := fun _ : J × Bool => M
  let V := of X
  let f := V.pairMul i j ⊚ pair M
  let s := pairSites i j
  have hf : Route X (univ.toList.map (duo i j)) s.toList f := by
    refine Route.comp ?_ (Route.map (pair_route M))
    simpa using! route_of_mul X (s := {(i,false)}) (t := {(j,true)}) (by simp)
  have hv := route_of_mul X (disjoint_compl_right (a := s))
  rw [Finset.union_compl] at hv
  have eq := map_into (duo i j) (hv.comp (hf.mul (.id _))) hu
  have ub : U ≤ f.src.full := by simpa [hf.on.src, X] using hu
  rw [map_comp, map_mul_id ub le_rfl] at eq
  rw [show f = V.pairMul i j ⊚ pair M from rfl, map_comp] at eq
  exact eq

end OAI.NumberTheory.BSD.RADCOM.C10.Wire
