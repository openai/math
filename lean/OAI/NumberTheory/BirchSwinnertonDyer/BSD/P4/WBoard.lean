module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site

/-!
# Testing regions built from forests

A board consists of a list of pins (at roots), and spokes
connecting children to parents. Thus it is a disjoint union of trees
with at most one pin on each (possibly at different places). An
operation may use

* pin keys anywhere on a pinned component, at its place;
* edge keys on spokes;
* edge keys from iterating triangle completion.

Projections and tests include all connected components at once.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

structure WBoard (I : Type) where
  pins : List (I × Place ℚ × Cut Pole)
  edges : List (I × I × Cut Seam)

namespace WBoard
variable {I : Type} (B : WBoard I)

def Levels : Prop :=
  ∃ depth : I → ℕ, ∀ ⦃i r e⦄, (i,r,e) ∈ B.edges → depth r < depth i

structure WFAt (p : Nat.Primes) : Prop where
  pin {r v q} : (r,v,q) ∈ B.pins → (WZone.pin r v q).WFAt p
  edge {i r e} : (i,r,e) ∈ B.edges → e.val.Compact
  nodup : ((B.pins.map Prod.fst) ++ (B.edges.map Prod.fst)).Nodup
  levels : B.Levels

def Labels (g : I → GQ) : Prop :=
  (∀ ⦃r v q⦄, (r,v,q) ∈ B.pins → (WZone.pin r v q).Labels g) ∧
  (∀ ⦃i r e⦄, (i,r,e) ∈ B.edges → (WZone.edge i r e).Labels g)

inductive Fits : WKey I → Prop
  | glob : Fits .glob
  | pin {r v q s} : (r,v,q) ∈ B.pins → Fits (.pin r v s)
  | along {i r e v s} : Fits (.edge i r e) → Fits (.pin r v s) → Fits (.pin i v s)
  | spoke {i r e f} : (i,r,e) ∈ B.edges → e ≤ f → Fits (.edge i r f)
  | third {i j r e f h} : Fits (.edge i r e) → Fits (.edge j r f) → i ≠ j →
      (h : Cut Seam).val.Compact →
      Triangles.triangle (revCut e).val (revCut f).val h.val → Fits (.edge i j h)
  | rev {k} : Fits k → Fits k.rev

open LegTwist

def cuts : List (Cut (TT I)) :=
  (B.pins.map fun a => pinCut a.1 a.2.2) ++
  (B.edges.map fun a => edgeCut a.1 a.2.1 a.2.2)

def scuts (p : Nat.Primes) : List (Cut (STw p I)) :=
  (B.pins.map fun a => STw.ordPin p a.1 a.2.2) ++
  (B.edges.map fun a => edgeCut a.1 a.2.1 a.2.2)

variable (p : Nat.Primes)

lemma scuts_eq :
    B.scuts p = B.cuts.map (TMap.ofHom (STw.ofTT p)).cut := by
  simp [scuts, cuts, Function.comp_def, STw.ofTT_cut_pinCut, STw.ofTT_cut_edgeCut]

lemma pin_mem {r v q} (h : (r,v,q) ∈ B.pins) : STw.ordPin p r q ∈ B.scuts p :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)

lemma edge_mem {i r e} (h : (i,r,e) ∈ B.edges) : edgeCut i r e ∈ B.scuts p :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)

lemma forall_scuts {P : Cut (STw p I) → Prop} :
    (∀ c ∈ B.scuts p, P c) ↔
      (∀ ⦃r v q⦄, (r,v,q) ∈ B.pins → P (STw.ordPin p r q)) ∧
      (∀ ⦃i r e⦄, (i,r,e) ∈ B.edges → P (edgeCut i r e)) := by
  simp only [scuts, List.mem_append, or_imp, forall_and, List.forall_mem_map, Prod.forall]

variable {B p}

@[simp] lemma fits_rev {k} : B.Fits k.rev ↔ B.Fits k :=
  ⟨fun h => by simpa using h.rev, Fits.rev⟩

lemma Fits.spoke_rev {i r e f} (he : (i,r,e) ∈ B.edges) (h : revCut e ≤ f) :
    B.Fits (.edge r i f) := by
  rw [← fits_rev]
  exact .spoke he (by simpa using WZone.revCut_mono h)

lemma Fits.leaf {i r e v q s} (he : (i,r,e) ∈ B.edges) (hq : (r,v,q) ∈ B.pins) :
    B.Fits (.pin i v s) :=
  .along (.spoke he le_rfl) (.pin hq)

lemma Fits.triangle {i j r e f h} (he : (i,r,e) ∈ B.edges) (hf : (j,r,f) ∈ B.edges)
    (ne : i ≠ j) (hc : (h : Cut Seam).val.Compact)
    (ht : Triangles.triangle (revCut e).val (revCut f).val h.val) :
    B.Fits (.edge i j h) :=
  .third (.spoke he le_rfl) (.spoke hf le_rfl) ne hc ht

lemma Levels.star (root : ∀ ⦃i r e⦄, (i,r,e) ∈ B.edges → r ∉ B.edges.map Prod.fst) :
    B.Levels := by
  classical
  refine ⟨fun i => if i ∈ B.edges.map Prod.fst then 1 else 0, ?_⟩
  intro i r e he
  have hi : i ∈ B.edges.map Prod.fst := List.mem_map_of_mem he
  beta_reduce
  rw [_root_.ite_eq_left hi, _root_.ite_eq_right (root he)]
  decide

lemma WFAt.ne {i r e} (h : B.WFAt p) (he : (i,r,e) ∈ B.edges) : i ≠ r := by
  obtain ⟨_,hd⟩ := h.levels
  rintro rfl
  exact lt_irrefl _ (hd he)

end WBoard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
