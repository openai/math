module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.DAG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Partition

/-!
# Subnetworks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network


open OC Filter
open Classical

variable {s : Scale} {A B : Bundle s} {E I : Type} [Finite I]
variable (d : DAG A B E I)

def ai (U : Set E) : Set A.Slot := d.consume ⁻¹' U
def bo (U : Set E) : Set B.Slot := d.produce ⁻¹' U

def incoming (U : Set E) : Set I := {i | d.dst i ∈ U ∧ d.src i ∉ U}
def outgoing (U : Set E) : Set I := {i | d.src i ∈ U ∧ d.dst i ∉ U}
def link (L R : Set E) : Set I := {i | d.src i ∈ L ∧ d.dst i ∈ R}

abbrev In (U : Set E) := sub A (ai d U) ⊗ᵦ sub d.ins (incoming d U)
abbrev Out (U : Set E) := sub B (bo d U) ⊗ᵦ sub d.outs (outgoing d U)
abbrev Vec (J : Set I) (k : s.ι) := ∀ i : J, (d.wire i).basis k
abbrev Internal (U : Set E) := Vec d (link d U U)

section Values

variable (U : Set E) (e : U) (k : s.ι)

lemma inside {v : E} (h : v = e) : v ∈ U := h.symm ▸ e.2

def nodeIn (a : (In d U).Row k) (z : Internal d U k) :
    (d.inputs e).Row k :=
  (fun i => a.1 ⟨i.1, inside U e i.2⟩,
   fun i =>
    if h : d.src i.1 ∈ U then z ⟨i.1, h, inside U e i.2⟩ else a.2 ⟨i.1, inside U e i.2,h⟩)

def nodeOut (b : (Out d U).Row k) (z : Internal d U k) :
    (d.outputs e).Row k :=
  (fun i => b.1 ⟨i.1, inside U e i.2⟩,
   fun i =>
    if h : d.dst i.1 ∈ U then z ⟨i.1, inside U e i.2,h⟩ else b.2 ⟨i.1, inside U e i.2,h⟩)

variable {F : Type} [CommRing F]

def term (f : d.Nodes F) (b : (Out d U).Row k) (a : (In d U).Row k) (z : Internal d U k) : F :=
  ∏ᶠ e : U, f e k (nodeOut d U e k b z) (nodeIn d U e k a z)

def seg (f : d.Nodes F) : Block F (In d U) (Out d U) :=
  fun k b a => ∑ᶠ z, term d U k f b a z

end Values

section Empty

def emptyIn : Iso (In d ∅) .one :=
  ((emptyIso _ (fun _ => id)).pair (emptyIso _ (fun _ h => h.1))).trans (.left _)

def emptyOut : Iso (Out d ∅) .one :=
  ((emptyIso _ (fun _ => id)).pair (emptyIso _ (fun _ h => h.1))).trans (.left _)

lemma seg_empty {F} [CommRing F] (f : d.Nodes F) (k b a) :
    seg d ∅ f k b a = 1 := by
  let : IsEmpty (link d ∅ ∅) := ⟨fun i => i.2.1⟩
  rw [seg,finsum_unique,term]
  exact finprod_eq_one_of_forall_eq_one (fun i => i.2.elim)

end Empty

section Singleton

variable [LinearOrder E] {d : DAG A B E I}
variable (h : d.Forward) (e : E)

include h

omit [Finite I] in
lemma no_loop (i) (hs : d.src i ∈ ({e} : Set E)) (hd : d.dst i ∈ ({e} : Set E)) : False :=
  (h.edge i).ne ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp hd).symm)

def singleIn : Iso (In d {e}) (d.inputs e) :=
  (Iso.refl _).pair
    (sameIso d.ins (fun i => ⟨fun q => q.1,fun q => ⟨q,fun u => no_loop h e i u q⟩⟩))

def singleOut : Iso (Out d {e}) (d.outputs e) :=
  (Iso.refl _).pair
    (sameIso d.outs (fun i => ⟨fun q => q.1,fun q => ⟨q,fun u => no_loop h e i q u⟩⟩))

lemma seg_single {F} [CommRing F] (f : d.Nodes F) (k b a) :
    seg d {e} f k b a = f e k ((singleOut h e).row k b) ((singleIn h e).row k a) := by
  let : IsEmpty (link d {e} {e}) := ⟨fun i => no_loop h e i.1 i.2.1 i.2.2⟩
  rw [seg,finsum_unique,term,finprod_unique]
  congr 1
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [nodeOut]
    rw [dite_eq_right (no_loop h e i.1 i.2)]
    rfl
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [nodeIn]
    rw [dite_eq_right (fun h' => no_loop h e i.1 h' i.2)]
    rfl

end Singleton

section All

def allIn : Iso A (In d Set.univ) :=
  (Iso.right A).symm.trans
    ((allIso _ (by exact fun _ => trivial)).pair
      (emptyIso _ (fun _ h => h.2 trivial)).symm)

def allOut : Iso B (Out d Set.univ) :=
  (Iso.right B).symm.trans
    ((allIso _ (by exact fun _ => trivial)).pair
      (emptyIso _ (fun _ h => h.2 trivial)).symm)

def allLabel (k) : d.Labels k ≃ Internal d Set.univ k where
  toFun z i := z i
  invFun z i := z ⟨i,trivial,trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma seg_all {F} [CommRing F] (f : d.Nodes F) (k b a) :
    seg d Set.univ f k ((allOut d).row k b) ((allIn d).row k a) =
      d.contract f k b a := by
  rw [seg,DAG.contract, ← finsum_comp_equiv (allLabel d k)]
  refine finsum_congr fun z => ?_
  rw [term, ← finprod_comp_equiv (Equiv.Set.univ E)]
  refine finprod_congr fun e => ?_
  congr 1
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [nodeOut]
    rw [dite_eq_left (Set.mem_univ _)]
    rfl
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [nodeIn]
    rw [dite_eq_left (Set.mem_univ _)]
    rfl

end All

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network
