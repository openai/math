module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Segment

/-!
# Splitting slots at a cut
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network


open OC Filter
open Classical

variable {s : Scale} {A B : Bundle s} {E I : Type}
variable (d : DAG A B E I)

/-- A cut, with no backwards links. -/
structure Cut (U L R : Set E) : Prop extends Part U L R where
  no : ∀ i : I, d.src i ∈ R → d.dst i ∈ L → False

def high (U R : Set E) : Set I := {i | d.dst i ∈ R ∧ d.src i ∉ U}
def low (U L : Set E) : Set I := {i | d.src i ∈ L ∧ d.dst i ∉ U}

namespace Cut

variable {d : DAG A B E I}
variable {U L R : Set E}
variable (c : Cut d U L R)
include c

lemma hi : Part (incoming d R) (high d U R) (link d L R) := by
  have u := c.union
  have δ := c.disj
  constructor
  · ext i
    simp only [incoming,high,link,Set.mem_union,Set.mem_ofPred_eq,u]
    specialize δ (d.src i)
    tauto
  · rintro i ⟨_,h⟩ ⟨g,_⟩
    exact h (c.left g)

lemma lo : Part (outgoing d L) (low d U L) (link d L R) := by
  have u := c.union
  constructor
  · ext i
    simp only [outgoing,low,link,Set.mem_union,Set.mem_ofPred_eq,u]
    have := c.disj (d.dst i)
    tauto
  · rintro i ⟨_,h⟩ ⟨_,g⟩
    exact h (c.right g)

lemma inp : Part (incoming d U) (incoming d L) (high d U R) := by
  constructor
  · ext i
    simp only [incoming,high,Set.mem_union,Set.mem_ofPred_eq,c.union]
    have := c.no i; tauto
  · exact fun _ h g => c.disj _ h.1 g.1

lemma out : Part (outgoing d U) (low d U L) (outgoing d R) := by
  constructor
  · ext i
    simp only [outgoing,low,Set.mem_union,Set.mem_ofPred_eq,c.union]
    have := c.no i; tauto
  · exact fun _ h g => c.disj _ h.1 g.1

lemma links₁ : Part (link d U U) (link d L U) (link d R R) := by
  constructor
  · ext i
    simp only [link,Set.mem_union,Set.mem_ofPred_eq,c.union]
    have := c.no i; tauto
  · exact fun _ h g => c.disj _ h.1 g.1

lemma links₂ : Part (link d L U) (link d L L) (link d L R) := by
  constructor
  · ext i
    simp only [link,Set.mem_union,Set.mem_ofPred_eq,c.union]
    tauto
  · exact fun _ h g => c.disj _ h.2 g.2

lemma pre {α : Type} (f : α → E) : Part (f ⁻¹' U) (f ⁻¹' L) (f ⁻¹' R) :=
  ⟨by rw [c.union,Set.preimage_union], fun _ => c.disj _⟩

end Cut

variable [Finite I]

abbrev H (U R : Set E) := sub A (ai d R) ⊗ᵦ sub d.ins (high d U R)
abbrev G (U L : Set E) := sub B (bo d L) ⊗ᵦ sub d.outs (low d U L)

namespace Cut

variable {d : DAG A B E I}
variable {U L R : Set E}
variable (c : Cut d U L R)

def splitIn : Iso (In d U) (In d L ⊗ᵦ H d U R) :=
  ((c.pre _).iso.pair c.inp.iso).trans (grid ..)

def splitOut : Iso (Out d U) (G d U L ⊗ᵦ Out d R) :=
  ((c.pre _).iso.pair c.out.iso).trans (grid ..)

def upper : Iso (In d R) (H d U R ⊗ᵦ sub d.ins (link d L R)) :=
  ((Iso.refl _).pair c.hi.iso).trans (.symm (.assoc ..))

def lower : Iso (Out d L) (G d U L ⊗ᵦ sub d.outs (link d L R)) :=
  ((Iso.refl _).pair c.lo.iso).trans (.symm (.assoc ..))

def label (k) :
    Internal d U k ≃ Vec d (link d L R) k × (Internal d L k × Internal d R k) :=
  (c.links₁.tuple (fun i => (d.wire i).basis k)).trans <|
    ((c.links₂.flip.tuple (fun i => (d.wire i).basis k)).prodCongr (.refl _)).trans (.prodAssoc ..)

section Nodes

variable (k : s.ι) (a : (In d U).Row k) (b : (Out d U).Row k) (z : Internal d U k)
include c

lemma in_L (e : L) :
    nodeIn d U ⟨e,c.left e.2⟩ k a z =
      nodeIn d L e k (c.splitIn.row k a).1 (c.label k z).2.1 := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [nodeIn]
  have hd : d.dst i ∈ L := inside L e i.2
  by_cases hs : d.src i ∈ L
  · rw [dite_eq_left (c.left hs),dite_eq_left hs]; rfl
  · rw [dite_eq_right (fun h => (c.cases h).elim hs (fun g => c.no _ g hd)), dite_eq_right hs]
    rfl

lemma in_R (e : R) (a' : (In d R).Row k)
    (ha : c.upper.row k a' = ((c.splitIn.row k a).2,(c.label k z).1)) :
    nodeIn d U ⟨e,c.right e.2⟩ k a z =
      nodeIn d R e k a' (c.label k z).2.2 := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · funext i
    let j : ai d R := ⟨i.1,inside R e i.2⟩
    exact congrArg (fun t => t.1.1 j) ha.symm
  simp only [nodeIn]
  have hd := inside R e i.2
  by_cases hs : d.src i ∈ R
  · rw [dite_eq_left (c.right hs),dite_eq_left hs]; rfl
  rw [dite_eq_right hs]
  by_cases hu : d.src i ∈ U
  · rw [dite_eq_left hu]
    let j : link d L R := ⟨i.1,(c.cases hu).resolve_right hs,hd⟩
    exact congrArg (fun t => t.2 j) ha.symm
  · rw [dite_eq_right hu]
    let j : high d U R := ⟨i.1,hd,hu⟩
    exact congrArg (fun t => t.1.2 j) ha.symm

lemma out_R (e : R) :
    nodeOut d U ⟨e,c.right e.2⟩ k b z =
      nodeOut d R e k (c.splitOut.row k b).2 (c.label k z).2.2 := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [nodeOut]
  have hd : d.src i ∈ R := inside R e i.2
  by_cases hs : d.dst i ∈ R
  · rw [dite_eq_left (c.right hs),dite_eq_left hs]; rfl
  · rw [dite_eq_right (fun h => (c.cases h).elim (c.no _ hd) hs), dite_eq_right hs]
    rfl

lemma out_L (e : L) (b' : (Out d L).Row k)
    (hb : c.lower.row k b' = ((c.splitOut.row k b).1,(c.label k z).1)) :
    nodeOut d U ⟨e,c.left e.2⟩ k b z =
      nodeOut d L e k b' (c.label k z).2.1 := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · funext i
    let j : bo d L := ⟨i.1,inside L e i.2⟩
    exact congrArg (fun t => t.1.1 j) hb.symm
  simp only [nodeOut]
  have hd := inside L e i.2
  by_cases hs : d.dst i ∈ L
  · rw [dite_eq_left (c.left hs),dite_eq_left hs]; rfl
  rw [dite_eq_right hs]
  by_cases hu : d.dst i ∈ U
  · rw [dite_eq_left hu]
    let j : link d L R := ⟨i.1,hd,(c.cases hu).resolve_left hs⟩
    exact congrArg (fun t => t.2 j) hb.symm
  · rw [dite_eq_right hu]
    let j : low d U L := ⟨i.1,hd,hu⟩
    exact congrArg (fun t => t.1.2 j) hb.symm

end Nodes

variable {F : Type} [CommRing F]

private lemma sum_split {Z X Y Y' : Type} [Finite X] [Finite Y] [Finite Y']
    (e : Z ≃ X × (Y × Y')) (f : Z → F) (l : X → Y → F) (r : X → Y' → F)
    (h : ∀ z, f z = l (e z).1 (e z).2.1 * r (e z).1 (e z).2.2) :
    ∑ᶠ z, f z = ∑ᶠ x, (∑ᶠ j, r x j) * ∑ᶠ i, l x i := by
  let := Fintype.ofFinite X; let := Fintype.ofFinite Y; let := Fintype.ofFinite Y'
  rw [← finsum_comp_equiv e.symm]
  simp only [h,Equiv.apply_symm_apply,finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

def bottomSeg (f : d.Nodes F) : Block F (In d L) (G d U L ⊗ᵦ sub d.outs (link d L R)) :=
  fun k b a => seg d L f k ((c.lower.row k).symm b) a

def topSeg (f : d.Nodes F) : Block F (H d U R ⊗ᵦ sub d.ins (link d L R)) (Out d R) :=
  fun k b a => seg d R f k b ((c.upper.row k).symm a)

theorem split [Finite E] (f : d.Nodes F) (k b a) :
    seg d U f k b a =
      let a' := c.splitIn.row k a
      let b' := c.splitOut.row k b
      ∑ᶠ x, c.topSeg f k b'.2 (a'.2,x) * c.bottomSeg f k (b'.1,x) a'.1 := by
  dsimp only [topSeg,bottomSeg,seg]
  refine sum_split (c.label k) _ _ _ fun z => ?_
  rw [term, c.toPart.prod]
  refine congrArg₂ (· * ·) (finprod_congr fun e => ?_) (finprod_congr fun e => ?_)
  · exact congrArg₂ (f e k) (c.out_L _ _ _ _ _ (Equiv.apply_symm_apply ..)) (c.in_L ..)
  · exact congrArg₂ (f e k) (c.out_R ..) (c.in_R _ _ _ _ _ (Equiv.apply_symm_apply ..))

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network
