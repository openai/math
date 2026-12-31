module

public import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
public import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit
import OAI.NumberTheory.Langlands.Meter.Split
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Extending a frame by finitely many levels of compatible split scores

Useful even in the presence of a second, incompatible set of split scores:
given a common guard family, first take a finite frame for levels compatible
with the whole guard family; then fork into further refinements keeping track
of compatibility separately.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.CellFrame

open Set Meter

variable {L : Type*} [CompleteLattice L]

open scoped Classical in
/-- One-cell frame. -/
@[expose]
def oneCell : CellFrame L Unit where
  toFun s := if () ∈ s then ⊤ else ⊥
  map_sup' s t := by by_cases hs : () ∈ s <;> simp [hs]
  map_inf' s t := by by_cases hs : () ∈ s <;> simp [hs]
  map_top' := by simp
  map_bot' := by simp

variable [Ranked L] [CutOK L] {ι : Type}

/-- Every block splits for measurements in S. -/
@[expose]
def ReadyFor (A : CellFrame L ι) (S : Set (Biscore L)) : Prop :=
  ∀ ⦃P⦄, P ∈ S → ∀ s, P.Splits (A s)

theorem ready_oneCell (S : Set (Biscore L)) : ReadyFor oneCell S := by
  classical
  intro P _ s
  change P.Splits (if () ∈ s then ⊤ else ⊥)
  split
  · exact P.splits_top
  · exact P.splits_bot

theorem ReadyFor.mono {A : CellFrame L ι} {S T : Set (Biscore L)}
    (h : A.ReadyFor S) (hT : T ⊆ S) : A.ReadyFor T :=
  fun _ hp => h (hT hp)

/-- One binary extension. -/
private theorem split_one {A : CellFrame L ι} {S : Set (Biscore L)}
    (h : A.ReadyFor S)
    {a b : L} (hbin : ∀ s, Binary a b (A s)) (hc : IsCompl a b)
    (hs : ∀ P ∈ S, P.Splits a ∧ P.Splits b) :
    ∃ B : CellFrame L (ι ⊕ ι), B.ReadyFor S ∧
      B.push (Sum.elim id id) = A ∧ a ∈ range B := by
  let f (s : Set (ι ⊕ ι)) :=
    A (Sum.inl ⁻¹' s) ⊓ a ⊔ A (Sum.inr ⁻¹' s) ⊓ b
  have fu s t : f (s ∪ t) = f s ⊔ f t := by
    unfold f
    rw [preimage_union, preimage_union, union, union,
      (hbin _).sup_inf (hbin _) hc.1, (hbin _).symm.sup_inf (hbin _).symm hc.1.symm,
      sup_sup_sup_comm]
  have fa s : f s ⊓ a = A (Sum.inl ⁻¹' s) ⊓ a :=
    Binary.sup_inf_cancel hc.1 inf_le_right inf_le_right
  have fb s : f s ⊓ b = A (Sum.inr ⁻¹' s) ⊓ b := by
    unfold f
    rw [sup_comm]
    exact Binary.sup_inf_cancel hc.1.symm inf_le_right inf_le_right
  have fbinary s : Binary a b (f s) :=
    (Binary.of_le_left inf_le_right).sup (Binary.of_le_right inf_le_right)
  have fi s t : f (s ∩ t) = f s ⊓ f t := by
    rw [← (fbinary s).inf (fbinary t) hc]
    rw [← fbinary (s ∩ t), fa, fb, preimage_inter, preimage_inter, inter, inter,
      inf_inf_distrib_right, inf_inf_distrib_right _ _ b, ← fa, ← fb, ← fa, ← fb,
      ← inf_inf_distrib_right, ← inf_inf_distrib_right]
  let B : CellFrame L (ι ⊕ ι) :=
    { toFun := f, map_sup' := fu, map_inf' := fi
      map_top' := show f Set.univ = ⊤ by simp [f, hc.sup_eq_top]
      map_bot' := show f ∅ = ⊥ by simp [f] }
  refine ⟨B, ?_, ?_, ?_⟩
  · intro P hp s
    exact ((h hp _).inf (hs P hp).1).sup ((h hp _).inf (hs P hp).2)
  · exact CellFrame.ext fun s => hbin s
  · refine ⟨range Sum.inl, ?_⟩
    change f _ = _
    simp [f]

variable {S : Set (Biscore L)}

private def Readable (S : Set (Biscore L)) (x : L) : Prop :=
  x = ⊥ ∨ x = ⊤ ∨ ∃ P ∈ S, (∀ Q ∈ S, Q.Comm P) ∧ ∃ t, x = P.pos.ge t ∨ x = P.pos.gt t

private theorem readable_one [Fintype ι] {A : CellFrame L ι}
    (h : A.ReadyFor S) {x} (hx : Readable S x) :
    ∃ (κ : Type) (_ : Fintype κ) (B : CellFrame L κ) (p : κ → ι),
      B.ReadyFor S ∧ B.push p = A ∧ x ∈ range B := by
  rcases hx with rfl|rfl|⟨P,hp,hc,t,rfl|rfl⟩
  · exact ⟨_, inferInstance, _, id, h,rfl,_, A.empty⟩
  · exact ⟨_, inferInstance, _, id, h,rfl,_, A.univ⟩
  · obtain ⟨B,hB⟩ := split_one h (fun s => h hp s t) (P.isCompl t)
      (fun Q hq => ⟨(hc Q hq).1 _, (hc Q hq).2.gt _⟩)
    exact ⟨_,inferInstance,B,_, hB⟩
  · have hb s : Binary (P.pos.gt t) (P.neg.ge (-t)) (A s) := by
      have : Binary ((-P).pos.ge (-t)) ((-P).neg.gt (- -t)) (A s) := (h hp s).flip _
      simpa using this.symm
    obtain ⟨B,hB⟩ := split_one h hb (P.isCompl' t)
      (fun Q hq => ⟨(hc Q hq).1.gt _, (hc Q hq).2 _⟩)
    exact ⟨_,inferInstance,B,_, hB⟩

private theorem readable_many [Fintype ι] {A : CellFrame L ι}
    (h : A.ReadyFor S) {R : Set L} (hf : R.Finite) (hr : ∀ x ∈ R, Readable S x) :
    ∃ (κ : Type) (_ : Fintype κ) (B : CellFrame L κ) (p : κ → ι),
      B.ReadyFor S ∧ B.push p = A ∧ R ⊆ range B := by
  induction R, hf using Set.Finite.induction_on with
  | empty => exact ⟨_,inferInstance,_,id,h,rfl,empty_subset _⟩
  | @insert x R hx hf ih =>
    obtain ⟨κ,_,B,p,hB,rfl,hR⟩ := ih fun y hy => hr _ (mem_insert_of_mem _ hy)
    obtain ⟨κ',_,C,q,hC,rfl,hx⟩ := readable_one hB (hr _ (mem_insert _ _))
    refine ⟨_,inferInstance,C,p ∘ q,hC,rfl,insert_subset hx ?_⟩
    intro y hy
    obtain ⟨s,rfl⟩ := hR hy
    exact ⟨q ⁻¹' s,rfl⟩

/-- A request to display a score with the frame. Its origin must
be a suitable split measurement. -/
@[expose]
def DisplaysFrom (S : Set (Biscore L)) (f : Score2 L) : Prop :=
  f.FiniteStep ∧ ∃ P ∈ S, (∀ Q ∈ S, Q.Comm P) ∧
    ∃ φ hφ, f.toScore = P.pos.map φ hφ

private theorem readable_of_displays {f} (h : DisplaysFrom S f) (t) :
    Readable S (f.ge t) := by
  obtain ⟨-,P,hp,hc,φ,hφ,e⟩ := h
  have g := P.pos.realizes.map φ hφ
  rw [e, ← g.cut_ge t]
  rcases (g.event_ge t).real_cases with eq|eq|⟨u,eq⟩|⟨u,eq⟩
  · left; rw [eq]; simp
  · right; left; rw [eq]; simp
  · right; right; rw [eq]; exact ⟨P,hp,hc,u,.inl (by simp)⟩
  · right; right; rw [eq]; exact ⟨P,hp,hc,u,.inr (by simp)⟩

/-- Refine a frame to display finitely many requested scores,
respecting the guard measurements. -/
theorem ReadyFor.extend [Finite ι] {A : CellFrame L ι}
    (h : A.ReadyFor S) {J : Type*} [Finite J] (f : J → Score2 L)
    (hf : ∀ j, DisplaysFrom S (f j)) :
    ∃ (κ : Type) (_ : Fintype κ) (B : CellFrame L κ) (p : κ → ι),
      B.ReadyFor S ∧ B.push p = A ∧ ∀ j, ∃ g, B.point g = f j := by
  let := Fintype.ofFinite ι
  let R := ⋃ j, range (f j).ge
  have hr : ∀ x ∈ R, Readable S x := by
    intro x hx
    obtain ⟨j,t,rfl⟩ := mem_iUnion.mp hx
    exact readable_of_displays (hf j) _
  obtain ⟨κ,i,B,p,hB,hp,r⟩ := readable_many h (finite_iUnion fun j => (hf j).1) hr
  exact ⟨κ,i,B,p,hB,hp,fun j => B.exists_point _ fun t =>
    r (mem_iUnion.mpr ⟨j,_,rfl⟩)⟩

end OAI.NumberTheory.Langlands.CellFrame
