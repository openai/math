module
public import OAI.NumberTheory.BSD.C11.Mural.Tens
public import OAI.NumberTheory.BSD.Cat.Nary
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.NaryLink
import OAI.NumberTheory.BSD.Cat.NExact

/-! # N-ary tensor product of framed gradings -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Mural

section

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

variable {m : Mural ι X Y} {n : Mural κ X' Y'} {i : ι} {e : ι ≃o κ} {f : X ≅ₒ X'} {g : Y ≅ₒ Y'}
variable {S : C.Obj} {a : S ⟶ₒ X} {b : S ⟶ₒ Y}

theorem Matches.presents (h : m.Matches n e f g) (p : m.Presents i a b) :
    n.Presents (e i) (f.hom ∘ₒ a) (g.hom ∘ₒ b) :=
  ⟨h.tracks.marks p.marks, by rw [Hom.range_comp, p.dom, h.hi]⟩

theorem Matches.presents_of (h : m.Matches n e f g)
    (p : n.Presents (e i) (f.hom ∘ₒ a) (g.hom ∘ₒ b)) : m.Presents i a b := by
  simpa [← Hom.assoc] using h.symm.presents p

theorem exists_matches_left (n : Mural κ X' Y') (e : ι ≃o κ) (f : X ≅ₒ X') (g : Y ≅ₒ Y') :
    ∃ m : Mural ι X Y, m.Matches n e f g :=
  ⟨_, by simpa using
    ((n.matches_reindex e.symm).trans (matches_change _ f.symm g.symm)).symm⟩

private theorem pin_eq_of (h : m.Matches n e f g)
    {u : Y ⟶ₒ Y} {v : Y' ⟶ₒ Y'}
    (sq : Sq g.hom g.hom u v)
    (pin : n.pin (e i) = v) : m.pin i = u := by
  have hh : g.hom ∘ₒ m.pin i = g.hom ∘ₒ u := by rw [← h.pin_comm, pin, sq.w]
  exact Hom.ext fun _ => g.injective (DFunLike.congr_fun hh _)

end

variable {I : Type}

open Classical in
def cellSplit (i : I) (ι : I → Type) [∀ j, PartialOrder (ι j)] :
    (∀ j, ι j) ≃o (ι i × ∀ j : {j // j ≠ i}, ι j) where
  toEquiv := Equiv.piSplitAt i ι
  map_rel_iff' := by
    intro a b
    change (a i ≤ b i ∧ ∀ j : {j // j ≠ i}, a j ≤ b j) ↔ ∀ j, a j ≤ b j
    refine ⟨fun h j => ?_, fun h => ⟨h i,fun j => h j⟩⟩
    by_cases e : j = i
    · rw [e]; exact h.1
    · exact h.2 ⟨j,e⟩

variable [Finite I]
variable {ι : I → Type} [∀ i, PartialOrder (ι i)] [∀ i, Finite (ι i)]
variable {C : Stage} [C.Tensor] [C.TensorFlat] {X Y : I → C.Obj}
variable (m : ∀ i, Mural (ι i) (X i) (Y i))

theorem exists_tensor :
    ∃ n : Mural (∀ i, ι i) (Obj.tensor X) (Obj.tensor Y), ∀ r,
      n.Presents r
        (Hom.tensor fun i => ((m i).net.hi (r i)).incl)
        (Hom.tensor fun i => (m i).paint (r i)) ∧
      n.pin r = Hom.tensor (fun i => (m i).pin (r i)) := by
  induction N : Nat.card I using Nat.strong_induction_on generalizing I with
  | h _ ih =>
    subst_vars
    cases isEmpty_or_nonempty I with
    | inl _ =>
      obtain ⟨n,h⟩ := exists_matches_left (blank (∀ i, ι i) C.unit) (.refl _)
        (tensorEmpty X) (tensorEmpty Y)
      refine ⟨n,fun r => ⟨h.presents_of ?_, pin_eq_of h (tensorEmpty_sq _) (pin_blank ..)⟩⟩
      rw [(tensorEmpty_sq _).w, (tensorEmpty_sq _).w]
      exact (presents_blank ..).comp (tensorEmpty _).surjective
    | inr h =>
      obtain ⟨i⟩ := h
      let J := {j // j ≠ i}
      have lt : Nat.card J < Nat.card I := Finite.card_subtype_lt (x := i) (· rfl)
      obtain ⟨n',hn⟩ := ih _ lt (fun j : J => m j.val) rfl
      obtain ⟨n,h⟩ := exists_matches_left ((m i).tens n') (cellSplit i ι)
        (tensorSplit i X) (tensorSplit i Y)
      refine ⟨n,fun r => ⟨h.presents_of ?_, pin_eq_of h (tensorSplit_sq i _) ?_⟩⟩
      · rw [(tensorSplit_sq i _).w, (tensorSplit_sq i _).w]
        exact (((m i).presents (r i)).tens (hn _).1).comp (tensorSplit i _).surjective
      · rw [pin_tens, (hn _).2]
        rfl

/-- Product framing: the tensor products of presentations present the result. -/
def tensor : Mural (∀ i, ι i) (Obj.tensor X) (Obj.tensor Y) :=
  (exists_tensor m).choose

theorem presents_tensor (r) :
    (tensor m).Presents r
      (Hom.tensor fun i => ((m i).net.hi (r i)).incl)
      (Hom.tensor fun i => (m i).paint (r i)) :=
  ((exists_tensor m).choose_spec r).1

@[simp] theorem pin_tensor (r) :
    (tensor m).pin r = Hom.tensor (fun i => (m i).pin (r i)) :=
  ((exists_tensor m).choose_spec r).2

theorem ink_tensor (r x y) :
    (tensor m).Ink r x y ↔
      ∃ t, (Hom.tensor fun i => ((m i).net.hi (r i)).incl) t = x ∧
        (Hom.tensor fun i => (m i).paint (r i)) t = y :=
  (presents_tensor m r).ink_iff

@[simp] theorem hi_tensor (r) :
    (tensor m).net.hi r = Cut.tensor (fun i => (m i).net.hi (r i)) :=
  (presents_tensor m r).dom.symm

theorem tensor_unique
    {n : Mural (∀ i, ι i) (Obj.tensor X) (Obj.tensor Y)}
    (h : ∀ r, n.Presents r
      (Hom.tensor fun i => ((m i).net.hi (r i)).incl)
      (Hom.tensor fun i => (m i).paint (r i))) :
    n = tensor m :=
  eq_of_presents fun r => ⟨_,_,_,h r,presents_tensor m r⟩

section
variable {m} {S : I → C.Obj} {a : ∀ i, S i ⟶ₒ X i} {b : ∀ i, S i ⟶ₒ Y i} {r : ∀ i, ι i}

theorem Marks.tensor (h : ∀ i, (m i).Marks (r i) (a i) (b i)) :
    (tensor m).Marks r (Hom.tensor a) (Hom.tensor b) := by
  simpa only [← Hom.tensor_comp, incl_lift, paint_lift] using
    (presents_tensor m r).marks.comp (Hom.tensor fun i => (h i).lift)

theorem Presents.tensor (h : ∀ i, (m i).Presents (r i) (a i) (b i)) :
    (tensor m).Presents r (Hom.tensor a) (Hom.tensor b) := by
  have hs := Hom.tensor_surjective fun i => (h i).lift_surjective
  simpa only [← Hom.tensor_comp, Marks.incl_lift, Marks.paint_lift] using
    (presents_tensor m r).comp hs
end

section
variable {κ : I → Type} [∀ i, PartialOrder (κ i)] [∀ i, Finite (κ i)]
variable {X' Y' : I → C.Obj} {n : ∀ i, Mural (κ i) (X' i) (Y' i)}
variable {m}

theorem Tracks.tensor {e : ∀ i, ι i → κ i} {f g}
    (h : ∀ i, (m i).Tracks (n i) (e i) (f i) (g i)) :
    (tensor m).Tracks (tensor n) (fun r i => e i (r i)) (Hom.tensor f) (Hom.tensor g) := by
  intro r x y
  apply (presents_tensor m r).tracks_cell
  rw [← Hom.tensor_comp, ← Hom.tensor_comp]
  exact Marks.tensor fun i => (h i).marks ((m i).presents (r i)).marks

def cellCongr (e : ∀ i, ι i ≃o κ i) : (∀ i, ι i) ≃o ∀ i, κ i where
  toEquiv := Equiv.piCongrRight fun i => (e i).toEquiv
  map_rel_iff' := forall_congr' fun i => (e i).le_iff_le

theorem Matches.tensor {e : ∀ i, ι i ≃o κ i} {f g}
    (h : ∀ i, (m i).Matches (n i) (e i) (f i) (g i)) :
    (tensor m).Matches (tensor n) (cellCongr e) (Iso.tensor f) (Iso.tensor g) :=
  .of_tracks <| Tracks.tensor fun i => (h i).tracks

variable (m)

theorem change_tensor (f : ∀ i, X i ≅ₒ X' i) (g : ∀ i, Y i ≅ₒ Y' i) :
    (tensor m).change (Iso.tensor f) (Iso.tensor g) =
      tensor (fun i => (m i).change (f i) (g i)) := by
  symm
  apply Matches.eq_change
  exact Matches.tensor fun i => (m i).matches_change (f i) (g i)

theorem linearize_tensor (e : ∀ i, ι i ≃ κ i) (he : ∀ i, Monotone (e i)) :
    (tensor m).linearize (Equiv.piCongrRight e) (fun _ _ h i => he i (h i)) =
      tensor (fun i => (m i).linearize (e i) (he i)) := by
  apply linearize_eq
  rw [← tensor_id, ← tensor_id]
  exact Tracks.tensor fun i => (m i).tracks_linearize (e i) (he i)

end

section

variable {D : Stage} [D.Tensor] [D.TensorFlat]
  {F : AddFun C D} [F.LExact] [F.RExact] [F.Monoidal] {x y : I → D.Obj}

theorem map_tensor (l : ∀ i, F.Link (X i) (x i)) (r : ∀ i, F.Link (Y i) (y i)) :
    (tensor m).map (.tensor l) (.tensor r) =
      tensor (fun i => (m i).map (l i) (r i)) := by
  refine eq_of_presents fun j =>
    ⟨_,_,_,?_,Presents.tensor fun i => (m i).presents_map (l i) (r i) (j i)⟩
  rw [← AddFun.Link.map_tensor, ← AddFun.Link.map_tensor]
  exact (presents_tensor m j).map ..

end

/-- Compatibility with splitting index set. Takes as an argument
any canonical order iso on cell indices (for use with existing isos). -/
theorem matches_tensorSum {K : Type} [Finite K] {ι : I ⊕ K → Type}
    [∀ i, PartialOrder (ι i)] [∀ i, Finite (ι i)] {X Y : I ⊕ K → C.Obj}
    (m : ∀ j, Mural (ι j) (X j) (Y j))
    (e : (∀ j, ι j) ≃o (∀ i, ι (.inl i)) × (∀ k, ι (.inr k)))
    (he : ∀ r, e r = (fun i => r (.inl i), fun k => r (.inr k))) :
    (tensor m).Matches
      ((tensor fun i => m (.inl i)).tens (tensor fun k => m (.inr k)))
      e (tensorSum X) (tensorSum Y) := by
  apply Matches.of_tracks
  intro r x y
  apply (presents_tensor m r).tracks_cell
  rw [(tensorSum_sq _).w, (tensorSum_sq _).w, he]
  exact ((presents_tensor ..).tens (presents_tensor ..)).marks.comp _

end OAI.NumberTheory.BSD.Mural
