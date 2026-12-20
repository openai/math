module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Follow

/-!
# Additive extension
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} [D.Ab] [E.Ab]
variable (j : C.Map D) [j.PP] [j.Embeds] [j.Spans]
variable (F : C.Map E) [F.PP]

omit [D.Ab] in
lemma choose_pair (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) :
    ∃ P : D.Ob → PairWin j F, (∀ Z, (P Z).src.obj = Z) ∧
      ∀ X (d : j.Dom X), P (j.ob X) = .full d (dom d) := by
  have ij : Function.Injective (fun x : {X // j.Dom X} => j.ob x.val) :=
    fun x y h => Subtype.ext (inj x.property y.property h)
  have exists_pair (Z) : ∃ w : PairWin j F, w.src.obj = Z := by
    obtain ⟨I,A,h⟩ := has_window j Z
    exact ⟨⟨I,A,.canon (dom A.dom)⟩, h⟩
  obtain ⟨P, hP, h⟩ := choose_fixed (Data := fun _ => PairWin j F)
    (fun Z w => w.src.obj = Z) ij (fun x => .full x.property (dom x.property))
    (fun _ => rfl) exists_pair
  exact ⟨P, hP, fun X d => h ⟨X,d⟩⟩

omit [j.Spans] in
lemma make_map (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (P : D.Ob → PairWin j F) (hP : ∀ Z, (P Z).src.obj = Z) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.MidExact), (∀ Z, H.ob Z = (P Z).tgt.obj) ∧
      ∀ f, Follows (P f.src) (P f.tgt) f (H.arr f) := by
  choose r hr using fun f : D.Arr =>
    has_follower dom (P f.src) (P f.tgt) (f := f) ⟨(hP _).symm, (hP _).symm⟩
  let H : D.Map E := {
    Dom := fun _ => True
    dom_zero := trivial
    dom_plus := fun _ _ => trivial
    dom_iso := fun _ _ => trivial
    ob := fun Z => (P Z).tgt.obj
    arr := r
    src_arr := fun f => (hr f).tgt.src
    tgt_arr := fun f => (hr f).tgt.tgt
    arr_id' := fun Z _ => Follows.id (by rw [hP]; exact hr Z.id)
    arr_add' := fun f g par _ _ =>
      (hr f).add (by rw [par.src,par.tgt]; exact hr g) (hr (f + g))
    arr_comp' := fun g f mid _ _ _ =>
      (hr f).comp (R := P g.tgt) (by rw [mid]; exact hr g) (hr (g ⊚ f)) }
  refine ⟨H, ⟨fun _ => trivial⟩, ⟨?_⟩, fun _ => rfl, hr⟩
  intro f g h _ _ _
  exact (hr f).exactPair (R := P g.tgt) (by rw [h.mid]; exact hr g) h

lemma extend_aux (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (pp : ∀ H : D.Map E, H.Total → H.MidExact → Nonempty H.PP) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP), H.ExtendsAlong j F := by
  obtain ⟨P, hP, full⟩ := choose_pair j F inj dom
  obtain ⟨H, t, m, ob, follows⟩ := make_map j F dom P hP
  obtain ⟨inst⟩ := pp H t m
  refine ⟨H, t, inst, (fun d => dom d), ?_, ?_, ?_⟩
  · intro X d
    rw [ob, full X d]
    rfl
  · intro f d e
    have h := follows (j.arr f)
    rw [j.src_arr, j.tgt_arr, full _ d, full _ e] at h
    exact h.full
  · intro X d U hu
    let i := (j.ob X).incl (j.cut U)
    have im : i.im = j.cut U := im_incl (j.cut_le_full d hu)
    have eq : i.tgt = j.ob X := by unfold i; simp
    have h := follows i
    rw [eq, full _ d] at h
    rw [← im, H.cut_im (H.dom_all _) (H.dom_all _)]
    exact h.full_im hu im

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
