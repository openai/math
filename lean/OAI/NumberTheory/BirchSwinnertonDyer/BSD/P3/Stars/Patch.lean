module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Decor.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize

/-!
# Solve differences by marked extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat
variable [Preadditive C] [FDel C] {X : Subtype p ⥤ C}

namespace Swatch

omit [Group G] in
lemma Miss.trim {A B : Aster ι G} {s : Swatch ι} (h : s.Miss A)
    (k : s.On A) (t : Trim A B) : s.Miss B :=
  let ⟨i,hi,m⟩ := h
  ⟨i,hi,fun g x p => m g x (p.trans_le (t.wind i (k i hi) g x))⟩

variable (s : Swatch ι) (A : Subtype p)

/-- Direct recipients, including where the map can be set to zero. -/
structure Here (B : Subtype p) : Prop where
  face : A.val.face = B.val.face
  root : A.val.root = B.val.root
  receiv : Trim A.val B.val ∨ s.Miss B.val

omit [Group G] in
lemma Here.trim {A B : Subtype p} (t : Trim A.val B.val) : s.Here A B :=
  ⟨t.face,t.root,.inl t⟩

variable {s A}

omit [Group G] in
lemma Here.on {B} (h : s.Here A B) (k : s.On A.val) : s.On B.val := by
  intro i hi
  rw [Aster.Leaf, ← h.face, ← h.root]
  exact k i hi

variable {d : Decor X} (hd : d.Patches) (x : FastPlacid X) (k : s.On A.val)
include hd x k

lemma direct (a : ℝ) :
    ∃ z : Section X (s.Here A) (X.obj A),
      (∀ B h, Color.Good (d.ink a A) (d.ink a B) (z.proj B h)) ∧
      (∀ B h (t : Trim A.val B.val), s.Inside B.val →
        z.proj B h = X.map (homOfLE t.le : A ⟶ B)) := by
  classical
  obtain ⟨f,m,r,c⟩ := hd A s k
  let g (B : Subtype p) : X.obj A ⟶ X.obj B :=
    if h : Trim A.val B.val then f ≫ X.map (homOfLE h.le) else 0
  have miss (B) (h : s.Miss B.val) : g B = 0 := by
    unfold g
    split
    · exact (c B ‹_›).2 h
    · rfl
  have w {B D} (u : B ⟶ D) (p : s.Here A B) (q : s.Here A D) :
      g B ≫ X.map u = g D := by
    obtain e | n := D.val.mask.eq_empty_or_nonempty
    · exact (x.placid.empty D e).eq_of_tgt _ _
    have rt := p.root.symm.trans q.root
    have t : Trim B.val D.val :=
      ⟨p.face.symm.trans q.face,rt,fun _ => Aster.wind_le_of_le (leOfHom u) rt n⟩
    rcases p.receiv with h|h
    · unfold g
      rw [_root_.dite_eq_left h,_root_.dite_eq_left (h.trans t),Category.assoc,← X.map_comp]
      rfl
    · rw [miss B h,miss D (h.trim (p.on k) t),zero_comp]
  refine ⟨⟨fun B _ => g B,w⟩,?_,?_⟩
  · intro B h
    change Color.Good _ _ (g B)
    unfold g
    split
    · exact (d.good_fast m r).comp (d.good_map_fast x.timed _ h.root)
    · exact .zero
  · intro B h t lo
    change g B = _
    unfold g
    rw [_root_.dite_eq_left t]
    exact (c B t).1 lo

lemma extend (hp : Habitat b p) (detect : d.Detects) {S : Subtype p → Prop}
    (h : Thick b S (S ⊓ s.Here A)) (a : ℝ) :
    ∃ z : Section X S (X.obj A),
      (∀ B g, Color.Good (d.ink a A) (d.ink a B) (z.proj B g)) ∧
      (∀ B g (t : Trim A.val B.val), s.Inside B.val →
        z.proj B g = X.map (homOfLE t.le : A ⟶ B)) := by
  obtain ⟨u,good,i⟩ := direct hd x k a
  obtain ⟨z,e⟩ := (h.bijective hp x.placid.toSubdivision _).2 (u.shrink inf_le_right)
  have eq B g (r : s.Here A B) : z.proj B g = u.proj B r :=
    congrArg (fun v => v.proj B ⟨g,r⟩) e
  refine ⟨z,h.induction hp _ ?_ ?_,?_⟩
  · intro B r
    rw [eq _ _ r.2]
    exact good _ _
  · intro c m r l j _
    refine d.detect_good detect x c m ?_ ?_
    · rw [arrow, z.w _ r (h.trim r (.setWind c.u_le))]
      exact l
    · rw [arrow, z.w _ r (h.trim r (.setWind c.v_le))]
      exact j
  · intro B g t lo
    rw [eq _ _ (.trim s t)]
    exact i _ _ t lo

end Swatch

namespace Decor

variable {d : Decor X}

lemma bridge_fade (hp : Habitat b p) (x : FastPlacid X)
    (detect : d.Detects) (patch : d.Patches)
    {t u : Thread p} (h : t.Fade u) : d.Bridge t u where
  len := h.len
  piece i := (h.piece i).le
  overlap i := (h.overlap i).le
  solve a i := by
    let A := t.overlap i
    let j := i.cast h.len
    let S (B : Subtype p) := ∃ w, Trim (u.piece w).val B.val
    have pc w : S (u.piece w) := ⟨w,.refl _⟩
    have ov w : S (u.overlap w) := ⟨_,h.left w⟩
    obtain ⟨s,on,lo,v,pos,c⟩ := h.patch i
    have thick : Thick b S (S ⊓ s.Here A) := by
      constructor
      · exact inf_le_left
      · rintro _ _ ⟨w,r⟩ k
        exact ⟨w,r.trans k⟩
      · rintro B ⟨w,r⟩
        refine ⟨v,pos,fun D k l =>
          ⟨⟨w,r.trans k⟩,⟨?_,?_, c w _ (r.trans k) l.2⟩⟩⟩
        · exact (h.overlap i).face.trans ((u.weave.overlap_face j).trans
            ((u.weave.piece_face w).symm.trans (r.trans k).face))
        · exact (h.overlap i).root.trans ((u.weave.overlap_root j).trans
            ((u.weave.piece_root w).symm.trans (r.trans k).root))
    obtain ⟨z,good,eq⟩ := Swatch.extend patch x on hp detect thick a
    let legs : (u.eval X).Legs (X.obj A) :=
      { π := fun w => z.proj _ (pc w)
        eq := fun w =>
          (z.w (u.rail.left w) (pc _) (ov w)).trans
            (z.w (u.rail.right w) (pc _) (ov w)).symm }
    exact Rail.solve_of_legs _ _ _ legs
      ((z.w (u.rail.right j) (pc _) (ov j)).trans (eq _ _ (h.overlap i) lo))
      (fun w => good _ (pc w))

end Decor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
