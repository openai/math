module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Dance
public import OAI.NumberTheory.Langlands.BlochKato.Gesture.Flat.GestureFlat

/-!
# Compatible refinements for a gesture
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open scoped RealInnerProductSpace

variable {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
variable {W T K J : Type} [Fintype W] [Fintype T] [Fintype K] [Fintype J]
variable {a : J → Curve m} {g : Gesture m (Score2 E) J}

omit [Fintype J] in
private lemma charts {X : Type} [Fintype X] (cross : X → Prop)
    (hg : g.Valid a) (start : X → g.I → ℝ) (f : X → Score2 E) (y : Score2 E)
    (agree : ∀ j, cross j → g.Agree (start j))
    (h : ∀ j, Trim (g.front (start j)) (f j))
    (k : Trim (g.back g.echo) y) :
    ∃ (W T K : Type) (_ : Fintype W) (_ : Fintype T) (_ : Fintype K)
      (w : W → K) (t : T → K) (B : CellFrame E W) (C : CellFrame E T)
      (l : X → W → ℝ) (u : X → K → ℝ) (z : T → ℝ),
      B.push w = C.push t ∧
      (∀ j i, l j i ≤ u j (w i)) ∧
      (∀ j, cross j → l j = u j ∘ w) ∧
      (∀ j, B.point (l j) = f j) ∧ C.point z = y := by
  classical
  let S := Set.range hg.front.pairFlag ∪ Set.range hg.back.pairFlag
  have common (j : {j // cross j}) : CellFrame.DisplaysFrom S (f j.val) := by
    refine ⟨(h _).step, _, Or.inl (Set.mem_range_self (start j.val)), ?_, (h _).cut⟩
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact hg.front.commute _ _
    · have e : hg.front.pairFlag (start j.val) = hg.back.pairFlag (start j.val) := by
        obtain ⟨p,q⟩ := agree _ j.property
        simp [Gesture.Flat.pairFlag,p,q]
      rw [e]
      exact hg.back.commute _ _
  obtain ⟨K,ik,A,_,r,-,v⟩ := (CellFrame.ready_oneCell S).extend _ common
  obtain ⟨W,iw,B,w,-,bw,vw⟩ := (r.mono Set.subset_union_left).extend _
    (fun j => hg.front.displays (h j))
  obtain ⟨T,it,C,t,-,ct,vt⟩ := (r.mono Set.subset_union_right).extend _
    (fun _ : Unit => hg.back.displays k)
  obtain ⟨z,hz⟩ := vt ()
  have lift (j) : ∃ (l : W → ℝ) (u : K → ℝ), (∀ i, l i ≤ u (w i)) ∧
      (cross j → l = u ∘ w) ∧ B.point l = f j := by
    by_cases hj : cross j
    · obtain ⟨u,hu⟩ := v ⟨j,hj⟩
      exact ⟨u ∘ w,u,fun _ => le_rfl,fun _ => rfl,by rw [← CellFrame.point_push, bw]; exact hu⟩
    · obtain ⟨l,hl⟩ := vw j
      obtain ⟨b,hb⟩ := (Set.finite_range l).bddAbove
      exact ⟨l,fun _ => b,fun i => hb ⟨i,rfl⟩,fun h => (hj h).elim,hl⟩
  choose l u lo eq val using lift
  exact ⟨W,T,K,iw,it,ik,w,t,B,C,l,u,z,bw.trans ct.symm,lo,eq,val,hz⟩

def hit (h : Curve m) (goal : m.Index → Score2 E) (echo : Score2 E) (s : m.Index) :=
  if h.eval s.val = 0 then goal s else goal s + echo.scale (h.eval s.val)

lemma simulate {base : J → Score2 E} {f} (pay : Pays a base f) (hg : g.Valid a)
    (hb : ∀ j, Trim (g.base j) (base j))
    {goal : m.Index → Score2 E} {fine : J → Score2 E} {echo : Score2 E}
    (hf : ∀ j, Trim (g.base j) (fine j)) (hz : ∀ s, Trim (g.front (g.aim s)) (goal s))
    (he : Trim (g.back g.echo) echo) :
    f (hit g.h goal echo) ≤
      (√(echoGram (script a) g.h (Sum.elim goal fine) echo) +
        ∑ j, ‖a j‖ * dist (fine j) (base j))^2 := by
  let c j := ⟪a j,g.h⟫ ≠ 0
  obtain ⟨W,T,K,iw,it,ik,w,t,B,C,l,u,z,common,le,eq,val,ech⟩ :=
    charts (Sum.elim (Hot g.h) (Sum.elim c c)) hg
      (Sum.elim g.aim (Sum.elim g.start g.start)) (Sum.elim goal (Sum.elim base fine)) echo
      (by rintro (s|(j|j)); exact hg.aim s; exact hg.start j; exact hg.start j)
      (by rintro (s|(j|j)); exact hz s; exact hb j; exact hf j) he
  obtain ⟨b, hi⟩ := (Set.finite_range z).bddAbove
  let D : Dance E a g.h W T K := {
    w,t,B,C,b,common
    echo := z
    nn := hg.nonneg
    x j := l (.inr (.inl j))
    fine j := l (.inr (.inr j))
    goal i := Curve.valueEquiv.symm (fun s => l (.inl s) i)
    via i := Curve.valueEquiv.symm (fun s => u (.inl s) i)
    y j := u (.inr (.inl j))
    up s i := by simpa using le (.inl s) i
    top j := le _
    high i := hi ⟨i,rfl⟩
    aim s h i := by simpa using congrFun (eq (.inl s) h) i
    slot j h := congrFun (eq (.inr (.inl j)) h)
    share j h := ⟨_,eq (.inr (.inr j)) h⟩ }
  have old (j) : D.B.point (D.x j) = base j := val (.inr (.inl j))
  have new (j) : D.B.point (D.fine j) = fine j := val (.inr (.inr j))
  have aim (s) : D.B.point (viewRay D.goal s) = goal s := by
    have e : viewRay D.goal s = l (.inl s) :=
      funext fun i => Curve.eval_valueEquiv_symm _ _
    rw [e]; exact val _
  have y : D.C.point D.echo = echo := ech
  have endpt : D.swing.final = hit g.h goal echo := by
    funext s
    rw [D.final, hit, aim, y]
  rw [← endpt]
  simpa only [aim,y,new,old] using (pay D.swing (funext old)).trans D.estimate

end OAI.NumberTheory.Langlands.BlochKato.Transverse
