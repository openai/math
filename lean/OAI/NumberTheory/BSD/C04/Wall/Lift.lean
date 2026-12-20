module
public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Transporting actions by comparison

To compare a wall (or marker) system in `C` with one in `D`, map both
to a common `E`. If the second functor is faithful, and one has
transported all the action arrows, this suffices to construct the second
action. With right exactness, triangles and covers carry over.

We only do endomorphism actions here.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD

variable {C D E : Stage} {F : AddFun C E} {G : AddFun D E}

structure GradeLink {I : Type*}
    (F : AddFun C E) (G : AddFun D E) (X : I → C.Obj) (x : I → D.Obj) where
  link (i : I) : F.Link (X i) (G.obj (x i))

namespace GradeLink

variable {I : Type*} {X : I → C.Obj} {x : I → D.Obj}
  (l : GradeLink F G X x) {i j k : I}

def Rel (f : X i ⟶ₒ X j) (f' : x i ⟶ₒ x j) : Prop :=
  (l.link i).relHom (l.link j) f (G.map f')

theorem rel_id (i) : l.Rel (X i).id (x i).id := by
  rw [Rel, G.map_id]
  exact (l.link i).rel_id

theorem rel_zero (i j) : l.Rel (0 : X i ⟶ₒ X j) 0 := by
  rw [Rel, G.map_zero]
  exact (l.link i).rel_zero (l.link j)

section
variable {l} {f g : X i ⟶ₒ X j} {f' g' : x i ⟶ₒ x j}

theorem Rel.rel (h : l.Rel f f') : (l.link i).relHom (l.link j) f (G.map f') := h

theorem Rel.add (hf : l.Rel f f') (hg : l.Rel g g') :
    l.Rel (f+g) (f'+g') := by
  rw [Rel, G.map_add]
  exact hf.rel.add hg.rel

theorem Rel.comp {h : X j ⟶ₒ X k} {h' : x j ⟶ₒ x k} (hh : l.Rel h h') (hf : l.Rel f f') :
    l.Rel (h ∘ₒ f) (h' ∘ₒ f') := by
  rw [Rel, G.map_comp]
  exact hh.rel.comp hf.rel

theorem Rel.congr_eq [G.Faithful] (hf : l.Rel f f') (hg : l.Rel g g') (e : f = g) :
    f' = g' :=
  G.injective_map (hf.rel.congr_eq hg.rel e)

end

/-! ### Homogeneous operators -/

variable [AddCommGroup I] {f g : GOp X X} {f' g' : GOp x x}

structure Op (f : GOp X X) (f' : GOp x x) : Prop where
  deg : f.deg = f'.deg
  run (i j : I) : l.Rel (f.run i j) (f'.run i j)

theorem one : l.Op 1 1 where
  deg := rfl
  run i j := by
    rcases eq_or_ne i j with rfl|h
    · rw [GOp.run_one, GOp.run_one]
      exact l.rel_id _
    · rw [GOp.off _ (by simpa), GOp.off _ (by simpa)]
      exact l.rel_zero ..

def op [G.Faithful] (f : GOp X X) (r : ∀ i j, x i ⟶ₒ x j)
    (hr : ∀ i j, l.Rel (f.run i j) (r i j)) : GOp x x where
  deg := f.deg
  run := r
  off h := (hr _ _).congr_eq (l.rel_zero ..) (f.off h)

theorem rel_op [G.Faithful] (f : GOp X X) (r : ∀ i j, x i ⟶ₒ x j)
    (hr : ∀ i j, l.Rel (f.run i j) (r i j)) : l.Op f (l.op f r hr) := ⟨rfl,hr⟩

variable {l}

theorem Op.mul (hf : l.Op f f') (hg : l.Op g g') :
    l.Op (f*g) (f'*g') where
  deg := congrArg₂ _ hg.deg hf.deg
  run i j := by
    rw [GOp.run_mul_right _ _ rfl, GOp.run_mul_right _ _ (congrArg (i + ·) hg.deg.symm)]
    exact (hf.run ..).comp (hg.run ..)

theorem Op.congr_eq [G.Faithful] (hf : l.Op f f') (hg : l.Op g g') (e : f = g) :
    f' = g' :=
  GOp.ext (by rw [← hf.deg, ← hg.deg, e])
    (funext fun _ => funext fun _ => (hf.run ..).congr_eq (hg.run ..) (by rw [e]))

theorem Op.commute [G.Faithful] (hf : l.Op f f') (hg : l.Op g g') (h : Commute f g) :
    Commute f' g' :=
  (hf.mul hg).congr_eq (hg.mul hf) h

section
variable [F.RExact] [G.RExact]

theorem Op.range (hf : l.Op f f') (i) :
    (l.link i).relCut (f.range i) (G.cut (f'.range i)) := by
  rw [GOp.range, GOp.range, hf.deg, G.cut_range]
  exact (hf.run ..).rel.range

variable [G.Faithful]

theorem Op.cover (hf : l.Op f f') (hg : l.Op g g') (h : f.Cover g i) :
    f'.Cover g' i := by
  unfold GOp.Cover
  apply G.injective_cut
  rw [G.cut_sup, G.cut_top]
  exact ((hf.range i).sup (hg.range i)).congr_eq (l.link i).rel_top h

theorem Op.range_le_sup {k : GOp X X} {k' : GOp x x}
    (hf : l.Op f f') (hg : l.Op g g') (hk : l.Op k k')
    (h : f.range i ≤ g.range i ⊔ k.range i) :
    f'.range i ≤ g'.range i ⊔ k'.range i := by
  rw [← G.cut_le_cut, G.cut_sup]
  exact (hf.range i).le ((hg.range i).sup (hk.range i)) h

end

/-! ### Actions -/

variable (l) {ι κ : Type} [Finite κ]
  {w : WallPos ι ℚ →+ I}
  {M : MarkAlg} {inc : Herm κ ℚ →+ I}

def Walls (W : WallAct w X) (W' : WallAct w x) : Prop :=
  ∀ p i j, l.Rel ((W p).run i j) ((W' p).run i j)

def Marks (m : MarkerAct M inc X) (m' : MarkerAct M inc x) : Prop :=
  ∀ a i j, l.Rel ((m a).run i j) ((m' a).run i j)

section
variable [G.Faithful]

def walls (W : WallAct w X) (r : WallPos ι ℚ → ∀ i j, x i ⟶ₒ x j)
    (h : ∀ p i j, l.Rel ((W p).run i j) (r p i j)) : WallAct w x where
  op p := l.op (W p) (r p) (h p)
  deg := W.deg
  zero := (l.rel_op _ _ (h 0)).congr_eq l.one W.zero
  add p q := (l.rel_op _ _ (h _)).congr_eq
    ((l.rel_op _ _ (h p)).mul (l.rel_op _ _ (h q))) (W.add p q)

def marks (m : MarkerAct M inc X) (r : M.Lbl κ → ∀ i j, x i ⟶ₒ x j)
    (h : ∀ a i j, l.Rel ((m a).run i j) (r a i j)) : MarkerAct M inc x where
  op a := l.op (m a) (r a) (h a)
  deg := m.deg
  one := (l.rel_op _ _ (h 1)).congr_eq l.one m.one
  mul a b := (l.rel_op _ _ (h _)).congr_eq
    ((l.rel_op _ _ (h a)).mul (l.rel_op _ _ (h b))) (m.mul a b)
  add he i j := (h _ i j).congr_eq ((h _ i j).add (h _ i j)) (m.add he i j)

end

section

variable {l}
  {W : WallAct w X} {W' : WallAct w x}
  {m : MarkerAct M inc X} {m' : MarkerAct M inc x}

theorem Walls.op (h : l.Walls W W') (p) : l.Op (W p) (W' p) :=
  ⟨by simp, h p⟩

theorem Walls.single (h : l.Walls W W') (a s) : l.Op (W.single a s) (W'.single a s) :=
  h.op _

theorem Marks.op (h : l.Marks m m') (a) : l.Op (m a) (m' a) :=
  ⟨by simp, h a⟩

variable [G.Faithful]

theorem Marks.commutes (hm : l.Marks m m') (hw : l.Walls W W')
    (h : m.Commutes W) : m'.Commutes W' :=
  fun a p => (hm.op a).commute (hw.op p) (h a p)

theorem Marks.linear (hm : l.Marks m m')
    {k : C.Scalars Kalg} {k' : D.Scalars Kalg} {v : E.Scalars Kalg}
    (hF : F.Linear k v) (hG : G.Linear k' v)
    (h : m.Linear k) : m'.Linear k' := by
  intro r i
  refine (hm _ i i).congr_eq ?_ (h r i)
  rw [Rel, hG.map_scalar]
  exact hF.rel_scalar ..

variable [F.RExact] [G.RExact]

theorem Walls.triangleAt (hw : l.Walls W W') {a b} (h : W.TriangleAt i a b) :
    W'.TriangleAt i a b := by
  intro _ _ _ hs hs' ht ht'
  exact ⟨(hw.single ..).range_le_sup (hw.single ..) (hw.single ..) (h _ _ _ hs hs' ht ht').1,
    (hw.single ..).range_le_sup (hw.single ..) (hw.single ..) (h _ _ _ hs hs' ht ht').2⟩

end

section

variable [F.RExact] [G.RExact] [G.Faithful]
  {X : Herm ι ℚ → C.Obj} {x : Herm ι ℚ → D.Obj}
  {l : GradeLink F G X x}
  {W : WallAct WallPos.weight X} {W' : WallAct WallPos.weight x}
  {inc : Herm κ ℚ →+ Herm ι ℚ}
  {m : MarkerAct M inc X} {m' : MarkerAct M inc x}

theorem Walls.triangle (hw : l.Walls W W') (h : W.Triangle) :
    W'.Triangle :=
  fun A _ _ hne hy hz => hw.triangleAt (h A hne hy hz)

theorem Walls.coverAt (hw : l.Walls W W') {a b A} (h : W.CoverAt a b A) :
    W'.CoverAt a b A :=
  fun s t hA => (hw.single ..).cover (hw.single ..) (h s t hA)

theorem Marks.cover (hm : l.Marks m m') (h : m.Cover) :
    m'.Cover :=
  fun _ _ hab A hA => (hm.op _).cover (hm.op _) (h hab A hA)

end
end GradeLink
end OAI.NumberTheory.BSD
