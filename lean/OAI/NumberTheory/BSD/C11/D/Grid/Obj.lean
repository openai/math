module

public import OAI.NumberTheory.BSD.C11.D.Grid.Defs

/-!
# The vector code as a Stage object

It is a retract of the values at finitely many positions. We choose
the mark so the elements of the object are definitionally codewords.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.Grid
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {k I T : Type} [Field k] {C : Stage} {X Y : C.Obj}
variable (g : Grid k I X) (L : Code k I T)

private theorem splitMark (A : Type 1) [AddCommGroup A]
    (r : A →+ Y) (l : Y →+ A) (h : Function.LeftInverse l r)
    (ok : Y.IsHom Y (fun y => r (l y))) :
    ∃ m : C.Mark A, (Obj.mk A m).IsHom Y r := by
  let p : Y ⟶ₒ Y := ⟨_, ok⟩
  let U := p.range
  have ph (x : A) : r x ∈ U := Hom.mem_range.mpr ⟨r x, congrArg r (h x)⟩
  let e : U.sub ≃+ A :=
    { toFun := fun y => l y.1
      invFun := fun x => ⟨r x, ph x⟩
      left_inv := by
        rintro ⟨y,hy⟩
        obtain ⟨z,rfl⟩ := Hom.mem_range.mp hy
        exact Subtype.ext (congrArg r (h (l z)))
      right_inv := h
      map_add' := by intros; exact map_add l _ _ }
  let iso := U.sub.transportIso e
  refine ⟨(U.sub.transport e).mark, IsHom.of_comp_surjective iso.hom iso.surjective ?_⟩
  have eq : (fun x => r (iso.hom x)) = U.incl := by
    ext x
    exact congrArg Subtype.val (e.left_inv x)
  rw [eq]
  exact U.incl.ok

public theorem exists_mark :
    ∃ m : C.Mark (g.vec L), ∀ t : T, (Obj.mk _ m).IsHom X (fun v => v.val t) := by
  obtain ⟨J,⟨r⟩⟩ := L.interp
  let Y := C.pi (fun _ : J => X)
  let f (t : T) : Y ⟶ₒ X :=
    ∑ j : J, (g.act (L.coeff (r.col j) t)).comp (Obj.eval _ j)
  have hmem (y : Y) : (fun t => f t y) ∈ g.vec L := by
    have e : (fun t => f t y) = ∑ j : J, g.column L (r.col j) (y j) := by
      ext; simp only [f, Hom.sum_apply, Finset.sum_apply]; rfl
    rw [e]
    exact sum_mem fun _ _ => g.column_mem _ _ _
  let l : Y →+ g.vec L :=
    { toFun := fun y => ⟨_, hmem y⟩
      map_zero' := Subtype.ext (funext fun t => map_zero (f t))
      map_add' := fun _ _ => Subtype.ext (funext fun t => map_add (f t) _ _) }
  let p : g.vec L →+ Y := ⟨⟨fun v j => v.val j, rfl⟩, fun _ _ => rfl⟩
  have h (v : g.vec L) (t : T) : f t (p v) = v.val t := by
    simp only [f, Hom.sum_apply]
    exact vec_interp v.property r _
  obtain ⟨m, hm⟩ := splitMark _ p l (fun v => Subtype.ext (funext (h v)))
    (IsHom.pi (fun j => (f j).ok))
  exact ⟨m, fun t => by
    rw [show (fun v => v.val t) = fun v => f t (p v) from funext fun v => (h v _).symm]
    exact (f t).ok.comp hm⟩

@[expose] public section

/-- The object of vector-valued codewords. -/
@[implicit_reducible] def obj : C.Obj :=
  ⟨_, (exists_mark g L).choose⟩

def eval (t : T) : g.obj L ⟶ₒ X :=
  ⟨fun v => v.val t, (exists_mark g L).choose_spec t⟩

lemma eval_apply (t : T) (v : g.obj L) : g.eval L t v = v.val t := rfl

lemma ext_word {u v : g.obj L} (h : ∀ t, g.eval L t u = g.eval L t v) : u = v :=
  Subtype.ext (funext h)

lemma ext_word_on {u v : g.obj L} {J} (h : L.Detects J)
    (e : ∀ t ∈ J, g.eval L t u = g.eval L t v) : u = v := by
  apply sub_eq_zero.mp
  exact Subtype.ext (vec_detect (u-v).property h (fun t ht => sub_eq_zero.mpr (e t ht)))

lemma isHom {f : Y → g.obj L}
    (h : ∀ t, Y.IsHom X (fun y => g.eval L t (f y))) :
    Y.IsHom (g.obj L) f := by
  obtain ⟨J,hJ⟩ := L.detect
  let q : g.obj L ⟶ₒ C.pi (fun _ : J => X) := Hom.pi fun j => g.eval L j
  apply IsHom.of_comp_injective q _ (IsHom.pi fun j => h j)
  exact fun _ _ e => ext_word_on _ _ hJ fun t ht => congrFun e ⟨t,ht⟩

/-- A pure column. -/
def col (s : L.Sec) : X ⟶ₒ g.obj L :=
  ⟨fun x => ⟨_, g.column_mem L s x⟩, g.isHom L (fun _ => (g.act _).ok)⟩

@[simp] lemma eval_col (t : T) (s : L.Sec) (x : X) :
    g.eval L t (g.col L s x) = g.act (L.coeff s t) x := rfl

lemma interp_sum {J} (r : L.Interp J) (v : g.obj L) :
    ∑ j : J, g.col L (r.col j) (g.eval L j v) = v := by
  apply ext_word
  intro t
  rw [map_sum]
  exact vec_interp v.property r t

lemma interp_id {J} (r : L.Interp J) :
    ∑ j : J, (g.col L (r.col j)).comp (g.eval L j) = (g.obj L).id := by
  apply Hom.ext
  intro v
  rw [Hom.sum_apply]
  exact g.interp_sum L r v

@[elab_as_elim] lemma induction {P : g.obj L → Prop}
    (v : g.obj L)
    (col : ∀ s x, P (g.col L s x))
    (add : ∀ u v, P u → P v → P (u + v)) : P v := by
  obtain ⟨J,⟨r⟩⟩ := L.interp
  rw [← g.interp_sum L r v]
  exact Finset.sum_induction _ P add (by simpa using col 0 0) (fun _ _ => col ..)

lemma hom_ext {f h : g.obj L ⟶ₒ Y}
    (e : ∀ s x, f (g.col L s x) = h (g.col L s x)) : f = h :=
  Hom.ext fun v => g.induction L v e (fun _ _ a b => by rw [map_add, map_add, a, b])

end
end OAI.NumberTheory.BSD.C11.Grid
