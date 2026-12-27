module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Cube

/-!
# Enlarging a cast
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

namespace Cast

open Category Classical

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {r s t r' s' t' r'' s'' : Act}

/-- Equality of constructed maps, including the endpoints. -/
structure Twin (f : Hop C r s) (g : Hop C r' s') : Prop where
  src : r = r'
  tgt : s = s'
  eqn : g = step src.ge ≫ f ≫ step tgt.le

namespace Twin

theorem refl (f : Hop C r s) : Twin f f :=
  ⟨rfl, rfl, by simp⟩

theorem eq {f g : Hop C r s} (h : Twin f g) : f = g := by simpa using h.eqn.symm

theorem symm {f : Hop C r s} {g : Hop C r' s'} (h : Twin f g) : Twin g f :=
  ⟨h.src.symm, h.tgt.symm, by simp [h.eqn]⟩

theorem trans {f : Hop C r s} {g : Hop C r' s'} {h : Hop C r'' s''}
    (a : Twin f g) (b : Twin g h) : Twin f h :=
  ⟨a.src.trans b.src, a.tgt.trans b.tgt, by simp [b.eqn, a.eqn]⟩

theorem walk (f : r ≤ s) (g : r' ≤ s') (a : r = r') (b : s = s') :
    Twin (step (C := C) f) (step g) :=
  ⟨a, b, by simp⟩

theorem comp {f : Hop C r s} {g : Hop C r' s'} {p : Hop C s t} {q : Hop C s' t'}
    (a : Twin f g) (b : Twin p q) : Twin (f ≫ p) (g ≫ q) :=
  ⟨a.src, b.tgt, by simp [a.eqn, b.eqn]⟩

end Twin

/-- Identity. -/
structure Rest (f : Hop C r s) : Prop where
  same : r = s
  eqn : f = step same.le

theorem Rest.one : Rest (𝟙 (mark C r)) := ⟨rfl, by simp⟩

theorem Rest.eq {f g : Hop C r s} (a : Rest f) (b : Rest g) : f = g :=
  a.eqn.trans b.eqn.symm

theorem Rest.comp {f : Hop C r s} {g : Hop C s t} (a : Rest f) (b : Rest g) :
    Rest (f ≫ g) :=
  ⟨a.same.trans b.same, by simp [a.eqn, b.eqn]⟩

theorem Rest.twin {f : Hop C r s} {g : Hop C r' s'} (a : Rest f) (b : Rest g) (h : r = r') :
    Twin f g := by
  rw [a.eqn, b.eqn]
  exact Twin.walk _ _ h (a.same.symm.trans (h.trans b.same))

variable {I J : Type} {i : I} {x y z : I → Act} {x' y' z' : J → Act}

structure Lone (i : I) (f : Hop C r s) (g : Dance C x y) : Prop where
  here : Twin f (g i)
  away : ∀ j, j ≠ i → Rest (g j)

theorem solo_solo (x : I → Act) (i : I) (f : Hop C r s) : Lone i f (solo x i f) where
  here := ⟨put_here.symm, put_here.symm, solo_here _⟩
  away _ h := ⟨by rw [put_ne h, put_ne h], solo_ne _ h⟩

theorem Lone.unique {f : Hop C r s} {g h : Dance C x y} (p : Lone i f g)
    (q : Lone i f h) : g = h := by
  funext j
  by_cases e : j = i
  · subst e; exact (p.here.symm.trans q.here).eq
  exact (p.away j e).eq (q.away j e)

@[elab_as_elim] theorem Lone.elim {f : Hop C r s}
    {motive : ∀ x y, Dance C x y → Prop}
    (h : ∀ u, motive _ _ (solo u i f)) {g : Dance C x y} (p : Lone i f g) : motive x y g := by
  obtain ⟨u, rfl, rfl⟩ : ∃ u, x = put u i r ∧ y = put u i s := by
    refine ⟨x, ?_, ?_⟩
    · rw [p.here.src, put_back]
    funext j
    by_cases e : j = i
    · subst e; rw [put_here, p.here.tgt]
    rw [put_ne e, (p.away j e).same]
  rw [p.unique (solo_solo ..)]
  exact h _

theorem exists_solo (x y : I → Act) (i : I) (f : Hop C r s)
    (hx : x i = r) (hy : y i = s) (h : ∀ j, j ≠ i → x j = y j) :
    ∃ g : Dance C x y, Lone i f g := by
  obtain ⟨u, rfl, rfl⟩ : ∃ u, x = put u i r ∧ y = put u i s := by
    refine ⟨x, by rw [← hx, put_back], ?_⟩
    funext j
    by_cases e : j = i
    · subst e; rw [put_here, hy]
    rw [put_ne e, h j e]
  exact ⟨_, solo_solo ..⟩

structure Pad (e : I ↪ J) (r : Act) (x : I → Act) (x' : J → Act) : Prop where
  at_e : ∀ i, x' (e i) = x i
  away : ∀ j, j ∉ Set.range e → x' j = r

structure Copies (e : I ↪ J) (f : Dance C x y) (g : Dance C x' y') : Prop where
  at_e : ∀ i, Twin (f i) (g (e i))
  away : ∀ j, j ∉ Set.range e → Rest (g j)

theorem Pad.nonempty (e : I ↪ J) (r : Act) (x : I → Act) : ∃ x', Pad e r x x' :=
  ⟨Function.extend e x (fun _ ↦ r), fun _ ↦ Function.Injective.extend_apply e.injective ..,
    fun _ h ↦ Function.extend_apply' _ _ _ h⟩

variable {e : I ↪ J}

theorem Pad.unique (a : Pad e r x x') (b : Pad e r x y') : x' = y' := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h; rw [a.at_e, b.at_e]
  rw [a.away j h, b.away j h]

theorem Pad.put (a : Pad e r x x') (i : I) (s : Act) :
    Pad e r (Cast.put x i s) (Cast.put x' (e i) s) where
  at_e j := by
    by_cases h : j = i
    · subst j; rw [put_here, put_here]
    rw [put_ne h, put_ne (e.injective.ne h), a.at_e]
  away j h := by
    rw [put_ne (fun eq ↦ h ⟨_, eq.symm⟩), a.away j h]

theorem Pad.le (a : Pad e r x x') (b : Pad e r y y') (h : x ≤ y) : x' ≤ y' := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj; rw [a.at_e, b.at_e]; exact h i
  rw [a.away j hj, b.away j hj]

theorem Pad.walk (a : Pad e r x x') (b : Pad e r y y') (h : x ≤ y) :
    Copies e (Cast.walk (C := C) h) (Cast.walk (a.le b h)) where
  at_e i := Twin.walk _ _ (a.at_e i).symm (b.at_e i).symm
  away j hj := ⟨by rw [a.away j hj, b.away j hj], rfl⟩

theorem Pad.solo (a : Pad e r x x') (i : I) (f : Hop C s t) :
    Copies e (Cast.solo x i f) (Cast.solo x' (e i) f) where
  at_e j := by
    by_cases h : j = i
    · subst j; exact (solo_solo ..).here.symm.trans (solo_solo ..).here
    exact ((solo_solo ..).away _ h).twin ((solo_solo ..).away _ (e.injective.ne h))
      ((a.put i s).at_e j).symm
  away j h := (solo_solo ..).away _ fun eq ↦ h ⟨_, eq.symm⟩

theorem Copies.comp {f : Dance C x y} {g : Dance C x' y'}
    {f' : Dance C y z} {g' : Dance C y' z'} (a : Copies e f g) (b : Copies e f' g') :
    Copies e (f.comp f') (g.comp g') where
  at_e i := (a.at_e i).comp (b.at_e i)
  away j h := (a.away j h).comp (b.away j h)

theorem Copies.unique {f : Dance C x y} {g g' : Dance C x' y'}
    (a : Copies e f g) (b : Copies e f g') : g = g' := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h; exact ((a.at_e i).symm.trans (b.at_e i)).eq
  exact (a.away j h).eq (b.away j h)

theorem Copies.nonempty (a : Pad e r x x') (b : Pad e r y y') (f : Dance C x y) :
    ∃ g : Dance C x' y', Copies e f g := by
  have (j : J) : ∃ h : Hop C (x' j) (y' j), (∀ i, e i = j → Twin (f i) h) ∧
      (j ∉ Set.range e → Rest h) := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      refine ⟨step (a.at_e i).le ≫ f i ≫ step (b.at_e i).ge, ?_,
        fun h ↦ (h ⟨_, rfl⟩).elim⟩
      intro i' h; obtain rfl := e.injective h
      exact ⟨(a.at_e _).symm, (b.at_e _).symm, rfl⟩
    have h := (a.away j hj).trans (b.away j hj).symm
    exact ⟨step h.le, fun _ eq ↦ (hj ⟨_, eq⟩).elim, fun _ ↦ ⟨h, rfl⟩⟩
  choose g on off using this
  exact ⟨g, fun i ↦ on _ i rfl, off⟩

section
variable [Fintype I] [Fintype J]

theorem Stage.fire_nat (F : Stage C I) (G : Stage C J)
    (η : ∀ {x x'}, Pad e r x x' → (F.obj x ⟶ G.obj x'))
    (natural : ∀ {x y x' y'} (a : Pad e r x x') (b : Pad e r y y') (h : x ≤ y),
      F.arr h ≫ η b = η a ≫ G.arr (a.le b h))
    {f : Dance C x y} {g : Dance C x' y'}
    (a : Pad e r x x') (b : Pad e r y y') (p : Copies e f g) :
    F.fire f ≫ η b = η a ≫ G.fire g := by
  induction f using dance_induction generalizing x' y' with
  | walk h =>
      rw [p.unique (a.walk b h), F.fire_walk, G.fire_walk]
      exact natural a b h
  | solo u i f =>
      obtain ⟨v, c⟩ := Pad.nonempty e r u
      obtain rfl := a.unique (c.put _ _)
      obtain rfl := b.unique (c.put _ _)
      rw [p.unique (c.solo i f), F.fire_solo, G.fire_solo]
      exact (F.line u i).nat (G.line v (e i)) (fun t ↦ η (c.put i t))
        (fun h ↦ natural _ _ (put_le i le_rfl h)) f
  | @comp x y z f f' ih ih' =>
      obtain ⟨v, c⟩ := Pad.nonempty e r y
      obtain ⟨u, q⟩ := Copies.nonempty a c f
      obtain ⟨u', q'⟩ := Copies.nonempty c b f'
      rw [p.unique (q.comp q'), ← F.fire_comp, ← G.fire_comp, assoc, ih' c b q',
        ← assoc, ih a c q, assoc]

end

/-- Endomorphism on one axis. -/
def spin (x : I → Act) (i : I) (f : Hop C (x i) (x i)) : Dance C x x :=
  Function.update (fun _ ↦ 𝟙 _) i f

theorem spin_here (f : Hop C (x i) (x i)) : spin x i f i = f :=
  Function.update_self ..

theorem spin_ne {j : I} (f : Hop C (x i) (x i)) (h : j ≠ i) :
    spin x i f j = 𝟙 _ := Function.update_of_ne h ..

theorem solo_spin (f : Hop C (x i) (x i)) : Lone i f (spin x i f) where
  here := by rw [spin_here]; exact .refl _
  away j h := by rw [spin_ne _ h]; exact .one

theorem Pad.spin (a : Pad e r x x') {f : Hop C (x i) (x i)} {g : Hop C (x' (e i)) (x' (e i))}
    (h : Twin f g) : Copies e (Cast.spin x i f) (Cast.spin x' (e i) g) where
  at_e j := by
    by_cases p : j = i
    · subst j; rw [spin_here, spin_here]; exact h
    exact ((solo_spin _).away _ p).twin ((solo_spin _).away _ (e.injective.ne p))
      (a.at_e j).symm
  away j hj := (solo_spin _).away _ fun eq ↦ hj ⟨_, eq.symm⟩

def Stage.spindle [Fintype I] (F : Stage C I) (x : I → Act) (i : I) :
    End (mark C (x i)) →+* End (F.obj x) where
  toFun f := F.fire (spin x i f)
  map_one' := by
    change _ = 𝟙 _
    rw [← F.fire_unit]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; exact spin_here _
    exact spin_ne _ h
  map_mul' f g := by
    rw [End.mul_def, End.mul_def, F.fire_comp]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp [Dance.comp, spin_here]
    simp [Dance.comp, spin_ne _ h]
  map_zero' := F.fire_zero i (spin_here _)
  map_add' f g := (eq_sub_iff_add_eq.mp (F.fire_sub (i := i)
    ⟨by simp only [spin_here]; exact (add_sub_cancel_right f g).symm,
      fun _ h ↦ by simp [spin_ne _ h]⟩)).symm

theorem Stage.spindle_commute [Fintype I] (F : Stage C I) (x : I → Act) {i j : I}
    (h : i ≠ j) (f : End (mark C (x i))) (g : End (mark C (x j))) :
    Commute (F.spindle x i f) (F.spindle x j g) := by
  change F.fire _ ≫ F.fire _ = F.fire _ ≫ F.fire _
  rw [F.fire_comp, F.fire_comp]
  congr 1
  funext k
  by_cases e : k = i
  · subst k; simp [Dance.comp, spin_ne _ h]
  simp [Dance.comp, spin_ne _ e]

end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
