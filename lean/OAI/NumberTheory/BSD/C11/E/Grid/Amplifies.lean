module

public import OAI.NumberTheory.BSD.C11.E.Grid.PowGrid

/-!
# Display API for word grids
-/

@[expose] public section

/-!
## Testing the action of a display
-/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.D.Display

variable {C : Stage} {V : C.Obj} {S P : Type}

/-- Containment of the actions on a display, e.g. in a subring of integral
endomorphisms, or in a centralizer. -/
structure Lands (g : Display V P S) (R : V.End → Prop) : Prop where
  rho a : R (g.ρ a)
  shift b : R (g.shift b)

theorem Lands.mono {g : Display V P S} {R T : V.End → Prop}
    (h : g.Lands R) (l : ∀ ⦃a⦄, R a → T a) : g.Lands T :=
  ⟨fun a => l (h.rho a), fun b => l (h.shift b)⟩

theorem Lands.scal {g : Display V P S} {R : V.End → Prop} (h : g.Lands R)
    (a : Kalg) : R (g.scal.map V a) := by
  rw [← g.constant]
  exact h.rho _

end OAI.NumberTheory.BSD.C11.D.Display

/-!
## Changing displays
-/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.D.Display

variable {C C' C'' : Stage} {V : C.Obj} {V' : C'.Obj} {V'' : C''.Obj}
  {P S P' S' P'' S'' : Type}
  {g : Display V P S} {g' : Display V' P' S'} {g'' : Display V'' P'' S''}
  {f : V.End → V'.End} {j : P → P'} {e : S' → S}
  {f' : V'.End → V''.End} {j' : P' → P''} {e' : S'' → S'}

theorem Amplifies.proj (h : g.Amplifies g' f j e) (U : Set S) :
    f (g.proj U) = g'.proj (e ⁻¹' U) := by
  rw [Display.proj, Display.proj, h.rho]
  refine congrArg _ (funext fun y => ?_)
  by_cases hy : e y.1 ∈ U <;> simp [Set.indicator, hy]

theorem Amplifies.refl (g : Display V P S) : g.Amplifies g id id id :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Amplifies.trans (h : g.Amplifies g' f j e)
    (h' : g'.Amplifies g'' f' j' e') (hj : Function.Injective j') :
    g.Amplifies g'' (f' ∘ f) (j' ∘ j) (e ∘ e') where
  rho a := (congrArg f' (h.rho a)).trans (h'.rho _)
  shift b hb := by
    have ha : ∀ t, t ∉ Set.range j → (b ∘ j') t = 0 :=
      fun t ht => hb (j' t) fun ⟨v,hv⟩ => ht ⟨v,hj hv⟩
    have hb' : ∀ t, t ∉ Set.range j' → b t = 0 :=
      fun t ht => hb t fun ⟨v,hv⟩ => ht ⟨_,hv⟩
    exact (congrArg f' (h.shift (b ∘ j') ha)).trans (h'.shift b hb')

section Push
variable {k : C''.Scalars Kalg} (i : V.End →+* V''.End)
  (hi : ∀ c, i (g.scal.map V c) = k.map V'' c)

theorem Amplifies.push {D : Stage} {Y : D.Obj} {k' : D.Scalars Kalg}
    (h : g.Amplifies g' f j e)
    (i' : V'.End →+* Y.End) (hi' : ∀ c, i' (g'.scal.map V' c) = k'.map Y c)
    (u : V''.End → Y.End) (hu : ∀ a, u (i a) = i' (f a)) :
    (g.push k i hi).Amplifies (g'.push k' i' hi') u j e where
  rho a := (hu _).trans (congrArg i' (h.rho a))
  shift b hb := (hu _).trans (congrArg i' (h.shift b hb))

theorem push_lands {R : V''.End → Prop} (h : g.Lands (fun a => R (i a))) :
    (g.push k i hi).Lands R :=
  ⟨h.rho, h.shift⟩
end Push

theorem Lands.reshape {R : V.End → Prop} (h : g.Lands R)
    (v : P ≃ P'') (t : S → S'') :
    (g.reshape v t).Lands R :=
  ⟨fun _ => h.rho _, fun _ => h.shift _⟩

theorem Amplifies.reshapeLeft (h : g.Amplifies g' f j e)
    (v : P ≃ P'') (t : S → S'') :
    (g.reshape v t).Amplifies g' f (j ∘ v.symm) (t ∘ e) where
  rho a := h.rho (fun x => a (t x.1, x.2 ∘ v.symm))
  shift b hb := by
    have hb' : ∀ i, i ∉ Set.range j → b i = 0 :=
      fun i hi => hb i fun ⟨_,h⟩ => hi ⟨_,h⟩
    change f (g.shift ((b ∘ (j ∘ v.symm)) ∘ v)) = _
    have : (b ∘ (j ∘ v.symm)) ∘ v = b ∘ j := by ext; simp
    rw [this, h.shift b hb']

theorem Amplifies.reshapeRight (h : g.Amplifies g' f j e)
    (v : P' ≃ P'') (t : S' → S'') (e₂ : S'' → S) (he : ∀ s, e s = e₂ (t s)) :
    g.Amplifies (g'.reshape v t) f (v ∘ j) e₂ where
  rho a := by
    rw [h.rho]
    change _ = g'.ρ (fun x => a (e₂ (t x.1), (x.2 ∘ v.symm) ∘ (v ∘ j)))
    refine congrArg _ (funext fun x => congrArg _ (Prod.ext (he _) ?_))
    ext; simp
  shift b hb := h.shift (b ∘ v) fun i hi =>
    hb (v i) fun ⟨_,h⟩ => hi ⟨_,v.injective h⟩

end OAI.NumberTheory.BSD.C11.D.Display
