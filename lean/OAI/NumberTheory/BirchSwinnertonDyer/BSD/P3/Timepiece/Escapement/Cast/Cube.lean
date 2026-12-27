module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Act

/-!
# Parallel play
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

namespace Cast

open Category Preadditive Classical

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I : Type} {x y z : I → Act} {r s t : Act}

variable (C) in
abbrev Dance (x y : I → Act) := ∀ i, Hop C (x i) (y i)

def walk (f : x ≤ y) : Dance C x y := fun i ↦ step (f i)

namespace Dance

def comp (f : Dance C x y) (g : Dance C y z) : Dance C x z := fun i ↦ f i ≫ g i

structure Sub (i : I) (f a b : Dance C x y) : Prop where
  here : f i = a i - b i
  away : ∀ j, j ≠ i → f j = a j ∧ f j = b j

def Fits (S : Finset I) (f : Dance C x y) : Prop :=
  ∀ i, i ∉ S → ∃ h, f i = step h

theorem Fits.walk (S : Finset I) (f : x ≤ y) : Fits S (Cast.walk (C := C) f) :=
  fun _ _ ↦ ⟨_, rfl⟩

theorem Fits.comp {S : Finset I} {f : Dance C x y} {g : Dance C y z} (hf : Fits S f)
    (hg : Fits S g) : Fits S (f.comp g) := by
  intro i hi
  obtain ⟨a, fa⟩ := hf i hi
  obtain ⟨b, gb⟩ := hg i hi
  exact ⟨a.trans b, by rw [Dance.comp, fa, gb, step_comp]⟩

end Dance

def put (x : I → Act) (i : I) (s : Act) : I → Act := Function.update x i s

variable {i j : I}

@[simp] theorem put_here : put x i s i = s := Function.update_self ..

theorem put_ne (h : j ≠ i) : put x i s j = x j := Function.update_of_ne h ..

theorem put_back (x : I → Act) (i : I) : put x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst h; exact put_here
  exact put_ne h

theorem put_le (i : I) (h : x ≤ y) (f : r ≤ s) : put x i r ≤ put y i s := by
  intro j
  by_cases e : j = i
  · rwa [e, put_here, put_here]
  simpa only [put_ne e] using h j

namespace Dance

def hold (i : I) (f : Dance C x y) (s : Act) : Dance C (put x i s) (put y i s) :=
  fun j ↦ if h : j = i then step (by rw [h, put_here, put_here])
    else step (put_ne h).le ≫ f j ≫ step (put_ne h).ge

theorem hold_here (f : Dance C x y) : hold i f s i = step (by rw [put_here, put_here]) := by
  rw [hold, _root_.dite_eq_left rfl]

theorem hold_ne (f : Dance C x y) (h : j ≠ i) :
    hold i f s j = step (put_ne h).le ≫ f j ≫ step (put_ne h).ge := by
  rw [hold, _root_.dite_eq_right h]

theorem Fits.hold {S : Finset I} {f : Dance C x y} (hf : Fits (insert i S) f)
    (s : Act) : Fits S (Dance.hold i f s) := by
  intro j hj
  by_cases h : j = i
  · subst h; exact ⟨_, hold_here _⟩
  obtain ⟨a, ha⟩ := hf j (by simpa [h])
  rw [hold_ne f h, ha, step_comp, step_comp]
  exact ⟨_, rfl⟩

theorem hold_comp (f : Dance C x y) (g : Dance C y z) (s : Act) :
    hold i (f.comp g) s = (hold i f s).comp (hold i g s) := by
  funext j
  by_cases h : j = i
  · subst h; rw [comp, hold_here, hold_here, hold_here, step_comp]
  change _ = _ ≫ _
  rw [hold_ne _ h, hold_ne _ h, hold_ne _ h]
  simp [comp]

theorem hold_walk (f : x ≤ y) (s : Act) :
    hold i (walk (C := C) f) s = walk (put_le _ f le_rfl) := by
  funext j
  by_cases h : j = i
  · subst h; exact hold_here _
  simp [hold_ne _ h, walk]

theorem hold_square (f : Dance C x y) (h : r ≤ s) :
    (walk (put_le i le_rfl h)).comp (hold i f s) =
      (hold i f r).comp (walk (put_le i le_rfl h)) := by
  funext j
  by_cases e : j = i
  · subst e; simp [comp, walk, hold_here]
  simp [comp, walk, hold_ne _ e]

theorem hold_congr {f g : Dance C x y} (h : ∀ j, j ≠ i → f j = g j) (s : Act) :
    hold i f s = hold i g s := by
  funext j
  by_cases e : j = i
  · subst e; rw [hold_here, hold_here]
  simp [hold_ne _ e, h j e]

theorem Sub.hold {f a b : Dance C x y} (h : Sub j f a b) (hne : j ≠ i) (s : Act) :
    Sub j (Dance.hold i f s) (Dance.hold i a s) (Dance.hold i b s) where
  here := by simp [hold_ne _ hne, h.here, sub_comp, comp_sub]
  away k hk := by
    by_cases e : k = i
    · subst e; simp [hold_here]
    obtain ⟨h₁, h₂⟩ := h.away k hk
    simp [hold_ne _ e, ← h₁, ← h₂]

theorem fits_empty_le (f : Dance C x y) (h : Fits ∅ f) : x ≤ y :=
  fun i ↦ (h i (by simp)).choose

end Dance

structure Fit (obj : Act → C)
    (arr : ∀ {x y}, x ≤ y → (obj x ⟶ obj y)) : Prop where
  wake : ∀ {x y} (f : x ≤ y), x.Wake y → IsIso (arr f)
  jog : ∀ {x y} (f : x ≤ y), x.Jog y → IsIso (arr f)
  split : ∀ {x y z} (f : x ≤ z) (g : y ≤ z), x.Split y z → Delta (arr f) (arr g)

/-- An `I`-cube of players. -/
structure Stage (C : Type u) [Category.{v} C] [Preadditive C] (I : Type) where
  obj : (I → Act) → C
  arr : ∀ {x y}, x ≤ y → (obj x ⟶ obj y)
  refl : ∀ x, arr (le_refl x) = 𝟙 _
  comp : ∀ {x y z} (f : x ≤ y) (g : y ≤ z), arr (f.trans g) = arr f ≫ arr g
  fit : ∀ x i, Fit (fun s ↦ obj (put x i s)) (fun h ↦ arr (put_le i le_rfl h))

namespace Stage

variable (F : Stage C I)

def line (x : I → Act) (i : I) : Player C where
  obj s := F.obj (put x i s)
  arr h := F.arr (put_le i le_rfl h)
  refl _ := F.refl _
  comp _ _ := F.comp ..
  wake := (F.fit x i).wake
  jog := (F.fit x i).jog
  split := (F.fit x i).split

structure Ev (S : Finset I) where
  run : ∀ {x y}, Dance C x y → (F.obj x ⟶ F.obj y)
  step : ∀ {x y} (h : x ≤ y), run (walk h) = F.arr h
  comp : ∀ {x y z} {f : Dance C x y} {g : Dance C y z},
    f.Fits S → g.Fits S → run (f.comp g) = run f ≫ run g
  sub : ∀ {x y i} {f a b : Dance C x y}, f.Fits S → a.Fits S → b.Fits S →
    i ∈ S → Dance.Sub i f a b → run f = run a - run b

def along (x : I → Act) (i : I) (f : Hop C r s) :
    F.obj (put x i r) ⟶ F.obj (put x i s) :=
  (F.line x i).play f

theorem along_step (x : I → Act) (i : I) (h : r ≤ s) :
    F.along x i (step h) = F.arr (put_le i le_rfl h) := by rfl

theorem along_sub (x : I → Act) (i : I) (a b : Hop C r s) :
    F.along x i (a - b) = F.along x i a - F.along x i b := by rfl

theorem along_comp (x : I → Act) (i : I) (a : Hop C r s) (b : Hop C s t) :
    F.along x i (a ≫ b) = F.along x i a ≫ F.along x i b := by rfl

namespace Ev

variable {F} {S : Finset I} (E : F.Ev S)

open Dance

private theorem interchange {f : Dance C x y} (hf : f.Fits (insert i S)) (h : Hop C r s) :
    F.along x i h ≫ E.run (hold i f s) =
      E.run (hold i f r) ≫ F.along y i h := by
  refine (F.line x i).nat (F.line y i) (fun u ↦ E.run (hold i f u)) ?_ h
  intro u v p
  have := congrArg E.run (hold_square (i := i) f p)
  rw [E.comp (Fits.walk _ _) (hf.hold v), E.comp (hf.hold u) (Fits.walk _ _),
    E.step, E.step] at this
  exact this

private def launch (i : I) (f : Dance C x y) : F.obj x ⟶ F.obj y :=
  F.arr (put_back x i).ge ≫ F.along x i (f i) ≫ E.run (hold i f (y i)) ≫
    F.arr (put_back y i).le

private theorem launch_step (i : I) (h : x ≤ y) :
    E.launch i (walk h) = F.arr h := by
  rw [launch, hold_walk, E.step, walk, along_step, ← F.comp, ← F.comp, ← F.comp]

private theorem launch_comp {f : Dance C x y} {g : Dance C y z}
    (hf : f.Fits (insert i S)) (hg : g.Fits (insert i S)) :
    E.launch i (f.comp g) = E.launch i f ≫ E.launch i g := by
  rw [launch, launch, launch, hold_comp, E.comp (hf.hold _) (hg.hold _), Dance.comp,
    F.along_comp]
  simp only [assoc]
  rw [← assoc (F.arr (put_back y i).le), ← F.comp, F.refl, id_comp,
    ← assoc (F.along _ _ (g i)), E.interchange hf, assoc]

private theorem launch_sub {f a b : Dance C x y}
    (hf : f.Fits (insert i S)) (ha : a.Fits (insert i S)) (hb : b.Fits (insert i S))
    (hj : j ∈ insert i S) (h : Dance.Sub j f a b) :
    E.launch i f = E.launch i a - E.launch i b := by
  rw [launch, launch, launch]
  by_cases e : j = i
  · subst j
    rw [h.here, along_sub, sub_comp, comp_sub,
      ← hold_congr (fun _ e ↦ (h.away _ e).1), ← hold_congr (fun _ e ↦ (h.away _ e).2)]
  obtain ⟨ia, ib⟩ := h.away i (Ne.symm e)
  have js : j ∈ S := by simpa only [Finset.mem_insert, e, false_or] using hj
  rw [E.sub (hf.hold _) (ha.hold _) (hb.hold _) js (h.hold e _), sub_comp, comp_sub, comp_sub,
    ← ia, ← ib]

end Ev

theorem exists_ev (S : Finset I) : Nonempty (F.Ev S) := by
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨⟨fun {x y} _ ↦ if h : x ≤ y then F.arr h else 0, ?_, ?_, ?_⟩⟩
      · exact fun h ↦ _root_.dite_eq_left h
      · intro _ _ _ f g hf hg
        rw [_root_.dite_eq_left ((f.fits_empty_le hf).trans (g.fits_empty_le hg)),
          _root_.dite_eq_left (f.fits_empty_le hf), _root_.dite_eq_left (g.fits_empty_le hg)]
        exact F.comp ..
      · simp
  | @insert i S _ ih =>
      obtain ⟨E⟩ := ih
      exact ⟨⟨E.launch i, E.launch_step i, E.launch_comp, E.launch_sub⟩⟩

variable [Fintype I]

/-- The parallel action. -/
def fire (f : Dance C x y) : F.obj x ⟶ F.obj y :=
  (F.exists_ev Finset.univ).some.run f

@[simp] theorem fire_walk (h : x ≤ y) : F.fire (walk h) = F.arr h :=
  (F.exists_ev Finset.univ).some.step h

theorem fire_unit : F.fire (x := x) (fun _ ↦ 𝟙 _) = 𝟙 _ := by
  have h : walk (C := C) (le_refl x) = fun _ ↦ 𝟙 _ := funext fun _ ↦ step_refl
  rw [← h, fire_walk, F.refl]

private theorem fits_univ (f : Dance C x y) : f.Fits Finset.univ := by simp [Dance.Fits]

theorem fire_comp (f : Dance C x y) (g : Dance C y z) :
    F.fire f ≫ F.fire g = F.fire (f.comp g) :=
  ((F.exists_ev Finset.univ).some.comp (fits_univ _) (fits_univ _)).symm

theorem fire_sub {f a b : Dance C x y} (h : Dance.Sub i f a b) :
    F.fire f = F.fire a - F.fire b :=
  (F.exists_ev Finset.univ).some.sub (fits_univ _) (fits_univ _) (fits_univ _)
    (Finset.mem_univ i) h

theorem fire_zero {f : Dance C x y} (i : I) (h : f i = 0) : F.fire f = 0 :=
  (F.fire_sub (show Dance.Sub i f f f from ⟨by simp [h], fun _ _ ↦ ⟨rfl, rfl⟩⟩)).trans
    (sub_self _)

end Stage

def solo (x : I → Act) (i : I) (f : Hop C r s) : Dance C (put x i r) (put x i s) :=
  fun j ↦ if h : j = i then
    step (by rw [h, put_here]) ≫ f ≫ step (by rw [h, put_here])
  else step (by rw [put_ne h, put_ne h])

theorem solo_here (f : Hop C r s) :
    solo x i f i = step put_here.le ≫ f ≫ step put_here.ge := by
  rw [solo, _root_.dite_eq_left rfl]

theorem solo_ne (f : Hop C r s) (e : j ≠ i) :
    solo x i f j = step (by rw [put_ne e, put_ne e]) := by
  rw [solo, _root_.dite_eq_right e]

theorem solo_step (h : r ≤ s) : solo x i (step (C := C) h) = walk (put_le i le_rfl h) := by
  funext j
  by_cases e : j = i
  · subst j; simp [solo_here, walk]
  exact solo_ne _ e

theorem solo_sub (f g : Hop C r s) :
    Dance.Sub i (solo x i (f - g)) (solo x i f) (solo x i g) where
  here := by simp [solo_here, comp_sub, sub_comp]
  away _ e := by simp [solo_ne _ e]

theorem solo_comp (f : Hop C r s) (g : Hop C s t) :
    solo x i (f ≫ g) = (solo x i f).comp (solo x i g) := by
  funext j
  by_cases e : j = i
  · subst j; simp [Dance.comp, solo_here]
  simp [Dance.comp, solo_ne _ e]

variable [Fintype I]

theorem Stage.fire_solo (F : Stage C I) (x : I → Act) (i : I) (f : Hop C r s) :
    F.fire (solo x i f) = F.along x i f := by
  induction f using hop_induction with
  | arr f => rw [along_step, solo_step, fire_walk]
  | zero =>
      rw [F.fire_zero i (by simp [solo_here])]
      rfl
  | sub a b ha hb => rw [F.fire_sub (solo_sub ..), along_sub, ha, hb]
  | comp a b ha hb => rw [solo_comp, ← fire_comp, along_comp, ha, hb]
  | descend a b f hit ha hb haf hbf =>
      have : Hits (F.along x i a) (F.along x i b) := hit (F.line x i)
      apply this.ext
      · conv_lhs => rw [← ha, fire_comp, ← solo_comp, haf, along_comp]
      · conv_lhs => rw [← hb, fire_comp, ← solo_comp, hbf, along_comp]

open Dance

/-- Testing a compatibility one coordinate at a time. -/
@[elab_as_elim] theorem dance_induction {motive : ∀ {x y}, Dance C x y → Prop}
    (walk : ∀ {x y} (h : x ≤ y), motive (walk h))
    (solo : ∀ {r s} x i (f : Hop C r s), motive (solo x i f))
    (comp : ∀ {x y z} (f : Dance C x y) (g : Dance C y z),
      motive f → motive g → motive (f.comp g))
    (f : Dance C x y) : motive f := by
  suffices ∀ S, f.Fits S → motive f from this Finset.univ (by simp [Fits])
  intro S
  induction S using Finset.induction_on generalizing x y with
  | empty =>
      intro hf
      have e : f = Cast.walk (f.fits_empty_le hf) := by
        funext i
        exact (hf i (by simp)).choose_spec
      rw [e]
      exact walk _
  | @insert i S _ ih =>
      intro hf
      have e : f = (Cast.walk (put_back x i).ge).comp ((Cast.solo x i (f i)).comp
          ((hold i f (y i)).comp (Cast.walk (put_back y i).le))) := by
        funext j
        by_cases e : j = i
        · subst j; simp [Dance.comp, Cast.walk, solo_here, hold_here]
        simp [Dance.comp, Cast.walk, solo_ne _ e, hold_ne _ e]
      rw [e]
      exact comp _ _ (walk _) (comp _ _ (solo ..)
        (comp _ _ (ih _ (hf.hold _)) (walk _)))

end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
