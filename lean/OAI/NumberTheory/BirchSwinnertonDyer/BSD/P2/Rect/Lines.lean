module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Calibrate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


section

variable {A : Type*}

/-- Finite-coordinate induction, replacing one entry at a time. -/
theorem replace_all [Finite I] (P : (I → A) → Prop) {x y}
    (start : P x)
    (step : ∀ i s, P (put i s (x i)) → P (put i s (y i))) :
    P y := by
  classical
  cases nonempty_fintype I
  suffices h : ∀ L : Finset I, P (fun i => if i ∈ L then y i else x i) by
    simpa using h Finset.univ
  intro L
  induction L using Finset.induction with
  | empty => simpa
  | @insert i L hi ih =>
    let u := fun i => if i ∈ L then y i else x i
    have e : put i u (x i) = u := by
      rw [← show u i = x i by simp [u, hi], put_rfl]
    convert step i u (e.symm ▸ (show P u from ih)) using 1
    funext j
    by_cases h : j = i <;> simp [h,u]

theorem put_comm {i j : I} (h : i ≠ j) (s : I → A) (a b : A) :
    put i (put j s b) a = put j (put i s a) b := by
  funext k; by_cases g : k = i
  · simp [g,h]
  by_cases l : k = j
  · simp [l, Ne.symm h]
  simp [g,l]

theorem put_map {B : Type*} (f : I → A → B) (i : I) (s : I → A) (a : A) :
    (fun j => f j (put i s a j)) = put i (fun j => f j (s j)) (f i a) := by
  funext j
  by_cases h : j = i <;> simp [h]

variable [Preorder A]

theorem all_go [Finite I] {x y : I → A} (h : x ≤ y)
    (R : ∀ {a b : I → A}, a ≤ b → Prop)
    (id : R (le_refl x))
    (comp : ∀ {a b c} (l : a ≤ b) (u : b ≤ c), R l → R u → R (l.trans u))
    (one : ∀ i s, R (put_mono i s (h i))) : R h :=
  (replace_all (fun z => ∃ l : x ≤ z, R l) (y := y) ⟨_, id⟩ (fun i s ⟨l,r⟩ =>
    ⟨_,comp l _ r (one i s)⟩)).choose_spec

def lineNat {F G : Net (I → A) C} (α : F ⟶ G) (i : I) (s : I → A) :
    line F i s ⟶ line G i s := Functor.whiskerLeft _ α

def lineGo (F : Net (I → A) C) (i : I) {s t : I → A} (h : s ≤ t) :
    line F i s ⟶ line F i t where
  app a := F.go (put_le i h (le_refl a))
  naturality _ _ f := (F.go_go (put_mono _ _ f.le) _).trans
    (F.go_go (put_le i h le_rfl) (put_mono _ _ f.le)).symm

theorem sections_put (i : I) (s) (a : A) :
    sections (put i s a) = put i (sections s) (sec a) := put_map _ _ _ _

theorem line_secs (F : Net (I → Arc A) C) (i : I) (s) :
    line (secsNet F) i s = secs A ⋙ line F i (sections s) :=
  Same.functor_eq fun a => Same.go F (sections_put i s _) (sections_put i s _)
    (sections_mono (put_mono i s a)) (put_mono _ _ (secLE a))

end

variable {P W : Type*}

variable
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : I → W} in
def reps (z : ∀ i, Zoom P (o i)) (x : I → Arc P) : I → P :=
  fun i => (z i).rep (x i)

theorem CalLaw.obj_rep
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {z : ∀ i, Zoom P (o i)} {F : Net (I → Arc P) C} [Finite I]
    (h : CalLaw z F) (x : I → Arc P) :
    F.obj x = F.obj (sections (reps z x)) :=
  replace_all (F.obj x = F.obj ·) (x := x) rfl fun i s e => e.trans ((h i s).obj_rep _)

theorem BoxLaw.zero
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {V : Net (I → P) C} [Preadditive C]
    (h : BoxLaw o V) (x) (i) (w : mass (x i) + o i ≤ 0) :
    IsZero (V.obj x) := by
  rw [← put_rfl i x]; exact (h i x).zero _ w

variable
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : I → W} {z : ∀ i, Zoom P (o i)}
  {V V' : Net (I → P) C} {F G : Net (I → Arc P) C}
variable [Preadditive C]

theorem BoxLaw.split [Finite I] [Flexible P] (h : BoxLaw o V) {x y} (l : x ≤ y) :
    IsSplitMono (V.go l) := by
  apply all_go l (fun k => IsSplitMono (V.go k))
  · simp; infer_instance
  · intro a b c k k' _ _; rw [← V.go_go k k']; infer_instance
  · exact fun i s => (h i s).split (l i)

theorem ArcLaw.secs [Flexible P] (h : ArcLaw o F) : BoxLaw o (secsNet F) := by
  intro i s
  rw [line_secs]; exact (h i _).binary

theorem BoxLaw.of_iso (h : BoxLaw o V) (e : V' ≅ V) : BoxLaw o V' :=
  fun i s => (h i s).of_iso (Functor.isoWhiskerLeft _ e)

theorem ArcLaw.of_iso (h : ArcLaw o F) (e : G ≅ F) : ArcLaw o G :=
  fun i s => (h i s).of_iso (Functor.isoWhiskerLeft _ e)

theorem CalLaw.natural [Finite I] (h : CalLaw z F) (g : CalLaw z G) (ag : ArcLaw o G)
    (α : F ⟶ G) (x) : Same (α.app x) (α.app (sections (reps z x))) :=
  replace_all (fun y => Same (α.app x) (α.app y)) Same.refl
    fun i s e => e.trans <| (h i s).natural (g i s) (ag i s) (lineNat α i s) _

variable {D : Type*} [Category* D] [Preadditive D] (H : C ⥤ D) [H.Additive]

theorem BoxLaw.post (h : BoxLaw o V) : BoxLaw o (V ⋙ H) := fun i s => (h i s).post H
theorem ArcLaw.post (h : ArcLaw o F) : ArcLaw o (F ⋙ H) := fun i s => (h i s).post H
theorem CalLaw.post (h : CalLaw z F) : CalLaw z (F ⋙ H) := fun i s => (h i s).post H

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
