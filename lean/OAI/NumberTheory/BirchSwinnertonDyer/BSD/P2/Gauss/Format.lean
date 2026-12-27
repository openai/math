module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open scoped Classical

@[ext]
structure Format (P : Type) (ι : Type) where
  finite : Finite ι
  agrees : P → ι → ι → Prop
  equivalence (x : P) : Equivalence (agrees x)
  sep {i j} : (∀ x, agrees x i j) → i = j
  splice (f : P → ι) : Nonempty ι → ∃ i, ∀ x, agrees x i (f x)
  finite_support : Set.Finite {x | ¬ ∀ i j, agrees x i j}

variable {P Q R I J K : Type}

namespace Format

/-- Support (points where the tuple has a nontrivial coordinate). -/
def support (F : Format P I) : Set P := {x | ¬ ∀ i j, F.agrees x i j}

/-- Format supported on `S`. -/
def On (F : Format P I) (S : Set P) : Prop := F.support ⊆ S

@[refl]
theorem refl (F : Format P I) (x : P) (i : I) : F.agrees x i i := (F.equivalence x).refl _

theorem off {F : Format P I} {x : P} (h : x ∉ F.support) : ∀ i j, F.agrees x i j :=
  not_not.mp h

theorem On.off {F : Format P I} {S : Set P} (h : F.On S) {x : P} (hx : x ∉ S) :
    ∀ i j, F.agrees x i j :=
  Format.off (mt (@h x) hx)

/-- Product format. -/
def prod (F : Format P I) (G : Format P J) : Format P (I × J) where
  finite := by have := F.finite; have := G.finite; infer_instance
  agrees x a b := F.agrees x a.1 b.1 ∧ G.agrees x a.2 b.2
  equivalence x := by
    have f := F.equivalence x
    have g := G.equivalence x
    exact
      ⟨fun _ => ⟨f.refl _, g.refl _⟩, fun h => ⟨f.symm h.1, g.symm h.2⟩,
       fun h k => ⟨f.trans h.1 k.1, g.trans h.2 k.2⟩⟩
  sep h := Prod.ext (F.sep <| fun x => (h x).1) (G.sep <| fun x => (h x).2)
  splice f h := by
    obtain ⟨i, hi⟩ := F.splice (fun x => (f x).1) (h.map Prod.fst)
    obtain ⟨j, hj⟩ := G.splice (fun x => (f x).2) (h.map Prod.snd)
    exact ⟨(i,j), fun x => ⟨hi x, hj x⟩⟩
  finite_support := by
    refine (F.finite_support.union G.finite_support).subset fun x hx => ?_
    by_contra h
    have e : x ∉ F.support ∧ x ∉ G.support := not_or.mp h
    exact hx fun _ _ => ⟨off e.1 _ _, off e.2 _ _⟩

@[simp]
theorem prod_agrees {F : Format P I} {G : Format P J} {x : P} {a b : I × J} :
    (F.prod G).agrees x a b ↔ F.agrees x a.1 b.1 ∧ G.agrees x a.2 b.2 := Iff.rfl

theorem On.prod {F : Format P I} {G : Format P J} {S : Set P}
    (hF : F.On S) (hG : G.On S) : (F.prod G).On S := by
  intro x hx
  by_contra h
  exact hx fun _ _ => ⟨hF.off h _ _, hG.off h _ _⟩

/-- Single leg. -/
def leg (x : P) (I : Type) [Finite I] : Format P I where
  finite := ‹_›
  agrees y i j := x = y → i = j
  equivalence _ := ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  sep h := h x rfl
  splice f _ := ⟨f x, fun _ => congrArg f⟩
  finite_support := (Set.finite_singleton x).subset <| by
    intro y hy
    by_contra h
    exact hy fun _ _ e => (h e.symm).elim

@[simp]
theorem leg_agrees {x y : P} [Finite I] {i j : I} :
    (leg x I).agrees y i j ↔ (x = y → i = j) := Iff.rfl

theorem leg_on {S : Set P} {x : P} (hx : x ∈ S) (I : Type) [Finite I] :
    (leg x I).On S := by
  intro y hy
  by_contra h
  exact hy fun _ _ e => (h (e ▸ hx)).elim

section pi

variable {L : Type} [Finite L] {ι : L → Type} [∀ l, Finite (ι l)]

/-- A family of legs with positions `x`. -/
def pi (x : L → P) : Format P (∀ l, ι l) where
  finite := inferInstance
  agrees y i j := ∀ l, x l = y → i l = j l
  equivalence _ :=
    ⟨fun _ _ _ => rfl, fun h l e => (h l e).symm, fun h k l e => (h l e).trans (k l e)⟩
  sep h := funext (fun l => h (x l) l rfl)
  splice f _ := ⟨fun l => f (x l) l, by intros y l e; subst y; rfl⟩
  finite_support := (Set.finite_range x).subset <| by
    intro y hy
    by_contra h
    exact hy fun _ _ l e => (h ⟨l,e⟩).elim

@[simp]
theorem pi_agrees {x : L → P} {y : P} {i j : ∀ l, ι l} :
    (pi x).agrees y i j ↔ ∀ l, x l = y → i l = j l := Iff.rfl

theorem pi_on {S : Set P} {x : L → P} (hx : ∀ l, x l ∈ S) :
    (pi (ι := ι) x).On S := by
  intro y hy
  by_contra h
  exact hy fun _ _ l e => (h (e ▸ hx l)).elim

end pi

/-- Move the legs by `f`, grouping coincident images. -/
def map (F : Format P I) (f : P → Q) : Format Q I where
  finite := F.finite
  agrees y i j := ∀ x, f x = y → F.agrees x i j
  equivalence _ :=
    ⟨fun _ x _ => F.refl x _, fun h x e => (F.equivalence x).symm (h x e),
     fun h k x e => (F.equivalence x).trans (h x e) (k x e)⟩
  sep h := F.sep (fun x => h (f x) x rfl)
  splice g h := by
    obtain ⟨i, hi⟩ := F.splice (g ∘ f) h
    exact ⟨i, by rintro _ x rfl; exact hi x⟩
  finite_support := (F.finite_support.image f).subset <| by
    intro y hy
    by_contra h
    exact hy fun i j x e => off (fun a => h ⟨x,a,e⟩) i j

@[simp]
theorem map_agrees {F : Format P I} {f : P → Q} {y : Q} {i j} :
    (F.map f).agrees y i j ↔ ∀ x, f x = y → F.agrees x i j := Iff.rfl

@[simp]
theorem prod_map (F : Format P I) (G : Format P J) (f : P → Q) :
    (F.prod G).map f = (F.map f).prod (G.map f) := by
  ext; simp [forall_and]

@[simp]
theorem leg_map (x : P) (I : Type) [Finite I] (f : P → Q) :
    (leg x I).map f = leg (f x) I := by
  ext y i j
  simp only [map_agrees, leg_agrees]
  exact ⟨fun h e => h x e rfl, fun h _ e a => h (a.symm ▸ e)⟩

theorem map_on (F : Format P I) (f : P → Q) : (F.map f).On (Set.range f) := by
  intro y hy
  by_contra h
  exact hy fun _ _ x e => (h ⟨x,e⟩).elim

theorem map_fix (F : Format P I) {f : P → P} (h : ∀ x ∈ F.support, f x = x) :
    F.map f = F := by
  ext y i j
  constructor
  · intro he
    by_cases a : y ∈ F.support
    · exact he y (h y a)
    · exact off a i j
  · intro he x e
    by_cases a : x ∈ F.support
    · rw [← h x a, e]
      exact he
    · exact off a i j

/-- Function depends only on coordinates at `x`. -/
def Local (F : Format P I) (x : P) {A : Type*} (u : I → A) : Prop :=
  ∀ {i j}, F.agrees x i j → u i = u j

/-- Map of tuples acting separately at each point. -/
def Morph (F : Format P I) (G : Format P J) (u : I → J) : Prop :=
  ∀ {x i j}, F.agrees x i j → G.agrees x (u i) (u j)

/-- Separated function (finite product of local factors). -/
inductive Sep (F : Format P I) : (I → ℚ) → Prop
  | one : Sep F 1
  | mono {x : P} {u} : F.Local x u → Sep F u
  | mul {u v} : Sep F u → Sep F v → Sep F (fun i => u i * v i)

namespace Sep

variable {F : Format P I} {G : Format P J}

theorem congr {u v : I → ℚ} (h : F.Sep u) (e : ∀ i, u i = v i) : F.Sep v :=
  funext e ▸ h

theorem const [Nonempty P] (a : ℚ) : F.Sep (fun _ => a) :=
  .mono (x := Classical.ofNonempty) (fun _ => rfl)

theorem comp {u} (h : G.Sep u) (f : I → J) (hf : F.Morph G f) :
    F.Sep (fun i => u (f i)) := by
  induction h with
  | one => exact .one
  | @mono x _ hx => exact .mono (x := x) (fun e => hx (hf e))
  | mul _ _ a b => exact .mul a b

theorem map {u} (h : F.Sep u) (f : P → Q) : (F.map f).Sep u := by
  induction h with
  | one => exact .one
  | @mono x _ hx => exact .mono (x := f x) (fun e => hx (e x rfl))
  | mul _ _ a b => exact .mul a b

theorem finset_prod {ι : Type*} {s : Finset ι} {u : ι → I → ℚ} (h : ∀ k ∈ s, F.Sep (u k)) :
    F.Sep (fun i => ∏ k ∈ s, u k i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .one
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact .mul (h k (by simp)) (ih (fun l hl => h l (by simp [hl])))

/-- Equality test. -/
theorem eq_test [DecidableEq J] (f g : I → J) (hf : F.Morph G f) (hg : F.Morph G g) :
    F.Sep (fun i => if f i = g i then 1 else 0) := by
  let w (x : P) (i : I) : ℚ := if G.agrees x (f i) (g i) then 1 else 0
  let s := G.finite_support.toFinset
  have hs (x : P) : x ∈ s ↔ x ∈ G.support := Set.Finite.mem_toFinset _
  have hwn (x : P) : F.Sep (w x) := by
    apply Sep.mono (x := x)
    intro i j e
    let E := G.equivalence x
    have he : G.agrees x (f i) (g i) ↔ G.agrees x (f j) (g j) :=
      ⟨fun a => E.trans (E.symm (hf e)) (E.trans a (hg e)),
       fun a => E.trans (hf e) (E.trans a (E.symm (hg e)))⟩
    simp [w, he]
  refine (Sep.finset_prod (s := s) (fun x _ => hwn x)).congr fun i => ?_
  split
  next h => exact Finset.prod_eq_one (fun x _ => by simp [w, h, refl])
  next h =>
    have nh : ¬ ∀ x, G.agrees x (f i) (g i) := mt G.sep h
    obtain ⟨x,hx⟩ := not_forall.mp nh
    have hxs : x ∈ s := (hs x).mpr (fun e => hx (e _ _))
    exact Finset.prod_eq_zero hxs (by simp [w,hx])

/-- Intersection of local tests. -/
theorem finset_all {ι : Type*} {s : Finset ι} {u : ι → I → Prop} [∀ k, DecidablePred (u k)]
    [DecidablePred fun i => ∀ k ∈ s, u k i]
    (h : ∀ k ∈ s, F.Sep (fun i => if u k i then 1 else 0)) :
    F.Sep (fun i => if (∀ k ∈ s, u k i) then 1 else 0) := by
  refine (Sep.finset_prod h).congr fun i => ?_
  split
  next hh => exact Finset.prod_eq_one (fun k hk => _root_.ite_eq_left (hh k hk))
  next hh =>
    obtain ⟨k,hk⟩ := not_forall.mp hh
    obtain ⟨hks,hk'⟩ := Classical.not_imp.mp hk
    exact Finset.prod_eq_zero hks (_root_.ite_eq_right hk')

end Sep
end Format
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
