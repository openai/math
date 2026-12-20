module

public import OAI.NumberTheory.BSD.C10.Sec.Coherent
import OAI.NumberTheory.BSD.Cat.Mat.Reindex
import OAI.NumberTheory.BSD.Cat.Nary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10
open Cat
open ShaFiniteness Stage Transport
open scoped Transport.External

/-- Allowed objects for amplification. -/
structure Supply (e : Engine) where
  Has : e.External → Prop
  out {p : Pack palette} (x : Exit p) : Has (e.out x)
  unit : Has e.P.unit
  iso' {X Y} : Has X → (X ≅ₓ Y) → Has Y
  prod' {X Y} : Has X → Has Y → Has (X ×ₓ Y)
  tens' {X Y} : Has X → Has Y → Has (X ⊗ₓ Y)
  pi' {n : ℕ} {X : Fin n → e.External} : (∀ i, Has (X i)) → Has (e.P.pi X)
  tensor' {n : ℕ} {X : Fin n → e.External} :
    (∀ i, Has (X i)) → Has (External.tensor X)

namespace Supply
variable {e : Engine} {s : Supply e}

theorem weight (s : Supply e) (t : ℝ) : s.Has (e.weight t) :=
  s.out _

theorem Has.iso {X Y} (h : s.Has X) (f : X ≅ₓ Y) : s.Has Y :=
  s.iso' h f

theorem Has.prod {X Y} (h : s.Has X) (k : s.Has Y) : s.Has (X ×ₓ Y) :=
  s.prod' h k

theorem Has.tens {X Y} (h : s.Has X) (k : s.Has Y) : s.Has (X ⊗ₓ Y) :=
  s.tens' h k

theorem Has.pi {ι : Type} [Finite ι] {X : ι → e.External}
    (h : ∀ i, s.Has (X i)) : s.Has (e.P.pi X) := by
  apply (s.pi' (X := fun j => X (enumFin ι j)) fun _ => h _).iso
  exact .ofFin (fun i => Obj.piEquiv (enumFin ι) fun j => (X j).fin i)

theorem Has.tensor {ι : Type*} [Finite ι] {X : ι → e.External}
    (h : ∀ i, s.Has (X i)) : s.Has (External.tensor X) := by
  apply (s.tensor' (X := fun j => X (enumFin ι j)) fun _ => h _).iso
  exact .ofFin (fun i => Obj.tensorEquiv (enumFin ι) fun j => (X j).fin i)

/-- Limit object is represented by the supply. -/
def Allows (s : Supply e) (X : e.L.Obj) : Prop :=
  ∃ E, s.Has E ∧ E.lim = X

theorem Has.lim {X} (h : s.Has X) : s.Allows X.lim :=
  ⟨X, h, rfl⟩

theorem allows_unit (s : Supply e) : s.Allows e.L.unit :=
  s.unit.lim

theorem Allows.iso {X Y} (h : s.Allows X) (f : X ≅ₒ Y) : s.Allows Y := by
  obtain ⟨E, h, rfl⟩ := h
  refine ⟨⟨E.fin, Y, E.link.relink f⟩, h.iso ?_, rfl⟩
  exact .ofFin fun _ => .refl _

theorem Allows.prod {X Y} (h : s.Allows X) (k : s.Allows Y) : s.Allows (X ×ₒ Y) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact (h.prod k).lim

theorem Allows.tens {X Y} (h : s.Allows X) (k : s.Allows Y) : s.Allows (X ⊗ₒ Y) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact (h.tens k).lim

theorem Allows.pi {ι : Type} [Finite ι] {X : ι → e.L.Obj}
    (h : ∀ i, s.Allows (X i)) : s.Allows (e.L.pi X) := by
  choose E hE hX using h
  rw [← funext hX]
  exact (Has.pi hE).lim

theorem Allows.tensor {ι : Type*} [Finite ι] {X : ι → e.L.Obj}
    (h : ∀ i, s.Allows (X i)) : s.Allows (Obj.tensor X) := by
  choose E hE hX using h
  rw [← funext hX]
  exact (Has.tensor hE).lim

def EssentiallySmall (s : Supply e) : Prop :=
  ∃ (I : Type) (X : I → e.External), (∀ i, s.Has (X i)) ∧
    ∀ Y, s.Has Y → ∃ i, Nonempty (X i ≅ₓ Y)

private inductive Tree (I : Type) : Type
  | leaf (i : I)
  | unit
  | prod (x y : Tree I)
  | tens (x y : Tree I)
  | pi {n : ℕ} (x : Fin n → Tree I)
  | tensor {n : ℕ} (x : Fin n → Tree I)

private def eval {I : Type} (X : I → e.External) : Tree I → e.External
  | .leaf i => X i
  | .unit => e.P.unit
  | .prod x y => eval X x ×ₓ eval X y
  | .tens x y => eval X x ⊗ₓ eval X y
  | .pi x => e.P.pi (fun i => eval X (x i))
  | .tensor x => External.tensor (fun i => eval X (x i))

private def generated {I : Type} (X : I → e.External)
    (h : ∀ (p : Pack palette) (x : Exit p), ∃ i, Nonempty (X i ≅ₓ e.out x)) :
    Supply e where
  Has Y := ∃ t, Nonempty (eval X t ≅ₓ Y)
  out x := by
    obtain ⟨i, hi⟩ := h _ x
    exact ⟨.leaf i, by rw [eval]; exact hi⟩
  unit := ⟨.unit, by rw [eval]; exact ⟨.refl _⟩⟩
  iso' := by
    rintro _ _ ⟨t, ⟨f⟩⟩ g
    exact ⟨t, ⟨f.trans g⟩⟩
  prod' := by
    rintro _ _ ⟨t, ⟨f⟩⟩ ⟨u, ⟨g⟩⟩
    exact ⟨.prod t u, by rw [eval]; exact ⟨f.prod g⟩⟩
  tens' := by
    rintro _ _ ⟨t, ⟨f⟩⟩ ⟨u, ⟨g⟩⟩
    exact ⟨.tens t u, by rw [eval]; exact ⟨f.tens g⟩⟩
  pi' h := by
    choose t f using h
    exact ⟨.pi t, by rw [eval]; exact ⟨.pi fun i => (f i).some⟩⟩
  tensor' h := by
    choose t f using h
    exact ⟨.tensor t, by rw [eval]; exact ⟨.tensor fun i => (f i).some⟩⟩

theorem exists_supply [e.Coherent] {J : Type} (gen : J → e.External) :
    ∃ s : Supply e, s.EssentiallySmall ∧ ∀ j, s.Has (gen j) := by
  obtain ⟨I, X, hX⟩ := e.out_small
  let Y := Sum.elim X gen
  refine ⟨generated Y ?_, ⟨Tree (I ⊕ J), eval Y, ?_, ?_⟩, ?_⟩
  · intro p x
    obtain ⟨i, hi⟩ := hX p x
    exact ⟨.inl i, ⟨hi.some.symm⟩⟩
  · exact fun t => ⟨t, ⟨.refl _⟩⟩
  · exact fun _ h => h
  · intro j
    exact ⟨.leaf (.inr j), by rw [eval]; exact ⟨.refl _⟩⟩

end Supply
end OAI.NumberTheory.BSD.C10
