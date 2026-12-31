module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Wharf
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Flat

/-! Stacks of modules on inverse systems, localized. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Tower

variable {R V : Type} [Ring R]

section
variable {A B C D : Tower R}
lemma stitch (p : ℕ) {f : A ⟶t B} {g : B ⟶t C} {h : A ⟶t C}
    (e : ∀ n x, g.f n (f.f n x) = h.f n x) (x) :
    g.L p (f.L p x) = h.L p x := by
  have eq : g.comp f = h := by ext n y; exact e n y
  rw [←eq,Hom.comp_L,LinearMap.comp_apply]

lemma square (p : ℕ) {f : A ⟶t B} {g : B ⟶t C} {h : A ⟶t D} {k : D ⟶t C}
    (e : ∀ n x, g.f n (f.f n x) = k.f n (h.f n x)) (x) :
    g.L p (f.L p x) = k.L p (h.L p x) := by
  rw [← LinearMap.comp_apply (k.L p), ← Hom.comp_L]
  exact stitch p (fun n y => e n y) _

lemma surj_of_one (p : ℕ) {f : A ⟶t B}
    (a : A.Flat p) (b : B.Flat p) (s : Surjective (f.f 1)) : Surjective (f.L p) :=
  Ob.Lmap_surjective p (f.lim_surjective_of_one a b.budget s)

lemma collect_f (f : V → (A ⟶t B)) (s : Finset V) (n x) :
    (∑ i ∈ s, f i).f n x = ∑ i ∈ s, (f i).f n x := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => simp [h,ih]

lemma collect (p : ℕ) (f : V → (A ⟶t B)) (s : Finset V) (x) :
    (∑ i ∈ s, f i).L p x = ∑ i ∈ s, (f i).L p x := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => simp [h,ih]

end


structure Tide (P : Tower R) (V : Type) where
  G : Tower R
  C : V → Tower R
  load (v : V) : G ⟶t C v
  ins (v : V) : C v ⟶t P

namespace Tide
variable {P Q : Tower R} (T : Tide P V) (p : ℕ)

def L : Wharf (P.L p) V where
  G := T.G.L p
  C v := (T.C v).L p
  load v := (T.load v).L p
  ins v := (T.ins v).L p

lemma flight (U : Tide Q V) (f : T.G ⟶t U.G) (d : P ⟶t Q) (v) (c : T.C v ⟶t U.C v)
    (load : ∀ n x, (U.load v).f n (f.f n x) = c.f n ((T.load v).f n x))
    (ins : ∀ n x, (U.ins v).f n (c.f n x) = d.f n ((T.ins v).f n x)) :
    (T.L p).Flight (U.L p) (f.L p) (d.L p) v (c.L p) :=
  ⟨square p load, square p ins⟩

def showAll : T.G ⟶t pi T.C := Hom.pi T.load

variable [Fintype V]

def stack : pi T.C ⟶t P :=
  ∑ v, (T.ins v).comp (proj T.C v)

lemma showAll_L (x) (v) :
    piL T.C p (T.showAll.L p x) v = (T.L p).load v x := by
  rw [piL_apply]
  exact stitch p (h:=T.load v) (fun _ _ => rfl) x

lemma stack_f (n x) :
    T.stack.f n x = ∑ v, (T.ins v).f n (x v) := by
  rw [stack, collect_f]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma stack_L (x) :
    T.stack.L p x = ∑ v, (T.L p).ins v (piL T.C p x v) := by
  simp [stack,collect,L,piL_apply]
  rfl


set_option backward.isDefEq.respectTransparency.types false in
lemma runs (i : ∀ n, Injective (T.showAll.f n))
    (e : ∀ n, Exact (T.showAll.f n) (T.stack.f n)) : (T.L p).Runs := by
  have exact := T.showAll.L_left_exact p T.stack i e
  constructor
  · intro x y h
    apply T.showAll.L_injective p i
    apply (piL T.C p).injective
    ext v
    rw [showAll_L,showAll_L,h]
  · intro x
    have h := (exact _).mpr ⟨x,rfl⟩
    rw [stack_L] at h
    simpa only [Wharf.tag, LinearMap.comp_apply,showAll_L] using h
  · intro z hz
    obtain ⟨y,hy⟩ := (piL T.C p).surjective z
    obtain ⟨x,rfl⟩ := (exact y).mp (by rw [stack_L,hy]; exact hz)
    exact ⟨x, fun v => by rw [←showAll_L,hy]⟩

lemma rich (a : ∀ v, (T.C v).Flat p) (b : P.Flat p) (s : Surjective (T.stack.f 1)) :
    (T.L p).Rich := by
  intro x
  obtain ⟨y,hy⟩ := surj_of_one p (Flat.pi a) b s x
  exact ⟨piL T.C p y, by rw [←stack_L,hy]⟩

end Tide

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
