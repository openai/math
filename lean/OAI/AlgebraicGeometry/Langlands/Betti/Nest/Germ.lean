module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Nested
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cosimp

/-! # Germ cochains -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory Filter Topology Function

/-- Coefficients given by sections A with an open condition of vanishing. -/
structure Germ (X : Type) [TopologicalSpace X] where
  A : Ab
  ker : X → AddSubgroup A
  loose : ∀ a x, a ∈ ker x → ∀ᶠ y in 𝓝 x, a ∈ ker y

namespace Germ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

@[instance_reducible]
def const (X : Type) [TopologicalSpace X] (M : Ab) : Germ X where
  A := M
  ker _ := ⊥
  loose _ _ h := .of_forall fun _ => h

variable (G : Germ X) (s : Set X)

abbrev Func (n : ℕ) := (Fin n → X) → G.A

def null (n) : AddSubgroup (G.Func n) where
  carrier := {u | ∀ x ∈ s, Near x (fun t y => u t ∈ G.ker y)}
  zero_mem' _ _ := Near.of_all fun _ _ => (G.ker _).zero_mem
  add_mem' h k x hx := ((h x hx).and (k x hx)).mono fun _ _ a => (G.ker _).add_mem a.1 a.2
  neg_mem' h x hx := (h x hx).mono fun _ _ a => (G.ker _).neg_mem a

/-- Tuples modulo germs at s. For all x in s and nested tuples near x. -/
def row (n : ℕ) : Ab := .of (G.Func n ⧸ G.null s n)

def π (n) : G.Func n →+ G.row s n := QuotientAddGroup.mk' _

lemma surj {n} : Surjective (G.π s n) := QuotientAddGroup.mk'_surjective _

lemma zero (u) : G.π s n u = 0 ↔ ∀ x ∈ s, Near x (fun t y => u t ∈ G.ker y) :=
  QuotientAddGroup.eq_zero_iff _

lemma zero_global (u) : G.π Set.univ n u = 0 ↔ Often (fun t y => u t ∈ G.ker y) := by
  simp [zero, Often]

def lift {M : Type*} [AddCommGroup M] (f : G.Func n →+ M)
    (h : ∀ u, u ∈ G.null s n → f u = 0) : G.row s n →+ M :=
  QuotientAddGroup.lift _ f h

lemma lift_π {M : Type*} [AddCommGroup M] (f : G.Func n →+ M) (h) (u) :
    G.lift s f h (G.π s n u) = f u := rfl

def face (d : Δ m n) : G.row s m →+ G.row s n :=
  G.lift s ((G.π s n).comp ⟨⟨fun u t => u (t ∘ d), rfl⟩, fun _ _ => rfl⟩)
    (fun _ h => (G.zero _ _).mpr fun _ hx => (h _ hx).face (fun _ => G.loose _) d)

@[instance_reducible]
def co : CoAb where
  X := G.row s
  map := G.face s
  map_id _ := by rintro u; obtain ⟨_,rfl⟩ := G.surj s u; rfl
  map_comp _ _ := by rintro u; obtain ⟨_,rfl⟩ := G.surj s u; rfl

lemma face_π (d : Δ m n) (u) :
    (G.co s).map d (G.π s m u) = G.π s n (fun t => u (t ∘ d)) := rfl

def cst (n) : G.A →+ G.row s n :=
  (G.π s n).comp ⟨⟨fun a _ => a,rfl⟩,fun _ _ => rfl⟩

lemma cst_nil : Surjective (G.cst s 0) := by
  intro x
  obtain ⟨u,rfl⟩ := G.surj s x
  exact ⟨u Fin.elim0, congrArg (G.π _ _) (funext fun _ => congrArg u (Subsingleton.elim ..))⟩

lemma cst_nil_zero (a) : G.cst s 0 a = 0 ↔ ∀ x ∈ s, a ∈ G.ker x := by
  exact (G.zero s (fun _ : Fin 0 → X => a)).trans
    (forall_congr' fun _ => forall_congr' fun _ => Near.nil)

lemma face_cst (d : Δ m n) (a) :
    (G.co s).map d (G.cst s m a) = G.cst s n a := rfl

def insert (x : X) (n) :
    G.row {x} (n+1) →+ G.row {x} n :=
  G.lift {x} ((G.π _ _).comp ⟨⟨fun u t => u (Fin.cons x t), rfl⟩, fun _ _ => rfl⟩)
    (fun _ h => (G.zero _ _).mpr (by
      rintro y (rfl : y = x); exact (h _ rfl).tail))

lemma insert_π (x : X) (u) :
    G.insert x n (G.π _ _ u) = G.π _ _ (fun t => u (Fin.cons x t)) := rfl

def extra (x : X) : (G.co {x}).Extra where
  h := G.insert x
  left n u := by
    obtain ⟨u,rfl⟩ := G.surj _ u
    rw [face_π,insert_π]
    simp only [Near.skip_cons]; rfl
  natural d u := by
    obtain ⟨u,rfl⟩ := G.surj _ u
    rw [face_π,insert_π,insert_π,face_π]
    simp only [Near.take_cons]

structure Arrow (G : Germ X) (H : Germ Y) (f : Y → X) where
  cont : Continuous f
  a : G.A →+ H.A
  mem (y) (u) : u ∈ G.ker (f y) → a u ∈ H.ker y

namespace Arrow
variable {G} {H : Germ Y} {f : Y → X} (g : G.Arrow H f)
variable {s} {t : Set Y} (h : Set.MapsTo f t s)

def map (h : Set.MapsTo f t s) (n) : G.row s n →+ H.row t n :=
  G.lift s ((H.π _ _).comp (AddMonoidHom.mk'
    (fun u v => g.a (u (f ∘ v))) (fun _ _ => funext fun _ => map_add ..)))
    (fun _ k => (H.zero _ _).mpr fun _ hy =>
      ((k _ (h hy)).map g.cont).mono fun _ _ => g.mem _ _)

lemma map_π (u) :
    g.map h n (G.π s n u) = H.π t n (fun v => g.a (u (f ∘ v))) := rfl

lemma map_cst (a) :
    g.map h n (G.cst s n a) = H.cst t n (g.a a) := rfl

lemma natural (d : Δ m n) (u) :
    (H.co t).map d (g.map h m u) = g.map h n ((G.co s).map d u) := by
  obtain ⟨_,rfl⟩ := G.surj s u
  rfl

@[instance_reducible]
def chain (h : Set.MapsTo f t s) : (G.co s).cx.Hom (H.co t).cx where
  f n := g.map h (n+1)
  comm n := CoAb.alt_naturality (G.co s) (H.co t) (g.map h) (g.natural h) (n+1)

lemma injective (c : ∀ y, (𝓝 y).map f = 𝓝 (f y))
    (k : ∀ y a, g.a a ∈ H.ker y → a ∈ G.ker (f y))
    (r : s ⊆ f '' t) :
    Injective (g.map h n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u
  obtain ⟨_,rfl⟩ := G.surj s u
  rw [map_π,zero,zero]
  intro z x hx
  obtain ⟨y,hy,rfl⟩ := r hx
  rw [Near.map_iff c]
  exact (z y hy).mono fun _ _ => k _ _


lemma surjective_pos (E : Set Y) (ne : ∀ y ∈ t, E ∈ 𝓝 y)
    (i : Set.InjOn f E)
    (l : ∀ y a, ∃ b, g.a b - a ∈ H.ker y) :
    Surjective (g.map h (n+1)) := by
  intro u
  obtain ⟨u,rfl⟩ := H.surj t u
  let P v a := ∀ w, (∀ j, w j ∈ E) → f ∘ w = v →
    g.a a - u w ∈ H.ker (w (Fin.last n))
  have lift v : ∃ a, P v a := by
    by_cases c : ∃ w, (∀ j, w j ∈ E) ∧ f ∘ w = v
    · obtain ⟨w,hw,rfl⟩ := c
      obtain ⟨a,ha⟩ := l (w (Fin.last n)) (u w)
      refine ⟨a, fun w' hw' e => ?_⟩
      rw [show w' = w from funext fun j => i (hw' j) (hw j) (congrFun e j)]
      exact ha
    · exact ⟨0, fun w hw e => (c ⟨w,hw,e⟩).elim⟩
  choose b hb using lift
  refine ⟨G.π _ _ b, ?_⟩
  rw [map_π,← sub_eq_zero,← map_sub,zero]
  intro y hy
  have all := Near.all_entries (n := n+1) (p := (· ∈ E)) (ne y hy)
  exact (all.and Near.last).mono (by rintro _ _ ⟨⟨hw,_⟩,rfl⟩; exact hb _ _ hw rfl)

lemma surjective_nil (y : Y) (e : t = {y})
    (l : ∀ a, ∃ b, g.a b - a ∈ H.ker y) :
    Surjective (g.map h 0) := by
  subst t
  intro u
  obtain ⟨u,rfl⟩ := H.cst_nil _ u
  obtain ⟨a,ha⟩ := l u
  refine ⟨G.cst s 0 a, ?_⟩
  rw [map_cst, ← sub_eq_zero, ← map_sub,cst_nil_zero]
  simpa

end Arrow
end Germ
end OAI.AlgebraicGeometry.Langlands.Betti.Nest
