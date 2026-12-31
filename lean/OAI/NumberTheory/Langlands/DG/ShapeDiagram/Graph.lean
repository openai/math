module

public import OAI.NumberTheory.Langlands.DG.Shape
public import OAI.NumberTheory.Langlands.DG.Chain

/-!
# Edges of shape colimits

First take colimit of vertices, then take edge colimits per endpoint pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-- Diagram of shapes, allowing even unmarked maps. -/
structure ShapeDiagram where
  I : Type
  K : I → Shape
  E : I → Type
  t {i} : E i → I
  f {i} (e : E i) : Shape.RawHom (K i) (K (t e))

namespace ShapeDiagram

variable (D : ShapeDiagram)

inductive Rel : (Σ i, (D.K i).Obj) → (Σ i, (D.K i).Obj) → Prop
  | mk {i} (e : D.E i) (x) : Rel ⟨_,(D.f e).obj x⟩ ⟨i,x⟩

def Obj := Quot D.Rel

def o (i) (x : (D.K i).Obj) : D.Obj := Quot.mk D.Rel ⟨i,x⟩

theorem glue_obj {i} (e : D.E i) (x) : D.o _ ((D.f e).obj x) = D.o i x :=
  Quot.sound (.mk e x)

@[elab_as_elim] theorem vertex_induction {motive : D.Obj → Prop} (x : D.Obj)
    (gen : ∀ i x, motive (D.o i x)) : motive x :=
  Quot.ind (r := D.Rel) (β := motive) (fun p => gen p.1 p.2) x

def vertices {A : D.Obj → Type}
    (g : ∀ i x, A (D.o i x))
    (h : ∀ i (e : D.E i) x, g _ ((D.f e).obj x) ≍ g i x) (a : D.Obj) : A a :=
  Quot.rec (r := D.Rel) (motive := A) (fun p => g p.1 p.2)
    (by rintro _ _ ⟨e,x⟩; exact eq_of_heq ((eqRec_heq ..).trans (h _ e x))) a

structure Piece (a b : D.Obj) where
  i : D.I
  x : (D.K i).Obj
  y : (D.K i).Obj
  ha : D.o i x = a
  hb : D.o i y = b

def graph (a b : D.Obj) : ChainDiagram where
  I := D.Piece a b
  c p := (D.K p.i).edge p.x p.y
  E p := D.E p.i
  t {p} e := ⟨D.t e,(D.f e).obj p.x,(D.f e).obj p.y,
    (D.glue_obj e _).trans p.ha,(D.glue_obj e _).trans p.hb⟩
  f e := (D.f e).map

def edge (a b) := (D.graph a b).colim

def gen (i) {x y} : Chain ((D.K i).edge x y) (D.edge (D.o i x) (D.o i y)) :=
  (D.graph ..).inj ⟨i,x,y,rfl,rfl⟩

theorem gen_heq {i} {x y} (z : (D.K i).edge x y) {a b} (ha : D.o i x = a) (hb : D.o i y = b) :
    D.gen i z ≍ (D.graph a b).j ⟨i,x,y,ha,hb⟩ z := by subst a b; rfl

theorem glue {i} (e : D.E i) {x y} (z : (D.K i).edge x y) :
    D.gen _ ((D.f e).map z) ≍ D.gen i z :=
  (D.gen_heq _ (D.glue_obj e _) (D.glue_obj e _)).trans
    (heq_of_eq ((D.graph ..).glue (i := ⟨i,x,y,rfl,rfl⟩) e z))

@[elab_as_elim] theorem induction {motive : ∀ a b, D.edge a b → Prop}
    {a b} (w : D.edge a b) (zero : ∀ a b, motive a b 0)
    (gen : ∀ i x y z, motive _ _ (@ShapeDiagram.gen D i x y z))
    (add : ∀ a b x y, motive a b x → motive a b y → motive a b (x+y)) : motive a b w :=
  (D.graph a b).induction (motive := motive a b) w (zero ..)
    (by rintro ⟨i,x,y,rfl,rfl⟩ z; exact gen i x y z) (add a b)

variable (G : D.Obj → D.Obj → Ch)
section

variable (u : ∀ i x y, (D.K i).edge x y →ₗ[ℚ] G (D.o i x) (D.o i y))

def LinearGlues : Prop := ∀ i (e : D.E i) x y z, u _ _ _ ((D.f e).map z) ≍ u i x y z

def assemble {a b} (p : (D.graph a b).I) : (D.graph a b).c p →ₗ[ℚ] G a b := by
  obtain ⟨i,x,y,h,k⟩ := p
  subst a b
  exact u i x y

theorem assemble_heq {i} {x y} (z : (D.K i).edge x y)
    {a b} (ha : D.o i x = a) (hb : D.o i y = b) :
    D.assemble G u ⟨i,x,y,ha,hb⟩ z ≍ u i x y z := by subst a b; rfl

variable (h : D.LinearGlues G u)

def combine (h : D.LinearGlues G u) {a b} : D.edge a b →ₗ[ℚ] G a b :=
  (D.graph a b).desc (D.assemble G u) (by
    rintro ⟨i,x,y,rfl,rfl⟩ e z
    exact eq_of_heq ((D.assemble_heq G u _ (D.glue_obj e x) (D.glue_obj e y)).trans
      (h _ e _ _ z)))

theorem combine_gen (i) {x y} (z : (D.K i).edge x y) :
    D.combine G u h (D.gen i z) = u i x y z :=
  (D.graph ..).desc_j (D.assemble G u) _ ⟨i,x,y,rfl,rfl⟩ z
end

variable (u : ∀ i x y, Chain ((D.K i).edge x y) (G (D.o i x) (D.o i y)))

abbrev Glues : Prop := D.LinearGlues G (fun _ _ _ => (u _ _ _).val)
variable (h : D.Glues G u)

theorem combine_wt {a b} (z : D.edge a b) :
    (G a b).wt (D.combine G _ h z) = D.combine G _ h ((D.edge a b).wt z) := by
  induction a,b,z using D.induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | gen => rw [combine_gen,Chain.commWt,Chain.commWt,combine_gen]

def edges (h : D.Glues G u) {a b} : Chain (D.edge a b) (G a b) where
  val := D.combine G _ h
  deg k := by rw [Deg,combine_wt,k,map_smul]
  d z := by
    induction a,b,z using D.induction with
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
    | gen => rw [combine_gen,Chain.d,Chain.d,combine_gen]

theorem edges_gen (i) {x y} (z : (D.K i).edge x y) :
    D.edges G u h (D.gen i z) = u i x y z := D.combine_gen G _ h i z

end ShapeDiagram
end OAI.NumberTheory.Langlands.DG
