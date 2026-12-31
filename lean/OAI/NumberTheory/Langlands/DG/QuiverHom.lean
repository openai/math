module

public import OAI.NumberTheory.Langlands.DG.Quiver

/-!
# Maps from quiver shapes

Specify linear maps, families of cochains and coalgebra maps out of a graph
on points and edge generators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph

variable (Q : Graph)

section

variable {V : Q.Obj → Q.Obj → Type*}
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℚ (V i j)]
  (f : ∀ i, V i i)
  (g : ∀ {i j}, Q.edge i j → V i j)

/-- Define a family of linear maps on a graph's edges. -/
def family {i j} : Q.shape.edge i j →ₗ[ℚ] V i j :=
  Q.lift (Cell.rec (motive := fun j _ => V i j) (f i) (fun e => g e))

theorem family_pt (i) : Q.family f g (Q.shape.point i) = f i :=
  Q.lift_cell (Cell.rec (motive := fun j _ => V i j) (f i) (fun e => g e)) (.pt i)

theorem family_gen {i j} (e : Q.edge i j) : Q.family f g (Q.gen e) = g e :=
  Q.lift_cell (Cell.rec (motive := fun j _ => V i j) (f i) (fun e => g e)) (.edge e)

theorem family_agree
    (x y : ∀ {i j}, Q.shape.edge i j →ₗ[ℚ] V i j)
    (hp : ∀ i, x (Q.shape.point i) = y (Q.shape.point i))
    (hg : ∀ {i j} (e : Q.edge i j), x (Q.gen e) = y (Q.gen e))
    {i j} (v : Q.shape.edge i j) :
    x v = y v :=
  Q.agree x y (by
    intro c
    cases c
    · exact hp _
    · exact hg _) v

end

section Degree

variable {G : Q.Obj → Q.Obj → Gr}

theorem family_ofDeg {f : ∀ i, G i i} {g : ∀ {i j}, Q.edge i j → G i j}
    {d : ℤ} (hf : ∀ i, Deg d (f i)) (hg : ∀ {i j} (e : Q.edge i j), Deg (d - 1) (g e))
    (i j : Q.Obj) :
    OfDeg d (Q.family f g (i := i) (j := j)) := by
  apply Q.ofDeg
  intro c
  cases c with
  | pt =>
    change Deg (d + 0) (Q.family f g (Q.shape.point i))
    rw [Q.family_pt, add_zero]
    exact hf i
  | edge e =>
    change Deg (d - 1) (Q.family f g (Q.gen e))
    rw [Q.family_gen]
    exact hg e

end Degree

section Raw

variable {K : Shape} (f : Q.Obj → K.Obj)
    (g : ∀ {i j}, Q.edge i j → K.edge (f i) (f j))
    (h : ∀ {i j} (e : Q.edge i j), K.Arrow (g e))

include h

abbrev rawData : PreShape.HomData Q.shape.toPreShape K.toPreShape where
  obj := f
  map {i j} := {
    val := Q.family (fun i => K.point (f i)) g
    deg := by
      intro n x hx
      rw [← zero_add n]
      exact Q.family_ofDeg (G := fun i j => K.edge (f i) (f j))
        (fun _ => K.deg_point _) (fun e => (h e).deg) _ _ hx
    d := by
      intro x
      rw [show (Q.shape.edge i j).d x = 0 from rfl, map_zero]
      refine Q.family_agree (V := fun i j => K.edge (f i) (f j))
        (x := fun {i j} => (K.edge _ _).d ∘ₗ Q.family _ g)
        (y := fun {_ _} => 0) (fun i => ?_) (fun e => ?_) x
      · rw [LinearMap.comp_apply, Q.family_pt]
        exact K.d_point _
      · rw [LinearMap.comp_apply, Q.family_gen]
        exact (h e).d }

theorem rawData_pt (i) : (Q.rawData f g h).map (Q.shape.point i) = K.point (f i) :=
  Q.family_pt (V := fun i j => K.edge (f i) (f j)) (fun i => K.point (f i)) g i

theorem rawData_gen {i j} (e : Q.edge i j) : (Q.rawData f g h).map (Q.gen e) = g e :=
  Q.family_gen (V := fun i j => K.edge (f i) (f j)) (fun i => K.point (f i)) g e

/-- Coalgebra map out of the graph specified on vertices and generators. -/
abbrev raw : Q.shape.RawHom K where
  toHomData := Q.rawData f g h
  map_point := Q.rawData_pt f g h
  map_eps :=
    Q.family_agree (V := fun _ _ => ℚ) (x := fun {_ _} => K.eps ∘ₗ (Q.rawData f g h).map.val)
      (y := Q.shape.eps) (fun i => by
        rw [LinearMap.comp_apply, Q.rawData_pt, K.eps_point, Q.shape.eps_point])
      (fun e => by rw [LinearMap.comp_apply, Q.rawData_gen, (h e).eps, (Q.arrow_gen e).eps])
  map_delta := by
    refine Q.family_agree (V := fun i j => K.duo (f i) (f j))
      (x := fun {_ _} => K.delta.val ∘ₗ (Q.rawData f g h).map.val)
      (y := fun {_ _} => (Q.rawData f g h).duoMap ∘ₗ Q.shape.delta.val) (fun i => ?_) (fun e => ?_)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, Q.shape.delta_point,
        PreShape.HomData.duoMap_join, Q.rawData_pt, K.delta_point]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, (Q.arrow_gen e).delta, map_add,
        PreShape.HomData.duoMap_join, PreShape.HomData.duoMap_join,
        Q.rawData_pt, Q.rawData_pt, Q.rawData_gen, (h e).delta]

/-- When rewriting, use `family_gen` to avoid having to supply `h`. -/
theorem raw_gen {i j} (e : Q.edge i j) : (Q.raw f g h).map (Q.gen e) = g e :=
  Q.rawData_gen f g h e

end Raw

theorem raw_ext {K : Shape} {x y : Q.shape.RawHom K}
    (ho : x.obj = y.obj)
    (hg : ∀ {i j} (e : Q.edge i j), HEq (x.map (Q.gen e)) (y.map (Q.gen e))) : x = y := by
  obtain ⟨⟨a, x⟩, hx, _⟩ := x
  obtain ⟨⟨b, y⟩, hy, _⟩ := y
  change a = b at ho
  subst b
  have h : @x = @y := funext fun i => funext fun j => Chain.ext
    (Q.family_agree (V := fun i j => K.edge (a i) (a j))
      (fun {_ _} => x.val) (fun {_ _} => y.val)
      (fun i => (hx i).trans (hy i).symm) (fun e => eq_of_heq (hg e)))
  cases h
  rfl

end OAI.NumberTheory.Langlands.DG.Graph

namespace OAI.NumberTheory.Langlands.DG.ArrowEdge

universe u

/-- Construction helper for data depending only on the two vertices. -/
abbrev single {P : Bool → Bool → Sort u} (p : P false true) :
    ∀ {i j}, ArrowEdge i j → P i j
  | _, _, .gen => p

end OAI.NumberTheory.Langlands.DG.ArrowEdge

namespace OAI.NumberTheory.Langlands.DG.arrow

variable {K : Shape} {i j : K.Obj} {x : K.edge i j} (hx : K.Arrow x)

abbrev raw (hx : K.Arrow x) : arrow.RawHom K :=
  arrowGraph.raw (fun t => cond t j i)
    (ArrowEdge.single (P := fun t s => K.edge (cond t j i) (cond s j i)) x)
    (by intro _ _ e; cases e; exact hx)

theorem raw_gen : (raw hx).map gen = x := by
  unfold raw gen
  rw [Graph.family_gen]

end OAI.NumberTheory.Langlands.DG.arrow
