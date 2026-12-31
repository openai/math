module

public import OAI.NumberTheory.Langlands.DG.ShapeDiagram.Graph

/-! Descent of comultiplication. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.ShapeDiagram

open PreShape

section

variable {K L M : PreShape} (f : HomData K L) (g : HomData L M)

def mul : HomData K M where
  obj := g.obj ∘ f.obj
  map := Chain.comp g.map f.map

theorem ext {f g : HomData K L} (h : ∀ i, f.obj i = g.obj i)
    (k : ∀ i j (x : K.edge i j), f.map x ≍ g.map x) : f = g := by
  obtain ⟨a,b⟩ := f
  obtain ⟨c,d⟩ := g
  obtain rfl : a = c := funext h
  congr
  funext i j
  exact Chain.ext (fun x => eq_of_heq (k _ _ x))

theorem duo_mul {i j} (x : K.duo i j) :
    (mul f g).duoMap x = g.duoMap (f.duoMap x) := by
  induction x using Gr.duo_induction with
  | zero => rw [LinearMap.map_zero,LinearMap.map_zero,LinearMap.map_zero]; rfl
  | add _ _ h k => rw [LinearMap.map_add,LinearMap.map_add,LinearMap.map_add,h,k]; rfl
  | join =>
    rw [HomData.duoMap_join,HomData.duoMap_join,HomData.duoMap_join]
    rfl

def duoChain {i j} : Chain (K.duo i j) (L.duo (f.obj i) (f.obj j)) where
  val := f.duoMap
  deg {n} _ h := by
    suffices OfDeg 0 (@HomData.duoMap _ _ f i j) by simpa using this h
    apply Gr.foldDuo_ofDeg
    intro k m x hx n y hy
    rw [zero_add]
    exact Gr.deg_joinDuo (f.obj k) (f.map.deg hx) (f.map.deg hy)
  d x := by
    induction x using Gr.duo_induction with
    | zero => rw [LinearMap.map_zero,LinearMap.map_zero,LinearMap.map_zero,LinearMap.map_zero]
    | add _ _ h k => rw [LinearMap.map_add,LinearMap.map_add,LinearMap.map_add,LinearMap.map_add,h,k]
    | join _ _ _ hx _ _ _ =>
      rw [HomData.duoMap_join,Ch.d_joinDuo (fun a => L.edge a (f.obj j)) _ _ (f.map.deg hx),
        Ch.d_joinDuo (fun a => K.edge a j) _ _ hx,
        LinearMap.map_add,LinearMap.map_smul,HomData.duoMap_join,HomData.duoMap_join,Chain.d,Chain.d]

end

def epsChain (K : Shape) (x y) : Chain (K.edge x y) Ch.scalar where
  val := K.eps
  deg {n} _ h := by
    by_cases hn : n = 0
    · subst n; exact Eq.refl _
    · rename_i z
      change @Deg Ch.scalar n (K.eps z)
      rw [K.eps_deg hn h]
      exact Deg.zero _ _
  d z := (K.eps_d z).symm

variable (D : ShapeDiagram)

def point : ∀ x, D.edge x x :=
  D.vertices (fun i x => D.gen i ((D.K i).point x)) (by
    intro i e x
    rw [← (D.f e).map_point]
    exact D.glue e _)

def eps {x y} : Chain (D.edge x y) Ch.scalar :=
  D.edges (fun _ _ => Ch.scalar) (fun i => epsChain (D.K i))
    (fun _ e _ _ z => heq_of_eq ((D.f e).map_eps z))

-- Temporary zero comultiplication for access to HomData.duoMap.
abbrev shell : PreShape where
  Obj := D.Obj
  edge := D.edge
  point := D.point
  eps := D.eps.val
  delta := {
    val := 0
    deg := fun _ => Deg.zero _ _
    d := fun _ => LinearMap.map_zero _
  }

abbrev legData (i) : HomData (D.K i).toPreShape D.shell where
  obj := D.o i
  map := D.gen i

theorem legData_f {i} (e : D.E i) :
    mul (D.f e).toHomData (D.legData _) = D.legData i :=
  ext (D.glue_obj e) (fun _ _ => D.glue e)

def inflate (i x y) : Chain ((D.K i).edge x y) (D.shell.duo (D.o i x) (D.o i y)) :=
  Chain.comp (duoChain (D.legData i)) (D.K i).delta

theorem inflate_glues : D.Glues D.shell.duo D.inflate := by
  intro i e x y z
  change (D.legData (D.t e)).duoMap ((D.K (D.t e)).delta ((D.f e).map z)) ≍
    (D.legData i).duoMap ((D.K i).delta z)
  rw [(D.f e).map_delta]
  refine (heq_of_eq (duo_mul _ _ _).symm).trans ?_
  rw [legData_f]

abbrev pre : PreShape :=
  { D.shell with delta := D.edges _ _ D.inflate_glues }

def leg (i) : Hom (D.K i).toPreShape D.pre where
  obj := D.o i
  map := D.gen i
  map_point _ := rfl
  map_eps z := D.edges_gen (fun _ _ => Ch.scalar) (fun i => epsChain (D.K i))
    (fun _ e _ _ x => heq_of_eq ((D.f e).map_eps x)) i z
  map_delta z := D.edges_gen _ _ D.inflate_glues i z

end OAI.NumberTheory.Langlands.DG.ShapeDiagram
